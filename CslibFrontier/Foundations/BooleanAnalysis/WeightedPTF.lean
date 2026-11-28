module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Polynomial Threshold Function Weights and `ODD-MAX-BIT` Lower Bounds

This module defines the coefficient `ℓ₁`-weight of multivariate polynomials (`mvPolyWeight`),
Hamming balls (`hammingBall`), and integer polynomial threshold functions on subsets of the Boolean
cube (`ComputesOn`, `IsIntPTFOn`, with bridge `IsIntPTFOn.to_cslib_isPTF` to
`Cslib.BitString.IsPTF`),
together with the `oddMaxBit` Boolean function and exponential degree–weight lower bounds.

For any degree-`d` integer polynomial `p` computing `oddMaxBit n` on the Hamming ball
`hammingBall n k` with `6 * d^2 + 1 ≤ k`, inductive block-doubling via the Nisan–Szegedy
approximate-degree lower bound for disjunction (`OR`) shows
`2 ^ ((n - (6 * d^2 + 1)) / (12 * d^2 + 2)) ≤ mvPolyWeight p`
(`oddMaxBit_hammingBall_weight_lower_bound_nat`), yielding the asymptotic `2^{Ω(n / d^2)}` bound
both on Hamming balls (`oddMaxBit_hammingBall_weight_lower_bound`) and on the full Boolean cube
(`oddMaxBit_cube_weight_lower_bound`).

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.mvPolyWeight`
* `CslibFrontier.Foundations.BooleanAnalysis.hammingBall`
* `CslibFrontier.Foundations.BooleanAnalysis.ComputesOn`
* `CslibFrontier.Foundations.BooleanAnalysis.IsIntPTFOn`
* `CslibFrontier.Foundations.BooleanAnalysis.oddMaxBit`

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.abs_eval_bitPoint_le_mvPolyWeight`
* `CslibFrontier.Foundations.BooleanAnalysis.IsIntPTFOn.to_cslib_isPTF`
* `CslibFrontier.Foundations.BooleanAnalysis.oddMaxBit_hammingBall_weight_lower_bound_nat`
* `CslibFrontier.Foundations.BooleanAnalysis.oddMaxBit_hammingBall_weight_lower_bound`
* `CslibFrontier.Foundations.BooleanAnalysis.oddMaxBit_cube_weight_lower_bound`
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ### Multivariate Polynomial `ℓ₁`-Weight -/

section MvPolyWeightBasic

variable {σ R : Type*} [CommRing R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- The `ℓ₁`-weight of a multivariate polynomial, defined as the sum of absolute values of its
coefficients. -/
noncomputable def mvPolyWeight (p : MvPolynomial σ R) : R :=
  ∑ m ∈ p.support, |p.coeff m|

theorem mvPolyWeight_eq_sum_of_support_subset (p : MvPolynomial σ R)
    {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    mvPolyWeight p = ∑ m ∈ s, |p.coeff m| := by
  unfold mvPolyWeight
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]

@[simp]
theorem mvPolyWeight_zero : mvPolyWeight (0 : MvPolynomial σ R) = 0 := by
  simp [mvPolyWeight]

@[simp]
theorem mvPolyWeight_C (c : R) : mvPolyWeight (MvPolynomial.C c : MvPolynomial σ R) = |c| := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.C c : MvPolynomial σ R).support = {0} := by
      ext m
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      by_cases hm : 0 = m
      · subst hm; simp [hc]
      · simp [hm, Ne.symm hm]
    rw [mvPolyWeight, hsupp, Finset.sum_singleton, MvPolynomial.coeff_C]
    simp

theorem mvPolyWeight_nonneg (p : MvPolynomial σ R) : 0 ≤ mvPolyWeight p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [IsOrderedAddMonoid R] in
@[simp]
theorem mvPolyWeight_neg (p : MvPolynomial σ R) : mvPolyWeight (-p) = mvPolyWeight p := by
  have hsupp : (-p).support = p.support := by
    ext m; simp [MvPolynomial.mem_support_iff]
  rw [mvPolyWeight, hsupp, mvPolyWeight]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp

theorem mvPolyWeight_add_le (p q : MvPolynomial σ R) :
    mvPolyWeight (p + q) ≤ mvPolyWeight p + mvPolyWeight q := by
  classical
  set s := p.support ∪ q.support
  have hp : p.support ⊆ s := Finset.subset_union_left
  have hq : q.support ⊆ s := Finset.subset_union_right
  have hpq : (p + q).support ⊆ s := MvPolynomial.support_add
  rw [mvPolyWeight_eq_sum_of_support_subset (p + q) hpq,
    mvPolyWeight_eq_sum_of_support_subset p hp,
    mvPolyWeight_eq_sum_of_support_subset q hq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hadd : (p + q).coeff m = p.coeff m + q.coeff m := by simp
  rw [hadd]
  exact abs_add_le _ _

theorem mvPolyWeight_sub_le (p q : MvPolynomial σ R) :
    mvPolyWeight (p - q) ≤ mvPolyWeight p + mvPolyWeight q := by
  rw [sub_eq_add_neg, ← mvPolyWeight_neg q]
  exact mvPolyWeight_add_le p (-q)

theorem mvPolyWeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    mvPolyWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvPolyWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (mvPolyWeight_add_le _ _).trans (add_le_add le_rfl ih)

end MvPolyWeightBasic

section MvPolyWeightRing

variable {σ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

@[simp]
theorem mvPolyWeight_one : mvPolyWeight (1 : MvPolynomial σ R) = 1 := by
  simpa using mvPolyWeight_C (σ := σ) (1 : R)

@[simp]
theorem mvPolyWeight_X (i : σ) : mvPolyWeight (MvPolynomial.X i : MvPolynomial σ R) = 1 := by
  classical
  rw [mvPolyWeight, MvPolynomial.support_X]
  simp

theorem mvPolyWeight_C_mul (c : R) (p : MvPolynomial σ R) :
    mvPolyWeight (MvPolynomial.C c * p) = |c| * mvPolyWeight p := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.C c * p).support = p.support := by
      ext m
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hc]
    rw [mvPolyWeight, hsupp, mvPolyWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_C_mul, abs_mul]

private theorem mvPolyWeight_monomial_mul (d : σ →₀ ℕ) (c : R) (q : MvPolynomial σ R) :
    mvPolyWeight (MvPolynomial.monomial d c * q) = |c| * mvPolyWeight q := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.monomial d c * q).support =
        q.support.image (fun m => d + m) := by
      ext m
      simp only [MvPolynomial.mem_support_iff, Finset.mem_image]
      constructor
      · intro hm
        have h' := MvPolynomial.support_mul (MvPolynomial.monomial d c) q
          (MvPolynomial.mem_support_iff.mpr hm)
        have hmon : (MvPolynomial.monomial d c : MvPolynomial σ R).support = {d} := by
          ext k
          simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hc, eq_comm]
        rw [hmon] at h'
        rcases Finset.mem_add.mp h' with ⟨d', hd', m', hm', rfl⟩
        rw [Finset.mem_singleton.mp hd']
        exact ⟨m', MvPolynomial.mem_support_iff.mp hm', rfl⟩
      · rintro ⟨m', hm', rfl⟩
        rw [MvPolynomial.coeff_monomial_mul]
        exact mul_ne_zero hc hm'
    rw [mvPolyWeight, hsupp, Finset.sum_image (fun _ _ _ _ h => add_left_cancel h),
      mvPolyWeight, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_monomial_mul, abs_mul]

theorem mvPolyWeight_mul_le (p q : MvPolynomial σ R) :
    mvPolyWeight (p * q) ≤ mvPolyWeight p * mvPolyWeight q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  refine (mvPolyWeight_sum_le (R := R) p.support
    (fun m => MvPolynomial.monomial m (p.coeff m) * q)).trans ?_
  rw [mvPolyWeight, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [mvPolyWeight_monomial_mul]

theorem mvPolyWeight_pow_le (p : MvPolynomial σ R) (k : ℕ) :
    mvPolyWeight (p ^ k) ≤ mvPolyWeight p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mvPolyWeight_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (mvPolyWeight_nonneg p))

/-- On any point of `{0, 1}^σ`, the evaluation of `p` is bounded in absolute value by
`mvPolyWeight p`. -/
theorem abs_eval_bitPoint_le_mvPolyWeight (p : MvPolynomial σ R) (x : σ → Bool) :
    |MvPolynomial.eval (bitPoint x) p| ≤ mvPolyWeight p := by
  rw [MvPolynomial.eval_eq, mvPolyWeight]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [abs_mul]
  have hprod : |m.prod fun i e => bitPoint (R := R) x i ^ e| ≤ 1 := by
    rw [Finsupp.prod, Finset.abs_prod]
    classical
    induction m.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_le : |bitPoint (R := R) x a ^ m a| ≤ 1 := by
        rw [abs_pow]
        cases hxa : x a
        · simp only [bitPoint, bitVal, hxa, Bool.false_eq_true, ↓reduceIte, abs_zero]
          rcases eq_or_ne (m a) 0 with h0 | hne
          · simp [h0]
          · simp [zero_pow hne]
        · simp [bitPoint, bitVal, hxa]
      have hs_nonneg : 0 ≤ ∏ i ∈ s, |bitPoint (R := R) x i ^ m i| :=
        Finset.prod_nonneg fun _ _ => abs_nonneg _
      have := mul_le_mul ha_le ih hs_nonneg zero_le_one
      simpa using this
  exact mul_le_of_le_one_right (abs_nonneg _) hprod

end MvPolyWeightRing

/-! ### Hamming Balls and Integer Polynomial Threshold Functions -/

/-- The Hamming ball `{0, 1}^n_{≤ k}` of bit strings of Hamming weight at most `k`. -/
def hammingBall (n k : ℕ) : Set (BitString n) :=
  {x | weight x ≤ k}

theorem mem_hammingBall_iff {n k : ℕ} {x : BitString n} :
    x ∈ hammingBall n k ↔ weight x ≤ k :=
  Iff.rfl

theorem zero_mem_hammingBall (n k : ℕ) :
    (fun _ : Fin n => false) ∈ hammingBall n k := by
  simp [hammingBall, weight]

/-- A Boolean function `f` is computed on a subset `S ⊆ {0, 1}^n` by an integer polynomial `p`
if `signVal (f x) * p(x) > 0` for every `x ∈ S`. -/
def ComputesOn {n : ℕ} (S : Set (BitString n)) (p : MvPolynomial (Fin n) ℤ)
    (f : BooleanFunction n) : Prop :=
  ∀ x ∈ S, 0 < signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)

theorem computesOn_iff {n : ℕ} {S : Set (BitString n)} {p : MvPolynomial (Fin n) ℤ}
    {f : BooleanFunction n} :
    ComputesOn S p f ↔
      ∀ x ∈ S, 0 < signVal (f x) * ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
  rfl

/-- `f` has an integer polynomial threshold function (PTF) on `S ⊆ {0, 1}^n` of total degree at
most `d` and `ℓ₁`-weight at most `W`. -/
def IsIntPTFOn {n : ℕ} (S : Set (BitString n)) (d : ℕ) (W : ℝ)
    (f : BooleanFunction n) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℤ,
    p.totalDegree ≤ d ∧ ((mvPolyWeight p : ℤ) : ℝ) ≤ W ∧ ComputesOn S p f

theorem isIntPTFOn_iff {n : ℕ} {S : Set (BitString n)} {d : ℕ} {W : ℝ}
    {f : BooleanFunction n} :
    IsIntPTFOn S d W f ↔
      ∃ p : MvPolynomial (Fin n) ℤ,
        p.totalDegree ≤ d ∧ ((mvPolyWeight p : ℤ) : ℝ) ≤ W ∧ ComputesOn S p f := by
  rfl

theorem IsIntPTFOn.mono_domain {n : ℕ} {S T : Set (BitString n)} {d : ℕ} {W : ℝ}
    {f : BooleanFunction n} (hST : S ⊆ T) (h : IsIntPTFOn T d W f) :
    IsIntPTFOn S d W f := by
  obtain ⟨p, hdeg, hwt, hcomp⟩ := h
  exact ⟨p, hdeg, hwt, fun x hx => hcomp x (hST hx)⟩

theorem IsIntPTFOn.mono_degree {n : ℕ} {S : Set (BitString n)} {d₁ d₂ : ℕ} {W : ℝ}
    {f : BooleanFunction n} (hd : d₁ ≤ d₂) (h : IsIntPTFOn S d₁ W f) :
    IsIntPTFOn S d₂ W f := by
  obtain ⟨p, hdeg, hwt, hcomp⟩ := h
  exact ⟨p, hdeg.trans hd, hwt, hcomp⟩

theorem IsIntPTFOn.mono_weight {n : ℕ} {S : Set (BitString n)} {d : ℕ} {W₁ W₂ : ℝ}
    {f : BooleanFunction n} (hW : W₁ ≤ W₂) (h : IsIntPTFOn S d W₁ f) :
    IsIntPTFOn S d W₂ f := by
  obtain ⟨p, hdeg, hwt, hcomp⟩ := h
  exact ⟨p, hdeg, hwt.trans hW, hcomp⟩

private theorem eval_map_intCast_bitPoint {σ : Type*} (p : MvPolynomial σ ℤ) (x : σ → Bool) :
    MvPolynomial.eval (bitPoint x) (MvPolynomial.map (Int.castRingHom ℝ) p) =
      ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, Int.cast_mul, ih]
    cases x i <;> simp [bitPoint, bitVal]

/-- Every integer PTF on the full cube `{0, 1}^n` of degree at most `d` is a `Cslib.BitString.IsPTF`
of degree at most `d`. -/
theorem IsIntPTFOn.to_cslib_isPTF {n d : ℕ} {W : ℝ} {f : BooleanFunction n}
    (h : IsIntPTFOn Set.univ d W f) : Cslib.BitString.IsPTF d f := by
  obtain ⟨p, hdeg, -, hcomp⟩ := h
  rw [Cslib.BitString.isPTF_iff]
  refine ⟨fun x => ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ), ?_,
    fun x => hcomp x (Set.mem_univ x)⟩
  have hmem : (fun x : BitString n => ((MvPolynomial.eval (bitPoint x) p : ℤ) : ℝ)) ∈
      lowDegree ℝ (Fin n) d := by
    rw [lowDegree_eq_map_restrictTotalDegree]
    refine ⟨MvPolynomial.map (Int.castRingHom ℝ) p, ?_, ?_⟩
    · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
      have hsupp : (MvPolynomial.map (Int.castRingHom ℝ) p).support ⊆ p.support := by
        intro m hm
        simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map,
          Int.coe_castRingHom, Int.cast_ne_zero] at hm
        exact MvPolynomial.mem_support_iff.mpr hm
      exact (Finset.sup_mono hsupp).trans hdeg
    · funext x
      have haev : ∀ q : MvPolynomial (Fin n) ℝ,
          MvPolynomial.aeval (fun i (y : BitString n) => bitVal ℝ (y i)) q x =
            MvPolynomial.eval (bitPoint x) q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X q i ih => simp [map_mul, ih, bitPoint]
      exact (haev _).trans (eval_map_intCast_bitPoint p x)
  exact fun S hS => fourierCoeff_eq_zero_of_mem_lowDegree hmem hS

/-! ### The `ODD-MAX-BIT` Function and Exponential Weight Lower Bounds -/

/-- The `ODD-MAX-BIT` Boolean function on `{0, 1}^n`: outputs `true` (sign `-1`) iff the rightmost
`true` coordinate has an even 0-based index (odd 1-based index), and `false` (sign `+1`) on the
all-zero string. -/
def oddMaxBit (n : ℕ) : BooleanFunction n := fun x =>
  let ones := Finset.univ.filter fun j : Fin n => x j = true
  if h : ones.Nonempty then decide (Even (ones.max' h).1) else false

theorem oddMaxBit_all_false (n : ℕ) :
    oddMaxBit n (fun _ => false) = false := by
  simp [oddMaxBit]

theorem signVal_oddMaxBit_all_false (n : ℕ) :
    signVal (oddMaxBit n (fun _ => false)) = 1 := by
  simp [oddMaxBit_all_false]

/-- If `j` is the largest index where `x j = true`, then `signVal (oddMaxBit n x) = (-1)^(j.1+1)`.
-/
theorem signVal_oddMaxBit_eq_of_rightmost {n : ℕ} {x : BitString n} {j : Fin n}
    (hj : x j = true) (hmax : ∀ i : Fin n, x i = true → i ≤ j) :
    signVal (oddMaxBit n x) = (-1 : ℝ) ^ (j.1 + 1) := by
  have hne : (Finset.univ.filter fun i : Fin n => x i = true).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hmax_eq : (Finset.univ.filter fun i : Fin n => x i = true).max' hne = j := by
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun i hi => hmax i (Finset.mem_filter.mp hi).2
    · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  unfold oddMaxBit
  simp only [hne, ↓reduceDIte, hmax_eq]
  by_cases he : Even j.1
  · simp only [he, decide_true, signVal_true]
    rw [pow_succ, he.neg_one_pow]
    ring
  · simp only [he, decide_false, signVal_false]
    have ho : Odd j.1 := Nat.not_even_iff_odd.mp he
    rw [pow_succ, ho.neg_one_pow]
    ring

private theorem oddMaxBit_hammingBall_step {n k d : ℕ} {p : MvPolynomial (Fin n) ℤ}
    (hdeg : p.totalDegree ≤ d) (hcomp : ComputesOn (hammingBall n k) p (oddMaxBit n))
    (hk : 6 * d ^ 2 + 1 ≤ k) {B i : ℕ} (hBn : B + 2 * (6 * d ^ 2 + 1) ≤ n)
    {y : BitString n} (hy_wt : weight y = 6 * d ^ 2 + 1)
    (hy_supp : ∀ j : Fin n, y j = true → j.1 < B)
    (hy_val : (2 : ℤ) ^ i ≤ |MvPolynomial.eval (bitPoint y) p|) :
    ∃ y' : BitString n,
      weight y' = 6 * d ^ 2 + 1 ∧
      (∀ j : Fin n, y' j = true → j.1 < B + 2 * (6 * d ^ 2 + 1)) ∧
      (2 : ℤ) ^ (i + 1) ≤ |MvPolynomial.eval (bitPoint y') p| := by
  classical
  set m : ℕ := 6 * d ^ 2 + 1
  set M0 : ℤ := MvPolynomial.eval (bitPoint y) p
  have hM0_abs_pos : (0 : ℤ) < |M0| := lt_of_lt_of_le (by positivity) hy_val
  have hM0_ne : M0 ≠ 0 := abs_pos.mp hM0_abs_pos
  let par : ℕ := if 0 < M0 then 0 else 1
  let offset : ℕ := if B % 2 = par then 0 else 1
  have hoffset_le : offset ≤ 1 := by dsimp only [offset]; split_ifs <;> omega
  let tgt : Fin m → Fin n := fun r => ⟨B + 2 * r.1 + offset, by have := r.isLt; omega⟩
  have htgt_ge : ∀ r : Fin m, B ≤ (tgt r).1 := fun r => by dsimp only [tgt]; omega
  have htgt_lt : ∀ r : Fin m, (tgt r).1 < B + 2 * m := fun r => by
    simp only [tgt]
    have hr := r.isLt
    have ho : offset ≤ 1 := by unfold offset; split_ifs <;> omega
    omega
  have htgt_mono : StrictMono tgt := by
    intro r₁ r₂ hlt
    change B + 2 * r₁.1 + offset < B + 2 * r₂.1 + offset
    have : r₁.1 < r₂.1 := hlt
    omega
  have htgt_par : ∀ r : Fin m, (tgt r).1 % 2 = par := by
    intro r
    simp only [tgt, offset, par]
    split_ifs <;> omega
  let onesY : Finset (Fin n) := Finset.univ.filter fun j : Fin n => y j = true
  have honesY_card : onesY.card = m := hy_wt
  let eOnes : Fin m ≃ onesY := (onesY.equivFin.trans (finCongr honesY_card)).symm
  let src : Fin m → Fin n := fun r => (eOnes r).1
  have hsrc_true : ∀ r : Fin m, y (src r) = true := fun r =>
    (Finset.mem_filter.mp (eOnes r).2).2
  have hsrc_lt : ∀ r : Fin m, (src r).1 < B := fun r => hy_supp (src r) (hsrc_true r)
  have hsrc_inj : Function.Injective src := fun r₁ r₂ h =>
    eOnes.injective (Subtype.ext h)
  have hdisj : ∀ r₁ r₂ : Fin m, src r₁ ≠ tgt r₂ := fun r₁ r₂ h => by
    have h1 := hsrc_lt r₁
    have h2 := htgt_ge r₂
    rw [h] at h1
    omega
  let embed (z : BitString m) : BitString n := fun j =>
    if h1 : ∃ r : Fin m, src r = j then !z h1.choose
    else if h2 : ∃ r : Fin m, tgt r = j then z h2.choose
    else false
  have hembed_src (z : BitString m) (r : Fin m) : embed z (src r) = !z r := by
    have hex : ∃ r' : Fin m, src r' = src r := ⟨r, rfl⟩
    simp only [embed, hex, ↓reduceDIte]
    rw [hsrc_inj hex.choose_spec]
  have hembed_tgt (z : BitString m) (r : Fin m) : embed z (tgt r) = z r := by
    have hno : ¬ ∃ r' : Fin m, src r' = tgt r := by
      rintro ⟨r', hr'⟩; exact hdisj r' r hr'
    have hex : ∃ r' : Fin m, tgt r' = tgt r := ⟨r, rfl⟩
    simp only [embed, hno, ↓reduceDIte, hex]
    rw [htgt_mono.injective hex.choose_spec]
  have hembed_other (z : BitString m) (j : Fin n)
      (h1 : ¬ ∃ r, src r = j) (h2 : ¬ ∃ r, tgt r = j) : embed z j = false := by
    simp [embed, h1, h2]
  have hembed_zero : embed (fun _ => false) = y := by
    funext j
    by_cases h1 : ∃ r : Fin m, src r = j
    · obtain ⟨r, rfl⟩ := h1
      rw [hembed_src (fun _ => false) r, Bool.not_false, hsrc_true r]
    · by_cases h2 : ∃ r : Fin m, tgt r = j
      · obtain ⟨r, rfl⟩ := h2
        rw [hembed_tgt (fun _ => false) r]
        by_contra hne
        have hyt : y (tgt r) = true := by cases h' : y (tgt r) <;> simp_all
        have := hy_supp (tgt r) hyt
        have := htgt_ge r
        omega
      · rw [hembed_other (fun _ => false) j h1 h2]
        by_contra hne
        have hyt : y j = true := by cases h' : y j <;> simp_all
        have hjmem : j ∈ onesY := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyt⟩
        exact h1 ⟨eOnes.symm ⟨j, hjmem⟩, by simp [src]⟩
  have hembed_wt (z : BitString m) : weight (embed z) = m := by
    have hset : (Finset.univ.filter fun j : Fin n => embed z j = true) =
        ((Finset.univ.filter fun r : Fin m => z r = false).image src) ∪
        ((Finset.univ.filter fun r : Fin m => z r = true).image tgt) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        by_cases h1 : ∃ r : Fin m, src r = j
        · obtain ⟨r, rfl⟩ := h1
          rw [hembed_src] at hj
          left; exact ⟨r, by cases hzr : z r <;> simp_all, rfl⟩
        · by_cases h2 : ∃ r : Fin m, tgt r = j
          · obtain ⟨r, rfl⟩ := h2
            rw [hembed_tgt] at hj
            right; exact ⟨r, hj, rfl⟩
          · rw [hembed_other z j h1 h2] at hj
            exact Bool.noConfusion hj
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
        · rw [hembed_src, hr]; rfl
        · rw [hembed_tgt, hr]
    have hdisj_img : Disjoint
        ((Finset.univ.filter fun r : Fin m => z r = false).image src)
        ((Finset.univ.filter fun r : Fin m => z r = true).image tgt) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp hj1
      obtain ⟨r₂, -, hr⟩ := Finset.mem_image.mp hj2
      exact hdisj r₁ r₂ hr.symm
    rw [weight, hset, Finset.card_union_of_disjoint hdisj_img,
      Finset.card_image_of_injective _ hsrc_inj,
      Finset.card_image_of_injective _ htgt_mono.injective]
    have hcomp_card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun r => z r = true)
    simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hcomp_card
    omega
  have hembed_supp (z : BitString m) : ∀ j : Fin n, embed z j = true → j.1 < B + 2 * m := by
    intro j hj
    by_cases h1 : ∃ r : Fin m, src r = j
    · obtain ⟨r, rfl⟩ := h1; exact (hsrc_lt r).trans (by omega)
    · by_cases h2 : ∃ r : Fin m, tgt r = j
      · obtain ⟨r, rfl⟩ := h2; exact htgt_lt r
      · rw [hembed_other z j h1 h2] at hj; exact Bool.noConfusion hj
  by_contra hcontra
  push Not at hcontra
  have hbound : ∀ z : BitString m, |MvPolynomial.eval (bitPoint (embed z)) p| < 2 * |M0| := by
    intro z
    have h1 := hcontra (embed z) (hembed_wt z) (hembed_supp z)
    have h2 : (2 : ℤ) ^ (i + 1) ≤ 2 * |M0| := by rw [pow_succ]; linarith
    exact lt_of_lt_of_le h1 h2
  let Pfn : BitString m → ℝ := fun z => ((MvPolynomial.eval (bitPoint (embed z)) p : ℤ) : ℝ)
  have hP_low : Pfn ∈ lowDegree ℝ (Fin m) d := by
    have hcoord (j : Fin n) :
        (fun z : BitString m => bitVal ℝ (embed z j)) ∈ lowDegree ℝ (Fin m) 1 := by
      by_cases h1 : ∃ r : Fin m, src r = j
      · obtain ⟨r, rfl⟩ := h1
        have heq : (fun z : BitString m => bitVal ℝ (embed z (src r))) =
            1 - fun z : BitString m => bitVal ℝ (z r) := by
          funext z; simp [hembed_src, bitVal_not]
        rw [heq]
        exact one_sub_mem_lowDegree (bitVal_mem_lowDegree r)
      · by_cases h2 : ∃ r : Fin m, tgt r = j
        · obtain ⟨r, rfl⟩ := h2
          have heq : (fun z : BitString m => bitVal ℝ (embed z (tgt r))) =
              fun z : BitString m => bitVal ℝ (z r) := by
            funext z; simp [hembed_tgt]
          rw [heq]
          exact bitVal_mem_lowDegree r
        · have heq : (fun z : BitString m => bitVal ℝ (embed z j)) = fun _ => 0 := by
            funext z; simp [hembed_other z j h1 h2]
          rw [heq]
          exact const_mem_lowDegree 1 0
    have hpeq : Pfn = ∑ a ∈ p.support,
        ((p.coeff a : ℝ) •
          ∏ j ∈ a.support, (fun z : BitString m => bitVal ℝ (embed z j)) ^ a j) := by
      funext z
      simp only [Pfn, MvPolynomial.eval_eq, Int.cast_sum, Int.cast_mul,
        Int.cast_prod, Int.cast_pow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.prod_apply, Pi.pow_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [bitPoint]
      cases embed z j <;> simp [bitVal]
    rw [hpeq]
    refine sum_mem_lowDegree p.support fun a ha => Submodule.smul_mem _ _ ?_
    have ha_deg : a.sum (fun _ e => e) ≤ d := (MvPolynomial.le_totalDegree ha).trans hdeg
    have hprod_mem : ∀ s : Finset (Fin n),
        (∏ j ∈ s, (fun z : BitString m => bitVal ℝ (embed z j)) ^ a j) ∈
          lowDegree ℝ (Fin m) (∑ j ∈ s, a j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using one_mem_lowDegree (R := ℝ) (ι := Fin m) 0
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        have h1 : (fun z : BitString m => bitVal ℝ (embed z j)) ^ a j ∈
            lowDegree ℝ (Fin m) (a j) := by
          simpa [mul_one] using pow_mem_lowDegree (hcoord j) (a j)
        exact mul_mem_lowDegree h1 ih
    exact lowDegree_mono ha_deg (hprod_mem a.support)
  let s0 : ℝ := if 0 < M0 then 1 else -1
  have hs0_mul : s0 * (M0 : ℝ) = |(M0 : ℝ)| := by
    unfold s0
    split_ifs with h
    · rw [one_mul, abs_of_pos (by exact_mod_cast h)]
    · have hneg : M0 < 0 := lt_of_le_of_ne (not_lt.mp h) hM0_ne
      rw [neg_one_mul, abs_of_neg (by exact_mod_cast hneg)]
  have hM0_r_pos : (0 : ℝ) < |(M0 : ℝ)| := by exact_mod_cast hM0_abs_pos
  let Ptilde : BitString m → ℝ := fun z => 2 / 3 - (s0 / (3 * |(M0 : ℝ)|)) * Pfn z
  have hPtilde_low : Ptilde ∈ lowDegree ℝ (Fin m) d := by
    have hsmul : (fun z => (s0 / (3 * |(M0 : ℝ)|)) * Pfn z) ∈ lowDegree ℝ (Fin m) d :=
      Submodule.smul_mem _ (s0 / (3 * |(M0 : ℝ)|)) hP_low
    exact Submodule.sub_mem _ (const_mem_lowDegree d (2 / 3)) hsmul
  have hPtilde_approx : ∀ z : BitString m,
      |Ptilde z - bitVal ℝ (threshold m 1 z)| ≤ ((1 / 3 : NNReal) : ℝ) := by
    intro z
    have h13 : ((1 / 3 : NNReal) : ℝ) = 1 / 3 := by norm_num
    rw [h13]
    by_cases hz0 : z = fun _ => false
    · subst hz0
      have hth : threshold m 1 (fun _ => false) = false := by
        simp [threshold, weight]
      have hP0 : Pfn (fun _ => false) = (M0 : ℝ) := by
        simp [Pfn, hembed_zero, M0]
      rw [hth, bitVal_false, sub_zero]
      have hval : Ptilde (fun _ => false) = 1 / 3 := by
        simp only [Ptilde, hP0]
        rw [div_mul_eq_mul_div, hs0_mul]
        field_simp [hM0_r_pos.ne']
        ring
      rw [hval]
      norm_num
    · obtain ⟨r₀, hr₀⟩ : ∃ r : Fin m, z r = true := by
        by_contra hno
        push Not at hno
        exact hz0 (funext fun r => Bool.eq_false_iff.mpr (hno r))
      have hth : threshold m 1 z = true := by
        rw [threshold_one_right, decide_eq_true_eq]
        exact ⟨r₀, hr₀⟩
      rw [hth, bitVal_true]
      let zOnes : Finset (Fin m) := Finset.univ.filter fun r : Fin m => z r = true
      have hzNe : zOnes.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
      let rMax := zOnes.max' hzNe
      have hrMax_true : z rMax = true := (Finset.mem_filter.mp (Finset.max'_mem _ hzNe)).2
      have hrm_embed : embed z (tgt rMax) = true := by rw [hembed_tgt, hrMax_true]
      have hrm_max : ∀ j : Fin n, embed z j = true → j ≤ tgt rMax := by
        intro j hj
        by_cases h1 : ∃ r : Fin m, src r = j
        · obtain ⟨r, rfl⟩ := h1
          exact le_of_lt ((hsrc_lt r).trans_le (htgt_ge rMax))
        · by_cases h2 : ∃ r : Fin m, tgt r = j
          · obtain ⟨r, rfl⟩ := h2
            rw [hembed_tgt] at hj
            have hrle : r ≤ rMax := Finset.le_max' _ _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hj⟩)
            exact htgt_mono.monotone hrle
          · rw [hembed_other z j h1 h2] at hj; exact Bool.noConfusion hj
      have hsign : signVal (oddMaxBit n (embed z)) = -s0 := by
        rw [signVal_oddMaxBit_eq_of_rightmost hrm_embed hrm_max]
        have hpar := htgt_par rMax
        dsimp only [par] at hpar
        dsimp only [s0]
        split_ifs at hpar ⊢
        · have hev : Even (tgt rMax).1 := Nat.even_iff.mpr hpar
          rw [pow_succ, hev.neg_one_pow]; ring
        · have hodd : Odd (tgt rMax).1 := Nat.odd_iff.mpr hpar
          rw [pow_succ, hodd.neg_one_pow]; ring
      have hcomp_z := (computesOn_iff.mp hcomp) (embed z)
        (by rw [mem_hammingBall_iff, hembed_wt]; exact hk)
      rw [hsign] at hcomp_z
      have hsP_neg : s0 * Pfn z < 0 := by
        change 0 < (-s0) * Pfn z at hcomp_z
        linarith
      have hP_bd : |Pfn z| ≤ 2 * |(M0 : ℝ)| := by
        have := hbound z
        have hr : ((|MvPolynomial.eval (bitPoint (embed z)) p| : ℤ) : ℝ) ≤ (2 * |M0| : ℝ) := by
          exact_mod_cast this.le
        simpa [Pfn] using hr
      have hsP_lo : -2 * |(M0 : ℝ)| ≤ s0 * Pfn z := by
        have habs_s0 : |s0| = 1 := by unfold s0; split_ifs <;> norm_num
        have h1 : |s0 * Pfn z| ≤ 2 * |(M0 : ℝ)| := by
          rw [abs_mul, habs_s0, one_mul]; exact hP_bd
        linarith [(abs_le.mp h1).1]
      have hfrac_lo : 0 ≤ -(s0 / (3 * |(M0 : ℝ)|)) * Pfn z := by
        have : -(s0 / (3 * |(M0 : ℝ)|)) * Pfn z = -(s0 * Pfn z) / (3 * |(M0 : ℝ)|) := by ring
        rw [this]
        exact div_nonneg (by linarith) (by positivity)
      have hfrac_hi : -(s0 / (3 * |(M0 : ℝ)|)) * Pfn z ≤ 2 / 3 := by
        have : -(s0 / (3 * |(M0 : ℝ)|)) * Pfn z = -(s0 * Pfn z) / (3 * |(M0 : ℝ)|) := by ring
        rw [this, div_le_iff₀ (by positivity)]
        linarith
      rw [abs_le]
      simp only [Ptilde]
      constructor <;> linarith
  have hadeg_le : approxDegree (1 / 3) (threshold m 1) ≤ d :=
    approxDegree_le_of_mem_lowDegree hPtilde_low hPtilde_approx
  have hns := card_le_six_mul_approxDegree_threshold_one_right_sq (n := m)
  have hcontra_m : m ≤ 6 * d ^ 2 :=
    hns.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hadeg_le 2))
  omega

/-- Exact integer weight lower bound for degree-`d` integer PTFs computing `oddMaxBit n` on the
Hamming ball `hammingBall n k` whenever `6 * d^2 + 1 ≤ k`. -/
theorem oddMaxBit_hammingBall_weight_lower_bound_nat {n k d : ℕ}
    {p : MvPolynomial (Fin n) ℤ} (hdeg : p.totalDegree ≤ d)
    (hcomp : ComputesOn (hammingBall n k) p (oddMaxBit n))
    (hk : 6 * d ^ 2 + 1 ≤ k) :
    (2 : ℤ) ^ ((n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2)) ≤ mvPolyWeight p := by
  set m : ℕ := 6 * d ^ 2 + 1
  set R : ℕ := (n - m) / (2 * m)
  have hR_eq : R = (n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2) := by
    simp only [R, m]; congr 1; ring
  rw [← hR_eq]
  by_cases hmn : n < m
  · have hR0 : R = 0 := by
      have : n - m = 0 := Nat.sub_eq_zero_of_le hmn.le
      simp [R, this]
    rw [hR0, pow_zero]
    have h0 := (computesOn_iff.mp hcomp) (fun _ => false) (zero_mem_hammingBall n k)
    rw [signVal_oddMaxBit_all_false, one_mul] at h0
    have hint : (1 : ℤ) ≤ MvPolynomial.eval (bitPoint (fun _ => false)) p := by
      have : (0 : ℤ) < MvPolynomial.eval (bitPoint (fun _ => false)) p := by exact_mod_cast h0
      omega
    have habs : (1 : ℤ) ≤ |MvPolynomial.eval (bitPoint (fun _ => false)) p| :=
      hint.trans (le_abs_self _)
    exact habs.trans (abs_eval_bitPoint_le_mvPolyWeight p (fun _ => false))
  · push Not at hmn
    let y0 : BitString n := fun j => decide (j.1 < m)
    have hy0_wt : weight y0 = m := by
      have hcard : (Finset.univ.filter fun j : Fin n => decide (j.1 < m) = true).card = m := by
        refine (Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_).trans (Finset.card_range m)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro a ha
          have ham : a < m := Finset.mem_range.mp ha
          exact ⟨⟨a, lt_of_lt_of_le ham hmn⟩, by simp [ham], rfl⟩
      exact hcard
    have hy0_supp : ∀ j : Fin n, y0 j = true → j.1 < m := by
      intro j hj; simpa [y0] using hj
    have hy0_val : (2 : ℤ) ^ 0 ≤ |MvPolynomial.eval (bitPoint y0) p| := by
      rw [pow_zero]
      have h0 := (computesOn_iff.mp hcomp) y0 (by rw [mem_hammingBall_iff, hy0_wt]; exact hk)
      have hne : MvPolynomial.eval (bitPoint y0) p ≠ 0 := by
        intro hzero
        rw [hzero] at h0
        simp at h0
      exact Int.one_le_abs hne
    have hind : ∀ i ≤ R, ∃ y : BitString n,
        weight y = m ∧
        (∀ j : Fin n, y j = true → j.1 < m + 2 * m * i) ∧
        (2 : ℤ) ^ i ≤ |MvPolynomial.eval (bitPoint y) p| := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨y0, hy0_wt, by simpa using hy0_supp, hy0_val⟩
      | succ i ih =>
        intro hiR
        obtain ⟨y, hwt, hsupp, hval⟩ := ih (Nat.le_of_succ_le hiR)
        have hBn : (m + 2 * m * i) + 2 * m ≤ n := by
          have hmul : 2 * m * R ≤ n - m := by
            rw [mul_comm]; exact Nat.div_mul_le_self (n - m) (2 * m)
          have h1 : 2 * m * (i + 1) ≤ 2 * m * R := Nat.mul_le_mul_left (2 * m) hiR
          have h2 : (m + 2 * m * i) + 2 * m = m + 2 * m * (i + 1) := by ring
          omega
        obtain ⟨y', hwt', hsupp', hval'⟩ :=
          oddMaxBit_hammingBall_step hdeg hcomp hk hBn hwt hsupp hval
        refine ⟨y', hwt', fun j hj => ?_, hval'⟩
        have := hsupp' j hj
        have h2 : (m + 2 * m * i) + 2 * m = m + 2 * m * (i + 1) := by ring
        omega
    obtain ⟨yR, -, -, hyR_val⟩ := hind R le_rfl
    exact hyR_val.trans (abs_eval_bitPoint_le_mvPolyWeight p yR)

/-- Asymptotic exponential weight lower bound `2^(n / (14 d^2) - 3/2)` for degree-`d` (`1 ≤ d`)
integer PTFs computing `oddMaxBit n` on `hammingBall n k` when `6 * d^2 + 1 ≤ k`. -/
theorem oddMaxBit_hammingBall_weight_lower_bound {n k d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial (Fin n) ℤ} (hdeg : p.totalDegree ≤ d)
    (hcomp : ComputesOn (hammingBall n k) p (oddMaxBit n))
    (hk : 6 * d ^ 2 + 1 ≤ k) :
    (2 : ℝ) ^ ((n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2) ≤ ((mvPolyWeight p : ℤ) : ℝ) := by
  have hnat := oddMaxBit_hammingBall_weight_lower_bound_nat hdeg hcomp hk
  have hr : (2 : ℝ) ^ ((n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2)) ≤ ((mvPolyWeight p : ℤ) : ℝ) := by
    exact_mod_cast hnat
  refine le_trans ?_ hr
  rw [← Real.rpow_natCast (2 : ℝ) ((n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2))]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have hd2_ge1 : 1 ≤ d ^ 2 := one_le_pow₀ hd
  by_cases hnm : n < 6 * d ^ 2 + 1
  · have hdiv0 : ((n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2) : ℕ) = 0 := by
      rw [Nat.sub_eq_zero_of_le hnm.le]; simp
    rw [hdiv0, Nat.cast_zero]
    have hn_le : (n : ℝ) ≤ 7 * (d : ℝ) ^ 2 := by
      have : n ≤ 7 * d ^ 2 := by nlinarith
      exact_mod_cast this
    have hfrac : (n : ℝ) / (14 * (d : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  · push Not at hnm
    set m := 6 * d ^ 2 + 1
    set q := (n - m) / (2 * m)
    have hq_eq : (n - (6 * d ^ 2 + 1)) / (12 * d ^ 2 + 2) = q := by
      simp only [q, m]; congr 1; ring
    rw [hq_eq]
    have hlt : n - m < (q + 1) * (2 * m) := by
      have hmod : 2 * m * q + (n - m) % (2 * m) = n - m := Nat.div_add_mod (n - m) (2 * m)
      have hmlt := Nat.mod_lt (n - m) (by positivity : 0 < 2 * m)
      have : (q + 1) * (2 * m) = 2 * m * q + 2 * m := by ring
      omega
    have hr1 : (n : ℝ) - (m : ℝ) ≤ ((q : ℝ) + 1) * (2 * (m : ℝ)) := by
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hnm
      rw [← hcast]
      exact_mod_cast hlt.le
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hq_ge : (n : ℝ) / (2 * (m : ℝ)) - 3 / 2 ≤ (q : ℝ) := by
      have hdiv := (div_le_iff₀ h2m_pos).mpr hr1
      have hsplit : ((n : ℝ) - (m : ℝ)) / (2 * (m : ℝ)) = (n : ℝ) / (2 * (m : ℝ)) - 1 / 2 := by
        field_simp [show (m : ℝ) ≠ 0 by positivity]
      linarith
    have h2m_le : 2 * (m : ℝ) ≤ 14 * (d : ℝ) ^ 2 := by
      have : (m : ℝ) = 6 * (d : ℝ) ^ 2 + 1 := by simp [m]
      have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hd2_ge1
      linarith
    have hdiv_le : (n : ℝ) / (14 * (d : ℝ) ^ 2) ≤ (n : ℝ) / (2 * (m : ℝ)) := by
      gcongr
    linarith

/-- Exponential weight lower bound `2^(n / (14 d^2) - 3/2)` for degree-`d` (`1 ≤ d`) integer PTFs
computing `oddMaxBit n` on the full Boolean cube `{0, 1}^n`. -/
theorem oddMaxBit_cube_weight_lower_bound {n d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial (Fin n) ℤ} (hdeg : p.totalDegree ≤ d)
    (hcomp : ComputesOn Set.univ p (oddMaxBit n)) :
    (2 : ℝ) ^ ((n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2) ≤ ((mvPolyWeight p : ℤ) : ℝ) := by
  by_cases hkn : 6 * d ^ 2 + 1 ≤ n
  · exact oddMaxBit_hammingBall_weight_lower_bound hd hdeg
      (computesOn_iff.mpr fun x _ => (computesOn_iff.mp hcomp) x (Set.mem_univ x)) hkn
  · push Not at hkn
    have h0 := (computesOn_iff.mp hcomp) (fun _ => false) (Set.mem_univ _)
    rw [signVal_oddMaxBit_all_false, one_mul] at h0
    have hint : (1 : ℤ) ≤ MvPolynomial.eval (bitPoint (fun _ => false)) p := by
      have : (0 : ℤ) < MvPolynomial.eval (bitPoint (fun _ => false)) p := by exact_mod_cast h0
      omega
    have hwt1 : (1 : ℝ) ≤ ((mvPolyWeight p : ℤ) : ℝ) := by
      have h1 : (1 : ℤ) ≤ mvPolyWeight p :=
        (hint.trans (le_abs_self _)).trans (abs_eval_bitPoint_le_mvPolyWeight p _)
      exact_mod_cast h1
    have hd2_ge1 : 1 ≤ d ^ 2 := one_le_pow₀ hd
    have hn_le : (n : ℝ) ≤ 7 * (d : ℝ) ^ 2 := by
      have : n ≤ 7 * d ^ 2 := by nlinarith
      exact_mod_cast this
    have hexp_neg : (n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2 ≤ 0 := by
      have hfrac : (n : ℝ) / (14 * (d : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hpow_le1 : (2 : ℝ) ^ ((n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2) ≤ 1 := by
      calc (2 : ℝ) ^ ((n : ℝ) / (14 * (d : ℝ) ^ 2) - 3 / 2)
          ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_neg
        _ = 1 := Real.rpow_zero 2
    exact hpow_le1.trans hwt1

end CslibFrontier.Foundations.BooleanAnalysis
