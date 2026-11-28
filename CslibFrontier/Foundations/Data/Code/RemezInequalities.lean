module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange

/-!
# Discrete Remez and Leading-Coefficient Inequalities

Lagrange interpolation bounds and discrete Remez extrapolation inequalities for univariate
polynomials evaluated on `δ`-separated node sets in linearly ordered fields and `ℝ`.

## Main definitions

* `CslibFrontier.Code.IsDeltaSeparated`: minimum pairwise separation `|x i - x j| ≥ δ` for distinct
  indices.

## Main results

* `CslibFrontier.Code.sum_inv_lagrange_denom_le`: reciprocal Lagrange denominator sum bound
  `∑ j, (∏_{k ≠ j} |x j - x k|)⁻¹ ≤ 2^d / (δ^d * d!)` on `d + 1` `δ`-separated nodes.
* `CslibFrontier.Code.eval_eq_lagrange_sum`: exact Lagrange interpolation identity on `d + 1`
  distinct nodes.
* `CslibFrontier.Code.modifiedRemez_Icc`, `CslibFrontier.Code.modifiedRemez_unit`,
  `CslibFrontier.Code.modifiedRemez_neg_one_one`: discrete Remez bounds on `[a, b]`, `[0, 1]`,
  and `[-1, 1]`.
* `CslibFrontier.Code.discreteRemez`: discrete Remez extrapolation bound from `[0, b]` to `L ≥ b`.
* `CslibFrontier.Code.exists_eval_ge_leadingCoeff_factorial`,
  `CslibFrontier.Code.exists_eval_ge_leadingCoeff`: lower bounds on the maximum magnitude of a
  monic degree-`d` polynomial on `d + 1` `δ`-separated nodes.
-/

public section

namespace CslibFrontier.Code

open scoped BigOperators
open Polynomial

/-- A family of points `x : ι → K` is `δ`-separated if distinct indices are at distance `≥ δ`. -/
@[expose] def IsDeltaSeparated {ι K : Type*} [AddGroup K] [LinearOrder K]
    (δ : K) (x : ι → K) : Prop :=
  ∀ i j, i ≠ j → δ ≤ |x i - x j|

/-- Elementary Stirling-type lower bound `(n / e)^n ≤ n!` for all `n : ℕ`. -/
theorem div_exp_pow_le_factorial (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hexp : ((n : ℝ) ^ n / (n.factorial : ℝ)) ≤ Real.exp n := by
    have hnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact Real.pow_div_factorial_le_exp (n : ℝ) hnonneg n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hexp_pos : (0 : ℝ) < Real.exp 1 ^ n := by positivity
  rw [div_pow, div_le_iff₀ hexp_pos]
  rw [← Real.exp_nat_mul, mul_one]
  exact ((div_le_iff₀ hfac_pos).mp hexp).trans_eq (mul_comm _ _)

/-- If `y : Fin m → K` is strictly increasing and `δ`-separated, then
`(j - i) * δ ≤ y j - y i` whenever `i ≤ j`. -/
private theorem strictMono_delta_sep_gap {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} {δ : K} {y : Fin m → K}
    (hmono : StrictMono y) (hsep : IsDeltaSeparated δ y) {i j : Fin m} (hij : i ≤ j) :
    ((j.1 - i.1 : ℕ) : K) * δ ≤ y j - y i := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  induction d generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    have hj_prev_lt : i.1 + d < m := by omega
    let j' : Fin m := ⟨i.1 + d, hj_prev_lt⟩
    have hij' : i ≤ j' := Fin.le_iff_val_le_val.mpr (by simp [j'])
    have hj'j : j' < j := Fin.lt_def.mpr (by simp [j']; omega)
    have h1 := ih hij' (by simp [j'])
    have hstep : δ ≤ y j - y j' := by
      have hne : j ≠ j' := ne_of_gt hj'j
      have hpos : 0 ≤ y j - y j' := sub_nonneg.mpr (hmono hj'j).le
      simpa [abs_of_nonneg hpos] using hsep j j' hne
    have hdiff1 : j.1 - i.1 = d + 1 := by omega
    have hdiff2 : j'.1 - i.1 = d := by simp [j']
    rw [hdiff1, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [hdiff2] at h1
    calc ((d : ℕ) : K) * δ + δ ≤ (y j' - y i) + (y j - y j') := add_le_add h1 hstep
      _ = y j - y i := by abel

/-- Product of `|y j - y k|` over `k < j` is at least `δ^j * j!`. -/
private theorem prod_lt_ge_pow_mul_factorial {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} {δ : K} (hδ : 0 ≤ δ) {y : Fin m → K}
    (hmono : StrictMono y) (hsep : IsDeltaSeparated δ y) (j : Fin m) :
    δ ^ j.1 * (j.1.factorial : K) ≤
      ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k < j), |y j - y k| := by
  have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k < j), ((j.1 - k.1 : ℕ) : K) * δ ≤
      ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k < j), |y j - y k| := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k hk ↦ ?_
    have hkj : k < j := (Finset.mem_filter.mp hk).2
    have hpos : 0 ≤ y j - y k := sub_nonneg.mpr (hmono hkj).le
    rw [abs_of_nonneg hpos]
    exact strictMono_delta_sep_gap hmono hsep hkj.le
  refine le_trans ?_ h1
  have hcard : (Finset.univ.filter (fun k : Fin m ↦ k < j)).card = j.1 := by
    have hbij : Finset.univ.filter (fun k : Fin m ↦ k < j) =
        (Finset.range j.1).attach.image fun x ↦
          ⟨x.1, lt_trans (Finset.mem_range.mp x.2) j.2⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hkj; exact ⟨k.1, hkj, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congr_arg Fin.val hab)
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, mul_comm]
  gcongr
  have hfac : ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ k < j), ((j.1 - k.1 : ℕ) : K) =
      ∏ r ∈ Finset.range j.1, ((r + 1 : ℕ) : K) := by
    refine Finset.prod_nbij'
      (fun k ↦ j.1 - 1 - k.1)
      (fun r ↦ ⟨j.1 - 1 - r, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkj : k.1 < j.1 := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_range]; omega
    · intro r hr
      have hrj : r < j.1 := Finset.mem_range.mp hr
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      exact Fin.lt_def.mpr (by dsimp; omega)
    · intro k hk
      have hkj : k.1 < j.1 := (Finset.mem_filter.mp hk).2
      ext; dsimp; omega
    · intro r hr
      have hrj : r < j.1 := Finset.mem_range.mp hr
      dsimp; omega
    · intro k hk
      have hkj : k.1 < j.1 := (Finset.mem_filter.mp hk).2
      congr 1; omega
  rw [hfac]
  have hnat : ∏ r ∈ Finset.range j.1, (r + 1) = j.1.factorial := by
    induction j.1 with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
  exact_mod_cast hnat.ge

/-- Product of `|y j - y k|` over `j < k` is at least `δ^(m - 1 - j) * (m - 1 - j)!`. -/
private theorem prod_gt_ge_pow_mul_factorial {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m : ℕ} {δ : K} (hδ : 0 ≤ δ) {y : Fin m → K}
    (hmono : StrictMono y) (hsep : IsDeltaSeparated δ y) (j : Fin m) :
    δ ^ (m - 1 - j.1) * ((m - 1 - j.1).factorial : K) ≤
      ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ j < k), |y j - y k| := by
  have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ j < k), ((k.1 - j.1 : ℕ) : K) * δ ≤
      ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ j < k), |y j - y k| := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k hk ↦ ?_
    have hjk : j < k := (Finset.mem_filter.mp hk).2
    have hpos : 0 ≤ y k - y j := sub_nonneg.mpr (hmono hjk).le
    rw [abs_sub_comm, abs_of_nonneg hpos]
    exact strictMono_delta_sep_gap hmono hsep hjk.le
  refine le_trans ?_ h1
  have hcard : (Finset.univ.filter (fun k : Fin m ↦ j < k)).card = m - 1 - j.1 := by
    have hbij : Finset.univ.filter (fun k : Fin m ↦ j < k) =
        (Finset.range (m - 1 - j.1)).attach.image fun x ↦
          ⟨j.1 + 1 + x.1, by have := Finset.mem_range.mp x.2; omega⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hjk
        have hjk' : j.1 < k.1 := hjk
        refine ⟨k.1 - j.1 - 1, by omega, ?_⟩
        ext; dsimp; omega
      · rintro ⟨a, ha, rfl⟩
        exact Fin.lt_def.mpr (by dsimp; omega)
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := congr_arg Fin.val hab
      dsimp at this
      exact Subtype.ext (by omega)
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, mul_comm]
  gcongr
  have hfac : ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ j < k), ((k.1 - j.1 : ℕ) : K) =
      ∏ r ∈ Finset.range (m - 1 - j.1), ((r + 1 : ℕ) : K) := by
    refine Finset.prod_nbij'
      (fun k ↦ k.1 - j.1 - 1)
      (fun r ↦ if h : j.1 + 1 + r < m then ⟨j.1 + 1 + r, h⟩ else j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hjk : j.1 < k.1 := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_range]; omega
    · intro r hr
      have hrm : r < m - 1 - j.1 := Finset.mem_range.mp hr
      have hlt : j.1 + 1 + r < m := by omega
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      simp only [hlt, ↓reduceDIte]
      exact Fin.lt_def.mpr (by dsimp; omega)
    · intro k hk
      have hjk : j.1 < k.1 := (Finset.mem_filter.mp hk).2
      have hlt : j.1 + 1 + (k.1 - j.1 - 1) < m := by have := k.2; omega
      simp only [hlt, ↓reduceDIte]
      ext; dsimp; omega
    · intro r hr
      have hrm : r < m - 1 - j.1 := Finset.mem_range.mp hr
      have hlt : j.1 + 1 + r < m := by omega
      simp only [hlt, ↓reduceDIte]
      omega
    · intro k hk
      have hjk : j.1 < k.1 := (Finset.mem_filter.mp hk).2
      congr 1; omega
  rw [hfac]
  have hnat : ∏ r ∈ Finset.range (m - 1 - j.1), (r + 1) = (m - 1 - j.1).factorial := by
    induction (m - 1 - j.1) with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
  exact_mod_cast hnat.ge

/-- Master Lagrange reciprocal denominator bound for `d + 1` `δ`-separated nodes:
`∑ j, (∏_{k ≠ j} |x j - x k|)⁻¹ ≤ 2^d / (δ^d * d!)`. -/
theorem sum_inv_lagrange_denom_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {δ : K} (hδ : 0 < δ) {x : Fin (d + 1) → K} (hsep : IsDeltaSeparated δ x) :
    ∑ j : Fin (d + 1), (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹ ≤
      (2 : K) ^ d / (δ ^ d * (d.factorial : K)) := by
  let σ : Equiv.Perm (Fin (d + 1)) := Tuple.sort x
  let y : Fin (d + 1) → K := x ∘ σ
  have hinj : Function.Injective x := by
    intro a b hab
    by_contra hne
    have h := hsep a b hne
    rw [hab, sub_self, abs_zero] at h
    linarith
  have hy_mono : StrictMono y :=
    (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp σ.injective)
  have hy_sep : IsDeltaSeparated δ y := fun i j hij ↦ hsep (σ i) (σ j) (σ.injective.ne hij)
  have hreindex : ∑ j : Fin (d + 1), (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹ =
      ∑ j : Fin (d + 1), (∏ k ∈ Finset.univ.erase j, |y j - y k|)⁻¹ := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.prod_nbij' (fun k ↦ σ.symm k) (fun k ↦ σ k) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      exact fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
      exact σ.injective.ne hk
    · intro k _; simp
    · intro k _; simp
    · intro k _; simp [y]
  rw [hreindex]
  have hterm : ∀ j : Fin (d + 1),
      (∏ k ∈ Finset.univ.erase j, |y j - y k|)⁻¹ ≤
        (δ ^ d * (j.1.factorial : K) * ((d - j.1).factorial : K))⁻¹ := by
    intro j
    have hsplit : Finset.univ.erase j =
        Finset.univ.filter (fun k : Fin (d + 1) ↦ k < j) ∪
          Finset.univ.filter (fun k : Fin (d + 1) ↦ j < k) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_lt_or_gt (a := k) (b := j)
    have hdisj : Disjoint (Finset.univ.filter (fun k : Fin (d + 1) ↦ k < j))
        (Finset.univ.filter (fun k : Fin (d + 1) ↦ j < k)) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
    rw [hsplit, Finset.prod_union hdisj]
    have hlt := prod_lt_ge_pow_mul_factorial hδ.le hy_mono hy_sep j
    have hgt := prod_gt_ge_pow_mul_factorial hδ.le hy_mono hy_sep j
    have hd_sub : d + 1 - 1 - j.1 = d - j.1 := by omega
    rw [hd_sub] at hgt
    have hprod_ge : δ ^ d * (j.1.factorial : K) * ((d - j.1).factorial : K) ≤
        (∏ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ k < j), |y j - y k|) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ j < k), |y j - y k|) := by
      have hpow : δ ^ j.1 * δ ^ (d - j.1) = δ ^ d := by
        rw [← pow_add]; congr 1; omega
      calc δ ^ d * (j.1.factorial : K) * ((d - j.1).factorial : K)
          = (δ ^ j.1 * (j.1.factorial : K)) * (δ ^ (d - j.1) * ((d - j.1).factorial : K)) := by
            rw [← hpow]; ring
        _ ≤ _ := mul_le_mul hlt hgt (by positivity) (by positivity)
    have hpos : (0 : K) < δ ^ d * (j.1.factorial : K) * ((d - j.1).factorial : K) := by
      have hf1 : (0 : K) < j.1.factorial := by exact_mod_cast Nat.factorial_pos j.1
      have hf2 : (0 : K) < (d - j.1).factorial := by exact_mod_cast Nat.factorial_pos (d - j.1)
      positivity
    exact inv_anti₀ hpos hprod_ge
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  have hsum : ∑ j : Fin (d + 1), (δ ^ d * (j.1.factorial : K) * ((d - j.1).factorial : K))⁻¹ =
      (2 : K) ^ d / (δ ^ d * (d.factorial : K)) := by
    have hfac_d : (d.factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
    have hδ_pow : δ ^ d ≠ 0 := pow_ne_zero d hδ.ne'
    have hrew : ∀ j : Fin (d + 1),
        (δ ^ d * (j.1.factorial : K) * ((d - j.1).factorial : K))⁻¹ =
          (d.choose j.1 : K) / (δ ^ d * (d.factorial : K)) := by
      intro j
      have hjle : j.1 ≤ d := Nat.lt_succ_iff.mp j.2
      have hch : (d.choose j.1 : K) * (j.1.factorial : K) * ((d - j.1).factorial : K) =
          (d.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
      have hf1 : (j.1.factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j.1).ne'
      have hf2 : ((d - j.1).factorial : K) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (d - j.1)).ne'
      have hch_ne : (d.choose j.1 : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjle).ne'
      rw [← hch]
      field_simp [hδ_pow, hf1, hf2, hch_ne]
    simp_rw [hrew, ← Finset.sum_div]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (d.choose r : K))]
    exact_mod_cast Nat.sum_range_choose d
  exact hsum.le

/-- Any polynomial `p` of degree `≤ d` equals its Lagrange interpolant on `d + 1` distinct nodes. -/
theorem eval_eq_lagrange_sum {K : Type*} [Field K] {d : ℕ} {x : Fin (d + 1) → K}
    (hinj : Function.Injective x) {p : Polynomial K} (hp : p.natDegree ≤ d) (L : K) :
    p.eval L = ∑ j : Fin (d + 1),
      p.eval (x j) * ((∏ k ∈ Finset.univ.erase j, (L - x k)) /
        (∏ k ∈ Finset.univ.erase j, (x j - x k))) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le hp)
  have hinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin (d + 1)))) (v := x)
    (fun a _ b _ h ↦ hinj h) hdeg
  rw [Lagrange.interpolate_eq_sum] at hinterp
  have hev := congr_arg (Polynomial.evalRingHom L) hinterp
  rw [map_sum] at hev
  simp only [Polynomial.coe_evalRingHom] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X]
  ring

/-- Sharp discrete Remez inequality on a closed interval `[a, b]`:
if `x_0, …, x_d ∈ [a, b]` are `δ`-separated (`δ > 0`), `p` has degree `≤ d`, and `L ∈ [a, b]`,
then `|p(L)| ≤ (2 (b - a))^d / (δ^d d!) * M` where `M` bounds `|p(x_j)|`. -/
theorem modifiedRemez_Icc {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {a b δ M : K} (hδ : 0 < δ) (hM : 0 ≤ M)
    {x : Fin (d + 1) → K} (hx_mem : ∀ j, x j ∈ Set.Icc a b) (hsep : IsDeltaSeparated δ x)
    {p : Polynomial K} (hp : p.natDegree ≤ d) (hp_bound : ∀ j, |p.eval (x j)| ≤ M)
    {L : K} (hL : L ∈ Set.Icc a b) :
    |p.eval L| ≤ (2 * (b - a)) ^ d / (δ ^ d * (d.factorial : K)) * M := by
  have hinj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have h := hsep i j hne
    rw [hij, sub_self, abs_zero] at h
    linarith
  have hba : 0 ≤ b - a := sub_nonneg.mpr (le_trans hL.1 hL.2)
  rw [eval_eq_lagrange_sum hinj hp L]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : Fin (d + 1),
      |p.eval (x j) * ((∏ k ∈ Finset.univ.erase j, (L - x k)) /
        (∏ k ∈ Finset.univ.erase j, (x j - x k)))| ≤
      M * (b - a) ^ d * (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹ := by
    intro j
    rw [abs_mul, abs_div, Finset.abs_prod, Finset.abs_prod, div_eq_mul_inv]
    have hnum : ∏ k ∈ Finset.univ.erase j, |L - x k| ≤ (b - a) ^ d := by
      calc ∏ k ∈ Finset.univ.erase j, |L - x k|
          ≤ ∏ _k ∈ Finset.univ.erase j, (b - a) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
            rw [abs_le]
            exact ⟨by linarith [hL.1, (hx_mem k).2], by linarith [hL.2, (hx_mem k).1]⟩
        _ = (b - a) ^ (Finset.univ.erase j).card := Finset.prod_const _
        _ = (b - a) ^ d := by simp
    have hinv_nonneg : 0 ≤ (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹ :=
      inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    calc |p.eval (x j)| * ((∏ k ∈ Finset.univ.erase j, |L - x k|) *
            (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹)
        ≤ M * ((b - a) ^ d * (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹) := by
          gcongr
          exact hp_bound j
      _ = M * (b - a) ^ d * (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹ := by ring
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [← Finset.mul_sum]
  have hsum := sum_inv_lagrange_denom_le hδ hsep
  calc M * (b - a) ^ d * ∑ j : Fin (d + 1), (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹
      ≤ M * (b - a) ^ d * ((2 : K) ^ d / (δ ^ d * (d.factorial : K))) := by gcongr
    _ = (2 * (b - a)) ^ d / (δ ^ d * (d.factorial : K)) * M := by rw [mul_pow]; ring

/-- Discrete Remez inequality on the unit interval `[0, 1]`. -/
theorem modifiedRemez_unit {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {δ M : K} (hδ : 0 < δ) (hM : 0 ≤ M)
    {x : Fin (d + 1) → K} (hx_mem : ∀ j, x j ∈ Set.Icc (0 : K) 1) (hsep : IsDeltaSeparated δ x)
    {p : Polynomial K} (hp : p.natDegree ≤ d) (hp_bound : ∀ j, |p.eval (x j)| ≤ M)
    {L : K} (hL : L ∈ Set.Icc (0 : K) 1) :
    |p.eval L| ≤ (2 : K) ^ d / (δ ^ d * (d.factorial : K)) * M := by
  simpa using modifiedRemez_Icc hδ hM hx_mem hsep hp hp_bound hL

/-- Discrete Remez inequality on `[-1, 1]` with constant `4^d / (δ^d d!)`. -/
theorem modifiedRemez_neg_one_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {δ M : K} (hδ : 0 < δ) (hM : 0 ≤ M)
    {x : Fin (d + 1) → K} (hx_mem : ∀ j, x j ∈ Set.Icc (-1 : K) 1) (hsep : IsDeltaSeparated δ x)
    {p : Polynomial K} (hp : p.natDegree ≤ d) (hp_bound : ∀ j, |p.eval (x j)| ≤ M)
    {L : K} (hL : L ∈ Set.Icc (-1 : K) 1) :
    |p.eval L| ≤ (4 : K) ^ d / (δ ^ d * (d.factorial : K)) * M := by
  have h := modifiedRemez_Icc hδ hM hx_mem hsep hp hp_bound hL
  norm_num at h
  exact h

/-- Discrete Remez extrapolation inequality: if `x_0, …, x_d ∈ [0, b]` are `δ`-separated (`δ > 0`),
`p` has degree `≤ d` (`d ≥ 1`), and `L ≥ b`, then `|p(L)| ≤ (e² (δ d)⁻¹ L)^d * M`. -/
theorem discreteRemez {d : ℕ} (hd : 1 ≤ d) {b δ L M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hLb : b ≤ L)
    {x : Fin (d + 1) → ℝ} (hx_mem : ∀ j, x j ∈ Set.Icc (0 : ℝ) b) (hsep : IsDeltaSeparated δ x)
    {p : Polynomial ℝ} (hp : p.natDegree ≤ d) (hp_bound : ∀ j, |p.eval (x j)| ≤ M) :
    |p.eval L| ≤ (Real.exp 1 ^ 2 * (δ * (d : ℝ))⁻¹ * L) ^ d * M := by
  have hb0 : 0 ≤ b := le_trans (hx_mem 0).1 (hx_mem 0).2
  have hL0 : 0 ≤ L := le_trans hb0 hLb
  have hxL : ∀ j, x j ∈ Set.Icc (0 : ℝ) L := fun j ↦ ⟨(hx_mem j).1, le_trans (hx_mem j).2 hLb⟩
  have hmod := modifiedRemez_Icc hδ hM hxL hsep hp hp_bound ⟨hL0, le_refl L⟩
  simp only [sub_zero] at hmod
  refine hmod.trans ?_
  gcongr
  have hfac := div_exp_pow_le_factorial d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hpos_den : (0 : ℝ) < δ ^ d * ((d : ℝ) / Real.exp 1) ^ d := by positivity
  calc (2 * L) ^ d / (δ ^ d * (d.factorial : ℝ))
      ≤ (2 * L) ^ d / (δ ^ d * ((d : ℝ) / Real.exp 1) ^ d) := by gcongr
    _ = (2 * Real.exp 1 * (δ * (d : ℝ))⁻¹ * L) ^ d := by
        have hδ0 : δ ≠ 0 := hδ.ne'
        have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
        have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        rw [← mul_pow, ← div_pow]
        congr 1
        field_simp [hδ0, hd0, he0]
    _ ≤ (Real.exp 1 ^ 2 * (δ * (d : ℝ))⁻¹ * L) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h2ee : 2 * Real.exp 1 ≤ Real.exp 1 ^ 2 := by nlinarith [Real.exp_pos 1]
        gcongr

/-- Exact Lagrange identity for the degree-`d` coefficient of a degree-`≤ d` polynomial. -/
private theorem coeff_eq_sum_lagrange_div {K : Type*} [Field K] {d : ℕ} {x : Fin (d + 1) → K}
    (hinj : Function.Injective x) {p : Polynomial K} (hp : p.natDegree ≤ d) :
    p.coeff d = ∑ j : Fin (d + 1), p.eval (x j) / ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast Nat.lt_succ_of_le hp)
  have h := Lagrange.coeff_eq_sum (s := (Finset.univ : Finset (Fin (d + 1)))) (v := x)
    (fun a _ b _ h ↦ hinj h) hdeg
  simpa using h

/-- Factorial leading-coefficient lower bound: for any monic polynomial `p` of degree `d` and
`d + 1` `δ`-separated nodes `x`, some node satisfies `|p(x j)| ≥ δ^d * d! / 2^d`. -/
theorem exists_eval_ge_leadingCoeff_factorial {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {δ : K} (hδ : 0 < δ) {x : Fin (d + 1) → K}
    (hsep : IsDeltaSeparated δ x) {p : Polynomial K} (hmonic : p.Monic) (hdeg : p.natDegree = d) :
    ∃ j : Fin (d + 1), δ ^ d * (d.factorial : K) / (2 : K) ^ d ≤ |p.eval (x j)| := by
  by_contra h
  push Not at h
  have hinj : Function.Injective x := by
    intro a b hab
    by_contra hne
    have hs := hsep a b hne
    rw [hab, sub_self, abs_zero] at hs
    linarith
  have h1 : (1 : K) = ∑ j : Fin (d + 1),
      p.eval (x j) / ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
    rw [← coeff_eq_sum_lagrange_div hinj hdeg.le, ← hdeg, ← Polynomial.leadingCoeff,
      hmonic.leadingCoeff]
  have hstrict : (1 : K) < 1 := by
    calc (1 : K) = |∑ j : Fin (d + 1), p.eval (x j) /
            ∏ k ∈ Finset.univ.erase j, (x j - x k)| := by rw [← h1, abs_one]
      _ ≤ ∑ j : Fin (d + 1), |p.eval (x j) /
            ∏ k ∈ Finset.univ.erase j, (x j - x k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin (d + 1), |p.eval (x j)| *
            (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_div, Finset.abs_prod, div_eq_mul_inv]
      _ < ∑ j : Fin (d + 1), (δ ^ d * (d.factorial : K) / (2 : K) ^ d) *
            (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹ := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
          have hden_pos : (0 : K) < ∏ k ∈ Finset.univ.erase j, |x j - x k| :=
            Finset.prod_pos fun k hk ↦ abs_pos.mpr (sub_ne_zero.mpr
              (hinj.ne (Finset.ne_of_mem_erase hk).symm))
          exact mul_lt_mul_of_pos_right (h j) (inv_pos.mpr hden_pos)
      _ = (δ ^ d * (d.factorial : K) / (2 : K) ^ d) *
            ∑ j : Fin (d + 1), (∏ k ∈ Finset.univ.erase j, |x j - x k|)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (δ ^ d * (d.factorial : K) / (2 : K) ^ d) *
            ((2 : K) ^ d / (δ ^ d * (d.factorial : K))) := by
          have hpos : (0 : K) ≤ δ ^ d * (d.factorial : K) / (2 : K) ^ d := by
            have hf : (0 : K) < d.factorial := by exact_mod_cast Nat.factorial_pos d
            positivity
          exact mul_le_mul_of_nonneg_left (sum_inv_lagrange_denom_le hδ hsep) hpos
      _ = 1 := by
          have hf : (d.factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
          have hδ0 : δ ^ d ≠ 0 := pow_ne_zero d hδ.ne'
          field_simp [hf, hδ0]
  exact lt_irrefl _ hstrict

/-- Basic leading-coefficient lower bound: for any monic polynomial `p` of degree `d` and `d + 1`
`δ`-separated nodes `x`, some node satisfies `|p(x j)| ≥ δ^d / (d + 1)`. -/
theorem exists_eval_ge_leadingCoeff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : ℕ} {δ : K} (hδ : 0 < δ) {x : Fin (d + 1) → K} (hsep : IsDeltaSeparated δ x)
    {p : Polynomial K} (hmonic : p.Monic) (hdeg : p.natDegree = d) :
    ∃ j : Fin (d + 1), δ ^ d / ((d + 1 : ℕ) : K) ≤ |p.eval (x j)| := by
  by_contra h
  push Not at h
  have hinj : Function.Injective x := by
    intro a b hab
    by_contra hne
    have hs := hsep a b hne
    rw [hab, sub_self, abs_zero] at hs
    linarith
  have h1 : (1 : K) = ∑ j : Fin (d + 1),
      p.eval (x j) / ∏ k ∈ Finset.univ.erase j, (x j - x k) := by
    rw [← coeff_eq_sum_lagrange_div hinj hdeg.le, ← hdeg, ← Polynomial.leadingCoeff,
      hmonic.leadingCoeff]
  have hstrict : (1 : K) < 1 := by
    calc (1 : K) = |∑ j : Fin (d + 1), p.eval (x j) /
            ∏ k ∈ Finset.univ.erase j, (x j - x k)| := by rw [← h1, abs_one]
      _ ≤ ∑ j : Fin (d + 1), |p.eval (x j)| /
            ∏ k ∈ Finset.univ.erase j, |x j - x k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [abs_div, Finset.abs_prod]
      _ ≤ ∑ j : Fin (d + 1), |p.eval (x j)| / δ ^ d := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hden : δ ^ d ≤ ∏ k ∈ Finset.univ.erase j, |x j - x k| := by
            calc δ ^ d = ∏ _k ∈ Finset.univ.erase j, δ := by simp
              _ ≤ ∏ k ∈ Finset.univ.erase j, |x j - x k| :=
                Finset.prod_le_prod₀ (fun _ _ ↦ hδ.le) fun k hk ↦
                  hsep j k (Finset.ne_of_mem_erase hk).symm
          exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ d) hden
      _ < ∑ _j : Fin (d + 1), (δ ^ d / ((d + 1 : ℕ) : K)) / δ ^ d := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
          exact div_lt_div_of_pos_right (h j) (pow_pos hδ d)
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hδ0 : δ ^ d ≠ 0 := pow_ne_zero d hδ.ne'
          have hd0 : ((d + 1 : ℕ) : K) ≠ 0 := by positivity
          field_simp [hδ0, hd0]
  exact lt_irrefl _ hstrict

end CslibFrontier.Code
