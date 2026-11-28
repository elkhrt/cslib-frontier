module

public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudorandom Generators for Low-Degree $\mathrm{GF}[2]$ Polynomials via Small-Bias Sums

This module formalizes the sum-of-small-bias pseudorandom generator for low-degree Boolean
polynomials over $\mathrm{GF}[2]$:

1. **Sum of $d$ independent $\delta$-biased distributions fools degree-$\le d$ polynomials**:
   For $d \ge 1$, if $G_1, \dots, G_d$ are independent $\delta$-biased distributions on
   $\{0, 1\}^n$ ($0 \le \delta \le 1$), then for every degree-$\le d$ Boolean polynomial
   $P \in \mathrm{lowDegree}(\mathrm{Bool}, \iota, d)$,
   $$|\mathbb{E}[(-1)^{P(G_1 + \dots + G_d)}] - \mathbb{E}_U[(-1)^{P(U)}]| \le
     4 \delta^{1 / 2^{d - 1}},$$
   and consequently
   $$|\Pr[P(U) = 0] - \Pr[P(G_1 + \dots + G_d) = 0]| \le 2 \delta^{1 / 2^{d - 1}}.$$
2. **Explicit uniform polynomial-time construction (`violaMasks`)**: Taking the $d$-fold
   coordinatewise XOR of the uniform polynomial-time small-bias sample table
   `Cslib.BitString.poweringMasks` yields, for every fixed constant $d \ge 1$, a polynomial-time
   pseudorandom generator with seed length
   $2 d (\lfloor \log_2 \max(1, n k) \rfloor + 1) = O(d \log n + d 2^d \log(1 / \varepsilon))$
   fooling every degree-$\le d$ polynomial within error $\varepsilon$.

## Main definitions

* `CslibFrontier.BitString.Viola.pmfExpect`, `CslibFrontier.BitString.Viola.xorSum`,
  `CslibFrontier.BitString.Viola.xorSumFin`: finite-support PMF expectations and independent
  coordinatewise XOR sums on the Boolean cube.
* `CslibFrontier.BitString.Viola.violaMasks`, `CslibFrontier.BitString.Viola.violaSeedLength`:
  explicit polynomial-time $d$-fold small-bias sample space and seed length.

## Main results

* `CslibFrontier.BitString.Viola.abs_expect_signVal_xorSumFin_sub_le`: bias bound for the XOR
  sum of $d$ independent $\delta$-biased distributions on degree-$\le d$ Boolean polynomials.
* `CslibFrontier.BitString.Viola.abs_prob_zero_xorSumFin_sub_le`,
  `CslibFrontier.BitString.Viola.abs_prob_one_xorSumFin_sub_le`: probability-of-zero and
  probability-of-one forms of the fooling bound.
* `CslibFrontier.BitString.Viola.violaMasks_polyTime`: native multi-tape Turing machine
  polynomial-time computability of the explicit sample space for every fixed $d$.
* `CslibFrontier.BitString.Viola.violaMasks_fools_lowDegree`,
  `CslibFrontier.BitString.Viola.violaPRG_exists`: explicit uniform polynomial-time PRG fooling
  all degree-$\le d$ Boolean polynomials within any $\varepsilon > 0$.
-/

public section

namespace CslibFrontier.BitString.Viola

open Finset Cslib Cslib.BitString Cslib.Probability.PMF Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Finite-support PMF expectations and independent XOR sums -/

section XORExpectation

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- Real-valued expectation of `f` under a PMF `X` on a finite type. -/
noncomputable def pmfExpect (X : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a, (X a).toReal * f a

/-- Expectation of a constant function under a finite-support PMF. -/
theorem pmfExpect_const (X : PMF α) (c : ℝ) : pmfExpect X (fun _ => c) = c := by
  simp only [pmfExpect, ← sum_mul, sum_toReal, one_mul]

/-- Additivity of finite-support PMF expectation. -/
theorem pmfExpect_add (X : PMF α) (f g : α → ℝ) :
    pmfExpect X (fun a => f a + g a) = pmfExpect X f + pmfExpect X g := by
  simp only [pmfExpect, mul_add, sum_add_distrib]

/-- Linearity of finite-support PMF expectation with respect to subtraction. -/
theorem pmfExpect_sub (X : PMF α) (f g : α → ℝ) :
    pmfExpect X (fun a => f a - g a) = pmfExpect X f - pmfExpect X g := by
  simp only [pmfExpect, mul_sub, sum_sub_distrib]

/-- Scalar homogeneity of finite-support PMF expectation. -/
theorem pmfExpect_const_mul (X : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect X (fun a => c * f a) = c * pmfExpect X f := by
  simp only [pmfExpect, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- Monotonicity of finite-support PMF expectation. -/
theorem pmfExpect_mono {X : PMF α} {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    pmfExpect X f ≤ pmfExpect X g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- Pushforward formula for finite-support PMF expectation. -/
theorem pmfExpect_map {β : Type*} [Fintype β] (X : PMF α) (g : α → β) (f : β → ℝ) :
    pmfExpect (X.map g) f = pmfExpect X (fun a => f (g a)) :=
  sum_map_mul X g f

/-- Expectation under the uniform distribution equals the uniform average. -/
theorem pmfExpect_uniformOfFintype [Nonempty α] (f : α → ℝ) :
    pmfExpect (uniformOfFintype α) f = 𝔼 a, f a := by
  rw [pmfExpect, Fintype.expect_eq_sum_div_card, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Cauchy–Schwarz / Jensen's inequality for finite PMF expectations. -/
theorem sq_pmfExpect_le (X : PMF α) (f : α → ℝ) :
    pmfExpect X f ^ 2 ≤ pmfExpect X (fun a => f a ^ 2) := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ
    (fun a => Real.sqrt (X a).toReal)
    (fun a => Real.sqrt (X a).toReal * f a)
  have hL : ∑ a : α, Real.sqrt (X a).toReal * (Real.sqrt (X a).toReal * f a) = pmfExpect X f := by
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  have hR1 : ∑ a : α, Real.sqrt (X a).toReal ^ 2 = 1 := by
    calc ∑ a : α, Real.sqrt (X a).toReal ^ 2
        = ∑ a : α, (X a).toReal := sum_congr rfl fun a _ => Real.sq_sqrt ENNReal.toReal_nonneg
      _ = 1 := sum_toReal X
  have hR2 : ∑ a : α, (Real.sqrt (X a).toReal * f a) ^ 2 = pmfExpect X (fun a => f a ^ 2) := by
    refine sum_congr rfl fun a _ => ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hL, hR1, hR2, one_mul] at h1
  exact h1

/-- Independent coordinatewise XOR sum of two distributions on `ι → Bool`. -/
noncomputable def xorSum (X Y : PMF (ι → Bool)) : PMF (ι → Bool) :=
  X.bind fun x => Y.map fun y => x + y

/-- Iterated expectation formula for an independent XOR sum. -/
theorem pmfExpect_xorSum (X Y : PMF (ι → Bool)) (f : (ι → Bool) → ℝ) :
    pmfExpect (xorSum X Y) f = pmfExpect X (fun x => pmfExpect Y (fun y => f (x + y))) := by
  unfold xorSum pmfExpect
  have hbind (z : ι → Bool) :
      ((X.bind fun x => Y.map fun y => x + y) z).toReal =
        ∑ x : ι → Bool, (X x).toReal * ∑ y : ι → Bool, if z = x + y then (Y y).toReal else 0 := by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (X.apply_ne_top x) (PMF.apply_ne_top _ _))]
    refine sum_congr rfl fun x _ => ?_
    rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun y _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  simp_rw [hbind, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_ite_eq']
  simp

/-- Independent coordinatewise XOR sum of `d` distributions on `ι → Bool`. -/
noncomputable def xorSumFin : ∀ d : ℕ, (Fin d → PMF (ι → Bool)) → PMF (ι → Bool)
  | 0, _ => PMF.pure 0
  | d + 1, G => xorSum (xorSumFin d (fun i => G i.castSucc)) (G (Fin.last d))

/-- Expectation under a 1-fold XOR sum reduces to the single distribution. -/
theorem pmfExpect_xorSumFin_one (G : Fin 1 → PMF (ι → Bool)) (f : (ι → Bool) → ℝ) :
    pmfExpect (xorSumFin 1 G) f = pmfExpect (G 0) f := by
  rw [xorSumFin, pmfExpect_xorSum]
  simp only [xorSumFin, pmfExpect]
  rw [sum_eq_single (0 : ι → Bool) (fun x _ hx => by simp [PMF.pure_apply, hx])
    (fun h => absurd (mem_univ _) h)]
  simp [Fin.last]

/-! ### Discrete derivative drops Boolean polynomial degree -/

omit [Fintype ι] [DecidableEq ι] in
/-- For any Boolean polynomial `P` of degree at most `d + 1` and any shifts `y, z`, the difference
`x ↦ P (x + y) + P (x + z)` has degree at most `d`. -/
theorem shift_add_mem_lowDegree {d : ℕ} {P : (ι → Bool) → Bool}
    (hP : P ∈ lowDegree Bool ι (d + 1)) (y z : ι → Bool) :
    (fun x => P (x + y) + P (x + z)) ∈ lowDegree Bool ι d := by
  classical
  let L : ((ι → Bool) → Bool) →ₗ[Bool] ((ι → Bool) → Bool) :=
    { toFun := fun f x => f (x + y) + f (x + z)
      map_add' := fun f g => funext fun x => by
        simp only [Pi.add_apply]; abel
      map_smul' := fun c f => funext fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add] }
  have hlin : lowDegree Bool ι (d + 1) ≤ (lowDegree Bool ι d).comap L := by
    rw [lowDegree, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    change (fun x : ι → Bool => monomial Bool S (x + y) + monomial Bool S (x + z)) ∈
      lowDegree Bool ι d
    have hexpand (w : ι → Bool) (x : ι → Bool) :
        monomial Bool S (x + w) =
          monomial Bool S x +
            ∑ T ∈ S.powerset.erase S, (∏ i ∈ S \ T, w i) * monomial Bool T x := by
      have hprod : monomial Bool S (x + w) =
          ∑ T ∈ S.powerset, (∏ i ∈ T, x i) * (∏ i ∈ S \ T, w i) := by
        simp only [monomial, bitVal, Pi.add_apply]
        have hbit : ∀ i ∈ S, (if x i + w i = true then (1 : Bool) else 0) = x i + w i :=
          fun i _ => by cases x i + w i <;> rfl
        rw [prod_congr rfl hbit, prod_add]
      rw [hprod, ← add_sum_erase _ _ (mem_powerset_self S)]
      congr 1
      · simp only [sdiff_self, bot_eq_empty, monomial, bitVal]
        have hpe : (∏ i ∈ (∅ : Finset ι), w i) = 1 := prod_empty
        rw [hpe, mul_one]
        exact (prod_congr rfl fun i _ => by cases x i <;> rfl).symm
      · refine sum_congr rfl fun T _ => ?_
        rw [mul_comm]
        congr 1
        simp only [monomial, bitVal]
        exact (prod_congr rfl fun i _ => by cases x i <;> rfl).symm
    have hdiff : (fun x : ι → Bool => monomial Bool S (x + y) + monomial Bool S (x + z)) =
        ∑ T ∈ S.powerset.erase S,
          ((∏ i ∈ S \ T, y i) + (∏ i ∈ S \ T, z i)) • monomial Bool T := by
      funext x
      rw [hexpand y x, hexpand z x]
      have hcancel : monomial Bool S x +
            (∑ T ∈ S.powerset.erase S, (∏ i ∈ S \ T, y i) * monomial Bool T x) +
          (monomial Bool S x +
            ∑ T ∈ S.powerset.erase S, (∏ i ∈ S \ T, z i) * monomial Bool T x) =
          ∑ T ∈ S.powerset.erase S,
            ((∏ i ∈ S \ T, y i) + (∏ i ∈ S \ T, z i)) * monomial Bool T x := by
        have hsymm (a b c : Bool) : (a + b) + (a + c) = b + c := by
          cases a <;> cases b <;> cases c <;> decide
        rw [hsymm, ← sum_add_distrib]
        exact sum_congr rfl fun T _ => (add_mul _ _ _).symm
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcancel
    rw [hdiff]
    refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ (monomial_mem_lowDegree ?_)
    have hss : T ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 (mem_of_mem_erase hT),
      ne_of_mem_erase hT⟩
    have hlt := card_lt_card hss
    have hS_le : #S ≤ d + 1 := hS
    omega
  exact hlin hP

/-! ### Base case ($d = 1$) and inductive fooling step -/

omit [Fintype ι] [DecidableEq ι] in
/-- Every degree-$\le 1$ Boolean function equals `c + parityOn S` for some constant `c` and
coordinate set `S`. -/
theorem exists_eq_add_parityOn_of_mem_lowDegree_one [Finite ι] {P : (ι → Bool) → Bool}
    (hP : P ∈ lowDegree Bool ι 1) :
    ∃ (c : Bool) (S : Finset ι), ∀ x, P x = c + parityOn S x := by
  have := Fintype.ofFinite ι
  classical
  let μ := subsetMobius (fun T => P fun i => decide (i ∈ T))
  refine ⟨μ ∅, univ.filter (fun i => μ {i} = true), fun x => ?_⟩
  have hexp := congrFun (eq_sum_subsetMobius_smul_monomial P) x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp
  rw [hexp, parityOn_eq_sum]
  have hsplit : ∑ T : Finset ι, μ T * monomial Bool T x =
      μ ∅ * monomial Bool ∅ x + ∑ T ∈ univ.filter (fun T : Finset ι => #T = 1),
        μ T * monomial Bool T x := by
    rw [← sum_filter_add_sum_filter_not univ (fun T : Finset ι => #T ≤ 1)]
    have hgt : ∑ T ∈ univ.filter (fun T : Finset ι => ¬#T ≤ 1), μ T * monomial Bool T x = 0 :=
      sum_eq_zero fun T hT => by
        dsimp only [μ]
        rw [subsetMobius_eq_zero_of_mem_lowDegree hP (by have := (mem_filter.1 hT).2; omega),
          zero_mul]
    rw [hgt, add_zero, ← sum_filter_add_sum_filter_not _ (fun T : Finset ι => #T = 0)]
    congr 1
    · have h0 : (univ.filter (fun T : Finset ι => #T ≤ 1)).filter (fun T => #T = 0) = {∅} := by
        ext T
        simp only [mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero]
        constructor
        · exact fun h => h.2
        · rintro rfl; simp
      rw [h0, sum_singleton]
    · refine sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [mem_filter, mem_univ, true_and]
      omega
  rw [hsplit, monomial_empty, Pi.one_apply, mul_one]
  congr 1
  have hsing : univ.filter (fun T : Finset ι => #T = 1) =
    univ.image (fun i : ι => ({i} : Finset ι)) := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_image, card_eq_one]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
  rw [hsing, sum_image (fun a _ b _ hab => singleton_injective hab), sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [monomial_singleton]
  dsimp only
  cases μ {i} <;> cases x i <;> decide

/-- Base case $d = 1$: a $\delta$-biased distribution fools every degree-$\le 1$ Boolean polynomial
within $\delta$ in $\pm 1$ expectation. -/
theorem abs_expect_signVal_sub_le_of_lowDegree_one {δ : ℝ} (hδ : 0 ≤ δ) {Y : PMF (ι → Bool)}
    (hY : IsSmallBias δ Y) {P : (ι → Bool) → Bool} (hP : P ∈ lowDegree Bool ι 1) :
    |pmfExpect Y (fun x => signVal (P x)) - 𝔼 x, signVal (P x)| ≤ δ := by
  obtain ⟨c, S, hPS⟩ := exists_eq_add_parityOn_of_mem_lowDegree_one hP
  have hsign (x : ι → Bool) : signVal (P x) = signVal c * chi ℝ S x := by
    rw [hPS x, Bool.add_eq_xor, signVal_xor, chi_eq_signVal_parityOn]
  simp_rw [hsign, pmfExpect_const_mul, ← mul_expect, expect_chi]
  change |signVal c * bias Y S - signVal c * if S = ∅ then 1 else 0| ≤ δ
  by_cases hS : S = ∅
  · subst hS
    simp [hδ]
  · simp only [hS, ↓reduceIte, mul_zero, sub_zero, abs_mul, abs_signVal, one_mul]
    exact hY S (nonempty_iff_ne_empty.2 hS)

/-- Inductive degree-lifting step: if `X` fools degree-$\le d$ polynomials within `η` and
`Y` is `δ`-biased, then `xorSum X Y` fools degree-$\le (d + 1)$ polynomials within
`√(δ ^ 2 + 3 * η)` in $\pm 1$ expectation. -/
theorem sq_expect_signVal_xorSum_sub_le {d : ℕ} {η δ : ℝ} {X Y : PMF (ι → Bool)}
    (hX : ∀ Q : (ι → Bool) → Bool, Q ∈ lowDegree Bool ι d →
      |pmfExpect X (fun x => signVal (Q x)) - 𝔼 u, signVal (Q u)| ≤ η)
    (hY : IsSmallBias δ Y)
    {P : (ι → Bool) → Bool} (hP : P ∈ lowDegree Bool ι (d + 1)) :
    (pmfExpect (xorSum X Y) (fun z => signVal (P z)) - 𝔼 u, signVal (P u)) ^ 2 ≤
      δ ^ 2 + 3 * η := by
  set f : (ι → Bool) → ℝ := fun x => signVal (P x)
  set E₁ : ℝ := pmfExpect (xorSum X Y) f
  set E₀ : ℝ := 𝔼 u, f u
  have hderiv (y z : ι → Bool) :
      |pmfExpect X (fun x => f (x + y) * f (x + z)) - 𝔼 u, f (u + y) * f (u + z)| ≤ η := by
    have hmul (x : ι → Bool) : f (x + y) * f (x + z) = signVal (P (x + y) + P (x + z)) := by
      simp [f, Bool.add_eq_xor]
    simp_rw [hmul]
    exact hX _ (shift_add_mem_lowDegree hP y z)
  have hA : E₁ ^ 2 ≤ E₀ ^ 2 + δ ^ 2 + η := by
    have hcs : E₁ ^ 2 ≤ pmfExpect X (fun x => pmfExpect Y (fun y => f (x + y)) ^ 2) := by
      rw [show E₁ = pmfExpect X (fun x => pmfExpect Y (fun y => f (x + y))) from
        pmfExpect_xorSum X Y f]
      exact sq_pmfExpect_le X _
    have hfub : pmfExpect X (fun x => pmfExpect Y (fun y => f (x + y)) ^ 2) =
        pmfExpect Y (fun y => pmfExpect Y (fun y' =>
          pmfExpect X (fun x => f (x + y) * f (x + y')))) := by
      simp only [pmfExpect, sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y' _ => ?_
      refine sum_congr rfl fun x _ => by ring
    have hstep1 : pmfExpect Y (fun y => pmfExpect Y (fun y' =>
          pmfExpect X (fun x => f (x + y) * f (x + y')))) ≤
        pmfExpect Y (fun y => pmfExpect Y (fun y' =>
          (𝔼 u, f (u + y) * f (u + y')) + η)) :=
      pmfExpect_mono fun y => pmfExpect_mono fun y' => by
        linarith [(abs_le.1 (hderiv y y')).2]
    have hplanch (y y' : ι → Bool) :
        (𝔼 u, f (u + y) * f (u + y')) =
          ∑ S : Finset ι, fourierCoeff f S ^ 2 * (chi ℝ S y * chi ℝ S y') := by
      rw [expect_mul_eq_sum_fourierCoeff_mul]
      refine sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_comp_add, fourierCoeff_comp_add]
      ring
    have havgY : pmfExpect Y (fun y => pmfExpect Y (fun y' => 𝔼 u, f (u + y) * f (u + y'))) =
        ∑ S : Finset ι, fourierCoeff f S ^ 2 * bias Y S ^ 2 := by
      simp_rw [hplanch]
      simp only [pmfExpect, mul_sum]
      conv_lhs =>
        arg 2; ext y
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      have hcomm : ∑ y, (Y y).toReal * ∑ y', (Y y').toReal *
            (fourierCoeff f S ^ 2 * (chi ℝ S y * chi ℝ S y')) =
          fourierCoeff f S ^ 2 * (∑ y, (Y y).toReal * chi ℝ S y) *
            (∑ y', (Y y').toReal * chi ℝ S y') := by
        simp only [mul_sum, sum_mul]
        refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by ring
      calc ∑ y, ∑ y', (Y y).toReal * ((Y y').toReal *
              (fourierCoeff f S ^ 2 * (chi ℝ S y * chi ℝ S y')))
          = ∑ y, (Y y).toReal * ∑ y', (Y y').toReal *
              (fourierCoeff f S ^ 2 * (chi ℝ S y * chi ℝ S y')) :=
            sum_congr rfl fun y _ => by rw [mul_sum]
        _ = fourierCoeff f S ^ 2 * (∑ y, (Y y).toReal * chi ℝ S y) *
              (∑ y', (Y y').toReal * chi ℝ S y') := hcomm
        _ = fourierCoeff f S ^ 2 * bias Y S ^ 2 := by unfold bias; ring
    have hparseval : ∑ S : Finset ι, fourierCoeff f S ^ 2 * bias Y S ^ 2 ≤ E₀ ^ 2 + δ ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ (∅ : Finset ι)), fourierCoeff_empty, bias_empty,
        one_pow, mul_one]
      have hrest : ∑ S ∈ univ.erase ∅, fourierCoeff f S ^ 2 * bias Y S ^ 2 ≤
          ∑ S : Finset ι, fourierCoeff f S ^ 2 * δ ^ 2 := by
        refine (sum_le_sum fun S hS => ?_).trans
          (sum_le_univ_sum_of_nonneg fun S => mul_nonneg (sq_nonneg _) (sq_nonneg _))
        have hne : S.Nonempty := nonempty_iff_ne_empty.2 (ne_of_mem_erase hS)
        have hb := hY S hne
        have hsq : bias Y S ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs (bias Y S)]
          exact sq_le_sq' (by linarith [abs_nonneg (bias Y S)]) hb
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      rw [← sum_mul, sum_fourierCoeff_sq_signVal P, one_mul] at hrest
      linarith
    simp_rw [pmfExpect_add, pmfExpect_const] at hstep1
    linarith
  have hB : E₀ ^ 2 - E₁ * E₀ ≤ η := by
    have htrans (x : ι → Bool) : (𝔼 u, f (x + u)) = E₀ :=
      Fintype.expect_equiv (Equiv.addLeft x) (fun u => f (x + u)) f (fun _ => rfl)
    have htransR (y : ι → Bool) : (𝔼 u, f (u + y)) = E₀ :=
      Fintype.expect_equiv (Equiv.addRight y) (fun u => f (u + y)) f (fun _ => rfl)
    have hE1E0 : E₁ * E₀ =
        pmfExpect Y (fun y => 𝔼 u, pmfExpect X (fun x => f (x + y) * f (x + u))) := by
      rw [show E₁ = pmfExpect X (fun x => pmfExpect Y (fun y => f (x + y))) from
        pmfExpect_xorSum X Y f]
      simp only [pmfExpect, sum_mul, Fintype.expect_eq_sum_div_card]
      calc ∑ x, (X x).toReal * (∑ y, (Y y).toReal * f (x + y)) * E₀
          = ∑ x, ∑ y, (X x).toReal * ((Y y).toReal * (f (x + y) * 𝔼 u, f (x + u))) := by
            refine sum_congr rfl fun x _ => ?_
            rw [mul_sum, sum_mul]
            refine sum_congr rfl fun y _ => ?_
            rw [htrans x]; ring
        _ = ∑ y, (Y y).toReal * ((∑ u, ∑ x, (X x).toReal * (f (x + y) * f (x + u))) /
              (Fintype.card (ι → Bool) : ℝ)) := by
            rw [sum_comm]
            refine sum_congr rfl fun y _ => ?_
            simp_rw [Fintype.expect_eq_sum_div_card, mul_div_assoc', mul_sum, ← sum_div]
            rw [sum_comm]
            congr 1
            refine sum_congr rfl fun u _ => ?_
            refine sum_congr rfl fun x _ => by ring
    have hstep2 : pmfExpect Y (fun y => 𝔼 u, ((𝔼 u', f (u' + y) * f (u' + u)) - η)) ≤
        pmfExpect Y (fun y => 𝔼 u, pmfExpect X (fun x => f (x + y) * f (x + u))) :=
      pmfExpect_mono fun y => Finset.expect_le_expect fun u _ => by
        linarith [(abs_le.1 (hderiv y u)).1]
    have hdouble (y : ι → Bool) : (𝔼 u, 𝔼 u', f (u' + y) * f (u' + u)) = E₀ ^ 2 := by
      rw [expect_comm]
      simp_rw [← mul_expect, htrans, ← expect_mul, htransR, sq]
    have hlhs :
        pmfExpect Y (fun y => 𝔼 u, ((𝔼 u', f (u' + y) * f (u' + u)) - η)) = E₀ ^ 2 - η := by
      simp_rw [expect_sub_distrib, Fintype.expect_const, hdouble, pmfExpect_const]
    linarith
  have halg : (E₁ - E₀) ^ 2 = (E₁ ^ 2 - E₀ ^ 2) + 2 * (E₀ ^ 2 - E₁ * E₀) := by ring
  linarith

/-- The independent XOR sum of $d \ge 1$ $\delta$-biased distributions ($0 \le \delta \le 1$)
fools every degree-$\le d$ Boolean polynomial within error $4 \delta^{1 / 2^{d - 1}}$ in $\pm 1$
expectation. -/
theorem abs_expect_signVal_xorSumFin_sub_le :
    ∀ (d : ℕ), 1 ≤ d → ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
      ∀ (G : Fin d → PMF (ι → Bool)), (∀ i, IsSmallBias δ (G i)) →
      ∀ (P : (ι → Bool) → Bool), P ∈ lowDegree Bool ι d →
        |pmfExpect (xorSumFin d G) (fun z => signVal (P z)) - 𝔼 u, signVal (P u)| ≤
          4 * δ ^ ((1 / 2 : ℝ) ^ (d - 1))
  | 0, hd, _, _, _, _, _, _, _ => by omega
  | 1, _, δ, hδ0, _, G, hG, P, hP => by
    rw [pmfExpect_xorSumFin_one]
    have h1 := abs_expect_signVal_sub_le_of_lowDegree_one hδ0 (hG 0) hP
    simp only [Nat.sub_self, pow_zero, Real.rpow_one]
    linarith
  | d + 2, _, δ, hδ0, hδ1, G, hG, P, hP => by
    have ih := abs_expect_signVal_xorSumFin_sub_le (d + 1) (by omega) hδ0 hδ1
      (fun i => G i.castSucc) (fun i => hG i.castSucc)
    have hsq := sq_expect_signVal_xorSum_sub_le ih (hG (Fin.last (d + 1))) hP
    set r : ℝ := (1 / 2 : ℝ) ^ d
    have hr_le : r ≤ 2 := by
      have : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hδ_pow : δ ^ (2 : ℝ) ≤ δ ^ r := by
      rcases eq_or_lt_of_le hδ0 with rfl | hpos
      · have hr_pos : 0 < r := by positivity
        rw [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), Real.zero_rpow hr_pos.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hpos hδ1 hr_le
    have hδ2 : δ ^ 2 ≤ δ ^ r := by
      simpa only [Real.rpow_two] using hδ_pow
    have h16 : δ ^ 2 + 3 * (4 * δ ^ r) ≤ (4 * δ ^ ((1 / 2 : ℝ) ^ (d + 1))) ^ 2 := by
      have hpow_sq : (δ ^ ((1 / 2 : ℝ) ^ (d + 1))) ^ 2 = δ ^ r := by
        rw [← Real.rpow_natCast (δ ^ _), ← Real.rpow_mul hδ0]
        congr 1
        dsimp only [r]
        rw [pow_succ]
        ring
      have hnn : 0 ≤ δ ^ r := Real.rpow_nonneg hδ0 r
      calc δ ^ 2 + 3 * (4 * δ ^ r)
          ≤ δ ^ r + 3 * (4 * δ ^ r) := add_le_add hδ2 le_rfl
        _ ≤ 16 * δ ^ r := by linarith
        _ = (4 * δ ^ ((1 / 2 : ℝ) ^ (d + 1))) ^ 2 := by rw [mul_pow, hpow_sq]; ring
    simp only [Nat.add_sub_cancel] at hsq
    have hrhs_nn : 0 ≤ 4 * δ ^ ((1 / 2 : ℝ) ^ (d + 1)) := by
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hδ0 _)
    exact abs_le_of_sq_le_sq (hsq.trans h16) hrhs_nn

/-- Probability-of-zero form of the small-bias sum fooling bound:
$|\Pr[P(U) = 0] - \Pr[P(G_1 + \dots + G_d) = 0]| \le 2 \delta^{1 / 2^{d - 1}}$. -/
theorem abs_prob_zero_xorSumFin_sub_le {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (G : Fin d → PMF (ι → Bool)) (hG : ∀ i, IsSmallBias δ (G i))
    {P : (ι → Bool) → Bool} (hP : P ∈ lowDegree Bool ι d) :
    |(𝔼 u, bitVal ℝ (!P u)) - pmfExpect (xorSumFin d G) (fun z => bitVal ℝ (!P z))| ≤
      2 * δ ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
  have hbit (b : Bool) : bitVal ℝ (!b) = (1 + signVal b) / 2 := by
    cases b <;> norm_num [bitVal, signVal]
  simp_rw [hbit, div_eq_inv_mul, ← mul_expect, expect_add_distrib, Fintype.expect_const,
    pmfExpect_const_mul, pmfExpect_add, pmfExpect_const]
  have hdiff : (2⁻¹ : ℝ) * (1 + 𝔼 u, signVal (P u)) -
      (2⁻¹ : ℝ) * (1 + pmfExpect (xorSumFin d G) (fun z => signVal (P z))) =
      -((pmfExpect (xorSumFin d G) (fun z => signVal (P z)) - 𝔼 u, signVal (P u)) / 2) := by
    ring
  rw [hdiff, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_expect_signVal_xorSumFin_sub_le d hd hδ0 hδ1 G hG P hP]

/-- Probability-of-one form of the small-bias sum fooling bound:
$|\Pr[P(U) = 1] - \Pr[P(G_1 + \dots + G_d) = 1]| \le 2 \delta^{1 / 2^{d - 1}}$. -/
theorem abs_prob_one_xorSumFin_sub_le {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (G : Fin d → PMF (ι → Bool)) (hG : ∀ i, IsSmallBias δ (G i))
    {P : (ι → Bool) → Bool} (hP : P ∈ lowDegree Bool ι d) :
    |(𝔼 u, bitVal ℝ (P u)) - pmfExpect (xorSumFin d G) (fun z => bitVal ℝ (P z))| ≤
      2 * δ ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
  have h1 : ∀ u, bitVal ℝ (P u) = 1 - bitVal ℝ (!P u) := fun u => by
    cases P u <;> norm_num [bitVal]
  simp_rw [h1, expect_sub_distrib, Fintype.expect_const, pmfExpect_sub, pmfExpect_const]
  have hEq : (1 - 𝔼 u, bitVal ℝ (!P u)) -
      (1 - pmfExpect (xorSumFin d G) (fun z => bitVal ℝ (!P z))) =
      -((𝔼 u, bitVal ℝ (!P u)) - pmfExpect (xorSumFin d G) (fun z => bitVal ℝ (!P z))) := by
    ring
  rw [hEq, abs_neg]
  exact abs_prob_zero_xorSumFin_sub_le hd hδ0 hδ1 G hG hP

end XORExpectation

/-! ### Explicit polynomial-time generator via `poweringMasks` -/

/-- Coordinatewise XOR of two bit-lists of equal length. -/
@[expose] def xorBits (a b : List Bool) : List Bool :=
  a.zipWith Bool.xor b

private theorem length_xorBits (a b : List Bool) :
    (xorBits a b).length = min a.length b.length :=
  List.length_zipWith

private theorem ofList_xorBits {n : ℕ} {a b : List Bool} (ha : a.length = n) (hb : b.length = n) :
    ofList n (xorBits a b) = ofList n a + ofList n b := by
  funext i
  change (a.zipWith Bool.xor b).getD i.val false = a.getD i.val false + b.getD i.val false
  have hi1 : i.val < a.length := ha ▸ i.isLt
  have hi2 : i.val < b.length := hb ▸ i.isLt
  have hi12 : i.val < (a.zipWith Bool.xor b).length := by rw [List.length_zipWith]; omega
  rw [List.getD_eq_getElem _ _ hi12, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2,
    List.getElem_zipWith]
  rfl

/-- Explicit `d`-fold independent XOR of the small-bias mask table `poweringMasks n k`. -/
@[expose] def violaMasks : ℕ → ℕ → ℕ → List (List Bool)
  | 0, n, _ => [List.replicate n false]
  | d + 1, n, k =>
    (violaMasks d n k).flatMap fun a =>
      (poweringMasks n k).map fun b => xorBits a b

/-- Seed length of `violaMasks d n k`: `2 * d * smallBiasDegree n k` bits. -/
@[expose] def violaSeedLength (d n k : ℕ) : ℕ :=
  2 * d * smallBiasDegree n k

/-- Every row of `violaMasks d n k` has length `n`, and its length is
`2 ^ violaSeedLength d n k`. -/
theorem violaMasks_spec (d n k : ℕ) :
    (violaMasks d n k).length = 2 ^ violaSeedLength d n k ∧
      ∀ row ∈ violaMasks d n k, row.length = n := by
  induction d with
  | zero =>
    simp [violaMasks, violaSeedLength]
  | succ d ih =>
    have hpm := poweringMasks_size n k
    refine ⟨?_, ?_⟩
    · simp only [violaMasks, List.length_flatMap, List.map_const', List.length_map,
        List.sum_replicate, smul_eq_mul, ih.1, hpm.1, violaSeedLength]
      rw [show 2 * (d + 1) * smallBiasDegree n k =
          2 * d * smallBiasDegree n k + (smallBiasDegree n k + smallBiasDegree n k) by ring,
        pow_add, pow_add, sq]
    · intro row hrow
      obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.1 hrow
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hrow
      rw [length_xorBits, ih.2 a ha, hpm.2.2 b hb, min_self]

/-- The sample table `violaMasks d n k` is always nonempty. -/
instance instNeZeroLengthViolaMasks (d n k : ℕ) : NeZero (violaMasks d n k).length :=
  ⟨by rw [(violaMasks_spec d n k).1]; positivity⟩

private theorem xorBits_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorBits p.1 p.2)
      (encPair encBits encBits) encBits := by
  have hzip : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.zip p.2)
      (encPair encBits encBits) (encList (encPair encBool encBool)) :=
    (ComputableInPolyTime.zip encBool encBool).comp
      ((ComputableInPolyTime.bitsToList.comp (.fst _ _)).prod
        (ComputableInPolyTime.bitsToList.comp (.snd _ _)))
  have hmap : ComputableInPolyTime
      (fun p : List Bool × List Bool => (p.1.zip p.2).map fun q => q.1 ^^ q.2)
      (encPair encBits encBits) (encList encBool) :=
    ComputableInPolyTime.mapWithInput hzip
      ((ComputableInPolyTime.of_finite fun q : Bool × Bool => q.1 ^^ q.2).comp (.snd _ _))
  have hbits := ComputableInPolyTime.listToBits.comp hmap
  convert hbits using 1
  funext ⟨a, b⟩
  change a.zipWith Bool.xor b = (a.zip b).map fun q => q.1 ^^ q.2
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp [List.zipWith_cons_cons, List.zip_cons_cons, ih]

/-- For every fixed constant `d`, constructing the full sample list `violaMasks d n k` on unary
`(n, k)` is computable in polynomial time on a native multi-tape Turing machine. -/
theorem violaMasks_polyTime (d : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => violaMasks d p.1 p.2)
      (encPair encUnary encUnary) (encList encBits) := by
  induction d with
  | zero =>
    let enc := encPair encUnary encUnary
    have hrep : ComputableInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 false) enc encBits := by
      have hlen : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) enc encUnary := .fst _ _
      have hmap : ComputableInPolyTime
          (fun p : ℕ × ℕ => (List.range p.1).map fun _ => false) enc encBits :=
        ComputableInPolyTime.listToBits.comp
          (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hlen)
            (const false))
      convert hmap using 1
      funext p
      simp [List.map_const']
    exact ComputableInPolyTime.cons' hrep (const [])
  | succ d ih =>
    unfold violaMasks
    exact flatMapWithInput ih
      (mapWithInput (poweringMasks_polyTime.comp (ComputableInPolyTime.fst _ _))
        (xorBits_polyTime.comp
          (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _))))

/-- Uniform expectation over `violaMasks d n k` agrees with `xorSumFin d` of `d` independent copies
of the small-bias distribution `poweringMasks n k`. -/
theorem expect_violaMasks_eq_xorSumFin (d n k : ℕ) (f : BitString n → ℝ) :
    (𝔼 i : Fin (violaMasks d n k).length, f (ofList n ((violaMasks d n k).getD i.val []))) =
      pmfExpect (xorSumFin d fun _ =>
        (uniformOfFintype (Fin (poweringMasks n k).length)).map fun j =>
          ofList n ((poweringMasks n k).getD j.val [])) f := by
  induction d generalizing f with
  | zero =>
    have h0 : ofList n (List.replicate n false) = (0 : BitString n) := by
      funext i
      change (List.replicate n false).getD i.val false = false
      simp [i.isLt]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have hlen0 : (violaMasks 0 n k).length = 1 := rfl
    have hsum0 : ∑ i : Fin (violaMasks 0 n k).length,
        f (ofList n ((violaMasks 0 n k).getD i.val [])) = f (0 : BitString n) := by
      rw [sum_eq_single (⟨0, by omega⟩ : Fin (violaMasks 0 n k).length)]
      · simp [violaMasks, h0]
      · intro i _ hi
        exfalso; apply hi; apply Fin.ext; dsimp only; have := i.isLt; omega
      · intro h; exact absurd (mem_univ _) h
    rw [hsum0, hlen0, Nat.cast_one, div_one]
    simp only [xorSumFin, pmfExpect]
    rw [sum_eq_single (0 : BitString n) (fun x _ hx => by simp [PMF.pure_apply, hx])
      (fun h => absurd (mem_univ _) h)]
    simp
  | succ d ih =>
    let pm := poweringMasks n k
    let vm := violaMasks d n k
    have hspec_vm := (violaMasks_spec d n k).2
    have hspec_pm := (poweringMasks_size n k).2.2
    have hsum_list (l : List (List Bool)) (g : List Bool → ℝ) :
        ∑ i : Fin l.length, g (l.getD i.val []) = (l.map g).sum := by
      induction l with
      | nil => simp
      | cons x xs ihs =>
        rw [List.map_cons, List.sum_cons, ← ihs]
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp
    have hsum_flatMap (l : List (List Bool)) (g : List Bool → List ℝ) :
        (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
      induction l with
      | nil => simp
      | cons a as ihs => simp [ihs]
    have hflat_len : ((violaMasks (d + 1) n k).length : ℝ) = (vm.length : ℝ) * pm.length := by
      have hnat : (violaMasks (d + 1) n k).length = vm.length * pm.length := by
        simp [violaMasks, vm, pm, List.length_flatMap, List.map_const', List.sum_replicate]
      exact_mod_cast hnat
    have hflat_sum : ((violaMasks (d + 1) n k).map (fun r => f (ofList n r))).sum =
        (vm.map fun a => (pm.map fun b => f (ofList n a + ofList n b)).sum).sum := by
      dsimp only [violaMasks, vm, pm]
      rw [List.map_flatMap, hsum_flatMap]
      refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
      rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
      exact congrArg f (ofList_xorBits (hspec_vm a ha) (hspec_pm b hb))
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      hsum_list (violaMasks (d + 1) n k) (fun r => f (ofList n r)), hflat_sum, hflat_len]
    rw [xorSumFin, pmfExpect_xorSum]
    simp_rw [pmfExpect_map, pmfExpect_uniformOfFintype]
    rw [← ih (fun x => 𝔼 j : Fin pm.length, f (x + ofList n (pm.getD j.val [])))]
    have hinner (x : BitString n) :
        (𝔼 j : Fin pm.length, f (x + ofList n (pm.getD j.val []))) =
          (pm.map fun b => f (x + ofList n b)).sum / (pm.length : ℝ) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
        hsum_list pm (fun b => f (x + ofList n b))]
    simp_rw [hinner]
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      hsum_list vm (fun a => (pm.map fun b => f (ofList n a + ofList n b)).sum / (pm.length : ℝ))]
    have hdiv : ∀ (l : List (List Bool)),
        (l.map fun a => (pm.map fun b => f (ofList n a + ofList n b)).sum / (pm.length : ℝ)).sum =
          (l.map fun a => (pm.map fun b => f (ofList n a + ofList n b)).sum).sum /
            (pm.length : ℝ) := by
      intro l
      induction l with
      | nil => simp
      | cons a as ihs => simp [ihs, add_div]
    rw [hdiv, div_div, mul_comm (pm.length : ℝ)]

/-- Accuracy of the explicit generator `violaMasks`: for every `d ≥ 1`, `n`, `k ≥ 1`, and every
degree-$\le d$ Boolean polynomial $P \in \mathrm{lowDegree}(\mathrm{Bool}, \mathrm{Fin}\, n, d)$,
the uniform distribution on `violaMasks d n k` fools $P$ within $2 \cdot (1 / k)^{1 / 2^{d - 1}}$
(for both `P x = 0` and `P x = 1`). -/
theorem violaMasks_fools_lowDegree {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {P : BitString n → Bool} (hP : P ∈ lowDegree Bool (Fin n) d) :
    |(𝔼 x : BitString n, bitVal ℝ (!P x)) -
        𝔼 i : Fin (violaMasks d n k).length,
          bitVal ℝ (!P (ofList n ((violaMasks d n k).getD i.val [])))| ≤
      2 * (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1)) ∧
    |(𝔼 x : BitString n, bitVal ℝ (P x)) -
        𝔼 i : Fin (violaMasks d n k).length,
          bitVal ℝ (P (ofList n ((violaMasks d n k).getD i.val [])))| ≤
      2 * (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
  have hk0 : 0 < k := by omega
  have hδ0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hδ1 : (1 : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hk0)]
    exact_mod_cast hk
  have hsb := isSmallBias_poweringMasks n hk0
  rw [expect_violaMasks_eq_xorSumFin d n k (fun x => bitVal ℝ (!P x)),
    expect_violaMasks_eq_xorSumFin d n k (fun x => bitVal ℝ (P x))]
  exact ⟨abs_prob_zero_xorSumFin_sub_le hd hδ0 hδ1 _ (fun _ => hsb) hP,
    abs_prob_one_xorSumFin_sub_le hd hδ0 hδ1 _ (fun _ => hsb) hP⟩

/-- For any fixed constant $d \ge 1$ and any $\varepsilon > 0$, setting
$k = \max(1, \lceil (2 / \varepsilon)^{2^{d - 1}} \rceil)$ gives a uniform polynomial-time
pseudorandom generator `violaMasks d n k` with seed length
$2 d (\lfloor \log_2 \max(1, n k) \rfloor + 1)$ fooling every degree-$\le d$ Boolean polynomial
on $\{0, 1\}^n$ within $\varepsilon$. -/
theorem violaPRG_exists {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    let k : ℕ := max 1 (Nat.ceil ((2 / ε) ^ (2 ^ (d - 1))))
    ComputableInPolyTime (fun p : ℕ × ℕ => violaMasks d p.1 p.2)
      (encPair encUnary encUnary) (encList encBits) ∧
    ∀ (n : ℕ),
      (violaMasks d n k).length = 2 ^ violaSeedLength d n k ∧
      violaSeedLength d n k = 2 * d * (Nat.log 2 (max 1 (n * k)) + 1) ∧
      ∀ (P : BitString n → Bool), P ∈ lowDegree Bool (Fin n) d →
        |(𝔼 x : BitString n, bitVal ℝ (!P x)) -
          𝔼 i : Fin (violaMasks d n k).length,
            bitVal ℝ (!P (ofList n ((violaMasks d n k).getD i.val [])))| ≤ ε := by
  intro k
  refine ⟨violaMasks_polyTime d, fun n => ⟨(violaMasks_spec d n k).1, rfl, fun P hP => ?_⟩⟩
  have hk1 : 1 ≤ k := le_max_left _ _
  have hbound := (violaMasks_fools_lowDegree hd n hk1 hP).1
  refine hbound.trans ?_
  have h2ε : (2 / ε) ^ (2 ^ (d - 1)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hinv : (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1)) ≤ ε / 2 := by
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (d - 1) := by positivity
    have h1 : 1 / (k : ℝ) ≤ (ε / 2) ^ (2 ^ (d - 1)) := by
      rw [div_le_iff₀ hkpos, ← div_le_iff₀' (by positivity : (0 : ℝ) < (ε / 2) ^ (2 ^ (d - 1))),
        one_div, ← inv_pow, inv_div]
      exact h2ε
    calc (1 / (k : ℝ)) ^ ((1 / 2 : ℝ) ^ (d - 1))
        ≤ ((ε / 2) ^ (2 ^ (d - 1))) ^ ((1 / 2 : ℝ) ^ (d - 1)) :=
          Real.rpow_le_rpow (by positivity) h1 hpow_pos.le
      _ = (ε / 2) ^ (((2 ^ (d - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (d - 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ = ε / 2 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
          norm_num
  linarith

end CslibFrontier.BitString.Viola
