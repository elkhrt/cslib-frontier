module

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Deterministic, Sign, and Approximate Rational Polynomial Degrees

This module defines exact and approximate non-deterministic polynomial degree, sign (threshold)
degree, approximate rational degree, and literal substitutions for total Boolean functions on
`{0, 1}ⁿ`, and establishes their foundational properties and relationships with approximate degree
and decision tree complexity.

## Main definitions

- `CslibFrontier.QueryComplexity.negBool`: pointwise Boolean negation of a Boolean function.
- `CslibFrontier.QueryComplexity.IsNdegPoly`, `ndeg`: exact non-deterministic polynomial degree.
- `CslibFrontier.QueryComplexity.IsApproxNdegPoly`, `approxNdeg`, `approxNdegThird`,
  `maxApproxNdeg`, `maxApproxNdegThird`: `ε`-approximate non-deterministic polynomial degree and
  its two-sided maximum over `f` and `¬f`.
- `CslibFrontier.QueryComplexity.IsApproxRationalPoly`, `approxRationalDeg`, `rationalDeg`:
  approximate and exact rational polynomial degree.
- `CslibFrontier.QueryComplexity.SignRepresents`, `StrictSignRepresents`, `signDegree`:
  sign-representing polynomials and threshold (sign) degree.
- `CslibFrontier.QueryComplexity.LiteralSubst`, `applySubst`: coordinate substitutions replacing
  each input variable by a constant or a possibly negated variable.

## Main results

- `approxNdeg_zero_eq_ndeg`: at `ε = 0`, approximate non-deterministic degree equals exact
  non-deterministic degree.
- `exists_amp_const`: error amplification for approximate non-deterministic degree, showing that
  any constant error `0 < ε < 1` changes `approxNdeg` by at most a constant factor.
- `approxNdegThird_le_two_mul_approxDegree`: `approxNdegThird f ≤ 2 * approxDegree (1 / 3) f`.
- `approxNdeg_comp_subst_le`, `maxApproxNdeg_comp_subst_le`: approximate non-deterministic degree
  does not increase under restrictions, variable identifications, permutations, or negations.
- `signDegree_le_two_mul_maxApproxNdeg`: threshold degree is at most `2 * maxApproxNdeg ε f`.
- `approxRationalDeg_le_two_mul_maxApproxNdeg`: approximate rational degree is at most
  `2 * maxApproxNdeg ε f`.
- `card_signDegree_le_le_sum_choose`, `fraction_signDegree_lt_half_le`,
  `almost_all_boolean_functions_satisfy_bound`: counting upper bound on threshold-degree-`d`
  Boolean functions via Radon's theorem and the Sauer–Shelah lemma, implying that the fraction of
  `n`-bit Boolean functions satisfying `complexity f ≤ 5 * maxApproxNdeg ε f` tends to `1`.
-/

public section

namespace CslibFrontier.QueryComplexity

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset Real
open scoped BigOperators

variable {n m : ℕ}

/-! ### Pointwise negation -/

/-- Pointwise Boolean negation of a Boolean function `f : {0, 1}ⁿ → {0, 1}`. -/
@[expose] def negBool (f : BooleanFunction n) : BooleanFunction n := fun x => !f x

@[simp]
theorem negBool_apply (f : BooleanFunction n) (x : BitString n) :
    negBool f x = !f x := rfl

@[simp]
theorem negBool_negBool (f : BooleanFunction n) : negBool (negBool f) = f := by
  funext x
  simp [negBool]

/-! ### Exact non-deterministic degree -/

/-- `p` is a non-deterministic real polynomial for `f` if `p(x) = 0 ↔ f(x) = false` on `{0,1}ⁿ`. -/
@[expose] def IsNdegPoly (f : BooleanFunction n) (p : BitString n → ℝ) : Prop :=
  ∀ x, p x = 0 ↔ f x = false

/-- Exact non-deterministic degree: minimum degree of a non-deterministic polynomial for `f`. -/
noncomputable def ndeg (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsNdegPoly f p}

theorem ndeg_feasible (f : BooleanFunction n) :
    ({D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsNdegPoly f p} : Set ℕ).Nonempty := by
  refine ⟨degree f, fun x => bitVal ℝ (f x), degree_le_iff_mem_lowDegree.1 le_rfl, fun x => ?_⟩
  cases hx : f x <;> simp [bitVal, hx]

theorem ndeg_le_of_mem_lowDegree {f : BooleanFunction n} {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (h : IsNdegPoly f p) : ndeg f ≤ D := by
  unfold ndeg
  exact Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_ndeg (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (ndeg f), IsNdegPoly f p := by
  unfold ndeg
  exact Nat.sInf_mem (ndeg_feasible f)

theorem ndeg_le_degree (f : BooleanFunction n) : ndeg f ≤ degree f := by
  refine ndeg_le_of_mem_lowDegree (degree_le_iff_mem_lowDegree.1 le_rfl) fun x => ?_
  cases f x <;> simp [bitVal]

theorem ndeg_le_card (f : BooleanFunction n) : ndeg f ≤ n :=
  (ndeg_le_degree f).trans (degree_le_card f)

/-! ### Approximate non-deterministic degree -/

/-- `p` is an `ε`-approximate non-deterministic polynomial for `f` if `|p(x)| ≤ ε` whenever
`f(x) = false` and `|p(x)| ≥ 1` whenever `f(x) = true`. -/
@[expose] def IsApproxNdegPoly (ε : ℝ) (f : BooleanFunction n) (p : BitString n → ℝ) : Prop :=
  (∀ x, f x = false → |p x| ≤ ε) ∧ (∀ x, f x = true → 1 ≤ |p x|)

/-- The `ε`-approximate non-deterministic degree of a Boolean function `f`. -/
noncomputable def approxNdeg (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsApproxNdegPoly ε f p}

/-- The `(1/3)`-approximate non-deterministic degree of `f`. -/
@[expose] noncomputable def approxNdegThird (f : BooleanFunction n) : ℕ :=
  approxNdeg (1 / 3) f

/-- Two-sided maximum `ε`-approximate non-deterministic degree
`max (approxNdeg ε f) (approxNdeg ε ¬f)`. -/
@[expose] noncomputable def maxApproxNdeg (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  max (approxNdeg ε f) (approxNdeg ε (negBool f))

/-- Two-sided maximum `(1/3)`-approximate non-deterministic degree. -/
@[expose] noncomputable def maxApproxNdegThird (f : BooleanFunction n) : ℕ :=
  maxApproxNdeg (1 / 3) f

theorem approxNdeg_feasible {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    ({D | ∃ p ∈ lowDegree ℝ (Fin n) D, IsApproxNdegPoly ε f p} : Set ℕ).Nonempty := by
  refine ⟨degree f, fun x => bitVal ℝ (f x), degree_le_iff_mem_lowDegree.1 le_rfl, ?_, ?_⟩
  · intro x hx; simp [hx, bitVal, hε]
  · intro x hx; simp [hx, bitVal]

theorem approxNdeg_le_of_mem_lowDegree {ε : ℝ} {f : BooleanFunction n}
    {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (h : IsApproxNdegPoly ε f p) :
    approxNdeg ε f ≤ D := by
  unfold approxNdeg
  exact Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_approxNdeg {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (approxNdeg ε f), IsApproxNdegPoly ε f p := by
  unfold approxNdeg
  exact Nat.sInf_mem (approxNdeg_feasible hε f)

theorem approxNdeg_le_degree {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    approxNdeg ε f ≤ degree f := by
  refine approxNdeg_le_of_mem_lowDegree (degree_le_iff_mem_lowDegree.1 le_rfl) ⟨?_, ?_⟩
  · intro x hx; simp [hx, bitVal, hε]
  · intro x hx; simp [hx, bitVal]

theorem approxNdeg_le_card {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    approxNdeg ε f ≤ n :=
  (approxNdeg_le_degree hε f).trans (degree_le_card f)

theorem approxNdeg_le_ndeg {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    approxNdeg ε f ≤ ndeg f := by
  obtain ⟨p, hp, hnd⟩ := exists_mem_lowDegree_ndeg f
  by_cases h1 : ∃ x, f x = true
  · set S : Finset (BitString n) := univ.filter fun x => f x = true
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := h1
      exact ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image S (fun x => |p x|) hS
    have hx₀_true : f x₀ = true := (mem_filter.1 hx₀).2
    have hpos : 0 < |p x₀| := abs_pos.2 fun h0 => by
      have := (hnd x₀).1 h0
      rw [hx₀_true] at this
      exact Bool.noConfusion this
    refine approxNdeg_le_of_mem_lowDegree (Submodule.smul_mem _ (|p x₀|⁻¹) hp) ⟨?_, ?_⟩
    · intro x hx
      have hpx : p x = 0 := (hnd x).2 hx
      simp [hpx, hε]
    · intro x hx
      have hle : |p x₀| ≤ |p x| := hmin x (mem_filter.2 ⟨mem_univ x, hx⟩)
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_abs]
      rw [inv_mul_eq_div, one_le_div hpos]
      exact hle
  · push Not at h1
    have hfalse : ∀ x, f x = false := fun x => Bool.eq_false_iff.2 (h1 x)
    refine (approxNdeg_le_of_mem_lowDegree (const_mem_lowDegree 0 0) ⟨?_, ?_⟩).trans (Nat.zero_le _)
    · intro x _; simp [hε]
    · intro x hx; rw [hfalse x] at hx; exact Bool.noConfusion hx

/-- At `ε = 0`, approximate non-deterministic degree equals exact non-deterministic degree. -/
theorem approxNdeg_zero_eq_ndeg (f : BooleanFunction n) : approxNdeg 0 f = ndeg f := by
  refine le_antisymm (approxNdeg_le_ndeg le_rfl f) ?_
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg le_rfl f
  refine ndeg_le_of_mem_lowDegree hp fun x => ⟨fun hpx => ?_, fun hfx => ?_⟩
  · cases hfx : f x with
    | false => rfl
    | true =>
      have := h1 x hfx
      rw [hpx, abs_zero] at this
      linarith
  · exact abs_nonpos_iff.1 (h0 x hfx)

theorem approxNdeg_antitone {ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (f : BooleanFunction n) :
    approxNdeg δ f ≤ approxNdeg ε f := by
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg hε f
  exact approxNdeg_le_of_mem_lowDegree hp ⟨fun x hx => (h0 x hx).trans hεδ, h1⟩

theorem maxApproxNdeg_not (ε : ℝ) (f : BooleanFunction n) :
    maxApproxNdeg ε (negBool f) = maxApproxNdeg ε f := by
  simp [maxApproxNdeg, max_comm]

theorem approxNdeg_le_maxApproxNdeg (ε : ℝ) (f : BooleanFunction n) :
    approxNdeg ε f ≤ maxApproxNdeg ε f :=
  le_max_left _ _

theorem approxNdeg_neg_le_maxApproxNdeg (ε : ℝ) (f : BooleanFunction n) :
    approxNdeg ε (negBool f) ≤ maxApproxNdeg ε f :=
  le_max_right _ _

theorem approxNdeg_const_eq_zero {ε : ℝ} (hε : 0 ≤ ε) (b : Bool) :
    approxNdeg ε (fun _ : BitString n => b) = 0 := by
  cases b
  · exact Nat.le_zero.1 <| approxNdeg_le_of_mem_lowDegree (const_mem_lowDegree 0 0)
      ⟨fun _ _ => by simp [hε], fun _ h => Bool.noConfusion h⟩
  · exact Nat.le_zero.1 <| approxNdeg_le_of_mem_lowDegree (const_mem_lowDegree 0 1)
      ⟨fun _ h => Bool.noConfusion h, fun _ _ => by simp⟩

theorem approxNdeg_eq_zero_of_isConst {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction n}
    (hf : Function.IsConst f) : approxNdeg ε f = 0 := by
  obtain ⟨b, rfl⟩ := hf.exists_eq_const
  exact approxNdeg_const_eq_zero hε b

theorem maxApproxNdeg_eq_zero_of_isConst {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction n}
    (hf : Function.IsConst f) : maxApproxNdeg ε f = 0 := by
  obtain ⟨b, rfl⟩ := hf.exists_eq_const
  have h1 : approxNdeg ε (Function.const (BitString n) b) = 0 :=
    approxNdeg_const_eq_zero hε b
  have h2 : approxNdeg ε (negBool (Function.const (BitString n) b)) = 0 :=
    approxNdeg_const_eq_zero hε (!b)
  simp [maxApproxNdeg, h1, h2]

/-- Any real function in `lowDegree ℝ ι 0` is constant. -/
theorem eq_const_of_mem_lowDegree_zero {ι : Type*} {p : (ι → Bool) → ℝ}
    (hp : p ∈ lowDegree ℝ ι 0) : ∀ x y, p x = p y := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    have hSe : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    subst hSe
    intro x y
    simp [monomial_empty]
  | zero => intro _ _; rfl
  | add f g _ _ hf hg => intro x y; simp [hf x y, hg x y]
  | smul a f _ hf => intro x y; simp [hf x y]

/-- Every non-constant Boolean function has `approxNdeg ε f ≥ 1` for `0 ≤ ε < 1`. -/
theorem one_le_approxNdeg_of_not_isConst {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {f : BooleanFunction n} (hf : ¬ Function.IsConst f) : 1 ≤ approxNdeg ε f := by
  by_contra hlt
  have hzero : approxNdeg ε f = 0 := by omega
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg hε0 f
  rw [hzero] at hp
  have hconst := eq_const_of_mem_lowDegree_zero hp
  have ⟨x, y, hxy⟩ : ∃ x y, f x ≠ f y := by
    by_contra hall
    push Not at hall
    exact hf hall
  rcases hx : f x with _ | _ <;> rcases hy : f y with _ | _
  · exact hxy (hx.trans hy.symm)
  · have hle := h0 x hx
    have hge := h1 y hy
    rw [hconst x y] at hle
    linarith
  · have hge := h1 x hx
    have hle := h0 y hy
    rw [hconst x y] at hge
    linarith
  · exact hxy (hx.trans hy.symm)

theorem one_le_maxApproxNdeg_of_not_isConst {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {f : BooleanFunction n} (hf : ¬ Function.IsConst f) : 1 ≤ maxApproxNdeg ε f :=
  (one_le_approxNdeg_of_not_isConst hε0 hε1 hf).trans (approxNdeg_le_maxApproxNdeg ε f)

/-- Raising an `ε`-approximate non-deterministic polynomial to the `k`-th power reduces the error
from `ε` to `ε ^ k` while multiplying the degree by at most `k`. -/
theorem approxNdeg_pow_le_mul {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (f : BooleanFunction n) :
    approxNdeg (ε ^ k) f ≤ k * approxNdeg ε f := by
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg hε f
  refine approxNdeg_le_of_mem_lowDegree (pow_mem_lowDegree hp k) ⟨?_, ?_⟩
  · intro x hx
    simp only [Pi.pow_apply, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h0 x hx) k
  · intro x hx
    simp only [Pi.pow_apply, abs_pow]
    exact one_le_pow₀ (h1 x hx)

/-- Error amplification: for any `0 < ε < 1`, there exists `k ≥ 1` (depending only on `ε`) such
that `approxNdegThird f ≤ k * approxNdeg ε f` and `maxApproxNdegThird f ≤ k * maxApproxNdeg ε f`
uniformly over all `n` and all `f : BooleanFunction n`. -/
theorem exists_amp_const {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∀ {n : ℕ} (f : BooleanFunction n), approxNdegThird f ≤ k * approxNdeg ε f) ∧
      (∀ {n : ℕ} (f : BooleanFunction n), maxApproxNdegThird f ≤ k * maxApproxNdeg ε f) := by
  have hlim : Filter.Tendsto (fun k : ℕ => ε ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hε0.le hε1
  have hev := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))).exists
  obtain ⟨k₀, hk₀⟩ := hev
  refine ⟨max k₀ 1, le_max_right _ _, ?_, ?_⟩
  · intro n f
    have hpow : ε ^ max k₀ 1 ≤ 1 / 3 := by
      have hle : ε ^ max k₀ 1 ≤ ε ^ k₀ :=
        pow_le_pow_of_le_one hε0.le hε1.le (le_max_left _ _)
      linarith
    exact (approxNdeg_antitone (pow_nonneg hε0.le _) hpow f).trans
      (approxNdeg_pow_le_mul hε0.le (max k₀ 1) f)
  · intro n f
    have hpow : ε ^ max k₀ 1 ≤ 1 / 3 := by
      have hle : ε ^ max k₀ 1 ≤ ε ^ k₀ :=
        pow_le_pow_of_le_one hε0.le hε1.le (le_max_left _ _)
      linarith
    have h1 := (approxNdeg_antitone (pow_nonneg hε0.le _) hpow f).trans
      (approxNdeg_pow_le_mul hε0.le (max k₀ 1) f)
    have h2 := (approxNdeg_antitone (pow_nonneg hε0.le _) hpow (negBool f)).trans
      (approxNdeg_pow_le_mul hε0.le (max k₀ 1) (negBool f))
    exact max_le (h1.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
      (h2.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

/-- Upper bound by twice the approximate degree: squaring `(3 / 2) • p` converts a
`(1/3)`-approximating polynomial into a `(1/3)`-approximate non-deterministic polynomial. -/
theorem approxNdegThird_le_two_mul_approxDegree (f : BooleanFunction n) :
    approxNdegThird f ≤ 2 * approxDegree (1 / 3) f := by
  obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := (1 / 3 : NNReal)) (f := f)
  have hq : ((3 / 2 : ℝ) • p) ^ 2 ∈ lowDegree ℝ (Fin n) (2 * approxDegree (1 / 3) f) :=
    pow_mem_lowDegree (Submodule.smul_mem _ _ hp) 2
  refine approxNdeg_le_of_mem_lowDegree hq ⟨?_, ?_⟩
  · intro x hx
    have hpx : |p x| ≤ 1 / 3 := by
      have := hpf x
      simpa [hx, bitVal] using this
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, abs_pow, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith [abs_nonneg (p x)]
  · intro x hx
    have hpx : |p x - 1| ≤ 1 / 3 := by
      have := hpf x
      simpa [hx, bitVal] using this
    have hge : 2 / 3 ≤ |p x| := by
      have h1 : 2 / 3 ≤ p x := by linarith [(abs_le.1 hpx).1]
      exact h1.trans (le_abs_self _)
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, abs_pow, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith

/-! ### Approximate rational degree -/

/-- `(p, q)` is an `ε`-approximate rational representation of `f` if `q(x) ≠ 0` and
`|f(x) - p(x) / q(x)| ≤ ε` for all `x ∈ {0, 1}ⁿ`. -/
@[expose] def IsApproxRationalPoly (ε : ℝ) (f : BooleanFunction n)
    (p q : BitString n → ℝ) : Prop :=
  (∀ x, q x ≠ 0) ∧ ∀ x, |bitVal ℝ (f x) - p x / q x| ≤ ε

/-- Approximate rational degree: minimum `D` such that `p, q` of degree at most `D` rationally
`ε`-approximate `f`. -/
noncomputable def approxRationalDeg (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, ∃ q ∈ lowDegree ℝ (Fin n) D,
    IsApproxRationalPoly ε f p q}

/-- Exact rational degree (`ε = 0`). -/
@[expose] noncomputable def rationalDeg (f : BooleanFunction n) : ℕ :=
  approxRationalDeg 0 f

theorem approxRationalDeg_le_of_mem_lowDegree {ε : ℝ} {f : BooleanFunction n}
    {p q : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (hq : q ∈ lowDegree ℝ (Fin n) D)
    (h : IsApproxRationalPoly ε f p q) : approxRationalDeg ε f ≤ D := by
  unfold approxRationalDeg
  exact Nat.sInf_le ⟨p, hp, q, hq, h⟩

/-! ### Sign (threshold) degree -/

/-- `p` sign-represents `f` if `p(x) < 0 ↔ f(x) = true` for all `x ∈ {0, 1}ⁿ`. -/
@[expose] def SignRepresents (f : BooleanFunction n) (p : BitString n → ℝ) : Prop :=
  ∀ x, p x < 0 ↔ f x = true

/-- `p` strictly sign-represents `f` if `p(x) < 0` on `1`-inputs and `p(x) > 0` on `0`-inputs. -/
@[expose] def StrictSignRepresents (f : BooleanFunction n) (p : BitString n → ℝ) : Prop :=
  (∀ x, f x = true → p x < 0) ∧ (∀ x, f x = false → 0 < p x)

theorem StrictSignRepresents.signRepresents {f : BooleanFunction n} {p : BitString n → ℝ}
    (h : StrictSignRepresents f p) : SignRepresents f p := by
  intro x
  cases hx : f x with
  | true => exact ⟨fun _ => rfl, fun _ => h.1 x hx⟩
  | false =>
    exact ⟨fun hlt => absurd (h.2 x hx) (not_lt.2 hlt.le), fun h' => Bool.noConfusion h'⟩

/-- Sign (threshold) degree of a Boolean function `f`. -/
noncomputable def signDegree (f : BooleanFunction n) : ℕ :=
  sInf {D | ∃ p ∈ lowDegree ℝ (Fin n) D, SignRepresents f p}

theorem signDegree_feasible (f : BooleanFunction n) :
    ({D | ∃ p ∈ lowDegree ℝ (Fin n) D, SignRepresents f p} : Set ℕ).Nonempty := by
  have hmem : (fun x => (1 : ℝ) - 2 * bitVal ℝ (f x)) ∈ lowDegree ℝ (Fin n) (degree f) := by
    have h1 : (fun _ : BitString n => (1 : ℝ)) ∈ lowDegree ℝ (Fin n) (degree f) :=
      const_mem_lowDegree (degree f) 1
    have h2 : (2 : ℝ) • (fun x => bitVal ℝ (f x)) ∈ lowDegree ℝ (Fin n) (degree f) :=
      Submodule.smul_mem _ 2 (degree_le_iff_mem_lowDegree.1 le_rfl)
    exact Submodule.sub_mem _ h1 h2
  refine ⟨degree f, _, hmem, fun x => ?_⟩
  cases f x <;> norm_num [bitVal]

theorem signDegree_le_of_mem_lowDegree {f : BooleanFunction n} {p : BitString n → ℝ} {D : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) D) (h : SignRepresents f p) : signDegree f ≤ D := by
  unfold signDegree
  exact Nat.sInf_le ⟨p, hp, h⟩

theorem exists_mem_lowDegree_signDegree (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (signDegree f), SignRepresents f p := by
  unfold signDegree
  exact Nat.sInf_mem (signDegree_feasible f)

/-- On the finite cube `{0, 1}ⁿ`, any sign-representing polynomial can be shifted by a small
positive constant to become strictly nonzero everywhere without increasing its degree. -/
theorem exists_mem_lowDegree_strictSignRepresents {f : BooleanFunction n} {D : ℕ}
    {p : BitString n → ℝ} (hp : p ∈ lowDegree ℝ (Fin n) D) (h : SignRepresents f p) :
    ∃ q ∈ lowDegree ℝ (Fin n) D, StrictSignRepresents f q := by
  by_cases h1 : ∃ x, f x = true
  · set S : Finset (BitString n) := univ.filter fun x => f x = true
    have hS : S.Nonempty := by
      obtain ⟨x, hx⟩ := h1
      exact ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    obtain ⟨x₀, hx₀, hmin⟩ := exists_min_image S (fun x => -p x) hS
    have hpos : 0 < -p x₀ := neg_pos.2 ((h x₀).2 (mem_filter.1 hx₀).2)
    set δ := (-p x₀) / 2 with hδ_def
    have hδ : 0 < δ := half_pos hpos
    refine ⟨p + fun _ => δ, Submodule.add_mem _ hp (const_mem_lowDegree D δ), ?_, ?_⟩
    · intro x hx
      have hle : -p x₀ ≤ -p x := hmin x (mem_filter.2 ⟨mem_univ x, hx⟩)
      simp only [Pi.add_apply]
      linarith
    · intro x hx
      have hge : 0 ≤ p x := not_lt.1 fun hlt => by
        have := (h x).1 hlt
        rw [hx] at this
        exact Bool.noConfusion this
      simp only [Pi.add_apply]
      linarith
  · push Not at h1
    refine ⟨fun _ => 1, const_mem_lowDegree D 1, ?_, ?_⟩
    · intro x hx; exact absurd hx (h1 x)
    · intro _ _; norm_num

/-! ### Monotonicity under literal substitutions -/

/-- A single coordinate substitution replacing a variable by `0`, `1`, `y_j`, or `¬y_j`. -/
inductive LiteralSubst (m : ℕ) where
  | const (b : Bool)
  | lit (j : Fin m) (neg : Bool)

/-- Apply a tuple of literal substitutions `σ : Fin n → LiteralSubst m` to `y ∈ {0,1}ᵐ`. -/
@[expose] def applySubst (σ : Fin n → LiteralSubst m) (y : BitString m) : BitString n :=
  fun i => match σ i with
    | .const b => b
    | .lit j neg => if neg then !y j else y j

theorem bitVal_applySubst_mem_lowDegree_one (σ : Fin n → LiteralSubst m) (i : Fin n) :
    (fun y => bitVal ℝ (applySubst σ y i)) ∈ lowDegree ℝ (Fin m) 1 := by
  cases h : σ i with
  | const b =>
    have heq : (fun y => bitVal ℝ (applySubst σ y i)) = fun _ => bitVal ℝ b := by
      funext y; simp [applySubst, h]
    rw [heq]
    exact const_mem_lowDegree 1 _
  | lit j neg =>
    cases neg
    · have heq : (fun y => bitVal ℝ (applySubst σ y i)) = fun y => bitVal ℝ (y j) := by
        funext y; simp [applySubst, h]
      rw [heq]
      exact bitVal_mem_lowDegree j
    · have heq : (fun y => bitVal ℝ (applySubst σ y i)) =
          1 - fun y => bitVal ℝ (y j) := by
        funext y; simp [applySubst, h, bitVal_not]
      rw [heq]
      exact one_sub_mem_lowDegree (bitVal_mem_lowDegree j)

/-- Substituting each input coordinate by a constant or a possibly negated variable does not
increase `approxNdeg ε`. -/
theorem approxNdeg_comp_subst_le {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n)
    (σ : Fin n → LiteralSubst m) :
    approxNdeg ε (fun y => f (applySubst σ y)) ≤ approxNdeg ε f := by
  obtain ⟨p, hp, h0, h1⟩ := exists_mem_lowDegree_approxNdeg hε f
  refine approxNdeg_le_of_mem_lowDegree
    (comp_mem_lowDegree (bitVal_applySubst_mem_lowDegree_one σ) hp) ⟨?_, ?_⟩
  · intro y hy; exact h0 (applySubst σ y) hy
  · intro y hy; exact h1 (applySubst σ y) hy

/-- Substituting each input coordinate by a constant or a possibly negated variable does not
increase `maxApproxNdeg ε`. -/
theorem maxApproxNdeg_comp_subst_le {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n)
    (σ : Fin n → LiteralSubst m) :
    maxApproxNdeg ε (fun y => f (applySubst σ y)) ≤ maxApproxNdeg ε f :=
  max_le ((approxNdeg_comp_subst_le hε f σ).trans (le_max_left _ _))
    ((approxNdeg_comp_subst_le hε (negBool f) σ).trans (le_max_right _ _))

/-- Restricting a Boolean function to a subset `S` of coordinates while fixing the remaining
coordinates to `a` does not increase `approxNdeg ε`. -/
theorem approxNdeg_restrict_le {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n)
    (a : BitString n) (S : Finset (Fin n)) (e : Fin m ≃ S) :
    approxNdeg ε (fun y : BitString m =>
      f (fun i => if hi : i ∈ S then y (e.symm ⟨i, hi⟩) else a i)) ≤ approxNdeg ε f := by
  let σ : Fin n → LiteralSubst m := fun i =>
    if hi : i ∈ S then .lit (e.symm ⟨i, hi⟩) false else .const (a i)
  have heq : (fun y : BitString m =>
      f (fun i => if hi : i ∈ S then y (e.symm ⟨i, hi⟩) else a i)) =
      fun y => f (applySubst σ y) := by
    funext y
    congr 1
    funext i
    by_cases hi : i ∈ S <;> simp [σ, applySubst, hi]
  rw [heq]
  exact approxNdeg_comp_subst_le hε f σ

/-- XORing inputs with a fixed bitstring mask preserves `approxNdeg ε`. -/
theorem approxNdeg_comp_xor {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) (a : BitString n) :
    approxNdeg ε (fun x => f (fun i => xor (x i) (a i))) = approxNdeg ε f := by
  have hle (g : BooleanFunction n) :
      approxNdeg ε (fun x => g (fun i => xor (x i) (a i))) ≤ approxNdeg ε g := by
    let σ : Fin n → LiteralSubst n := fun i => .lit i (a i)
    have heq : (fun x => g (fun i => xor (x i) (a i))) = fun x => g (applySubst σ x) := by
      funext x; congr 1; funext i; cases ha : a i <;> simp [σ, applySubst, ha]
    rw [heq]
    exact approxNdeg_comp_subst_le hε g σ
  refine le_antisymm (hle f) ?_
  have hinv := hle (fun x => f (fun i => xor (x i) (a i)))
  have hsimp : (fun x => f (fun i => xor (xor (x i) (a i)) (a i))) = f := by
    funext x; congr 1; funext i; cases x i <;> cases a i <;> rfl
  rwa [hsimp] at hinv

/-- XORing inputs with a fixed bitstring mask preserves `maxApproxNdeg ε`. -/
theorem maxApproxNdeg_comp_xor {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) (a : BitString n) :
    maxApproxNdeg ε (fun x => f (fun i => xor (x i) (a i))) = maxApproxNdeg ε f := by
  have h1 := approxNdeg_comp_xor hε f a
  have h2 := approxNdeg_comp_xor hε (negBool f) a
  exact congrArg₂ max h1 h2

/-- XORing inputs with a fixed bitstring mask preserves `approxDegree`. -/
theorem approxDegree_comp_xor (ε : NNReal) (f : BooleanFunction n) (a : BitString n) :
    approxDegree ε (fun x => f (fun i => xor (x i) (a i))) = approxDegree ε f := by
  have hle (g : BooleanFunction n) :
      approxDegree ε (fun x => g (fun i => xor (x i) (a i))) ≤ approxDegree ε g := by
    obtain ⟨p, hp, hpg⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := g)
    let σ : Fin n → LiteralSubst n := fun i => .lit i (a i)
    have hcomp := comp_mem_lowDegree (bitVal_applySubst_mem_lowDegree_one σ) hp
    have heq : (fun y => p (applySubst σ y)) = fun x => p (fun i => xor (x i) (a i)) := by
      funext x; congr 1; funext i; cases ha : a i <;> simp [σ, applySubst, ha]
    rw [heq] at hcomp
    exact approxDegree_le_of_mem_lowDegree hcomp fun x => hpg (fun i => xor (x i) (a i))
  refine le_antisymm (hle f) ?_
  have hinv := hle (fun x => f (fun i => xor (x i) (a i)))
  have hsimp : (fun x => f (fun i => xor (xor (x i) (a i)) (a i))) = f := by
    funext x; congr 1; funext i; cases x i <;> cases a i <;> rfl
  rwa [hsimp] at hinv

/-! ### Relations with sign degree, approximate rational degree, and typical functions -/

/-- Sign (threshold) degree is bounded above by `2 * maxApproxNdeg ε f` for `0 < ε < 1`. -/
theorem signDegree_le_two_mul_maxApproxNdeg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n : ℕ} (f : BooleanFunction n) :
    signDegree f ≤ 2 * maxApproxNdeg ε f := by
  obtain ⟨p, hp_deg, hp0, hp1⟩ := exists_mem_lowDegree_approxNdeg hε0.le f
  obtain ⟨q, hq_deg, hq0, hq1⟩ := exists_mem_lowDegree_approxNdeg hε0.le (negBool f)
  set r : BitString n → ℝ := q ^ 2 - p ^ 2
  have hp_le : p ∈ lowDegree ℝ (Fin n) (maxApproxNdeg ε f) :=
    lowDegree_mono (le_max_left _ _) hp_deg
  have hq_le : q ∈ lowDegree ℝ (Fin n) (maxApproxNdeg ε f) :=
    lowDegree_mono (le_max_right _ _) hq_deg
  have hr_deg : r ∈ lowDegree ℝ (Fin n) (2 * maxApproxNdeg ε f) :=
    Submodule.sub_mem _ (pow_mem_lowDegree hq_le 2) (pow_mem_lowDegree hp_le 2)
  have hεsq : ε ^ 2 < 1 := by nlinarith
  refine signDegree_le_of_mem_lowDegree hr_deg (StrictSignRepresents.signRepresents ⟨?_, ?_⟩)
  · intro x hx
    have hp_ge : 1 ≤ |p x| := hp1 x hx
    have hq_le' : |q x| ≤ ε := hq0 x (by simp [negBool, hx])
    have hp_sq : 1 ≤ p x ^ 2 := by nlinarith [sq_abs (p x)]
    have hq_sq : q x ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (q x), abs_nonneg (q x)]
    simp only [r, Pi.sub_apply, Pi.pow_apply]
    linarith
  · intro x hx
    have hq_ge : 1 ≤ |q x| := hq1 x (by simp [negBool, hx])
    have hp_le' : |p x| ≤ ε := hp0 x hx
    have hq_sq : 1 ≤ q x ^ 2 := by nlinarith [sq_abs (q x)]
    have hp_sq : p x ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (p x), abs_nonneg (p x)]
    simp only [r, Pi.sub_apply, Pi.pow_apply]
    linarith

/-- High sign degree (`signDegree f ≥ c * n ^ α`) implies a polynomial upper bound on decision
tree complexity in terms of `maxApproxNdeg ε f`. -/
theorem complexity_le_of_signDegree_ge {ε c α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc : 0 < c) (hα : 0 < α) {n : ℕ} {f : BooleanFunction n}
    (hsign : c * (n : ℝ) ^ α ≤ (signDegree f : ℝ)) :
    (complexity f : ℝ) ≤ (2 / c) ^ (1 / α) * (maxApproxNdeg ε f : ℝ) ^ (1 / α) := by
  have hM : (signDegree f : ℝ) ≤ 2 * (maxApproxNdeg ε f : ℝ) := by
    exact_mod_cast signDegree_le_two_mul_maxApproxNdeg hε0 hε1 f
  have h1 : (n : ℝ) ^ α ≤ (2 / c) * (maxApproxNdeg ε f : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have h2 : (n : ℝ) ≤ ((2 / c) * (maxApproxNdeg ε f : ℝ)) ^ (1 / α) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) α) h1
      (one_div_nonneg.2 hα.le)
    rw [← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hα.ne', Real.rpow_one] at hpow
    exact hpow
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _)] at h2
  have hD : (complexity f : ℝ) ≤ n := by
    have := complexity_le_card f
    simpa [Fintype.card_fin] using (show (complexity f : ℝ) ≤ Fintype.card (Fin n) from
      Nat.cast_le.2 this)
  exact hD.trans h2

/-- Radon linear-dependence bound: no set of more than `dim (lowDegree ℝ (Fin n) d)` inputs can be
shattered by sign-representing functions of degree at most `d`. -/
private theorem not_shatters_signSupport_of_finrank_lt (n d : ℕ)
    (𝒜 : Finset (Finset (BitString n)))
    (h𝒜 : ∀ A ∈ 𝒜, ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x, p x < 0 ↔ x ∈ A)
    (S : Finset (BitString n))
    (hS : Module.finrank ℝ (lowDegree ℝ (Fin n) d) < #S) :
    ¬ 𝒜.Shatters S := by
  classical
  intro hshat
  let ev : S → Module.Dual ℝ (lowDegree ℝ (Fin n) d) :=
    fun x => ⟨⟨fun p => p.1 x.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hdep : ¬ LinearIndependent ℝ ev := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Subspace.dual_finrank_eq] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨coeff, hsum, x₀, hx₀⟩ := hdep
  have hpos_ex : ∃ c : S → ℝ, (∑ x : S, c x • ev x = 0) ∧ ∃ x₁ : S, 0 < c x₁ := by
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · refine ⟨fun x => -coeff x, ?_, x₀, neg_pos.2 hlt⟩
      have hneg : ∑ x : S, -(coeff x • ev x) = 0 := by
        rw [Finset.sum_neg_distrib, hsum, neg_zero]
      exact (Finset.sum_congr rfl fun x _ => neg_smul (coeff x) (ev x)).trans hneg
    · exact ⟨coeff, hsum, x₀, hgt⟩
  obtain ⟨c, hc_sum, x₁, hx₁_pos⟩ := hpos_ex
  let T : Finset (BitString n) := S.filter fun x => ∃ hx : x ∈ S, 0 < c ⟨x, hx⟩
  have hT_sub : T ⊆ S := filter_subset _ _
  obtain ⟨A, hA_mem, hSA⟩ := hshat hT_sub
  obtain ⟨p, hp_mem, hp_sign⟩ := h𝒜 A hA_mem
  have hzero : ∑ x : S, c x * p x.1 = 0 := by
    have heval := congrArg (fun f : Module.Dual ℝ (lowDegree ℝ (Fin n) d) => f ⟨p, hp_mem⟩) hc_sum
    simpa [ev, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using heval
  have hterm_le : ∀ x : S, c x * p x.1 ≤ 0 := by
    intro x
    by_cases hcx : 0 < c x
    · have hxT : x.1 ∈ T := mem_filter.2 ⟨x.2, ⟨x.2, hcx⟩⟩
      have hxA : x.1 ∈ A := by
        rw [← hSA] at hxT
        exact (mem_inter.1 hxT).2
      have hpx : p x.1 < 0 := (hp_sign x.1).2 hxA
      exact (mul_neg_of_pos_of_neg hcx hpx).le
    · push Not at hcx
      have hxT : x.1 ∉ T := by
        intro hmem
        obtain ⟨_, hx', hgt⟩ := mem_filter.1 hmem
        exact not_lt.2 hcx hgt
      have hxA : x.1 ∉ A := fun hmem => hxT (by rw [← hSA]; exact mem_inter.2 ⟨x.2, hmem⟩)
      have hpx : 0 ≤ p x.1 := not_lt.1 fun hlt => hxA ((hp_sign x.1).1 hlt)
      exact mul_nonpos_of_nonpos_of_nonneg hcx hpx
  have hstrict : c x₁ * p x₁.1 < 0 := by
    have hxT : x₁.1 ∈ T := mem_filter.2 ⟨x₁.2, ⟨x₁.2, hx₁_pos⟩⟩
    have hxA : x₁.1 ∈ A := by
      rw [← hSA] at hxT
      exact (mem_inter.1 hxT).2
    exact mul_neg_of_pos_of_neg hx₁_pos ((hp_sign x₁.1).2 hxA)
  have hsum_neg : ∑ x : S, c x * p x.1 < 0 := by
    have hlt : ∑ x : S, c x * p x.1 < ∑ _x : S, (0 : ℝ) :=
      sum_lt_sum (fun x _ => hterm_le x) ⟨x₁, mem_univ x₁, hstrict⟩
    simpa using hlt
  linarith

/-- The number of `n`-bit Boolean functions of sign degree at most `d` is at most
`∑_{k ≤ D} (2^n).choose k`, where `D = #{S : Finset (Fin n) | #S ≤ d}`. -/
theorem card_signDegree_le_le_sum_choose (n d : ℕ) :
    #{f : BooleanFunction n | signDegree f ≤ d} ≤
      ∑ k ∈ Iic #{S : Finset (Fin n) | #S ≤ d}, (2 ^ n).choose k := by
  classical
  let 𝒜 : Finset (Finset (BitString n)) :=
    univ.filter fun A => ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x, p x < 0 ↔ x ∈ A
  have hinj : #{f : BooleanFunction n | signDegree f ≤ d} ≤ #𝒜 := by
    refine card_le_card_of_injOn (fun f => univ.filter fun x => f x = true) ?_ ?_
    · intro f hf
      have hdeg : signDegree f ≤ d := (mem_filter.1 hf).2
      obtain ⟨p, hp, hpsign⟩ := exists_mem_lowDegree_signDegree f
      exact mem_filter.2 ⟨mem_univ _, ⟨p, lowDegree_mono hdeg hp, fun x => by simpa using hpsign x⟩⟩
    · intro f _ g _ hfg
      funext x
      have hfg' : (univ.filter fun y => f y = true) = (univ.filter fun y => g y = true) := hfg
      have hx : x ∈ univ.filter (fun y => f y = true) ↔ x ∈ univ.filter (fun y => g y = true) := by
        rw [hfg']
      simpa using hx
  have hvc : 𝒜.vcDim ≤ #{S : Finset (Fin n) | #S ≤ d} := by
    have hfr : Module.finrank ℝ (lowDegree ℝ (Fin n) d) = #{S : Finset (Fin n) | #S ≤ d} := by
      convert finrank_lowDegree (K := ℝ) (ι := Fin n) d
    rw [← hfr]
    refine Finset.sup_le fun S hS => ?_
    by_contra hgt
    push Not at hgt
    exact not_shatters_signSupport_of_finrank_lt n d 𝒜 (fun _ hA => (mem_filter.1 hA).2)
      S hgt (Finset.mem_shatterer.1 hS)
  have hcard_bs : Fintype.card (BitString n) = 2 ^ n := by
    simp [BitString]
  have hstep : #{f : BooleanFunction n | signDegree f ≤ d} ≤
      ∑ k ∈ Iic #{S : Finset (Fin n) | #S ≤ d}, (2 ^ n).choose k :=
    calc #{f : BooleanFunction n | signDegree f ≤ d}
        ≤ #𝒜 := hinj
      _ ≤ #𝒜.shatterer := Finset.card_le_card_shatterer 𝒜
      _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card (BitString n)).choose k :=
          Finset.card_shatterer_le_sum_vcDim
      _ ≤ ∑ k ∈ Iic #{S : Finset (Fin n) | #S ≤ d}, (2 ^ n).choose k := by
          rw [hcard_bs]
          exact sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 hvc)
  convert hstep

private theorem sum_two_mul_sub_sq_mul_choose (N : ℕ) :
    ∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ)) ^ 2 * (N.choose k : ℝ) =
      (N : ℝ) * 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsum0 : ∑ k ∈ range (N + 1), (N.choose k : ℝ) = 2 ^ N := by
      exact_mod_cast Nat.sum_range_choose N
    have hsplit : ∑ k ∈ range (N + 2),
        (2 * (k : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 * ((N + 1).choose k : ℝ) =
        ∑ k ∈ range (N + 1), ((2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ) +
          (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 * (N.choose k : ℝ)) := by
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_zero, mul_zero, zero_sub, Nat.cast_one, mul_one]
      have hbody : ∑ k ∈ range (N + 1),
          (2 * ((k + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 * ((N + 1).choose (k + 1) : ℝ) =
          ∑ k ∈ range (N + 1), (2 * ((k + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 *
            ((N.choose k : ℝ) + (N.choose (k + 1) : ℝ)) := by
        refine sum_congr rfl fun k _ => by
          rw [Nat.choose_succ_succ]
          push_cast
          rfl
      rw [hbody]
      have hsplit2 : ∑ k ∈ range (N + 1),
          (2 * ((k + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 *
            ((N.choose k : ℝ) + (N.choose (k + 1) : ℝ)) =
          (∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 * (N.choose k : ℝ)) +
          (∑ k ∈ range (N + 1), (2 * ((k + 1 : ℕ) : ℝ) - (N : ℝ) - 1) ^ 2 *
            (N.choose (k + 1) : ℝ)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun k _ => by push_cast; ring
      rw [hsplit2]
      have hshift :
          (∑ k ∈ range (N + 1), (2 * ((k + 1 : ℕ) : ℝ) - (N : ℝ) - 1) ^ 2 *
            (N.choose (k + 1) : ℝ)) + (-((N + 1 : ℕ) : ℝ)) ^ 2 =
          ∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ) := by
        have hstep := sum_range_succ'
          (fun k => (2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ)) (N + 1)
        have hlast : (2 * ((N + 1 : ℕ) : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose (N + 1) : ℝ) = 0 := by
          simp
        have hsucc := sum_range_succ
          (fun k => (2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ)) (N + 1)
        rw [hlast, add_zero] at hsucc
        rw [← hsucc, hstep]
        simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.choose_zero_right, Nat.cast_one, mul_one]
        push_cast
        ring
      rw [sum_add_distrib]
      linarith
    rw [hsplit]
    have hsimp : ∑ k ∈ range (N + 1), ((2 * (k : ℝ) - (N : ℝ) - 1) ^ 2 * (N.choose k : ℝ) +
          (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 * (N.choose k : ℝ)) =
        2 * (∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ)) ^ 2 * (N.choose k : ℝ)) +
        2 * (∑ k ∈ range (N + 1), (N.choose k : ℝ)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => by ring
    rw [hsimp, ih, hsum0]
    push_cast
    ring

private theorem card_lowDegree_lt_half_le (n : ℕ) (hn : 2 ≤ n) :
    2 * #{S : Finset (Fin n) | #S ≤ n / 2 - 1} + n.choose (n / 2) ≤ 2 ^ n := by
  have hsum : #{S : Finset (Fin n) | #S ≤ n / 2 - 1} =
      ∑ k ∈ range (n / 2), n.choose k := by
    have hpart : (univ.filter fun S : Finset (Fin n) => #S ≤ n / 2 - 1) =
        (range (n / 2)).biUnion (fun k => (univ : Finset (Fin n)).powersetCard k) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_powersetCard]
      exact ⟨fun h => ⟨#S, by omega, subset_univ S, rfl⟩, fun ⟨k, hk, _, hSk⟩ => by omega⟩
    rw [hpart, card_biUnion]
    · refine sum_congr rfl fun k _ => ?_
      rw [card_powersetCard, card_fin]
    · intro a _ b _ hab
      exact Finset.disjoint_left.2 fun S hSa hSb =>
        hab ((mem_powersetCard.1 hSa).2.symm.trans (mem_powersetCard.1 hSb).2)
  rw [hsum]
  have htotal : ∑ k ∈ range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n
  let A : Finset ℕ := range (n / 2)
  let B : Finset ℕ := (range (n / 2)).image (fun k => n - k)
  let C : Finset ℕ := {n / 2}
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hxB
    rw [mem_range] at hxA hk
    omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_singleton_right, mem_range]
    omega
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_singleton_right, mem_image]
    rintro ⟨k, hk, heq⟩
    rw [mem_range] at hk
    omega
  have hsub : A ∪ B ∪ C ⊆ range (n + 1) := by
    intro x hx
    simp only [mem_union, A, B, C, mem_range, mem_image, mem_singleton] at hx ⊢
    rcases hx with (h | ⟨k, hk, rfl⟩) | rfl <;> omega
  have hsum_B : ∑ k ∈ B, n.choose k = ∑ k ∈ A, n.choose k := by
    rw [sum_image (fun a ha b hb hab => by
      rw [Finset.mem_coe, mem_range] at ha hb; omega)]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    exact Nat.choose_symm (by omega)
  have hle : ∑ k ∈ A ∪ B ∪ C, n.choose k ≤ ∑ k ∈ range (n + 1), n.choose k :=
    sum_le_sum_of_subset hsub
  rw [sum_union (Finset.disjoint_union_left.2 ⟨hAC, hBC⟩), sum_union hAB, hsum_B,
    sum_singleton, htotal] at hle
  simp only [A] at hle
  omega

/-- For every `n ≥ 2`, the fraction of `n`-bit Boolean functions with `signDegree f < n / 2` is at
most `(n + 1)² / 2^n`. -/
theorem fraction_signDegree_lt_half_le (n : ℕ) (hn : 2 ≤ n) :
    (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤
      ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n := by
  set D := #{S : Finset (Fin n) | #S ≤ n / 2 - 1}
  set N := 2 ^ n
  have hle_deg : #{f : BooleanFunction n | signDegree f < n / 2} ≤
      #{f : BooleanFunction n | signDegree f ≤ n / 2 - 1} :=
    card_le_card fun f hf => mem_filter.2 ⟨mem_univ f, by have := (mem_filter.1 hf).2; omega⟩
  have hcount : (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) ≤
      ∑ k ∈ Iic D, (N.choose k : ℝ) := by
    exact_mod_cast hle_deg.trans (card_signDegree_le_le_sum_choose n (n / 2 - 1))
  have hmid_lb : (N : ℝ) ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by
    have h1 : 2 ^ n = ∑ r ∈ range (n + 1), n.choose r := (Nat.sum_range_choose n).symm
    have h2 : ∑ r ∈ range (n + 1), n.choose r ≤ ∑ _r ∈ range (n + 1), n.choose (n / 2) :=
      sum_le_sum fun r _ => Nat.choose_le_middle r n
    simp only [sum_const, card_range, smul_eq_mul] at h2
    exact_mod_cast h1.le.trans h2
  have hD_gap : (n.choose (n / 2) : ℝ) ≤ (N : ℝ) - 2 * (D : ℝ) := by
    have := card_lowDegree_lt_half_le n hn
    have hcast : 2 * (D : ℝ) + (n.choose (n / 2) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have hgap_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (Nat.div_le_self n 2))
  have hD_le_N : D ≤ N := by
    have := card_lowDegree_lt_half_le n hn
    omega
  have hcheb : (n.choose (n / 2) : ℝ) ^ 2 * (∑ k ∈ Iic D, (N.choose k : ℝ)) ≤
      (N : ℝ) * (2 : ℝ) ^ N := by
    rw [mul_sum]
    calc ∑ k ∈ Iic D, (n.choose (n / 2) : ℝ) ^ 2 * (N.choose k : ℝ)
        ≤ ∑ k ∈ Iic D, (2 * (k : ℝ) - (N : ℝ)) ^ 2 * (N.choose k : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hkD : (k : ℝ) ≤ D := by exact_mod_cast Finset.mem_Iic.1 hk
          have hdiff : (n.choose (n / 2) : ℝ) ≤ (N : ℝ) - 2 * (k : ℝ) := by linarith
          have hsq : (n.choose (n / 2) : ℝ) ^ 2 ≤ (2 * (k : ℝ) - (N : ℝ)) ^ 2 := by
            nlinarith
          exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ range (N + 1), (2 * (k : ℝ) - (N : ℝ)) ^ 2 * (N.choose k : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => by positivity)
          exact mem_range.2 (Nat.lt_succ_of_le ((Finset.mem_Iic.1 hk).trans hD_le_N))
      _ = (N : ℝ) * (2 : ℝ) ^ N := sum_two_mul_sub_sq_mul_choose N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hmid_sq : (N : ℝ) ^ 2 ≤ (((n : ℝ) + 1) * (n.choose (n / 2) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hN_pos.le hmid_lb 2
  have hmain : (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) * (N : ℝ) ≤
      ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ N := by
    have hmul : (n.choose (n / 2) : ℝ) ^ 2 *
        (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ N :=
      (mul_le_mul_of_nonneg_left hcount (sq_nonneg _)).trans hcheb
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  have hN_eq : (2 : ℝ) ^ n = (N : ℝ) := by simp [N]
  rw [hN_eq, div_le_div_iff₀ h2N_pos hN_pos]
  exact hmain

/-- For every fixed `0 < ε < 1`, as `n → ∞`, the fraction of `n`-bit Boolean functions satisfying
`complexity f ≤ 5 * maxApproxNdeg ε f` tends to `1`. -/
theorem almost_all_boolean_functions_satisfy_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto
      (fun n : ℕ =>
        (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) /
          (2 : ℝ) ^ (2 ^ n))
      Filter.atTop (nhds 1) := by
  have hgood : ∀ n : ℕ, 2 ≤ n →
      1 - ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n ≤
        (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) /
          (2 : ℝ) ^ (2 ^ n) := by
    intro n hn
    have hsub : (univ.filter fun f : BooleanFunction n => n / 2 ≤ signDegree f) ⊆
        (univ.filter fun f : BooleanFunction n => complexity f ≤ 5 * maxApproxNdeg ε f) := by
      intro f hf
      have hsd : n / 2 ≤ signDegree f := (mem_filter.1 hf).2
      have hM := signDegree_le_two_mul_maxApproxNdeg hε0 hε1 f
      have hD : complexity f ≤ n := by
        simpa [Fintype.card_fin] using complexity_le_card f
      have hM1 : 1 ≤ maxApproxNdeg ε f := by omega
      exact mem_filter.2 ⟨mem_univ f, by omega⟩
    have hcard_total : #(univ : Finset (BooleanFunction n)) = 2 ^ (2 ^ n) := by
      simp [BooleanFunction, BitString]
    have hcompl : #{f : BooleanFunction n | n / 2 ≤ signDegree f} +
        #{f : BooleanFunction n | signDegree f < n / 2} = 2 ^ (2 ^ n) := by
      have hdisj : Disjoint (univ.filter fun f : BooleanFunction n => n / 2 ≤ signDegree f)
          (univ.filter fun f : BooleanFunction n => signDegree f < n / 2) := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        have h1 := (mem_filter.1 hf1).2
        have h2 := (mem_filter.1 hf2).2
        omega
      have hunion : (univ.filter fun f : BooleanFunction n => n / 2 ≤ signDegree f) ∪
          (univ.filter fun f : BooleanFunction n => signDegree f < n / 2) = univ := by
        ext f
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        omega
      rw [← card_union_of_disjoint hdisj, hunion, hcard_total]
    have hle_good : #{f : BooleanFunction n | n / 2 ≤ signDegree f} ≤
        #{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} := card_le_card hsub
    have hbad := fraction_signDegree_lt_half_le n hn
    have h2N : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have hcomplR : (#{f : BooleanFunction n | n / 2 ≤ signDegree f} : ℝ) +
        (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) = (2 : ℝ) ^ (2 ^ n) := by
      exact_mod_cast hcompl
    have hge : 1 - (#{f : BooleanFunction n | signDegree f < n / 2} : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤
        (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) /
          (2 : ℝ) ^ (2 ^ n) := by
      have hcast : (#{f : BooleanFunction n | n / 2 ≤ signDegree f} : ℝ) ≤
          (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) := by
        exact_mod_cast hle_good
      rw [sub_div' h2N.ne', div_le_div_iff_of_pos_right h2N]
      linarith
    linarith
  have hle1 : ∀ n : ℕ,
      (#{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} : ℝ) /
        (2 : ℝ) ^ (2 ^ n) ≤ 1 := by
    intro n
    have h2N : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    rw [div_le_one h2N]
    have hcard : #{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f} ≤ 2 ^ (2 ^ n) := by
      calc #{f : BooleanFunction n | complexity f ≤ 5 * maxApproxNdeg ε f}
          ≤ #(univ : Finset (BooleanFunction n)) := card_le_card (subset_univ _)
        _ = 2 ^ (2 ^ n) := by simp [BooleanFunction, BitString]
    exact_mod_cast hcard
  have htail : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have hbound : ∀ n : ℕ, 10 ≤ n → ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n ≤ 24 / (n : ℝ) := by
      intro n hn
      have hbin : (n.choose 3 : ℝ) ≤ (2 : ℝ) ^ n := by
        have h1 : n.choose 3 ≤ ∑ k ∈ range (n + 1), n.choose k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
        rw [Nat.sum_range_choose] at h1
        exact_mod_cast h1
      have hch3 : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
        have hnat : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
          have := Nat.descFactorial_eq_factorial_mul_choose n 3
          simp [Nat.descFactorial_succ, Nat.factorial] at this
          linarith
        have hR : (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
          have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega)
          have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            simpa using Nat.cast_sub (R := ℝ) (show 2 ≤ n by omega)
          have hcast := congrArg (Nat.cast (R := ℝ)) hnat
          push_cast [h1, h2] at hcast
          linarith
        linarith
      have hnR : (10 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hdiv : Filter.Tendsto (fun n : ℕ => (24 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv ?_ ?_
    · exact Filter.Eventually.of_forall fun n => by positivity
    · exact Filter.eventually_atTop.2 ⟨10, hbound⟩
  have h1 : Filter.Tendsto (fun n : ℕ => 1 - ((n : ℝ) + 1) ^ 2 / (2 : ℝ) ^ n)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
    (Filter.eventually_atTop.2 ⟨2, hgood⟩) (Filter.Eventually.of_forall hle1)

/-- For every Boolean function `f` and `0 ≤ ε ≤ 1`,
`approxRationalDeg ε f ≤ 2 * maxApproxNdeg ε f`. -/
theorem approxRationalDeg_le_two_mul_maxApproxNdeg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {n : ℕ} (f : BooleanFunction n) :
    approxRationalDeg ε f ≤ 2 * maxApproxNdeg ε f := by
  obtain ⟨p, hp_deg, hp0, hp1⟩ := exists_mem_lowDegree_approxNdeg hε0 f
  obtain ⟨q, hq_deg, hq0, hq1⟩ := exists_mem_lowDegree_approxNdeg hε0 (negBool f)
  have hp_le : p ∈ lowDegree ℝ (Fin n) (maxApproxNdeg ε f) :=
    lowDegree_mono (le_max_left _ _) hp_deg
  have hq_le : q ∈ lowDegree ℝ (Fin n) (maxApproxNdeg ε f) :=
    lowDegree_mono (le_max_right _ _) hq_deg
  set P : BitString n → ℝ := p ^ 2
  set Q : BitString n → ℝ := p ^ 2 + q ^ 2
  have hP_deg : P ∈ lowDegree ℝ (Fin n) (2 * maxApproxNdeg ε f) := pow_mem_lowDegree hp_le 2
  have hQ_deg : Q ∈ lowDegree ℝ (Fin n) (2 * maxApproxNdeg ε f) :=
    Submodule.add_mem _ (pow_mem_lowDegree hp_le 2) (pow_mem_lowDegree hq_le 2)
  have hQ_pos : ∀ x, 1 ≤ Q x := by
    intro x
    cases hx : f x with
    | false =>
      have hq_ge : 1 ≤ |q x| := hq1 x (by simp [negBool, hx])
      have hq_sq : 1 ≤ q x ^ 2 := by nlinarith [sq_abs (q x)]
      simp only [Q, Pi.add_apply, Pi.pow_apply]
      nlinarith [sq_nonneg (p x)]
    | true =>
      have hp_ge : 1 ≤ |p x| := hp1 x hx
      have hp_sq : 1 ≤ p x ^ 2 := by nlinarith [sq_abs (p x)]
      simp only [Q, Pi.add_apply, Pi.pow_apply]
      nlinarith [sq_nonneg (q x)]
  refine approxRationalDeg_le_of_mem_lowDegree hP_deg hQ_deg
    ⟨fun x => (lt_of_lt_of_le zero_lt_one (hQ_pos x)).ne', fun x => ?_⟩
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hQx : 0 < Q x := lt_of_lt_of_le zero_lt_one (hQ_pos x)
  cases hx : f x with
  | false =>
    have hp_sq : p x ^ 2 ≤ ε ^ 2 := by nlinarith [sq_abs (p x), abs_nonneg (p x), hp0 x hx]
    simp only [bitVal_false, zero_sub, abs_neg, P, Pi.pow_apply]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg (p x)) hQx.le)]
    calc p x ^ 2 / Q x ≤ p x ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (hQ_pos x)
      _ = p x ^ 2 := div_one _
      _ ≤ ε := hp_sq.trans hεsq
  | true =>
    have hq_sq : q x ^ 2 ≤ ε ^ 2 := by
      nlinarith [sq_abs (q x), abs_nonneg (q x), hq0 x (by simp [negBool, hx])]
    have hQx' : p x ^ 2 + q x ^ 2 ≠ 0 := hQx.ne'
    have hsub : 1 - P x / Q x = q x ^ 2 / Q x := by
      simp only [P, Q, Pi.add_apply, Pi.pow_apply]
      field_simp [hQx']
      ring
    rw [bitVal_true, hsub, abs_of_nonneg (div_nonneg (sq_nonneg (q x)) hQx.le)]
    calc q x ^ 2 / Q x ≤ q x ^ 2 / 1 :=
          div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one (hQ_pos x)
      _ = q x ^ 2 := div_one _
      _ ≤ ε := hq_sq.trans hεsq

end CslibFrontier.QueryComplexity
