/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Random Restrictions and Polynomial-Hash Construction

This module formalizes independent `p`-random restrictions and `(p, k)`-regular (`k`-wise
independent) random restrictions on Boolean functions under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- Single-coordinate and product probability weights for independent `p`-random restrictions.
- `(p, k)`-regular random restrictions (`IsRegularRestriction`) and exact expectation matching with
  independent `p`-random restrictions on functions depending on at most `k` coordinates.
- Sequential composition of independent regular restrictions (`composeRegularPMF`), proving that
  composing `t` independent `(p, k)`-regular restrictions yields a `(p^t, k)`-regular restriction.
- Explicit `(2^{-r'}, k)`-regular random restrictions (`joffeRegularPMF`) via `k`-wise
  independent polynomial hash families over finite binary fields.
- Unconditional base-case and Khrapchenko quadratic-exponent sharpness bounds for De Morgan
  formula size under random restrictions (`expect_formulaSize_randomRestriction_proj` and
  `parity_randomRestriction_lower_bound`).

## Main definitions

- `CslibFrontier.Circuits.Boolean.restrictionCoordProb`
- `CslibFrontier.Circuits.Boolean.randomRestrictionProb`
- `CslibFrontier.Circuits.Boolean.pmfExpect`
- `CslibFrontier.Circuits.Boolean.IsRegularRestriction`
- `CslibFrontier.Circuits.Boolean.composeRestriction`
- `CslibFrontier.Circuits.Boolean.composePMF`
- `CslibFrontier.Circuits.Boolean.composeRegularPMF`
- `CslibFrontier.Circuits.Boolean.joffeRegularPMF`

## Main results

- `CslibFrontier.Circuits.Boolean.sum_randomRestrictionProb`
- `CslibFrontier.Circuits.Boolean.IsRegularRestriction.composeRegularPMF`
- `CslibFrontier.Circuits.Boolean.pmfExpect_eq_independent_of_dependsOn`
- `CslibFrontier.Circuits.Boolean.isRegularRestriction_joffeRegularPMF`
- `CslibFrontier.Circuits.Boolean.expect_formulaSize_randomRestriction_proj`
- `CslibFrontier.Circuits.Boolean.parity_randomRestriction_lower_bound`
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Independent and `(p, k)`-Regular Random Restrictions -/

/-- Single-coordinate probability mass of a `p`-random restriction: `p` for `*` (`none`),
`(1 - p) / 2` for `0` (`some false`) and `1` (`some true`). -/
noncomputable def restrictionCoordProb (p : ℝ) : Option Bool → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- `restrictionCoordProb p none = p`. -/
@[simp]
theorem restrictionCoordProb_none (p : ℝ) : restrictionCoordProb p none = p := by rfl

/-- `restrictionCoordProb p (some b) = (1 - p) / 2`. -/
@[simp]
theorem restrictionCoordProb_some (p : ℝ) (b : Bool) :
    restrictionCoordProb p (some b) = (1 - p) / 2 := by rfl

/-- Probability mass of a partial assignment `ρ : PartialAssignment (Fin n)` under the
independent `p`-random restriction distribution `R_p`. -/
noncomputable def randomRestrictionProb {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n)) : ℝ :=
  ∏ i : Fin n, restrictionCoordProb p (ρ i)

/-- Single-coordinate weights are nonnegative for `p ∈ [0, 1]`. -/
theorem restrictionCoordProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : Option Bool) :
    0 ≤ restrictionCoordProb p v := by
  cases v with
  | none => exact hp0
  | some _ => dsimp [restrictionCoordProb]; linarith

/-- Single-coordinate weights sum to `1`. -/
theorem sum_restrictionCoordProb (p : ℝ) :
    ∑ v : Option Bool, restrictionCoordProb p v = 1 := by
  have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
    ext v; cases v with
    | none => simp
    | some b => cases b <;> simp
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true]
  dsimp [restrictionCoordProb]
  ring

/-- `randomRestrictionProb p ρ ≥ 0` for `p ∈ [0, 1]`. -/
theorem randomRestrictionProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : PartialAssignment (Fin n)) :
    0 ≤ randomRestrictionProb p ρ :=
  Finset.prod_nonneg fun _ _ ↦ restrictionCoordProb_nonneg hp0 hp1 _

/-- The independent `p`-random restriction weights sum to `1` over `PartialAssignment (Fin n)`. -/
theorem sum_randomRestrictionProb (n : ℕ) (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n), randomRestrictionProb p ρ = 1 := by
  unfold randomRestrictionProb
  rw [← Fintype.prod_sum (fun (_ : Fin n) (v : Option Bool) => restrictionCoordProb p v)]
  simp only [sum_restrictionCoordProb, Finset.prod_const_one]

/-- Expected value of a real-valued function under a `PMF` on a finite type. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * f a

/-- Expansion of `pmfExpect` as a finite weighted sum. -/
theorem pmfExpect_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    pmfExpect μ f = ∑ a : α, (μ a).toReal * f a := by
  rfl

/-- Total real probability mass of a `PMF` on a finite type equals `1`. -/
theorem sum_toReal_pmf {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h1 : ∑ a : α, μ a = 1 := by simpa using μ.tsum_coe
  have hne : ∀ a ∈ (Finset.univ : Finset α), μ a ≠ ⊤ := fun a _ ↦ PMF.apply_ne_top μ a
  have h2 := ENNReal.toReal_sum hne
  rw [h1, ENNReal.toReal_one] at h2
  exact h2.symm

/-- Linearity of `pmfExpect` under addition. -/
theorem pmfExpect_add {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun a => f a + g a) = pmfExpect μ f + pmfExpect μ g := by
  unfold pmfExpect
  simp only [mul_add, Finset.sum_add_distrib]

/-- Linearity of `pmfExpect` under scalar multiplication. -/
theorem pmfExpect_const_mul {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun a => c * f a) = c * pmfExpect μ f := by
  unfold pmfExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Expectation of a constant function under a `PMF` equals that constant. -/
theorem pmfExpect_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ => c) = c := by
  unfold pmfExpect
  rw [← Finset.sum_mul]
  have hsum : ∑ a : α, (μ a).toReal = 1 := by
    have h1 : ∑ a : α, μ a = 1 := by simpa using μ.tsum_coe
    have hne : ∀ a ∈ (Finset.univ : Finset α), μ a ≠ ⊤ := fun a _ ↦ PMF.apply_ne_top μ a
    have h2 := ENNReal.toReal_sum hne
    rw [h1, ENNReal.toReal_one] at h2
    exact h2.symm
  rw [hsum, one_mul]

/-- Monotonicity of `pmfExpect`. -/
theorem pmfExpect_le_pmfExpect {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ a, f a ≤ g a) : pmfExpect μ f ≤ pmfExpect μ g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

/-- Expectation under `PMF.map` equals expectation of the composed function. -/
theorem pmfExpect_map {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α) (g : α → β)
    (f : β → ℝ) : pmfExpect (PMF.map g μ) f = pmfExpect μ (f ∘ g) := by
  classical
  unfold pmfExpect
  have hmap : ∀ b : β, ((PMF.map g μ) b).toReal = ∑ a ∈ Finset.univ.filter (fun a => g a = b),
      (μ a).toReal := by
    intro b
    rw [PMF.map_apply, tsum_fintype]
    have hfilt : ∑ a : α, (if b = g a then μ a else 0) =
        ∑ a ∈ Finset.univ.filter (fun a => g a = b), μ a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : g a = b
      · simp [h]
      · have h' : b ≠ g a := Ne.symm h
        simp [h, h']
    rw [hfilt, ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a)]
  simp_rw [hmap, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  change (μ a).toReal * f b = (μ a).toReal * f (g a)
  rw [(Finset.mem_filter.mp ha).2]

/-- A random restriction `μ : PMF (PartialAssignment (Fin n))` is `(p, k)`-regular if for every
coordinate set `S : Finset (Fin n)` of size `≤ k` and every pattern `v : S → Option Bool`,
the marginal probability of `ρ|_S = v` matches the independent `p`-random restriction product
`∏ i : S, restrictionCoordProb p (v i)`, together with singleton marginals matching
`restrictionCoordProb p`. -/
def IsRegularRestriction {n : ℕ} (p : ℝ) (k : ℕ)
    (μ : PMF (PartialAssignment (Fin n))) : Prop :=
  (∀ (i : Fin n) (v : Option Bool),
    ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ρ i = v), (μ ρ).toReal =
      restrictionCoordProb p v) ∧
  (∀ (S : Finset (Fin n)), S.card ≤ k → ∀ v : S → Option Bool,
    ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ∀ i : S, ρ i.1 = v i),
      (μ ρ).toReal = ∏ i : S, restrictionCoordProb p (v i))

/-- Monotonicity of `IsRegularRestriction` in the independence parameter `k`. -/
theorem IsRegularRestriction.mono {n : ℕ} {p : ℝ} {k₁ k₂ : ℕ}
    {μ : PMF (PartialAssignment (Fin n))} (h : IsRegularRestriction p k₂ μ) (hk : k₁ ≤ k₂) :
    IsRegularRestriction p k₁ μ :=
  ⟨h.1, fun S hS v ↦ h.2 S (le_trans hS hk) v⟩

/-- Single-coordinate marginal identity for a `(p, k)`-regular restriction. -/
theorem IsRegularRestriction.single_marginal {n : ℕ} {p : ℝ} {k : ℕ}
    {μ : PMF (PartialAssignment (Fin n))} (h : IsRegularRestriction p k μ)
    (i : Fin n) (v : Option Bool) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ρ i = v), (μ ρ).toReal =
      restrictionCoordProb p v :=
  h.1 i v

/-- Joint marginal identity on any coordinate subset `S` of size `≤ k` for a `(p, k)`-regular
restriction. -/
theorem IsRegularRestriction.subset_marginal {n : ℕ} {p : ℝ} {k : ℕ}
    {μ : PMF (PartialAssignment (Fin n))} (h : IsRegularRestriction p k μ)
    (S : Finset (Fin n)) (hS : S.card ≤ k) (v : S → Option Bool) :
    ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ∀ i : S, ρ i.1 = v i),
      (μ ρ).toReal = ∏ i : S, restrictionCoordProb p (v i) :=
  h.2 S hS v

/-- If every weighted term `(μ a).toReal * f a` vanishes, then `pmfExpect μ f = 0`. -/
theorem pmfExpect_eq_zero_of_forall_mul_eq_zero {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    (h : ∀ a : α, (μ a).toReal * f a = 0) :
    pmfExpect μ f = 0 :=
  Finset.sum_eq_zero fun a _ ↦ h a

/-- Sequential composition of two partial assignments: `(composeRestriction ρ₁ ρ₂) i` equals
`ρ₁ i` if `ρ₁ i ≠ none`, and `ρ₂ i` otherwise. -/
def composeRestriction {n : ℕ} (ρ₁ ρ₂ : PartialAssignment (Fin n)) :
    PartialAssignment (Fin n) :=
  fun i => match ρ₁ i with
    | some b => some b
    | none => ρ₂ i

/-- Coordinate evaluation of `composeRestriction`. -/
theorem composeRestriction_apply {n : ℕ} (ρ₁ ρ₂ : PartialAssignment (Fin n)) (i : Fin n) :
    composeRestriction ρ₁ ρ₂ i = match ρ₁ i with | some b => some b | none => ρ₂ i := by
  rfl

/-- Applying `ρ₂.fill` after `ρ₁.fill` equals `(composeRestriction ρ₁ ρ₂).fill`. -/
theorem fill_composeRestriction {n : ℕ} (ρ₁ ρ₂ : PartialAssignment (Fin n)) (x : BitString n) :
    ρ₁.fill (ρ₂.fill x) = (composeRestriction ρ₁ ρ₂).fill x := by
  funext i
  unfold PartialAssignment.fill composeRestriction
  cases h : ρ₁ i <;> simp

/-- Composition of a Boolean function with `ρ₁.fill` then `ρ₂.fill`. -/
theorem comp_fill_composeRestriction {n : ℕ} (f : BooleanFunction n)
    (ρ₁ ρ₂ : PartialAssignment (Fin n)) :
    (f ∘ ρ₁.fill) ∘ ρ₂.fill = f ∘ (composeRestriction ρ₁ ρ₂).fill := by
  funext x
  simp [Function.comp, fill_composeRestriction]

/-- Independent product composition of two random restrictions `μ₁` and `μ₂`. -/
noncomputable def composePMF {n : ℕ} (μ₁ μ₂ : PMF (PartialAssignment (Fin n))) :
    PMF (PartialAssignment (Fin n)) :=
  μ₁.bind fun ρ₁ => PMF.map (composeRestriction ρ₁) μ₂

/-- Composition of `t` independent copies of a random restriction `μ` (`t ≥ 1` gives
`ρ₁ ∘ ... ∘ ρ_t`; `t = 0` is the empty restriction `none` everywhere). -/
noncomputable def composeRegularPMF {n : ℕ} (μ : PMF (PartialAssignment (Fin n))) :
    ℕ → PMF (PartialAssignment (Fin n))
  | 0 => PMF.pure (fun _ => none)
  | t + 1 => composePMF (composeRegularPMF μ t) μ

/-- Recursive step characterization of `composeRegularPMF` support. -/
theorem mem_support_composeRegularPMF_succ {n : ℕ} {μ : PMF (PartialAssignment (Fin n))}
    {t : ℕ} {ρ : PartialAssignment (Fin n)} :
    ρ ∈ (composeRegularPMF μ (t + 1)).support ↔
      ∃ ρ₁ ∈ (composeRegularPMF μ t).support, ∃ ρ₂ ∈ μ.support, composeRestriction ρ₁ ρ₂ = ρ := by
  simp only [composeRegularPMF, composePMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]

/-- `composeRegularPMF μ 1 = μ`. -/
theorem composeRegularPMF_one {n : ℕ} (μ : PMF (PartialAssignment (Fin n))) :
    composeRegularPMF μ 1 = μ := by
  ext ρ
  simp only [composeRegularPMF, composePMF, PMF.pure_bind, PMF.map_apply]
  have hcomp : ∀ ρ₂ : PartialAssignment (Fin n),
      composeRestriction (fun _ => none) ρ₂ = ρ₂ := fun _ ↦ rfl
  simp [hcomp]

/-- Recursive step equation for `composeRegularPMF`. -/
theorem composeRegularPMF_succ {n : ℕ} (μ : PMF (PartialAssignment (Fin n))) (t : ℕ) :
    composeRegularPMF μ (t + 1) = composePMF (composeRegularPMF μ t) μ := by
  rfl

/-- Expectation under `composePMF μ₁ μ₂` factors as an iterated expectation. -/
theorem pmfExpect_composePMF {n : ℕ} (μ₁ μ₂ : PMF (PartialAssignment (Fin n)))
    (g : PartialAssignment (Fin n) → ℝ) :
    pmfExpect (composePMF μ₁ μ₂) g =
      pmfExpect μ₁ (fun ρ₁ => pmfExpect μ₂ (fun ρ₂ => g (composeRestriction ρ₁ ρ₂))) := by
  classical
  unfold composePMF pmfExpect
  have hbind : ∀ ρ : PartialAssignment (Fin n),
      ((μ₁.bind fun ρ₁ => PMF.map (composeRestriction ρ₁) μ₂) ρ).toReal =
        ∑ ρ₁ : PartialAssignment (Fin n), (μ₁ ρ₁).toReal *
          ∑ ρ₂ ∈ Finset.univ.filter (fun ρ₂ => composeRestriction ρ₁ ρ₂ = ρ), (μ₂ ρ₂).toReal := by
    intro ρ
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
      rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
      congr 1
      have hfilt : (∑ b : PartialAssignment (Fin n),
          @ite ENNReal (ρ = composeRestriction ρ₁ b) (Classical.propDecidable _) (μ₂ b) 0) =
          ∑ ρ₂ ∈ Finset.univ.filter (fun ρ₂ => composeRestriction ρ₁ ρ₂ = ρ), μ₂ ρ₂ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ρ₂ _ ↦ ?_
        by_cases h : composeRestriction ρ₁ ρ₂ = ρ
        · simp [h]
        · have h' : ρ ≠ composeRestriction ρ₁ ρ₂ := Ne.symm h
          simp [h, h']
      rw [hfilt, ENNReal.toReal_sum (fun ρ₂ _ ↦ PMF.apply_ne_top μ₂ ρ₂)]
    · intro ρ₁ _
      exact ENNReal.mul_ne_top (PMF.apply_ne_top μ₁ ρ₁) (PMF.apply_ne_top _ ρ)
  simp_rw [hbind, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (PartialAssignment (Fin n))))
    (t := (Finset.univ : Finset (PartialAssignment (Fin n))))
    (g := fun ρ₂ => composeRestriction ρ₁ ρ₂)
    (f := fun ρ₂ => (μ₂ ρ₂).toReal * g (composeRestriction ρ₁ ρ₂))
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  refine Finset.sum_congr rfl fun ρ₂ hρ₂ ↦ ?_
  rw [(Finset.mem_filter.mp hρ₂).2]

/-- The composition of a `(p₁, k)`-regular restriction and an independent `(p₂, k)`-regular
restriction is `(p₁ * p₂, k)`-regular. -/
theorem IsRegularRestriction.compose {n : ℕ} {p₁ p₂ : ℝ} {k : ℕ}
    {μ₁ μ₂ : PMF (PartialAssignment (Fin n))}
    (h₁ : IsRegularRestriction p₁ k μ₁) (h₂ : IsRegularRestriction p₂ k μ₂) :
    IsRegularRestriction (p₁ * p₂) k (composePMF μ₁ μ₂) := by
  have hcoord : ∀ v : Option Bool,
      ∑ v₁ : Option Bool, ∑ v₂ : Option Bool,
        (if (match v₁ with | some b => some b | none => v₂) = v then
          restrictionCoordProb p₁ v₁ * restrictionCoordProb p₂ v₂ else 0) =
        restrictionCoordProb (p₁ * p₂) v := by
    intro v
    have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
      ext w; cases w with
      | none => simp
      | some b => cases b <;> simp
    rw [huniv]
    cases v with
    | none =>
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true, ↓reduceIte,
        add_zero]
      rfl
    | some b =>
      cases b <;>
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          reduceCtorEq, Option.some.injEq, Bool.false_eq_true, or_self, not_false_eq_true,
          ↓reduceIte, add_zero, zero_add] <;>
        dsimp [restrictionCoordProb] <;> ring
  have hgen : ∀ (S : Finset (Fin n)),
      (∀ v : S → Option Bool,
        ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ∀ i : S, ρ i.1 = v i),
          (μ₁ ρ).toReal = ∏ i : S, restrictionCoordProb p₁ (v i)) →
      (∀ v : S → Option Bool,
        ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ∀ i : S, ρ i.1 = v i),
          (μ₂ ρ).toReal = ∏ i : S, restrictionCoordProb p₂ (v i)) →
      ∀ v : S → Option Bool,
        ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ∀ i : S, ρ i.1 = v i),
          (composePMF μ₁ μ₂ ρ).toReal = ∏ i : S, restrictionCoordProb (p₁ * p₂) (v i) := by
    intro S hm₁ hm₂ v
    let ind : PartialAssignment (Fin n) → ℝ := fun ρ => if ∀ i : S, ρ i.1 = v i then 1 else 0
    have hlhs : ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) =>
          ∀ i : S, ρ i.1 = v i), (composePMF μ₁ μ₂ ρ).toReal =
        pmfExpect (composePMF μ₁ μ₂) ind := by
      unfold pmfExpect ind
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ ↦ by split_ifs <;> ring
    rw [hlhs, pmfExpect_composePMF]
    have hsplit : pmfExpect μ₁ (fun ρ₁ => pmfExpect μ₂ (fun ρ₂ => ind (composeRestriction ρ₁ ρ₂))) =
        ∑ v₁ : S → Option Bool, ∑ v₂ : S → Option Bool,
          (if ∀ i : S, (match v₁ i with | some b => some b | none => v₂ i) = v i then
            (∏ i : S, restrictionCoordProb p₁ (v₁ i)) *
              (∏ i : S, restrictionCoordProb p₂ (v₂ i)) else 0) := by
      unfold pmfExpect
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun (ρ₁ : PartialAssignment (Fin n)) (i : S) =>
          ρ₁ i.1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
      have hinner : ∀ ρ₁ ∈ Finset.univ.filter (fun ρ₁ : PartialAssignment (Fin n) =>
            (fun i : S => ρ₁ i.1) = v₁),
          ∑ ρ₂ : PartialAssignment (Fin n), (μ₂ ρ₂).toReal * ind (composeRestriction ρ₁ ρ₂) =
            ∑ v₂ : S → Option Bool,
              (if ∀ i : S, (match v₁ i with | some b => some b | none => v₂ i) = v i then
                ∏ i : S, restrictionCoordProb p₂ (v₂ i) else 0) := by
        intro ρ₁ hρ₁
        have hv₁ : ∀ i : S, ρ₁ i.1 = v₁ i := fun i => congrFun (Finset.mem_filter.mp hρ₁).2 i
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun (ρ₂ : PartialAssignment (Fin n)) (i : S) =>
            ρ₂ i.1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
        have hconst : ∀ ρ₂ ∈ Finset.univ.filter (fun ρ₂ : PartialAssignment (Fin n) =>
              (fun i : S => ρ₂ i.1) = v₂),
            ind (composeRestriction ρ₁ ρ₂) =
              if ∀ i : S, (match v₁ i with | some b => some b | none => v₂ i) = v i then 1
              else 0 := by
          intro ρ₂ hρ₂
          have hv₂ : ∀ i : S, ρ₂ i.1 = v₂ i := fun i => congrFun (Finset.mem_filter.mp hρ₂).2 i
          unfold ind composeRestriction
          simp only [hv₁, hv₂]
        rw [Finset.sum_congr rfl fun ρ₂ hρ₂ ↦ by rw [hconst ρ₂ hρ₂]]
        rw [← Finset.sum_mul]
        have hf2 : (Finset.univ.filter fun ρ₂ : PartialAssignment (Fin n) =>
            (fun i : S => ρ₂ i.1) = v₂) =
            Finset.univ.filter fun ρ₂ : PartialAssignment (Fin n) => ∀ i : S, ρ₂ i.1 = v₂ i := by
          ext ρ₂; simp [funext_iff]
        rw [hf2, hm₂ v₂]
        split_ifs <;> ring
      have hterm : ∀ ρ₁ ∈ Finset.univ.filter (fun ρ₁ : PartialAssignment (Fin n) =>
            (fun i : S => ρ₁ i.1) = v₁),
          (μ₁ ρ₁).toReal *
            (∑ ρ₂ : PartialAssignment (Fin n), (μ₂ ρ₂).toReal * ind (composeRestriction ρ₁ ρ₂)) =
          (μ₁ ρ₁).toReal *
            (∑ v₂ : S → Option Bool,
              if ∀ i : S, (match v₁ i with | some b => some b | none => v₂ i) = v i then
                ∏ i : S, restrictionCoordProb p₂ (v₂ i) else 0) :=
        fun ρ₁ hρ₁ ↦ congrArg ((μ₁ ρ₁).toReal * ·) (hinner ρ₁ hρ₁)
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hf1 : (Finset.univ.filter fun ρ₁ : PartialAssignment (Fin n) =>
          (fun i : S => ρ₁ i.1) = v₁) =
          Finset.univ.filter fun ρ₁ : PartialAssignment (Fin n) => ∀ i : S, ρ₁ i.1 = v₁ i := by
        ext ρ₁; simp [funext_iff]
      rw [hf1, hm₁ v₁, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ ↦ by split_ifs <;> ring
    rw [hsplit]
    let ePair : ((S → Option Bool) × (S → Option Bool)) ≃ (S → Option Bool × Option Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun q => (fun i => (q i).1, fun i => (q i).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hprod : ∑ v₁ : S → Option Bool, ∑ v₂ : S → Option Bool,
        (if ∀ i : S, (match v₁ i with | some b => some b | none => v₂ i) = v i then
          (∏ i : S, restrictionCoordProb p₁ (v₁ i)) *
            (∏ i : S, restrictionCoordProb p₂ (v₂ i)) else 0) =
        ∑ p : S → Option Bool × Option Bool,
          ∏ i : S, (if (match (p i).1 with | some b => some b | none => (p i).2) = v i then
            restrictionCoordProb p₁ (p i).1 * restrictionCoordProb p₂ (p i).2 else 0) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv ePair _ _ fun ⟨v₁, v₂⟩ ↦ ?_
      dsimp only [ePair]
      by_cases h : ∀ i : S, (match v₁ i with | some b => some b | none => v₂ i) = v i
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [h i]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
        push Not at h
        rcases h with ⟨i₀, hi₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod]
    let fcoord (i : S) (ab : Option Bool × Option Bool) : ℝ :=
      if (match ab.1 with | some b => some b | none => ab.2) = v i then
        restrictionCoordProb p₁ ab.1 * restrictionCoordProb p₂ ab.2 else 0
    have hfp := Fintype.prod_sum fcoord
    change (∑ p : S → Option Bool × Option Bool, ∏ i : S, fcoord i (p i)) = _
    rw [← hfp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact hcoord (v i)
  refine ⟨fun i v ↦ ?_, fun S hS v ↦ hgen S (h₁.2 S hS) (h₂.2 S hS) v⟩
  have hsingle := hgen {i}
    (fun w ↦ by
      have hf : (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
          ∀ j : ({i} : Finset (Fin n)), ρ j.1 = w j) =
          Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
            ρ i = w ⟨i, Finset.mem_singleton_self i⟩ := by
        ext ρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h i rfl, fun h a ha ↦ by subst ha; exact h⟩
      rw [hf, h₁.1 i _, Finset.univ_unique, Finset.prod_singleton]
      rfl)
    (fun w ↦ by
      have hf : (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
          ∀ j : ({i} : Finset (Fin n)), ρ j.1 = w j) =
          Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
            ρ i = w ⟨i, Finset.mem_singleton_self i⟩ := by
        ext ρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h i rfl, fun h a ha ↦ by subst ha; exact h⟩
      rw [hf, h₂.1 i _, Finset.univ_unique, Finset.prod_singleton]
      rfl)
    (fun _ ↦ v)
  have hf : (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
      ∀ j : ({i} : Finset (Fin n)), ρ j.1 = v) =
      Finset.univ.filter fun ρ : PartialAssignment (Fin n) => ρ i = v := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall, Finset.mem_singleton]
    exact ⟨fun h ↦ h i rfl, fun h a ha ↦ by subst ha; exact h⟩
  rw [hf] at hsingle
  simpa using hsingle

/-- The `t`-fold independent composition of a `(p, k)`-regular restriction is `(p^t, k)`-regular
for all `t ≥ 1`. -/
theorem IsRegularRestriction.composeRegularPMF {n : ℕ} {p : ℝ} {k : ℕ}
    {μ : PMF (PartialAssignment (Fin n))} (h : IsRegularRestriction p k μ) :
    ∀ t ≥ 1, IsRegularRestriction (p ^ t) k (composeRegularPMF μ t) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · rw [composeRegularPMF_one, pow_one]
      exact h
    · rw [pow_succ]
      exact (ih (Nat.pos_of_ne_zero ht0)).compose h

/-! ### 2. `k`-Wise Independence Matching Independent `p`-Random Restrictions on `≤ k` Variables -/

/-- If `g : PartialAssignment (Fin n) → ℝ` depends only on coordinates in a finset `S` of size
`≤ k`, then its expectation under any `(p, k)`-regular restriction equals its expectation under
the independent `p`-random restriction `R_p`. -/
theorem pmfExpect_eq_independent_of_dependsOn {n : ℕ} {p : ℝ} {k : ℕ}
    {μ : PMF (PartialAssignment (Fin n))} (hμ : IsRegularRestriction p k μ)
    {S : Finset (Fin n)} (hS : S.card ≤ k) {g : PartialAssignment (Fin n) → ℝ}
    (hg : ∀ ρ₁ ρ₂ : PartialAssignment (Fin n), (∀ i ∈ S, ρ₁ i = ρ₂ i) → g ρ₁ = g ρ₂) :
    pmfExpect μ g = ∑ ρ : PartialAssignment (Fin n), randomRestrictionProb p ρ * g ρ := by
  classical
  let extend (v : S → Option Bool) : PartialAssignment (Fin n) :=
    fun i => if hi : i ∈ S then v ⟨i, hi⟩ else none
  have hval : ∀ (ρ : PartialAssignment (Fin n)),
      g ρ = g (extend fun i : S => ρ i.1) := fun ρ ↦
    hg ρ (extend fun i : S => ρ i.1) fun i hi ↦ by simp [extend, hi]
  have hlhs : pmfExpect μ g =
      ∑ v : S → Option Bool, (∏ i : S, restrictionCoordProb p (v i)) * g (extend v) := by
    unfold pmfExpect
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun (ρ : PartialAssignment (Fin n)) (i : S) =>
        ρ i.1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconst : ∀ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) =>
          (fun i : S => ρ i.1) = v), g ρ = g (extend v) := by
      intro ρ hρ
      rw [hval ρ, (Finset.mem_filter.mp hρ).2]
    rw [Finset.sum_congr rfl fun ρ hρ ↦ by rw [hconst ρ hρ], ← Finset.sum_mul]
    have hf : (Finset.univ.filter fun ρ : PartialAssignment (Fin n) =>
        (fun i : S => ρ i.1) = v) =
        Finset.univ.filter fun ρ : PartialAssignment (Fin n) => ∀ i : S, ρ i.1 = v i := by
      ext ρ; simp [funext_iff]
    rw [hf, hμ.2 S hS v]
  have hrhs : ∑ ρ : PartialAssignment (Fin n), randomRestrictionProb p ρ * g ρ =
      ∑ v : S → Option Bool, (∏ i : S, restrictionCoordProb p (v i)) * g (extend v) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun (ρ : PartialAssignment (Fin n)) (i : S) =>
        ρ i.1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hconst : ∀ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) =>
          (fun i : S => ρ i.1) = v), g ρ = g (extend v) := by
      intro ρ hρ
      rw [hval ρ, (Finset.mem_filter.mp hρ).2]
    rw [Finset.sum_congr rfl fun ρ hρ ↦ by rw [hconst ρ hρ], ← Finset.sum_mul]
    congr 1
    let SCompl := {i : Fin n // i ∉ S}
    let e : (SCompl → Option Bool) ≃
        {ρ : PartialAssignment (Fin n) // (fun i : S => ρ i.1) = v} :=
      { toFun := fun w => ⟨fun i => if hi : i ∈ S then v ⟨i, hi⟩ else w ⟨i, hi⟩,
          funext fun i ↦ by simp [i.2]⟩
        invFun := fun ρ i => ρ.1 i.1
        left_inv := fun w ↦ funext fun i ↦ by simp [i.2]
        right_inv := fun ρ ↦ Subtype.ext <| funext fun i ↦ by
          by_cases hi : i ∈ S
          · simp [hi, ← congrFun ρ.2 ⟨i, hi⟩]
          · simp [hi] }
    rw [← Finset.sum_coe_sort]
    have hfilt_eq :
        (∑ ρ : {ρ : PartialAssignment (Fin n) // ρ ∈ Finset.univ.filter
            (fun ρ : PartialAssignment (Fin n) => (fun i : S => ρ i.1) = v)},
          randomRestrictionProb p ρ.1) =
        ∑ w : SCompl → Option Bool, randomRestrictionProb p (e w).1 := by
      refine Fintype.sum_equiv
        ((Equiv.subtypeEquivRight fun ρ ↦ by simp).trans e.symm) _ _ fun ρ ↦ ?_
      congr 1
      have h1 : (e (e.symm ⟨ρ.1, (Finset.mem_filter.mp ρ.2).2⟩)).1 = ρ.1 :=
        congrArg Subtype.val (e.apply_symm_apply _)
      exact h1.symm
    rw [hfilt_eq]
    have hfactor : ∀ w : SCompl → Option Bool,
        randomRestrictionProb p (e w).1 =
          (∏ i : S, restrictionCoordProb p (v i)) *
            (∏ i : SCompl, restrictionCoordProb p (w i)) := by
      intro w
      unfold randomRestrictionProb
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i ∈ S)]
      congr 1
      · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : S))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          fun i hi ↦ ?_
        simp [e, (Finset.mem_filter.mp hi).2]
      · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : SCompl))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          fun i hi ↦ ?_
        simp [e, (Finset.mem_filter.mp hi).2]
    simp_rw [hfactor, ← Finset.mul_sum]
    have hsum1 : ∑ w : SCompl → Option Bool, ∏ i : SCompl, restrictionCoordProb p (w i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : SCompl) (u : Option Bool) => restrictionCoordProb p u)]
      simp only [sum_restrictionCoordProb, Finset.prod_const_one]
    rw [hsum1, mul_one]
  rw [hlhs, hrhs]

/-! ### 3. Joffe Polynomial-Hash `(2^{-r'}, k)`-Regular Random Restrictions -/

/-- Decoding map `BitString (r' + 1) → Option Bool` sending `0^{r'+1}` and `0^{r'}1` to
`none` (`*`) and splitting the remaining `2^{r'+1} - 2` strings evenly between `some false` and
`some true`. -/
def regularDecode (r' : ℕ) (v : BitString (r' + 1)) : Option Bool :=
  if (∀ j : Fin r', v j.castSucc = false) then none
  else some (v (Fin.last r'))

/-- Exact preimage counts of `regularDecode r'`: `none` has `2` preimages, and each of
`some false`, `some true` has `2 ^ r' - 1` preimages. -/
theorem card_preimage_regularDecode (r' : ℕ) (u : Option Bool) :
    ((Finset.univ.filter fun v : BitString (r' + 1) => regularDecode r' v = u).card : ℝ) =
      (2 ^ (r' + 1) : ℝ) * restrictionCoordProb ((2 : ℝ)⁻¹ ^ r') u := by
  let S₀ : Finset (BitString (r' + 1)) :=
    Finset.univ.filter fun v : BitString (r' + 1) => ∀ j : Fin r', v j.castSucc = false
  have hS₀_card : S₀.card = 2 := by
    have hbij : S₀.card = (Finset.univ : Finset Bool).card := by
      refine Finset.card_bij (fun v _ => v (Fin.last r')) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        funext i
        refine Fin.lastCases heq (fun j ↦ ?_) i
        rw [h1 j, h2 j]
      · intro b _
        refine ⟨fun i => Fin.lastCases b (fun _ => false) i, ?_, by simp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by simp⟩
    simpa using hbij
  have hflip_card : ∀ b : Bool,
      (Finset.univ.filter fun v : BitString (r' + 1) =>
        (¬∀ j : Fin r', v j.castSucc = false) ∧ v (Fin.last r') = b).card = 2 ^ r' - 1 := by
    intro b
    let Fb := Finset.univ.filter fun v : BitString (r' + 1) =>
      (¬∀ j : Fin r', v j.castSucc = false) ∧ v (Fin.last r') = b
    let Gb := Finset.univ.filter fun v : BitString (r' + 1) => v (Fin.last r') = b
    let zb : BitString (r' + 1) := fun i => Fin.lastCases b (fun _ => false) i
    have hFb_eq : Fb = Gb.erase zb := by
      ext v
      simp only [Fb, Gb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨hnot, hlast⟩
        refine ⟨?_, hlast⟩
        intro hv
        apply hnot
        intro j
        rw [hv]
        simp [zb]
      · rintro ⟨hne, hlast⟩
        refine ⟨?_, hlast⟩
        intro hall
        apply hne
        funext i
        refine Fin.lastCases (by simpa [zb] using hlast) (fun j ↦ by simp [zb, hall j]) i
    have hGb_card : Gb.card = 2 ^ r' := by
      have hbij : Gb.card = (Finset.univ : Finset (BitString r')).card := by
        refine Finset.card_bij (fun v _ j => v j.castSucc) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := (Finset.mem_filter.mp hv₁).2
          have h2 := (Finset.mem_filter.mp hv₂).2
          funext i
          refine Fin.lastCases (by rw [h1, h2]) (fun j ↦ congrFun heq j) i
        · intro w _
          refine ⟨fun i => Fin.lastCases b w i, ?_, funext fun j ↦ by simp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      simpa using hbij
    have hzb_mem : zb ∈ Gb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [zb]⟩
    change Fb.card = 2 ^ r' - 1
    rw [hFb_eq, Finset.card_erase_of_mem hzb_mem, hGb_card]
  cases u with
  | none =>
    have hfilt : (Finset.univ.filter fun v : BitString (r' + 1) => regularDecode r' v = none) =
        S₀ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀, regularDecode]
      by_cases h : ∀ j : Fin r', v j.castSucc = false <;> simp [h]
    rw [hfilt, hS₀_card]
    dsimp [restrictionCoordProb]
    rw [pow_succ, inv_pow]
    have hpos : (2 : ℝ) ^ r' ≠ 0 := by positivity
    field_simp
  | some b =>
    have hfilt : (Finset.univ.filter fun v : BitString (r' + 1) => regularDecode r' v = some b) =
        Finset.univ.filter fun v : BitString (r' + 1) =>
          (¬∀ j : Fin r', v j.castSucc = false) ∧ v (Fin.last r') = b := by
      ext v
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, regularDecode]
      by_cases h : ∀ j : Fin r', v j.castSucc = false
      · simp [h]
      · simp only [h, ↓reduceIte, Option.some.injEq, not_false_eq_true, true_and]
    rw [hfilt, hflip_card b]
    dsimp [restrictionCoordProb]
    have h1 : 1 ≤ 2 ^ r' := Nat.one_le_pow r' 2 (by omega)
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ, inv_pow]
    have hpos : (2 : ℝ) ^ r' ≠ 0 := by positivity
    field_simp

/-- Polynomial-hash restriction on `2 ^ ℓ` variables determined by coefficients
`coeff : Fin k → BinaryField ℓ`, truncating each field element to its first `r' + 1` bits and
applying `regularDecode r'`. -/
noncomputable def joffeRestriction {ℓ k r' : ℕ} (hℓ : ℓ ≠ 0) (hr : r' + 1 ≤ ℓ)
    (coeff : Fin k → BinaryField ℓ) : PartialAssignment (Fin (2 ^ ℓ)) :=
  fun i =>
    let val := Probability.polynomialHash coeff ((BinaryField.equivFin hℓ).symm i)
    let bits := BinaryField.equivBits hℓ val
    regularDecode r' fun j : Fin (r' + 1) => bits ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩

/-- Coordinate evaluation of `joffeRestriction`. -/
theorem joffeRestriction_apply {ℓ k r' : ℕ} (hℓ : ℓ ≠ 0) (hr : r' + 1 ≤ ℓ)
    (coeff : Fin k → BinaryField ℓ) (i : Fin (2 ^ ℓ)) :
    joffeRestriction hℓ hr coeff i =
      let bits := BinaryField.equivBits hℓ
        (Probability.polynomialHash coeff ((BinaryField.equivFin hℓ).symm i))
      if ∀ j : Fin r', bits ⟨j.val, by omega⟩ = false then none
      else some (bits ⟨r', by omega⟩) := by
  rfl

/-- Uniform `PMF` over `joffeRestriction hℓ hr coeff` for random `coeff : Fin k → BinaryField ℓ`. -/
noncomputable def joffeRegularPMF {ℓ k r' : ℕ} (hℓ : ℓ ≠ 0) (hr : r' + 1 ≤ ℓ) :
    PMF (PartialAssignment (Fin (2 ^ ℓ))) :=
  PMF.map (joffeRestriction hℓ hr)
    (Cslib.Probability.PMF.uniformOfFintype (Fin k → BinaryField ℓ))

/-- Every restriction in the support of `joffeRegularPMF` is `joffeRestriction hℓ hr coeff` for
some coefficient tuple `coeff : Fin k → BinaryField ℓ`. -/
theorem mem_support_joffeRegularPMF {ℓ k r' : ℕ} (hℓ : ℓ ≠ 0) (hr : r' + 1 ≤ ℓ)
    {ρ : PartialAssignment (Fin (2 ^ ℓ))} :
    ρ ∈ (joffeRegularPMF hℓ hr (k := k)).support ↔
      ∃ coeff : Fin k → BinaryField ℓ, joffeRestriction hℓ hr coeff = ρ := by
  rw [joffeRegularPMF, PMF.mem_support_map_iff]
  simp [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]

private theorem card_polynomialHash_restrict {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (S : Finset F) (hS : S.card ≤ k) (y : S → F) :
    (Finset.univ.filter fun c : Fin k → F =>
      ∀ a : S, Probability.polynomialHash c a.1 = y a).card * (Fintype.card F) ^ S.card =
      (Fintype.card F) ^ k := by
  let evalMap : (Fin k → F) →ₗ[F] (S → F) :=
    { toFun := fun c a => Probability.polynomialHash c a.1
      map_add' := fun c₁ c₂ ↦ funext fun a ↦ by
        simp [Probability.polynomialHash, Finset.sum_add_distrib, add_mul]
      map_smul' := fun r c ↦ funext fun a ↦ by
        simp [Probability.polynomialHash, Finset.mul_sum, mul_assoc] }
  have hsurj : Function.Surjective evalMap := by
    intro target
    by_cases hk0 : k = 0
    · subst hk0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
      exact ⟨Fin.elim0, funext fun a ↦ (Finset.notMem_empty a.1 (hS0 ▸ a.2)).elim⟩
    · let f : F → F := fun a => if ha : a ∈ S then target ⟨a, ha⟩ else 0
      let P : Polynomial F := Lagrange.interpolate S id f
      have hdeg : P.degree < k := by
        have h1 : P.degree < S.card := Lagrange.degree_interpolate_lt f (Set.injOn_id _)
        exact lt_of_lt_of_le h1 (by exact_mod_cast hS)
      have hnatdeg : P.natDegree < k := by
        by_cases hP : P = 0
        · rw [hP, Polynomial.natDegree_zero]
          exact Nat.pos_of_ne_zero hk0
        · exact (Polynomial.natDegree_lt_iff_degree_lt hP).mpr hdeg
      refine ⟨fun j : Fin k => P.coeff j.val, funext fun a ↦ ?_⟩
      change Probability.polynomialHash (fun j : Fin k => P.coeff j.val) a.1 = target a
      rw [Probability.polynomialHash_eq_eval P hnatdeg a.1]
      have hev := Lagrange.eval_interpolate_at_node f (Set.injOn_id (S : Set F)) a.2
      simpa [P, f, a.2] using hev
  rcases hsurj y with ⟨c₀, hc₀⟩
  have hbij : (Finset.univ.filter fun c : Fin k → F => evalMap c = y).card =
      (Finset.univ.filter fun c : Fin k → F => evalMap c = 0).card := by
    refine Finset.card_bij (fun c _ => c - c₀) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [map_sub, hc, hc₀, sub_self]
    · intro c₁ _ c₂ _ h
      exact sub_left_inj.mp h
    · intro d hd
      refine ⟨d + c₀, ?_, add_sub_cancel_right d c₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [map_add, hd, hc₀, zero_add]
  have hker_card :
      (Finset.univ.filter fun c : Fin k → F => evalMap c = 0).card * (Fintype.card F) ^ S.card =
        (Fintype.card F) ^ k := by
    have hfib : (Finset.univ : Finset (Fin k → F)).card =
        ∑ target : S → F, (Finset.univ.filter fun c : Fin k → F => evalMap c = target).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := evalMap) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    have hconst : ∀ target : S → F,
        (Finset.univ.filter fun c : Fin k → F => evalMap c = target).card =
          (Finset.univ.filter fun c : Fin k → F => evalMap c = 0).card := by
      intro target
      rcases hsurj target with ⟨ct, hct⟩
      refine Finset.card_bij (fun c _ => c - ct) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rw [map_sub, hc, hct, sub_self]
      · intro c₁ _ c₂ _ h; exact sub_left_inj.mp h
      · intro d hd
        refine ⟨d + ct, ?_, add_sub_cancel_right d ct⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
        rw [map_add, hd, hct, zero_add]
    rw [Finset.sum_congr rfl fun t _ ↦ hconst t, Finset.sum_const, smul_eq_mul] at hfib
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hfib
    linarith
  have hfilt_eq : (Finset.univ.filter fun c : Fin k → F =>
      ∀ a : S, Probability.polynomialHash c a.1 = y a) =
      Finset.univ.filter fun c : Fin k → F => evalMap c = y := by
    ext c; simp [evalMap, funext_iff]
  rw [hfilt_eq, hbij]
  exact hker_card

/-- Joffe's polynomial-hash construction `joffeRegularPMF` is `(2^{-r'}, k)`-regular on
`Fin (2 ^ ℓ)` whenever `1 ≤ k` and `r' + 1 ≤ ℓ`. -/
theorem isRegularRestriction_joffeRegularPMF {ℓ k r' : ℕ} (hℓ : ℓ ≠ 0) (hr : r' + 1 ≤ ℓ)
    (hk : 1 ≤ k) :
    IsRegularRestriction ((2 : ℝ)⁻¹ ^ r') k (joffeRegularPMF hℓ hr (k := k)) := by
  classical
  have hcore : ∀ (S : Finset (Fin (2 ^ ℓ))), S.card ≤ k → ∀ v : S → Option Bool,
      ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin (2 ^ ℓ)) => ∀ i : S, ρ i.1 = v i),
        (joffeRegularPMF hℓ hr (k := k) ρ).toReal =
        ∏ i : S, restrictionCoordProb ((2 : ℝ)⁻¹ ^ r') (v i) := by
    intro S hS v
    let ind : PartialAssignment (Fin (2 ^ ℓ)) → ℝ := fun ρ => if ∀ i : S, ρ i.1 = v i then 1 else 0
    have hlhs : ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin (2 ^ ℓ)) =>
          ∀ i : S, ρ i.1 = v i), (joffeRegularPMF hℓ hr (k := k) ρ).toReal =
        pmfExpect (joffeRegularPMF hℓ hr (k := k)) ind := by
      unfold pmfExpect ind
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ ↦ by split_ifs <;> ring
    rw [hlhs, joffeRegularPMF, pmfExpect_map]
    unfold pmfExpect
    have hunif : ∀ c : Fin k → BinaryField ℓ,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin k → BinaryField ℓ)) c).toReal =
          ((Fintype.card (BinaryField ℓ) : ℝ) ^ k)⁻¹ := by
      intro c
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    simp_rw [hunif, Function.comp_apply, ind, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    let eS := S.map (BinaryField.equivFin hℓ).symm.toEmbedding
    have heS_card : eS.card = S.card := Finset.card_map _
    let trunc (x : BinaryField ℓ) : BitString (r' + 1) :=
      fun j => BinaryField.equivBits hℓ x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩
    have htrunc_card : ∀ w : BitString (r' + 1),
        (Finset.univ.filter fun x : BinaryField ℓ => trunc x = w).card = 2 ^ (ℓ - (r' + 1)) := by
      intro w
      let eB := BinaryField.equivBits hℓ
      have hbij : (Finset.univ.filter fun x : BinaryField ℓ => trunc x = w).card =
          (Finset.univ : Finset (BitString (ℓ - (r' + 1)))).card := by
        refine Finset.card_bij
          (fun x _ j => eB x ⟨(r' + 1) + j.val, by have := j.isLt; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          apply eB.injective
          funext t
          by_cases ht : t.val < r' + 1
          · exact (congrFun h1 ⟨t.val, ht⟩).trans (congrFun h2 ⟨t.val, ht⟩).symm
          · have hsub : t.val - (r' + 1) < ℓ - (r' + 1) := by have := t.isLt; omega
            have hidx : (⟨(r' + 1) + (t.val - (r' + 1)), by omega⟩ : Fin ℓ) = t :=
              Fin.ext (show (r' + 1) + (t.val - (r' + 1)) = t.val by omega)
            simpa [hidx] using congrFun heq ⟨t.val - (r' + 1), hsub⟩
        · intro tail _
          let full : BitString ℓ := fun t =>
            if ht : t.val < r' + 1 then w ⟨t.val, ht⟩
            else tail ⟨t.val - (r' + 1), by have := t.isLt; omega⟩
          refine ⟨eB.symm full, ?_, funext fun j ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, trunc, eB]
            funext j
            simp only [AddEquiv.apply_symm_apply, full, j.isLt, ↓reduceDIte]
          · simp only [eB, AddEquiv.apply_symm_apply, full]
            have hnot : ¬((r' + 1) + j.val < r' + 1) := by omega
            simp [hnot]
      simpa using hbij
    have hpre_field : ∀ u : Option Bool,
        ((Finset.univ.filter fun x : BinaryField ℓ => regularDecode r' (trunc x) = u).card : ℝ) =
          (Fintype.card (BinaryField ℓ) : ℝ) * restrictionCoordProb ((2 : ℝ)⁻¹ ^ r') u := by
      intro u
      have hfib : (Finset.univ.filter fun x : BinaryField ℓ =>
            regularDecode r' (trunc x) = u).card =
          ∑ w ∈ Finset.univ.filter (fun w : BitString (r' + 1) => regularDecode r' w = u),
            (Finset.univ.filter fun x : BinaryField ℓ => trunc x = w).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := trunc)
          (t := Finset.univ.filter (fun w : BitString (r' + 1) => regularDecode r' w = u))
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ (Finset.mem_filter.mp hw).2, h⟩⟩
      rw [hfib, Finset.sum_congr rfl fun w _ ↦ htrunc_card w, Finset.sum_const, smul_eq_mul,
        Nat.cast_mul, card_preimage_regularDecode r' u, BinaryField.card hℓ]
      push_cast
      have hpow : (2 : ℝ) ^ (r' + 1) * (2 : ℝ) ^ (ℓ - (r' + 1)) = (2 : ℝ) ^ ℓ := by
        rw [← pow_add, Nat.add_sub_of_le hr]
      rw [← hpow]
      ring
    let goodY : Finset (S → BinaryField ℓ) :=
      Finset.univ.filter fun y : S → BinaryField ℓ => ∀ i : S, regularDecode r' (trunc (y i)) = v i
    have hcount_c :
        (Finset.univ.filter fun c : Fin k → BinaryField ℓ =>
          ∀ i : S, joffeRestriction hℓ hr c i.1 = v i).card *
          (Fintype.card (BinaryField ℓ)) ^ S.card =
        goodY.card * (Fintype.card (BinaryField ℓ)) ^ k := by
      have hfib : (Finset.univ.filter fun c : Fin k → BinaryField ℓ =>
          ∀ i : S, joffeRestriction hℓ hr c i.1 = v i).card =
          ∑ y ∈ goodY, (Finset.univ.filter fun c : Fin k → BinaryField ℓ =>
            ∀ i : S, Probability.polynomialHash c
              ((BinaryField.equivFin hℓ).symm i.1) = y i).card := by
        change (Finset.univ.filter fun c : Fin k → BinaryField ℓ =>
            ∀ i : S, regularDecode r' (trunc (Probability.polynomialHash c
              ((BinaryField.equivFin hℓ).symm i.1))) = v i).card = _
        rw [Finset.card_eq_sum_card_fiberwise
          (f := fun (c : Fin k → BinaryField ℓ) (i : S) =>
            Probability.polynomialHash c ((BinaryField.equivFin hℓ).symm i.1))
          (t := goodY)
          (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
        constructor
        · rintro ⟨_, h2⟩; exact h2
        · intro h2
          refine ⟨fun i ↦ ?_, h2⟩
          rw [h2 i]
          exact (Finset.mem_filter.mp hy).2 i
      rw [hfib, Finset.sum_mul]
      have hterm : ∀ y ∈ goodY,
          (Finset.univ.filter fun c : Fin k → BinaryField ℓ =>
            ∀ i : S, Probability.polynomialHash c ((BinaryField.equivFin hℓ).symm i.1) = y i).card *
            (Fintype.card (BinaryField ℓ)) ^ S.card =
            (Fintype.card (BinaryField ℓ)) ^ k := by
        intro y _
        let y' : eS → BinaryField ℓ := fun a =>
          y ⟨BinaryField.equivFin hℓ a.1, by
            rcases Finset.mem_map.mp a.2 with ⟨i, hi, heq⟩
            have h1 : BinaryField.equivFin hℓ a.1 = i := by
              rw [← heq]; exact (BinaryField.equivFin hℓ).apply_symm_apply i
            rwa [h1]⟩
        have hEqFilt : (Finset.univ.filter fun c : Fin k → BinaryField ℓ =>
            ∀ i : S, Probability.polynomialHash c ((BinaryField.equivFin hℓ).symm i.1) = y i) =
            Finset.univ.filter fun c : Fin k → BinaryField ℓ =>
              ∀ a : eS, Probability.polynomialHash c a.1 = y' a := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h a
            rcases Finset.mem_map.mp a.2 with ⟨i, hi, heq⟩
            have hval : BinaryField.equivFin hℓ a.1 = i := by
              rw [← heq]; exact (BinaryField.equivFin hℓ).apply_symm_apply i
            have hsub : (⟨BinaryField.equivFin hℓ a.1, hval ▸ hi⟩ : S) = ⟨i, hi⟩ :=
              Subtype.ext hval
            have hy' : y' a = y ⟨i, hi⟩ := by
              dsimp only [y']
              exact congrArg y (Subtype.ext hval)
            rw [hy', ← heq]
            exact h ⟨i, hi⟩
          · intro h i
            have hi' : (BinaryField.equivFin hℓ).symm i.1 ∈ eS :=
              Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩
            have hy' : y' ⟨(BinaryField.equivFin hℓ).symm i.1, hi'⟩ = y i := by
              dsimp only [y']
              exact congrArg y (Subtype.ext ((BinaryField.equivFin hℓ).apply_symm_apply i.1))
            simpa only [hy'] using h ⟨(BinaryField.equivFin hℓ).symm i.1, hi'⟩
        rw [hEqFilt, ← heS_card]
        exact card_polynomialHash_restrict eS (heS_card.symm ▸ hS) y'
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hgoodY_card : (goodY.card : ℝ) =
        (Fintype.card (BinaryField ℓ) : ℝ) ^ S.card *
          ∏ i : S, restrictionCoordProb ((2 : ℝ)⁻¹ ^ r') (v i) := by
      have hpi : goodY = Fintype.piFinset (fun i : S =>
          Finset.univ.filter fun x : BinaryField ℓ => regularDecode r' (trunc x) = v i) := by
        ext y; simp [goodY, Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
      simp_rw [hpre_field, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe]
    have hcard_pos : (0 : ℝ) < (Fintype.card (BinaryField ℓ) : ℝ) := by
      rw [BinaryField.card hℓ]; positivity
    have hcount_R : ((Finset.univ.filter fun c : Fin k → BinaryField ℓ =>
        ∀ i : S, joffeRestriction hℓ hr c i.1 = v i).card : ℝ) *
        (Fintype.card (BinaryField ℓ) : ℝ) ^ S.card =
        (goodY.card : ℝ) * (Fintype.card (BinaryField ℓ) : ℝ) ^ k := by
      exact_mod_cast hcount_c
    rw [hgoodY_card] at hcount_R
    have hpow_ne : (Fintype.card (BinaryField ℓ) : ℝ) ^ k ≠ 0 := by positivity
    have hpowS_ne : (Fintype.card (BinaryField ℓ) : ℝ) ^ S.card ≠ 0 := by positivity
    have hsolve : ((Finset.univ.filter fun c : Fin k → BinaryField ℓ =>
        ∀ i : S, joffeRestriction hℓ hr c i.1 = v i).card : ℝ) =
        (Fintype.card (BinaryField ℓ) : ℝ) ^ k *
          ∏ i : S, restrictionCoordProb ((2 : ℝ)⁻¹ ^ r') (v i) := by
      apply mul_right_cancel₀ hpowS_ne
      linarith
    rw [hsolve]
    field_simp
  refine ⟨fun i v ↦ ?_, hcore⟩
  have h1 := hcore {i} (by simpa using hk) (fun _ ↦ v)
  have hf : (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ ℓ)) =>
      ∀ j : ({i} : Finset (Fin (2 ^ ℓ))), ρ j.1 = v) =
      Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ ℓ)) => ρ i = v := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall, Finset.mem_singleton]
    exact ⟨fun h ↦ h i rfl, fun h a ha ↦ by subst ha; exact h⟩
  rw [hf] at h1
  simpa using h1

/-! ### 4. Unmarked Base-Case and Parity Sharpness Theorems (Standard Lean Axioms) -/

/-- Base case (constant functions): if `formulaSize f = 0`, the expected formula size under any
independent `p`-random restriction is `0`. -/
theorem expect_formulaSize_randomRestriction_of_eq_zero {n : ℕ} {f : BooleanFunction n}
    (hf : formulaSize f = 0) (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n),
      randomRestrictionProb p ρ * (formulaSize (f ∘ ρ.fill) : ℝ) = 0 := by
  refine Finset.sum_eq_zero fun ρ _ ↦ ?_
  have h0 : formulaSize (f ∘ ρ.fill) = 0 :=
    Nat.eq_zero_of_le_zero (hf ▸ formulaSize_comp_fill_le f ρ)
  simp [h0]

private theorem formulaSize_proj_comp_fill {n : ℕ} (i₀ : Fin n) (ρ : PartialAssignment (Fin n)) :
    formulaSize ((fun x : BitString n => x i₀) ∘ ρ.fill) = if ρ i₀ = none then 1 else 0 := by
  cases h : ρ i₀ with
  | none =>
    simp only [↓reduceIte]
    apply le_antisymm
    · refine formulaSize_le (F := Formula.input i₀) fun x ↦ ?_
      simp [PartialAssignment.fill, h]
    · by_contra hlt
      have h0 : formulaSize ((fun x : BitString n => x i₀) ∘ ρ.fill) = 0 := by omega
      rcases exists_computes_leafSize_eq ((fun x : BitString n => x i₀) ∘ ρ.fill) with
        ⟨F, hFc, hFl⟩
      rw [h0] at hFl
      have hconst : ∀ x y : BitString n, F.eval interpretation x = F.eval interpretation y := by
        have hgo : ∀ (H : Formula signature n), H.leafSize = 0 →
            ∀ x y : BitString n, H.eval interpretation x = H.eval interpretation y := by
          intro H
          induction H with
          | input _ => intro hls; simp at hls
          | gate op args ih =>
            intro hls x y
            simp only [Formula.leafSize_gate, Finset.sum_eq_zero_iff] at hls
            simp only [Formula.eval_gate]
            congr 1; funext j
            exact ih j (hls j (Finset.mem_univ j)) x y
        exact hgo F hFl
      have heq := hconst (fun _ => false) (fun _ => true)
      rw [hFc, hFc] at heq
      simp [PartialAssignment.fill, h] at heq
  | some b =>
    simp only [reduceCtorEq, ↓reduceIte]
    have hconst : (fun x : BitString n => x i₀) ∘ ρ.fill = fun _ => b := by
      funext x; simp [PartialAssignment.fill, h]
    rw [hconst, formulaSize_const]

/-- Base case (single input coordinate): for `f x = x i₀`, the expected formula size under an
independent `p`-random restriction equals `p`. -/
theorem expect_formulaSize_randomRestriction_proj {n : ℕ} (i₀ : Fin n) (p : ℝ) :
    ∑ ρ : PartialAssignment (Fin n),
      randomRestrictionProb p ρ * (formulaSize ((fun x : BitString n => x i₀) ∘ ρ.fill) : ℝ) =
      p := by
  simp_rw [formulaSize_proj_comp_fill, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsplit : ∑ ρ : PartialAssignment (Fin n),
      randomRestrictionProb p ρ * (if ρ i₀ = none then (1 : ℝ) else 0) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ρ i₀ = none),
        randomRestrictionProb p ρ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ρ _ ↦ by split_ifs <;> simp
  rw [hsplit]
  let SCompl := {i : Fin n // i ≠ i₀}
  let e : (SCompl → Option Bool) ≃
      {ρ : PartialAssignment (Fin n) // ρ i₀ = none} :=
    { toFun := fun w => ⟨fun i => if hi : i = i₀ then none else w ⟨i, hi⟩, by simp⟩
      invFun := fun ρ i => ρ.1 i.1
      left_inv := fun w ↦ funext fun i ↦ by simp [i.2]
      right_inv := fun ρ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [ρ.2]
        · simp [hi] }
  have heq : (∑ ρ ∈ Finset.univ.filter (fun ρ : PartialAssignment (Fin n) => ρ i₀ = none),
        randomRestrictionProb p ρ) =
      ∑ w : SCompl → Option Bool, randomRestrictionProb p (e w).1 := by
    refine Finset.sum_bij (fun ρ _ (i : SCompl) => ρ i.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro ρ₁ hρ₁ ρ₂ hρ₂ hfun
      funext i
      by_cases hi : i = i₀
      · subst hi
        exact (Finset.mem_filter.mp hρ₁).2.trans (Finset.mem_filter.mp hρ₂).2.symm
      · exact congrFun hfun ⟨i, hi⟩
    · intro w _
      refine ⟨(e w).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e w).2⟩, funext fun i ↦ ?_⟩
      simp [e, i.2]
    · intro ρ hρ
      congr 1; funext i
      by_cases hi : i = i₀
      · subst hi; simp [e, (Finset.mem_filter.mp hρ).2]
      · simp [e, hi]
  rw [heq]
  have hfac : ∀ w : SCompl → Option Bool,
      randomRestrictionProb p (e w).1 = p * ∏ i : SCompl, restrictionCoordProb p (w i) := by
    intro w
    unfold randomRestrictionProb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    congr 1
    · simp [e, restrictionCoordProb]
    · refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : SCompl))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ ?_
      · intro i _
        exact ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩
      · intro i hi
        simp [e, (Finset.mem_erase.mp hi).1]
  simp_rw [hfac, ← Finset.mul_sum]
  have hsum1 : ∑ w : SCompl → Option Bool, ∏ i : SCompl, restrictionCoordProb p (w i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : SCompl) (u : Option Bool) => restrictionCoordProb p u)]
    simp only [sum_restrictionCoordProb, Finset.prod_const_one]
  rw [hsum1, mul_one]

/-- Khrapchenko restriction lower bound: restricting `parity n` by `ρ` yields a formula leaf-size
lower bound `(#ρ.free)² ≤ formulaSize (parity n ∘ ρ.fill)`. -/
theorem sq_card_free_le_formulaSize_parity_comp_fill (n : ℕ) (ρ : PartialAssignment (Fin n)) :
    ρ.free.card ^ 2 ≤ formulaSize (parity n ∘ ρ.fill) := by
  rcases exists_computes_leafSize_eq (parity n ∘ ρ.fill) with ⟨F, hFc, hFl⟩
  rw [← hFl]
  let m := ρ.free.card
  let e : Fin m ≃ {i : Fin n // i ∈ ρ.free} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe ρ.free)).symm
  let fixedBit : Bool :=
    (Finset.univ.filter fun i : Fin n => ρ i = some true).card % 2 == 1
  let base : Formula signature m :=
    F.bind fun i =>
      if hi : i ∈ ρ.free then Formula.input (e.symm ⟨i, hi⟩)
      else Formula.const false
  let G : Formula signature m :=
    if fixedBit then base.not else base
  have hGleaf : G.leafSize ≤ F.leafSize := by
    have hbind : ∀ (H : Formula signature n),
        (H.bind fun i =>
          if hi : i ∈ ρ.free then Formula.input (e.symm ⟨i, hi⟩)
          else Formula.const false).leafSize ≤ H.leafSize := by
      intro H
      induction H with
      | input i =>
        by_cases hi : i ∈ ρ.free <;> simp [Formula.bind, hi]
      | gate op args ih =>
        simp only [Formula.bind, Formula.leafSize_gate]
        exact Finset.sum_le_sum fun j _ ↦ ih j
    by_cases hf : fixedBit = true
    · simpa [G, base, hf] using hbind F
    · simpa [G, base, hf] using hbind F
  have hGcomp : G.Computes interpretation (parity m) := by
    intro y
    let x : BitString n := fun i => if hi : i ∈ ρ.free then y (e.symm ⟨i, hi⟩) else false
    have hbase_eval : base.eval interpretation y = F.eval interpretation x := by
      dsimp only [base]
      rw [Formula.eval_bind]
      congr 1; funext i
      by_cases hi : i ∈ ρ.free
      · simp only [hi, ↓reduceDIte, Formula.eval_input, x]
      · simp only [hi, ↓reduceDIte, Formula.eval_const, x]
    have hpar_eq : parity n (ρ.fill x) = (parity m y ^^ fixedBit) := by
      have hcard_x : (Finset.univ.filter fun i : Fin n => ρ.fill x i = true).card =
          (Finset.univ.filter fun j : Fin m => y j = true).card +
            (Finset.univ.filter fun i : Fin n => ρ i = some true).card := by
        rw [← Finset.card_filter_add_card_filter_not (fun i : Fin n => i ∈ ρ.free)]
        congr 1
        · refine Finset.card_bij (fun i hi => e.symm ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
          · intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hi1, hif⟩
            have hfill := (Finset.mem_filter.mp hi1).2
            have hnone : ρ i = none := by simpa [PartialAssignment.free] using hif
            simp only [PartialAssignment.fill, hnone, x, hif, ↓reduceDIte] at hfill
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfill⟩
          · intro i₁ _ i₂ _ heq
            exact congrArg Subtype.val (e.symm.injective heq)
          · intro j hj
            refine ⟨(e j).1, ?_, by simp⟩
            have hfree_j : (e j).1 ∈ ρ.free := (e j).2
            have hnone : ρ (e j).1 = none := PartialAssignment.mem_free.mp hfree_j
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfree_j⟩
            have hxj : x (e j).1 = y j := by
              dsimp only [x]
              simp only [hfree_j, ↓reduceDIte]
              exact congrArg y (e.symm_apply_apply j)
            simp only [PartialAssignment.fill, hnone, Option.getD_none, hxj]
            exact (Finset.mem_filter.mp hj).2
        · congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PartialAssignment.mem_free]
          cases hri : ρ i with
          | none => simp [PartialAssignment.fill, hri]
          | some b => cases b <;> simp [PartialAssignment.fill, hri]
      have hpar_def : ∀ (k : ℕ) (z : BitString k),
          parity k z = ((Finset.univ.filter fun i : Fin k => z i = true).card % 2 == 1) := by
        intro k z
        unfold parity parityOn
        cases h : (Finset.univ.filter fun i : Fin k => z i = true).card % 2 == 1 <;>
          simp_all [beq_iff_eq]
      rw [hpar_def n (ρ.fill x), hpar_def m y, hcard_x]
      dsimp only [fixedBit]
      rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun j : Fin m => y j = true).card with
        h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one
          (Finset.univ.filter fun i : Fin n => ρ i = some true).card with h2 | h2 <;>
        simp [Nat.add_mod, h1, h2]
    have hFval : F.eval interpretation x = (parity m y ^^ fixedBit) := by
      rw [hFc x, Function.comp_apply, hpar_eq]
    cases hfb : fixedBit
    · simp only [G, hfb, Bool.false_eq_true, ↓reduceIte, hbase_eval, hFval, Bool.xor_false]
    · simp only [G, hfb, ↓reduceIte, Formula.eval_not, hbase_eval, hFval, Bool.xor_true,
        Bool.not_not]
  exact le_trans (sq_le_leafSize_of_computes_parity hGcomp) hGleaf

/-- Expected Khrapchenko sharpness bound for `parity n` under an independent `p`-random
restriction: `p² * n² ≤ ∑ ρ, randomRestrictionProb p ρ * formulaSize (parity n ∘ ρ.fill)`. -/
theorem parity_randomRestriction_lower_bound (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ^ 2 * (n : ℝ) ^ 2 ≤
      ∑ ρ : PartialAssignment (Fin n),
        randomRestrictionProb p ρ * (formulaSize (parity n ∘ ρ.fill) : ℝ) := by
  have hcs : (∑ ρ : PartialAssignment (Fin n),
      randomRestrictionProb p ρ * (ρ.free.card : ℝ)) ^ 2 ≤
      (∑ ρ : PartialAssignment (Fin n), randomRestrictionProb p ρ) *
        (∑ ρ : PartialAssignment (Fin n),
          randomRestrictionProb p ρ * (ρ.free.card : ℝ) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (PartialAssignment (Fin n)))
      (fun ρ => Real.sqrt (randomRestrictionProb p ρ))
      (fun ρ => Real.sqrt (randomRestrictionProb p ρ) * (ρ.free.card : ℝ))
    have h1 : ∀ ρ : PartialAssignment (Fin n),
        Real.sqrt (randomRestrictionProb p ρ) *
          (Real.sqrt (randomRestrictionProb p ρ) * (ρ.free.card : ℝ)) =
        randomRestrictionProb p ρ * (ρ.free.card : ℝ) := fun ρ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (randomRestrictionProb_nonneg hp0 hp1 ρ)]
    have h2 : ∀ ρ : PartialAssignment (Fin n),
        Real.sqrt (randomRestrictionProb p ρ) ^ 2 = randomRestrictionProb p ρ := fun ρ ↦
      Real.sq_sqrt (randomRestrictionProb_nonneg hp0 hp1 ρ)
    have h3 : ∀ ρ : PartialAssignment (Fin n),
        (Real.sqrt (randomRestrictionProb p ρ) * (ρ.free.card : ℝ)) ^ 2 =
        randomRestrictionProb p ρ * (ρ.free.card : ℝ) ^ 2 := fun ρ ↦ by
      rw [mul_pow, Real.sq_sqrt (randomRestrictionProb_nonneg hp0 hp1 ρ)]
    simpa only [h1, h2, h3] using h
  have hmean : ∑ ρ : PartialAssignment (Fin n),
      randomRestrictionProb p ρ * (ρ.free.card : ℝ) = p * (n : ℝ) := by
    have hcard : ∀ ρ : PartialAssignment (Fin n),
        (ρ.free.card : ℝ) = ∑ i : Fin n, if ρ i = none then (1 : ℝ) else 0 := fun ρ ↦ by
      simp [PartialAssignment.free, Finset.sum_boole]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hper : ∀ i : Fin n,
        ∑ ρ : PartialAssignment (Fin n),
          randomRestrictionProb p ρ * (if ρ i = none then (1 : ℝ) else 0) = p := by
      intro i
      have hproj := expect_formulaSize_randomRestriction_proj i p
      have hrew : ∀ ρ : PartialAssignment (Fin n),
          (formulaSize ((fun x : BitString n => x i) ∘ ρ.fill) : ℝ) =
            if ρ i = none then (1 : ℝ) else 0 := fun ρ ↦ by
        rw [formulaSize_proj_comp_fill]
        split_ifs <;> simp
      simpa only [hrew] using hproj
    rw [Finset.sum_congr rfl fun i _ ↦ hper i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [hmean, sum_randomRestrictionProb, one_mul, mul_pow] at hcs
  refine le_trans hcs (Finset.sum_le_sum fun ρ _ ↦ ?_)
  refine mul_le_mul_of_nonneg_left ?_ (randomRestrictionProb_nonneg hp0 hp1 ρ)
  exact_mod_cast sq_card_free_le_formulaSize_parity_comp_fill n ρ

end CslibFrontier.Circuits.Boolean
