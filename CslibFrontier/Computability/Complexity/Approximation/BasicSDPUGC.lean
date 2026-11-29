/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
public import CslibFrontier.Algorithms.Lean.MaxDicut.GoemansWilliamson
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Foundations.BooleanAnalysis.HastadTest
public import CslibFrontier.Foundations.BooleanAnalysis.StableInfluence
public import CslibFrontier.Logics.Propositional.CSP.DictatorVsNoNotables
public import CslibFrontier.Logics.Propositional.CSP.HastadTest
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic SDP Relaxation for General k-CSPs, Gaussian Rounding, and Unique Games Reductions

This module formalizes:

1. **General finite-alphabet `k`-ary weighted constraint satisfaction problems (`MaxKCSP`)**,
   including integral optimum, fractional product-distribution evaluation, probabilistic rounding
   derandomization on simple constraints, and exact bridges to weighted `Max-Cut` and Boolean CSPs.
2. **The canonical Basic SDP relaxation (`BasicSDPSolution` and `BasicSDPGram`)**, pairing a
   real inner product space representation of variable-label vectors with local constraint
   distributions satisfying pairwise Gram-matrix moment consistency. We prove the equivalence
   between the Hilbert-space vector formulation and the positive-semidefinite Gram-matrix
   formulation, integral-embedding soundness (`val ≤ sdpVal`), automatic marginal probability
   distributions, centered-vector covariance identities, and exact equivalence with the
   unit-vector relaxation of `Max-Cut`.
3. **Gaussian hyperplane and multi-dimensional rounding value bounds**, including:
   - exact closed-form Gaussian hyperplane expectations and approximation guarantees for `Max-Cut`
     (`goemansWilliamsonConstant > 0.87856`) and arbitrary nonnegative Boolean `2`-CSPs via
     base-aligned hyperplane rounding (`goemansWilliamsonDicutConstant > 0.79607`);
   - multi-dimensional `d`-Gaussian projection rounding for arbitrary finite alphabets `Q` and
     arity `k`, with exact covariance preservation, orthogonal/isometry invariance, first-moment
     realization (`multiGaussianRoundVal ≤ opt`), soft simplex rounding, and a concrete `q`-ary
     max-projection rounder;
   - explicit proved strict Basic SDP integrality-gap witnesses in both Boolean (`K₃` `Max-Cut`,
     optimum `2 / 3 < 3 / 4`) and non-Boolean (`q = 3`, `K₄` `Max-3-Cut`, optimum `5 / 6 < 8 / 9`)
     settings.
4. **Canonical Basic-SDP dictator tests and Unique Games reductions**, connecting Basic SDP
   solutions to noisy correlated long-code dictator tests (with exact completeness at zero noise,
   noisy completeness bounds, and coordinate-permutation symmetry), and proving exact
   neighbor-averaging, completeness, and full stable-influence soundness decoding for the
   reduction from bipartite and loopless Unique Games to `Max-k-CSP`, together with direct
   instantiations for `DictatorVsNoNotables` tests and the noisy `3`-variable parity test.

## Main definitions

* `Cslib.Complexity.Approximation.MaxKCSP`: weighted finite-alphabet `k`-ary CSP instances.
* `Cslib.Complexity.Approximation.BasicSDPSolution`: Hilbert-space vector and local-distribution
  Basic SDP solutions.
* `Cslib.Complexity.Approximation.BasicSDPGram`: positive-semidefinite Gram-matrix Basic SDP
  formulation.
* `Cslib.Complexity.Approximation.BasicSDPSolution.hyperplaneRound`,
  `Cslib.Complexity.Approximation.BasicSDPSolution.alignedHyperplaneRound`,
  `Cslib.Complexity.Approximation.BasicSDPSolution.multiGaussianRoundVal`: Gaussian hyperplane and
  multi-dimensional rounding schemes.
* `Cslib.Complexity.Approximation.BasicSDPSolution.dictatorTest`: canonical noisy correlated
  dictator test induced by a Basic SDP solution.
* `Cslib.Complexity.Approximation.BipartiteUniqueGame`,
  `Cslib.Complexity.Approximation.ugReduction`: bipartite Unique Games and the canonical
  dictator-test reduction to `Max-k-CSP`.

## Main results

* `Cslib.Complexity.Approximation.MaxKCSP.exists_fractionalVal_le_val`: derandomization of
  independent product-distribution rounding on injective-scope `Max-k-CSP` instances.
* `Cslib.Complexity.Approximation.BasicSDPSolution.sdpVal_ofAssignment`,
  `Cslib.Complexity.Approximation.BasicSDPSolution.toGram`,
  `Cslib.Complexity.Approximation.BasicSDPGram.toSolution`: relaxation soundness and equivalence
  between Hilbert-space and positive-semidefinite Gram-matrix Basic SDP solutions.
* `Cslib.Complexity.Approximation.BasicSDPSolution.goemansWilliamsonConstant_mul_sdpVal_maxCut_le`,
  `Cslib.Complexity.Approximation.BasicSDPSolution.goemansWilliamsonDicutConstant_mul_sdpVal_le`:
  Gaussian hyperplane rounding value bounds for `Max-Cut` and general nonnegative Boolean `2`-CSPs.
* `Cslib.Complexity.Approximation.BasicSDPSolution.integral_centeredGaussianProj_mul_same`,
  `Cslib.Complexity.Approximation.BasicSDPSolution.multiGaussianRoundVal_mapIsometry`,
  `Cslib.Complexity.Approximation.BasicSDPSolution.multiGaussianRoundVal_le_opt`: exact
  covariance matching, isometry invariance, and optimality bounds for multi-dimensional Gaussian
  rounding.
* `Cslib.Complexity.Approximation.k3MaxCut_integrality_gap`,
  `Cslib.Complexity.Approximation.k4Max3Cut_integrality_gap`: explicit Boolean and ternary
  Basic SDP integrality-gap witnesses.
* `Cslib.Complexity.Approximation.BasicSDPSolution.val_dictatorTest_zero_dictator`,
  `Cslib.Complexity.Approximation.BasicSDPSolution.le_val_dictatorTest_dictator`,
  `Cslib.Complexity.Approximation.ugReduction_completeness`,
  `Cslib.Complexity.Approximation.ugReduction_soundness_bool`,
  `Cslib.Complexity.Approximation.ugReduction_soundness_loopless`,
  `Cslib.Complexity.Approximation.ugReduction_of_isDictatorVsNoNotables`: dictator-test
  completeness, UG reduction completeness, and full stable-influence soundness decoding.
-/

public section

namespace Cslib.Complexity.Approximation

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators RealInnerProductSpace MatrixOrder

/-! ### : General finite-alphabet `k`-ary weighted CSPs (`Max-k-CSP`) -/

/-- A probability distribution on a finite type `α`: nonnegative weights summing to `1`. -/
@[expose] def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- A weighted `k`-ary constraint satisfaction problem over variable type `V`, alphabet `Q`, and
constraint index type `ι`. Each constraint `e : ι` reads `k` variables `scope e : Fin k → V`,
assigns a real payoff `payoff e : (Fin k → Q) → ℝ` to every local tuple, and carries weight
`weight e : ℝ`. -/
@[ext]
structure MaxKCSP (V Q ι : Type*) (k : ℕ) where
  /-- The `k`-tuple of variables queried by each constraint. -/
  scope : ι → Fin k → V
  /-- The real-valued payoff earned by a local assignment to the `k` queried variables. -/
  payoff : ι → (Fin k → Q) → ℝ
  /-- The real weight of each constraint. -/
  weight : ι → ℝ

namespace MaxKCSP

variable {V Q ι : Type*} {k : ℕ}

/-- Construct a `MaxKCSP` from Boolean predicates with `{0, 1}` payoffs. -/
@[expose] def ofPredicate (scope : ι → Fin k → V) (pred : ι → (Fin k → Q) → Bool)
    (weight : ι → ℝ) : MaxKCSP V Q ι k where
  scope := scope
  payoff e α := if pred e α then 1 else 0
  weight := weight

/-- Weighted `Max-Cut` as a binary (`k = 2`) Boolean `MaxKCSP`. -/
@[expose] def maxCut (ends : ι → V × V) (w : ι → ℝ) : MaxKCSP V Bool ι 2 :=
  ofPredicate (fun e => ![(ends e).1, (ends e).2])
    (fun _ α => decide (α 0 ≠ α 1)) w

/-- Weighted `Max-q-Cut` over an arbitrary finite alphabet `Q` as a binary `MaxKCSP`. -/
@[expose] def maxQCut [DecidableEq Q] (ends : ι → V × V) (w : ι → ℝ) : MaxKCSP V Q ι 2 :=
  ofPredicate (fun e => ![(ends e).1, (ends e).2])
    (fun _ α => decide (α 0 ≠ α 1)) w

/-- All constraint weights and local payoffs are nonnegative. -/
@[expose] def IsNonneg (I : MaxKCSP V Q ι k) : Prop :=
  (∀ e, 0 ≤ I.weight e) ∧ ∀ e α, 0 ≤ I.payoff e α

/-- Normalized CSP: constraint weights form a probability distribution and payoffs lie in
`[0, 1]`. -/
@[expose] def IsNormalized [Fintype ι] (I : MaxKCSP V Q ι k) : Prop :=
  IsProbDist I.weight ∧ ∀ e α, I.payoff e α ∈ Icc (0 : ℝ) 1

theorem IsNormalized.isNonneg [Fintype ι] {I : MaxKCSP V Q ι k} (h : I.IsNormalized) :
    I.IsNonneg :=
  ⟨h.1.1, fun e α => (h.2 e α).1⟩

/-- The weighted objective value of an integral assignment `σ : V → Q`. -/
@[expose] def val [Fintype ι] (I : MaxKCSP V Q ι k) (σ : V → Q) : ℝ :=
  ∑ e, I.weight e * I.payoff e (fun r => σ (I.scope e r))

/-- The integral optimum of a `MaxKCSP` instance: the supremum of `I.val σ` over all assignments
`σ : V → Q`. For finite `V` and finite nonempty `Q`, this supremum is attained. -/
@[expose] noncomputable def opt [Fintype ι] (I : MaxKCSP V Q ι k) : ℝ :=
  sSup (Set.range I.val)

theorem val_le_opt [Finite V] [Finite Q] [Fintype ι]
    (I : MaxKCSP V Q ι k) (σ : V → Q) : I.val σ ≤ I.opt :=
  le_csSup (Set.toFinite (Set.range I.val)).bddAbove ⟨σ, rfl⟩

theorem exists_val_eq_opt [Finite V] [Finite Q] [Nonempty Q] [Fintype ι]
    (I : MaxKCSP V Q ι k) : ∃ σ : V → Q, I.val σ = I.opt :=
  (Set.toFinite (Set.range I.val)).isCompact.sSup_mem (Set.range_nonempty I.val)

theorem opt_le_of_forall [Nonempty Q] [Fintype ι]
    {I : MaxKCSP V Q ι k} {B : ℝ} (hB : ∀ σ : V → Q, I.val σ ≤ B) : I.opt ≤ B :=
  csSup_le (Set.range_nonempty I.val) (Set.forall_mem_range.2 hB)

theorem val_nonneg [Fintype ι] {I : MaxKCSP V Q ι k} (hI : I.IsNonneg) (σ : V → Q) :
    0 ≤ I.val σ :=
  sum_nonneg fun e _ => mul_nonneg (hI.1 e) (hI.2 e _)

theorem val_mem_Icc [Fintype ι] {I : MaxKCSP V Q ι k} (hI : I.IsNormalized) (σ : V → Q) :
    I.val σ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨val_nonneg hI.isNonneg σ, ?_⟩
  calc I.val σ
      ≤ ∑ e, I.weight e * 1 :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hI.2 e _).2 (hI.1.1 e)
    _ = 1 := by simpa only [mul_one] using hI.1.2

/-- Exact bridge between `MaxKCSP.maxCut` and `Cslib.Algorithms.Lean.MaxCut.cutValue`. -/
theorem val_maxCut [Fintype ι] (ends : ι → V × V) (w : ι → ℝ) (side : V → Bool) :
    (maxCut ends w).val side = Cslib.Algorithms.Lean.MaxCut.cutValue ends w side := by
  unfold val maxCut ofPredicate Cslib.Algorithms.Lean.MaxCut.cutValue
  refine sum_congr rfl fun e _ => ?_
  by_cases h : side (ends e).1 ≠ side (ends e).2 <;> simp [h]

theorem val_maxQCut [DecidableEq Q] [Fintype ι] (ends : ι → V × V) (w : ι → ℝ) (σ : V → Q) :
    (maxQCut ends w).val σ = ∑ e, if σ (ends e).1 ≠ σ (ends e).2 then w e else 0 := by
  unfold val maxQCut ofPredicate
  refine sum_congr rfl fun e _ => ?_
  by_cases h : σ (ends e).1 ≠ σ (ends e).2 <;> simp [h]

/-- Expected payoff of a fractional (per-variable probability distribution) assignment
`p : V → Q → ℝ` under independent position-by-position sampling. -/
@[expose] def fractionalVal [Fintype Q] [Fintype ι] (I : MaxKCSP V Q ι k)
    (p : V → Q → ℝ) : ℝ :=
  ∑ e, I.weight e * ∑ α : Fin k → Q, (∏ r : Fin k, p (I.scope e r) (α r)) * I.payoff e α

theorem fractionalVal_nonneg [Fintype Q] [Fintype ι] {I : MaxKCSP V Q ι k} (hI : I.IsNonneg)
    {p : V → Q → ℝ} (hp : ∀ v a, 0 ≤ p v a) : 0 ≤ I.fractionalVal p :=
  sum_nonneg fun e _ =>
    mul_nonneg (hI.1 e) (sum_nonneg fun α _ =>
      mul_nonneg (prod_nonneg fun _ _ => hp _ _) (hI.2 e α))

theorem fractionalVal_le_one [Fintype Q] [Fintype ι] {I : MaxKCSP V Q ι k} (hI : I.IsNormalized)
    {p : V → Q → ℝ} (hp : ∀ v, IsProbDist (p v)) : I.fractionalVal p ≤ 1 := by
  calc I.fractionalVal p
      ≤ ∑ e, I.weight e * ∑ α : Fin k → Q, ∏ r : Fin k, p (I.scope e r) (α r) := by
        refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hI.1.1 e)
        refine sum_le_sum fun α _ =>
          mul_le_of_le_one_right (prod_nonneg fun _ _ => (hp _).1 _) (hI.2 e α).2
    _ = ∑ e, I.weight e * 1 := by
        refine sum_congr rfl fun e _ => ?_
        rw [← Fintype.prod_sum]
        simp [fun r => (hp (I.scope e r)).2]
    _ = 1 := by simpa only [mul_one] using hI.1.2

/-- Product-distribution marginalization along an injective scope `s : Fin k → V`: the sum of
`∏ v, p v (σ v)` over all global assignments `σ : V → Q` agreeing with `α` on `s` equals
`∏ r, p (s r) (α r)`. -/
private theorem sum_prod_filter_comp_eq [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    {p : V → Q → ℝ} (hp : ∀ v, ∑ a : Q, p v a = 1) {s : Fin k → V} (hs : Function.Injective s)
    (α : Fin k → Q) :
    ∑ σ : V → Q with (fun r => σ (s r)) = α, ∏ v : V, p v (σ v) = ∏ r : Fin k, p (s r) (α r) := by
  let S : Finset V := Finset.univ.image s
  let Sc : Finset V := Finset.univ \ S
  have hdisj : Disjoint S Sc := disjoint_sdiff_self_right
  have hunion : S ∪ Sc = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
  let equiv : {σ : V → Q // (fun r => σ (s r)) = α} ≃ (Sc → Q) :=
    { toFun := fun σ v => σ.1 v.1
      invFun := fun τ =>
        ⟨fun v => if hv : v ∈ S then
            α (Classical.choose (Finset.mem_image.mp hv))
          else τ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩, by
          funext r
          have hr : s r ∈ S := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
          simp only [hr, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hr)).2
          exact congrArg α (hs hspec)⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        funext v
        by_cases hv : v ∈ S
        · simp only [hv, ↓reduceDIte]
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hv)).2
          rw [← hσ]
          dsimp only
          rw [hspec]
        · simp only [hv, ↓reduceDIte]
      right_inv := fun τ => by
        funext ⟨v, hv⟩
        have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        simp [hvS] }
  have hsub :
      ∑ σ : V → Q with (fun r => σ (s r)) = α, ∏ v : V, p v (σ v) =
        ∑ σ : {σ : V → Q // (fun r => σ (s r)) = α}, ∏ v : V, p v (σ.1 v) :=
    (Finset.sum_subtype (Finset.univ.filter fun σ : V → Q => (fun r => σ (s r)) = α)
      (p := fun σ : V → Q => (fun r => σ (s r)) = α)
      (fun σ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun σ => ∏ v : V, p v (σ v)))
  rw [hsub, Fintype.sum_equiv equiv _ (fun τ : Sc → Q =>
    (∏ r : Fin k, p (s r) (α r)) * ∏ v : Sc, p v.1 (τ v))]
  · rw [← mul_sum, ← Fintype.prod_sum]
    simp [hp]
  · intro ⟨σ, hσ⟩
    have hsplit : ∏ v : V, p v (σ v) = (∏ v ∈ S, p v (σ v)) * ∏ v ∈ Sc, p v (σ v) := by
      rw [← Finset.prod_union hdisj, hunion]
    rw [hsplit]
    congr 1
    · rw [Finset.prod_image (fun r₁ _ r₂ _ h => hs h)]
      exact Finset.prod_congr rfl fun r _ => by rw [← hσ]
    · exact (Finset.prod_coe_sort Sc (fun v => p v (σ v))).symm

/-- **Exact expectation identity for independent product-distribution rounding** on a `Max-k-CSP`
whose constraint scopes have no repeated variables. -/
theorem sum_prod_mul_val_eq_fractionalVal [Fintype V] [DecidableEq V] [Fintype Q] [Fintype ι]
    {I : MaxKCSP V Q ι k} (hinj : ∀ e, Function.Injective (I.scope e))
    {p : V → Q → ℝ} (hp : ∀ v, ∑ a : Q, p v a = 1) :
    ∑ σ : V → Q, (∏ v : V, p v (σ v)) * I.val σ = I.fractionalVal p := by
  let _ : DecidableEq Q := Classical.decEq Q
  unfold val fractionalVal
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have hrearr :
      ∑ σ : V → Q,
        (∏ v : V, p v (σ v)) * (I.weight e * I.payoff e (fun r => σ (I.scope e r))) =
      I.weight e * ∑ σ : V → Q,
        (∏ v : V, p v (σ v)) * I.payoff e (fun r => σ (I.scope e r)) := by
    rw [mul_sum]
    exact sum_congr rfl fun σ _ => by ring
  rw [hrearr, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (V → Q)))
    (t := (Finset.univ : Finset (Fin k → Q)))
    (g := fun σ : V → Q => fun r => σ (I.scope e r))
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro α _
  have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : V → Q => (fun r => σ (I.scope e r)) = α),
      (∏ v : V, p v (σ v)) * I.payoff e (fun r => σ (I.scope e r)) =
      (∑ σ ∈ Finset.univ.filter (fun σ : V → Q => (fun r => σ (I.scope e r)) = α),
        ∏ v : V, p v (σ v)) * I.payoff e α := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
  rw [hconst, sum_prod_filter_comp_eq hp (hinj e) α]

/-- **Probabilistic rounding derandomization**: for any injective-scope `MaxKCSP` and any
per-variable probability distributions `p`, some integral assignment attains at least
`I.fractionalVal p`. -/
theorem exists_fractionalVal_le_val [Finite V] [Fintype Q] [Nonempty Q] [Fintype ι]
    {I : MaxKCSP V Q ι k} (hinj : ∀ e, Function.Injective (I.scope e))
    {p : V → Q → ℝ} (hp : ∀ v, IsProbDist (p v)) :
    ∃ σ : V → Q, I.fractionalVal p ≤ I.val σ := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨σ, hσ⟩ := I.exists_val_eq_opt
  refine ⟨σ, ?_⟩
  rw [← sum_prod_mul_val_eq_fractionalVal hinj (fun v => (hp v).2), hσ]
  calc ∑ τ : V → Q, (∏ v : V, p v (τ v)) * I.val τ
      ≤ ∑ τ : V → Q, (∏ v : V, p v (τ v)) * I.opt :=
        sum_le_sum fun τ _ =>
          mul_le_mul_of_nonneg_left (I.val_le_opt τ) (prod_nonneg fun v _ => (hp v).1 _)
    _ = (∑ τ : V → Q, ∏ v : V, p v (τ v)) * I.opt := (Finset.sum_mul ..).symm
    _ = 1 * I.opt := by
        congr 1
        rw [← Fintype.prod_sum]
        simp [fun v => (hp v).2]
    _ = I.opt := one_mul _

theorem fractionalVal_le_opt [Finite V] [Fintype Q] [Nonempty Q] [Fintype ι]
    {I : MaxKCSP V Q ι k} (hinj : ∀ e, Function.Injective (I.scope e))
    {p : V → Q → ℝ} (hp : ∀ v, IsProbDist (p v)) :
    I.fractionalVal p ≤ I.opt :=
  let ⟨σ, hσ⟩ := exists_fractionalVal_le_val hinj hp
  hσ.trans (I.val_le_opt σ)

/-- The expected value of a uniformly random assignment on `I`. -/
@[expose] noncomputable def randomVal [Fintype Q] [Fintype ι] (I : MaxKCSP V Q ι k) : ℝ :=
  I.fractionalVal (fun _ _ => (Fintype.card Q : ℝ)⁻¹)

/-- **Uniform random assignment baseline**: on any injective-scope `Max-k-CSP`, the optimum is at
least `randomVal`. -/
theorem randomVal_le_opt [Finite V] [Fintype Q] [Nonempty Q] [Fintype ι]
    {I : MaxKCSP V Q ι k} (hinj : ∀ e, Function.Injective (I.scope e)) :
    I.randomVal ≤ I.opt := by
  apply fractionalVal_le_opt hinj
  intro _
  refine ⟨fun _ => by positivity, ?_⟩
  have hq : (Fintype.card Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul]

end MaxKCSP

/-! ### : The Canonical Basic SDP Relaxation -/

/-- A **Basic SDP solution** of a `Max-k-CSP` instance `I` in a real inner product space `F`.
It assigns a unit bias vector `base : F`, a vector `vec v a : F` to every variable-label pair
`(v, a)` decomposing `base` into pairwise orthogonal summands, and a local probability
distribution `localDist e` over `(Fin k → Q)` for every constraint `e`, whose first and second
moments match the pairwise Gram inner products of `vec`. -/
structure BasicSDPSolution {V Q ι : Type*} {k : ℕ} [Fintype Q] [DecidableEq Q]
    (I : MaxKCSP V Q ι k) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  /-- The unit bias vector shared by all variables. -/
  base : F
  /-- The vector assigned to variable `v` taking label `a`. -/
  vec : V → Q → F
  /-- The local probability distribution over `k`-tuples for each constraint. -/
  localDist : ι → (Fin k → Q) → ℝ
  /-- The bias vector has unit norm. -/
  norm_base : ‖base‖ = 1
  /-- Partition of unity: the label vectors at each variable sum to `base`. -/
  sum_vec : ∀ v, ∑ a : Q, vec v a = base
  /-- Distinct label vectors at the same variable are orthogonal. -/
  inner_vec_eq_zero : ∀ v {a b : Q}, a ≠ b → ⟪vec v a, vec v b⟫ = 0
  /-- Local constraint distributions are nonnegative. -/
  localDist_nonneg : ∀ e α, 0 ≤ localDist e α
  /-- Local constraint distributions sum to `1`. -/
  sum_localDist : ∀ e, ∑ α : Fin k → Q, localDist e α = 1
  /-- Gram-matrix moment consistency: pairwise marginals of `localDist e` equal the inner products
  of the corresponding variable-label vectors. -/
  moment_consistency : ∀ e (r s : Fin k) (a b : Q),
    ∑ α : Fin k → Q with α r = a ∧ α s = b, localDist e α =
      ⟪vec (I.scope e r) a, vec (I.scope e s) b⟫

namespace BasicSDPSolution

variable {V Q ι F F' : Type*} {k : ℕ} [Fintype Q] [DecidableEq Q]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

/-- The marginal weight `μ_v(a) = ⟪vec v a, base⟫` of label `a` at variable `v`. -/
@[expose] def marginal {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F) (v : V) (a : Q) : ℝ :=
  ⟪S.vec v a, S.base⟫

/-- The squared norm of `vec v a` equals its inner product with `base`. -/
theorem inner_vec_self_eq_marginal {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (v : V) (a : Q) : ⟪S.vec v a, S.vec v a⟫ = S.marginal v a := by
  rw [marginal, ← S.sum_vec v, inner_sum, Finset.sum_eq_single a]
  · intro b _ hba
    exact S.inner_vec_eq_zero v hba.symm
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem norm_sq_vec_eq_marginal {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (v : V) (a : Q) : ‖S.vec v a‖ ^ 2 = S.marginal v a := by
  rw [← real_inner_self_eq_norm_sq, inner_vec_self_eq_marginal]

/-- At every variable `v`, the Basic SDP marginals automatically form a probability distribution
on `Q`. -/
theorem isProbDist_marginal {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F) (v : V) :
    IsProbDist (S.marginal v) := by
  refine ⟨fun a => ?_, ?_⟩
  · rw [← norm_sq_vec_eq_marginal]
    positivity
  · simp_rw [marginal]
    rw [← sum_inner, S.sum_vec v, real_inner_self_eq_norm_sq, S.norm_base, one_pow]

/-- First-moment consistency follows automatically from second-moment consistency. -/
theorem first_moment_consistency {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (e : ι) (r : Fin k) (a : Q) :
    ∑ α : Fin k → Q with α r = a, S.localDist e α = S.marginal (I.scope e r) a := by
  have h := S.moment_consistency e r r a a
  rw [inner_vec_self_eq_marginal] at h
  simpa only [and_self] using h

/-- Centered variable-label vector `vec v a - μ_v(a) • base`, orthogonal to `base`. -/
@[expose] def centeredVec {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F) (v : V) (a : Q) : F :=
  S.vec v a - S.marginal v a • S.base

theorem inner_centeredVec_base {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F) (v : V) (a : Q) :
    ⟪S.centeredVec v a, S.base⟫ = 0 := by
  rw [centeredVec, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, S.norm_base,
    one_pow, mul_one, starRingEnd_apply, star_trivial, marginal, sub_self]

theorem sum_centeredVec {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F) (v : V) :
    ∑ a : Q, S.centeredVec v a = 0 := by
  simp_rw [centeredVec, Finset.sum_sub_distrib, ← Finset.sum_smul, S.sum_vec v,
    (S.isProbDist_marginal v).2, one_smul, sub_self]

/-- **Exact covariance identity**: the inner product of two centered vectors equals the local
covariance `⟪vec v a, vec w b⟫ - μ_v(a) μ_w(b)`. -/
theorem inner_centeredVec {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (v w : V) (a b : Q) :
    ⟪S.centeredVec v a, S.centeredVec w b⟫ =
      ⟪S.vec v a, S.vec w b⟫ - S.marginal v a * S.marginal w b := by
  have hbase : ⟪S.base, S.base⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.norm_base, one_pow]
  have h1 : ⟪S.base, S.vec w b⟫ = S.marginal w b := by rw [real_inner_comm]; rfl
  have h2 : ⟪S.vec v a, S.base⟫ = S.marginal v a := rfl
  simp only [centeredVec, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, hbase, h1, h2]
  ring

theorem norm_sq_centeredVec {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F) (v : V) (a : Q) :
    ‖S.centeredVec v a‖ ^ 2 = S.marginal v a * (1 - S.marginal v a) := by
  rw [← real_inner_self_eq_norm_sq, inner_centeredVec, inner_vec_self_eq_marginal]
  ring

/-- The Basic SDP objective value of `S`. -/
@[expose] def sdpVal [Fintype ι] {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F) : ℝ :=
  ∑ e, I.weight e * ∑ α : Fin k → Q, S.localDist e α * I.payoff e α

theorem sdpVal_nonneg [Fintype ι] {I : MaxKCSP V Q ι k} (hI : I.IsNonneg)
    (S : BasicSDPSolution I F) : 0 ≤ S.sdpVal :=
  sum_nonneg fun e _ => mul_nonneg (hI.1 e) (sum_nonneg fun α _ =>
    mul_nonneg (S.localDist_nonneg e α) (hI.2 e α))

theorem sdpVal_mem_Icc [Fintype ι] {I : MaxKCSP V Q ι k} (hI : I.IsNormalized)
    (S : BasicSDPSolution I F) : S.sdpVal ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sdpVal_nonneg hI.isNonneg S, ?_⟩
  calc S.sdpVal
      ≤ ∑ e, I.weight e * ∑ α : Fin k → Q, S.localDist e α := by
        refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hI.1.1 e)
        exact sum_le_sum fun α _ =>
          mul_le_of_le_one_right (S.localDist_nonneg e α) (hI.2 e α).2
    _ = 1 := by simpa only [S.sum_localDist, mul_one] using hI.1.2

/-- **Integral embedding**: every integral assignment `σ : V → Q` lifts to a `BasicSDPSolution`
in any real inner product space containing a unit vector `u`. -/
@[expose] def ofAssignment (I : MaxKCSP V Q ι k) {u : F} (hu : ‖u‖ = 1) (σ : V → Q) :
    BasicSDPSolution I F where
  base := u
  vec v a := if σ v = a then u else 0
  localDist e α := if α = (fun r => σ (I.scope e r)) then 1 else 0
  norm_base := hu
  sum_vec v := by
    rw [Finset.sum_ite_eq Finset.univ (σ v) (fun _ => u)]
    simp
  inner_vec_eq_zero v {a b} hab := by
    by_cases ha : σ v = a <;> by_cases hb : σ v = b
    · exact absurd (ha.symm.trans hb) hab
    · simp [ha, hab]
    · simp [hb, hab.symm]
    · simp [ha, hb]
  localDist_nonneg e α := by split_ifs <;> norm_num
  sum_localDist e := by
    rw [Finset.sum_ite_eq' Finset.univ (fun r => σ (I.scope e r)) (fun _ => (1 : ℝ))]
    simp
  moment_consistency e r s a b := by
    rw [Finset.sum_filter]
    rw [Finset.sum_eq_single (fun t => σ (I.scope e t))]
    · by_cases h : σ (I.scope e r) = a ∧ σ (I.scope e s) = b
      · simp [h.1, h.2, hu]
      · simp only [h, ↓reduceIte]
        by_cases hr : σ (I.scope e r) = a
        · have hs : σ (I.scope e s) ≠ b := fun hs => h ⟨hr, hs⟩
          simp [hr, hs]
        · simp [hr]
    · intro α _ hα
      simp [hα]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- **Relaxation soundness**: the integral embedding of `σ` achieves SDP objective `I.val σ`. -/
theorem sdpVal_ofAssignment [Fintype ι] (I : MaxKCSP V Q ι k) {u : F} (hu : ‖u‖ = 1)
    (σ : V → Q) : (ofAssignment I hu σ).sdpVal = I.val σ := by
  unfold sdpVal ofAssignment MaxKCSP.val
  refine sum_congr rfl fun e _ => ?_
  congr 1
  rw [Finset.sum_eq_single (fun r => σ (I.scope e r))]
  · simp
  · intro α _ hα
    simp [hα]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Local-marginal product rounding achieves at most the integral optimum on injective-scope
instances. -/
theorem fractionalVal_marginal_le_opt [Finite V] [Nonempty Q] [Fintype ι]
    {I : MaxKCSP V Q ι k} (hinj : ∀ e, Function.Injective (I.scope e))
    (S : BasicSDPSolution I F) : I.fractionalVal S.marginal ≤ I.opt :=
  MaxKCSP.fractionalVal_le_opt hinj S.isProbDist_marginal

/-- Transport a `BasicSDPSolution` along a linear isometry equivalence `U : F ≃ₗᵢ[ℝ] F'`. -/
@[expose] def mapIsometry {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F) (U : F ≃ₗᵢ[ℝ] F') :
    BasicSDPSolution I F' where
  base := U S.base
  vec v a := U (S.vec v a)
  localDist := S.localDist
  norm_base := by rw [U.norm_map, S.norm_base]
  sum_vec v := by rw [← map_sum, S.sum_vec v]
  inner_vec_eq_zero v {a b} hab := by rw [U.inner_map_map, S.inner_vec_eq_zero v hab]
  localDist_nonneg := S.localDist_nonneg
  sum_localDist := S.sum_localDist
  moment_consistency e r s a b := by rw [U.inner_map_map, S.moment_consistency e r s a b]

@[simp]
theorem sdpVal_mapIsometry [Fintype ι] {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (U : F ≃ₗᵢ[ℝ] F') : (S.mapIsometry U).sdpVal = S.sdpVal := rfl

end BasicSDPSolution

/-! ### : Positive-Semidefinite Gram-Matrix Formulation & Equivalence -/

/-- Positive-semidefinite Gram-matrix formulation of the canonical Basic SDP relaxation for
`MaxKCSP`: a real positive-semidefinite matrix `gram : Matrix (V × Q) (V × Q) ℝ` with
block-diagonal orthogonality, unit inter-block sums, and consistent local constraint
distributions. -/
structure BasicSDPGram {V Q ι : Type*} {k : ℕ} [Fintype V] [Fintype Q] [DecidableEq Q]
    (I : MaxKCSP V Q ι k) where
  /-- The global Gram matrix indexed by variable-label pairs `(v, a)`. -/
  gram : Matrix (V × Q) (V × Q) ℝ
  /-- Positive semidefiniteness of the Gram matrix. -/
  posSemidef : gram.PosSemidef
  /-- Distinct labels of the same variable are orthogonal. -/
  orthog : ∀ v {a b : Q}, a ≠ b → gram (v, a) (v, b) = 0
  /-- Every variable block sums to the same unit vector, giving unit cross-block sums. -/
  blockSum : ∀ v w, ∑ a : Q, ∑ b : Q, gram (v, a) (w, b) = 1
  /-- Local constraint probability distributions. -/
  localDist : ι → (Fin k → Q) → ℝ
  /-- Local distributions are nonnegative. -/
  localDist_nonneg : ∀ e α, 0 ≤ localDist e α
  /-- Local distributions sum to `1`. -/
  sum_localDist : ∀ e, ∑ α : Fin k → Q, localDist e α = 1
  /-- Pairwise moment consistency between `localDist` and `gram`. -/
  moment_consistency : ∀ e (r s : Fin k) (a b : Q),
    ∑ α : Fin k → Q with α r = a ∧ α s = b, localDist e α =
      gram (I.scope e r, a) (I.scope e s, b)

namespace BasicSDPGram

variable {V Q ι : Type*} {k : ℕ} [Fintype V] [Fintype Q] [DecidableEq Q]

/-- The Basic SDP objective value of a Gram-matrix solution. -/
@[expose] def sdpVal [Fintype ι] {I : MaxKCSP V Q ι k} (G : BasicSDPGram I) : ℝ :=
  ∑ e, I.weight e * ∑ α : Fin k → Q, G.localDist e α * I.payoff e α

/-- **PSD-to-Vector Realization**: every positive-semidefinite Gram-matrix Basic SDP solution on a
nonempty finite variable set realizes as a Hilbert-space `BasicSDPSolution` in
`EuclideanSpace ℝ (V × Q)` with identical Gram inner products and objective value. -/
noncomputable def toSolution [DecidableEq V] [Nonempty V] {I : MaxKCSP V Q ι k}
    (G : BasicSDPGram I) : BasicSDPSolution I (EuclideanSpace ℝ (V × Q)) :=
  let hfac := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp G.posSemidef.nonneg
  let C : Matrix (V × Q) (V × Q) ℝ := Classical.choose hfac
  have hC : G.gram = star C * C := Classical.choose_spec hfac
  let vec : V → Q → EuclideanSpace ℝ (V × Q) :=
    fun v a => WithLp.toLp 2 (fun idx => C idx (v, a))
  have hinner : ∀ v w a b, ⟪vec v a, vec w b⟫ = G.gram (v, a) (w, b) := by
    intro v w a b
    rw [EuclideanSpace.inner_toLp_toLp, hC, Matrix.mul_apply]
    simp only [dotProduct, star_trivial, Matrix.star_apply]
    exact sum_congr rfl fun idx _ => mul_comm _ _
  let v₀ : V := Classical.arbitrary V
  let base : EuclideanSpace ℝ (V × Q) := ∑ a : Q, vec v₀ a
  have hsum_inner : ∀ v w, ⟪∑ a : Q, vec v a, ∑ b : Q, vec w b⟫ = 1 := by
    intro v w
    rw [sum_inner]
    simp_rw [inner_sum, hinner]
    exact G.blockSum v w
  have hnorm_base : ‖base‖ = 1 := by
    have hsq : ‖base‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hsum_inner v₀ v₀
    nlinarith [norm_nonneg base]
  have hsum_vec : ∀ v, ∑ a : Q, vec v a = base := by
    intro v
    have hdiff : ‖(∑ a : Q, vec v a) - base‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      have h1 := hsum_inner v v
      have h2 := hsum_inner v v₀
      have h3 := hsum_inner v₀ v
      have h4 := hsum_inner v₀ v₀
      dsimp only [base]
      linarith
    have hzero : ‖(∑ a : Q, vec v a) - base‖ = 0 := by
      nlinarith [norm_nonneg ((∑ a, vec v a) - base)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  { base := base
    vec := vec
    localDist := G.localDist
    norm_base := hnorm_base
    sum_vec := hsum_vec
    inner_vec_eq_zero := fun v {a b} hab => by rw [hinner, G.orthog v hab]
    localDist_nonneg := G.localDist_nonneg
    sum_localDist := G.sum_localDist
    moment_consistency := fun e r s a b => by rw [hinner, G.moment_consistency e r s a b] }

@[simp]
theorem sdpVal_toSolution [DecidableEq V] [Nonempty V] [Fintype ι] {I : MaxKCSP V Q ι k}
    (G : BasicSDPGram I) : G.toSolution.sdpVal = G.sdpVal := by
  rfl

theorem inner_toSolution_eq_gram [DecidableEq V] [Nonempty V] {I : MaxKCSP V Q ι k}
    (G : BasicSDPGram I) (v w : V) (a b : Q) :
    ⟪G.toSolution.vec v a, G.toSolution.vec w b⟫ = G.gram (v, a) (w, b) := by
  dsimp only [toSolution]
  let hfac := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp G.posSemidef.nonneg
  let C : Matrix (V × Q) (V × Q) ℝ := Classical.choose hfac
  have hC : G.gram = star C * C := Classical.choose_spec hfac
  calc ⟪WithLp.toLp 2 (fun idx => C idx (v, a)), WithLp.toLp 2 (fun idx => C idx (w, b))⟫
      = (star C * C) (v, a) (w, b) := by
        rw [EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply]
        simp only [dotProduct, star_trivial, Matrix.star_apply]
        exact sum_congr rfl fun idx _ => mul_comm _ _
    _ = G.gram (v, a) (w, b) := congrFun (congrFun hC.symm (v, a)) (w, b)

end BasicSDPGram

/-- **Vector-to-PSD Extraction**: the Gram matrix of any Hilbert-space `BasicSDPSolution` is
positive semidefinite and yields a `BasicSDPGram` with identical objective value. -/
def BasicSDPSolution.toGram {V Q ι F : Type*} {k : ℕ} [Fintype V] [Fintype Q] [DecidableEq Q]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {I : MaxKCSP V Q ι k}
    (S : BasicSDPSolution I F) : BasicSDPGram I where
  gram := Matrix.of fun p q : V × Q => ⟪S.vec p.1 p.2, S.vec q.1 q.2⟫
  posSemidef := by
    refine ⟨?_, fun x => ?_⟩
    · ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, real_inner_comm]
    · have hid :
          (x.sum fun i xi => x.sum fun j xj =>
            star xi * Matrix.of (fun p q : V × Q => ⟪S.vec p.1 p.2, S.vec q.1 q.2⟫) i j * xj) =
            ‖x.sum fun p xp => xp • S.vec p.1 p.2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp_rw [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, Matrix.of_apply]
        refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
      rw [hid]
      positivity
  orthog v {_ _} hab := S.inner_vec_eq_zero v hab
  blockSum v w := by
    have h : ∑ a : Q, ∑ b : Q, ⟪S.vec v a, S.vec w b⟫ =
        ⟪∑ a : Q, S.vec v a, ∑ b : Q, S.vec w b⟫ := by
      rw [sum_inner]
      exact sum_congr rfl fun a _ => (inner_sum ..).symm
    change ∑ a : Q, ∑ b : Q, ⟪S.vec v a, S.vec w b⟫ = 1
    rw [h, S.sum_vec v, S.sum_vec w, real_inner_self_eq_norm_sq, S.norm_base, one_pow]
  localDist := S.localDist
  localDist_nonneg := S.localDist_nonneg
  sum_localDist := S.sum_localDist
  moment_consistency := S.moment_consistency

@[simp]
theorem BasicSDPSolution.sdpVal_toGram {V Q ι F : Type*} {k : ℕ} [Fintype V] [Fintype Q]
    [DecidableEq Q] [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F) : S.toGram.sdpVal = S.sdpVal := by
  rfl

/-- **Exact equivalence between vector and PSD Gram-matrix Basic SDP feasibility**: a value `t` is
realized by a `BasicSDPSolution` in `EuclideanSpace ℝ (V × Q)` if and only if it is realized by a
`BasicSDPGram`. -/
theorem exists_basicSDPSolution_sdpVal_iff_gram {V Q ι : Type*} {k : ℕ} [Fintype V]
    [Nonempty V] [Fintype Q] [DecidableEq Q] [Fintype ι] (I : MaxKCSP V Q ι k) (t : ℝ) :
    (∃ S : BasicSDPSolution I (EuclideanSpace ℝ (V × Q)), S.sdpVal = t) ↔
      ∃ G : BasicSDPGram I, G.sdpVal = t := by
  classical
  exact ⟨fun ⟨S, hS⟩ => ⟨S.toGram, hS⟩, fun ⟨G, hG⟩ => ⟨G.toSolution, hG⟩⟩

/-! ### : Gaussian Hyperplane & Multi-Dimensional Rounding Value Bounds -/

/-- Equivalence between `Fin 2 → α` and `α × α`. -/
private def finTwoEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by funext r; fin_cases r <;> rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- Sign map `true ↦ 1`, `false ↦ -1` used in Boolean Basic SDP decompositions. -/
@[expose] def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp] theorem boolSign_true : boolSign true = 1 := rfl
@[simp] theorem boolSign_false : boolSign false = -1 := rfl

namespace BasicSDPSolution

section BooleanHyperplane

variable {V ι F : Type*} {k : ℕ} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Signed unit vector `vec v true - vec v false` of a Boolean Basic SDP solution. -/
@[expose] def signedVec {I : MaxKCSP V Bool ι k} (S : BasicSDPSolution I F) (v : V) : F :=
  S.vec v true - S.vec v false

/-- Every signed vector of a Boolean Basic SDP solution has unit norm. -/
theorem norm_signedVec {I : MaxKCSP V Bool ι k} (S : BasicSDPSolution I F) (v : V) :
    ‖S.signedVec v‖ = 1 := by
  have hsq : ‖S.signedVec v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, signedVec, inner_sub_left, inner_sub_right, inner_sub_right,
      S.inner_vec_eq_zero v (by decide : (true : Bool) ≠ false),
      S.inner_vec_eq_zero v (by decide : (false : Bool) ≠ true),
      inner_vec_self_eq_marginal, inner_vec_self_eq_marginal]
    have hsum := (S.isProbDist_marginal v).2
    simp only [Fintype.sum_bool] at hsum
    linarith
  nlinarith [norm_nonneg (S.signedVec v)]

/-- Decomposition of Boolean label vectors in terms of `base` and `signedVec`. -/
theorem vec_bool_eq {I : MaxKCSP V Bool ι k} (S : BasicSDPSolution I F) (v : V) (b : Bool) :
    S.vec v b = (1 / 2 : ℝ) • (S.base + boolSign b • S.signedVec v) := by
  have hsum : S.vec v true + S.vec v false = S.base := by
    simpa only [Fintype.sum_bool] using S.sum_vec v
  cases b with
  | true =>
    simp only [boolSign_true, one_smul, signedVec, ← hsum]
    module
  | false =>
    simp only [boolSign_false, neg_smul, one_smul, signedVec, ← hsum]
    module

/-- Closed-form inner product of Boolean label vectors in terms of `base` and `signedVec`. -/
theorem inner_vec_bool {I : MaxKCSP V Bool ι k} (S : BasicSDPSolution I F)
    (v w : V) (a b : Bool) :
    ⟪S.vec v a, S.vec w b⟫ =
      (1 + boolSign a * ⟪S.base, S.signedVec v⟫ + boolSign b * ⟪S.base, S.signedVec w⟫ +
        boolSign a * boolSign b * ⟪S.signedVec v, S.signedVec w⟫) / 4 := by
  have hbb : ⟪S.base, S.base⟫ = 1 := by rw [real_inner_self_eq_norm_sq, S.norm_base, one_pow]
  rw [S.vec_bool_eq v a, S.vec_bool_eq w b]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    starRingEnd_apply, star_trivial, hbb, real_inner_comm (S.signedVec v) S.base]
  ring

/-- For any binary (`k = 2`) Boolean `Max-2-CSP`, each local probability `localDist e α` equals
the Gram inner product `⟪vec (scope e 0) (α 0), vec (scope e 1) (α 1)⟫`. -/
theorem localDist_two_eq {I : MaxKCSP V Bool ι 2} (S : BasicSDPSolution I F)
    (e : ι) (α : Fin 2 → Bool) :
    S.localDist e α = ⟪S.vec (I.scope e 0) (α 0), S.vec (I.scope e 1) (α 1)⟫ := by
  rw [← S.moment_consistency e 0 1 (α 0) (α 1)]
  rw [Finset.sum_filter, Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    have hneq : ¬ (β 0 = α 0 ∧ β 1 = α 1) := fun h => hβα (by
      funext r
      fin_cases r
      · exact h.1
      · exact h.2)
    simp [hneq]
  · intro h
    exact absurd (Finset.mem_univ α) h

/-- **Exact equivalence between Basic SDP and Goemans–Williamson SDP for `Max-Cut`**: the Basic SDP
objective of any solution `S` equals `MaxCut.sdpValue` at its unit vectors `S.signedVec`. -/
theorem sdpVal_maxCut_eq_gw [Fintype ι] (ends : ι → V × V) (w : ι → ℝ)
    (S : BasicSDPSolution (MaxKCSP.maxCut ends w) F) :
    S.sdpVal = Cslib.Algorithms.Lean.MaxCut.sdpValue ends w S.signedVec := by
  unfold sdpVal Cslib.Algorithms.Lean.MaxCut.sdpValue
  refine sum_congr rfl fun e _ => ?_
  have hsum :
      ∑ α : Fin 2 → Bool, S.localDist e α * (MaxKCSP.maxCut ends w).payoff e α =
        (1 - ⟪S.signedVec (ends e).1, S.signedVec (ends e).2⟫) / 2 := by
    have hpair :
        ∑ α : Fin 2 → Bool, S.localDist e α * (MaxKCSP.maxCut ends w).payoff e α =
          S.localDist e ![true, false] + S.localDist e ![false, true] := by
      rw [Fintype.sum_equiv (finTwoEquiv Bool) _
        (fun p : Bool × Bool => S.localDist e ![p.1, p.2] * (if p.1 ≠ p.2 then (1 : ℝ) else 0))]
      · rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true,
          ite_true, ite_false, mul_one, mul_zero, zero_add, add_zero]
      · intro α
        have hα : ![α 0, α 1] = α := by funext r; fin_cases r <;> rfl
        by_cases h : α 0 = α 1 <;>
          simp [finTwoEquiv, hα, MaxKCSP.maxCut, MaxKCSP.ofPredicate, h]
    rw [hpair, S.localDist_two_eq e ![true, false], S.localDist_two_eq e ![false, true],
      S.inner_vec_bool, S.inner_vec_bool]
    simp only [MaxKCSP.maxCut, MaxKCSP.ofPredicate, Matrix.cons_val_zero, Matrix.cons_val_one,
      boolSign_true, boolSign_false]
    ring
  rw [hsum]
  change w e * _ = _
  ring

/-- **Converse lift from Goemans–Williamson unit vectors to a `BasicSDPSolution` of `Max-Cut`**
in `WithLp 2 (F × ℝ)`. -/
@[expose] noncomputable def ofMaxCutVectors (ends : ι → V × V) (w : ι → ℝ) {x : V → F}
    (hx : ∀ v, ‖x v‖ = 1) : BasicSDPSolution (MaxKCSP.maxCut ends w) (WithLp 2 (F × ℝ)) where
  base := WithLp.toLp 2 (0, 1)
  vec v b := WithLp.toLp 2 ((boolSign b / 2) • x v, 1 / 2)
  localDist e α := (1 + boolSign (α 0) * boolSign (α 1) * ⟪x (ends e).1, x (ends e).2⟫) / 4
  norm_base := by
    have hsq : ‖WithLp.toLp 2 ((0 : F), (1 : ℝ))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : F), (1 : ℝ)))]
  sum_vec v := by
    rw [Fintype.sum_bool]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · simp only [WithLp.ofLp_add, Prod.fst_add, boolSign_true, boolSign_false]
      module
    · simp only [WithLp.ofLp_add, Prod.snd_add]
      norm_num
  inner_vec_eq_zero v {a b} hab := by
    rw [WithLp.prod_inner_apply, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      hx v, one_pow, starRingEnd_apply, star_trivial]
    cases a <;> cases b
    · exact absurd rfl hab
    · simp only [boolSign_false, boolSign_true, real_inner_self_eq_norm_sq]; norm_num
    · simp only [boolSign_true, boolSign_false, real_inner_self_eq_norm_sq]; norm_num
    · exact absurd rfl hab
  localDist_nonneg e α := by
    have h := abs_le.1 (by simpa [hx] using abs_real_inner_le_norm (x (ends e).1) (x (ends e).2))
    cases α 0 <;> cases α 1 <;> simp only [boolSign_true, boolSign_false] <;> linarith
  sum_localDist e := by
    rw [Fintype.sum_equiv (finTwoEquiv Bool) _
      (fun p : Bool × Bool =>
        (1 + boolSign p.1 * boolSign p.2 * ⟪x (ends e).1, x (ends e).2⟫) / 4)]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, boolSign_true, boolSign_false]
      ring
    · intro α; rfl
  moment_consistency e r s a b := by
    rw [Finset.sum_filter, Fintype.sum_equiv (finTwoEquiv Bool) _
      (fun p : Bool × Bool =>
        if (if r = 0 then p.1 else p.2) = a ∧ (if s = 0 then p.1 else p.2) = b then
          (1 + boolSign p.1 * boolSign p.2 * ⟪x (ends e).1, x (ends e).2⟫) / 4
        else 0)]
    · rw [Fintype.sum_prod_type]
      have hx1 : ⟪x (ends e).1, x (ends e).1⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hx, one_pow]
      have hx2 : ⟪x (ends e).2, x (ends e).2⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hx, one_pow]
      rw [WithLp.prod_inner_apply, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, RCLike.inner_apply, conj_trivial]
      fin_cases r <;> fin_cases s <;> cases a <;> cases b <;>
        simp only [Fintype.sum_bool, MaxKCSP.maxCut, MaxKCSP.ofPredicate, Fin.zero_eta, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, boolSign_true, boolSign_false,
          Fin.isValue, Fin.reduceEq, and_self, true_and, false_and, and_true, and_false,
          reduceCtorEq, ite_true, ite_false, hx1, hx2,
          real_inner_comm (x (ends e).2) (x (ends e).1)] <;>
        ring
    · intro α
      fin_cases r <;> fin_cases s <;> rfl

theorem sdpVal_ofMaxCutVectors [Fintype ι] (ends : ι → V × V) (w : ι → ℝ) {x : V → F}
    (hx : ∀ v, ‖x v‖ = 1) :
    (ofMaxCutVectors ends w hx).sdpVal = Cslib.Algorithms.Lean.MaxCut.sdpValue ends w x := by
  rw [sdpVal_maxCut_eq_gw]
  unfold Cslib.Algorithms.Lean.MaxCut.sdpValue
  refine sum_congr rfl fun e _ => ?_
  have hinner :
      ⟪(ofMaxCutVectors ends w hx).signedVec (ends e).1,
        (ofMaxCutVectors ends w hx).signedVec (ends e).2⟫ =
        ⟪x (ends e).1, x (ends e).2⟫ := by
    have hv (v : V) : (ofMaxCutVectors ends w hx).signedVec v = WithLp.toLp 2 (x v, 0) := by
      unfold signedVec ofMaxCutVectors
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · simp only [WithLp.ofLp_sub, Prod.fst_sub, boolSign_true, boolSign_false]
        module
      · simp only [WithLp.ofLp_sub, Prod.snd_sub, sub_self]
    rw [hv, hv, WithLp.prod_inner_apply]
    simp
  rw [hinner]

/-- Homogeneous Gaussian hyperplane rounding for a Boolean Basic SDP solution. -/
@[expose] noncomputable def hyperplaneRound {I : MaxKCSP V Bool ι k}
    (S : BasicSDPSolution I F) (r : F) (v : V) : Bool :=
  Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.signedVec r v

/-- Augmented unit-vector family pairing `base` (at `none`) with `signedVec v` (at `some v`). -/
@[expose] def augVec {I : MaxKCSP V Bool ι k} (S : BasicSDPSolution I F) : Option V → F
  | none => S.base
  | some v => S.signedVec v

theorem norm_augVec {I : MaxKCSP V Bool ι k} (S : BasicSDPSolution I F) (o : Option V) :
    ‖S.augVec o‖ = 1 := by
  cases o with
  | none => exact S.norm_base
  | some v => exact S.norm_signedVec v

/-- Base-aligned Gaussian hyperplane rounding for arbitrary Boolean CSPs: variable `v` receives
`true` iff `signedVec v` and `base` lie on the same side of the random hyperplane orthogonal to
`r`. -/
@[expose] noncomputable def alignedHyperplaneRound {I : MaxKCSP V Bool ι k}
    (S : BasicSDPSolution I F) (r : F) (v : V) : Bool :=
  decide (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) =
    Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none)

variable [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- **Exact Gaussian hyperplane rounding value for `Max-Cut`** on a Basic SDP solution. -/
theorem integral_val_maxCut_hyperplaneRound [Fintype ι] (ends : ι → V × V) (w : ι → ℝ)
    (S : BasicSDPSolution (MaxKCSP.maxCut ends w) F) :
    ∫ r, (MaxKCSP.maxCut ends w).val (S.hyperplaneRound r) ∂stdGaussian F =
      ∑ e, w e * (Real.arccos ⟪S.signedVec (ends e).1, S.signedVec (ends e).2⟫ / Real.pi) := by
  simp_rw [MaxKCSP.val_maxCut]
  exact Cslib.Algorithms.Lean.MaxCut.integral_cutValue_hyperplaneSide ends w S.norm_signedVec

/-- **Goemans–Williamson Gaussian hyperplane rounding bound for Basic SDP `Max-Cut`**: the
expected cut value is at least `goemansWilliamsonConstant` (`> 0.87856`) times `S.sdpVal`. -/
theorem goemansWilliamsonConstant_mul_sdpVal_maxCut_le [Fintype ι] (ends : ι → V × V) {w : ι → ℝ}
    (hw : ∀ e, 0 ≤ w e) (S : BasicSDPSolution (MaxKCSP.maxCut ends w) F) :
    Real.goemansWilliamsonConstant * S.sdpVal ≤
      ∫ r, (MaxKCSP.maxCut ends w).val (S.hyperplaneRound r) ∂stdGaussian F := by
  rw [S.sdpVal_maxCut_eq_gw]
  simp_rw [MaxKCSP.val_maxCut]
  exact Cslib.Algorithms.Lean.MaxCut.goemansWilliamsonConstant_mul_sdpValue_le_integral
    ends hw S.norm_signedVec

/-- Existence of an integral cut achieving at least `goemansWilliamsonConstant * S.sdpVal`. -/
theorem exists_goemansWilliamsonConstant_mul_sdpVal_maxCut_le [Fintype ι] (ends : ι → V × V)
    {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (S : BasicSDPSolution (MaxKCSP.maxCut ends w) F) :
    ∃ σ : V → Bool, Real.goemansWilliamsonConstant * S.sdpVal ≤ (MaxKCSP.maxCut ends w).val σ := by
  have hint : Integrable (fun r => (MaxKCSP.maxCut ends w).val (S.hyperplaneRound r))
      (stdGaussian F) := by
    simp_rw [MaxKCSP.val_maxCut]
    exact Cslib.Algorithms.Lean.MaxCut.integrable_cutValue_hyperplaneSide ends w S.signedVec
      (stdGaussian F)
  obtain ⟨r, hr⟩ := exists_integral_le hint
  exact ⟨S.hyperplaneRound r, (goemansWilliamsonConstant_mul_sdpVal_maxCut_le ends hw S).trans hr⟩

omit [FiniteDimensional ℝ F] in
/-- Measurability of the pair-assignment event for base-aligned hyperplane rounding. -/
theorem measurableSet_alignedHyperplaneRound_pair {I : MaxKCSP V Bool ι k}
    (S : BasicSDPSolution I F) (v w : V) (a b : Bool) :
    MeasurableSet
      {r : F | S.alignedHyperplaneRound r v = a ∧ S.alignedHyperplaneRound r w = b} := by
  have hm (u : V) (c : Bool) : MeasurableSet {r : F | S.alignedHyperplaneRound r u = c} := by
    cases c
    · convert Cslib.Algorithms.Lean.MaxCut.measurableSet_hyperplaneSide_ne S.augVec (some u) none
        using 1
      ext r
      simp [alignedHyperplaneRound]
    · convert Cslib.Algorithms.Lean.MaxCut.measurableSet_hyperplaneSide_eq S.augVec (some u) none
        using 1
      ext r
      simp [alignedHyperplaneRound]
  exact (hm v a).inter (hm w b)

/-- **Exact closed-form pair probabilities for base-aligned Gaussian hyperplane rounding**:
for any variables `v, w` and target bits `a, b`, the rounding probability is
`1 - (arccos(s_a ⟪base, x_v⟫) + arccos(s_b ⟪base, x_w⟫) + arccos(s_a s_b ⟪x_v, x_w⟫)) / (2π)`. -/
theorem integral_alignedHyperplaneRound_pair {I : MaxKCSP V Bool ι k}
    (S : BasicSDPSolution I F) (v w : V) (a b : Bool) :
    ∫ r : F, (if S.alignedHyperplaneRound r v = a ∧ S.alignedHyperplaneRound r w = b
        then (1 : ℝ) else 0) ∂stdGaussian F =
      1 - (Real.arccos (boolSign a * ⟪S.base, S.signedVec v⟫) +
        Real.arccos (boolSign b * ⟪S.base, S.signedVec w⟫) +
        Real.arccos (boolSign a * boolSign b * ⟪S.signedVec v, S.signedVec w⟫)) /
          (2 * Real.pi) := by
  cases a <;> cases b
  · have hpt :
        (fun r : F =>
          if S.alignedHyperplaneRound r v = false ∧ S.alignedHyperplaneRound r w = false
          then (1 : ℝ) else 0) =
        fun r : F =>
          if Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none ≠
              Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) ∧
            Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) =
              Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some w)
          then (1 : ℝ) else 0 := by
      ext r
      simp only [alignedHyperplaneRound, decide_eq_false_iff_not]
      cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none <;>
        cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) <;>
        cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some w) <;>
        simp
    rw [hpt, Cslib.Algorithms.Lean.MaxDicut.integral_hyperplaneSide_ne_and_eq S.norm_augVec
      none (some v) (some w)]
    simp only [augVec, boolSign_false, inner_neg_left]
    ring_nf
  · have hpt :
        (fun r : F =>
          if S.alignedHyperplaneRound r v = false ∧ S.alignedHyperplaneRound r w = true
          then (1 : ℝ) else 0) =
        fun r : F =>
          if Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) ≠
              Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none ∧
            Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none =
              Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some w)
          then (1 : ℝ) else 0 := by
      ext r
      simp only [alignedHyperplaneRound, decide_eq_false_iff_not, decide_eq_true_eq]
      cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none <;>
        cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) <;>
        cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some w) <;>
        simp
    rw [hpt, Cslib.Algorithms.Lean.MaxDicut.integral_hyperplaneSide_ne_and_eq S.norm_augVec
      (some v) none (some w)]
    simp only [augVec, boolSign_false, boolSign_true, inner_neg_left,
      real_inner_comm (S.signedVec v) S.base]
    ring_nf
  · have hpt :
        (fun r : F =>
          if S.alignedHyperplaneRound r v = true ∧ S.alignedHyperplaneRound r w = false
          then (1 : ℝ) else 0) =
        fun r : F =>
          if Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some w) ≠
              Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none ∧
            Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none =
              Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v)
          then (1 : ℝ) else 0 := by
      ext r
      simp only [alignedHyperplaneRound, decide_eq_false_iff_not, decide_eq_true_eq]
      cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none <;>
        cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) <;>
        cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some w) <;>
        simp
    rw [hpt, Cslib.Algorithms.Lean.MaxDicut.integral_hyperplaneSide_ne_and_eq S.norm_augVec
      (some w) none (some v)]
    simp only [augVec, boolSign_false, boolSign_true, inner_neg_left,
      real_inner_comm (S.signedVec w) S.base, real_inner_comm (S.signedVec w) (S.signedVec v)]
    ring_nf
  · have hpt :
        (fun r : F =>
          if S.alignedHyperplaneRound r v = true ∧ S.alignedHyperplaneRound r w = true
          then (1 : ℝ) else 0) =
        fun r : F =>
          if Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none =
              Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) ∧
            Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) =
              Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some w)
          then (1 : ℝ) else 0 := by
      ext r
      simp only [alignedHyperplaneRound, decide_eq_true_eq]
      cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r none <;>
        cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some v) <;>
        cases Cslib.Algorithms.Lean.MaxCut.hyperplaneSide S.augVec r (some w) <;>
        simp
    rw [hpt, Cslib.Algorithms.Lean.MaxDicut.integral_hyperplaneSide_all_eq S.norm_augVec
      none (some v) (some w)]
    simp only [augVec, boolSign_true, one_mul]

/-- Local-distribution rounding bound for every Boolean `2`-tuple `(α 0, α 1)`:
`goemansWilliamsonDicutConstant * S.localDist e α` is at most the aligned Gaussian rounding
probability of `α`. -/
theorem goemansWilliamsonDicutConstant_mul_localDist_le_integral_aligned
    {I : MaxKCSP V Bool ι 2} (S : BasicSDPSolution I F) (e : ι) (α : Fin 2 → Bool) :
    Real.goemansWilliamsonDicutConstant * S.localDist e α ≤
      ∫ r : F, (if S.alignedHyperplaneRound r (I.scope e 0) = α 0 ∧
          S.alignedHyperplaneRound r (I.scope e 1) = α 1 then (1 : ℝ) else 0) ∂stdGaussian F := by
  rw [S.localDist_two_eq e α, S.inner_vec_bool, S.integral_alignedHyperplaneRound_pair]
  have hunit (u : F) (hu : ‖u‖ = 1) (b : Bool) : ‖boolSign b • u‖ = 1 := by
    cases b <;> simp [boolSign, hu]
  have hgw := Cslib.Algorithms.Lean.MaxDicut.goemansWilliamsonDicutConstant_mul_add_inner_le
    S.norm_base (hunit _ (S.norm_signedVec (I.scope e 0)) (α 0))
    (hunit _ (S.norm_signedVec (I.scope e 1)) (α 1))
  simp only [inner_smul_right, inner_smul_left, starRingEnd_apply, star_trivial] at hgw
  have hlhs :
      Real.goemansWilliamsonDicutConstant *
          ((1 + boolSign (α 0) * ⟪S.base, S.signedVec (I.scope e 0)⟫ +
            boolSign (α 1) * ⟪S.base, S.signedVec (I.scope e 1)⟫ +
            boolSign (α 0) * boolSign (α 1) *
              ⟪S.signedVec (I.scope e 0), S.signedVec (I.scope e 1)⟫) / 4) =
        Real.goemansWilliamsonDicutConstant / 4 *
          (1 + boolSign (α 0) * ⟪S.base, S.signedVec (I.scope e 0)⟫ +
            boolSign (α 1) * ⟪S.base, S.signedVec (I.scope e 1)⟫ +
            boolSign (α 1) * (boolSign (α 0) *
              ⟪S.signedVec (I.scope e 0), S.signedVec (I.scope e 1)⟫)) := by ring
  have hrhs :
      boolSign (α 0) * boolSign (α 1) * ⟪S.signedVec (I.scope e 0), S.signedVec (I.scope e 1)⟫ =
        boolSign (α 1) * (boolSign (α 0) *
          ⟪S.signedVec (I.scope e 0), S.signedVec (I.scope e 1)⟫) := by ring
  rw [hlhs, hrhs]
  exact hgw

/-- Integrability of any Boolean `2`-CSP objective under base-aligned Gaussian hyperplane
rounding. -/
theorem integrable_val_alignedHyperplaneRound [Fintype ι] {I : MaxKCSP V Bool ι 2}
    (S : BasicSDPSolution I F) :
    Integrable (fun r : F => I.val (S.alignedHyperplaneRound r)) (stdGaussian F) := by
  have hrep :
      (fun r : F => I.val (S.alignedHyperplaneRound r)) =
        fun r : F => ∑ e : ι, ∑ α : Fin 2 → Bool,
          if S.alignedHyperplaneRound r (I.scope e 0) = α 0 ∧
              S.alignedHyperplaneRound r (I.scope e 1) = α 1
          then I.weight e * I.payoff e α else 0 := by
    ext r
    unfold MaxKCSP.val
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (fun t : Fin 2 => S.alignedHyperplaneRound r (I.scope e t))]
    · simp
    · intro α _ hα
      have hnot : ¬ (S.alignedHyperplaneRound r (I.scope e 0) = α 0 ∧
          S.alignedHyperplaneRound r (I.scope e 1) = α 1) := fun h => hα (by
        funext t
        fin_cases t
        · exact h.1.symm
        · exact h.2.symm)
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hrep]
  refine integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun α _ => ?_
  exact Cslib.Algorithms.Lean.MaxCut.integrable_ite_const (stdGaussian F)
    (S.measurableSet_alignedHyperplaneRound_pair (I.scope e 0) (I.scope e 1) (α 0) (α 1)) _

/-- **Universal Basic SDP Gaussian hyperplane rounding bound for all nonnegative Boolean
`Max-2-CSP`s**: for every nonnegative `I : MaxKCSP V Bool ι 2` and every `BasicSDPSolution S`,
base-aligned hyperplane rounding achieves expected value at least
`goemansWilliamsonDicutConstant * S.sdpVal` (`> 0.79607 * S.sdpVal`). -/
theorem goemansWilliamsonDicutConstant_mul_sdpVal_le [Fintype ι] {I : MaxKCSP V Bool ι 2}
    (hI : I.IsNonneg) (S : BasicSDPSolution I F) :
    Real.goemansWilliamsonDicutConstant * S.sdpVal ≤
      ∫ r : F, I.val (S.alignedHyperplaneRound r) ∂stdGaussian F := by
  have hrep :
      (fun r : F => I.val (S.alignedHyperplaneRound r)) =
        fun r : F => ∑ e : ι, ∑ α : Fin 2 → Bool,
          (I.weight e * I.payoff e α) *
            if S.alignedHyperplaneRound r (I.scope e 0) = α 0 ∧
                S.alignedHyperplaneRound r (I.scope e 1) = α 1
            then (1 : ℝ) else 0 := by
    ext r
    unfold MaxKCSP.val
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (fun t : Fin 2 => S.alignedHyperplaneRound r (I.scope e t))]
    · simp
    · intro α _ hα
      have hnot : ¬ (S.alignedHyperplaneRound r (I.scope e 0) = α 0 ∧
          S.alignedHyperplaneRound r (I.scope e 1) = α 1) := fun h => hα (by
        funext t
        fin_cases t
        · exact h.1.symm
        · exact h.2.symm)
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hintTerm (e : ι) (α : Fin 2 → Bool) :
      Integrable (fun r : F => (I.weight e * I.payoff e α) *
        if S.alignedHyperplaneRound r (I.scope e 0) = α 0 ∧
            S.alignedHyperplaneRound r (I.scope e 1) = α 1
        then (1 : ℝ) else 0) (stdGaussian F) :=
    (Cslib.Algorithms.Lean.MaxCut.integrable_ite_const (stdGaussian F)
      (S.measurableSet_alignedHyperplaneRound_pair (I.scope e 0) (I.scope e 1) (α 0) (α 1))
      1).const_mul _
  rw [hrep, integral_finsetSum _ fun e _ => integrable_finsetSum _ fun α _ => hintTerm e α]
  unfold sdpVal
  rw [Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [integral_finsetSum _ fun α _ => hintTerm e α]
  simp_rw [integral_const_mul, Finset.mul_sum]
  refine sum_le_sum fun α _ => ?_
  have hw := mul_nonneg (hI.1 e) (hI.2 e α)
  calc Real.goemansWilliamsonDicutConstant * (I.weight e * (S.localDist e α * I.payoff e α))
      = (I.weight e * I.payoff e α) * (Real.goemansWilliamsonDicutConstant * S.localDist e α) := by
        ring
    _ ≤ (I.weight e * I.payoff e α) *
          ∫ r : F, (if S.alignedHyperplaneRound r (I.scope e 0) = α 0 ∧
            S.alignedHyperplaneRound r (I.scope e 1) = α 1 then (1 : ℝ) else 0) ∂stdGaussian F :=
        mul_le_mul_of_nonneg_left
          (S.goemansWilliamsonDicutConstant_mul_localDist_le_integral_aligned e α) hw

/-- Existence of an integral assignment for any nonnegative Boolean `2`-CSP achieving at least
`goemansWilliamsonDicutConstant * S.sdpVal`. -/
theorem exists_goemansWilliamsonDicutConstant_mul_sdpVal_le [Fintype ι] {I : MaxKCSP V Bool ι 2}
    (hI : I.IsNonneg) (S : BasicSDPSolution I F) :
    ∃ σ : V → Bool, Real.goemansWilliamsonDicutConstant * S.sdpVal ≤ I.val σ := by
  obtain ⟨r, hr⟩ := exists_integral_le (S.integrable_val_alignedHyperplaneRound)
  exact ⟨S.alignedHyperplaneRound r, (S.goemansWilliamsonDicutConstant_mul_sdpVal_le hI).trans hr⟩

end BooleanHyperplane

/-! ### : Multi-Dimensional `d`-Gaussian Projection Rounding for General `Max-k-CSP` -/

section MultiDimGaussian

variable {V Q ι F F' : Type*} {k : ℕ} [Fintype Q] [DecidableEq Q]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
  [MeasurableSpace F'] [BorelSpace F']

/-- Product of `d` independent standard Gaussian measures on `F`. -/
@[expose] noncomputable def multiStdGaussian (F : Type*) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (d : ℕ) : Measure (Fin d → F) :=
  Measure.pi (fun _ : Fin d => stdGaussian F)

instance isProbabilityMeasure_multiStdGaussian (d : ℕ) :
    IsProbabilityMeasure (multiStdGaussian F d) := by
  unfold multiStdGaussian
  infer_instance

/-- The `d`-dimensional Gaussian projection of variable `v`'s raw label vectors. -/
@[expose] def gaussianProj {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    {d : ℕ} (g : Fin d → F) (v : V) (a : Q) (j : Fin d) : ℝ :=
  ⟪S.vec v a, g j⟫

/-- The `d`-dimensional Gaussian projection of variable `v`'s centered label vectors. -/
@[expose] def centeredGaussianProj {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    {d : ℕ} (g : Fin d → F) (v : V) (a : Q) (j : Fin d) : ℝ :=
  ⟪S.centeredVec v a, g j⟫

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem sum_centeredGaussianProj {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    {d : ℕ} (g : Fin d → F) (v : V) (j : Fin d) :
    ∑ a : Q, S.centeredGaussianProj g v a j = 0 := by
  simp_rw [centeredGaussianProj, ← sum_inner, S.sum_centeredVec v, inner_zero_left]

private theorem integral_inner_stdGaussian (u : F) :
    ∫ x : F, ⟪u, x⟫ ∂stdGaussian F = 0 := by
  simpa only [innerSL_apply_apply ℝ] using integral_strongDual_stdGaussian (innerSL ℝ u)

private theorem integral_inner_mul_inner_stdGaussian (u v : F) :
    ∫ x : F, ⟪u, x⟫ * ⟪v, x⟫ ∂stdGaussian F = ⟪u, v⟫ := by
  have hcov := covarianceBilin_apply_eq_cov (μ := stdGaussian F) IsGaussian.memLp_two_id u v
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply ℝ] at hcov
  have hmem (w : F) : MemLp (fun x : F => ⟪w, x⟫) 2 (stdGaussian F) := by
    simpa only [Function.comp_def, id_eq, innerSL_apply_apply ℝ] using
      (innerSL ℝ w).comp_memLp' (IsGaussian.memLp_two_id (μ := stdGaussian F))
  change ⟪u, v⟫ = cov[fun x => ⟪u, x⟫, fun x => ⟪v, x⟫; stdGaussian F] at hcov
  rw [covariance_eq_sub (hmem u) (hmem v), integral_inner_stdGaussian, integral_inner_stdGaussian,
    mul_zero, sub_zero] at hcov
  exact hcov.symm

/-- Every coordinate of the multi-dimensional Gaussian projection has mean `0`. -/
theorem integral_centeredGaussianProj {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    {d : ℕ} (v : V) (a : Q) (j : Fin d) :
    ∫ g : Fin d → F, S.centeredGaussianProj g v a j ∂multiStdGaussian F d = 0 := by
  have hmp : MeasurePreserving (Function.eval j) (multiStdGaussian F d) (stdGaussian F) :=
    measurePreserving_eval (fun _ : Fin d => stdGaussian F) j
  rw [← integral_inner_stdGaussian (S.centeredVec v a), ← hmp.map_eq,
    integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
  rfl

/-- **Exact Gram preservation for raw `d`-dimensional Gaussian projections** on the same
Gaussian coordinate `j`. -/
theorem integral_gaussianProj_mul_same {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    {d : ℕ} (v w : V) (a b : Q) (j : Fin d) :
    ∫ g : Fin d → F, S.gaussianProj g v a j * S.gaussianProj g w b j ∂multiStdGaussian F d =
      ⟪S.vec v a, S.vec w b⟫ := by
  have hmp : MeasurePreserving (Function.eval j) (multiStdGaussian F d) (stdGaussian F) :=
    measurePreserving_eval (fun _ : Fin d => stdGaussian F) j
  rw [← integral_inner_mul_inner_stdGaussian (S.vec v a) (S.vec w b), ← hmp.map_eq,
    integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
  rfl

/-- **Exact covariance matching for centered `d`-dimensional Gaussian projections**:
`E[Z_{v,a}^{(j)} Z_{w,b}^{(j)}] = ⟪vec v a, vec w b⟫ - μ_v(a) μ_w(b)`. -/
theorem integral_centeredGaussianProj_mul_same {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    {d : ℕ} (v w : V) (a b : Q) (j : Fin d) :
    ∫ g : Fin d → F,
        S.centeredGaussianProj g v a j * S.centeredGaussianProj g w b j ∂multiStdGaussian F d =
      ⟪S.vec v a, S.vec w b⟫ - S.marginal v a * S.marginal w b := by
  have hmp : MeasurePreserving (Function.eval j) (multiStdGaussian F d) (stdGaussian F) :=
    measurePreserving_eval (fun _ : Fin d => stdGaussian F) j
  rw [← S.inner_centeredVec, ← integral_inner_mul_inner_stdGaussian, ← hmp.map_eq,
    integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)]
  rfl

/-- Distinct Gaussian projection coordinates `j ≠ j'` are uncorrelated (independent with mean
`0`). -/
theorem integral_gaussianProj_mul_ne {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    {d : ℕ} (v w : V) (a b : Q) {j j' : Fin d} (hjj' : j ≠ j') :
    ∫ g : Fin d → F,
        S.gaussianProj g v a j * S.gaussianProj g w b j' ∂multiStdGaussian F d = 0 := by
  have hi : iIndepFun (fun i (g : Fin d → F) => g i) (multiStdGaussian F d) :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hind : IndepFun (fun g : Fin d → F => ⟪S.vec v a, g j⟫)
      (fun g : Fin d → F => ⟪S.vec w b, g j'⟫) (multiStdGaussian F d) :=
    (hi.indepFun hjj').comp (by fun_prop : Measurable fun x : F => ⟪S.vec v a, x⟫)
      (by fun_prop : Measurable fun x : F => ⟪S.vec w b, x⟫)
  have hzero (u : F) (i : Fin d) : ∫ g : Fin d → F, ⟪u, g i⟫ ∂multiStdGaussian F d = 0 := by
    have hmp : MeasurePreserving (Function.eval i) (multiStdGaussian F d) (stdGaussian F) :=
      measurePreserving_eval (fun _ : Fin d => stdGaussian F) i
    rw [← integral_inner_stdGaussian u, ← hmp.map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
  have hmeas (u : F) (i : Fin d) :
      AEStronglyMeasurable (fun g : Fin d → F => ⟪u, g i⟫) (multiStdGaussian F d) :=
    (continuous_const.inner (continuous_apply i)).aestronglyMeasurable
  simp only [gaussianProj]
  rw [hind.integral_fun_mul_eq_mul_integral (hmeas _ _) (hmeas _ _), hzero, zero_mul]

/-- Expected CSP value of a deterministic `d`-dimensional Gaussian rounder
`R : (Q → Fin d → ℝ) → Q`. -/
@[expose] noncomputable def multiGaussianRoundVal [Fintype ι] {I : MaxKCSP V Q ι k}
    (S : BasicSDPSolution I F) {d : ℕ} (R : (Q → Fin d → ℝ) → Q) : ℝ :=
  ∫ g : Fin d → F, I.val (fun v => R (S.gaussianProj g v)) ∂multiStdGaussian F d

/-- **Orthogonal / isometry invariance of multi-dimensional Gaussian rounding**: the expected
rounding value depends only on the Gram geometry of the Basic SDP solution. -/
theorem multiGaussianRoundVal_mapIsometry [Fintype ι] {I : MaxKCSP V Q ι k}
    (S : BasicSDPSolution I F) (U : F ≃ₗᵢ[ℝ] F') {d : ℕ} (R : (Q → Fin d → ℝ) → Q) :
    (S.mapIsometry U).multiGaussianRoundVal R = S.multiGaussianRoundVal R := by
  let e : (Fin d → F) ≃ᵐ (Fin d → F') :=
    MeasurableEquiv.piCongrRight fun _ : Fin d => U.toHomeomorph.toMeasurableEquiv
  have hmp1 : MeasurePreserving U (stdGaussian F) (stdGaussian F') :=
    ⟨U.continuous.measurable, ProbabilityTheory.stdGaussian_map U⟩
  have hmp : MeasurePreserving e (multiStdGaussian F d) (multiStdGaussian F' d) :=
    measurePreserving_pi _ _ (fun _ => hmp1)
  unfold multiGaussianRoundVal
  rw [← hmp.integral_comp' (f := e)]
  congr 1
  ext g
  congr 1
  funext v
  congr 1
  funext a j
  exact U.inner_map_map (S.vec v a) (g j)

/-- Integrability of `I.val (fun v => R (S.gaussianProj g v))` whenever every fiber of `R` is
measurable. -/
theorem integrable_multiGaussianRound [Fintype ι] {I : MaxKCSP V Q ι k}
    (S : BasicSDPSolution I F) {d : ℕ} {R : (Q → Fin d → ℝ) → Q}
    (hR : ∀ a : Q, MeasurableSet {X : Q → Fin d → ℝ | R X = a}) :
    Integrable (fun g : Fin d → F => I.val (fun v => R (S.gaussianProj g v)))
      (multiStdGaussian F d) := by
  have hproj (v : V) : Measurable (fun g : Fin d → F => S.gaussianProj g v) := by
    rw [measurable_pi_iff]
    intro a
    rw [measurable_pi_iff]
    intro j
    exact (continuous_const.inner (continuous_apply j)).measurable
  have hrep :
      (fun g : Fin d → F => I.val (fun v => R (S.gaussianProj g v))) =
        fun g : Fin d → F => ∑ e : ι, ∑ α : Fin k → Q,
          if (fun r : Fin k => R (S.gaussianProj g (I.scope e r))) = α
          then I.weight e * I.payoff e α else 0 := by
    ext g
    unfold MaxKCSP.val
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (fun r : Fin k => R (S.gaussianProj g (I.scope e r)))]
    · simp
    · intro α _ hα
      simp [Ne.symm hα]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hrep]
  refine integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun α _ => ?_
  have hset :
      MeasurableSet {g : Fin d → F | (fun r => R (S.gaussianProj g (I.scope e r))) = α} := by
    have heq : {g : Fin d → F | (fun r => R (S.gaussianProj g (I.scope e r))) = α} =
        ⋂ r : Fin k, (fun g => S.gaussianProj g (I.scope e r)) ⁻¹' {X | R X = α r} := by
      ext g
      simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun r => hR (α r) |>.preimage (hproj (I.scope e r))
  exact Cslib.Algorithms.Lean.MaxCut.integrable_ite_const (multiStdGaussian F d) hset _

/-- **First-moment realization for multi-dimensional Gaussian rounding**: every measurable
`d`-dimensional Gaussian rounder attains its expected value at some concrete Gaussian sample, and
hence is bounded above by the integral optimum. -/
theorem exists_multiGaussianRoundVal_le_val [Fintype ι] {I : MaxKCSP V Q ι k}
    (S : BasicSDPSolution I F) {d : ℕ} {R : (Q → Fin d → ℝ) → Q}
    (hR : ∀ a : Q, MeasurableSet {X : Q → Fin d → ℝ | R X = a}) :
    ∃ g : Fin d → F, S.multiGaussianRoundVal R ≤ I.val (fun v => R (S.gaussianProj g v)) :=
  exists_integral_le (S.integrable_multiGaussianRound hR)

theorem multiGaussianRoundVal_le_opt [Finite V] [Fintype ι] {I : MaxKCSP V Q ι k}
    (S : BasicSDPSolution I F) {d : ℕ} {R : (Q → Fin d → ℝ) → Q}
    (hR : ∀ a : Q, MeasurableSet {X : Q → Fin d → ℝ | R X = a}) :
    S.multiGaussianRoundVal R ≤ I.opt :=
  let ⟨_, hg⟩ := S.exists_multiGaussianRoundVal_le_val hR
  hg.trans (I.val_le_opt _)

/-- Expected fractional CSP value of a soft/simplex `d`-dimensional Gaussian rounder
`R : (Q → Fin d → ℝ) → (Q → ℝ)`. -/
@[expose] noncomputable def multiGaussianSoftRoundVal [Fintype ι] {I : MaxKCSP V Q ι k}
    (S : BasicSDPSolution I F) {d : ℕ} (R : (Q → Fin d → ℝ) → Q → ℝ) : ℝ :=
  ∫ g : Fin d → F, I.fractionalVal (fun v => R (S.gaussianProj g v)) ∂multiStdGaussian F d

/-- **Soft multi-dimensional Gaussian rounding upper bound**: for any injective-scope `Max-k-CSP`
and measurable simplex-valued rounder `R`, the soft Gaussian rounding value is at most `I.opt`. -/
theorem multiGaussianSoftRoundVal_le_opt [Finite V] [Nonempty Q] [Fintype ι]
    {I : MaxKCSP V Q ι k} (hinj : ∀ e, Function.Injective (I.scope e))
    (S : BasicSDPSolution I F) {d : ℕ} {R : (Q → Fin d → ℝ) → Q → ℝ}
    (hprob : ∀ X, IsProbDist (R X))
    (hmeas : ∀ a : Q, Measurable fun X : Q → Fin d → ℝ => R X a) :
    S.multiGaussianSoftRoundVal R ≤ I.opt := by
  have hproj (v : V) : Measurable (fun g : Fin d → F => S.gaussianProj g v) := by
    rw [measurable_pi_iff]
    intro a
    rw [measurable_pi_iff]
    intro j
    exact (continuous_const.inner (continuous_apply j)).measurable
  have hbound (X : Q → Fin d → ℝ) (a : Q) : |R X a| ≤ 1 := by
    rw [abs_of_nonneg ((hprob X).1 a)]
    calc R X a ≤ ∑ b : Q, R X b :=
          Finset.single_le_sum (fun b _ => (hprob X).1 b) (Finset.mem_univ a)
      _ = 1 := (hprob X).2
  have hint : Integrable (fun g : Fin d → F => I.fractionalVal (fun v => R (S.gaussianProj g v)))
      (multiStdGaussian F d) := by
    unfold MaxKCSP.fractionalVal
    refine integrable_finsetSum _ fun e _ => ?_
    refine (integrable_finsetSum _ fun α _ => ?_).const_mul _
    refine Integrable.mul_const ?_ _
    have hprod_meas :
        AEStronglyMeasurable
          (fun g : Fin d → F => ∏ r : Fin k, R (S.gaussianProj g (I.scope e r)) (α r))
          (multiStdGaussian F d) :=
      (Finset.measurable_prod _ fun r _ =>
        (hmeas (α r)).comp (hproj (I.scope e r))).aestronglyMeasurable
    refine Integrable.of_bound hprod_meas 1 (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun r _ => hbound _ _)
  calc S.multiGaussianSoftRoundVal R
      ≤ ∫ _ : Fin d → F, I.opt ∂multiStdGaussian F d :=
        integral_mono hint (integrable_const I.opt) fun g =>
          MaxKCSP.fractionalVal_le_opt hinj fun v => hprob (S.gaussianProj g v)
    _ = I.opt := by simp

/-- Concrete `q`-ary **max-projection Gaussian rounder** on `Fin q` (`[NeZero q]`): selects the
smallest label `a : Fin q` maximizing the first Gaussian coordinate `X a 0`. -/
noncomputable def maxProjRound {q : ℕ} [NeZero q] (X : Fin q → Fin 1 → ℝ) : Fin q :=
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun a : Fin q => X a 0)
  have hne : (Finset.univ.filter fun a : Fin q => X a 0 = M).Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a : Fin q => X a 0)
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.symm⟩⟩
  (Finset.univ.filter fun a : Fin q => X a 0 = M).min' hne

/-- Every fiber of `maxProjRound` is a finite intersection of halfspaces, hence measurable. -/
theorem measurableSet_maxProjRound {q : ℕ} [NeZero q] (a : Fin q) :
    MeasurableSet {X : Fin q → Fin 1 → ℝ | maxProjRound X = a} := by
  have heq :
      {X : Fin q → Fin 1 → ℝ | maxProjRound X = a} =
        (⋂ b : Fin q, {X | X b 0 ≤ X a 0}) ∩
          (⋂ b : Fin q, ⋂ (_ : b < a), {X | X b 0 < X a 0}) := by
    ext X
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun c : Fin q => X c 0)
    have hle_M (c : Fin q) : X c 0 ≤ M :=
      Finset.le_sup' (fun c : Fin q => X c 0) (Finset.mem_univ c)
    have hne : (Finset.univ.filter fun c : Fin q => X c 0 = M).Nonempty := by
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun c : Fin q => X c 0)
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc.symm⟩⟩
    constructor
    · intro h
      have ha_mem : a ∈ Finset.univ.filter (fun c : Fin q => X c 0 = M) := by
        rw [← h]
        exact Finset.min'_mem _ hne
      have ha_eq : X a 0 = M := (Finset.mem_filter.mp ha_mem).2
      refine ⟨fun b => ha_eq ▸ hle_M b, fun b hba => ?_⟩
      refine lt_of_le_of_ne (ha_eq ▸ hle_M b) fun hbeq => ?_
      have hb_mem : b ∈ Finset.univ.filter (fun c : Fin q => X c 0 = M) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbeq.trans ha_eq⟩
      have hmin : a ≤ b := by
        rw [← h]
        exact Finset.min'_le _ b hb_mem
      exact not_lt_of_ge hmin hba
    · rintro ⟨hmax, hstrict⟩
      have ha_eq : X a 0 = M := le_antisymm (hle_M a)
        (Finset.sup'_le Finset.univ_nonempty _ fun b _ => hmax b)
      have ha_mem : a ∈ Finset.univ.filter (fun c : Fin q => X c 0 = M) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_eq⟩
      refine le_antisymm (Finset.min'_le _ a ha_mem) ?_
      refine Finset.le_min' _ _ _ fun b hb => ?_
      by_contra hlt
      have hba : b < a := lt_of_not_ge hlt
      exact (ne_of_lt (hstrict b hba)) ((Finset.mem_filter.mp hb).2.trans ha_eq.symm)
  rw [heq]
  have hmeas (c : Fin q) : Measurable (fun X : Fin q → Fin 1 → ℝ => X c 0) := by fun_prop
  refine (MeasurableSet.iInter fun b => measurableSet_le (hmeas b) (hmeas a)).inter
    (MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hmeas b) (hmeas a))

/-- The `q`-ary max-projection Gaussian rounding value never exceeds the integral optimum. -/
theorem multiGaussianRoundVal_maxProjRound_le_opt [Finite V] [Fintype ι] {q : ℕ} [NeZero q]
    {I : MaxKCSP V (Fin q) ι k} (S : BasicSDPSolution I F) :
    S.multiGaussianRoundVal (maxProjRound (q := q)) ≤ I.opt :=
  S.multiGaussianRoundVal_le_opt measurableSet_maxProjRound

end MultiDimGaussian

end BasicSDPSolution

/-! ### : Explicit Basic SDP Integrality-Gap Witnesses (Boolean & Ternary) -/

/-- The unweighted triangle `K₃` `Max-Cut` instance normalized by `1 / 3`. -/
@[expose] noncomputable def k3MaxCut : MaxKCSP (Fin 3) Bool (Fin 3) 2 :=
  MaxKCSP.maxCut ![(0, 1), (1, 2), (2, 0)] (fun _ => (1 / 3 : ℝ))

/-- Every cut of `K₃` cuts at most `2 / 3` of its edges, and this bound is attained. -/
theorem k3MaxCut_opt : k3MaxCut.opt = 2 / 3 := by
  apply le_antisymm
  · refine MaxKCSP.opt_le_of_forall fun σ => ?_
    rw [k3MaxCut, MaxKCSP.val_maxCut, Cslib.Algorithms.Lean.MaxCut.cutValue]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hnotall : ¬ (σ 0 ≠ σ 1 ∧ σ 1 ≠ σ 2 ∧ σ 2 ≠ σ 0) := by
      rintro ⟨h01, h12, h20⟩
      cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> simp_all
    have hle (p : Prop) [Decidable p] : (if p then (1 / 3 : ℝ) else 0) ≤ 1 / 3 := by
      split_ifs <;> norm_num
    by_cases h01 : σ 0 ≠ σ 1
    · by_cases h12 : σ 1 ≠ σ 2
      · have h20 : ¬ (σ 2 ≠ σ 0) := fun h => hnotall ⟨h01, h12, h⟩
        simp only [h20, ite_false]
        linarith [hle (σ 0 ≠ σ 1), hle (σ 1 ≠ σ 2)]
      · simp only [h12, ite_false]
        linarith [hle (σ 0 ≠ σ 1), hle (σ 2 ≠ σ 0)]
    · simp only [h01, ite_false]
      linarith [hle (σ 1 ≠ σ 2), hle (σ 2 ≠ σ 0)]
  · have hval : k3MaxCut.val ![true, false, false] = 2 / 3 := by
      rw [k3MaxCut, MaxKCSP.val_maxCut, Cslib.Algorithms.Lean.MaxCut.cutValue]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      norm_num
    exact hval ▸ k3MaxCut.val_le_opt ![true, false, false]

private noncomputable def k3UnitVec : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-(1 / 2 : ℝ), Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)]

private theorem norm_k3UnitVec (v : Fin 3) : ‖k3UnitVec v‖ = 1 := by
  have hsq : ‖k3UnitVec v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    fin_cases v <;>
      simp only [k3UnitVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring_nf <;>
      simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] <;>
      norm_num
  nlinarith [norm_nonneg (k3UnitVec v)]

private theorem inner_k3UnitVec_ne {u v : Fin 3} (huv : u ≠ v) :
    ⟪k3UnitVec u, k3UnitVec v⟫ = -(1 / 2 : ℝ) := by
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · simp only [k3UnitVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
      star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [k3UnitVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
      star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [k3UnitVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
      star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · exact absurd rfl huv
  · simp only [k3UnitVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
      star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · simp only [k3UnitVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
      star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [k3UnitVec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
      star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  · exact absurd rfl huv

/-- Explicit Basic SDP solution on `K₃` achieving SDP value `3 / 4`. -/
noncomputable def k3SDPSolution :
    BasicSDPSolution k3MaxCut (WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  BasicSDPSolution.ofMaxCutVectors ![(0, 1), (1, 2), (2, 0)] (fun _ => (1 / 3 : ℝ)) norm_k3UnitVec

/-- **Explicit Boolean Basic SDP integrality gap (`K₃` `Max-Cut`)**: the Basic SDP achieves
`3 / 4`, strictly above the integral optimum `2 / 3`, while Gaussian hyperplane rounding recovers
exactly `2 / 3`. -/
theorem k3MaxCut_integrality_gap :
    k3MaxCut.opt = 2 / 3 ∧
      k3SDPSolution.sdpVal = 3 / 4 ∧
      (∫ r, k3MaxCut.val (k3SDPSolution.hyperplaneRound r) ∂stdGaussian _) = 2 / 3 ∧
      k3MaxCut.opt < k3SDPSolution.sdpVal := by
  have hsdp : k3SDPSolution.sdpVal = 3 / 4 := by
    change (BasicSDPSolution.ofMaxCutVectors ![(0, 1), (1, 2), (2, 0)]
      (fun _ => (1 / 3 : ℝ)) norm_k3UnitVec).sdpVal = 3 / 4
    rw [BasicSDPSolution.sdpVal_ofMaxCutVectors]
    unfold Cslib.Algorithms.Lean.MaxCut.sdpValue
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      inner_k3UnitVec_ne (by decide : (0 : Fin 3) ≠ 1),
      inner_k3UnitVec_ne (by decide : (1 : Fin 3) ≠ 2),
      inner_k3UnitVec_ne (by decide : (2 : Fin 3) ≠ 0)]
    norm_num
  have hround :
      (∫ r, k3MaxCut.val (k3SDPSolution.hyperplaneRound r) ∂stdGaussian _) = 2 / 3 := by
    have hEq := BasicSDPSolution.integral_val_maxCut_hyperplaneRound
      ![(0, 1), (1, 2), (2, 0)] (fun _ => (1 / 3 : ℝ)) k3SDPSolution
    have hvec (v : Fin 3) : k3SDPSolution.signedVec v = WithLp.toLp 2 (k3UnitVec v, 0) := by
      unfold k3SDPSolution BasicSDPSolution.signedVec BasicSDPSolution.ofMaxCutVectors
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · simp only [WithLp.ofLp_sub, Prod.fst_sub, boolSign_true, boolSign_false]
        module
      · simp only [WithLp.ofLp_sub, Prod.snd_sub, sub_self]
    have hinner {u v : Fin 3} (huv : u ≠ v) :
        ⟪k3SDPSolution.signedVec u, k3SDPSolution.signedVec v⟫ = -(1 / 2 : ℝ) := by
      rw [hvec, hvec, WithLp.prod_inner_apply]
      simpa using inner_k3UnitVec_ne huv
    have harccos : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
      rw [Real.arccos_neg, ← Real.cos_pi_div_three,
        Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
      ring
    refine hEq.trans ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h01 : ⟪k3SDPSolution.signedVec 0, k3SDPSolution.signedVec 1⟫ = -(1 / 2 : ℝ) :=
      hinner (by decide)
    have h12 : ⟪k3SDPSolution.signedVec 1, k3SDPSolution.signedVec 2⟫ = -(1 / 2 : ℝ) :=
      hinner (by decide)
    have h20 : ⟪k3SDPSolution.signedVec 2, k3SDPSolution.signedVec 0⟫ = -(1 / 2 : ℝ) :=
      hinner (by decide)
    erw [h01, h12, h20]
    rw [harccos]
    field_simp [Real.pi_ne_zero]
    ring
  exact ⟨k3MaxCut_opt, hsdp, hround, by linarith [k3MaxCut_opt]⟩

/-- The complete graph `K₄` `Max-3-Cut` instance over ternary alphabet `Fin 3`, normalized by
`1 / 6`. -/
@[expose] noncomputable def k4Max3Cut : MaxKCSP (Fin 4) (Fin 3) (Fin 6) 2 :=
  MaxKCSP.maxQCut ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (fun _ => (1 / 6 : ℝ))

/-- Every `3`-coloring of `K₄` cuts at most `5 / 6` of its edges (pigeonhole), and this is
attained. -/
theorem k4Max3Cut_opt : k4Max3Cut.opt = 5 / 6 := by
  apply le_antisymm
  · refine MaxKCSP.opt_le_of_forall fun σ => ?_
    rw [k4Max3Cut, MaxKCSP.val_maxQCut]
    simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    have hnotall :
        ¬ (σ 0 ≠ σ 1 ∧ σ 0 ≠ σ 2 ∧ σ 0 ≠ σ 3 ∧ σ 1 ≠ σ 2 ∧ σ 1 ≠ σ 3 ∧ σ 2 ≠ σ 3) := by
      rintro ⟨h01, h02, h03, h12, h13, h23⟩
      have hv0 := (σ 0).isLt
      have hv1 := (σ 1).isLt
      have hv2 := (σ 2).isLt
      have hv3 := (σ 3).isLt
      have e01 : (σ 0).val ≠ (σ 1).val := Fin.val_ne_of_ne h01
      have e02 : (σ 0).val ≠ (σ 2).val := Fin.val_ne_of_ne h02
      have e03 : (σ 0).val ≠ (σ 3).val := Fin.val_ne_of_ne h03
      have e12 : (σ 1).val ≠ (σ 2).val := Fin.val_ne_of_ne h12
      have e13 : (σ 1).val ≠ (σ 3).val := Fin.val_ne_of_ne h13
      have e23 : (σ 2).val ≠ (σ 3).val := Fin.val_ne_of_ne h23
      omega
    have hle (p : Prop) [Decidable p] : (if p then (1 / 6 : ℝ) else 0) ≤ 1 / 6 := by
      split_ifs <;> norm_num
    by_cases h01 : σ 0 ≠ σ 1
    · by_cases h02 : σ 0 ≠ σ 2
      · by_cases h03 : σ 0 ≠ σ 3
        · by_cases h12 : σ 1 ≠ σ 2
          · by_cases h13 : σ 1 ≠ σ 3
            · have h23 : ¬ (σ 2 ≠ σ 3) := fun h => hnotall ⟨h01, h02, h03, h12, h13, h⟩
              simp only [h23, ite_false]
              linarith [hle (σ 0 ≠ σ 1), hle (σ 0 ≠ σ 2), hle (σ 0 ≠ σ 3), hle (σ 1 ≠ σ 2),
                hle (σ 1 ≠ σ 3)]
            · simp only [h13, ite_false]
              linarith [hle (σ 0 ≠ σ 1), hle (σ 0 ≠ σ 2), hle (σ 0 ≠ σ 3), hle (σ 1 ≠ σ 2),
                hle (σ 2 ≠ σ 3)]
          · simp only [h12, ite_false]
            linarith [hle (σ 0 ≠ σ 1), hle (σ 0 ≠ σ 2), hle (σ 0 ≠ σ 3), hle (σ 1 ≠ σ 3),
              hle (σ 2 ≠ σ 3)]
        · simp only [h03, ite_false]
          linarith [hle (σ 0 ≠ σ 1), hle (σ 0 ≠ σ 2), hle (σ 1 ≠ σ 2), hle (σ 1 ≠ σ 3),
            hle (σ 2 ≠ σ 3)]
      · simp only [h02, ite_false]
        linarith [hle (σ 0 ≠ σ 1), hle (σ 0 ≠ σ 3), hle (σ 1 ≠ σ 2), hle (σ 1 ≠ σ 3),
          hle (σ 2 ≠ σ 3)]
    · simp only [h01, ite_false]
      linarith [hle (σ 0 ≠ σ 2), hle (σ 0 ≠ σ 3), hle (σ 1 ≠ σ 2), hle (σ 1 ≠ σ 3),
        hle (σ 2 ≠ σ 3)]
  · have hval : k4Max3Cut.val ![0, 1, 2, 0] = 5 / 6 := by
      rw [k4Max3Cut, MaxKCSP.val_maxQCut]
      simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      norm_num
    exact hval ▸ k4Max3Cut.val_le_opt ![0, 1, 2, 0]

private def k4SimplexSign : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

private noncomputable def q3Centered (a j : Fin 3) : ℝ :=
  (if a = j then (1 : ℝ) else 0) - 1 / 3

private noncomputable def k4Vec (v : Fin 4) (a : Fin 3) :
    EuclideanSpace ℝ (Unit ⊕ (Fin 3 × Fin 3)) :=
  WithLp.toLp 2 fun idx =>
    match idx with
    | Sum.inl () => 1 / 3
    | Sum.inr (i, j) => (1 / 3 : ℝ) * k4SimplexSign v i * q3Centered a j

private theorem inner_k4Vec (v w : Fin 4) (a b : Fin 3) :
    ⟪k4Vec v a, k4Vec w b⟫ =
      if v = w then (if a = b then 1 / 3 else 0)
      else (if a = b then 1 / 27 else 4 / 27) := by
  rw [k4Vec, k4Vec, EuclideanSpace.inner_toLp_toLp, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_prod_type]
  simp only [Pi.star_apply, star_trivial]
  have hfactor :
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((1 / 3 : ℝ) * k4SimplexSign w i * q3Centered b j) *
          ((1 / 3 : ℝ) * k4SimplexSign v i * q3Centered a j)) =
        (1 / 9 : ℝ) * (∑ i : Fin 3, k4SimplexSign v i * k4SimplexSign w i) *
          (∑ j : Fin 3, q3Centered a j * q3Centered b j) := by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hfactor]
  have hvw : ∑ i : Fin 3, k4SimplexSign v i * k4SimplexSign w i = if v = w then 3 else -1 := by
    fin_cases v <;> fin_cases w <;>
      simp only [k4SimplexSign, Fin.sum_univ_three, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;> norm_num
  have hab : ∑ j : Fin 3, q3Centered a j * q3Centered b j = if a = b then 2 / 3 else -(1 / 3) := by
    fin_cases a <;> fin_cases b <;>
      simp only [q3Centered, Fin.sum_univ_three, Fin.isValue] <;>
      norm_num
  rw [hvw, hab]
  split_ifs <;> norm_num

/-- Explicit pure-rational Basic SDP solution for ternary `K₄` `Max-3-Cut` achieving value
`8 / 9`. -/
noncomputable def k4SDPSolution :
    BasicSDPSolution k4Max3Cut (EuclideanSpace ℝ (Unit ⊕ (Fin 3 × Fin 3))) where
  base := WithLp.toLp 2 fun idx => match idx with | Sum.inl () => 1 | Sum.inr _ => 0
  vec := k4Vec
  localDist _ α := if α 0 = α 1 then 1 / 27 else 4 / 27
  norm_base := by
    have hsq : ‖WithLp.toLp 2 (fun idx : Unit ⊕ (Fin 3 × Fin 3) =>
        match idx with | Sum.inl () => (1 : ℝ) | Sum.inr _ => 0)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, dotProduct,
        Fintype.sum_sum_type, Fintype.sum_unique]
      norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun idx : Unit ⊕ (Fin 3 × Fin 3) =>
        match idx with | Sum.inl () => (1 : ℝ) | Sum.inr _ => 0))]
  sum_vec v := by
    ext idx
    simp only [WithLp.ofLp_sum, Finset.sum_apply, k4Vec]
    cases idx with
    | inl u =>
      cases u
      simp only [Fin.sum_univ_three]
      norm_num
    | inr p =>
      rcases p with ⟨i, j⟩
      simp only [Fin.sum_univ_three]
      fin_cases j <;> simp [q3Centered] <;> ring
  inner_vec_eq_zero v {a b} hab := by
    rw [inner_k4Vec]
    simp [hab]
  localDist_nonneg _ α := by split_ifs <;> norm_num
  sum_localDist _ := by
    have hsum :
        (∑ α : Fin 2 → Fin 3, if α 0 = α 1 then (1 / 27 : ℝ) else 4 / 27) =
          ∑ a : Fin 3, ∑ b : Fin 3, if a = b then (1 / 27 : ℝ) else 4 / 27 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (finTwoEquiv (Fin 3)) _ _ fun α => by rfl
    rw [hsum]
    simp [Fin.sum_univ_three]
    norm_num
  moment_consistency e r s a b := by
    have hne : k4Max3Cut.scope e 0 ≠ k4Max3Cut.scope e 1 := by
      fin_cases e <;> decide
    have hsum :
        (∑ α : Fin 2 → Fin 3 with α r = a ∧ α s = b, if α 0 = α 1 then (1 / 27 : ℝ) else 4 / 27) =
          ∑ p : Fin 3 × Fin 3,
            if (if r = 0 then p.1 else p.2) = a ∧ (if s = 0 then p.1 else p.2) = b then
              (if p.1 = p.2 then (1 / 27 : ℝ) else 4 / 27)
            else 0 := by
      rw [Finset.sum_filter]
      refine Fintype.sum_equiv (finTwoEquiv (Fin 3)) _ _ fun α => ?_
      fin_cases r <;> fin_cases s <;> rfl
    rw [hsum, Fintype.sum_prod_type, inner_k4Vec]
    fin_cases r <;> fin_cases s
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> norm_num
    · simp only [Fin.zero_eta, Fin.mk_one, hne, ↓reduceIte, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> norm_num
    · simp only [Fin.zero_eta, Fin.mk_one, hne.symm, ↓reduceIte, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> norm_num
    · simp only [Fin.mk_one, ↓reduceIte, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> norm_num

/-- **Explicit ternary (`q = 3`) Basic SDP integrality gap (`K₄` `Max-3-Cut`)**: the Basic SDP
attains `8 / 9`, strictly exceeding the integral optimum `5 / 6`. -/
theorem k4Max3Cut_integrality_gap :
    k4Max3Cut.opt = 5 / 6 ∧
      k4SDPSolution.sdpVal = 8 / 9 ∧
      k4Max3Cut.opt < k4SDPSolution.sdpVal := by
  have hsdp : k4SDPSolution.sdpVal = 8 / 9 := by
    unfold BasicSDPSolution.sdpVal k4SDPSolution k4Max3Cut MaxKCSP.maxQCut MaxKCSP.ofPredicate
    have hinner :
        (∑ α : Fin 2 → Fin 3,
          (if α 0 = α 1 then (1 / 27 : ℝ) else 4 / 27) * (if decide (α 0 ≠ α 1) then 1 else 0)) =
          8 / 9 := by
      have hprod :
          (∑ α : Fin 2 → Fin 3,
            (if α 0 = α 1 then (1 / 27 : ℝ) else 4 / 27) * (if decide (α 0 ≠ α 1) then 1 else 0)) =
            ∑ a : Fin 3, ∑ b : Fin 3,
              (if a = b then (1 / 27 : ℝ) else 4 / 27) * (if decide (a ≠ b) then 1 else 0) := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv (finTwoEquiv (Fin 3)) _ _ fun α => by rfl
      rw [hprod]
      simp [Fin.sum_univ_three]
      norm_num
    simp only [hinner, Fin.sum_univ_six]
    norm_num
  exact ⟨k4Max3Cut_opt, hsdp, by linarith [k4Max3Cut_opt]⟩

/-! ### : Canonical Basic-SDP Dictator Test & Coordinate-Permutation Symmetry -/

/-- Bernoulli's lower bound `1 - k * η ≤ (1 - η) ^ k` for `η ∈ [0, 1]`. -/
private theorem one_sub_mul_le_one_sub_pow {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * η ≤ (1 - η) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hnn : 0 ≤ 1 - η := sub_nonneg.mpr h1
    have hmul : (1 - (n : ℝ) * η) * (1 - η) ≤ (1 - η) ^ n * (1 - η) :=
      mul_le_mul_of_nonneg_right ih hnn
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg h0 h0)]

/-- Product-distribution coordinate marginalization: for any probability distribution `ν` on `α`,
summing `(∏ t : Fin R, ν (y t)) * φ (y t₀)` over `y : Fin R → α` equals `∑ a : α, ν a * φ a`. -/
private theorem sum_prod_mul_eval_eq {α : Type*} [Fintype α] {R : ℕ}
    {ν : α → ℝ} (hν : ∑ a : α, ν a = 1) (φ : α → ℝ) (t₀ : Fin R) :
    ∑ y : Fin R → α, (∏ t : Fin R, ν (y t)) * φ (y t₀) = ∑ a : α, ν a * φ a := by
  let e : (Fin R → α) ≃ α × ({t : Fin R // t ≠ t₀} → α) :=
    Equiv.piSplitAt t₀ (fun _ : Fin R => α)
  rw [Fintype.sum_equiv e _
    (fun p : α × ({t : Fin R // t ≠ t₀} → α) =>
      (ν p.1 * φ p.1) * ∏ t : {t : Fin R // t ≠ t₀}, ν (p.2 t))]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← Finset.mul_sum, ← Fintype.prod_sum]
    simp [hν]
  · intro y
    have hprod :
        ∏ t : Fin R, ν (y t) = ν (y t₀) * ∏ t : {t : Fin R // t ≠ t₀}, ν (y t.1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun t => ν (y t)) (Finset.mem_univ t₀)]
      congr 1
      refine (Finset.prod_subtype (Finset.univ.erase t₀)
        (p := fun t : Fin R => t ≠ t₀)
        (fun t => by simp only [Finset.mem_erase, Finset.mem_univ, and_true])
        (fun t => ν (y t)))
    rw [hprod]
    simp only [e, Equiv.piSplitAt_apply]
    ring

namespace BasicSDPSolution

section DictatorTest

variable {V Q ι F : Type*} {k : ℕ} [Fintype Q] [DecidableEq Q]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Marginal-preserving `η`-noisy local distribution induced by a Basic SDP solution `S` at
constraint `e`. Each slot independently keeps its value from `S.localDist e` with probability
`1 - η` and resamples from `S.marginal (I.scope e r)` with probability `η`. -/
@[expose] def noisyLocalDist {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (e : ι) (η : ℝ) (β : Fin k → Q) : ℝ :=
  ∑ α : Fin k → Q, S.localDist e α *
    ∏ r : Fin k, ((1 - η) * (if β r = α r then (1 : ℝ) else 0) +
      η * S.marginal (I.scope e r) (β r))

/-- At zero noise (`η = 0`), `noisyLocalDist` reduces identically to `S.localDist`. -/
@[simp]
theorem noisyLocalDist_zero {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (e : ι) (β : Fin k → Q) : S.noisyLocalDist e 0 β = S.localDist e β := by
  unfold noisyLocalDist
  rw [Finset.sum_eq_single β]
  · simp
  · intro α _ hα
    have ⟨r, hr⟩ : ∃ r : Fin k, β r ≠ α r := by
      by_contra hall
      push Not at hall
      exact hα (funext fun r => (hall r).symm)
    have hzero :
        ∏ s : Fin k, ((1 - (0 : ℝ)) * (if β s = α s then (1 : ℝ) else 0) +
          0 * S.marginal (I.scope e s) (β s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    rw [hzero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ β) h

/-- For `η ∈ [0, 1]`, `noisyLocalDist e η` is a valid probability distribution on `Fin k → Q`. -/
theorem isProbDist_noisyLocalDist {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (e : ι) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : IsProbDist (S.noisyLocalDist e η) := by
  refine ⟨fun β => sum_nonneg fun α _ => mul_nonneg (S.localDist_nonneg e α)
    (prod_nonneg fun r _ => add_nonneg
      (mul_nonneg (sub_nonneg.mpr hη1) (by split_ifs <;> norm_num))
      (mul_nonneg hη0 ((S.isProbDist_marginal _).1 _))), ?_⟩
  unfold noisyLocalDist
  rw [sum_comm]
  have hinner (α : Fin k → Q) :
      ∑ β : Fin k → Q, S.localDist e α *
        ∏ r : Fin k, ((1 - η) * (if β r = α r then (1 : ℝ) else 0) +
          η * S.marginal (I.scope e r) (β r)) = S.localDist e α := by
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (r : Fin k) (b : Q) =>
      (1 - η) * (if b = α r then (1 : ℝ) else 0) + η * S.marginal (I.scope e r) b)]
    have hone (r : Fin k) :
        ∑ b : Q, ((1 - η) * (if b = α r then (1 : ℝ) else 0) +
          η * S.marginal (I.scope e r) b) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_ite_eq' Finset.univ (α r) (fun _ => (1 : ℝ))]
      simp only [Finset.mem_univ, ite_true, (S.isProbDist_marginal (I.scope e r)).2]
      ring
    simp_rw [hone]
    simp
  simp_rw [hinner]
  exact S.sum_localDist e

/-- Noise preserves all `1`-variable marginals of `S.localDist e`. -/
theorem noisyLocalDist_marginal {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (e : ι) (r₀ : Fin k) (a : Q) (η : ℝ) :
    ∑ β : Fin k → Q with β r₀ = a, S.noisyLocalDist e η β = S.marginal (I.scope e r₀) a := by
  unfold noisyLocalDist
  rw [Finset.sum_comm]
  have hinner (α : Fin k → Q) :
      ∑ β : Fin k → Q with β r₀ = a,
        S.localDist e α *
          ∏ r : Fin k, ((1 - η) * (if β r = α r then (1 : ℝ) else 0) +
            η * S.marginal (I.scope e r) (β r)) =
        S.localDist e α *
          ((1 - η) * (if a = α r₀ then (1 : ℝ) else 0) +
            η * S.marginal (I.scope e r₀) a) := by
    rw [← Finset.mul_sum]
    congr 1
    let s : Finset (Fin k → Q) := Finset.univ.filter fun β : Fin k → Q => β r₀ = a
    let eSplit : {β : Fin k → Q // β ∈ s} ≃ ({r : Fin k // r ≠ r₀} → Q) :=
      { toFun := fun β r => β.1 r.1
        invFun := fun τ =>
          ⟨fun r => if hr : r = r₀ then a else τ ⟨r, hr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        left_inv := fun ⟨β, hβ⟩ => by
          have hβ' : β r₀ = a := (Finset.mem_filter.mp hβ).2
          apply Subtype.ext
          funext r
          by_cases hr : r = r₀
          · subst hr; simp [hβ']
          · simp [hr]
        right_inv := fun τ => by
          funext ⟨r, hr⟩
          simp [hr] }
    rw [← Finset.sum_coe_sort s, Fintype.sum_equiv eSplit _
      (fun τ : {r : Fin k // r ≠ r₀} → Q =>
        ((1 - η) * (if a = α r₀ then (1 : ℝ) else 0) + η * S.marginal (I.scope e r₀) a) *
          ∏ r : {r : Fin k // r ≠ r₀},
            ((1 - η) * (if τ r = α r.1 then (1 : ℝ) else 0) +
              η * S.marginal (I.scope e r.1) (τ r)))]
    · rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (r : {r : Fin k // r ≠ r₀}) (b : Q) =>
        (1 - η) * (if b = α r.1 then (1 : ℝ) else 0) + η * S.marginal (I.scope e r.1) b)]
      have hone (r : {r : Fin k // r ≠ r₀}) :
          ∑ b : Q, ((1 - η) * (if b = α r.1 then (1 : ℝ) else 0) +
            η * S.marginal (I.scope e r.1) b) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_ite_eq' Finset.univ (α r.1) (fun _ => (1 : ℝ))]
        simp only [Finset.mem_univ, ite_true, (S.isProbDist_marginal (I.scope e r.1)).2]
        ring
      simp_rw [hone]
      simp
    · intro ⟨β, hβ⟩
      have hβ' : β r₀ = a := (Finset.mem_filter.mp hβ).2
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      simp only [hβ']
      congr 1
      exact Finset.prod_subtype (Finset.univ.erase r₀)
        (p := fun r : Fin k => r ≠ r₀)
        (fun r => by simp only [Finset.mem_erase, Finset.mem_univ, and_true]) _
  simp_rw [hinner]
  have hexpand :
      ∑ α : Fin k → Q, S.localDist e α *
        ((1 - η) * (if a = α r₀ then (1 : ℝ) else 0) + η * S.marginal (I.scope e r₀) a) =
      (1 - η) * (∑ α : Fin k → Q with α r₀ = a, S.localDist e α) +
        η * (∑ α : Fin k → Q, S.localDist e α) * S.marginal (I.scope e r₀) a := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun α _ => ?_
    by_cases h : α r₀ = a
    · simp [h]; ring
    · simp [h, Ne.symm h]; ring
  rw [hexpand, S.first_moment_consistency e r₀ a, S.sum_localDist e]
  ring

/-- Pointwise lower bound `(1 - η) ^ k * S.localDist e β ≤ S.noisyLocalDist e η β`. -/
theorem pow_mul_localDist_le_noisyLocalDist {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (e : ι) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (β : Fin k → Q) :
    (1 - η) ^ k * S.localDist e β ≤ S.noisyLocalDist e η β := by
  unfold noisyLocalDist
  have hsingle := Finset.single_le_sum
    (f := fun α : Fin k → Q => S.localDist e α *
      ∏ r : Fin k, ((1 - η) * (if β r = α r then (1 : ℝ) else 0) +
        η * S.marginal (I.scope e r) (β r)))
    (fun α _ => mul_nonneg (S.localDist_nonneg e α) (prod_nonneg fun r _ =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr hη1) (by split_ifs <;> norm_num))
        (mul_nonneg hη0 ((S.isProbDist_marginal _).1 _))))
    (Finset.mem_univ β)
  refine le_trans ?_ hsingle
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (S.localDist_nonneg e β)
  have hpow : (1 - η) ^ k = ∏ _ : Fin k, (1 - η) := by simp
  rw [hpow]
  refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hη1) fun r _ => ?_
  simp only [ite_true, mul_one]
  linarith [mul_nonneg hη0 ((S.isProbDist_marginal (I.scope e r)).1 (β r))]

/-- **Canonical Basic-SDP Dictator Test** on block length `R` with noise rate `η`:
a weighted `Max-k-CSP` over variables `Fin R → Q` whose constraint `(e, x)` applies `I.payoff e`
to `(f (x 0), …, f (x (k - 1)))` with weight
`I.weight e * ∏ t : Fin R, noisyLocalDist e η (x · t)`. -/
@[expose] def dictatorTest {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (η : ℝ) (R : ℕ) : MaxKCSP (Fin R → Q) Q (ι × (Fin k → Fin R → Q)) k where
  scope p r := p.2 r
  payoff p α := I.payoff p.1 α
  weight p := I.weight p.1 * ∏ t : Fin R, S.noisyLocalDist p.1 η (fun r => p.2 r t)

/-- If `I` is normalized and `η ∈ [0, 1]`, the induced Basic-SDP dictator test is normalized. -/
theorem isNormalized_dictatorTest [Fintype ι] {I : MaxKCSP V Q ι k} (hI : I.IsNormalized)
    (S : BasicSDPSolution I F) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (R : ℕ) :
    (S.dictatorTest η R).IsNormalized := by
  refine ⟨⟨fun p => mul_nonneg (hI.1.1 p.1)
    (prod_nonneg fun t _ => (S.isProbDist_noisyLocalDist p.1 hη0 hη1).1 _), ?_⟩,
    fun p α => hI.2 p.1 α⟩
  change ∑ p : ι × (Fin k → Fin R → Q),
    I.weight p.1 * ∏ t : Fin R, S.noisyLocalDist p.1 η (fun r => p.2 r t) = 1
  rw [Fintype.sum_prod_type]
  have hinner (e : ι) :
      ∑ x : Fin k → Fin R → Q,
        I.weight e * ∏ t : Fin R, S.noisyLocalDist e η (fun r => x r t) = I.weight e := by
    rw [← Finset.mul_sum]
    have hprod :
        ∑ x : Fin k → Fin R → Q, ∏ t : Fin R, S.noisyLocalDist e η (fun r => x r t) = 1 := by
      rw [Fintype.sum_equiv (Equiv.piComm fun _ _ => Q) _
        (fun y : Fin R → Fin k → Q => ∏ t : Fin R, S.noisyLocalDist e η (y t))]
      · rw [← Fintype.prod_sum]
        simp [(S.isProbDist_noisyLocalDist e hη0 hη1).2]
      · intro x; rfl
    rw [hprod, mul_one]
  simp_rw [hinner]
  exact hI.1.2

/-- Exact closed form for the dictator acceptance value of `S.dictatorTest η R`. -/
theorem val_dictatorTest_dictator [Fintype ι] {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (R : ℕ) (t₀ : Fin R) :
    (S.dictatorTest η R).val (fun z => z t₀) =
      ∑ e : ι, I.weight e * ∑ α : Fin k → Q, S.noisyLocalDist e η α * I.payoff e α := by
  unfold MaxKCSP.val dictatorTest
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  have hrearr :
      ∑ x : Fin k → Fin R → Q,
        (I.weight e * ∏ t : Fin R, S.noisyLocalDist e η (fun r => x r t)) *
          I.payoff e (fun r => x r t₀) =
        I.weight e * ∑ x : Fin k → Fin R → Q,
          (∏ t : Fin R, S.noisyLocalDist e η (fun r => x r t)) * I.payoff e (fun r => x r t₀) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [hrearr]
  congr 1
  rw [Fintype.sum_equiv (Equiv.piComm fun _ _ => Q) _
    (fun y : Fin R → Fin k → Q => (∏ t : Fin R, S.noisyLocalDist e η (y t)) * I.payoff e (y t₀))]
  · exact sum_prod_mul_eval_eq (S.isProbDist_noisyLocalDist e hη0 hη1).2 (I.payoff e) t₀
  · intro x; rfl

/-- **Exact zero-noise dictator completeness**: every dictator `z ↦ z t₀` achieves value
identically equal to `S.sdpVal` on `S.dictatorTest 0 R`. -/
theorem val_dictatorTest_zero_dictator [Fintype ι] {I : MaxKCSP V Q ι k}
    (S : BasicSDPSolution I F) (R : ℕ) (t₀ : Fin R) :
    (S.dictatorTest 0 R).val (fun z => z t₀) = S.sdpVal := by
  rw [S.val_dictatorTest_dictator le_rfl zero_le_one R t₀]
  unfold sdpVal
  refine sum_congr rfl fun e _ => ?_
  simp only [noisyLocalDist_zero]

/-- **Noisy dictator completeness**: on a nonnegative CSP with noise `η ∈ [0, 1]`, every
dictator achieves at least `(1 - η) ^ k * S.sdpVal`. -/
theorem pow_mul_sdpVal_le_val_dictatorTest_dictator [Fintype ι] {I : MaxKCSP V Q ι k}
    (hI : I.IsNonneg) (S : BasicSDPSolution I F) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (R : ℕ) (t₀ : Fin R) :
    (1 - η) ^ k * S.sdpVal ≤ (S.dictatorTest η R).val (fun z => z t₀) := by
  rw [S.val_dictatorTest_dictator hη0 hη1 R t₀]
  unfold sdpVal
  rw [Finset.mul_sum]
  refine sum_le_sum fun e _ => ?_
  have hl :
      (1 - η) ^ k * (I.weight e * ∑ α : Fin k → Q, S.localDist e α * I.payoff e α) =
        I.weight e * ∑ α : Fin k → Q, ((1 - η) ^ k * S.localDist e α) * I.payoff e α := by
    rw [← mul_assoc, mul_comm ((1 - η) ^ k) (I.weight e), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    exact sum_congr rfl fun α _ => by ring
  rw [hl]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun α _ => mul_le_mul_of_nonneg_right
      (S.pow_mul_localDist_le_noisyLocalDist e hη0 hη1 α) (hI.2 e α))
    (hI.1 e)

/-- **Additive noisy dictator completeness**: on a normalized CSP with `η ∈ [0, 1]`, every
dictator achieves at least `S.sdpVal - k * η`. -/
theorem le_val_dictatorTest_dictator [Fintype ι] {I : MaxKCSP V Q ι k} (hI : I.IsNormalized)
    (S : BasicSDPSolution I F) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (R : ℕ) (t₀ : Fin R) :
    S.sdpVal - (k : ℝ) * η ≤ (S.dictatorTest η R).val (fun z => z t₀) := by
  have hmem := S.sdpVal_mem_Icc hI
  have hbern := one_sub_mul_le_one_sub_pow hη0 hη1 k
  have hstep : S.sdpVal - (k : ℝ) * η ≤ (1 - η) ^ k * S.sdpVal := by
    have hkη : 0 ≤ (k : ℝ) * η := mul_nonneg (Nat.cast_nonneg k) hη0
    nlinarith [hmem.1, hmem.2, hbern, hkη]
  exact hstep.trans (S.pow_mul_sdpVal_le_val_dictatorTest_dictator hI.isNonneg hη0 hη1 R t₀)

/-- **Coordinate-permutation symmetry of `dictatorTest`**: permuting the `R` input coordinates of
any function leaves its acceptance value unchanged. -/
theorem val_dictatorTest_permute [Fintype ι] {I : MaxKCSP V Q ι k} (S : BasicSDPSolution I F)
    (η : ℝ) (R : ℕ) (perm : Equiv.Perm (Fin R)) (f : (Fin R → Q) → Q) :
    (S.dictatorTest η R).val (fun z => f fun j => z (perm.symm j)) =
      (S.dictatorTest η R).val f := by
  dsimp only [MaxKCSP.val, dictatorTest]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  let permTuple : (Fin k → Fin R → Q) ≃ (Fin k → Fin R → Q) :=
    Equiv.piCongrRight fun _ => Equiv.arrowCongr perm (Equiv.refl Q)
  refine Fintype.sum_equiv permTuple _ _ fun x => ?_
  have hprod :
      ∏ t : Fin R, S.noisyLocalDist e η (fun r => x r t) =
        ∏ t : Fin R, S.noisyLocalDist e η (fun r => permTuple x r t) := by
    refine (Fintype.prod_equiv perm _ _ fun t => ?_)
    congr 1
    funext r
    simp [permTuple, Equiv.arrowCongr]
  rw [hprod]
  rfl

end DictatorTest

end BasicSDPSolution

/-! ### : Unique Games Reductions, Completeness, and Stable-Influence Soundness Decoding -/

/-- A **bipartite Unique Game** with left vertices `U`, right vertices `W`, edges `E`, and label
set `L`. Each edge `e : E` joins `left e` to `right e` with a bijection `perm e : Equiv.Perm L`. -/
@[ext]
structure BipartiteUniqueGame (U W E L : Type*) where
  /-- The left endpoint of an edge. -/
  left : E → U
  /-- The right endpoint of an edge. -/
  right : E → W
  /-- The bijective constraint mapping the left label to the right label. -/
  perm : E → Equiv.Perm L

namespace BipartiteUniqueGame

variable {U W E L : Type*}

/-- The set of edges incident to a left vertex `u`. -/
@[expose] def leftInc [Fintype E] [DecidableEq U] (G : BipartiteUniqueGame U W E L) (u : U) :
    Finset E :=
  Finset.univ.filter fun e => G.left e = u

/-- The degree of a left vertex `u`. -/
@[expose] def leftDeg [Fintype E] [DecidableEq U] (G : BipartiteUniqueGame U W E L) (u : U) : ℕ :=
  (G.leftInc u).card

theorem sum_leftDeg [Fintype U] [DecidableEq U] [Fintype E]
    (G : BipartiteUniqueGame U W E L) :
    ∑ u : U, G.leftDeg u = Fintype.card E := by
  unfold leftDeg leftInc
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset E))
    (t := (Finset.univ : Finset U)) (f := G.left) (fun _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ] using h.symm

/-- Fraction of edges satisfied by a two-sided labeling `(lL, lR)`. -/
@[expose] noncomputable def satFrac [Fintype E] [DecidableEq L]
    (G : BipartiteUniqueGame U W E L) (lL : U → L) (lR : W → L) : ℝ :=
  (#(Finset.univ.filter fun e : E => G.perm e (lL (G.left e)) = lR (G.right e)) : ℝ) /
    Fintype.card E

/-- Maximum satisfiable edge fraction of `G` over all two-sided labelings. -/
@[expose] noncomputable def opt [Fintype E] [DecidableEq L]
    (G : BipartiteUniqueGame U W E L) : ℝ :=
  sSup {x : ℝ | ∃ (lL : U → L) (lR : W → L), G.satFrac lL lR = x}

theorem satFrac_le_opt [Finite U] [Finite W] [Finite L] [Fintype E] [DecidableEq L]
    (G : BipartiteUniqueGame U W E L) (lL : U → L) (lR : W → L) :
    G.satFrac lL lR ≤ G.opt := by
  have hfin : {x : ℝ | ∃ (l : U → L) (r : W → L), G.satFrac l r = x}.Finite := by
    have hrange : {x : ℝ | ∃ (l : U → L) (r : W → L), G.satFrac l r = x} =
        Set.range (fun p : (U → L) × (W → L) => G.satFrac p.1 p.2) := by
      ext x; simp [Prod.exists]
    rw [hrange]
    exact Set.toFinite _
  exact le_csSup hfin.bddAbove ⟨lL, lR, rfl⟩

theorem exists_satFrac_eq_opt [Finite U] [Finite W] [Finite L] [Nonempty L] [Fintype E]
    [DecidableEq L] (G : BipartiteUniqueGame U W E L) :
    ∃ (lL : U → L) (lR : W → L), G.satFrac lL lR = G.opt := by
  have hrange : {x : ℝ | ∃ (l : U → L) (r : W → L), G.satFrac l r = x} =
      Set.range (fun p : (U → L) × (W → L) => G.satFrac p.1 p.2) := by
    ext x; simp [Prod.exists]
  have hmem : G.opt ∈ {x : ℝ | ∃ (l : U → L) (r : W → L), G.satFrac l r = x} := by
    unfold opt
    rw [hrange]
    exact (Set.toFinite _).isCompact.sSup_mem (Set.range_nonempty _)
  exact hmem

/-- View an encoded Unique Game (`Cslib.Complexity.IsUniqueGame`) as a `BipartiteUniqueGame`
on its edge list. -/
noncomputable def ofEncodedUniqueGame {R : ℕ}
    (g : Cslib.PCP.Encoded.Graph (Fin R → Fin R)) (hg : Cslib.Complexity.IsUniqueGame g) :
    BipartiteUniqueGame ℕ ℕ (Fin g.edges.length) (Fin R) where
  left i := (g.edges.get i).src
  right i := (g.edges.get i).dst
  perm i := Equiv.ofBijective (g.edges.get i).constraint (hg _ (List.get_mem g.edges i))

/-- On a nonempty encoded Unique Game, the diagonal `satFrac σ σ` matches
`1 - (g.toGraph permutationEval).unsatFrac σ`. -/
theorem satFrac_ofEncodedUniqueGame_diag {R : ℕ}
    (g : Cslib.PCP.Encoded.Graph (Fin R → Fin R)) (hg : Cslib.Complexity.IsUniqueGame g)
    (hne : g.edges ≠ []) (σ : ℕ → Fin R) :
    (ofEncodedUniqueGame g hg).satFrac σ σ =
      1 - (g.toGraph Cslib.Complexity.permutationEval).unsatFrac σ := by
  dsimp only [satFrac, ofEncodedUniqueGame]
  unfold Cslib.PCP.ConstraintGraph.unsatFrac
  have hpos : (0 : ℝ) < g.edges.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  have hcard_eq : Fintype.card (Fin g.edges.length) = g.edges.length := Fintype.card_fin _
  let sSat : Finset (Fin g.edges.length) :=
    Finset.univ.filter fun i : Fin g.edges.length =>
      Equiv.ofBijective (g.edges.get i).constraint (hg _ (List.get_mem g.edges i))
        (σ (g.edges.get i).src) = σ (g.edges.get i).dst
  let sUnsat : Finset (Fin g.edges.length) :=
    (g.toGraph Cslib.Complexity.permutationEval).unsatEdges σ
  have hpred (i : Fin g.edges.length) :
      i ∈ sSat ↔ (g.toGraph Cslib.Complexity.permutationEval).Satisfies σ i := by
    simp [sSat, Cslib.PCP.ConstraintGraph.Satisfies, Cslib.PCP.Encoded.Graph.toGraph,
      Cslib.Complexity.permutationEval]
  have hdisj : Disjoint sSat sUnsat :=
    Finset.disjoint_left.mpr fun i hi1 hi2 =>
      (Cslib.PCP.ConstraintGraph.mem_unsatEdges.mp hi2) ((hpred i).mp hi1)
  have hunion : sSat ∪ sUnsat = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, sUnsat,
      Cslib.PCP.ConstraintGraph.mem_unsatEdges, hpred i]
    exact em _
  have hcompl : sSat.card + sUnsat.card = g.edges.length := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcast : (sSat.card : ℝ) + (sUnsat.card : ℝ) = g.edges.length := by
    exact_mod_cast hcompl
  change (sSat.card : ℝ) / Fintype.card (Fin g.edges.length) =
    1 - (sUnsat.card : ℝ) / Fintype.card (Fin g.edges.length)
  rw [hcard_eq]
  field_simp [hpos.ne']
  linarith

/-- **One-sided rounding from two-sided UG labelings on loopless graphs**: if every edge of `G`
has `left e ≠ right e`, any two-sided labeling `(lL, lR)` induces a one-sided labeling `σ`
satisfying at least a quarter as many edges. -/
theorem exists_oneSided_satFrac_ge_quarter {V : Type*} [Finite V] [Fintype E] [DecidableEq L]
    (G : BipartiteUniqueGame V V E L) (hloop : ∀ e : E, G.left e ≠ G.right e)
    (lL lR : V → L) :
    ∃ σ : V → L, (1 / 4 : ℝ) * G.satFrac lL lR ≤ G.satFrac σ σ := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  rcases isEmpty_or_nonempty E with _ | hE
  · exact ⟨lL, by simp [satFrac]⟩
  let assign (S : V → Bool) (v : V) : L := if S v then lL v else lR v
  have hposE : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hpair (u v : V) (huv : u ≠ v) :
      𝔼 S : V → Bool, (if S u = true ∧ S v = false then (1 : ℝ) else 0) = 1 / 4 := by
    let rest := {w : V // w ≠ u ∧ w ≠ v}
    let eV : V ≃ Bool ⊕ rest :=
      { toFun := fun w => if hw1 : w = u then Sum.inl true
          else if hw2 : w = v then Sum.inl false else Sum.inr ⟨w, ⟨hw1, hw2⟩⟩
        invFun := fun s => match s with
          | Sum.inl true => u
          | Sum.inl false => v
          | Sum.inr w => w.1
        left_inv := fun w => by
          by_cases h1 : w = u
          · simp only [h1, ↓reduceDIte]
          · by_cases h2 : w = v
            · subst h2; simp [huv.symm]
            · simp only [h1, h2, ↓reduceDIte]
        right_inv := fun s => by
          cases s with
          | inl b => cases b <;> simp [huv.symm]
          | inr w => simp [w.2.1, w.2.2] }
    let eFun : (V → Bool) ≃ (Bool → Bool) × (rest → Bool) :=
      (Equiv.arrowCongr eV (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow Bool rest Bool)
    rw [Fintype.expect_equiv eFun _
      (fun p : (Bool → Bool) × (rest → Bool) =>
        if p.1 true = true ∧ p.1 false = false then (1 : ℝ) else 0)]
    · rw [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type]
      have hcard : (Fintype.card ((Bool → Bool) × (rest → Bool)) : ℝ) =
          4 * Fintype.card (rest → Bool) := by
        simp [Fintype.card_prod]
      have hsum :
          ∑ a : Bool → Bool, ∑ _ : rest → Bool,
              (if a true = true ∧ a false = false then (1 : ℝ) else 0) =
            Fintype.card (rest → Bool) := by
        rw [Finset.sum_eq_single (fun b : Bool => b)]
        · simp
        · intro a _ ha
          have hnot : ¬ (a true = true ∧ a false = false) := fun h => ha (by
            funext b
            cases b
            · exact h.2
            · exact h.1)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, Finset.card_univ, hcard]
      have hne : (Fintype.card (rest → Bool) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hne]
    · intro S
      simp [eFun, eV]
  have havg : (1 / 4 : ℝ) * G.satFrac lL lR ≤ 𝔼 S : V → Bool, G.satFrac (assign S) (assign S) := by
    have hsat_eq (S : V → Bool) :
        G.satFrac (assign S) (assign S) =
          (∑ e : E, if G.perm e (assign S (G.left e)) = assign S (G.right e) then (1 : ℝ) else 0) /
            Fintype.card E := by
      unfold satFrac
      rw [Finset.sum_boole]
    simp_rw [hsat_eq, ← Finset.expect_div, Finset.expect_sum_comm]
    unfold satFrac
    rw [mul_div_assoc', ← Finset.sum_boole]
    rw [div_le_div_iff_of_pos_right hposE, Finset.mul_sum]
    refine sum_le_sum fun e _ => ?_
    by_cases hsat : G.perm e (lL (G.left e)) = lR (G.right e)
    · simp only [hsat, ite_true, mul_one]
      rw [← hpair (G.left e) (G.right e) (hloop e)]
      refine Finset.expect_le_expect fun S _ => ?_
      by_cases hS : S (G.left e) = true ∧ S (G.right e) = false
      · simp [assign, hS.1, hS.2, hsat]
      · simp only [hS, ite_false]
        split_ifs <;> norm_num
    · simp only [hsat, ite_false, mul_zero]
      exact Finset.expect_nonneg fun S _ => by split_ifs <;> norm_num
  have hle_max :
      𝔼 S : V → Bool, G.satFrac (assign S) (assign S) ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun S : V → Bool => G.satFrac (assign S) (assign S)) := by
    rw [Finset.expect_eq_sum_div_card]
    have hcard_pos : (0 : ℝ) < (Finset.univ : Finset (V → Bool)).card :=
      Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
    rw [div_le_iff₀ hcard_pos]
    calc ∑ S : V → Bool, G.satFrac (assign S) (assign S)
        ≤ ∑ _ : V → Bool, Finset.univ.sup' Finset.univ_nonempty
            (fun S : V → Bool => G.satFrac (assign S) (assign S)) :=
          sum_le_sum fun S _ =>
            Finset.le_sup' (f := fun S : V → Bool => G.satFrac (assign S) (assign S))
              (Finset.mem_univ S)
      _ = _ := by simp [mul_comm]
  obtain ⟨S₀, _, hS₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun S : V → Bool => G.satFrac (assign S) (assign S))
  exact ⟨assign S₀, havg.trans (hle_max.trans_eq hS₀)⟩

end BipartiteUniqueGame

/-! ### : The Canonical UG-to-`Max-k-CSP` Reduction, Averaging, & Completeness -/

/-- **Canonical Unique Games to `Max-k-CSP` reduction**: given a bipartite Unique Game `G` on
label set `Fin R` and any `k`-ary dictator test `T : MaxKCSP (Fin R → Q) Q τ k`, build a
`Max-k-CSP` over variables `W × (Fin R → Q)` by picking a left vertex `u` proportional to its
degree, `k` independent incident edges `e_1, …, e_k`, and a check `j` from `T`, and querying each
right table `F_{w_r}` at the permuted string `x_r ∘ π_r⁻¹`. -/
@[expose] noncomputable def ugReduction {U W E Q τ : Type*} {R k : ℕ}
    [Fintype E] [DecidableEq U]
    (G : BipartiteUniqueGame U W E (Fin R)) (T : MaxKCSP (Fin R → Q) Q τ k) :
    MaxKCSP (W × (Fin R → Q)) Q (U × (Fin k → E) × τ) k where
  scope p r := (G.right (p.2.1 r), fun l => T.scope p.2.2 r ((G.perm (p.2.1 r)).symm l))
  payoff p α := T.payoff p.2.2 α
  weight p :=
    if ∀ r : Fin k, G.left (p.2.1 r) = p.1 then
      ((G.leftDeg p.1 : ℝ) / Fintype.card E) * (1 / (G.leftDeg p.1 : ℝ) ^ k) * T.weight p.2.2
    else 0

/-- Neighbor-averaged simplex assignment at left vertex `u` induced by a right-vertex table
assignment `F : W × (Fin R → Q) → Q`. -/
@[expose] noncomputable def neighborAvg {U W E Q : Type*} {R : ℕ}
    [Fintype E] [DecidableEq U] [DecidableEq Q]
    (G : BipartiteUniqueGame U W E (Fin R)) (F : W × (Fin R → Q) → Q)
    (u : U) (z : Fin R → Q) (a : Q) : ℝ :=
  (1 / (G.leftDeg u : ℝ)) *
    ∑ e ∈ G.leftInc u, if F (G.right e, fun l => z ((G.perm e).symm l)) = a then (1 : ℝ) else 0

/-- Helper counting `k`-tuples of edges incident to `u` via `Fin k → G.leftInc u`. -/
private theorem sum_filter_left_eq {U W E : Type*} {k : ℕ} [Fintype E] [DecidableEq U]
    {L : Type*} (G : BipartiteUniqueGame U W E L) (u : U) (f : (Fin k → E) → ℝ) :
    ∑ es : Fin k → E with (∀ r : Fin k, G.left (es r) = u), f es =
      ∑ es : Fin k → {e : E // e ∈ G.leftInc u}, f (fun r => (es r).1) := by
  let s : Finset (Fin k → E) :=
    Finset.univ.filter fun es : Fin k → E => ∀ r : Fin k, G.left (es r) = u
  let eTuple : {es : Fin k → E // es ∈ s} ≃ (Fin k → {e : E // e ∈ G.leftInc u}) :=
    { toFun := fun es r =>
        ⟨es.1 r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp es.2).2 r⟩⟩
      invFun := fun es =>
        ⟨fun r => (es r).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => (Finset.mem_filter.mp (es r).2).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv eTuple _ _ fun _ => rfl

/-- Normalization is preserved by `ugReduction` whenever `E` is nonempty. -/
theorem isNormalized_ugReduction {U W E Q τ : Type*} {R k : ℕ}
    [Fintype U] [DecidableEq U] [Fintype E] [Nonempty E] [Fintype τ]
    (G : BipartiteUniqueGame U W E (Fin R)) {T : MaxKCSP (Fin R → Q) Q τ k}
    (hT : T.IsNormalized) : (ugReduction G T).IsNormalized := by
  refine ⟨⟨fun p => ?_, ?_⟩, fun p α => hT.2 p.2.2 α⟩
  · dsimp only [ugReduction]
    split_ifs
    · exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _))) (hT.1.1 p.2.2)
    · exact le_rfl
  · dsimp only [ugReduction]
    rw [Fintype.sum_prod_type]
    have hterm (u : U) :
        ∑ q : (Fin k → E) × τ,
          (if ∀ r : Fin k, G.left (q.1 r) = u then
            ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight q.2
          else 0) = (G.leftDeg u : ℝ) / Fintype.card E := by
      rw [Fintype.sum_prod_type]
      by_cases hdeg : G.leftDeg u = 0
      · simp [hdeg]
      · have hdeg_ne : (G.leftDeg u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
        have hite (es : Fin k → E) :
            ∑ j : τ,
              (if ∀ r : Fin k, G.left (es r) = u then
                ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight j
              else 0) =
            if ∀ r : Fin k, G.left (es r) = u then
              ∑ j : τ, ((G.leftDeg u : ℝ) / Fintype.card E) *
                (1 / (G.leftDeg u : ℝ) ^ k) * T.weight j
            else 0 := by
          split_ifs <;> simp
        simp_rw [hite]
        rw [← Finset.sum_filter]
        have hpull :
            ∑ es : Fin k → E with (∀ r : Fin k, G.left (es r) = u),
              ∑ j : τ, ((G.leftDeg u : ℝ) / Fintype.card E) *
                (1 / (G.leftDeg u : ℝ) ^ k) * T.weight j =
            ∑ _ : Fin k → {e : E // e ∈ G.leftInc u},
              ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) := by
          rw [sum_filter_left_eq]
          refine sum_congr rfl fun es _ => ?_
          rw [← Finset.mul_sum, hT.1.2, mul_one]
        rw [hpull]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, nsmul_eq_mul, BipartiteUniqueGame.leftDeg]
        have hpow_ne : ((G.leftInc u).card : ℝ) ^ k ≠ 0 := pow_ne_zero k hdeg_ne
        push_cast
        field_simp [hpow_ne]
    simp_rw [hterm]
    rw [← Finset.sum_div, ← Nat.cast_sum, G.sum_leftDeg]
    have hE : (Fintype.card E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact div_self hE

/-- **Exact Neighbor-Averaging Identity** (general finite alphabet `Q` and arity `k`):
the value of any assignment `F` on `ugReduction G T` equals the degree-weighted average over left
vertices `u` of `T.fractionalVal (neighborAvg G F u)`. -/
theorem val_ugReduction_eq_avg {U W E Q τ : Type*} {R k : ℕ}
    [Fintype U] [DecidableEq U] [Fintype E] [Fintype Q] [DecidableEq Q] [Fintype τ]
    (G : BipartiteUniqueGame U W E (Fin R)) (T : MaxKCSP (Fin R → Q) Q τ k)
    (F : W × (Fin R → Q) → Q) :
    (ugReduction G T).val F =
      ∑ u : U with 0 < G.leftDeg u,
        ((G.leftDeg u : ℝ) / Fintype.card E) * T.fractionalVal (neighborAvg G F u) := by
  dsimp only [MaxKCSP.val, ugReduction]
  rw [Fintype.sum_prod_type]
  have hzero (u : U) (hdeg : G.leftDeg u = 0) :
      ∑ q : (Fin k → E) × τ,
        (if ∀ r : Fin k, G.left (q.1 r) = u then
          ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight q.2
        else 0) * T.payoff q.2 (fun r => F (G.right (q.1 r),
          fun l => T.scope q.2 r ((G.perm (q.1 r)).symm l))) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [hdeg]
  rw [Finset.sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases hdeg : 0 < G.leftDeg u
  · simp only [hdeg, ite_true]
    rw [Fintype.sum_prod_type, sum_comm]
    unfold MaxKCSP.fractionalVal
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hfilter_sum :
        ∑ es : Fin k → E,
          (if ∀ r : Fin k, G.left (es r) = u then
            ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight j
          else 0) *
          T.payoff j (fun r => F (G.right (es r), fun l => T.scope j r ((G.perm (es r)).symm l))) =
        ((G.leftDeg u : ℝ) / Fintype.card E) * (T.weight j *
          ∑ es : Fin k → {e : E // e ∈ G.leftInc u},
            (1 / (G.leftDeg u : ℝ) ^ k) *
              T.payoff j (fun r => F (G.right (es r).1,
                fun l => T.scope j r ((G.perm (es r).1).symm l)))) := by
      have hite :
          ∑ es : Fin k → E,
            (if ∀ r : Fin k, G.left (es r) = u then
              ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight j
            else 0) *
            T.payoff j (fun r => F (G.right (es r),
              fun l => T.scope j r ((G.perm (es r)).symm l))) =
          ∑ es : Fin k → E with (∀ r : Fin k, G.left (es r) = u),
            ((G.leftDeg u : ℝ) / Fintype.card E) * (T.weight j *
              ((1 / (G.leftDeg u : ℝ) ^ k) *
                T.payoff j (fun r => F (G.right (es r),
                  fun l => T.scope j r ((G.perm (es r)).symm l))))) := by
        rw [Finset.sum_filter]
        refine sum_congr rfl fun es _ => ?_
        split_ifs <;> ring
      rw [hite, sum_filter_left_eq, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hfilter_sum]
    congr 2
    have hind (es : Fin k → {e : E // e ∈ G.leftInc u}) :
        T.payoff j (fun r => F (G.right (es r).1,
          fun l => T.scope j r ((G.perm (es r).1).symm l))) =
        ∑ α : Fin k → Q,
          (∏ r : Fin k, if F (G.right (es r).1,
            fun l => T.scope j r ((G.perm (es r).1).symm l)) = α r then (1 : ℝ) else 0) *
          T.payoff j α := by
      rw [Finset.sum_eq_single (fun r => F (G.right (es r).1,
        fun l => T.scope j r ((G.perm (es r).1).symm l)))]
      · simp
      · intro α _ hα
        have ⟨r, hr⟩ : ∃ r : Fin k,
            F (G.right (es r).1, fun l => T.scope j r ((G.perm (es r).1).symm l)) ≠ α r := by
          by_contra hall
          push Not at hall
          exact hα (funext fun r => (hall r).symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hind, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun α _ => ?_
    have hpull :
        ∑ es : Fin k → {e : E // e ∈ G.leftInc u},
          (1 / (G.leftDeg u : ℝ) ^ k) *
            ((∏ r : Fin k, if F (G.right (es r).1,
              fun l => T.scope j r ((G.perm (es r).1).symm l)) = α r then (1 : ℝ) else 0) *
              T.payoff j α) =
        (∑ es : Fin k → {e : E // e ∈ G.leftInc u},
          ∏ r : Fin k, (1 / (G.leftDeg u : ℝ)) *
            if F (G.right (es r).1,
              fun l => T.scope j r ((G.perm (es r).1).symm l)) = α r then (1 : ℝ) else 0) *
          T.payoff j α := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun es _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_div_pow]
      ring
    rw [hpull]
    congr 1
    rw [← Fintype.prod_sum (fun (r : Fin k) (e : {e : E // e ∈ G.leftInc u}) =>
      (1 / (G.leftDeg u : ℝ)) *
        if F (G.right e.1, fun l => T.scope j r ((G.perm e.1).symm l)) = α r
        then (1 : ℝ) else 0)]
    refine Finset.prod_congr rfl fun r _ => ?_
    unfold neighborAvg
    rw [Finset.mul_sum]
    exact Finset.sum_coe_sort (G.leftInc u) (fun e : E => (1 / (G.leftDeg u : ℝ)) *
      if F (G.right e, fun l => T.scope j r ((G.perm e).symm l)) = α r then (1 : ℝ) else 0)
  · simp only [hdeg, ite_false]
    exact hzero u (Nat.eq_zero_of_not_pos hdeg)

/-- **Exact Unique Games Reduction Completeness** (general finite alphabet `Q` and arity `k`):
if every dictator passes `T` with value at least `c`, then any UG labeling `(lL, lR)` induces a
dictator assignment achieving value at least `c - k * (1 - G.satFrac lL lR)`. -/
theorem ugReduction_completeness {U W E Q τ : Type*} {R k : ℕ}
    [Fintype U] [DecidableEq U] [Fintype E] [Nonempty E] [Fintype τ]
    (G : BipartiteUniqueGame U W E (Fin R)) {T : MaxKCSP (Fin R → Q) Q τ k}
    (hT : T.IsNormalized) {c : ℝ} (hc : ∀ t : Fin R, c ≤ T.val (fun z => z t))
    (lL : U → Fin R) (lR : W → Fin R) :
    c - (k : ℝ) * (1 - G.satFrac lL lR) ≤ (ugReduction G T).val (fun p => p.2 (lR p.1)) := by
  let _ : DecidableEq E := Classical.decEq E
  let F : W × (Fin R → Q) → Q := fun p => p.2 (lR p.1)
  have hval_nn : 0 ≤ (ugReduction G T).val F :=
    MaxKCSP.val_nonneg (isNormalized_ugReduction G hT).isNonneg F
  have hsat_le_one : G.satFrac lL lR ≤ 1 := by
    unfold BipartiteUniqueGame.satFrac
    have hpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_one hpos]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
  by_cases hc0 : c ≤ 0
  · have hnonneg : 0 ≤ (k : ℝ) * (1 - G.satFrac lL lR) :=
      mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hsat_le_one)
    linarith
  push Not at hc0
  have hc1 : c ≤ 1 := by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · exfalso
      obtain ⟨e⟩ := ‹Nonempty E›
      exact Fin.elim0 (lL (G.left e))
    · exact (hc ⟨0, hR⟩).trans (T.val_mem_Icc hT _).2
  dsimp only [MaxKCSP.val, ugReduction]
  rw [Fintype.sum_prod_type]
  have hterm (u : U) :
      ((G.leftDeg u : ℝ) / Fintype.card E) *
        (c - (k : ℝ) * (1 -
          (#(G.leftInc u |>.filter fun e => G.perm e (lL u) = lR (G.right e)) : ℝ) /
            G.leftDeg u)) ≤
      ∑ q : (Fin k → E) × τ,
        (if ∀ r : Fin k, G.left (q.1 r) = u then
          ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight q.2
        else 0) * T.payoff q.2 (fun r => F (G.right (q.1 r),
          fun l => T.scope q.2 r ((G.perm (q.1 r)).symm l))) := by
    by_cases hdeg : G.leftDeg u = 0
    · simp [hdeg]
    · have hdeg_pos : (0 : ℝ) < G.leftDeg u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
      let goodU : Finset E := G.leftInc u |>.filter fun e => G.perm e (lL u) = lR (G.right e)
      have hgood_le : (goodU.card : ℝ) ≤ G.leftDeg u := by
        exact_mod_cast Finset.card_filter_le _ _
      let p : ℝ := (goodU.card : ℝ) / G.leftDeg u
      have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hdeg_pos.le
      have hp1 : p ≤ 1 := (div_le_one hdeg_pos).mpr hgood_le
      have hbern : 1 - (k : ℝ) * (1 - p) ≤ p ^ k := by
        simpa only [sub_sub_cancel] using one_sub_mul_le_one_sub_pow (sub_nonneg.mpr hp1)
          (by linarith : 1 - p ≤ 1) k
      have hlower :
          ((G.leftDeg u : ℝ) / Fintype.card E) * (p ^ k * c) ≤
          ∑ q : (Fin k → E) × τ,
            (if ∀ r : Fin k, G.left (q.1 r) = u then
              ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight q.2
            else 0) * T.payoff q.2 (fun r => F (G.right (q.1 r),
              fun l => T.scope q.2 r ((G.perm (q.1 r)).symm l))) := by
        rw [Fintype.sum_prod_type]
        have hdrop :
            ∑ es : Fin k → E with (∀ r : Fin k, es r ∈ goodU),
              ∑ j : τ,
                ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight j *
                T.payoff j (fun r => F (G.right (es r),
                  fun l => T.scope j r ((G.perm (es r)).symm l))) ≤
            ∑ es : Fin k → E,
              ∑ j : τ,
                (if ∀ r : Fin k, G.left (es r) = u then
                  ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight j
                else 0) * T.payoff j (fun r => F (G.right (es r),
                  fun l => T.scope j r ((G.perm (es r)).symm l))) := by
          rw [Finset.sum_filter]
          refine sum_le_sum fun es _ => ?_
          by_cases hgood : ∀ r : Fin k, es r ∈ goodU
          · have hleft : ∀ r : Fin k, G.left (es r) = u := fun r =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp (hgood r)).1).2
            simp [hgood, hleft]
          · simp only [hgood, ite_false]
            refine sum_nonneg fun j _ => mul_nonneg ?_ (hT.2 j _).1
            split_ifs
            · exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _))) (hT.1.1 j)
            · exact le_rfl
        refine le_trans ?_ hdrop
        have hgood_eval (es : Fin k → E)
            (hes : es ∈ Finset.univ.filter fun es => ∀ r, es r ∈ goodU) :
            ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * c ≤
            ∑ j : τ,
              ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight j *
              T.payoff j (fun r => F (G.right (es r),
                fun l => T.scope j r ((G.perm (es r)).symm l))) := by
          have hgood := (Finset.mem_filter.mp hes).2
          have hdict (j : τ) :
              (fun r => F (G.right (es r), fun l => T.scope j r ((G.perm (es r)).symm l))) =
              fun r => T.scope j r (lL u) := by
            funext r
            have hsat := (Finset.mem_filter.mp (hgood r)).2
            dsimp only [F]
            rw [← hsat, Equiv.symm_apply_apply]
          have hrew :
              ∑ j : τ,
                ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) * T.weight j *
                T.payoff j (fun r => F (G.right (es r),
                  fun l => T.scope j r ((G.perm (es r)).symm l))) =
              ((G.leftDeg u : ℝ) / Fintype.card E) * (1 / (G.leftDeg u : ℝ) ^ k) *
                T.val (fun z => z (lL u)) := by
            unfold MaxKCSP.val
            rw [Finset.mul_sum]
            refine sum_congr rfl fun j _ => ?_
            rw [hdict j]
            ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left (hc (lL u))
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)))
        have hsum_le := sum_le_sum hgood_eval
        refine le_trans ?_ hsum_le
        have hcard_good :
            #(Finset.univ.filter fun es : Fin k → E => ∀ r : Fin k, es r ∈ goodU) =
              goodU.card ^ k := by
          let sg : Finset (Fin k → E) :=
            Finset.univ.filter fun es : Fin k → E => ∀ r : Fin k, es r ∈ goodU
          let eG : {es : Fin k → E // es ∈ sg} ≃ (Fin k → {e : E // e ∈ goodU}) :=
            { toFun := fun es r => ⟨es.1 r, (Finset.mem_filter.mp es.2).2 r⟩
              invFun := fun es =>
                ⟨fun r => (es r).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => (es r).2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          change sg.card = goodU.card ^ k
          rw [← Fintype.card_coe, Fintype.card_congr eG, Fintype.card_fun, Fintype.card_coe,
            Fintype.card_fin]
        rw [Finset.sum_const, nsmul_eq_mul, hcard_good]
        push_cast
        dsimp only [p]
        rw [div_pow]
        ring_nf
        exact le_rfl
      refine le_trans ?_ hlower
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have h1 : c - (k : ℝ) * (1 - p) ≤ c * (1 - (k : ℝ) * (1 - p)) := by
        have hk1p : 0 ≤ (k : ℝ) * (1 - p) := mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hp1)
        nlinarith [hc1, hk1p]
      have h2 : c * (1 - (k : ℝ) * (1 - p)) ≤ p ^ k * c := by
        nlinarith [hbern, hc0]
      exact h1.trans h2
  have hsum_ge := sum_le_sum fun u (_ : u ∈ Finset.univ) => hterm u
  refine le_trans ?_ hsum_ge
  have hlhs_eq :
      ∑ u : U, ((G.leftDeg u : ℝ) / Fintype.card E) *
        (c - (k : ℝ) * (1 -
          (#(G.leftInc u |>.filter fun e => G.perm e (lL u) = lR (G.right e)) : ℝ) /
            G.leftDeg u)) =
      c - (k : ℝ) * (1 - G.satFrac lL lR) := by
    have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
    have hdeg_sum : (∑ u : U, (G.leftDeg u : ℝ) / Fintype.card E) = 1 := by
      rw [← Finset.sum_div, ← Nat.cast_sum, G.sum_leftDeg, div_self hEpos.ne']
    have hsat_sum :
        ∑ u : U,
          (if G.leftDeg u = 0 then (0 : ℝ) else
            (#(G.leftInc u |>.filter fun e => G.perm e (lL u) = lR (G.right e)) : ℝ) /
              Fintype.card E) = G.satFrac lL lR := by
      unfold BipartiteUniqueGame.satFrac
      have hdrop (u : U) :
          (if G.leftDeg u = 0 then (0 : ℝ) else
            (#(G.leftInc u |>.filter fun e => G.perm e (lL u) = lR (G.right e)) : ℝ) /
              Fintype.card E) =
          (#(G.leftInc u |>.filter fun e => G.perm e (lL u) = lR (G.right e)) : ℝ) /
            Fintype.card E := by
        split_ifs with h0
        · have hemp : G.leftInc u = ∅ := Finset.card_eq_zero.mp h0
          simp [hemp]
        · rfl
      simp_rw [hdrop, ← Finset.sum_div, ← Nat.cast_sum]
      congr 2
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun e : E => G.perm e (lL (G.left e)) = lR (G.right e))
        (t := (Finset.univ : Finset U)) (f := G.left) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine sum_congr rfl fun u _ => congrArg Finset.card ?_
      ext e
      simp only [BipartiteUniqueGame.leftInc, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hu, hsat⟩
        exact ⟨by rwa [hu], hu⟩
      · rintro ⟨hsat, hu⟩
        exact ⟨hu, by rwa [← hu]⟩
    have hsplit :
        ∑ u : U, ((G.leftDeg u : ℝ) / Fintype.card E) *
          (c - (k : ℝ) * (1 -
            (#(G.leftInc u |>.filter fun e => G.perm e (lL u) = lR (G.right e)) : ℝ) /
              G.leftDeg u)) =
        (∑ u : U, (G.leftDeg u : ℝ) / Fintype.card E) * (c - (k : ℝ)) +
          (k : ℝ) * ∑ u : U,
            (if G.leftDeg u = 0 then (0 : ℝ) else
              (#(G.leftInc u |>.filter fun e => G.perm e (lL u) = lR (G.right e)) : ℝ) /
                Fintype.card E) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      by_cases h0 : G.leftDeg u = 0
      · simp [h0]
      · have h0' : (G.leftDeg u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        simp only [h0, ite_false]
        field_simp [h0', hEpos.ne']
        ring
    rw [hsplit, hdeg_sum, hsat_sum]
    ring
  exact hlhs_eq.ge

/-! ### : Boolean Stable-Influence Convexity & Full UG Soundness Decoding -/

/-- Convert a `[-1, 1]`-valued function `g` on `V` to a Boolean simplex assignment using
`Cslib.BitString.signVal` (`false ↦ +1`, `true ↦ -1`). -/
@[expose] noncomputable def meanSimplex {V : Type*} (g : V → ℝ) (v : V) (b : Bool) : ℝ :=
  (1 + Cslib.BitString.signVal b * g v) / 2

theorem isProbDist_meanSimplex {V : Type*} {g : V → ℝ} (hg : ∀ v, |g v| ≤ 1) (v : V) :
    IsProbDist (meanSimplex g v) := by
  refine ⟨fun b => ?_, ?_⟩
  · have h := abs_le.mp (hg v)
    cases b <;>
      simp only [meanSimplex, Cslib.BitString.signVal_true, Cslib.BitString.signVal_false] <;>
      linarith
  · simp only [Fintype.sum_bool, meanSimplex, Cslib.BitString.signVal_true,
      Cslib.BitString.signVal_false]
    ring

/-- Neighbor-averaged sign function `g_u(z) = 𝔼_{e ∈ leftInc u} f_{right e}(z ∘ π_e⁻¹)`. -/
@[expose] noncomputable def boolNeighborAvg {U W E : Type*} {R : ℕ}
    [Fintype E] [DecidableEq U]
    (G : BipartiteUniqueGame U W E (Fin R)) (f : W → (Fin R → Bool) → ℝ)
    (u : U) (z : Fin R → Bool) : ℝ :=
  𝔼 e ∈ G.leftInc u, f (G.right e) (fun l => z ((G.perm e).symm l))

theorem neighborAvg_eq_meanSimplex {U W E : Type*} {R : ℕ}
    [Fintype E] [DecidableEq U]
    (G : BipartiteUniqueGame U W E (Fin R)) (F : W × (Fin R → Bool) → Bool)
    {u : U} (hu : 0 < G.leftDeg u) :
    neighborAvg G F u =
      meanSimplex (boolNeighborAvg G (fun w z => Cslib.BitString.signVal (F (w, z))) u) := by
  funext z b
  unfold neighborAvg meanSimplex boolNeighborAvg
  rw [Finset.expect_eq_sum_div_card]
  have hdeg : ((G.leftInc u).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  change (1 / ((G.leftInc u).card : ℝ)) * _ = _
  rw [div_eq_mul_inv, one_mul]
  have hpt (e : E) :
      (if F (G.right e, fun l => z ((G.perm e).symm l)) = b then (1 : ℝ) else 0) =
        (1 + Cslib.BitString.signVal b *
          Cslib.BitString.signVal (F (G.right e, fun l => z ((G.perm e).symm l)))) / 2 := by
    cases F (G.right e, fun l => z ((G.perm e).symm l)) <;> cases b <;>
      simp [Cslib.BitString.signVal]
  simp_rw [hpt]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum]
  field_simp [hdeg]

/-- **Permutation equivariance of stable influence**: permuting coordinates by `perm` shifts the
stable influence of coordinate `i` to coordinate `perm i`. -/
theorem stableInfluence_comp_perm {R : ℕ} (ρ : ℝ) (perm : Equiv.Perm (Fin R)) (i : Fin R)
    (g : (Fin R → Bool) → ℝ) :
    Cslib.BitString.stableInfluence ρ i (fun y => g fun j => y (perm.symm j)) =
      Cslib.BitString.stableInfluence ρ (perm i) g := by
  rw [Cslib.BitString.stableInfluence_eq_sum, Cslib.BitString.stableInfluence_eq_sum]
  let eSet : Finset (Fin R) ≃ Finset (Fin R) := Equiv.finsetCongr perm
  have hmem (S : Finset (Fin R)) : i ∈ S ↔ perm i ∈ eSet S := by
    simp [eSet]
  have hcard (S : Finset (Fin R)) : #(eSet S) = #S := by
    simp [eSet]
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv eSet _ _ fun S => ?_
  rw [Cslib.BitString.fourierCoeff_comp_arrowCongr perm g S, hcard S]
  have hmap : S.map perm.toEmbedding = eSet S := rfl
  rw [hmap]
  by_cases hi : i ∈ S
  · simp [hi, (hmem S).mp hi]
  · simp [hi, mt (hmem S).mpr hi]

/-- **Jensen convexity of stable influence** under finite uniform expectations. -/
theorem stableInfluence_expect_le {α : Type*} {R : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {s : Finset α} (hs : s.Nonempty) (i : Fin R) (h : α → (Fin R → Bool) → ℝ) :
    Cslib.BitString.stableInfluence ρ i (fun x => 𝔼 a ∈ s, h a x) ≤
      𝔼 a ∈ s, Cslib.BitString.stableInfluence ρ i (h a) := by
  have hfc (S : Finset (Fin R)) :
      Cslib.BitString.fourierCoeff (fun x => 𝔼 a ∈ s, h a x) S =
        𝔼 a ∈ s, Cslib.BitString.fourierCoeff (h a) S := by
    simp_rw [Cslib.BitString.fourierCoeff_eq_sum, Finset.expect_eq_sum_div_card]
    have h1 :
        ∑ x : Fin R → Bool, (∑ a ∈ s, h a x) / s.card * Cslib.BitString.chi ℝ S x =
          (∑ a ∈ s, ∑ x : Fin R → Bool, h a x * Cslib.BitString.chi ℝ S x) / s.card := by
      rw [Finset.sum_div]
      simp_rw [Finset.sum_div, Finset.sum_mul, div_mul_eq_mul_div]
      rw [Finset.sum_comm]
    rw [h1]
    simp_rw [Finset.sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    rw [div_div, mul_comm (s.card : ℝ), ← div_div]
  have hjensen (c : α → ℝ) : (𝔼 a ∈ s, c a) ^ 2 ≤ 𝔼 a ∈ s, c a ^ 2 := by
    have hnn : 0 ≤ 𝔼 a ∈ s, (c a - 𝔼 b ∈ s, c b) ^ 2 :=
      Finset.expect_nonneg fun a _ => sq_nonneg _
    have hexp :
        𝔼 a ∈ s, (c a - 𝔼 b ∈ s, c b) ^ 2 =
          (𝔼 a ∈ s, c a ^ 2) - (𝔼 a ∈ s, c a) ^ 2 := by
      have hsub :
          (fun a => (c a - 𝔼 b ∈ s, c b) ^ 2) =
            fun a => c a ^ 2 - (2 * 𝔼 b ∈ s, c b) * c a + (𝔼 b ∈ s, c b) ^ 2 := by
        funext a; ring
      rw [hsub, Finset.expect_add_distrib, Finset.expect_sub_distrib, Finset.expect_const hs,
        ← Finset.mul_expect]
      ring
    linarith
  rw [Cslib.BitString.stableInfluence_eq_sum]
  simp_rw [Cslib.BitString.stableInfluence_eq_sum, hfc]
  rw [Finset.expect_sum_comm]
  refine sum_le_sum fun S _ => ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (hjensen fun a => Cslib.BitString.fourierCoeff (h a) S)
    (pow_nonneg hρ _)

/-- For `ρ ∈ [0, 1]` and `[-1, 1]`-valued `g`, every coordinate has `ρ`-stable influence at most
`1`. -/
theorem stableInfluence_le_one_of_abs_le_one {R : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i : Fin R) {g : (Fin R → Bool) → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    Cslib.BitString.stableInfluence ρ i g ≤ 1 := by
  rw [Cslib.BitString.stableInfluence_eq_sum]
  calc ∑ S : Finset (Fin R) with i ∈ S, ρ ^ (#S - 1) * Cslib.BitString.fourierCoeff g S ^ 2
      ≤ ∑ S : Finset (Fin R) with i ∈ S, Cslib.BitString.fourierCoeff g S ^ 2 :=
        sum_le_sum fun S _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hρ0 hρ1)
    _ ≤ 1 := Cslib.BitString.sum_fourierCoeff_sq_le_one_of_abs_le_one hg _

/-- **Full Unique Games Soundness Decoding Theorem** (bipartite case):
if `T` is a normalized Boolean `k`-ary test with low-influence soundness `α + err` at parameter
`ε ∈ (0, 1]` (`0 ≤ α`), and some assignment `F` achieves value strictly exceeding `α + η`
(`err ≤ η / 2`, `0 < η`) on `ugReduction G T`, then `G` admits a two-sided labeling `(lL, lR)`
satisfying at least `η * ε ^ 3 / 8` of its edges. -/
theorem ugReduction_soundness_bool {U W E τ : Type*} {R k : ℕ}
    [Fintype U] [DecidableEq U] [Finite W] [Fintype E] [Nonempty E] [Fintype τ]
    (hR : 0 < R) (G : BipartiteUniqueGame U W E (Fin R))
    {T : MaxKCSP (Fin R → Bool) Bool τ k} (hT : T.IsNormalized)
    {α ε err η : ℝ} (hα : 0 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (herr : err ≤ η / 2)
    (hsound : ∀ g : (Fin R → Bool) → ℝ, (∀ x, |g x| ≤ 1) →
      (∀ i : Fin R, Cslib.BitString.stableInfluence (1 - ε) i g ≤ ε) →
      T.fractionalVal (meanSimplex g) ≤ α + err)
    {F : W × (Fin R → Bool) → Bool} (hval : α + η < (ugReduction G T).val F) :
    ∃ (lL : U → Fin R) (lR : W → Fin R), η * ε ^ 3 / 8 ≤ G.satFrac lL lR := by
  let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq W := Classical.decEq W
  let _ : DecidableEq E := Classical.decEq E
  let f : W → (Fin R → Bool) → ℝ := fun w z => Cslib.BitString.signVal (F (w, z))
  let g : U → (Fin R → Bool) → ℝ := boolNeighborAvg G f
  have hf_abs (w : W) (z : Fin R → Bool) : |f w z| ≤ 1 := (Cslib.BitString.abs_signVal _).le
  have hg_abs (u : U) (hu : 0 < G.leftDeg u) (z : Fin R → Bool) : |g u z| ≤ 1 := by
    unfold g boolNeighborAvg
    have hne : (G.leftInc u).Nonempty := Finset.card_pos.mp hu
    calc |𝔼 e ∈ G.leftInc u, f (G.right e) (fun l => z ((G.perm e).symm l))|
        ≤ 𝔼 e ∈ G.leftInc u, |f (G.right e) (fun l => z ((G.perm e).symm l))| :=
          Finset.abs_expect_le _ _
      _ ≤ 𝔼 _ ∈ G.leftInc u, (1 : ℝ) := Finset.expect_le_expect fun e _ => hf_abs _ _
      _ = 1 := Finset.expect_const hne 1
  have hEpos : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have havg :
      (ugReduction G T).val F =
        ∑ u : U with 0 < G.leftDeg u,
          ((G.leftDeg u : ℝ) / Fintype.card E) * T.fractionalVal (meanSimplex (g u)) := by
    rw [val_ugReduction_eq_avg]
    refine sum_congr rfl fun u hu => ?_
    rw [neighborAvg_eq_meanSimplex G F (Finset.mem_filter.mp hu).2]
  have hfrac_le_one (u : U) (hu : 0 < G.leftDeg u) : T.fractionalVal (meanSimplex (g u)) ≤ 1 :=
    T.fractionalVal_le_one hT fun z => isProbDist_meanSimplex (hg_abs u hu) z
  let Good : Finset U := Finset.univ.filter fun u : U =>
    0 < G.leftDeg u ∧ α + η / 2 < T.fractionalVal (meanSimplex (g u))
  have hgood_mass : η / 2 ≤ ∑ u ∈ Good, (G.leftDeg u : ℝ) / Fintype.card E := by
    have hsum_deg_pos :
        ∑ u : U with 0 < G.leftDeg u, (G.leftDeg u : ℝ) / Fintype.card E = 1 := by
      have hall :
          ∑ u : U with 0 < G.leftDeg u, (G.leftDeg u : ℝ) / Fintype.card E =
            ∑ u : U, (G.leftDeg u : ℝ) / Fintype.card E := by
        rw [Finset.sum_filter]
        refine sum_congr rfl fun u _ => ?_
        by_cases h0 : 0 < G.leftDeg u
        · simp [h0]
        · have hz : G.leftDeg u = 0 := Nat.eq_zero_of_not_pos h0
          simp [hz]
      rw [hall, ← Finset.sum_div, ← Nat.cast_sum, G.sum_leftDeg, div_self hEpos.ne']
    have hsplit :
        (ugReduction G T).val F ≤
          (∑ u ∈ Good, (G.leftDeg u : ℝ) / Fintype.card E) * 1 +
            (∑ u ∈ (Finset.univ.filter fun u : U => 0 < G.leftDeg u) \ Good,
              (G.leftDeg u : ℝ) / Fintype.card E) * (α + η / 2) := by
      rw [havg]
      have hsub : Good ⊆ Finset.univ.filter fun u : U => 0 < G.leftDeg u := fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
      rw [← Finset.sum_sdiff hsub, add_comm]
      refine add_le_add ?_ ?_
      · rw [Finset.sum_mul]
        refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          (hfrac_le_one u (Finset.mem_filter.mp hu).2.1)
          (div_nonneg (Nat.cast_nonneg _) hEpos.le)
      · rw [Finset.sum_mul]
        refine sum_le_sum fun u hu => ?_
        have hposu : 0 < G.leftDeg u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
        have hnotgood : ¬ (α + η / 2 < T.fractionalVal (meanSimplex (g u))) := fun hlt =>
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hposu, hlt⟩)
        exact mul_le_mul_of_nonneg_left (not_lt.mp hnotgood)
          (div_nonneg (Nat.cast_nonneg _) hEpos.le)
    have hpart :
        (∑ u ∈ Good, (G.leftDeg u : ℝ) / Fintype.card E) +
          (∑ u ∈ (Finset.univ.filter fun u : U => 0 < G.leftDeg u) \ Good,
            (G.leftDeg u : ℝ) / Fintype.card E) = 1 := by
      have hsub : Good ⊆ Finset.univ.filter fun u : U => 0 < G.leftDeg u := fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
      rw [add_comm, Finset.sum_sdiff hsub, hsum_deg_pos]
    have hrest_nn : 0 ≤ ∑ u ∈ Good, (G.leftDeg u : ℝ) / Fintype.card E :=
      sum_nonneg fun u _ => div_nonneg (Nat.cast_nonneg _) hEpos.le
    nlinarith [hval, hsplit, hpart, hα, hη, hrest_nn]
  have hnotable (u : U) (hu : u ∈ Good) :
      ∃ i : Fin R, ε < Cslib.BitString.stableInfluence (1 - ε) i (g u) := by
    by_contra hall
    push Not at hall
    have hmem := (Finset.mem_filter.mp hu).2
    have hle := hsound (g u) (hg_abs u hmem.1) hall
    linarith [hmem.2, herr]
  let lL : U → Fin R := fun u =>
    if hu : u ∈ Good then Classical.choose (hnotable u hu) else ⟨0, hR⟩
  have hlL (u : U) (hu : u ∈ Good) :
      ε < Cslib.BitString.stableInfluence (1 - ε) (lL u) (g u) := by
    simp only [lL, hu, ↓reduceDIte]
    exact Classical.choose_spec (hnotable u hu)
  let C2 (w : W) : Finset (Fin R) :=
    Finset.univ.filter fun j : Fin R => ε / 2 ≤ Cslib.BitString.stableInfluence (1 - ε) j (f w)
  have hC2_card (w : W) : ((C2 w).card : ℝ) ≤ 2 / ε ^ 2 := by
    have hcap := Cslib.BitString.mul_card_filter_le_stableInfluence_signVal_le_one
      hε0.le hε1 (ε / 2) (fun z => F (w, z))
    have hpos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    rw [le_div_iff₀ hpos]
    change ε * (ε / 2) * ((C2 w).card : ℝ) ≤ 1 at hcap
    linarith
  have hgood_edges (u : U) (hu : u ∈ Good) :
      (ε / 2) * (G.leftDeg u : ℝ) ≤
        (#(G.leftInc u |>.filter fun e => G.perm e (lL u) ∈ C2 (G.right e)) : ℝ) := by
    have hdeg_pos : 0 < G.leftDeg u := (Finset.mem_filter.mp hu).2.1
    have hne : (G.leftInc u).Nonempty := Finset.card_pos.mp hdeg_pos
    have hjens :
        ε < 𝔼 e ∈ G.leftInc u, Cslib.BitString.stableInfluence (1 - ε) (G.perm e (lL u))
          (f (G.right e)) := by
      have h1 := hlL u hu
      have h2 := stableInfluence_expect_le (sub_nonneg.mpr hε1) hne (lL u)
        (fun e z => f (G.right e) (fun l => z ((G.perm e).symm l)))
      have h3 :
          𝔼 e ∈ G.leftInc u,
              Cslib.BitString.stableInfluence (1 - ε) (lL u)
                (fun z => f (G.right e) (fun l => z ((G.perm e).symm l))) =
            𝔼 e ∈ G.leftInc u,
              Cslib.BitString.stableInfluence (1 - ε) (G.perm e (lL u)) (f (G.right e)) := by
        refine Finset.expect_congr rfl fun e _ => ?_
        exact stableInfluence_comp_perm (1 - ε) (G.perm e) (lL u) (f (G.right e))
      exact h1.trans_le (h2.trans_eq h3)
    rw [Finset.expect_eq_sum_div_card] at hjens
    have hdeg_real_pos : (0 : ℝ) < (G.leftInc u).card := Nat.cast_pos.mpr hdeg_pos
    rw [lt_div_iff₀ hdeg_real_pos] at hjens
    let matchE : Finset E := G.leftInc u |>.filter fun e => G.perm e (lL u) ∈ C2 (G.right e)
    have hsub : matchE ⊆ G.leftInc u := Finset.filter_subset _ _
    have hupper :
        ∑ e ∈ G.leftInc u,
          Cslib.BitString.stableInfluence (1 - ε) (G.perm e (lL u)) (f (G.right e)) ≤
          (matchE.card : ℝ) * 1 + ((G.leftInc u \ matchE).card : ℝ) * (ε / 2) := by
      rw [← Finset.sum_sdiff hsub, add_comm]
      refine add_le_add ?_ ?_
      · calc ∑ e ∈ matchE,
              Cslib.BitString.stableInfluence (1 - ε) (G.perm e (lL u)) (f (G.right e))
            ≤ ∑ _ ∈ matchE, (1 : ℝ) := sum_le_sum fun e _ =>
              stableInfluence_le_one_of_abs_le_one (sub_nonneg.mpr hε1) (by linarith) _
                (hf_abs _)
          _ = (matchE.card : ℝ) * 1 := by simp
      · calc ∑ e ∈ G.leftInc u \ matchE,
              Cslib.BitString.stableInfluence (1 - ε) (G.perm e (lL u)) (f (G.right e))
            ≤ ∑ _ ∈ G.leftInc u \ matchE, (ε / 2) := by
              refine sum_le_sum fun e he => ?_
              have hmem := Finset.mem_sdiff.mp he
              have hnotC2 : G.perm e (lL u) ∉ C2 (G.right e) := fun hC =>
                hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hC⟩)
              have hlt : Cslib.BitString.stableInfluence (1 - ε) (G.perm e (lL u)) (f (G.right e)) <
                  ε / 2 := by
                by_contra hge
                exact hnotC2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
              exact hlt.le
          _ = ((G.leftInc u \ matchE).card : ℝ) * (ε / 2) := by simp
    have hcard_le : ((G.leftInc u \ matchE).card : ℝ) ≤ (G.leftInc u).card := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have hdeg_eq : (G.leftDeg u : ℝ) = ((G.leftInc u).card : ℝ) := rfl
    rw [hdeg_eq]
    nlinarith [hjens, hupper, hcard_le, hε0]
  let M (w : W) : Finset E :=
    Finset.univ.filter fun e : E =>
      G.left e ∈ Good ∧ G.right e = w ∧ G.perm e (lL (G.left e)) ∈ C2 w
  have hpigeon (w : W) :
      ∃ j : Fin R, (ε ^ 2 / 2) * (M w).card ≤
        (#(M w |>.filter fun e => G.perm e (lL (G.left e)) = j) : ℝ) := by
    by_cases hne : (M w).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      have hC2_ne : (C2 w).Nonempty :=
        ⟨G.perm e₀ (lL (G.left e₀)), (Finset.mem_filter.mp he₀).2.2.2⟩
      have hfib :
          (M w).card =
            ∑ j ∈ C2 w, #(M w |>.filter fun e => G.perm e (lL (G.left e)) = j) :=
        Finset.card_eq_sum_card_fiberwise (f := fun e => G.perm e (lL (G.left e)))
          fun e he => (Finset.mem_filter.mp he).2.2.2
      obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup' hC2_ne
        (fun j : Fin R => #(M w |>.filter fun e => G.perm e (lL (G.left e)) = j))
      have hcard_le :
          ((M w).card : ℝ) ≤
            ((C2 w).card : ℝ) * (#(M w |>.filter fun e => G.perm e (lL (G.left e)) = j) : ℝ) := by
        have hnat :
            (M w).card ≤
              (C2 w).card * #(M w |>.filter fun e => G.perm e (lL (G.left e)) = j) := by
          rw [hfib]
          calc ∑ j' ∈ C2 w, #(M w |>.filter fun e => G.perm e (lL (G.left e)) = j')
              ≤ ∑ _ ∈ C2 w, #(M w |>.filter fun e => G.perm e (lL (G.left e)) = j) :=
                sum_le_sum fun j' hj' => by
                  rw [← hjmax]
                  exact Finset.le_sup'
                    (f := fun j : Fin R => #(M w |>.filter fun e => G.perm e (lL (G.left e)) = j))
                    hj'
            _ = (C2 w).card * #(M w |>.filter fun e => G.perm e (lL (G.left e)) = j) := by simp
        exact_mod_cast hnat
      refine ⟨j, ?_⟩
      have hbound : ((C2 w).card : ℝ) ≤ 2 / ε ^ 2 := hC2_card w
      have hε2pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
      have hcnt_nn : (0 : ℝ) ≤ #(M w |>.filter fun e => G.perm e (lL (G.left e)) = j) :=
        Nat.cast_nonneg _
      have h1 : ((M w).card : ℝ) ≤
          (2 / ε ^ 2) * (#(M w |>.filter fun e => G.perm e (lL (G.left e)) = j) : ℝ) :=
        hcard_le.trans (mul_le_mul_of_nonneg_right hbound hcnt_nn)
      have h2 : (ε ^ 2 / 2) * (2 / ε ^ 2) = 1 := by field_simp [hε2pos.ne']
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ ε ^ 2 / 2 by positivity), h2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨⟨0, hR⟩, by simp [hne]⟩
  let lR : W → Fin R := fun w => Classical.choose (hpigeon w)
  have hlR (w : W) :
      (ε ^ 2 / 2) * (M w).card ≤
        (#(M w |>.filter fun e => G.perm e (lL (G.left e)) = lR w) : ℝ) :=
    Classical.choose_spec (hpigeon w)
  refine ⟨lL, lR, ?_⟩
  unfold BipartiteUniqueGame.satFrac
  rw [le_div_iff₀ hEpos]
  have hsat_ge :
      ∑ w : W, (#(M w |>.filter fun e => G.perm e (lL (G.left e)) = lR w) : ℝ) ≤
        (#(Finset.univ.filter fun e : E => G.perm e (lL (G.left e)) = lR (G.right e)) : ℝ) := by
    rw [← Nat.cast_sum]
    refine Nat.cast_le.mpr ?_
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun e : E => G.perm e (lL (G.left e)) = lR (G.right e))
      (t := (Finset.univ : Finset W)) (f := G.right) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine sum_le_sum fun w _ => Finset.card_le_card fun e he => ?_
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨by rw [he.1.2.1]; exact he.2, he.1.2.1⟩
  have hsum_M :
      ∑ w : W, ((M w).card : ℝ) =
        ∑ u ∈ Good, (#(G.leftInc u |>.filter fun e => G.perm e (lL u) ∈ C2 (G.right e)) : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    congr 1
    let allM : Finset E := Finset.univ.filter fun e : E =>
      G.left e ∈ Good ∧ G.perm e (lL (G.left e)) ∈ C2 (G.right e)
    have h1 : allM.card = ∑ w : W, (M w).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := allM) (t := (Finset.univ : Finset W))
        (f := G.right) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine sum_congr rfl fun w _ => congrArg Finset.card ?_
      ext e
      simp only [allM, M, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hG, hC⟩, hw⟩
        exact ⟨hG, hw, by rwa [← hw]⟩
      · rintro ⟨hG, hw, hC⟩
        exact ⟨⟨hG, by rwa [hw]⟩, hw⟩
    have h2 :
        allM.card =
          ∑ u ∈ Good, #(G.leftInc u |>.filter fun e => G.perm e (lL u) ∈ C2 (G.right e)) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := allM) (t := Good)
        (f := G.left) (fun e he => (Finset.mem_filter.mp he).2.1)
      rw [hfib]
      refine sum_congr rfl fun u hu => congrArg Finset.card ?_
      ext e
      simp only [allM, BipartiteUniqueGame.leftInc, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hC⟩, hu'⟩
        exact ⟨hu', by rwa [← hu']⟩
      · rintro ⟨hu', hC⟩
        exact ⟨⟨by rwa [hu'], by rwa [hu']⟩, hu'⟩
    exact h1.symm.trans h2
  have hsum_good_deg : (η / 2) * Fintype.card E ≤ ∑ u ∈ Good, (G.leftDeg u : ℝ) := by
    rw [← Finset.sum_div, le_div_iff₀ hEpos] at hgood_mass
    exact hgood_mass
  calc η * ε ^ 3 / 8 * Fintype.card E
      = (ε ^ 2 / 2) * ((ε / 2) * ((η / 2) * Fintype.card E)) := by ring
    _ ≤ (ε ^ 2 / 2) * ((ε / 2) * ∑ u ∈ Good, (G.leftDeg u : ℝ)) := by
        gcongr
    _ = (ε ^ 2 / 2) * ∑ u ∈ Good, (ε / 2) * (G.leftDeg u : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (ε ^ 2 / 2) * ∑ u ∈ Good,
          (#(G.leftInc u |>.filter fun e => G.perm e (lL u) ∈ C2 (G.right e)) : ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => hgood_edges u hu) (by positivity)
    _ = (ε ^ 2 / 2) * ∑ w : W, ((M w).card : ℝ) := by rw [hsum_M]
    _ = ∑ w : W, (ε ^ 2 / 2) * ((M w).card : ℝ) := Finset.mul_sum ..
    _ ≤ ∑ w : W, (#(M w |>.filter fun e => G.perm e (lL (G.left e)) = lR w) : ℝ) :=
        sum_le_sum fun w _ => hlR w
    _ ≤ _ := hsat_ge

/-- Contrapositive form: if `G.opt < η * ε ^ 3 / 8`, then `(ugReduction G T).opt ≤ α + η`. -/
theorem ugReduction_opt_le_of_ugOpt_lt {U W E τ : Type*} {R k : ℕ}
    [Fintype U] [DecidableEq U] [Finite W] [Fintype E] [Nonempty E] [Fintype τ]
    (hR : 0 < R) (G : BipartiteUniqueGame U W E (Fin R))
    {T : MaxKCSP (Fin R → Bool) Bool τ k} (hT : T.IsNormalized)
    {α ε err η : ℝ} (hα : 0 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (herr : err ≤ η / 2)
    (hsound : ∀ g : (Fin R → Bool) → ℝ, (∀ x, |g x| ≤ 1) →
      (∀ i : Fin R, Cslib.BitString.stableInfluence (1 - ε) i g ≤ ε) →
      T.fractionalVal (meanSimplex g) ≤ α + err)
    (hopt : G.opt < η * ε ^ 3 / 8) :
    (ugReduction G T).opt ≤ α + η := by
  refine MaxKCSP.opt_le_of_forall fun F => ?_
  by_contra hgt
  obtain ⟨lL, lR, hsat⟩ := ugReduction_soundness_bool hR G hT hα hε0 hε1 hη herr hsound
    (not_le.mp hgt)
  linarith [G.satFrac_le_opt lL lR]

/-- **Loopless one-sided UG soundness decoding**: on a loopless Unique Game (`U = W`,
`∀ e, left e ≠ right e`), any assignment achieving value `> α + η` on `ugReduction G T` yields a
one-sided labeling `σ` satisfying at least `η * ε ^ 3 / 32` of its edges. -/
theorem ugReduction_soundness_loopless {V E τ : Type*} {R k : ℕ}
    [Fintype V] [DecidableEq V] [Fintype E] [Nonempty E] [Fintype τ]
    (hR : 0 < R) (G : BipartiteUniqueGame V V E (Fin R)) (hloop : ∀ e : E, G.left e ≠ G.right e)
    {T : MaxKCSP (Fin R → Bool) Bool τ k} (hT : T.IsNormalized)
    {α ε err η : ℝ} (hα : 0 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (herr : err ≤ η / 2)
    (hsound : ∀ g : (Fin R → Bool) → ℝ, (∀ x, |g x| ≤ 1) →
      (∀ i : Fin R, Cslib.BitString.stableInfluence (1 - ε) i g ≤ ε) →
      T.fractionalVal (meanSimplex g) ≤ α + err)
    {F : V × (Fin R → Bool) → Bool} (hval : α + η < (ugReduction G T).val F) :
    ∃ σ : V → Fin R, η * ε ^ 3 / 32 ≤ G.satFrac σ σ := by
  obtain ⟨lL, lR, hsat⟩ := ugReduction_soundness_bool hR G hT hα hε0 hε1 hη herr hsound hval
  obtain ⟨σ, hσ⟩ := G.exists_oneSided_satFrac_ge_quarter hloop lL lR
  exact ⟨σ, by linarith⟩

/-! ### : Basic-SDP Integrality Gap Transfer & Concrete `DictatorVsNoNotables` Bridge -/

/-- **Basic-SDP-to-UG Completeness & Soundness Gap Transfer**:
composing a bipartite Unique Game `G` with the canonical noisy dictator test `S.dictatorTest η R`
derived from a Basic SDP solution `S` transfers:
1. Completeness: UG value `≥ 1 - εUG` implies reduced CSP optimum `≥ S.sdpVal - k * (η + εUG)`.
2. Soundness: low-influence soundness `α + err` (`err ≤ δ / 2`) of `S.dictatorTest η R` and
   UG value `< δ * ε ^ 3 / 8` imply reduced CSP optimum `≤ α + δ`. -/
theorem ugReduction_of_basicSDP_gap {V ι F U W E : Type*} {R k : ℕ}
    [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fintype U] [DecidableEq U] [Finite W] [Fintype E] [Nonempty E]
    (hR : 0 < R) {I : MaxKCSP V Bool ι k} (hI : I.IsNormalized)
    (S : BasicSDPSolution I F) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (G : BipartiteUniqueGame U W E (Fin R)) :
    (∀ εUG : ℝ, 1 - εUG ≤ G.opt →
      S.sdpVal - (k : ℝ) * (η + εUG) ≤ (ugReduction G (S.dictatorTest η R)).opt) ∧
    (∀ {α ε err δ : ℝ}, 0 ≤ α → 0 < ε → ε ≤ 1 → 0 < δ → err ≤ δ / 2 →
      (∀ g : (Fin R → Bool) → ℝ, (∀ x, |g x| ≤ 1) →
        (∀ i : Fin R, Cslib.BitString.stableInfluence (1 - ε) i g ≤ ε) →
        (S.dictatorTest η R).fractionalVal (meanSimplex g) ≤ α + err) →
      G.opt < δ * ε ^ 3 / 8 →
      (ugReduction G (S.dictatorTest η R)).opt ≤ α + δ) := by
  have hT := S.isNormalized_dictatorTest hI hη0 hη1 R
  constructor
  · intro εUG hG
    have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    obtain ⟨lL, lR, hsat⟩ := G.exists_satFrac_eq_opt
    have hcomp := ugReduction_completeness G hT
      (c := S.sdpVal - (k : ℝ) * η)
      (fun t => S.le_val_dictatorTest_dictator hI hη0 hη1 R t) lL lR
    have hopt := (ugReduction G (S.dictatorTest η R)).val_le_opt (fun p => p.2 (lR p.1))
    have hbound : S.sdpVal - (k : ℝ) * (η + εUG) ≤
        S.sdpVal - (k : ℝ) * η - (k : ℝ) * (1 - G.satFrac lL lR) := by
      have h1 : 1 - G.satFrac lL lR ≤ εUG := by linarith
      have h2 : (k : ℝ) * (1 - G.satFrac lL lR) ≤ (k : ℝ) * εUG :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      linarith
    exact hbound.trans (hcomp.trans hopt)
  · intro α ε err δ hα hε0 hε1 hδ herr hsound hG
    exact ugReduction_opt_le_of_ugOpt_lt hR G hT hα hε0 hε1 hδ herr hsound hG

/-- Helper expressing `List.countP` as a real sum over `Fin L.length`. -/
private theorem list_countP_eq_sum_fin {α : Type*} (L : List α) (p : α → Bool) :
    (L.countP p : ℝ) = ∑ i : Fin L.length, if p (L.get i) then (1 : ℝ) else 0 := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    rw [List.countP_cons]
    have hsum :
        (∑ i : Fin (c :: cs).length, if p ((c :: cs).get i) then (1 : ℝ) else 0) =
          (if p c then (1 : ℝ) else 0) +
            ∑ i : Fin cs.length, if p (cs.get i) then (1 : ℝ) else 0 :=
      Fin.sum_univ_succ fun i : Fin (cs.length + 1) =>
        if p ((c :: cs).get i) then (1 : ℝ) else 0
    rw [hsum, ← ih]
    cases p c <;> simp [add_comm]

/-- Embed a fixed-arity Boolean `Cslib.Logic.PL.CSP` instance into `MaxKCSP`. -/
@[expose] noncomputable def MaxKCSP.ofBooleanCSP {Rel V : Type*}
    (sem : Rel → List Bool → Bool) (F : Cslib.Logic.PL.CSP Rel V) (k : ℕ)
    (hk : ∀ c ∈ F, c.scope.length = k) : MaxKCSP V Bool (Fin F.length) k where
  scope i r := (F.get i).scope.get (r.cast (hk _ (List.get_mem F i)).symm)
  payoff i α := if sem (F.get i).rel (List.ofFn α) then 1 else 0
  weight _ := (F.length : ℝ)⁻¹

theorem MaxKCSP.isNormalized_ofBooleanCSP {Rel V : Type*}
    (sem : Rel → List Bool → Bool) {F : Cslib.Logic.PL.CSP Rel V} (hF : F ≠ []) (k : ℕ)
    (hk : ∀ c ∈ F, c.scope.length = k) :
    (MaxKCSP.ofBooleanCSP sem F k hk).IsNormalized := by
  refine ⟨⟨fun _ => by dsimp only [ofBooleanCSP]; positivity, ?_⟩, fun _ _ => ?_⟩
  · have hlen : (F.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hF).ne'
    simp [ofBooleanCSP, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hlen]
  · dsimp only [ofBooleanCSP]
    split_ifs <;> norm_num

theorem MaxKCSP.val_ofBooleanCSP {Rel V : Type*}
    (sem : Rel → List Bool → Bool) {F : Cslib.Logic.PL.CSP Rel V} (hF : F ≠ []) (k : ℕ)
    (hk : ∀ c ∈ F, c.scope.length = k) (σ : V → Bool) :
    (MaxKCSP.ofBooleanCSP sem F k hk).val σ = F.satFraction sem σ := by
  rw [Cslib.Logic.PL.CSP.satFraction_of_ne_nil sem σ hF]
  dsimp only [val, ofBooleanCSP]
  rw [← Finset.mul_sum, inv_mul_eq_div]
  congr 1
  rw [list_countP_eq_sum_fin]
  refine sum_congr rfl fun i _ => ?_
  have hlist :
      List.ofFn (fun r : Fin k => σ ((F.get i).scope.get (r.cast (hk _ (List.get_mem F i)).symm))) =
        (F.get i).scope.map σ := by
    refine List.ext_getElem ?_ fun j hj1 hj2 => by simp
    simpa [List.get_eq_getElem] using (hk _ (List.get_mem F i)).symm
  rw [Cslib.Logic.PL.Constraint.eval, hlist]

theorem MaxKCSP.fractionalVal_ofBooleanCSP {Rel V : Type*}
    (sem : Rel → List Bool → Bool) {F : Cslib.Logic.PL.CSP Rel V} (hF : F ≠ []) (k : ℕ)
    (hk : ∀ c ∈ F, c.scope.length = k) (g : V → ℝ) :
    (MaxKCSP.ofBooleanCSP sem F k hk).fractionalVal (meanSimplex g) =
      F.expectedSatFraction sem g := by
  rw [Cslib.Logic.PL.CSP.expectedSatFraction_of_ne_nil sem g hF]
  dsimp only [fractionalVal, ofBooleanCSP]
  rw [← Finset.mul_sum, inv_mul_eq_div]
  congr 1
  have hlist_sum :
      (F.map (Cslib.Logic.PL.Constraint.satProb sem g)).sum =
        ∑ i : Fin F.length, (F.get i).satProb sem g := by
    rw [← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 => by simp
  rw [hlist_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Cslib.Logic.PL.Constraint.satProb_def]
  let eIdx : Fin k ≃ Fin (F.get i).scope.length := finCongr (hk _ (List.get_mem F i)).symm
  let eFun : (Fin k → Bool) ≃ (Fin (F.get i).scope.length → Bool) :=
    Equiv.arrowCongr eIdx (Equiv.refl Bool)
  refine Fintype.sum_equiv eFun _ _ fun α => ?_
  congr 1
  · rw [Cslib.BitString.meanWeight_def]
    refine Fintype.prod_equiv eIdx _ _ fun r => ?_
    simp [meanSimplex, eFun, eIdx, Equiv.arrowCongr]
  · have hlist : List.ofFn α = List.ofFn (eFun α) := by
      refine List.ext_getElem ?_ fun j hj1 hj2 => by simp [eFun, eIdx, Equiv.arrowCongr]
      simpa [List.get_eq_getElem] using (hk _ (List.get_mem F i)).symm
    rw [hlist]

/-- **Bridge from `Cslib.Logic.PL.CSP.IsDictatorVsNoNotables` to Unique Games Gap Transfer**:
every fixed-arity `(α, β)`-Dictator-vs.-No-Notables test yields universal UG parameters
`εUG, δUG > 0` (independent of `R`) reducing `(1 - εUG)` vs `< δUG` bipartite Unique Games to
`(β - δ)` vs `(α + δ)` `Max-k-CSP` instances. -/
theorem ugReduction_of_isDictatorVsNoNotables {Rel : Type*} {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool} {α β : ℝ} {T : ∀ n : ℕ, Cslib.Logic.PL.CSP Rel (Fin n → Bool)}
    {k : ℕ} (hT : Cslib.Logic.PL.CSP.IsDictatorVsNoNotables arity sem α β T)
    (harity : ∀ r : Rel, arity r = k) (hne : ∀ R : ℕ, 0 < R → T R ≠ [])
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ εUG δUG : ℝ, 0 < εUG ∧ 0 < δUG ∧
      ∀ (R : ℕ) (hR : 0 < R) {U W E : Type*} [Fintype U] [DecidableEq U]
        [Finite W] [Fintype E] [Nonempty E]
        (G : BipartiteUniqueGame U W E (Fin R)),
        let hk : ∀ c ∈ T R, c.scope.length = k := fun c hc =>
          (hT.wellFormed R hR c hc).trans (harity c.rel)
        (1 - εUG ≤ G.opt →
          β - δ ≤ (ugReduction G (MaxKCSP.ofBooleanCSP sem (T R) k hk)).opt) ∧
        (G.opt < δUG →
          (ugReduction G (MaxKCSP.ofBooleanCSP sem (T R) k hk)).opt ≤ α + δ) := by
  obtain ⟨err, herr_lim, hsound⟩ := hT.exists_error
  have hev := (Metric.tendsto_nhds.mp herr_lim) (δ / 2) (half_pos hδ)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr_sub⟩ := hev
  let ε : ℝ := min (min (r / 2) 1) (1 / 2)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_lt_r : ε < r := by
    have h1 : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have herr_le : err ε ≤ δ / 2 := by
    have hmem : ε ∈ Metric.ball 0 r ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, hε0⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact hε_lt_r
    have hdist : dist (err ε) 0 < δ / 2 := hr_sub hmem
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  let εUG : ℝ := δ / (k + 1 : ℝ)
  let δUG : ℝ := δ * ε ^ 3 / 8
  refine ⟨εUG, δUG, by positivity, by positivity, ?_⟩
  intro R hR U W E _ _ _ _ _ G
  dsimp only
  let hk : ∀ c ∈ T R, c.scope.length = k := fun c hc =>
    (hT.wellFormed R hR c hc).trans (harity c.rel)
  let T' := MaxKCSP.ofBooleanCSP sem (T R) k hk
  have hT' : T'.IsNormalized := MaxKCSP.isNormalized_ofBooleanCSP sem (hne R hR) k hk
  constructor
  · intro hG
    have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    obtain ⟨lL, lR, hsat⟩ := G.exists_satFrac_eq_opt
    have hdict (t : Fin R) : β ≤ T'.val (fun z => z t) := by
      rw [MaxKCSP.val_ofBooleanCSP sem (hne R hR) k hk]
      exact hT.le_satFraction_dictator R t
    have hcomp := ugReduction_completeness G hT' hdict lL lR
    have hopt := (ugReduction G T').val_le_opt (fun p => p.2 (lR p.1))
    have hk_le : (k : ℝ) * (1 - G.satFrac lL lR) ≤ δ := by
      have h1 : 1 - G.satFrac lL lR ≤ εUG := by linarith
      calc (k : ℝ) * (1 - G.satFrac lL lR)
          ≤ (k : ℝ) * εUG := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        _ = ((k : ℝ) / (k + 1 : ℝ)) * δ := by dsimp only [εUG]; ring
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity : (0 : ℝ) < k + 1)).mpr (by linarith)) hδ.le
        _ = δ := one_mul δ
    linarith
  · intro hG
    refine ugReduction_opt_le_of_ugOpt_lt hR G hT' hT.pos.le hε0 hε1 hδ herr_le
      (fun g hg hinf => ?_) hG
    rw [MaxKCSP.fractionalVal_ofBooleanCSP sem (hne R hR) k hk]
    exact hsound ε hε0 hε1 R hR g hg hinf

/-- **Concrete End-to-End Instantiation**: applying `ugReduction_of_isDictatorVsNoNotables` to
the noisy `3`-variable parity test (`Cslib.Logic.PL.CSP.hastadTest`) with flip rate `a / q`
(`0 < a`, `2 * a < q`) gives concrete UG-to-`Max-3-LIN` gap transfer `(1 - a / q - δ)` vs
`(1 / 2 + δ)` with zero unproved hypotheses. -/
theorem ugReduction_hastad_gap {a q : ℕ} (ha : 0 < a) (h2a : 2 * a < q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ εUG δUG : ℝ, 0 < εUG ∧ 0 < δUG ∧
      ∀ (R : ℕ) (_hR : 0 < R) {U W E : Type*} [Fintype U] [DecidableEq U]
        [Finite W] [Fintype E] [Nonempty E]
        (G : BipartiteUniqueGame U W E (Fin R)),
        let hk : ∀ c ∈ Cslib.Logic.PL.CSP.hastadTest a q R, c.scope.length = 3 := fun c hc =>
          Cslib.Logic.PL.CSP.wellFormed_hastadTest a q R c hc
        (1 - εUG ≤ G.opt →
          (1 - (a : ℝ) / q) - δ ≤
            (ugReduction G
              (MaxKCSP.ofBooleanCSP Cslib.Logic.PL.CSP.paritySem
                (Cslib.Logic.PL.CSP.hastadTest a q R) 3 hk)).opt) ∧
        (G.opt < δUG →
          (ugReduction G
            (MaxKCSP.ofBooleanCSP Cslib.Logic.PL.CSP.paritySem
              (Cslib.Logic.PL.CSP.hastadTest a q R) 3 hk)).opt ≤ 1 / 2 + δ) := by
  have hne (R : ℕ) (_ : 0 < R) : Cslib.Logic.PL.CSP.hastadTest a q R ≠ [] := by
    intro hemp
    have hq : 0 < q := by omega
    have hmem :
        Cslib.Logic.PL.CSP.hastadCheck a (fun _ : Fin R => false)
          (fun _ : Fin R => false) false (fun _ : Fin R => (⟨0, hq⟩ : Fin q)) ∈
        Cslib.Logic.PL.CSP.hastadTest a q R :=
      Cslib.Logic.PL.CSP.mem_hastadTest.mpr ⟨_, _, _, _, rfl⟩
    rw [hemp] at hmem
    exact List.not_mem_nil hmem
  exact ugReduction_of_isDictatorVsNoNotables
    (Cslib.Logic.PL.CSP.isDictatorVsNoNotables_hastadTest ha h2a)
    (fun _ => rfl) hne hδ

end Cslib.Complexity.Approximation
