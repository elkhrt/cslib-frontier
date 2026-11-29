/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Corruption
public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.Computability.Communication.Nondeterministic.ExtensionComplexity
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Correlation
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Cut
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Reduction
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.StableSet
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.TSP
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Foundations.Combinatorics.PowersetTail
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytope extended formulations, hyperplane separation, and lower bounds

This module develops the geometric and combinatorial theory of linear extended formulations of
convex polytopes on top of `IsExtendedFormulation`, `extensionComplexity`, `Matrix.slackMatrix`,
and `Matrix.nonnegRank`.

## Main definitions

* `Cslib.Polytopes.PolyhedronDesc`: an explicit linear inequality and equation description of a
  polyhedron `{z | C *ᵥ z ≤ d ∧ C' *ᵥ z = d'}`.
* `Cslib.Polytopes.IsLinearExtension`, `Cslib.Polytopes.HasLinearExtension`,
  `Cslib.Polytopes.linearExtensionComplexity`: geometric linear extended formulations `P = π '' Q`
  of a set `P` as the linear projection of a polyhedron `Q`, measured by the number of inequalities
  of `Q`.
* `Cslib.Polytopes.IsRectangleCorrupted`: weighted rectangle-corruption condition on a nonnegative
  matrix with respect to a threshold `τ` and zero entries.
* `Cslib.Polytopes.standardSimplex`, `Cslib.Polytopes.unitHypercube`,
  `Cslib.Polytopes.crossPolytope`: canonical polytopes in `ι → K`, with their vertex/inequality
  descriptions (`simplexVertex`, `simplexMatrix`, `simplexRhs`, `cubeVertex`, `cubeMatrix`,
  `cubeRhs`, `crossVertex`, `crossMatrix`) and an explicit `2 * |ι|`-inequality geometric
  extension (`crossExtensionDesc`, `crossExtensionProj`).
* `Cslib.Polytopes.disjMatrix`, `Cslib.Polytopes.uniqueInterWeight₀`,
  `Cslib.Polytopes.uniqueInterWeight₁`: the `0/1` disjointness matrix and balanced
  disjoint-versus-unique-intersection partition weights.

## Main results

* `Cslib.Polytopes.hasLinearExtension_iff_hasExtendedFormulation`,
  `Cslib.Polytopes.linearExtensionComplexity_eq_extensionComplexity`: exact equivalence between
  geometric linear projections `P = π '' Q` and lifted inequality/equation systems.
* `Cslib.Polytopes.linearExtensionComplexity_eq_nonnegRank_slackMatrix`,
  `Cslib.Polytopes.hasLinearExtension_iff_nonnegRank_slackMatrix_le`: Yannakakis's factorization
  theorem equating geometric linear extension complexity to the nonnegative rank of the slack
  matrix.
* `Cslib.Polytopes.extensionComplexity_inter_le`, `Cslib.Polytopes.extensionComplexity_prod_le`:
  subadditivity of extension complexity under intersections and Cartesian products.
* `Cslib.Polytopes.rank_slackMatrix_le_card_add_one`,
  `Cslib.Polytopes.card_le_rank_sq_of_isFoolingSet`,
  `Cslib.Polytopes.card_le_dim_add_one_sq_of_slackMatrix_foolingSet`: the quadratic dimension
  barrier `(d + 1)²` on fooling sets of polytope slack matrices.
* `Cslib.Polytopes.hyperplaneSeparation_support_bound`,
  `Cslib.Polytopes.hyperplaneSeparation_bound`,
  `Cslib.Polytopes.approxNonnegRank_hyperplaneSeparation`: hyperplane separation lower bounds on
  exact and entrywise approximate nonnegative rank and extension complexity.
* `Cslib.Polytopes.rectangleCorruption_nonnegRank`,
  `Cslib.Polytopes.rectangleCorruption_extensionComplexity`,
  `Cslib.Polytopes.rectangleCorruption_of_corrupted`: rectangle-corruption lower bounds on
  nonnegative rank and extension complexity, including a bridge from
  `Cslib.Communication.Corrupted`.
* `Cslib.Polytopes.extensionComplexity_standardSimplex`,
  `Cslib.Polytopes.extensionComplexity_unitHypercube`,
  `Cslib.Polytopes.extensionComplexity_crossPolytope`,
  `Cslib.Polytopes.isLinearExtension_crossPolytope`: exact extension complexities `|ι| + 1`,
  `2 * |ι|`, and `2 * |ι|` (exponentially below the `2 ^ |ι|` facets of the cross-polytope),
  together with an explicit `2 * |ι|`-inequality geometric projection `P = π(Q)`.
* `Cslib.Polytopes.uniqueInter_rectangleCorruption`,
  `Cslib.Polytopes.corrPolytope_rectangleCorruption_lowerBound`,
  `Cslib.Polytopes.corrSlackMatrix_approxNonnegRank_lowerBound`,
  `Cslib.Polytopes.disjMatrix_approxNonnegRank_lowerBound`,
  `Cslib.Polytopes.cutPolytope_rectangleCorruption_lowerBound`,
  `Cslib.Polytopes.stabPolytope_rectangleCorruption_lowerBound`,
  `Cslib.Polytopes.tspPolytope_rectangleCorruption_lowerBound`: exponential lower bounds via
  rectangle corruption for combinatorial polytopes and approximate nonnegative rank.
-/

public section

namespace Cslib.Polytopes

open Matrix Finset

/-! ### Geometric linear extended formulations `P = π(Q)` -/

section GeometricExtensions

/-- A polyhedron in `κ → K` described by `σ`-indexed linear inequalities `ineqMatrix *ᵥ z ≤ ineqRhs`
and `τ`-indexed linear equations `eqMatrix *ᵥ z = eqRhs`. -/
structure PolyhedronDesc (K κ σ τ : Type*) where
  /-- Matrix of linear inequality constraints. -/
  ineqMatrix : Matrix σ κ K
  /-- Right-hand side vector of linear inequality constraints. -/
  ineqRhs : σ → K
  /-- Matrix of linear equality constraints. -/
  eqMatrix : Matrix τ κ K
  /-- Right-hand side vector of linear equality constraints. -/
  eqRhs : τ → K

/-- The feasible set `{z | C *ᵥ z ≤ d ∧ C' *ᵥ z = d'}` defined by a polyhedron description. -/
@[expose] def PolyhedronDesc.toSet {K κ σ τ : Type*} [Semiring K] [PartialOrder K] [Fintype κ]
    (Q : PolyhedronDesc K κ σ τ) : Set (κ → K) :=
  {z | Q.ineqMatrix *ᵥ z ≤ Q.ineqRhs ∧ Q.eqMatrix *ᵥ z = Q.eqRhs}

/-- A linear map `π : (κ → K) →ₗ[K] (ι → K)` and polyhedron `Q` form a **linear extended
formulation** (`P = π(Q)`) of `P ⊆ ι → K` when `π '' Q.toSet = P`. Its size is `|σ|`, the number of
inequalities of `Q`. -/
@[expose] def IsLinearExtension {K ι κ σ τ : Type*} [Semiring K] [PartialOrder K] [Fintype κ]
    (P : Set (ι → K)) (Q : PolyhedronDesc K κ σ τ) (π : (κ → K) →ₗ[K] (ι → K)) : Prop :=
  π '' Q.toSet = P

/-- `P` admits a geometric linear extended formulation `P = π(Q)` with `r` inequalities (and
arbitrarily many lifted coordinates and linear equations). -/
@[expose] def HasLinearExtension {K ι : Type*} [Semiring K] [PartialOrder K]
    (P : Set (ι → K)) (r : ℕ) : Prop :=
  ∃ (d e : ℕ) (Q : PolyhedronDesc K (Fin d) (Fin r) (Fin e))
    (π : (Fin d → K) →ₗ[K] (ι → K)), IsLinearExtension P Q π

/-- The geometric linear extension complexity of `P`: the least number of inequalities in a
polyhedron `Q` that projects linearly onto `P`, or `⊤` if none exists. -/
noncomputable def linearExtensionComplexity {K ι : Type*} [Semiring K] [PartialOrder K]
    (P : Set (ι → K)) : ℕ∞ :=
  ⨅ r : {r : ℕ // HasLinearExtension P r}, (r.1 : ℕ∞)

variable {K ι : Type*} [CommRing K] [PartialOrder K] [Fintype ι]

/-- An extended formulation in lifted-variable form yields a geometric linear projection `P = π(Q)`
with the same number of inequalities. -/
theorem HasExtendedFormulation.hasLinearExtension {P : Set (ι → K)} {r : ℕ}
    (h : HasExtendedFormulation P r) : HasLinearExtension P r := by
  classical
  obtain ⟨d, e, E, F, g, E', F', g', hEF⟩ := h
  let equiv : (ι ⊕ Fin d) ≃ Fin (Fintype.card ι + d) :=
    (Fintype.equivFin ι).sumCongr (Equiv.refl (Fin d)) |>.trans finSumFinEquiv
  let C : Matrix (Fin r) (Fin (Fintype.card ι + d)) K :=
    (fromCols E F).submatrix id equiv.symm
  let C' : Matrix (Fin e) (Fin (Fintype.card ι + d)) K :=
    (fromCols E' F').submatrix id equiv.symm
  let Q : PolyhedronDesc K (Fin (Fintype.card ι + d)) (Fin r) (Fin e) :=
    ⟨C, g, C', g'⟩
  let π : (Fin (Fintype.card ι + d) → K) →ₗ[K] (ι → K) :=
    LinearMap.funLeft K K (fun i => equiv (.inl i))
  refine ⟨Fintype.card ι + d, e, Q, π, Set.ext fun x => ?_⟩
  rw [Set.mem_image, hEF x]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨fun j => z (equiv (.inr j)), ?_, ?_⟩
    · have h1 : C *ᵥ z = E *ᵥ (π z) + F *ᵥ (fun j => z (equiv (.inr j))) := by
        ext i
        simp only [C, mulVec, dotProduct, submatrix_apply, id_eq, Pi.add_apply]
        rw [← Equiv.sum_comp equiv, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, fromCols_apply_inl, fromCols_apply_inr, π,
          LinearMap.funLeft_apply]
      rwa [← h1]
    · have h2 : C' *ᵥ z = E' *ᵥ (π z) + F' *ᵥ (fun j => z (equiv (.inr j))) := by
        ext i
        simp only [C', mulVec, dotProduct, submatrix_apply, id_eq, Pi.add_apply]
        rw [← Equiv.sum_comp equiv, Fintype.sum_sum_type]
        simp only [Equiv.symm_apply_apply, fromCols_apply_inl, fromCols_apply_inr, π,
          LinearMap.funLeft_apply]
      rwa [← h2]
  · rintro ⟨y, hy1, hy2⟩
    let z : Fin (Fintype.card ι + d) → K := Sum.elim x y ∘ equiv.symm
    have hπz : π z = x := by
      ext i
      simp only [π, z, LinearMap.funLeft_apply, Function.comp_apply, Equiv.symm_apply_apply,
        Sum.elim_inl]
    have hC1 : C *ᵥ z = E *ᵥ x + F *ᵥ y := by
      ext i
      simp only [C, z, mulVec, dotProduct, submatrix_apply, id_eq, Pi.add_apply]
      rw [← Equiv.sum_comp equiv, Fintype.sum_sum_type]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, fromCols_apply_inl,
        fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr]
    have hC2 : C' *ᵥ z = E' *ᵥ x + F' *ᵥ y := by
      ext i
      simp only [C', z, mulVec, dotProduct, submatrix_apply, id_eq, Pi.add_apply]
      rw [← Equiv.sum_comp equiv, Fintype.sum_sum_type]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, fromCols_apply_inl,
        fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr]
    exact ⟨z, ⟨hC1 ▸ hy1, hC2 ▸ hy2⟩, hπz⟩

/-- A geometric linear projection `P = π(Q)` with `r` inequalities yields an extended formulation
of `P` with `r` inequalities. -/
theorem HasLinearExtension.hasExtendedFormulation {P : Set (ι → K)} {r : ℕ}
    (h : HasLinearExtension P r) : HasExtendedFormulation P r := by
  classical
  obtain ⟨d, e, Q, π, hπ⟩ := h
  let hQ : IsExtendedFormulation Q.toSet Q.ineqMatrix (0 : Matrix (Fin r) (Fin 0) K) Q.ineqRhs
      Q.eqMatrix (0 : Matrix (Fin e) (Fin 0) K) Q.eqRhs := fun z =>
    ⟨fun hz => ⟨0, by simpa using hz.1, by simpa using hz.2⟩,
      fun ⟨_, h1, h2⟩ => ⟨by simpa using h1, by simpa using h2⟩⟩
  have himg := hQ.affineImage (LinearMap.toMatrix' π) 0
  have heq : (fun z => LinearMap.toMatrix' π *ᵥ z + 0) '' Q.toSet = P := by
    rw [← hπ]
    refine Set.image_congr fun z _ => ?_
    rw [add_zero, LinearMap.toMatrix'_mulVec]
  rw [heq] at himg
  simpa only [Fintype.card_fin] using himg.hasExtendedFormulation

/-- Geometric linear extensions `P = π(Q)` with `r` inequalities coincide exactly with extended
formulations of size `r`. -/
theorem hasLinearExtension_iff_hasExtendedFormulation {P : Set (ι → K)} {r : ℕ} :
    HasLinearExtension P r ↔ HasExtendedFormulation P r :=
  ⟨HasLinearExtension.hasExtendedFormulation, HasExtendedFormulation.hasLinearExtension⟩

/-- Geometric linear extension complexity coincides with `extensionComplexity`. -/
theorem linearExtensionComplexity_eq_extensionComplexity (P : Set (ι → K)) :
    linearExtensionComplexity P = extensionComplexity P := by
  refine le_antisymm ?_ ?_
  · refine le_extensionComplexity_iff.2 fun r hr => ?_
    exact iInf_le (fun s : {s : ℕ // HasLinearExtension P s} => (s.1 : ℕ∞))
      ⟨r, HasExtendedFormulation.hasLinearExtension hr⟩
  · refine le_iInf fun ⟨r, hr⟩ => ?_
    obtain ⟨_, _, _, _, _, _, _, _, hEF⟩ := hr.hasExtendedFormulation
    simpa only [Fintype.card_fin] using hEF.extensionComplexity_le

/-- **Yannakakis's factorization theorem for geometric linear extensions**: for a nontrivial
polytope `P = {x | A *ᵥ x ≤ b} = conv (range V)`, the minimum number of inequalities in a
polyhedron projecting linearly onto `P` equals the nonnegative rank of its slack matrix. -/
theorem linearExtensionComplexity_eq_nonnegRank_slackMatrix
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {μ ν : Type*} [Finite μ] [Finite ν] {P : Set (ι → F)}
    {A : Matrix μ ι F} {b : μ → F} {V : ν → ι → F}
    (hA : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull F (Set.range V)) (hP : P.Nontrivial) :
    linearExtensionComplexity P = (A.slackMatrix b V).nonnegRank := by
  rw [linearExtensionComplexity_eq_extensionComplexity]
  exact extensionComplexity_eq_nonnegRank_slackMatrix hA hV hP

/-- **Yannakakis's factorization theorem for positive extension size** without a dimension
hypothesis: `P` is the linear projection of a polyhedron with `r > 0` inequalities iff its slack
matrix has nonnegative rank at most `r`. -/
theorem hasLinearExtension_iff_nonnegRank_slackMatrix_le
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {μ ν : Type*} [Finite μ] [Finite ν] {P : Set (ι → F)}
    {A : Matrix μ ι F} {b : μ → F} {V : ν → ι → F}
    (hA : P = {x | A *ᵥ x ≤ b}) (hV : P = convexHull F (Set.range V)) {r : ℕ} (hr : 0 < r) :
    (∃ s ≤ r, HasLinearExtension P s) ↔ (A.slackMatrix b V).nonnegRank ≤ r := by
  rw [← extensionComplexity_le_iff_nonnegRank_slackMatrix_le hA hV hr,
    ← linearExtensionComplexity_eq_extensionComplexity]
  unfold linearExtensionComplexity
  constructor
  · rintro ⟨s, hsr, hs⟩
    exact (iInf_le (fun t : {t : ℕ // HasLinearExtension P t} => (t.1 : ℕ∞)) ⟨s, hs⟩).trans
      (Nat.cast_le.mpr hsr)
  · intro h
    by_contra hnone
    push Not at hnone
    have hlt : (r : ℕ∞) < ⨅ t : {t : ℕ // HasLinearExtension P t}, (t.1 : ℕ∞) := by
      refine lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self r)) ?_
      refine le_iInf fun ⟨s, hs⟩ => ?_
      have : r < s := by
        by_contra hle
        exact hnone s (Nat.le_of_not_lt hle) hs
      exact_mod_cast this
    exact not_lt_of_ge h hlt

/-- Intersecting two sets adds at most their extension complexities. -/
theorem extensionComplexity_inter_le (P₁ P₂ : Set (ι → K)) :
    extensionComplexity (P₁ ∩ P₂) ≤ extensionComplexity P₁ + extensionComplexity P₂ := by
  cases h₁ : extensionComplexity P₁ using ENat.recTopCoe with
  | top => simp
  | coe r₁ =>
    cases h₂ : extensionComplexity P₂ using ENat.recTopCoe with
    | top => simp
    | coe r₂ =>
      have hex₁ : ∃ s₁ ≤ r₁, HasExtendedFormulation P₁ s₁ := by
        by_contra hnone; push Not at hnone
        have hgt : (r₁ : ℕ∞) < extensionComplexity P₁ := by
          refine lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self r₁)) ?_
          exact le_extensionComplexity_iff.2 fun s hs => by
            exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hle => hnone s hle hs)
        exact (h₁ ▸ hgt).false
      have hex₂ : ∃ s₂ ≤ r₂, HasExtendedFormulation P₂ s₂ := by
        by_contra hnone; push Not at hnone
        have hgt : (r₂ : ℕ∞) < extensionComplexity P₂ := by
          refine lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self r₂)) ?_
          exact le_extensionComplexity_iff.2 fun s hs => by
            exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hle => hnone s hle hs)
        exact (h₂ ▸ hgt).false
      obtain ⟨s₁, hs₁, d₁, e₁, E₁, F₁, g₁, E₁', F₁', g₁', hEF₁⟩ := hex₁
      obtain ⟨s₂, hs₂, d₂, e₂, E₂, F₂, g₂, E₂', F₂', g₂', hEF₂⟩ := hex₂
      have hEF : IsExtendedFormulation (P₁ ∩ P₂)
          (fromRows E₁ E₂) (fromBlocks F₁ 0 0 F₂) (Sum.elim g₁ g₂)
          (fromRows E₁' E₂') (fromBlocks F₁' 0 0 F₂') (Sum.elim g₁' g₂') := by
        intro x
        rw [Set.mem_inter_iff, hEF₁ x, hEF₂ x]
        constructor
        · rintro ⟨⟨y₁, hy₁, hy₁'⟩, ⟨y₂, hy₂, hy₂'⟩⟩
          refine ⟨Sum.elim y₁ y₂, ?_, ?_⟩
          · intro k
            cases k with
            | inl i => simpa [fromRows_mulVec, fromBlocks_mulVec] using hy₁ i
            | inr i => simpa [fromRows_mulVec, fromBlocks_mulVec] using hy₂ i
          · ext k
            cases k with
            | inl i => simpa [fromRows_mulVec, fromBlocks_mulVec] using congrFun hy₁' i
            | inr i => simpa [fromRows_mulVec, fromBlocks_mulVec] using congrFun hy₂' i
        · rintro ⟨y, hy, hy'⟩
          refine ⟨⟨y ∘ Sum.inl, fun i => ?_, funext fun i => ?_⟩,
            ⟨y ∘ Sum.inr, fun i => ?_, funext fun i => ?_⟩⟩
          · have := hy (.inl i)
            rw [← Sum.elim_comp_inl_inr y] at this
            simpa [fromRows_mulVec, fromBlocks_mulVec] using this
          · have := congrFun hy' (.inl i)
            rw [← Sum.elim_comp_inl_inr y] at this
            simpa [fromRows_mulVec, fromBlocks_mulVec] using this
          · have := hy (.inr i)
            rw [← Sum.elim_comp_inl_inr y] at this
            simpa [fromRows_mulVec, fromBlocks_mulVec] using this
          · have := congrFun hy' (.inr i)
            rw [← Sum.elim_comp_inl_inr y] at this
            simpa [fromRows_mulVec, fromBlocks_mulVec] using this
      have hle := hEF.extensionComplexity_le
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
      exact hle.trans (by exact_mod_cast Nat.add_le_add hs₁ hs₂)

/-- The Cartesian product of `P₁ ⊆ ι₁ → K` and `P₂ ⊆ ι₂ → K` in `(ι₁ ⊕ ι₂) → K` has extension
complexity at most `xc P₁ + xc P₂`. -/
theorem extensionComplexity_prod_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (P₁ : Set (ι₁ → K)) (P₂ : Set (ι₂ → K)) :
    extensionComplexity {z : ι₁ ⊕ ι₂ → K | z ∘ Sum.inl ∈ P₁ ∧ z ∘ Sum.inr ∈ P₂} ≤
      extensionComplexity P₁ + extensionComplexity P₂ := by
  have h1 : extensionComplexity {z : ι₁ ⊕ ι₂ → K | z ∘ Sum.inl ∈ P₁} ≤ extensionComplexity P₁ := by
    refine le_extensionComplexity_iff.2 fun r ⟨d, e, E, F, g, E', F', g', hEF⟩ => ?_
    let hEF' : IsExtendedFormulation {z : ι₁ ⊕ ι₂ → K | z ∘ Sum.inl ∈ P₁}
        (fromCols E (0 : Matrix (Fin r) ι₂ K)) F g
        (fromCols E' (0 : Matrix (Fin e) ι₂ K)) F' g' := fun z => by
      simp only [Set.mem_ofPred_eq, hEF (z ∘ Sum.inl)]
      refine exists_congr fun y => ?_
      have hL : fromCols E (0 : Matrix (Fin r) ι₂ K) *ᵥ z = E *ᵥ (z ∘ Sum.inl) := by
        rw [← Sum.elim_comp_inl_inr z, fromCols_mulVec, zero_mulVec, add_zero]
      have hL' : fromCols E' (0 : Matrix (Fin e) ι₂ K) *ᵥ z = E' *ᵥ (z ∘ Sum.inl) := by
        rw [← Sum.elim_comp_inl_inr z, fromCols_mulVec, zero_mulVec, add_zero]
      rw [hL, hL']
    simpa only [Fintype.card_fin] using hEF'.extensionComplexity_le
  have h2 : extensionComplexity {z : ι₁ ⊕ ι₂ → K | z ∘ Sum.inr ∈ P₂} ≤ extensionComplexity P₂ := by
    refine le_extensionComplexity_iff.2 fun r ⟨d, e, E, F, g, E', F', g', hEF⟩ => ?_
    let hEF' : IsExtendedFormulation {z : ι₁ ⊕ ι₂ → K | z ∘ Sum.inr ∈ P₂}
        (fromCols (0 : Matrix (Fin r) ι₁ K) E) F g
        (fromCols (0 : Matrix (Fin e) ι₁ K) E') F' g' := fun z => by
      simp only [Set.mem_ofPred_eq, hEF (z ∘ Sum.inr)]
      refine exists_congr fun y => ?_
      have hL : fromCols (0 : Matrix (Fin r) ι₁ K) E *ᵥ z = E *ᵥ (z ∘ Sum.inr) := by
        rw [← Sum.elim_comp_inl_inr z, fromCols_mulVec, zero_mulVec, zero_add]
      have hL' : fromCols (0 : Matrix (Fin e) ι₁ K) E' *ᵥ z = E' *ᵥ (z ∘ Sum.inr) := by
        rw [← Sum.elim_comp_inl_inr z, fromCols_mulVec, zero_mulVec, zero_add]
      rw [hL, hL']
    simpa only [Fintype.card_fin] using hEF'.extensionComplexity_le
  exact (extensionComplexity_inter_le _ _).trans (add_le_add h1 h2)

end GeometricExtensions

/-! ### Nonnegative rank calculus and the fooling-set rank barrier -/

section NonnegRankAndFoolingBarrier

/-- Scaling a nonnegative matrix by a positive field element preserves its nonnegative rank. -/
theorem nonnegRank_smul_eq {K m n : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : K} (hc : 0 < c) (M : Matrix m n K) :
    (c • M).nonnegRank = M.nonnegRank := by
  refine le_antisymm ?_ ?_
  · refine le_nonnegRank_iff.2 fun r ⟨T, U, hT, hU, hTU⟩ => nonnegRank_le_iff.2 ?_
    exact ⟨c • T, U, fun i k => mul_nonneg hc.le (hT i k), hU, by rw [smul_mul, hTU]⟩
  · refine le_nonnegRank_iff.2 fun r ⟨T, U, hT, hU, hTU⟩ => nonnegRank_le_iff.2 ?_
    refine ⟨c⁻¹ • T, U, fun i k => mul_nonneg (inv_nonneg.2 hc.le) (hT i k), hU, ?_⟩
    rw [smul_mul, hTU, inv_smul_smul₀ hc.ne']

/-- Nonnegative rank is subadditive under matrix addition. -/
theorem nonnegRank_add_le {R m n : Type*} [Semiring R] [PartialOrder R]
    (M N : Matrix m n R) :
    (M + N).nonnegRank ≤ M.nonnegRank + N.nonnegRank := by
  cases hM : M.nonnegRank using ENat.recTopCoe with
  | top => simp
  | coe r₁ =>
    cases hN : N.nonnegRank using ENat.recTopCoe with
    | top => simp
    | coe r₂ =>
      obtain ⟨T₁, U₁, hT₁, hU₁, hTU₁⟩ := nonnegRank_le_iff.1 hM.le
      obtain ⟨T₂, U₂, hT₂, hU₂, hTU₂⟩ := nonnegRank_le_iff.1 hN.le
      have hfac : (M + N).HasNonnegFactorization (Fin r₁ ⊕ Fin r₂) := by
        refine ⟨fromCols T₁ T₂, fromRows U₁ U₂, ?_, ?_, ?_⟩
        · intro i k
          cases k with
          | inl k => exact hT₁ i k
          | inr k => exact hT₂ i k
        · intro k j
          cases k with
          | inl k => exact hU₁ k j
          | inr k => exact hU₂ k j
        · rw [fromCols_mul_fromRows, hTU₁, hTU₂]
      have hle := hfac.nonnegRank_le
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
      exact_mod_cast hle

/-- Every nonnegative outer product `vecMulVec u v` has nonnegative rank at most `1`. -/
theorem nonnegRank_vecMulVec_le_one {R m n : Type*} [Semiring R] [PartialOrder R]
    {u : m → R} {v : n → R} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    (Matrix.vecMulVec u v).nonnegRank ≤ 1 := by
  have hfac : (Matrix.vecMulVec u v).HasNonnegFactorization Unit := by
    refine ⟨of fun i _ => u i, of fun _ j => v j, fun i _ => hu i, fun _ j => hv j, ?_⟩
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  simpa using hfac.nonnegRank_le

/-- Nonnegative rank is submultiplicative under the entrywise Hadamard product. -/
theorem nonnegRank_hadamard_le_mul {R m n : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (M N : Matrix m n R) :
    (Matrix.of fun i j => M i j * N i j).nonnegRank ≤ M.nonnegRank * N.nonnegRank := by
  cases hM : M.nonnegRank using ENat.recTopCoe with
  | top =>
    by_cases hN0 : N.nonnegRank = 0
    · have hN : N = 0 := nonnegRank_eq_zero_iff.1 hN0
      subst hN
      have hz : (Matrix.of fun i j => M i j * (0 : Matrix m n R) i j) = 0 :=
        Matrix.ext fun i j => by simp
      rw [hz, nonnegRank_zero]
      exact bot_le
    · simp [hN0]
  | coe r₁ =>
    cases hN : N.nonnegRank using ENat.recTopCoe with
    | top =>
      by_cases hM0 : r₁ = 0
      · subst hM0
        have hMz : M = 0 := nonnegRank_eq_zero_iff.1 hM
        subst hMz
        have hz : (Matrix.of fun i j => (0 : Matrix m n R) i j * N i j) = 0 :=
          Matrix.ext fun i j => by simp
        rw [hz, nonnegRank_zero]
        exact bot_le
      · simp [hM0]
    | coe r₂ =>
      obtain ⟨T₁, U₁, hT₁, hU₁, hTU₁⟩ := nonnegRank_le_iff.1 hM.le
      obtain ⟨T₂, U₂, hT₂, hU₂, hTU₂⟩ := nonnegRank_le_iff.1 hN.le
      have hfac : (Matrix.of fun i j => M i j * N i j).HasNonnegFactorization
          (Fin r₁ × Fin r₂) := by
        refine ⟨of fun i p => T₁ i p.1 * T₂ i p.2, of fun p j => U₁ p.1 j * U₂ p.2 j,
          fun i p => mul_nonneg (hT₁ i p.1) (hT₂ i p.2),
          fun p j => mul_nonneg (hU₁ p.1 j) (hU₂ p.2 j), ?_⟩
        ext i j
        rw [Matrix.mul_apply, of_apply, ← hTU₁, ← hTU₂, Matrix.mul_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [of_apply]
        ring
      have hle := hfac.nonnegRank_le
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
      exact_mod_cast hle

/-- Left multiplication by an entrywise nonnegative matrix does not increase nonnegative rank. -/
theorem nonnegRank_mul_le_right {R l m n : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype m] {A : Matrix l m R} (hA : ∀ i k, 0 ≤ A i k) (B : Matrix m n R) :
    (A * B).nonnegRank ≤ B.nonnegRank := by
  refine le_nonnegRank_iff.2 fun r ⟨T, U, hT, hU, hTU⟩ => nonnegRank_le_iff.2 ?_
  refine ⟨A * T, U, fun i k => Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hT j k), hU, ?_⟩
  rw [Matrix.mul_assoc, hTU]

/-- Right multiplication by an entrywise nonnegative matrix does not increase nonnegative rank. -/
theorem nonnegRank_mul_le_left {R l m n : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype m] (A : Matrix l m R) {B : Matrix m n R} (hB : ∀ k j, 0 ≤ B k j) :
    (A * B).nonnegRank ≤ A.nonnegRank := by
  refine le_nonnegRank_iff.2 fun r ⟨T, U, hT, hU, hTU⟩ => nonnegRank_le_iff.2 ?_
  refine ⟨T, U * B, hT, fun k j => Finset.sum_nonneg fun i _ => mul_nonneg (hU k i) (hB i j), ?_⟩
  rw [← Matrix.mul_assoc, hTU]

/-- Every slack matrix of a polytope in `ι → K` has field rank at most `|ι| + 1`. -/
theorem rank_slackMatrix_le_card_add_one {K ι μ ν : Type*} [Field K] [Fintype ι] [Fintype ν]
    (A : Matrix μ ι K) (b : μ → K) (V : ν → ι → K) :
    (A.slackMatrix b V).rank ≤ Fintype.card ι + 1 := by
  let L : Matrix μ (Option ι) K := of fun i o => Option.elim o (b i) fun k => -A i k
  let R : Matrix (Option ι) ν K := of fun o j => Option.elim o 1 fun k => V j k
  have hfac : A.slackMatrix b V = L * R := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option, slackMatrix_apply]
    simp only [L, R, of_apply, Option.elim_none, Option.elim_some, mul_one, neg_mul,
      Finset.sum_neg_distrib, dotProduct, sub_eq_add_neg]
  rw [hfac]
  exact (rank_mul_le_right L R).trans
    ((rank_le_card_height R).trans_eq (by rw [Fintype.card_option]))

/-- Over a field, every matrix of rank `r` factors as `L * R` with inner dimension `r`. -/
private theorem exists_mul_eq_of_rank {K m n : Type*} [Field K] [Fintype n]
    (M : Matrix m n K) :
    ∃ (L : Matrix m (Fin M.rank) K) (R : Matrix (Fin M.rank) n K), L * R = M := by
  classical
  let W : Submodule K (m → K) := LinearMap.range M.mulVecLin
  have hfin : Module.finrank K W = M.rank := rfl
  let B : Module.Basis (Fin M.rank) K W := (Module.finBasis K W).reindex (finCongr hfin)
  let L : Matrix m (Fin M.rank) K := of fun i k => (B k : m → K) i
  let R : Matrix (Fin M.rank) n K := of fun k j => B.repr ⟨M.mulVecLin (Pi.single j 1), ⟨_, rfl⟩⟩ k
  refine ⟨L, R, Matrix.ext fun i j => ?_⟩
  have hcol : M.mulVecLin (Pi.single j 1) = fun i => M i j := by
    ext a
    simp [mulVec, dotProduct_single]
  have hsum := B.sum_repr ⟨M.mulVecLin (Pi.single j 1), ⟨_, rfl⟩⟩
  have heval := congrFun (congrArg Subtype.val hsum) i
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at heval
  rw [Matrix.mul_apply, ← congrFun hcol i, ← heval]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [L, R, of_apply, mul_comm]

/-- The rank of the entrywise Hadamard product of two matrices over a field is at most the product
of their ranks. -/
theorem rank_hadamard_le_mul {K m n : Type*} [Field K] [Fintype n]
    (A B : Matrix m n K) :
    (Matrix.of fun i j => A i j * B i j).rank ≤ A.rank * B.rank := by
  obtain ⟨L₁, R₁, hA⟩ := exists_mul_eq_of_rank A
  obtain ⟨L₂, R₂, hB⟩ := exists_mul_eq_of_rank B
  let L : Matrix m (Fin A.rank × Fin B.rank) K := of fun i p => L₁ i p.1 * L₂ i p.2
  let R : Matrix (Fin A.rank × Fin B.rank) n K := of fun p j => R₁ p.1 j * R₂ p.2 j
  have hfac : (Matrix.of fun i j => A i j * B i j) = L * R := by
    ext i j
    have hAij : A i j = (L₁ * R₁) i j := congrFun (congrFun hA.symm i) j
    have hBij : B i j = (L₂ * R₂) i j := congrFun (congrFun hB.symm i) j
    rw [Matrix.mul_apply, of_apply, hAij, hBij, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [L, R, of_apply]
    ring
  rw [hfac]
  exact (rank_mul_le_right L R).trans
    ((rank_le_card_height R).trans_eq
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]))

/-- **Fooling-set rank barrier**: any fooling set for the nonzero entries of a matrix `M` over a
field has cardinality at most `(rank M)²`. -/
theorem card_le_rank_sq_of_isFoolingSet {K m n : Type*} [Field K] [DecidableEq K]
    [Fintype n] {M : Matrix m n K} {S : Finset (m × n)}
    (hS : Cslib.Communication.IsFoolingSet (fun i j => decide (M i j ≠ 0)) true S) :
    S.card ≤ M.rank ^ 2 := by
  classical
  let k := S.card
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let P : Matrix (Fin k) (Fin k) K := M.submatrix (fun a => (e a).1.1) (fun b => (e b).1.2)
  let H : Matrix (Fin k) (Fin k) K := of fun a b => P a b * P b a
  have hHdiag : H = Matrix.diagonal (fun a : Fin k => P a a * P a a) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [H]
    · simp only [H, of_apply, Matrix.diagonal_apply, hab, ↓reduceIte]
      have hne : (e a).1 ≠ (e b).1 := fun heq => hab (e.injective (Subtype.ext heq))
      have hnot : ¬(M (e a).1.1 (e b).1.2 ≠ 0 ∧ M (e b).1.1 (e a).1.2 ≠ 0) := by
        rintro ⟨h1, h2⟩
        exact hne (hS.2 (e a).1 (e a).2 (e b).1 (e b).2 (by simpa using h1) (by simpa using h2))
      rw [not_and_or, not_not, not_not] at hnot
      rcases hnot with h1 | h2
      · simp [P, h1]
      · simp [P, h2]
  have hdiag_ne : ∀ a : Fin k, P a a * P a a ≠ 0 := fun a => by
    have h1 : M (e a).1.1 (e a).1.2 ≠ 0 := by simpa using hS.1 (e a).1 (e a).2
    exact mul_ne_zero h1 h1
  have hHrank : H.rank = k := by
    have hunit : IsUnit H.det := by
      rw [hHdiag, Matrix.det_diagonal, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.2 fun a _ => hdiag_ne a
    have hsurj : Function.Surjective H.mulVecLin := by
      have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hunit
      intro y
      refine ⟨H⁻¹ *ᵥ y, ?_⟩
      rw [mulVecLin_apply, mulVec_mulVec, hmul, one_mulVec]
    have hrange : LinearMap.range H.mulVecLin = ⊤ := LinearMap.range_eq_top.2 hsurj
    change Module.finrank K (LinearMap.range H.mulVecLin) = k
    rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hPrank : P.rank ≤ M.rank := by
    obtain ⟨L, R, hLR⟩ := exists_mul_eq_of_rank M
    have hPfac : P = (L.submatrix (fun a => (e a).1.1) id) *
        (R.submatrix id (fun b => (e b).1.2)) := by
      ext a b
      simp only [P, submatrix_apply, id_eq, Matrix.mul_apply, ← hLR]
    rw [hPfac]
    exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans_eq (Fintype.card_fin _))
  have hHle : H.rank ≤ P.rank * Pᵀ.rank := rank_hadamard_le_mul P Pᵀ
  rw [rank_transpose] at hHle
  calc S.card = H.rank := hHrank.symm
    _ ≤ P.rank * P.rank := hHle
    _ ≤ M.rank * M.rank := Nat.mul_le_mul hPrank hPrank
    _ = M.rank ^ 2 := (sq M.rank).symm

/-- **Quadratic dimension barrier for fooling sets of polytope slack matrices**: any fooling set of
nonzero entries in the slack matrix of a polytope in `ι → K` has at most `(|ι| + 1)²` pairs. -/
theorem card_le_dim_add_one_sq_of_slackMatrix_foolingSet
    {K ι μ ν : Type*} [Field K] [DecidableEq K] [Fintype ι] [Finite ν]
    {A : Matrix μ ι K} {b : μ → K} {V : ν → ι → K} {S : Finset (μ × ν)}
    (hS : Cslib.Communication.IsFoolingSet
      (fun i j => decide (A.slackMatrix b V i j ≠ 0)) true S) :
    S.card ≤ (Fintype.card ι + 1) ^ 2 := by
  have := Fintype.ofFinite ν
  exact (card_le_rank_sq_of_isFoolingSet hS).trans
    (Nat.pow_le_pow_left (rank_slackMatrix_le_card_add_one A b V) 2)

end NonnegRankAndFoolingBarrier

/-! ### Layer-cake decomposition, hyperplane separation, and rectangle corruption -/

section HyperplaneSeparation

/-- **Layer-cake decomposition** over a linearly ordered ring: any vector `u : ι → K` with
`0 ≤ u i ≤ B` is a nonnegative combination of indicator functions of subsets of `supp(u)` whose
weights sum to at most `B`. -/
theorem exists_nonnegComb_indicator_of_le {K ι : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite ι] [DecidableEq ι] {B : K} (hB : 0 ≤ B) {u : ι → K}
    (hu0 : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B) :
    ∃ (k : ℕ) (w : Fin k → K) (A : Fin k → Finset ι),
      (∀ t, 0 ≤ w t) ∧
      (∑ t, w t ≤ B) ∧
      (∀ t, ∀ i ∈ A t, u i ≠ 0) ∧
      (∀ i, u i = ∑ t, w t * if i ∈ A t then 1 else 0) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ n : ℕ, ∀ (B : K), 0 ≤ B → ∀ (u : ι → K), (∀ i, 0 ≤ u i) → (∀ i, u i ≤ B) →
      (Finset.univ.filter fun i => u i ≠ 0).card ≤ n →
      ∃ (k : ℕ) (w : Fin k → K) (A : Fin k → Finset ι),
        (∀ t, 0 ≤ w t) ∧ (∑ t, w t ≤ B) ∧ (∀ t, ∀ i ∈ A t, u i ≠ 0) ∧
        (∀ i, u i = ∑ t, w t * if i ∈ A t then 1 else 0) by
    exact h _ B hB u hu0 huB le_rfl
  intro n
  induction n with
  | zero =>
    intro B hB u _ _ hcard
    have hempty : Finset.univ.filter (fun i => u i ≠ 0) = ∅ :=
      Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    refine ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, by simpa using hB, fun t => t.elim0,
      fun i => ?_⟩
    have hi : u i = 0 := by
      by_contra hne
      have : i ∈ Finset.univ.filter (fun i => u i ≠ 0) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    simp [hi]
  | succ n ih =>
    intro B hB u hu0 huB hcard
    set S : Finset ι := Finset.univ.filter fun i => u i ≠ 0
    by_cases hS : S.Nonempty
    · obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image u hS
      set m : K := u i₀
      have hm0 : 0 ≤ m := hu0 i₀
      have hmB : m ≤ B := huB i₀
      have hi₀ne : u i₀ ≠ 0 := (Finset.mem_filter.1 hi₀S).2
      let u' : ι → K := fun i => if i ∈ S then u i - m else 0
      have hu'0 : ∀ i, 0 ≤ u' i := fun i => by
        dsimp only [u']
        split_ifs with hi
        · exact sub_nonneg.2 (hi₀min i hi)
        · exact le_rfl
      have hu'B : ∀ i, u' i ≤ B - m := fun i => by
        dsimp only [u']
        split_ifs with hi
        · exact sub_le_sub_right (huB i) m
        · exact sub_nonneg.2 hmB
      have hsub : Finset.univ.filter (fun i => u' i ≠ 0) ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, fun heq => ?_⟩
        · have hne := (Finset.mem_filter.1 hi).2
          by_contra hiS
          exact hne (by simp [u', hiS])
        · have hi₀' : i₀ ∈ Finset.univ.filter (fun i => u' i ≠ 0) := heq.symm ▸ hi₀S
          have hne := (Finset.mem_filter.1 hi₀').2
          exact hne (by simp [u', hi₀S, m])
      have hcard' : (Finset.univ.filter fun i => u' i ≠ 0).card ≤ n :=
        Nat.le_of_lt_succ ((Finset.card_lt_card hsub).trans_le hcard)
      obtain ⟨k, w, A, hw0, hwsum, hAsupp, hu'eq⟩ :=
        ih (B - m) (sub_nonneg.2 hmB) u' hu'0 hu'B hcard'
      refine ⟨k + 1, Fin.cons m w, Fin.cons S A, ?_, ?_, ?_, ?_⟩
      · intro t
        refine Fin.cases hm0 (fun t' => hw0 t') t
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith
      · intro t
        cases t using Fin.cases with
        | zero =>
          intro i hiS
          exact (Finset.mem_filter.1 hiS).2
        | succ t' =>
          intro i hiA
          have hne' : u' i ≠ 0 := hAsupp t' i hiA
          by_contra hui
          have hiS : i ∉ S := fun h => (Finset.mem_filter.1 h).2 hui
          exact hne' (by simp [u', hiS])
      · intro i
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← hu'eq i, u']
        by_cases hi : i ∈ S
        · simp [hi]
        · have hui : u i = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
          simp [hi, hui]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, by simpa using hB, fun t => t.elim0,
        fun i => ?_⟩
      have hi : u i = 0 := by
        by_contra hne
        have : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩
        rw [hS] at this
        exact Finset.notMem_empty i this
      simp [hi]

/-- **Rank-one rectangle bound**: for bounded nonnegative vectors `0 ≤ u ≤ B₁` and `0 ≤ v ≤ B₂`,
if every combinatorial rectangle `A × C ⊆ supp(u) × supp(v)` has `W`-sum at most `γ ≥ 0`, then
`∑ i, ∑ j, W i j * (u i * v j) ≤ B₁ * B₂ * γ`. -/
theorem sum_mul_rankOne_le_of_forall_rect_le {K m n : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype n]
    {W : Matrix m n K} {u : m → K} {v : n → K} {B₁ B₂ γ : K}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hγ : 0 ≤ γ)
    (hu0 : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B₁)
    (hv0 : ∀ j, 0 ≤ v j) (hvB : ∀ j, v j ≤ B₂)
    (hrect : ∀ (A : Finset m) (C : Finset n),
      (∀ i ∈ A, u i ≠ 0) → (∀ j ∈ C, v j ≠ 0) →
      ∑ i ∈ A, ∑ j ∈ C, W i j ≤ γ) :
    ∑ i : m, ∑ j : n, W i j * (u i * v j) ≤ B₁ * B₂ * γ := by
  classical
  obtain ⟨k₁, w₁, A, hw₁0, hw₁sum, hAsupp, hueq⟩ :=
    exists_nonnegComb_indicator_of_le hB₁ hu0 huB
  obtain ⟨k₂, w₂, C, hw₂0, hw₂sum, hCsupp, hveq⟩ :=
    exists_nonnegComb_indicator_of_le hB₂ hv0 hvB
  have hrewrite :
      ∑ i : m, ∑ j : n, W i j * (u i * v j) =
        ∑ a : Fin k₁, ∑ b : Fin k₂,
          (w₁ a * w₂ b) * (∑ i ∈ A a, ∑ j ∈ C b, W i j) := by
    calc ∑ i : m, ∑ j : n, W i j * (u i * v j)
        = ∑ i : m, ∑ j : n, ∑ a : Fin k₁, ∑ b : Fin k₂,
            (w₁ a * w₂ b) * (if i ∈ A a then if j ∈ C b then W i j else 0 else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hueq i, hveq j, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hi : i ∈ A a <;> by_cases hj : j ∈ C b
          · simp [hi, hj]; ring
          · simp [hi, hj]
          · simp [hi, hj]
          · simp [hi, hj]
      _ = ∑ a : Fin k₁, ∑ b : Fin k₂, ∑ i : m, ∑ j : n,
            (w₁ a * w₂ b) * (if i ∈ A a then if j ∈ C b then W i j else 0 else 0) := by
          trans ∑ i : m, ∑ a : Fin k₁, ∑ j : n, ∑ b : Fin k₂,
              (w₁ a * w₂ b) * (if i ∈ A a then if j ∈ C b then W i j else 0 else 0)
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          trans ∑ a : Fin k₁, ∑ i : m, ∑ j : n, ∑ b : Fin k₂,
              (w₁ a * w₂ b) * (if i ∈ A a then if j ∈ C b then W i j else 0 else 0)
          · exact Finset.sum_comm
          refine Finset.sum_congr rfl fun a _ => ?_
          trans ∑ i : m, ∑ b : Fin k₂, ∑ j : n,
              (w₁ a * w₂ b) * (if i ∈ A a then if j ∈ C b then W i j else 0 else 0)
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          exact Finset.sum_comm
      _ = ∑ a : Fin k₁, ∑ b : Fin k₂,
            (w₁ a * w₂ b) * (∑ i ∈ A a, ∑ j ∈ C b, W i j) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          simp_rw [← Finset.mul_sum]
          congr 1
          calc ∑ i : m, ∑ j : n, (if i ∈ A a then if j ∈ C b then W i j else 0 else 0)
              = ∑ i : m, if i ∈ A a then ∑ j ∈ C b, W i j else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : i ∈ A a
                · simp [hi, Finset.sum_ite_mem]
                · simp [hi]
            _ = ∑ i ∈ A a, ∑ j ∈ C b, W i j := by simp [Finset.sum_ite_mem]
  rw [hrewrite]
  calc ∑ a : Fin k₁, ∑ b : Fin k₂, (w₁ a * w₂ b) * (∑ i ∈ A a, ∑ j ∈ C b, W i j)
      ≤ ∑ a : Fin k₁, ∑ b : Fin k₂, (w₁ a * w₂ b) * γ := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        exact mul_le_mul_of_nonneg_left
          (hrect (A a) (C b) (hAsupp a) (hCsupp b))
          (mul_nonneg (hw₁0 a) (hw₂0 b))
    _ = (∑ a : Fin k₁, w₁ a) * (∑ b : Fin k₂, w₂ b) * γ := by
        simp only [← Finset.sum_mul, Finset.sum_mul_sum]
    _ ≤ B₁ * B₂ * γ := by
        have hsum₁ : 0 ≤ ∑ a : Fin k₁, w₁ a := Finset.sum_nonneg fun a _ => hw₁0 a
        have hsum₂ : 0 ≤ ∑ b : Fin k₂, w₂ b := Finset.sum_nonneg fun b _ => hw₂0 b
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hw₁sum hw₂sum hsum₂ hB₁) hγ

/-- **Support-restricted hyperplane separation bound for nonnegative rank**: if `M : Matrix m n K`
satisfies `0 ≤ M i j ≤ B`, and every zero-avoiding combinatorial rectangle `A × C` (with
`M i j ≠ 0` on `A × C`) has `W`-sum at most `γ ≥ 0`, then any nonnegative factorization of `M` of
inner dimension `r` satisfies `∑ i, ∑ j, W i j * M i j ≤ r * B * γ`. -/
theorem hyperplaneSeparation_support_bound {K m n : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype n]
    {M W : Matrix m n K} {B γ : K} (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hMB : ∀ i j, M i j ≤ B)
    (hrect : ∀ (A : Finset m) (C : Finset n),
      (∀ i ∈ A, ∀ j ∈ C, M i j ≠ 0) → ∑ i ∈ A, ∑ j ∈ C, W i j ≤ γ)
    {r : ℕ} (hfac : M.HasNonnegFactorization (Fin r)) :
    ∑ i : m, ∑ j : n, W i j * M i j ≤ (r : K) * B * γ := by
  obtain ⟨T, U, hT, hU, hTU⟩ := hfac
  have hsum_eq : ∑ i : m, ∑ j : n, W i j * M i j =
      ∑ k : Fin r, ∑ i : m, ∑ j : n, W i j * (T i k * U k j) := by
    calc ∑ i : m, ∑ j : n, W i j * M i j
        = ∑ i : m, ∑ j : n, ∑ k : Fin r, W i j * (T i k * U k j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← hTU, Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ k : Fin r, ∑ i : m, ∑ j : n, W i j * (T i k * U k j) := by
          trans ∑ i : m, ∑ k : Fin r, ∑ j : n, W i j * (T i k * U k j)
          · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
          exact Finset.sum_comm
  rw [hsum_eq]
  have hterm : ∀ k : Fin r, ∑ i : m, ∑ j : n, W i j * (T i k * U k j) ≤ B * γ := fun k => by
    rcases isEmpty_or_nonempty m with hm | hm
    · simp [mul_nonneg hB hγ]
    rcases isEmpty_or_nonempty n with hn | hn
    · simp [mul_nonneg hB hγ]
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => T i k) Finset.univ_nonempty
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => U k j) Finset.univ_nonempty
    have hprod_le : T i₀ k * U k j₀ ≤ B := by
      have hterm_le : T i₀ k * U k j₀ ≤ (T * U) i₀ j₀ := by
        rw [Matrix.mul_apply]
        exact Finset.single_le_sum (f := fun k' => T i₀ k' * U k' j₀)
          (fun k' _ => mul_nonneg (hT i₀ k') (hU k' j₀)) (Finset.mem_univ k)
      exact hterm_le.trans (hTU.symm ▸ hMB i₀ j₀)
    have h1 := sum_mul_rankOne_le_of_forall_rect_le (W := W) (u := fun i => T i k)
      (v := fun j => U k j) (B₁ := T i₀ k) (B₂ := U k j₀) (γ := γ)
      (hT i₀ k) (hU k j₀) hγ (fun i => hT i k) (fun i => hi₀ i (Finset.mem_univ i))
      (fun j => hU k j) (fun j => hj₀ j (Finset.mem_univ j)) fun A C hA hC => by
        refine hrect A C fun i hi j hj => ?_
        have hTi : 0 < T i k := lt_of_le_of_ne (hT i k) (Ne.symm (hA i hi))
        have hUj : 0 < U k j := lt_of_le_of_ne (hU k j) (Ne.symm (hC j hj))
        have hpos : 0 < M i j := by
          rw [← hTU, Matrix.mul_apply]
          exact lt_of_lt_of_le (mul_pos hTi hUj)
            (Finset.single_le_sum (f := fun k' => T i k' * U k' j)
              (fun k' _ => mul_nonneg (hT i k') (hU k' j)) (Finset.mem_univ k))
        exact hpos.ne'
    exact h1.trans (mul_le_mul_of_nonneg_right hprod_le hγ)
  calc ∑ k : Fin r, ∑ i : m, ∑ j : n, W i j * (T i k * U k j)
      ≤ ∑ _k : Fin r, (B * γ) := Finset.sum_le_sum fun k _ => hterm k
    _ = (r : K) * B * γ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Unrestricted hyperplane separation bound for nonnegative rank**: if `M : Matrix m n K`
satisfies `0 ≤ M i j ≤ B` and every combinatorial rectangle `A × C` has `W`-sum at most `γ`, then
any nonnegative factorization of `M` of inner dimension `r` satisfies
`∑ i, ∑ j, W i j * M i j ≤ r * B * γ`. -/
theorem hyperplaneSeparation_bound {K m n : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype n]
    {M W : Matrix m n K} {B γ : K} (hB : 0 ≤ B)
    (hMB : ∀ i j, M i j ≤ B)
    (hrect : ∀ (A : Finset m) (C : Finset n), ∑ i ∈ A, ∑ j ∈ C, W i j ≤ γ)
    {r : ℕ} (hfac : M.HasNonnegFactorization (Fin r)) :
    ∑ i : m, ∑ j : n, W i j * M i j ≤ (r : K) * B * γ :=
  hyperplaneSeparation_support_bound hB (by simpa using hrect ∅ ∅) hMB
    (fun A C _ => hrect A C) hfac

/-- **Hyperplane separation bound for extension complexity**: for any nontrivial polytope
`P = conv (range V)` with valid inequalities `A *ᵥ x ≤ b` whose slack matrix `S` satisfies
`S i j ≤ B`, any extended formulation of `P` with `r` inequalities satisfies
`∑ i, ∑ j, W i j * S i j ≤ r * B * γ` whenever every zero-avoiding rectangle has `W`-sum `≤ γ`. -/
theorem hyperplaneSeparation_extensionComplexity
    {K ι μ ν : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [Fintype μ] [Fintype ν]
    {P : Set (ι → K)} {A : Matrix μ ι K} {b : μ → K} {V : ν → ι → K}
    (hA : ∀ x ∈ P, A *ᵥ x ≤ b) (hV : P = convexHull K (Set.range V)) (hP : P.Nontrivial)
    {W : Matrix μ ν K} {B γ : K} (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hSB : ∀ i j, A.slackMatrix b V i j ≤ B)
    (hrect : ∀ (I : Finset μ) (J : Finset ν),
      (∀ i ∈ I, ∀ j ∈ J, A.slackMatrix b V i j ≠ 0) → ∑ i ∈ I, ∑ j ∈ J, W i j ≤ γ)
    {r : ℕ} (hr : HasExtendedFormulation P r) :
    ∑ i : μ, ∑ j : ν, W i j * A.slackMatrix b V i j ≤ (r : K) * B * γ := by
  obtain ⟨_, _, _, _, _, _, _, _, hEF⟩ := hr
  exact hyperplaneSeparation_support_bound hB hγ hSB hrect
    (hEF.hasNonnegFactorization_slackMatrix_of_forall_le hA hV hP)

/-- **Approximate nonnegative rank hyperplane separation bound**: if `M'` approximates `M` entrywise
within `ε` (`|M' i j - M i j| ≤ ε`) and satisfies `M' i j ≤ B'`, and every rectangle `A × C` has
`W`-sum at most `γ`, then any nonnegative factorization of `M'` of inner dimension `r` satisfies
`∑ i, ∑ j, W i j * M i j - ε * ∑ i, ∑ j, |W i j| ≤ r * B' * γ`. -/
theorem approxNonnegRank_hyperplaneSeparation {K m n : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype n]
    {M M' W : Matrix m n K} {B' γ ε : K} (hB' : 0 ≤ B')
    (hM'B : ∀ i j, M' i j ≤ B')
    (happrox : ∀ i j, |M' i j - M i j| ≤ ε)
    (hrect : ∀ (A : Finset m) (C : Finset n), ∑ i ∈ A, ∑ j ∈ C, W i j ≤ γ)
    {r : ℕ} (hfac : M'.HasNonnegFactorization (Fin r)) :
    (∑ i : m, ∑ j : n, W i j * M i j) - ε * (∑ i : m, ∑ j : n, |W i j|) ≤
      (r : K) * B' * γ := by
  have h1 := hyperplaneSeparation_bound hB' hM'B hrect hfac
  have hdiff : (∑ i : m, ∑ j : n, W i j * M i j) - (∑ i : m, ∑ j : n, W i j * M' i j) ≤
      ε * (∑ i : m, ∑ j : n, |W i j|) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsub : W i j * M i j - W i j * M' i j = -(W i j * (M' i j - M i j)) := by ring
    rw [hsub]
    calc -(W i j * (M' i j - M i j))
        ≤ |-(W i j * (M' i j - M i j))| := le_abs_self _
      _ = |W i j| * |M' i j - M i j| := by rw [abs_neg, abs_mul]
      _ ≤ |W i j| * ε := mul_le_mul_of_nonneg_left (happrox i j) (abs_nonneg _)
      _ = ε * |W i j| := mul_comm _ _
  linarith

/-- A matrix `M : Matrix m n K` is `(τ, α, δ)`-**rectangle-corrupted** under nonnegative weights
`μ : m → n → K` when on every combinatorial rectangle `A × C`, the `μ`-weight of entries with
`M i j ≥ τ` is at most `α` times the `μ`-weight of zero entries, plus `δ`. -/
@[expose] def IsRectangleCorrupted {K m n : Type*} [CommRing K] [LinearOrder K]
    (M : Matrix m n K) (μ : m → n → K) (τ α δ : K) : Prop :=
  ∀ (A : Finset m) (C : Finset n),
    (∑ i ∈ A, ∑ j ∈ C, if τ ≤ M i j then μ i j else 0) ≤
      α * (∑ i ∈ A, ∑ j ∈ C, if M i j = 0 then μ i j else 0) + δ

/-- **Rectangle-corruption lower bound for nonnegative rank**: if `0 ≤ M i j ≤ B` is
`(τ, α, δ)`-rectangle-corrupted under nonnegative weights `μ` with `0 < τ`, then every nonnegative
factorization of `M` of inner dimension `r` satisfies
`τ * (∑ i, ∑ j, if τ ≤ M i j then μ i j else 0) ≤ r * B * δ`. -/
theorem rectangleCorruption_nonnegRank {K m n : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype n]
    {M : Matrix m n K} {μ : m → n → K} {B τ α δ : K}
    (hB : 0 ≤ B) (hτ : 0 < τ) (hμ : ∀ i j, 0 ≤ μ i j)
    (hMB : ∀ i j, M i j ≤ B)
    (hcorr : IsRectangleCorrupted M μ τ α δ)
    {r : ℕ} (hfac : M.HasNonnegFactorization (Fin r)) :
    τ * (∑ i : m, ∑ j : n, if τ ≤ M i j then μ i j else 0) ≤ (r : K) * B * δ := by
  classical
  let W : Matrix m n K := of fun i j =>
    if τ ≤ M i j then μ i j else if M i j = 0 then -(α * μ i j) else 0
  have hrect : ∀ (A : Finset m) (C : Finset n), ∑ i ∈ A, ∑ j ∈ C, W i j ≤ δ := fun A C => by
    have hsplit : ∑ i ∈ A, ∑ j ∈ C, W i j =
        (∑ i ∈ A, ∑ j ∈ C, if τ ≤ M i j then μ i j else 0) -
          α * (∑ i ∈ A, ∑ j ∈ C, if M i j = 0 then μ i j else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [W, of_apply]
      by_cases h1 : τ ≤ M i j
      · have hne : M i j ≠ 0 := (lt_of_lt_of_le hτ h1).ne'
        simp [h1, hne]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : M i j = 0 <;> simp [h2]
    linarith [hcorr A C]
  have hbound := hyperplaneSeparation_bound hB hMB hrect hfac
  have hlower : τ * (∑ i : m, ∑ j : n, if τ ≤ M i j then μ i j else 0) ≤
      ∑ i : m, ∑ j : n, W i j * M i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [W, of_apply]
    by_cases h1 : τ ≤ M i j
    · simp only [h1, ↓reduceIte]
      calc τ * μ i j = μ i j * τ := mul_comm _ _
        _ ≤ μ i j * M i j := mul_le_mul_of_nonneg_left h1 (hμ i j)
    · simp only [h1, ↓reduceIte, mul_zero]
      by_cases h2 : M i j = 0 <;> simp [h2]
  exact hlower.trans hbound

/-- **Rectangle-corruption lower bound for extension complexity**: applied directly to any
valid-inequality slack matrix of a nontrivial polytope `P = conv (range V)`. -/
theorem rectangleCorruption_extensionComplexity
    {K ι μ ν : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [Fintype μ] [Fintype ν]
    {P : Set (ι → K)} {A : Matrix μ ι K} {b : μ → K} {V : ν → ι → K}
    (hA : ∀ x ∈ P, A *ᵥ x ≤ b) (hV : P = convexHull K (Set.range V)) (hP : P.Nontrivial)
    {w : μ → ν → K} {B τ α δ : K}
    (hB : 0 ≤ B) (hτ : 0 < τ) (hw : ∀ i j, 0 ≤ w i j)
    (hSB : ∀ i j, A.slackMatrix b V i j ≤ B)
    (hcorr : IsRectangleCorrupted (A.slackMatrix b V) w τ α δ)
    {r : ℕ} (hr : HasExtendedFormulation P r) :
    τ * (∑ i : μ, ∑ j : ν, if τ ≤ A.slackMatrix b V i j then w i j else 0) ≤ (r : K) * B * δ := by
  obtain ⟨_, _, _, _, _, _, _, _, hEF⟩ := hr
  exact rectangleCorruption_nonnegRank hB hτ hw hSB hcorr
    (hEF.hasNonnegFactorization_slackMatrix_of_forall_le hA hV hP)

/-- **Bridge from `Cslib.Communication.Corrupted` to nonnegative rank**: if the support predicate
`decide (M i j ≠ 0)` is `(α, δ)`-corrupted on `true` under a probability distribution `ν`, and
every nonzero entry of `M` lies in `[τ, B]`, then every nonnegative factorization of `M` of inner
dimension `r` satisfies `τ * α * ν({(i, j) | M i j ≠ 0}) ≤ r * B * δ`. -/
theorem rectangleCorruption_of_corrupted {m n : Type*} [Finite m] [Finite n]
    {M : Matrix m n ℝ} {ν : PMF (m × n)} {B τ α δ : ℝ}
    (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hMB : ∀ i j, M i j ≤ B)
    (hgap : ∀ i j, M i j ≠ 0 → τ ≤ M i j)
    (hcorr : Cslib.Communication.Corrupted ν (fun i j => decide (M i j ≠ 0)) true α δ)
    {r : ℕ} (hfac : M.HasNonnegFactorization (Fin r)) :
    τ * α * (ν.toOuterMeasure {q : m × n | M q.1 q.2 ≠ 0}).toReal ≤ (r : ℝ) * B * δ := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let W : Matrix m n ℝ := of fun i j =>
    if M i j ≠ 0 then α * (ν (i, j)).toReal else -(ν (i, j)).toReal
  have hrect : ∀ (A : Finset m) (C : Finset n), ∑ i ∈ A, ∑ j ∈ C, W i j ≤ δ := fun A C => by
    have hsplit : ∑ i ∈ A, ∑ j ∈ C, W i j =
        α * (∑ i ∈ A, ∑ j ∈ C,
            if decide (M i j ≠ 0) = true then (ν (i, j)).toReal else 0) -
          (∑ i ∈ A, ∑ j ∈ C,
            if decide (M i j ≠ 0) = true then 0 else (ν (i, j)).toReal) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [W, of_apply]
      by_cases h : M i j = 0 <;> simp [h]
    linarith [hcorr A C]
  have hbound := hyperplaneSeparation_bound hB hMB hrect hfac
  have hmass : (ν.toOuterMeasure {q : m × n | M q.1 q.2 ≠ 0}).toReal =
      ∑ i : m, ∑ j : n, if M i j ≠ 0 then (ν (i, j)).toReal else 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Set.mem_ofPred_eq]
    convert rfl
  have hlower : τ * α * (ν.toOuterMeasure {q : m × n | M q.1 q.2 ≠ 0}).toReal ≤
      ∑ i : m, ∑ j : n, W i j * M i j := by
    rw [hmass, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [W, of_apply]
    by_cases h : M i j = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      have hν : 0 ≤ (ν (i, j)).toReal := ENNReal.toReal_nonneg
      calc τ * α * (ν (i, j)).toReal
          = (α * (ν (i, j)).toReal) * τ := by ring
        _ ≤ (α * (ν (i, j)).toReal) * M i j :=
            mul_le_mul_of_nonneg_left (hgap i j h) (mul_nonneg hα hν)
  exact hlower.trans hbound

/-- **Approximate nonnegative rank lower bound from `Cslib.Communication.Corrupted`**: if the
support of `M` is `(α, δ)`-corrupted under `ν`, every nonzero entry of `M` is at least `τ`,
and `M'` approximates `M` entrywise within `ε ≥ 0` with `M' ≤ B'`, then every nonnegative
factorization of `M'` of inner dimension `r` satisfies
`τ * α * ν({M ≠ 0}) - ε * max α 1 ≤ r * B' * δ`. -/
theorem approxNonnegRank_of_corrupted {m n : Type*} [Finite m] [Finite n]
    {M M' : Matrix m n ℝ} {ν : PMF (m × n)} {B' τ α δ ε : ℝ}
    (hB' : 0 ≤ B') (hα : 0 ≤ α) (hε : 0 ≤ ε)
    (hM'B : ∀ i j, M' i j ≤ B')
    (hgap : ∀ i j, M i j ≠ 0 → τ ≤ M i j)
    (happrox : ∀ i j, |M' i j - M i j| ≤ ε)
    (hcorr : Cslib.Communication.Corrupted ν (fun i j => decide (M i j ≠ 0)) true α δ)
    {r : ℕ} (hfac : M'.HasNonnegFactorization (Fin r)) :
    τ * α * (ν.toOuterMeasure {q : m × n | M q.1 q.2 ≠ 0}).toReal - ε * max α 1 ≤
      (r : ℝ) * B' * δ := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  let W : Matrix m n ℝ := of fun i j =>
    if M i j ≠ 0 then α * (ν (i, j)).toReal else -(ν (i, j)).toReal
  have hrect : ∀ (A : Finset m) (C : Finset n), ∑ i ∈ A, ∑ j ∈ C, W i j ≤ δ := fun A C => by
    have hsplit : ∑ i ∈ A, ∑ j ∈ C, W i j =
        α * (∑ i ∈ A, ∑ j ∈ C,
            if decide (M i j ≠ 0) = true then (ν (i, j)).toReal else 0) -
          (∑ i ∈ A, ∑ j ∈ C,
            if decide (M i j ≠ 0) = true then 0 else (ν (i, j)).toReal) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [W, of_apply]
      by_cases h : M i j = 0 <;> simp [h]
    linarith [hcorr A C]
  have hbound := approxNonnegRank_hyperplaneSeparation hB' hM'B happrox hrect hfac
  have hmass : (ν.toOuterMeasure {q : m × n | M q.1 q.2 ≠ 0}).toReal =
      ∑ i : m, ∑ j : n, if M i j ≠ 0 then (ν (i, j)).toReal else 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Set.mem_ofPred_eq]
    convert rfl
  have hlower : τ * α * (ν.toOuterMeasure {q : m × n | M q.1 q.2 ≠ 0}).toReal ≤
      ∑ i : m, ∑ j : n, W i j * M i j := by
    rw [hmass, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [W, of_apply]
    by_cases h : M i j = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte]
      have hν : 0 ≤ (ν (i, j)).toReal := ENNReal.toReal_nonneg
      calc τ * α * (ν (i, j)).toReal
          = (α * (ν (i, j)).toReal) * τ := by ring
        _ ≤ (α * (ν (i, j)).toReal) * M i j :=
            mul_le_mul_of_nonneg_left (hgap i j h) (mul_nonneg hα hν)
  have hWsum : ∑ i : m, ∑ j : n, |W i j| ≤ max α 1 := by
    have hprob : ∑ i : m, ∑ j : n, (ν (i, j)).toReal = 1 := by
      have hprod : ∑ i : m, ∑ j : n, (ν (i, j)).toReal = ∑ q : m × n, (ν q).toReal :=
        (Fintype.sum_prod_type fun q : m × n => (ν q).toReal).symm
      rw [hprod]
      have h1 : (∑ q : m × n, ν q) = 1 := by
        simpa [tsum_fintype] using ν.tsum_coe
      rw [← ENNReal.toReal_sum (fun q _ => ν.apply_ne_top q), h1, ENNReal.toReal_one]
    calc ∑ i : m, ∑ j : n, |W i j|
        ≤ ∑ i : m, ∑ j : n, max α 1 * (ν (i, j)).toReal := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          simp only [W, of_apply]
          have hν : 0 ≤ (ν (i, j)).toReal := ENNReal.toReal_nonneg
          by_cases h : M i j = 0
          · simp only [ne_eq, h, not_true_eq_false, ↓reduceIte, abs_neg, abs_of_nonneg hν]
            calc (ν (i, j)).toReal = 1 * (ν (i, j)).toReal := (one_mul _).symm
              _ ≤ max α 1 * (ν (i, j)).toReal := mul_le_mul_of_nonneg_right (le_max_right _ _) hν
          · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte,
              abs_of_nonneg (mul_nonneg hα hν)]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hν
      _ = max α 1 * ∑ i : m, ∑ j : n, (ν (i, j)).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = max α 1 := by rw [hprob, mul_one]
  have hmul : ε * (∑ i : m, ∑ j : n, |W i j|) ≤ ε * max α 1 :=
    mul_le_mul_of_nonneg_left hWsum hε
  linarith

end HyperplaneSeparation

/-! ### Exact extension complexity of canonical polytopes -/

section CanonicalPolytopes

/-! #### The standard simplex -/

/-- The standard `|ι|`-simplex `{x : ι → K | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}`. -/
@[expose] def standardSimplex (K ι : Type*) [Semiring K] [PartialOrder K] [Fintype ι] :
    Set (ι → K) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- The `|ι| + 1` vertices of `standardSimplex K ι`: the origin `0` and the standard basis
vectors `Pi.single i 1`. -/
@[expose] def simplexVertex (K : Type*) {ι : Type*} [Zero K] [One K] [DecidableEq ι] :
    Option ι → ι → K
  | none => 0
  | some i => Pi.single i 1

/-- The `|ι| + 1` facet inequality rows of `standardSimplex K ι`. -/
def simplexMatrix (K ι : Type*) [Ring K] [DecidableEq ι] : Matrix (Option ι) ι K :=
  of fun o => Option.elim o (fun _ => 1) fun i => -Pi.single i 1

/-- The right-hand side vector of `simplexMatrix K ι`. -/
def simplexRhs (K ι : Type*) [Zero K] [One K] : Option ι → K
  | none => 1
  | some _ => 0

/-- Inequality description of `standardSimplex K ι`. -/
theorem standardSimplex_eq_setOf_mulVec_le {K ι : Type*} [CommRing K] [PartialOrder K]
    [IsOrderedAddMonoid K] [Fintype ι] [DecidableEq ι] :
    standardSimplex K ι = {x | simplexMatrix K ι *ᵥ x ≤ simplexRhs K ι} := by
  ext x
  simp only [standardSimplex, Set.mem_ofPred_eq, Pi.le_def, mulVec]
  constructor
  · rintro ⟨h0, hsum⟩ o
    cases o with
    | none =>
      simpa [simplexMatrix, simplexRhs, dotProduct] using hsum
    | some i =>
      change (-Pi.single i (1 : K)) ⬝ᵥ x ≤ 0
      rw [neg_dotProduct, single_dotProduct, one_mul, neg_nonpos]
      exact h0 i
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi : (-Pi.single i (1 : K)) ⬝ᵥ x ≤ 0 := h (some i)
      rwa [neg_dotProduct, single_dotProduct, one_mul, neg_nonpos] at hi
    · simpa [simplexMatrix, simplexRhs, dotProduct] using h none

/-- Vertex convex-hull description of `standardSimplex K ι`. -/
theorem standardSimplex_eq_convexHull {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [DecidableEq ι] :
    standardSimplex K ι = convexHull K (Set.range (simplexVertex K)) := by
  refine subset_antisymm ?_ ?_
  · intro x ⟨h0, hsum⟩
    let w : Option ι → K := fun o => Option.elim o (1 - ∑ i, x i) x
    have hx : x = ∑ o : Option ι, w o • simplexVertex K o := by
      ext j
      rw [Finset.sum_apply, Fintype.sum_option]
      simp only [w, simplexVertex, Option.elim_none, Option.elim_some, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, mul_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hx]
    refine Convex.sum_mem (convex_convexHull K _) ?_ ?_ fun o _ =>
      subset_convexHull K _ ⟨o, rfl⟩
    · intro o _
      cases o with
      | none => exact sub_nonneg.2 hsum
      | some i => exact h0 i
    · rw [Fintype.sum_option]
      simp only [w, Option.elim_none, Option.elim_some]
      ring
  · rw [standardSimplex_eq_setOf_mulVec_le]
    refine convexHull_range_subset_setOf_mulVec_le fun o => ?_
    change simplexVertex K o ∈ {x | simplexMatrix K ι *ᵥ x ≤ simplexRhs K ι}
    rw [← standardSimplex_eq_setOf_mulVec_le]
    cases o with
    | none =>
      exact ⟨fun _ => le_rfl, by
        simp only [simplexVertex, Pi.zero_apply, Finset.sum_const_zero, zero_le_one]⟩
    | some j =>
      refine ⟨fun i => ?_, ?_⟩
      · simp only [simplexVertex, Pi.single_apply]
        split_ifs <;> norm_num
      · simp only [simplexVertex, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact le_rfl

/-- The slack matrix of `standardSimplex K ι` is the `(Option ι)`-indexed identity matrix. -/
theorem slackMatrix_standardSimplex {K ι : Type*} [Ring K] [Fintype ι] [DecidableEq ι] :
    (simplexMatrix K ι).slackMatrix (simplexRhs K ι) (simplexVertex K) = 1 := by
  ext o₁ o₂
  rw [slackMatrix_apply, Matrix.one_apply]
  cases o₁ <;> cases o₂ <;>
    simp [simplexMatrix, simplexRhs, simplexVertex, dotProduct, Pi.single_apply, eq_comm]

/-- **Exact extension complexity of the standard simplex**: for nonempty `ι`,
`xc (standardSimplex K ι) = |ι| + 1`, with lower bound witnessed by a diagonal fooling set. -/
theorem extensionComplexity_standardSimplex {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [Nonempty ι] :
    extensionComplexity (standardSimplex K ι) = Fintype.card ι + 1 := by
  classical
  have hnt : (standardSimplex K ι).Nontrivial := by
    rw [standardSimplex_eq_convexHull]
    let i₀ := Classical.arbitrary ι
    refine nontrivial_convexHull_range_iff.2 ⟨none, some i₀, fun h => ?_⟩
    have := congrFun h i₀
    simp [simplexVertex] at this
  refine le_antisymm ?_ ?_
  · rw [standardSimplex_eq_setOf_mulVec_le]
    simpa only [Fintype.card_option, Nat.cast_add, Nat.cast_one] using
      extensionComplexity_setOf_mulVec_le_le (simplexMatrix K ι) (simplexRhs K ι)
  · let S : Finset (Option ι × Option ι) := Finset.univ.image fun o => (o, o)
    have hS : Cslib.Communication.IsFoolingSet
        (fun i j => decide ((simplexMatrix K ι).slackMatrix (simplexRhs K ι) (simplexVertex K)
          i j ≠ 0)) true S := by
      rw [slackMatrix_standardSimplex]
      refine ⟨?_, ?_⟩
      · intro q hq
        obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hq
        simp
      · intro q hq q' hq' h1 _
        obtain ⟨o₁, -, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨o₂, -, rfl⟩ := Finset.mem_image.1 hq'
        have hne : (1 : Matrix (Option ι) (Option ι) K) o₁ o₂ ≠ 0 := by simpa using h1
        have heq : o₁ = o₂ := by
          by_contra hne'
          exact hne (by simp [hne'])
        subst heq
        rfl
    have hcard : S.card = Fintype.card ι + 1 := by
      rw [Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, Finset.card_univ,
        Fintype.card_option]
    have hlow := Cslib.Communication.Nondeterministic.card_le_extensionComplexity_of_isFoolingSet
      standardSimplex_eq_setOf_mulVec_le standardSimplex_eq_convexHull hnt hS
    simpa only [hcard, Nat.cast_add, Nat.cast_one] using hlow

/-! #### The unit hypercube and the cross-polytope -/

/-- The unit hypercube `[0, 1]^ι` in `ι → K`. -/
@[expose] def unitHypercube (K ι : Type*) [Zero K] [One K] [LE K] : Set (ι → K) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- The `2 ^ |ι|` vertices of `unitHypercube K ι`. -/
@[expose] def cubeVertex (K : Type*) {ι : Type*} [Zero K] [One K] (b : ι → Bool) : ι → K :=
  fun i => if b i then 1 else 0

/-- The `2 * |ι|` facet inequality rows of `unitHypercube K ι`. -/
def cubeMatrix (K ι : Type*) [Ring K] [DecidableEq ι] : Matrix (ι × Bool) ι K :=
  of fun p => if p.2 then Pi.single p.1 1 else -Pi.single p.1 1

/-- The right-hand side vector of `cubeMatrix K ι`. -/
def cubeRhs (K ι : Type*) [Zero K] [One K] : ι × Bool → K :=
  fun p => if p.2 then 1 else 0

/-- Inequality description of `unitHypercube K ι`. -/
theorem unitHypercube_eq_setOf_mulVec_le {K ι : Type*} [CommRing K] [PartialOrder K]
    [IsOrderedAddMonoid K] [Fintype ι] [DecidableEq ι] :
    unitHypercube K ι = {x | cubeMatrix K ι *ᵥ x ≤ cubeRhs K ι} := by
  ext x
  simp only [unitHypercube, Set.mem_ofPred_eq, Pi.le_def, mulVec]
  constructor
  · rintro hx ⟨i, b⟩
    cases b with
    | false =>
      change (-Pi.single i (1 : K)) ⬝ᵥ x ≤ 0
      rw [neg_dotProduct, single_dotProduct, one_mul, neg_nonpos]
      exact (hx i).1
    | true =>
      change (Pi.single i (1 : K)) ⬝ᵥ x ≤ 1
      rw [single_dotProduct, one_mul]
      exact (hx i).2
  · intro h i
    refine ⟨?_, ?_⟩
    · have hi : (-Pi.single i (1 : K)) ⬝ᵥ x ≤ 0 := h (i, false)
      rwa [neg_dotProduct, single_dotProduct, one_mul, neg_nonpos] at hi
    · have hi : (Pi.single i (1 : K)) ⬝ᵥ x ≤ 1 := h (i, true)
      rwa [single_dotProduct, one_mul] at hi

/-- Vertex convex-hull description of `unitHypercube K ι`. -/
theorem unitHypercube_eq_convexHull {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite ι] :
    unitHypercube K ι = convexHull K (Set.range (cubeVertex K)) := by
  classical
  have := Fintype.ofFinite ι
  refine subset_antisymm ?_ ?_
  · intro x hx
    let f : ι → Bool → K := fun i b => if b then x i else 1 - x i
    let w : (ι → Bool) → K := fun b => ∏ i : ι, f i (b i)
    have hw0 : ∀ b, 0 ≤ w b := fun b =>
      Finset.prod_nonneg fun i _ => by
        cases hbi : b i
        · simpa [f] using sub_nonneg.2 (hx i).2
        · simpa [f] using (hx i).1
    have hw1 : ∑ b : ι → Bool, w b = 1 := by
      have h := (Fintype.prod_sum f).symm
      simpa only [w, Fintype.sum_bool, f, ↓reduceIte, Bool.false_eq_true, add_sub_cancel,
        Finset.prod_const_one] using h
    have hx_eq : x = ∑ b : ι → Bool, w b • cubeVertex K b := by
      ext j
      rw [Finset.sum_apply]
      let g : ι → Bool → K := fun i c => if i = j then (if c then x i else 0) else f i c
      have hterm : ∀ b : ι → Bool, (w b • cubeVertex K b) j = ∏ i : ι, g i (b i) := fun b => by
        simp only [Pi.smul_apply, smul_eq_mul, w, cubeVertex]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (b i)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i => g i (b i)) (Finset.mem_univ j)]
        have hrest : ∏ i ∈ Finset.univ.erase j, f i (b i) =
            ∏ i ∈ Finset.univ.erase j, g i (b i) :=
          Finset.prod_congr rfl fun i hi => by
            simp [g, (Finset.mem_erase.1 hi).1]
        rw [hrest]
        cases hbj : b j <;> simp [g, f, mul_comm]
      calc x j = ∏ i : ι, ∑ c : Bool, g i c := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ c : Bool, g i c)
              (Finset.mem_univ j)]
            have h1 : ∑ c : Bool, g j c = x j := by simp [g]
            have h2 : ∏ i ∈ Finset.univ.erase j, ∑ c : Bool, g i c = 1 :=
              Finset.prod_eq_one fun i hi => by
                simp [g, f, (Finset.mem_erase.1 hi).1]
            rw [h1, h2, mul_one]
        _ = ∑ b : ι → Bool, ∏ i : ι, g i (b i) := Fintype.prod_sum g
        _ = ∑ b : ι → Bool, (w b • cubeVertex K b) j :=
            Finset.sum_congr rfl fun b _ => (hterm b).symm
    rw [hx_eq]
    exact Convex.sum_mem (convex_convexHull K _) (fun b _ => hw0 b) hw1
      fun b _ => subset_convexHull K _ ⟨b, rfl⟩
  · rw [unitHypercube_eq_setOf_mulVec_le]
    refine convexHull_range_subset_setOf_mulVec_le fun b => ?_
    change cubeVertex K b ∈ {x | cubeMatrix K ι *ᵥ x ≤ cubeRhs K ι}
    rw [← unitHypercube_eq_setOf_mulVec_le]
    intro i
    cases hb : b i <;> simp [cubeVertex, hb]

/-- The slack matrix of `unitHypercube K ι`: entry `((i, s), b)` is `0` when `b i = s` and `1`
otherwise. -/
theorem slackMatrix_unitHypercube {K ι : Type*} [Ring K] [Fintype ι] [DecidableEq ι]
    (p : ι × Bool) (b : ι → Bool) :
    (cubeMatrix K ι).slackMatrix (cubeRhs K ι) (cubeVertex K) p b =
      if b p.1 = p.2 then 0 else 1 := by
  rcases p with ⟨i, s⟩
  rw [slackMatrix_apply]
  cases s with
  | false =>
    change 0 - (-Pi.single i (1 : K)) ⬝ᵥ cubeVertex K b = _
    rw [neg_dotProduct, single_dotProduct, one_mul, sub_neg_eq_add, zero_add]
    cases hbi : b i <;> simp [cubeVertex, hbi]
  | true =>
    change 1 - (Pi.single i (1 : K)) ⬝ᵥ cubeVertex K b = _
    rw [single_dotProduct, one_mul]
    cases hbi : b i <;> simp [cubeVertex, hbi]

/-- Elementary inequality `k ≤ 2 ^ (k - 1)` for all positive natural numbers `k`. -/
private theorem le_two_pow_pred {k : ℕ} (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ]
    omega

/-- **Exact nonnegative rank of the hypercube slack matrix** (`2 * |ι|` for nonempty `ι`), proved
via the support-restricted hyperplane separation bound. -/
theorem nonnegRank_slackMatrix_unitHypercube {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ((cubeMatrix K ι).slackMatrix (cubeRhs K ι) (cubeVertex K)).nonnegRank =
      2 * Fintype.card ι := by
  let S := (cubeMatrix K ι).slackMatrix (cubeRhs K ι) (cubeVertex K)
  have hS : ∀ p b, S p b = if b p.1 = p.2 then 0 else 1 := slackMatrix_unitHypercube
  change S.nonnegRank = 2 * Fintype.card ι
  refine le_antisymm ?_ ?_
  · have hnn : ∀ p b, 0 ≤ S p b := fun p b => by
      rw [hS]
      split_ifs <;> norm_num
    have hle := Matrix.nonnegRank_le_card_height hnn
    simpa only [Fintype.card_prod, Fintype.card_bool, mul_comm, Nat.cast_mul,
      Nat.cast_ofNat] using hle
  · refine Matrix.le_nonnegRank_iff.2 fun r hfac => ?_
    have hW : ∀ (I : Finset (ι × Bool)) (J : Finset (ι → Bool)),
        (∀ p ∈ I, ∀ b ∈ J, S p b ≠ 0) →
        ∑ _p ∈ I, ∑ _b ∈ J, (1 : K) ≤ (2 ^ (Fintype.card ι - 1) : ℕ) := by
      intro I J hIJ
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hnat : I.card * J.card ≤ 2 ^ (Fintype.card ι - 1) := by
        by_cases hI : I.Nonempty
        · by_cases hJ : J.Nonempty
          · obtain ⟨b₀, hb₀⟩ := hJ
            have hInj : Set.InjOn Prod.fst (I : Set (ι × Bool)) := by
              intro p hp q hq heq
              have hpne : b₀ p.1 ≠ p.2 := by
                have hnz := hIJ p hp b₀ hb₀
                rw [hS] at hnz
                intro h; exact hnz (by simp [h])
              have hqne : b₀ q.1 ≠ q.2 := by
                have hnz := hIJ q hq b₀ hb₀
                rw [hS] at hnz
                intro h; exact hnz (by simp [h])
              have h2 : p.2 = q.2 := by
                rw [heq] at hpne
                cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp_all
              exact Prod.ext heq h2
            let Kcoords : Finset ι := I.image Prod.fst
            have hKcard : Kcoords.card = I.card := Finset.card_image_of_injOn hInj
            have hIpos : 1 ≤ I.card := Finset.card_pos.2 hI
            have hIle : I.card ≤ Fintype.card ι := hKcard ▸ Finset.card_le_univ Kcoords
            have hJle : J.card ≤ 2 ^ (Fintype.card ι - I.card) := by
              let rest := (Finset.univ : Finset ι) \ Kcoords
              let proj : (ι → Bool) → (rest → Bool) := fun b i => b i.1
              have hprojInj : Set.InjOn proj (J : Set (ι → Bool)) := by
                intro b₁ hb₁ b₂ hb₂ heq
                ext i
                by_cases hi : i ∈ Kcoords
                · obtain ⟨p, hpI, rfl⟩ := Finset.mem_image.1 hi
                  have h1 : b₁ p.1 ≠ p.2 := by
                    have hnz := hIJ p hpI b₁ hb₁
                    rw [hS] at hnz
                    intro h; exact hnz (by simp [h])
                  have h2 : b₂ p.1 ≠ p.2 := by
                    have hnz := hIJ p hpI b₂ hb₂
                    rw [hS] at hnz
                    intro h; exact hnz (by simp [h])
                  cases hb1 : b₁ p.1 <;> cases hb2 : b₂ p.1 <;> simp_all
                · have hirest : i ∈ rest := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
                  exact congrFun heq ⟨i, hirest⟩
              have hcard_rest : rest.card = Fintype.card ι - I.card := by
                rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hKcard]
              calc J.card = (J.image proj).card := (Finset.card_image_of_injOn hprojInj).symm
                _ ≤ Fintype.card (rest → Bool) := Finset.card_le_univ _
                _ = 2 ^ rest.card := by simp [Fintype.card_bool]
                _ = 2 ^ (Fintype.card ι - I.card) := by rw [hcard_rest]
            calc I.card * J.card
                ≤ I.card * 2 ^ (Fintype.card ι - I.card) := Nat.mul_le_mul_left _ hJle
              _ ≤ 2 ^ (I.card - 1) * 2 ^ (Fintype.card ι - I.card) :=
                  Nat.mul_le_mul_right _ (le_two_pow_pred hIpos)
              _ = 2 ^ ((I.card - 1) + (Fintype.card ι - I.card)) := (pow_add 2 _ _).symm
              _ = 2 ^ (Fintype.card ι - 1) := by congr 1; omega
          · rw [Finset.not_nonempty_iff_eq_empty.1 hJ, Finset.card_empty, mul_zero]
            exact Nat.zero_le _
        · rw [Finset.not_nonempty_iff_eq_empty.1 hI, Finset.card_empty, zero_mul]
          exact Nat.zero_le _
      exact_mod_cast hnat
    have hSB : ∀ p b, S p b ≤ (1 : K) := fun p b => by
      rw [hS]
      split_ifs <;> norm_num
    have hbound := hyperplaneSeparation_support_bound (W := of fun _ _ => (1 : K))
      (B := (1 : K)) (γ := ((2 ^ (Fintype.card ι - 1) : ℕ) : K))
      zero_le_one (Nat.cast_nonneg _) hSB hW hfac
    have hsum : ∑ p : ι × Bool, ∑ b : ι → Bool, (of fun _ _ => (1 : K)) p b * S p b =
        ((Fintype.card ι * 2 ^ Fintype.card ι : ℕ) : K) := by
      simp only [of_apply, one_mul]
      rw [Finset.sum_comm (f := fun p b => S p b)]
      have hcol : ∀ b : ι → Bool, ∑ p : ι × Bool, S p b = (Fintype.card ι : K) := fun b => by
        rw [Fintype.sum_prod_type]
        calc ∑ i : ι, ∑ s : Bool, S (i, s) b
            = ∑ _i : ι, (1 : K) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Fintype.sum_bool, hS, hS]
              cases b i <;> simp
          _ = (Fintype.card ι : K) := by simp
      simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    rw [hsum, mul_one] at hbound
    have hnat_bound : Fintype.card ι * 2 ^ Fintype.card ι ≤ r * 2 ^ (Fintype.card ι - 1) := by
      exact_mod_cast hbound
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hpow : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hpow] at hnat_bound
    have h2pos : 0 < 2 ^ (Fintype.card ι - 1) := by positivity
    have hrge : 2 * Fintype.card ι ≤ r :=
      Nat.le_of_mul_le_mul_right (by linarith) h2pos
    exact_mod_cast hrge

/-- **Exact extension complexity of the unit hypercube**: for nonempty `ι`,
`xc (unitHypercube K ι) = 2 * |ι|`. -/
theorem extensionComplexity_unitHypercube {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [Nonempty ι] :
    extensionComplexity (unitHypercube K ι) = 2 * Fintype.card ι := by
  classical
  have hnt : (unitHypercube K ι).Nontrivial := by
    rw [unitHypercube_eq_convexHull]
    let i₀ := Classical.arbitrary ι
    refine nontrivial_convexHull_range_iff.2 ⟨fun _ => false, fun _ => true, fun h => ?_⟩
    have := congrFun h i₀
    simp [cubeVertex] at this
  rw [extensionComplexity_eq_nonnegRank_slackMatrix unitHypercube_eq_setOf_mulVec_le
    unitHypercube_eq_convexHull hnt, nonnegRank_slackMatrix_unitHypercube]

/-- The cross-polytope `{x : ι → K | ∀ σ : ι → Bool, ∑ i, (±1) * x i ≤ 1}`, which has `2 ^ |ι|`
sign-vector facets. -/
@[expose] def crossPolytope (K ι : Type*) [Ring K] [PartialOrder K] [Fintype ι] :
    Set (ι → K) :=
  {x | ∀ σ : ι → Bool, ∑ i : ι, (if σ i then (1 : K) else -1) * x i ≤ 1}

/-- The `2 * |ι|` signed unit-vector vertices `± e_i` of `crossPolytope K ι`. -/
@[expose] def crossVertex (K : Type*) {ι : Type*} [Ring K] [DecidableEq ι] (p : ι × Bool) :
    ι → K :=
  (if p.2 then (1 : K) else -1) • Pi.single p.1 1

/-- The `2 ^ |ι|` facet inequality rows of `crossPolytope K ι`. -/
def crossMatrix (K ι : Type*) [Ring K] : Matrix (ι → Bool) ι K :=
  of fun σ i => if σ i then 1 else -1

/-- Inequality description of `crossPolytope K ι` with `2 ^ |ι|` inequalities. -/
theorem crossPolytope_eq_setOf_mulVec_le {K ι : Type*} [Ring K] [PartialOrder K] [Fintype ι] :
    crossPolytope K ι = {x | crossMatrix K ι *ᵥ x ≤ fun _ => 1} := by
  ext x
  simp only [crossPolytope, Set.mem_ofPred_eq, Pi.le_def, mulVec, dotProduct, crossMatrix,
    of_apply]

/-- Characterization of `crossPolytope K ι` as the `ℓ₁` unit ball `{x | ∑ i, |x i| ≤ 1}`. -/
theorem mem_crossPolytope_iff_sum_abs_le_one {K ι : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] {x : ι → K} :
    x ∈ crossPolytope K ι ↔ ∑ i : ι, |x i| ≤ 1 := by
  constructor
  · intro hx
    have hσ := hx fun i => decide (0 ≤ x i)
    refine le_trans ?_ hσ
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : 0 ≤ x i
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  · intro hsum σ
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum
    cases hσ : σ i
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      exact neg_le_abs (x i)
    · simp only [↓reduceIte, one_mul]
      exact le_abs_self (x i)

/-- Vertex convex-hull description of `crossPolytope K ι` for nonempty `ι`. -/
theorem crossPolytope_eq_convexHull {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    crossPolytope K ι = convexHull K (Set.range (crossVertex K)) := by
  refine subset_antisymm ?_ ?_
  · intro x hx
    have hsum : ∑ i : ι, |x i| ≤ 1 := mem_crossPolytope_iff_sum_abs_le_one.1 hx
    let i₀ := Classical.arbitrary ι
    let rem : K := (1 - ∑ i : ι, |x i|) / 2
    have hrem : 0 ≤ rem := div_nonneg (sub_nonneg.2 hsum) (by norm_num)
    let w : ι × Bool → K := fun p =>
      (if p.2 then (if 0 ≤ x p.1 then x p.1 else 0) else (if 0 ≤ x p.1 then 0 else -x p.1)) +
        if p.1 = i₀ then rem else 0
    have hw0 : ∀ p, 0 ≤ w p := fun p => by
      dsimp only [w]
      have h1 : 0 ≤ if p.2 then (if 0 ≤ x p.1 then x p.1 else 0)
          else (if 0 ≤ x p.1 then 0 else -x p.1) := by
        cases p.2 with
        | false =>
          by_cases h : 0 ≤ x p.1
          · simp [h]
          · simp [h]; linarith
        | true =>
          by_cases h : 0 ≤ x p.1
          · simp [h]
          · simp [h]
      have h2 : 0 ≤ if p.1 = i₀ then rem else 0 := by split_ifs <;> [exact hrem; exact le_rfl]
      exact add_nonneg h1 h2
    have hw1 : ∑ p : ι × Bool, w p = 1 := by
      rw [Fintype.sum_prod_type]
      have hpair : ∀ i : ι, ∑ s : Bool, w (i, s) = |x i| + if i = i₀ then 2 * rem else 0 :=
        fun i => by
          rw [Fintype.sum_bool]
          dsimp only [w]
          by_cases h : 0 ≤ x i
          · simp only [h, ↓reduceIte, Bool.false_eq_true, abs_of_nonneg h]
            split_ifs <;> ring
          · simp only [h, ↓reduceIte, Bool.false_eq_true, abs_of_neg (lt_of_not_ge h)]
            split_ifs <;> ring
      simp only [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [rem]
      ring
    have hx_eq : x = ∑ p : ι × Bool, w p • crossVertex K p := by
      ext j
      rw [Finset.sum_apply, Fintype.sum_prod_type]
      have hrow : ∀ i : ι, ∑ s : Bool, (w (i, s) • crossVertex K (i, s)) j =
          if i = j then x i else 0 := fun i => by
        rw [Fintype.sum_bool]
        simp only [Pi.smul_apply, smul_eq_mul, crossVertex, Pi.single_apply, Bool.false_eq_true,
          ↓reduceIte, one_mul, neg_one_mul]
        by_cases hij : j = i
        · subst hij
          simp only [↓reduceIte, mul_one, mul_neg, w]
          by_cases h : 0 ≤ x j <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;>
            split_ifs <;> ring
        · have hij' : i ≠ j := Ne.symm hij
          simp [hij, hij']
      simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hx_eq]
    exact Convex.sum_mem (convex_convexHull K _) (fun p _ => hw0 p) hw1
      fun p _ => subset_convexHull K _ ⟨p, rfl⟩
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨⟨j, s⟩, rfl⟩
      rw [mem_crossPolytope_iff_sum_abs_le_one]
      have hterm : ∀ i : ι, |crossVertex K (j, s) i| = if i = j then 1 else 0 := fun i => by
        simp only [crossVertex, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          cases s <;> simp
        · simp [hij]
      simp [hterm]
    · rw [crossPolytope_eq_setOf_mulVec_le]
      intro x hx y hy a b ha hb hab σ
      simp only [Set.mem_ofPred_eq, Pi.le_def] at hx hy ⊢
      have hlin : (crossMatrix K ι *ᵥ (a • x + b • y)) σ =
          a * (crossMatrix K ι *ᵥ x) σ + b * (crossMatrix K ι *ᵥ y) σ := by
        rw [mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul]
      rw [hlin]
      calc a * (crossMatrix K ι *ᵥ x) σ + b * (crossMatrix K ι *ᵥ y) σ
          ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx σ) ha)
              (mul_le_mul_of_nonneg_left (hy σ) hb)
        _ = 1 := by linarith

/-- Polar duality of slack matrices: the slack matrix of `crossPolytope K ι` is twice the
transpose of the slack matrix of `unitHypercube K ι`. -/
theorem slackMatrix_crossPolytope_eq_two_smul_transpose {K ι : Type*} [Ring K]
    [Fintype ι] [DecidableEq ι] :
    (crossMatrix K ι).slackMatrix (fun _ => 1) (crossVertex K) =
      (2 : K) • ((cubeMatrix K ι).slackMatrix (cubeRhs K ι) (cubeVertex K))ᵀ := by
  ext σ p
  rcases p with ⟨j, s⟩
  rw [slackMatrix_apply, Matrix.smul_apply, Matrix.transpose_apply, slackMatrix_unitHypercube]
  simp only [crossMatrix, crossVertex, of_apply, dotProduct, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases hσ : σ j <;> cases s <;> norm_num

/-- **Exact extension complexity of the cross-polytope**: for nonempty `ι`,
`xc (crossPolytope K ι) = 2 * |ι|`, achieving an exponential compression relative to its
`2 ^ |ι|` facets. -/
theorem extensionComplexity_crossPolytope {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [Nonempty ι] :
    extensionComplexity (crossPolytope K ι) = 2 * Fintype.card ι := by
  classical
  have hnt : (crossPolytope K ι).Nontrivial := by
    rw [crossPolytope_eq_convexHull]
    let i₀ := Classical.arbitrary ι
    refine nontrivial_convexHull_range_iff.2 ⟨(i₀, true), (i₀, false), fun h => ?_⟩
    have := congrFun h i₀
    simp only [crossVertex, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, ↓reduceIte,
      Bool.false_eq_true, one_mul, neg_one_mul] at this
    linarith
  rw [extensionComplexity_eq_nonnegRank_slackMatrix crossPolytope_eq_setOf_mulVec_le
    crossPolytope_eq_convexHull hnt, slackMatrix_crossPolytope_eq_two_smul_transpose,
    nonnegRank_smul_eq (by norm_num : (0 : K) < 2), nonnegRank_transpose,
    nonnegRank_slackMatrix_unitHypercube]

/-- Explicit polyhedron description for the `2 * |ι|`-inequality geometric linear extension of
`crossPolytope K ι`: the probability simplex `{y : ι × Bool → K | -y ≤ 0 ∧ ∑ p, y p = 1}`. -/
def crossExtensionDesc (K ι : Type*) [Ring K] [DecidableEq ι] :
    PolyhedronDesc K (ι × Bool) (ι × Bool) Unit where
  ineqMatrix := -1
  ineqRhs := 0
  eqMatrix := of fun _ _ => 1
  eqRhs := fun _ => 1

/-- Linear projection `π y i = y (i, true) - y (i, false)` mapping the `2 * |ι|`-variable
probability simplex onto `crossPolytope K ι`. -/
def crossExtensionProj (K ι : Type*) [CommRing K] :
    (ι × Bool → K) →ₗ[K] (ι → K) where
  toFun y i := y (i, true) - y (i, false)
  map_add' y₁ y₂ := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' c y := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **Explicit `2 * |ι|`-inequality geometric linear extended formulation of `crossPolytope K ι`**:
for nonempty `ι`, `crossExtensionProj K ι` projects the `2 * |ι|`-inequality simplex
`crossExtensionDesc K ι` onto `crossPolytope K ι`. -/
theorem isLinearExtension_crossPolytope {K ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsLinearExtension (crossPolytope K ι) (crossExtensionDesc K ι) (crossExtensionProj K ι) := by
  ext x
  simp only [Set.mem_image, PolyhedronDesc.toSet, Set.mem_ofPred_eq,
    crossExtensionDesc, neg_mulVec, one_mulVec, Pi.le_def, Pi.zero_apply,
    neg_nonpos, mem_crossPolytope_iff_sum_abs_le_one]
  constructor
  · rintro ⟨y, ⟨hy0, hyeq⟩, rfl⟩
    have hsum1 : ∑ p : ι × Bool, y p = 1 := by
      simpa [mulVec, dotProduct] using congrFun hyeq ()
    calc ∑ i : ι, |crossExtensionProj K ι y i|
        ≤ ∑ i : ι, (y (i, true) + y (i, false)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [crossExtensionProj, LinearMap.coe_mk, AddHom.coe_mk]
          calc |y (i, true) - y (i, false)|
              ≤ |y (i, true)| + |y (i, false)| := abs_sub _ _
            _ = y (i, true) + y (i, false) := by
                rw [abs_of_nonneg (hy0 (i, true)), abs_of_nonneg (hy0 (i, false))]
      _ = ∑ p : ι × Bool, y p := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_bool]
      _ = 1 := hsum1
  · intro hsum
    let i₀ := Classical.arbitrary ι
    let rem : K := (1 - ∑ i : ι, |x i|) / 2
    have hrem : 0 ≤ rem := div_nonneg (sub_nonneg.2 hsum) (by norm_num)
    let y : ι × Bool → K := fun p =>
      (if p.2 then (if 0 ≤ x p.1 then x p.1 else 0) else (if 0 ≤ x p.1 then 0 else -x p.1)) +
        if p.1 = i₀ then rem else 0
    refine ⟨y, ⟨fun p => ?_, funext fun _ => ?_⟩, ?_⟩
    · dsimp only [y]
      have h1 : 0 ≤ if p.2 then (if 0 ≤ x p.1 then x p.1 else 0)
          else (if 0 ≤ x p.1 then 0 else -x p.1) := by
        cases p.2 with
        | false =>
          by_cases h : 0 ≤ x p.1
          · simp [h]
          · simp [h]; linarith
        | true =>
          by_cases h : 0 ≤ x p.1
          · simp [h]
          · simp [h]
      have h2 : 0 ≤ if p.1 = i₀ then rem else 0 := by split_ifs <;> [exact hrem; exact le_rfl]
      exact add_nonneg h1 h2
    · change ∑ p : ι × Bool, (1 : K) * y p = 1
      simp only [one_mul, Fintype.sum_prod_type]
      have hpair : ∀ i : ι, ∑ s : Bool, y (i, s) = |x i| + if i = i₀ then 2 * rem else 0 :=
        fun i => by
          rw [Fintype.sum_bool]
          dsimp only [y]
          by_cases h : 0 ≤ x i
          · simp only [h, ↓reduceIte, Bool.false_eq_true, abs_of_nonneg h]
            split_ifs <;> ring
          · simp only [h, ↓reduceIte, Bool.false_eq_true, abs_of_neg (lt_of_not_ge h)]
            split_ifs <;> ring
      simp only [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [rem]
      ring
    · ext i
      simp only [crossExtensionProj, LinearMap.coe_mk, AddHom.coe_mk, y, ↓reduceIte,
        Bool.false_eq_true]
      by_cases h : 0 ≤ x i
      · simp only [h, ↓reduceIte]
        split_ifs <;> ring
      · simp only [h, ↓reduceIte]
        split_ifs <;> ring

/-- Concrete non-vacuity instance: the 4-dimensional cross-polytope has `2⁴ = 16` facets, yet its
extension complexity is exactly `8`. -/
theorem extensionComplexity_crossPolytope_fin_four :
    extensionComplexity (crossPolytope ℚ (Fin 4)) = 8 := by
  rw [extensionComplexity_crossPolytope, Fintype.card_fin]
  norm_num

/-- Concrete non-vacuity instance: the 3-dimensional standard simplex has extension complexity
exactly `4`. -/
theorem extensionComplexity_standardSimplex_fin_three :
    extensionComplexity (standardSimplex ℚ (Fin 3)) = 4 := by
  rw [extensionComplexity_standardSimplex, Fintype.card_fin]
  norm_num

end CanonicalPolytopes

/-! ### Exponential rectangle-corruption lower bounds -/

section ExponentialLowerBounds

open Cslib.Communication.Disjointness

/-- The `0/1` disjointness matrix on subsets of `U`: entry `(x, y)` is `1` when `Disjoint x y`
and `0` otherwise. -/
@[expose] def disjMatrix (K : Type*) [Zero K] [One K] (U : Type*) [DecidableEq U] :
    Matrix (Finset U) (Finset U) K :=
  of fun x y => if Disjoint x y then 1 else 0

/-- **Exponential approximate nonnegative rank lower bound for the disjointness matrix**:
for `|U| = 2 * m + 1` and `48 * r ≤ m + 1`, any entrywise nonnegative `ε`-approximation `M'` of
`disjMatrix ℝ U` with nonnegative rank at most `k` satisfies
`1 / 36 - ε ≤ k * (1 + ε) * ((27 / 32) ^ r / 2)`. -/
theorem disjMatrix_approxNonnegRank_lowerBound {U : Type*} [Fintype U] [DecidableEq U]
    {m r k : ℕ} (hU : Fintype.card U = 2 * m + 1) (hr : 48 * r ≤ m + 1)
    {M' : Matrix (Finset U) (Finset U) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ x y, |M' x y - disjMatrix ℝ U x y| ≤ ε)
    (hfac : M'.HasNonnegFactorization (Fin k)) :
    1 / 36 - ε ≤ (k : ℝ) * (1 + ε) * ((27 / 32 : ℝ) ^ r / 2) := by
  have hM'B : ∀ x y, M' x y ≤ 1 + ε := fun x y => by
    have h1 : M' x y - disjMatrix ℝ U x y ≤ ε := (le_abs_self _).trans (happrox x y)
    have h2 : disjMatrix ℝ U x y ≤ 1 := by
      simp only [disjMatrix, of_apply]
      split_ifs <;> norm_num
    linarith
  have hgap : ∀ x y, disjMatrix ℝ U x y ≠ 0 → (1 : ℝ) ≤ disjMatrix ℝ U x y := fun x y h => by
    simp only [disjMatrix, of_apply] at h ⊢
    split_ifs at h ⊢
    · exact le_rfl
    · exact (h rfl).elim
  have hdec : (fun x y : Finset U => decide (disjMatrix ℝ U x y ≠ 0)) =
      fun x y => decide (Disjoint x y) := by
    ext x y
    simp [disjMatrix]
  have hcorr : Cslib.Communication.Corrupted (hardDist m hU)
      (fun x y => decide (disjMatrix ℝ U x y ≠ 0)) true (1 / 18) ((27 / 32) ^ r / 2) := by
    rw [hdec]
    exact corrupted_hardDist hU hr
  have hbound := approxNonnegRank_of_corrupted (B' := 1 + ε) (τ := 1) (α := 1 / 18)
    (δ := (27 / 32) ^ r / 2) (ε := ε) (by linarith) (by norm_num) hε hM'B hgap happrox hcorr hfac
  have hset : {q : Finset U × Finset U | disjMatrix ℝ U q.1 q.2 ≠ 0} =
      {q : Finset U × Finset U | decide (Disjoint q.1 q.2) = true} := by
    ext ⟨x, y⟩
    simp [disjMatrix]
  rw [hset, hardDist_toOuterMeasure_disjoint hU] at hbound
  have hmax : max (1 / 18 : ℝ) 1 = 1 := max_eq_right (by norm_num)
  rw [hmax] at hbound
  linarith

/-! #### Balanced disjoint vs unique-intersection partition weights -/

section UniqueInterCorruption

variable {U : Type*} [Fintype U] [DecidableEq U]

private def orderedParts (U : Type*) [Fintype U] [DecidableEq U] (m : ℕ) : Finset (Partition U) :=
  {T | T.point ∉ T.left ∧ T.point ∉ T.right ∧ Disjoint T.left T.right ∧
    T.left.card = m ∧ T.right.card = m}

private theorem mem_orderedParts_iff {m : ℕ} {T : Partition U} :
    T ∈ orderedParts U m ↔ T.point ∉ T.left ∧ T.point ∉ T.right ∧ Disjoint T.left T.right ∧
      T.left.card = m ∧ T.right.card = m := by
  simp only [orderedParts, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem compl_insert_eq_of_mem_orderedParts {m : ℕ} (hU : Fintype.card U = 2 * m + 1)
    {T : Partition U} (hT : T ∈ orderedParts U m) :
    (insert T.point T.right)ᶜ = T.left := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_orderedParts_iff.1 hT
  symm
  refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
  · rw [Finset.mem_compl, Finset.mem_insert, not_or]
    exact ⟨fun h => h1 (h ▸ ha), fun h => Finset.disjoint_left.1 h3 ha h⟩
  · rw [Finset.card_compl, Finset.card_insert_of_notMem h2, hU, h4, h5]
    omega

private theorem inter_eq_singleton_of_mem_orderedParts {m : ℕ} (hU : Fintype.card U = 2 * m + 1)
    {T : Partition U} (hT : T ∈ orderedParts U m) {x y : Finset U}
    (hx1 : T.point ∈ x) (hx2 : x ⊆ T.rightᶜ) (hy1 : T.point ∈ y) (hy2 : y ⊆ T.leftᶜ) :
    x ∩ y = {T.point} := by
  have hcompl := compl_insert_eq_of_mem_orderedParts hU hT
  ext u
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hux, huy⟩
    have huR : u ∉ T.right := Finset.mem_compl.1 (hx2 hux)
    have huL : u ∉ T.left := Finset.mem_compl.1 (hy2 huy)
    rw [← hcompl, Finset.mem_compl, not_not, Finset.mem_insert] at huL
    exact huL.resolve_right huR
  · rintro rfl
    exact ⟨hx1, hy1⟩

private theorem mem_orderedParts_of_mem_compl {m : ℕ} (hU : Fintype.card U = 2 * m + 1)
    {Ty : Finset U} (hTy : Ty.card = m) {i : U} (hi : i ∈ Tyᶜ) :
    (⟨i, (insert i Ty)ᶜ, Ty⟩ : Partition U) ∈ orderedParts U m := by
  rw [Finset.mem_compl] at hi
  refine mem_orderedParts_iff.2 ⟨by simp, hi,
    Finset.disjoint_left.2 fun _ ha haTy =>
      Finset.mem_compl.1 ha (Finset.mem_insert_of_mem haTy), ?_, hTy⟩
  rw [Finset.card_compl, Finset.card_insert_of_notMem hi, hU, hTy]
  omega

private theorem sum_orderedParts_eq {m : ℕ} (hU : Fintype.card U = 2 * m + 1) {M : Type*}
    [AddCommMonoid M] (F : Partition U → M) :
    ∑ T ∈ orderedParts U m, F T =
      ∑ Ty ∈ Finset.powersetCard m (Finset.univ : Finset U),
        ∑ i ∈ Tyᶜ, F ⟨i, (insert i Ty)ᶜ, Ty⟩ := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun T => ⟨T.right, T.point⟩)
    (fun x => ⟨x.2, (insert x.2 x.1)ᶜ, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨_, h2, _, _, h5⟩ := mem_orderedParts_iff.1 hT
    exact Finset.mem_sigma.2
      ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, h5⟩, Finset.mem_compl.2 h2⟩
  · intro x hx
    exact mem_orderedParts_of_mem_compl hU
      (Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hx).1).2 (Finset.mem_sigma.1 hx).2
  · intro T hT
    ext <;> simp only [compl_insert_eq_of_mem_orderedParts hU hT]
  · intro x _
    rfl
  · intro T hT
    exact congrArg F (by ext <;> simp only [compl_insert_eq_of_mem_orderedParts hU hT])

private theorem sum_orderedParts_swap {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Partition U → M) :
    ∑ T ∈ orderedParts U m, F T = ∑ T ∈ orderedParts U m, F ⟨T.point, T.right, T.left⟩ := by
  refine Finset.sum_nbij' (fun T => ⟨T.point, T.right, T.left⟩)
    (fun T => ⟨T.point, T.right, T.left⟩) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  · intro T hT
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_orderedParts_iff.1 hT
    exact mem_orderedParts_iff.2 ⟨h2, h1, h3.symm, h5, h4⟩
  · intro T hT
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_orderedParts_iff.1 hT
    exact mem_orderedParts_iff.2 ⟨h2, h1, h3.symm, h5, h4⟩

private theorem card_orderedParts {m : ℕ} (hU : Fintype.card U = 2 * m + 1) :
    (orderedParts U m).card = (Finset.powersetCard m (Finset.univ : Finset U)).card * (m + 1) := by
  rw [Finset.card_eq_sum_ones, sum_orderedParts_eq hU]
  simp only [Finset.sum_const, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun Ty hTy => by
      rw [Finset.card_compl, hU, (Finset.mem_powersetCard.1 hTy).2],
    Finset.sum_const, smul_eq_mul]
  exact congrArg (_ * ·) (by omega)

private theorem card_orderedParts_pos {m : ℕ} (hU : Fintype.card U = 2 * m + 1) :
    0 < (orderedParts U m).card := by
  rw [card_orderedParts hU, Finset.card_powersetCard, Finset.card_univ, hU]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.succ_pos m)

/-- Balanced weight on disjoint subset pairs `(x, y)` induced by uniform ordered `(1, m, m)`
partitions of a `(2 * m + 1)`-element universe. -/
noncomputable def uniqueInterWeight₀ (m : ℕ) (x y : Finset U) : ℝ :=
  (∑ T ∈ orderedParts U m,
      (if x ⊆ T.left then (1 : ℝ) else 0) * (if y ⊆ T.right then 1 else 0)) /
    (2 * (orderedParts U m).card * 4 ^ m)

/-- Balanced weight on unique-intersection subset pairs `(x, y)` (`|x ∩ y| = 1`) induced by
uniform ordered `(1, m, m)` partitions of a `(2 * m + 1)`-element universe. -/
noncomputable def uniqueInterWeight₁ (m : ℕ) (x y : Finset U) : ℝ :=
  (∑ T ∈ orderedParts U m,
      (if T.point ∈ x ∧ x ⊆ T.rightᶜ then (1 : ℝ) else 0) *
        (if T.point ∈ y ∧ y ⊆ T.leftᶜ then 1 else 0)) /
    (2 * (orderedParts U m).card * 4 ^ m)

private theorem uniqueInterWeight₀_nonneg (m : ℕ) (x y : Finset U) :
    0 ≤ uniqueInterWeight₀ m x y := by
  unfold uniqueInterWeight₀
  refine div_nonneg (Finset.sum_nonneg fun _ _ => ?_) (by positivity)
  split_ifs <;> norm_num

private theorem uniqueInterWeight₁_nonneg (m : ℕ) (x y : Finset U) :
    0 ≤ uniqueInterWeight₁ m x y := by
  unfold uniqueInterWeight₁
  refine div_nonneg (Finset.sum_nonneg fun _ _ => ?_) (by positivity)
  split_ifs <;> norm_num

private theorem disjoint_of_uniqueInterWeight₀_ne_zero {m : ℕ} {x y : Finset U}
    (h : uniqueInterWeight₀ m x y ≠ 0) : Disjoint x y := by
  unfold uniqueInterWeight₀ at h
  have hsum : ∑ T ∈ orderedParts U m,
      (if x ⊆ T.left then (1 : ℝ) else 0) * (if y ⊆ T.right then 1 else 0) ≠ 0 :=
    fun hz => h (by rw [hz, zero_div])
  obtain ⟨T, hT, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hx : x ⊆ T.left := by
    by_contra hnx
    exact hterm (by simp [hnx])
  have hy : y ⊆ T.right := by
    by_contra hny
    exact hterm (by simp [hny])
  exact (mem_orderedParts_iff.1 hT).2.2.1.mono hx hy

private theorem card_inter_eq_one_of_uniqueInterWeight₁_ne_zero {m : ℕ}
    (hU : Fintype.card U = 2 * m + 1) {x y : Finset U}
    (h : uniqueInterWeight₁ m x y ≠ 0) : (x ∩ y).card = 1 := by
  unfold uniqueInterWeight₁ at h
  have hsum : ∑ T ∈ orderedParts U m,
      (if T.point ∈ x ∧ x ⊆ T.rightᶜ then (1 : ℝ) else 0) *
        (if T.point ∈ y ∧ y ⊆ T.leftᶜ then 1 else 0) ≠ 0 :=
    fun hz => h (by rw [hz, zero_div])
  obtain ⟨T, hT, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hx : T.point ∈ x ∧ x ⊆ T.rightᶜ := by
    by_contra hnx
    exact hterm (by simp [hnx])
  have hy : T.point ∈ y ∧ y ⊆ T.leftᶜ := by
    by_contra hny
    exact hterm (by simp [hny])
  rw [inter_eq_singleton_of_mem_orderedParts hU hT hx.1 hx.2 hy.1 hy.2, Finset.card_singleton]

private theorem sum_rect_uniqueInterWeight₀ (m : ℕ) (A B : Finset (Finset U)) :
    ∑ x ∈ A, ∑ y ∈ B, uniqueInterWeight₀ m x y =
      (∑ T ∈ orderedParts U m,
        ((#{x ∈ A | x ⊆ T.left} : ℝ) * #{y ∈ B | y ⊆ T.right})) /
          (2 * (orderedParts U m).card * 4 ^ m) := by
  unfold uniqueInterWeight₀
  simp only [← Finset.sum_div]
  congr 1
  calc ∑ x ∈ A, ∑ y ∈ B, ∑ T ∈ orderedParts U m,
        (if x ⊆ T.left then (1 : ℝ) else 0) * (if y ⊆ T.right then 1 else 0)
      = ∑ x ∈ A, ∑ T ∈ orderedParts U m, ∑ y ∈ B,
          (if x ⊆ T.left then (1 : ℝ) else 0) * (if y ⊆ T.right then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ T ∈ orderedParts U m, ∑ x ∈ A, ∑ y ∈ B,
          (if x ⊆ T.left then (1 : ℝ) else 0) * (if y ⊆ T.right then 1 else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole]

private theorem sum_rect_uniqueInterWeight₁ (m : ℕ) (A B : Finset (Finset U)) :
    ∑ x ∈ A, ∑ y ∈ B, uniqueInterWeight₁ m x y =
      (∑ T ∈ orderedParts U m,
        ((#{x ∈ A | T.point ∈ x ∧ x ⊆ T.rightᶜ} : ℝ) *
          #{y ∈ B | T.point ∈ y ∧ y ⊆ T.leftᶜ})) /
            (2 * (orderedParts U m).card * 4 ^ m) := by
  unfold uniqueInterWeight₁
  simp only [← Finset.sum_div]
  congr 1
  calc ∑ x ∈ A, ∑ y ∈ B, ∑ T ∈ orderedParts U m,
        (if T.point ∈ x ∧ x ⊆ T.rightᶜ then (1 : ℝ) else 0) *
          (if T.point ∈ y ∧ y ⊆ T.leftᶜ then 1 else 0)
      = ∑ x ∈ A, ∑ T ∈ orderedParts U m, ∑ y ∈ B,
          (if T.point ∈ x ∧ x ⊆ T.rightᶜ then (1 : ℝ) else 0) *
            (if T.point ∈ y ∧ y ⊆ T.leftᶜ then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ T ∈ orderedParts U m, ∑ x ∈ A, ∑ y ∈ B,
          (if T.point ∈ x ∧ x ⊆ T.rightᶜ then (1 : ℝ) else 0) *
            (if T.point ∈ y ∧ y ⊆ T.leftᶜ then 1 else 0) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole]

private theorem card_filter_subset_univ (s : Finset U) :
    #{x ∈ (Finset.univ : Finset (Finset U)) | x ⊆ s} = 2 ^ s.card := by
  rw [← Finset.card_powerset]
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

private theorem card_filter_mem_subset_compl_univ {i : U} {s : Finset U} (hi : i ∉ s) :
    #{x ∈ (Finset.univ : Finset (Finset U)) | i ∈ x ∧ x ⊆ sᶜ} = 2 ^ (sᶜ.card - 1) := by
  have hi' : i ∈ sᶜ := Finset.mem_compl.2 hi
  have h1 : #{x ∈ (Finset.univ : Finset (Finset U)) | i ∈ x ∧ x ⊆ sᶜ} =
      #{x ∈ sᶜ.powerset | i ∈ x} :=
    congrArg Finset.card (Finset.ext fun _ => by simp [and_comm])
  have h2 : {x ∈ sᶜ.powerset | i ∉ x} = (sᶜ.erase i).powerset :=
    Finset.ext fun _ => by simp [Finset.subset_erase]
  have h3 := (Finset.card_filter_add_card_filter_not (s := sᶜ.powerset) fun x => i ∈ x).trans
    (Finset.card_powerset sᶜ)
  have h5 : 2 ^ sᶜ.card = 2 ^ (sᶜ.card - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 ⟨i, hi'⟩)]
  rw [h2, Finset.card_powerset, Finset.card_erase_of_mem hi', h5] at h3
  rw [h1]
  omega

private theorem sum_uniqueInterWeight₀_eq_half {m : ℕ} (hU : Fintype.card U = 2 * m + 1) :
    ∑ x : Finset U, ∑ y : Finset U, uniqueInterWeight₀ m x y = 1 / 2 := by
  have hP : (0 : ℝ) < (orderedParts U m).card := by exact_mod_cast card_orderedParts_pos hU
  have h4m : (2 ^ m : ℝ) * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  rw [sum_rect_uniqueInterWeight₀, Finset.sum_congr rfl fun T hT => by
    rw [card_filter_subset_univ, card_filter_subset_univ, (mem_orderedParts_iff.1 hT).2.2.2.1,
      (mem_orderedParts_iff.1 hT).2.2.2.2, Nat.cast_pow, Nat.cast_ofNat, h4m],
    Finset.sum_const, nsmul_eq_mul]
  field_simp

private theorem sum_uniqueInterWeight₁_eq_half {m : ℕ} (hU : Fintype.card U = 2 * m + 1) :
    ∑ x : Finset U, ∑ y : Finset U, uniqueInterWeight₁ m x y = 1 / 2 := by
  have hP : (0 : ℝ) < (orderedParts U m).card := by exact_mod_cast card_orderedParts_pos hU
  have h4m : (2 ^ m : ℝ) * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  have hcompl : ∀ {s : Finset U}, s.card = m → sᶜ.card - 1 = m := fun {s} hs => by
    simp only [Finset.card_compl, hU, hs]
    omega
  rw [sum_rect_uniqueInterWeight₁, Finset.sum_congr rfl fun T hT => by
    obtain ⟨h1, h2, -, h4, h5⟩ := mem_orderedParts_iff.1 hT
    rw [card_filter_mem_subset_compl_univ h2, card_filter_mem_subset_compl_univ h1,
      hcompl h4, hcompl h5, Nat.cast_pow, Nat.cast_ofNat, h4m],
    Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- **Rectangle-corruption inequality for disjoint vs unique-intersection pairs**: on any
combinatorial rectangle `A × B` of subsets of `2 * m + 1` points, for `48 * r ≤ m + 1`,
`(1 / 18) * weight₀(A × B) ≤ weight₁(A × B) + (27 / 32) ^ r / 2`. -/
theorem uniqueInter_rectangleCorruption {m r : ℕ} (hU : Fintype.card U = 2 * m + 1)
    (hr : 48 * r ≤ m + 1) (A B : Finset (Finset U)) :
    (1 / 18 : ℝ) * (∑ x ∈ A, ∑ y ∈ B, uniqueInterWeight₀ m x y) ≤
      (∑ x ∈ A, ∑ y ∈ B, uniqueInterWeight₁ m x y) + (27 / 32 : ℝ) ^ r / 2 := by
  let low : Finset (Finset U) → Finset U → ℕ := fun F s => #{x ∈ F | x ⊆ s}
  let high : Finset (Finset U) → U → Finset U → ℕ := fun F i s => #{x ∈ F | i ∈ x ∧ x ⊆ sᶜ}
  have hlow_compl : ∀ (F : Finset (Finset U)) (i : U) (s : Finset U),
      low F (insert i s)ᶜ = #{x ∈ F | x ⊆ sᶜ ∧ i ∉ x} := fun F i s => by
    dsimp only [low]
    congr 1
    refine Finset.filter_congr fun x _ => ?_
    simp only [Finset.subset_iff, Finset.mem_compl, Finset.mem_insert, not_or]
    exact ⟨fun h => ⟨fun a ha => (h ha).2, fun hi => (h hi).1 rfl⟩,
      fun h a ha => ⟨fun hai => h.2 (hai ▸ ha), h.1 ha⟩⟩
  have hlow_le : ∀ (F : Finset (Finset U)) (s : Finset U), low F s ≤ 2 ^ s.card := fun F s => by
    rw [← Finset.card_powerset]
    exact Finset.card_le_card fun x hx => Finset.mem_powerset.2 (Finset.mem_filter.1 hx).2
  have hslack : 8 * ((m : ℝ) + 1) * (27 / 32) ^ r +
      (((12 * r : ℕ) : ℝ) + 1) * 2 ^ (12 * r) * (3 / 4) ^ (m + 1) ≤
      9 * ((m : ℝ) + 1) * (27 / 32) ^ r := by
    have h1 : ((12 * r : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast (show 12 * r + 1 ≤ m + 1 by omega)
    have h2 : (3 / 4 : ℝ) ^ (m + 1) ≤ (3 / 4) ^ (48 * r) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
    have h3 : (2 : ℝ) ^ (12 * r) * (3 / 4) ^ (48 * r) ≤ (27 / 32) ^ r := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) r
    have h4 : (((12 * r : ℕ) : ℝ) + 1) * 2 ^ (12 * r) * (3 / 4) ^ (m + 1) ≤
        ((m : ℝ) + 1) * (27 / 32) ^ r := by
      calc (((12 * r : ℕ) : ℝ) + 1) * 2 ^ (12 * r) * (3 / 4) ^ (m + 1)
          ≤ ((m : ℝ) + 1) * (2 ^ (12 * r) * (3 / 4) ^ (48 * r)) := by
            rw [mul_assoc]
            gcongr
        _ ≤ ((m : ℝ) + 1) * (27 / 32) ^ r :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have honeSide : ∀ (X Y : Finset (Finset U)),
      4 * ∑ T ∈ orderedParts U m with 3 * high X T.point T.right < low X T.left,
          ((low X T.left : ℝ) * low Y T.right) ≤
        ∑ T ∈ orderedParts U m, ((low X T.left : ℝ) * low Y T.right) +
          18 * (orderedParts U m).card * 4 ^ m * (27 / 32) ^ r := fun X Y => by
    rw [Finset.sum_filter, sum_orderedParts_eq hU, sum_orderedParts_eq hU,
      card_orderedParts hU, Finset.mul_sum]
    have hconst : (18 : ℝ) *
        (((Finset.powersetCard m (Finset.univ : Finset U)).card * (m + 1) : ℕ) : ℝ) * 4 ^ m *
          (27 / 32) ^ r =
        ∑ _Ty ∈ Finset.powersetCard m (Finset.univ : Finset U),
          18 * ((m : ℝ) + 1) * 4 ^ m * (27 / 32) ^ r := by
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Ty hTy => ?_
    have hTycard : Ty.card = m := (Finset.mem_powersetCard.1 hTy).2
    have hScard : Tyᶜ.card = m + 1 := by simp only [Finset.card_compl, hU, hTycard]; omega
    have hb : (low Y Ty : ℝ) ≤ 2 ^ m := by exact_mod_cast hTycard ▸ hlow_le Y Ty
    have hKL := Cslib.four_mul_sum_card_filter_notMem_le X Tyᶜ (r := r) (j := 12 * r) (by omega)
    rw [hScard] at hKL
    push_cast at hKL
    simp only [hlow_compl, high]
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_mul]
    have hb0 : (0 : ℝ) ≤ low Y Ty := Nat.cast_nonneg _
    have h4m : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
    have hmul_slack : (2 : ℝ) ^ (m + 1) * (8 * ((m : ℝ) + 1) * (27 / 32) ^ r +
        (12 * (r : ℝ) + 1) * 2 ^ (12 * r) * (3 / 4) ^ (m + 1)) * (low Y Ty : ℝ) ≤
        18 * ((m : ℝ) + 1) * 4 ^ m * (27 / 32) ^ r := by
      have hsl : 8 * ((m : ℝ) + 1) * (27 / 32) ^ r +
          (12 * (r : ℝ) + 1) * 2 ^ (12 * r) * (3 / 4) ^ (m + 1) ≤
          9 * ((m : ℝ) + 1) * (27 / 32) ^ r := by
        simpa [Nat.cast_mul, Nat.cast_ofNat] using hslack
      have hrhs : 18 * ((m : ℝ) + 1) * 4 ^ m * (27 / 32) ^ r =
          2 ^ (m + 1) * (9 * ((m : ℝ) + 1) * (27 / 32) ^ r) * 2 ^ m := by
        rw [pow_succ, h4m]; ring
      rw [hrhs]
      gcongr
    linarith [mul_le_mul_of_nonneg_right hKL hb0]
  have hX := honeSide A B
  have hY := honeSide B A
  rw [Finset.sum_filter] at hX hY
  rw [sum_orderedParts_swap,
    sum_orderedParts_swap (fun T => (low B T.left : ℝ) * low A T.right)] at hY
  have hpt : ∀ T ∈ orderedParts U m, (low A T.left : ℝ) * low B T.right ≤
      9 * ((high A T.point T.right : ℝ) * high B T.point T.left) +
        ((if 3 * high A T.point T.right < low A T.left
            then (low A T.left : ℝ) * low B T.right else 0) +
          (if 3 * high B T.point T.left < low B T.right
            then (low B T.right : ℝ) * low A T.left else 0)) := fun T _ => by
    have h0 : (0 : ℝ) ≤ (low A T.left : ℝ) * low B T.right := by positivity
    have h0' : (0 : ℝ) ≤ (high A T.point T.right : ℝ) * high B T.point T.left := by positivity
    by_cases hx : 3 * high A T.point T.right < low A T.left <;>
      by_cases hy : 3 * high B T.point T.left < low B T.right <;>
      simp only [hx, hy, ↓reduceIte, add_zero]
    · nlinarith
    · linarith
    · nlinarith
    · push Not at hx hy
      have hx' : (low A T.left : ℝ) ≤ 3 * high A T.point T.right := by exact_mod_cast hx
      have hy' : (low B T.right : ℝ) ≤ 3 * high B T.point T.left := by exact_mod_cast hy
      have := mul_le_mul hx' hy' (Nat.cast_nonneg _) (by positivity)
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _] at hY
  have hcomb : ∑ T ∈ orderedParts U m, ((low A T.left : ℝ) * low B T.right) ≤
      18 * ∑ T ∈ orderedParts U m, ((high A T.point T.right : ℝ) * high B T.point T.left) +
        18 * (orderedParts U m).card * 4 ^ m * (27 / 32) ^ r := by
    linarith
  rw [sum_rect_uniqueInterWeight₀, sum_rect_uniqueInterWeight₁]
  have hP : (0 : ℝ) < (orderedParts U m).card := by exact_mod_cast card_orderedParts_pos hU
  have hdiv := div_le_div_of_nonneg_right hcomb
    (by positivity : (0 : ℝ) ≤ 2 * (orderedParts U m).card * 4 ^ m)
  have hcancel : (18 * (orderedParts U m).card * 4 ^ m * (27 / 32) ^ r : ℝ) /
      (2 * (orderedParts U m).card * 4 ^ m) = 9 * (27 / 32) ^ r := by
    field_simp
    ring
  rw [add_div, mul_div_assoc, hcancel] at hdiv
  change (1 / 18 : ℝ) *
      ((∑ T ∈ orderedParts U m, (low A T.left : ℝ) * low B T.right) /
        (2 * (orderedParts U m).card * 4 ^ m)) ≤
    (∑ T ∈ orderedParts U m, (high A T.point T.right : ℝ) * high B T.point T.left) /
      (2 * (orderedParts U m).card * 4 ^ m) + (27 / 32 : ℝ) ^ r / 2
  linarith

end UniqueInterCorruption

/-- **Exponential approximate nonnegative rank lower bound for the correlation slack matrix**:
for `|U| = 2 * m + 1`, `48 * r ≤ m + 1`, and any `ε ≥ 0`, every nonnegative `ε`-approximation `M'`
of `(corrValidMatrix ℝ U).slackMatrix (fun _ => 1) (corrVertex ℝ)` with nonnegative factorization
of size `k` satisfies
`1 / 36 - (19 / 36) * ε ≤ k * ((2 * m + 1)² + ε) * ((27 / 32) ^ r / 2)`. -/
theorem corrSlackMatrix_approxNonnegRank_lowerBound {U : Type*} [Fintype U] [DecidableEq U]
    {m r k : ℕ} (hU : Fintype.card U = 2 * m + 1) (hr : 48 * r ≤ m + 1)
    {M' : Matrix (Finset U) (Finset U) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : ∀ a b,
      |M' a b - (corrValidMatrix ℝ U).slackMatrix (fun _ => 1) (corrVertex ℝ) a b| ≤ ε)
    (hfac : M'.HasNonnegFactorization (Fin k)) :
    1 / 36 - (19 / 36) * ε ≤
      (k : ℝ) * ((2 * m + 1 : ℝ) ^ 2 + ε) * ((27 / 32 : ℝ) ^ r / 2) := by
  let S := (corrValidMatrix ℝ U).slackMatrix (fun _ => 1) (corrVertex ℝ)
  let W : Matrix (Finset U) (Finset U) ℝ :=
    of fun a b => (1 / 18 : ℝ) * uniqueInterWeight₀ m a b - uniqueInterWeight₁ m a b
  have hSbound : ∀ a b, S a b ≤ (2 * m + 1 : ℝ) ^ 2 := fun a b => by
    change (corrValidMatrix ℝ U).slackMatrix (fun _ => 1) (corrVertex ℝ) a b ≤ _
    rw [corrValidMatrix_slackMatrix_apply]
    have hcard : ((a ∩ b).card : ℝ) ≤ 2 * m + 1 := by
      have : (a ∩ b).card ≤ 2 * m + 1 := hU ▸ Finset.card_le_univ (a ∩ b)
      exact_mod_cast this
    have hnonneg : (0 : ℝ) ≤ (a ∩ b).card := Nat.cast_nonneg _
    nlinarith
  have hM'B : ∀ a b, M' a b ≤ (2 * m + 1 : ℝ) ^ 2 + ε := fun a b => by
    have h1 : M' a b - S a b ≤ ε := (le_abs_self _).trans (happrox a b)
    linarith [hSbound a b]
  have hrect : ∀ (A B : Finset (Finset U)), ∑ a ∈ A, ∑ b ∈ B, W a b ≤ (27 / 32 : ℝ) ^ r / 2 :=
    fun A B => by
      have hsplit : ∑ a ∈ A, ∑ b ∈ B, W a b =
          (1 / 18 : ℝ) * (∑ a ∈ A, ∑ b ∈ B, uniqueInterWeight₀ m a b) -
            (∑ a ∈ A, ∑ b ∈ B, uniqueInterWeight₁ m a b) := by
        simp only [W, of_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith [uniqueInter_rectangleCorruption hU hr A B]
  have hbound := approxNonnegRank_hyperplaneSeparation (M := S) (M' := M') (W := W)
    (B' := (2 * m + 1 : ℝ) ^ 2 + ε) (γ := (27 / 32 : ℝ) ^ r / 2) (ε := ε)
    (by positivity) hM'B happrox hrect hfac
  have hWS : ∑ a : Finset U, ∑ b : Finset U, W a b * S a b = 1 / 36 := by
    have hterm : ∀ a b : Finset U, W a b * S a b = (1 / 18 : ℝ) * uniqueInterWeight₀ m a b := by
      intro a b
      have h0 : uniqueInterWeight₀ m a b * S a b = uniqueInterWeight₀ m a b := by
        by_cases hw : uniqueInterWeight₀ m a b = 0
        · simp [hw]
        · have hd : Disjoint a b := disjoint_of_uniqueInterWeight₀_ne_zero hw
          have hS1 : S a b = 1 := by
            change (corrValidMatrix ℝ U).slackMatrix (fun _ => 1) (corrVertex ℝ) a b = 1
            rw [corrValidMatrix_slackMatrix_apply, Finset.disjoint_iff_inter_eq_empty.1 hd]
            norm_num
          rw [hS1, mul_one]
      have h1 : uniqueInterWeight₁ m a b * S a b = 0 := by
        by_cases hw : uniqueInterWeight₁ m a b = 0
        · simp [hw]
        · have hc : (a ∩ b).card = 1 := card_inter_eq_one_of_uniqueInterWeight₁_ne_zero hU hw
          have hS0 : S a b = 0 := by
            change (corrValidMatrix ℝ U).slackMatrix (fun _ => 1) (corrVertex ℝ) a b = 0
            rw [corrValidMatrix_slackMatrix_apply, hc]
            norm_num
          rw [hS0, mul_zero]
      simp only [W, of_apply, sub_mul, mul_assoc, h0, h1, sub_zero]
    simp only [hterm, ← Finset.mul_sum, sum_uniqueInterWeight₀_eq_half hU]
    norm_num
  have hWabs : ∑ a : Finset U, ∑ b : Finset U, |W a b| ≤ 19 / 36 := by
    calc ∑ a : Finset U, ∑ b : Finset U, |W a b|
        ≤ ∑ a : Finset U, ∑ b : Finset U,
            ((1 / 18 : ℝ) * uniqueInterWeight₀ m a b + uniqueInterWeight₁ m a b) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          simp only [W, of_apply]
          calc |(1 / 18 : ℝ) * uniqueInterWeight₀ m a b - uniqueInterWeight₁ m a b|
              ≤ |(1 / 18 : ℝ) * uniqueInterWeight₀ m a b| + |uniqueInterWeight₁ m a b| :=
                abs_sub _ _
            _ = (1 / 18 : ℝ) * uniqueInterWeight₀ m a b + uniqueInterWeight₁ m a b := by
                rw [abs_of_nonneg (mul_nonneg (by norm_num) (uniqueInterWeight₀_nonneg m a b)),
                  abs_of_nonneg (uniqueInterWeight₁_nonneg m a b)]
      _ = (1 / 18 : ℝ) * (∑ a : Finset U, ∑ b : Finset U, uniqueInterWeight₀ m a b) +
            ∑ a : Finset U, ∑ b : Finset U, uniqueInterWeight₁ m a b := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 19 / 36 := by
          rw [sum_uniqueInterWeight₀_eq_half hU, sum_uniqueInterWeight₁_eq_half hU]
          norm_num
  have hmul : ε * (∑ a : Finset U, ∑ b : Finset U, |W a b|) ≤ ε * (19 / 36) :=
    mul_le_mul_of_nonneg_left hWabs hε
  linarith

/-- Monotonicity of correlation-polytope extension complexity under embeddings of the ground set. -/
theorem extensionComplexity_corrPolytope_le_of_embedding {K α β : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) :
    extensionComplexity (corrPolytope K α) ≤ extensionComplexity (corrPolytope K β) := by
  let π : ((β × β) → K) →ₗ[K] ((α × α) → K) :=
    LinearMap.funLeft K K fun p : α × α => (e p.1, e p.2)
  have him : π '' corrPolytope K β = corrPolytope K α := by
    rw [corrPolytope, LinearMap.image_convexHull, corrPolytope]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      refine ⟨Finset.univ.filter fun i => e i ∈ b, ?_⟩
      ext ⟨i, j⟩
      simp [π, corrVertex]
    · rintro ⟨a, rfl⟩
      refine ⟨corrVertex K (a.map e), ⟨a.map e, rfl⟩, ?_⟩
      ext ⟨i, j⟩
      simp [π, corrVertex]
  rw [← him]
  exact extensionComplexity_image_linearMap_le _ π

/-- **Exponential lower bound for the correlation polytope via rectangle corruption**:
for `|U| = 2 * m + 1` and `48 * r ≤ m + 1`, every extended formulation of `corrPolytope ℝ U` with
`k` inequalities satisfies `(32 / 27) ^ r ≤ 18 * (2 * m + 1)² * k`. -/
theorem corrPolytope_rectangleCorruption_lowerBound {U : Type*} [Fintype U] [DecidableEq U]
    {m r k : ℕ} (hU : Fintype.card U = 2 * m + 1) (hr : 48 * r ≤ m + 1)
    (hEF : HasExtendedFormulation (corrPolytope ℝ U) k) :
    (32 / 27 : ℝ) ^ r ≤ 18 * (2 * m + 1 : ℝ) ^ 2 * k := by
  have : Nonempty U := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hEF
  have hfac := h.hasNonnegFactorization_slackMatrix_of_forall_le
    (fun _ hx => corrValidMatrix_mulVec_le ℝ hx) rfl (corrPolytope_nontrivial ℝ)
  have hlow := corrSlackMatrix_approxNonnegRank_lowerBound hU hr (ε := 0) le_rfl
    (fun a b => by simp) hfac
  simp only [mul_zero, sub_zero, add_zero] at hlow
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h1 : (27 / 32 : ℝ) ^ r = 27 ^ r / 32 ^ r := div_pow 27 32 r
  rw [h1] at hlow
  have h32pos : (0 : ℝ) < 32 ^ r := by positivity
  have h2 := mul_le_mul_of_nonneg_right hlow h32pos.le
  field_simp at h2
  linarith

/-- **Exponential lower bound for the cut polytope via rectangle corruption**: for any finite
vertex type `V` with `|V| ≥ 2`, setting `m = (|V| - 2) / 2` and `48 * r ≤ m + 1`, every extended
formulation of `cutPolytope ℝ V` with `k` inequalities satisfies
`(32 / 27) ^ r ≤ 18 * (2 * m + 1)² * k`. -/
theorem cutPolytope_rectangleCorruption_lowerBound {V : Type*} [Fintype V] [DecidableEq V]
    (hV : 2 ≤ Fintype.card V) {r k : ℕ} (hr : 48 * r ≤ (Fintype.card V - 2) / 2 + 1)
    (hEF : HasExtendedFormulation (cutPolytope ℝ V) k) :
    (32 / 27 : ℝ) ^ r ≤ 18 * (2 * ((Fintype.card V - 2) / 2 : ℕ) + 1 : ℝ) ^ 2 * k := by
  let m := (Fintype.card V - 2) / 2
  have hne : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨v₀, v₁, _⟩ := exists_pair_ne V
  let e : V ≃ Option {v : V // v ≠ v₀} := (Equiv.optionSubtypeNe v₀).symm
  have hcard : Fintype.card {v : V // v ≠ v₀} = Fintype.card V - 1 := by
    have := Fintype.card_congr e
    rw [Fintype.card_option] at this
    omega
  have hle : 2 * m + 1 ≤ Fintype.card {v : V // v ≠ v₀} := by omega
  let emb : Fin (2 * m + 1) ↪ {v : V // v ≠ v₀} :=
    (Fin.castLEEmb hle).trans (Fintype.equivFin {v : V // v ≠ v₀}).symm.toEmbedding
  have hxc_le : extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) ≤
      extensionComplexity (cutPolytope ℝ V) := by
    have h1 : extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) ≤
        extensionComplexity (cutPolytope ℝ (Option {v : V // v ≠ v₀})) := by
      rw [extensionComplexity_cutPolytope_option_eq]
      exact extensionComplexity_corrPolytope_le_of_embedding (K := ℝ) emb
    have h2 : extensionComplexity (cutPolytope ℝ (Option {v : V // v ≠ v₀})) =
        extensionComplexity (cutPolytope ℝ V) := by
      let f : (↥(⊤ : SimpleGraph V).edgeSet → ℝ) →ₗ[ℝ]
          (↥(⊤ : SimpleGraph (Option {v : V // v ≠ v₀})).edgeSet → ℝ) :=
        LinearMap.funLeft ℝ ℝ (SimpleGraph.Iso.completeGraph e.symm).mapEdgeSet
      let g : (↥(⊤ : SimpleGraph (Option {v : V // v ≠ v₀})).edgeSet → ℝ) →ₗ[ℝ]
          (↥(⊤ : SimpleGraph V).edgeSet → ℝ) :=
        LinearMap.funLeft ℝ ℝ (SimpleGraph.Iso.completeGraph e).mapEdgeSet
      have hf : f '' cutPolytope ℝ V = cutPolytope ℝ (Option {v : V // v ≠ v₀}) := by
        rw [cutPolytope, LinearMap.image_convexHull, cutPolytope, ← Set.range_comp]
        refine congrArg (convexHull ℝ) (Set.ext fun z => ⟨?_, ?_⟩)
        · rintro ⟨Y, rfl⟩
          refine ⟨Y.image e, ?_⟩
          ext ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v =>
            change cutVertex ℝ (Y.image e) ⟨s(u, v), hs⟩ =
              cutVertex ℝ Y ⟨s(e.symm u, e.symm v), _⟩
            simp [cutVertex, ← Equiv.eq_symm_apply]
        · rintro ⟨X, rfl⟩
          refine ⟨X.image e.symm, ?_⟩
          ext ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v =>
            change cutVertex ℝ (X.image e.symm) ⟨s(e.symm u, e.symm v), _⟩ =
              cutVertex ℝ X ⟨s(u, v), hs⟩
            simp [cutVertex]
      have hg : g '' cutPolytope ℝ (Option {v : V // v ≠ v₀}) = cutPolytope ℝ V := by
        rw [cutPolytope, LinearMap.image_convexHull, cutPolytope, ← Set.range_comp]
        refine congrArg (convexHull ℝ) (Set.ext fun z => ⟨?_, ?_⟩)
        · rintro ⟨Y, rfl⟩
          refine ⟨Y.image e.symm, ?_⟩
          ext ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v =>
            change cutVertex ℝ (Y.image e.symm) ⟨s(u, v), hs⟩ = cutVertex ℝ Y ⟨s(e u, e v), _⟩
            simp [cutVertex, Equiv.symm_apply_eq]
        · rintro ⟨X, rfl⟩
          refine ⟨X.image e, ?_⟩
          ext ⟨s, hs⟩
          induction s using Sym2.ind with
          | _ u v =>
            change cutVertex ℝ (X.image e) ⟨s(e u, e v), _⟩ = cutVertex ℝ X ⟨s(u, v), hs⟩
            simp [cutVertex]
      exact extensionComplexity_eq_of_linearMaps f g hf hg
    exact h1.trans_eq h2
  have hEFk : extensionComplexity (cutPolytope ℝ V) ≤ k := by
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hEF
    simpa only [Fintype.card_fin] using h.extensionComplexity_le
  have hcorr_le : extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) ≤ k := hxc_le.trans hEFk
  have hex : ∃ s ≤ k, HasExtendedFormulation (corrPolytope ℝ (Fin (2 * m + 1))) s := by
    by_contra hnone; push Not at hnone
    have hgt : (k : ℕ∞) < extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) := by
      refine lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_self k)) ?_
      exact le_extensionComplexity_iff.2 fun s hs => by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hle => hnone s hle hs)
    exact not_lt_of_ge hcorr_le hgt
  obtain ⟨s, hsk, hEFs⟩ := hex
  have hlow := corrPolytope_rectangleCorruption_lowerBound (Fintype.card_fin (2 * m + 1)) hr hEFs
  exact hlow.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hsk) (by positivity))

/-- **Exponential lower bound for stable set polytopes via rectangle corruption**: for `p ≥ 1`
and `48 * r ≤ (p - 1) / 2 + 1`, every extended formulation of
`stabPolytope ℝ (corrGadgetGraph p)` with `k` inequalities satisfies
`(32 / 27) ^ r ≤ 18 * (2 * ((p - 1) / 2) + 1)² * k`. -/
theorem stabPolytope_rectangleCorruption_lowerBound {p r k : ℕ} (hp : 1 ≤ p)
    (hr : 48 * r ≤ (p - 1) / 2 + 1)
    (hEF : HasExtendedFormulation (stabPolytope ℝ (corrGadgetGraph p)) k) :
    (32 / 27 : ℝ) ^ r ≤ 18 * (2 * ((p - 1) / 2 : ℕ) + 1 : ℝ) ^ 2 * k := by
  let m := (p - 1) / 2
  have hle : 2 * m + 1 ≤ p := by omega
  have hxc_le : extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) ≤
      extensionComplexity (stabPolytope ℝ (corrGadgetGraph p)) :=
    (extensionComplexity_corrPolytope_le_of_embedding (Fin.castLEEmb hle)).trans
      (extensionComplexity_corrPolytope_le_corrGadgetGraph p)
  have hEFk : extensionComplexity (stabPolytope ℝ (corrGadgetGraph p)) ≤ k := by
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hEF
    simpa only [Fintype.card_fin] using h.extensionComplexity_le
  have hcorr_le : extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) ≤ k := hxc_le.trans hEFk
  have hex : ∃ s ≤ k, HasExtendedFormulation (corrPolytope ℝ (Fin (2 * m + 1))) s := by
    by_contra hnone; push Not at hnone
    have hgt : (k : ℕ∞) < extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) := by
      refine lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_self k)) ?_
      exact le_extensionComplexity_iff.2 fun s hs => by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hle => hnone s hle hs)
    exact not_lt_of_ge hcorr_le hgt
  obtain ⟨s, hsk, hEFs⟩ := hex
  have hlow := corrPolytope_rectangleCorruption_lowerBound (Fintype.card_fin (2 * m + 1)) hr hEFs
  exact hlow.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hsk) (by positivity))

/-- **Exponential lower bound for the symmetric TSP polytope via rectangle corruption**: for any
`N ≥ 69`, setting `q = Nat.sqrt (N / 69)` and `m = (q - 1) / 2`, for `48 * r ≤ m + 1`, every
extended formulation of `tspPolytope ℝ (Fin N)` with `k` inequalities satisfies
`(32 / 27) ^ r ≤ 18 * (2 * m + 1)² * k`. -/
theorem tspPolytope_rectangleCorruption_lowerBound {N r k : ℕ} (hN : 69 ≤ N)
    (hr : 48 * r ≤ (Nat.sqrt (N / 69) - 1) / 2 + 1)
    (hEF : HasExtendedFormulation (tspPolytope ℝ (Fin N)) k) :
    (32 / 27 : ℝ) ^ r ≤ 18 * (2 * ((Nat.sqrt (N / 69) - 1) / 2 : ℕ) + 1 : ℝ) ^ 2 * k := by
  classical
  let q := Nat.sqrt (N / 69)
  have hq : 1 ≤ q := Nat.sqrt_pos.2 (by omega)
  let m := (q - 1) / 2
  have hle : 2 * m + 1 ≤ q := by omega
  have hxc_le : extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) ≤
      extensionComplexity (tspPolytope ℝ (Fin N)) :=
    (extensionComplexity_corrPolytope_le_of_embedding (Fin.castLEEmb hle)).trans
      ((extensionComplexity_corrPolytope_le_tspHardGraph_face N hN).trans
        (extensionComplexity_inter_dotProduct_eq_le (tspPolytope ℝ (Fin N)) _ 0))
  have hEFk : extensionComplexity (tspPolytope ℝ (Fin N)) ≤ k := by
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hEF
    simpa only [Fintype.card_fin] using h.extensionComplexity_le
  have hcorr_le : extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) ≤ k := hxc_le.trans hEFk
  have hex : ∃ s ≤ k, HasExtendedFormulation (corrPolytope ℝ (Fin (2 * m + 1))) s := by
    by_contra hnone; push Not at hnone
    have hgt : (k : ℕ∞) < extensionComplexity (corrPolytope ℝ (Fin (2 * m + 1))) := by
      refine lt_of_lt_of_le (Nat.cast_lt.2 (Nat.lt_succ_self k)) ?_
      exact le_extensionComplexity_iff.2 fun s hs => by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hle => hnone s hle hs)
    exact not_lt_of_ge hcorr_le hgt
  obtain ⟨s, hsk, hEFs⟩ := hex
  have hlow := corrPolytope_rectangleCorruption_lowerBound (Fintype.card_fin (2 * m + 1)) hr hEFs
  exact hlow.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hsk) (by positivity))

end ExponentialLowerBounds

end Cslib.Polytopes
