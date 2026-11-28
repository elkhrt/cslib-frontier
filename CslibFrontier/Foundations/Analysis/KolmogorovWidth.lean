/-
Copyright (c) 2026 The PanMath contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PanMath contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Kolmogorov n-Widths and Worst-Case Subspace Approximation Error

This module defines the worst-case subspace approximation error `worstApproxError` and the
Kolmogorov `n`-width `kolmogorovWidth` of a subset `F` of a seminormed space over a
nontrivially normed field `𝕜`, together with their monotonicity, boundedness, zero-width, and
Hilbert-space orthogonal-projection characterizations under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `CslibFrontier.Foundations.Analysis.worstApproxError`: worst-case distance
  `sup_{x ∈ F} infDist x V` of a set `F` to a submodule `V`.
* `CslibFrontier.Foundations.Analysis.kolmogorovWidth`: Kolmogorov `n`-width `d_n(F)` over
  subspaces of rank at most `n`.

## Main results

* `CslibFrontier.Foundations.Analysis.bddAbove_image_infDist_of_isBounded`,
  `CslibFrontier.Foundations.Analysis.infDist_le_worstApproxError`,
  `CslibFrontier.Foundations.Analysis.worstApproxError_anti_subspace`,
  `CslibFrontier.Foundations.Analysis.infDist_eq_norm_sub_starProjection`,
  `CslibFrontier.Foundations.Analysis.worstApproxError_eq_sSup_norm_sub_starProjection`,
  `CslibFrontier.Foundations.Analysis.kolmogorovWidth_nonneg`,
  `CslibFrontier.Foundations.Analysis.kolmogorovWidth_zero`,
  `CslibFrontier.Foundations.Analysis.le_kolmogorovWidth_iff`,
  `CslibFrontier.Foundations.Analysis.kolmogorovWidth_antitone`.
-/

public section

open scoped InnerProductSpace

namespace CslibFrontier.Foundations.Analysis

/-! ### 1. Worst-Case Subspace Approximation Error -/

section WorstApproxError

variable {𝕜 E : Type*} [Semiring 𝕜] [PseudoMetricSpace E]

/-- Worst-case approximation error `sup_{x ∈ F} infDist x V` of a subset `F` by a submodule `V`. -/
noncomputable def worstApproxError [AddCommMonoid E] [Module 𝕜 E]
    (F : Set E) (V : Submodule 𝕜 E) : ℝ :=
  sSup ((fun x : E ↦ _root_.Metric.infDist x (V : Set E)) '' F)

/-- Definitional formula for `CslibFrontier.Foundations.Analysis.worstApproxError`. -/
theorem worstApproxError_def [AddCommMonoid E] [Module 𝕜 E] (F : Set E) (V : Submodule 𝕜 E) :
    worstApproxError F V = sSup ((fun x : E ↦ _root_.Metric.infDist x (V : Set E)) '' F) := by
  rfl

/-- Worst-case subspace approximation error is always nonnegative. -/
theorem worstApproxError_nonneg [AddCommMonoid E] [Module 𝕜 E] (F : Set E) (V : Submodule 𝕜 E) :
    0 ≤ worstApproxError F V := by
  rw [worstApproxError_def]
  exact Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact _root_.Metric.infDist_nonneg

end WorstApproxError

section Seminormed

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Boundedness of `F` implies that `{infDist x V | x ∈ F}` is bounded above. -/
theorem bddAbove_image_infDist_of_isBounded {F : Set E} (hF : Bornology.IsBounded F)
    (V : Submodule 𝕜 E) :
    BddAbove ((fun x : E ↦ _root_.Metric.infDist x (V : Set E)) '' F) := by
  obtain ⟨R, hR⟩ := hF.subset_closedBall (0 : E)
  refine ⟨max R 0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : dist x 0 ≤ R := by simpa [_root_.Metric.mem_closedBall] using hR hx
  exact (_root_.Metric.infDist_le_dist_of_mem V.zero_mem).trans (hxR.trans (le_max_left R 0))

/-- Pointwise distance bound `infDist x V ≤ worstApproxError F V` for `x ∈ F`. -/
theorem infDist_le_worstApproxError {F : Set E} {V : Submodule 𝕜 E}
    (hbdd : BddAbove ((fun x : E ↦ _root_.Metric.infDist x (V : Set E)) '' F))
    {x : E} (hx : x ∈ F) :
    _root_.Metric.infDist x (V : Set E) ≤ worstApproxError F V :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Antitonicity of `worstApproxError` with respect to subspace inclusion `V₁ ≤ V₂`. -/
theorem worstApproxError_anti_subspace {F : Set E} {V₁ V₂ : Submodule 𝕜 E} (hV : V₁ ≤ V₂)
    (hbdd : BddAbove ((fun x : E ↦ _root_.Metric.infDist x (V₁ : Set E)) '' F)) :
    worstApproxError F V₂ ≤ worstApproxError F V₁ := by
  refine Real.sSup_le ?_ (worstApproxError_nonneg F V₁)
  rintro _ ⟨x, hx, rfl⟩
  exact (_root_.Metric.infDist_le_infDist_of_subset hV ⟨0, V₁.zero_mem⟩).trans
    (infDist_le_worstApproxError hbdd hx)

/-- On the trivial subspace `⊥`, `worstApproxError F ⊥ = sSup (norm '' F)`. -/
@[simp]
theorem worstApproxError_bot (F : Set E) :
    worstApproxError F (⊥ : Submodule 𝕜 E) = sSup (norm '' F) := by
  rw [worstApproxError_def]
  congr 1
  ext r
  simp [Submodule.bot_coe, _root_.Metric.infDist_singleton, dist_zero_right]

/-- If `F ⊆ V`, then `worstApproxError F V = 0`. -/
theorem worstApproxError_eq_zero_of_subset {F : Set E} {V : Submodule 𝕜 E}
    (hFV : F ⊆ (V : Set E)) :
    worstApproxError F V = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (worstApproxError_nonneg F V)
  rintro _ ⟨x, hx, rfl⟩
  exact le_of_eq (_root_.Metric.infDist_zero_of_mem (hFV hx))

end Seminormed

section InnerProduct

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- In an inner product space, the distance from `x` to a subspace `V` admitting an orthogonal
projection equals `‖x - V.starProjection x‖`. -/
theorem infDist_eq_norm_sub_starProjection (V : Submodule 𝕜 H) [V.HasOrthogonalProjection]
    (x : H) :
    _root_.Metric.infDist x (V : Set H) = ‖x - V.starProjection x‖ := by
  have h1 : _root_.Metric.infDist x (V : Set H) ≤ ‖x - V.starProjection x‖ := by
    rw [← dist_eq_norm]
    exact _root_.Metric.infDist_le_dist_of_mem (V.starProjection_apply_mem x)
  have h2 : ‖x - V.starProjection x‖ ≤ _root_.Metric.infDist x (V : Set H) := by
    refine (_root_.Metric.le_infDist ⟨0, V.zero_mem⟩).mpr fun y hy ↦ ?_
    rw [dist_eq_norm]
    have hpy : V.starProjection x - y ∈ V := V.sub_mem (V.starProjection_apply_mem x) hy
    have horth : ⟪x - V.starProjection x, V.starProjection x - y⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' V _).mp (V.sub_starProjection_mem_orthogonal x) _ hpy
    have hpyth := @norm_add_sq 𝕜 _ _ _ _ (x - V.starProjection x) (V.starProjection x - y)
    rw [show (x - V.starProjection x) + (V.starProjection x - y) = x - y by abel,
      horth, map_zero, mul_zero, add_zero] at hpyth
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖V.starProjection x - y‖])
  exact le_antisymm h1 h2

/-- Orthogonal-projection formula for `worstApproxError` when `V` has an orthogonal projection. -/
theorem worstApproxError_eq_sSup_norm_sub_starProjection (F : Set H) (V : Submodule 𝕜 H)
    [V.HasOrthogonalProjection] :
    worstApproxError F V = sSup ((fun x : H ↦ ‖x - V.starProjection x‖) '' F) := by
  rw [worstApproxError_def]
  congr 1
  ext r
  simp [infDist_eq_norm_sub_starProjection]

end InnerProduct

/-! ### 2. Kolmogorov $n$-Width -/

section KolmogorovWidth

variable (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- The Kolmogorov `n`-width `d_n(F)` of `F : Set E` over `𝕜`: infimum of `worstApproxError F V`
over all submodules `V ≤ E` of `Module.rank 𝕜 V ≤ n` with bounded distance image. -/
noncomputable def kolmogorovWidth (F : Set E) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n ∧
    BddAbove ((fun x : E ↦ _root_.Metric.infDist x (V : Set E)) '' F) ∧
      worstApproxError F V = r }

/-- Definitional formula for `CslibFrontier.Foundations.Analysis.kolmogorovWidth`. -/
theorem kolmogorovWidth_def (F : Set E) (n : ℕ) :
    kolmogorovWidth 𝕜 F n =
      sInf { r : ℝ | ∃ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n ∧
        BddAbove ((fun x : E ↦ _root_.Metric.infDist x (V : Set E)) '' F) ∧
          worstApproxError F V = r } := by
  rfl

/-- Kolmogorov `n`-width is always nonnegative. -/
theorem kolmogorovWidth_nonneg (F : Set E) (n : ℕ) : 0 ≤ kolmogorovWidth 𝕜 F n := by
  rw [kolmogorovWidth_def]
  exact Real.sInf_nonneg <| by rintro _ ⟨_, -, -, rfl⟩; exact worstApproxError_nonneg F _

variable {𝕜}

/-- Any subspace `V` of rank at most `n` with bounded distance image bounds `kolmogorovWidth 𝕜 F n`
from above. -/
theorem kolmogorovWidth_le_worstApproxError {F : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ n)
    (hbdd : BddAbove ((fun x : E ↦ _root_.Metric.infDist x (V : Set E)) '' F)) :
    kolmogorovWidth 𝕜 F n ≤ worstApproxError F V := by
  rw [kolmogorovWidth_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, -, -, rfl⟩; exact worstApproxError_nonneg F _⟩
    ⟨V, hV, hbdd, rfl⟩

/-- Uniform pointwise distance bound `infDist x V ≤ r` (`0 ≤ r`) on a subspace `V` of rank at most
`n` gives `kolmogorovWidth 𝕜 F n ≤ r`. -/
theorem kolmogorovWidth_le_of_forall_infDist_le {F : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ F, _root_.Metric.infDist x (V : Set E) ≤ r) :
    kolmogorovWidth 𝕜 F n ≤ r := by
  have hbdd : BddAbove ((fun x : E ↦ _root_.Metric.infDist x (V : Set E)) '' F) :=
    ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  exact (kolmogorovWidth_le_worstApproxError hV hbdd).trans
    (Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hr)

/-- Lower-bound characterization of `kolmogorovWidth 𝕜 F n` for bounded `F`. -/
theorem le_kolmogorovWidth_iff {F : Set E} (hF : Bornology.IsBounded F) {n : ℕ} {c : ℝ} :
    c ≤ kolmogorovWidth 𝕜 F n ↔
      ∀ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n → c ≤ worstApproxError F V := by
  refine ⟨fun h V hV ↦ h.trans (kolmogorovWidth_le_worstApproxError hV
    (bddAbove_image_infDist_of_isBounded hF V)), fun h ↦ ?_⟩
  refine le_csInf ⟨_, ⟨⊥, by simp, bddAbove_image_infDist_of_isBounded hF ⊥, rfl⟩⟩ ?_
  rintro _ ⟨V, hV, -, rfl⟩
  exact h V hV

variable (𝕜)

/-- For bounded `F`, the `0`-th Kolmogorov width equals `sSup (norm '' F)`. -/
theorem kolmogorovWidth_zero {F : Set E} (hF : Bornology.IsBounded F) :
    kolmogorovWidth 𝕜 F 0 = sSup (norm '' F) := by
  refine le_antisymm ?_ ?_
  · rw [← worstApproxError_bot (𝕜 := 𝕜) F]
    exact kolmogorovWidth_le_worstApproxError (by simp) (bddAbove_image_infDist_of_isBounded hF ⊥)
  · refine (le_kolmogorovWidth_iff hF).mpr fun V hV ↦ ?_
    have hbot : V = ⊥ := Submodule.rank_eq_zero.mp (by simpa using hV)
    rw [hbot, worstApproxError_bot]

/-- Kolmogorov `n`-widths of a bounded set `F` are antitone in `n`. -/
theorem kolmogorovWidth_antitone {F : Set E} (hF : Bornology.IsBounded F) :
    Antitone (kolmogorovWidth 𝕜 F) :=
  fun _ _ hmn ↦ (le_kolmogorovWidth_iff hF).mpr fun _ hV ↦
    kolmogorovWidth_le_worstApproxError (hV.trans (by exact_mod_cast hmn))
      (bddAbove_image_infDist_of_isBounded hF _)

end KolmogorovWidth

end CslibFrontier.Foundations.Analysis
