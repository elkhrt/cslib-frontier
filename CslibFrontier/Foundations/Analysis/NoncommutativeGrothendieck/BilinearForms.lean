/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilinear forms on finite-dimensional real and complex Euclidean spaces

This module defines scalar and vector-valued bilinear forms associated to finite real and complex
matrices, together with their sign (`ℓ∞ → ℓ¹`) norms, complex unit-disc norms, extreme-point
characterizations, and `ℓ²` operator-norm bounds.

## Main definitions

* `Cslib.Analysis.Grothendieck.bilinForm`: scalar bilinear form `∑ i, ∑ j, M i j * x i * y j`
  of a finite real matrix `M`.
* `Cslib.Analysis.Grothendieck.vecBilinForm`: real inner-product bilinear form
  `∑ i, ∑ j, M i j * ⟪u i, v j⟫`.
* `Cslib.Analysis.Grothendieck.signBilinNorm`: supremum of `|bilinForm M s t|` over `±1`-valued
  sign vectors `s, t`.
* `Cslib.Analysis.Grothendieck.complexBilinForm`, `Cslib.Analysis.Grothendieck.complexVecBilinForm`,
  `Cslib.Analysis.Grothendieck.complexDiscBilinNorm`: complex scalar and inner-product bilinear
  forms and the complex unit-disc (`ℓ∞ → ℓ¹`) norm.
* `Cslib.Analysis.Grothendieck.chshMatrix`: the `2 × 2` sign matrix `[[1, 1], [1, -1]]`.

## Main results

* `Cslib.Analysis.Grothendieck.abs_bilinForm_le_signBilinNorm`: extreme-point theorem on the cube
  `[-1, 1]^ι × [-1, 1]^κ`, showing the supremum of `|bilinForm M x y|` over `[-1, 1]` equals
  `signBilinNorm M`.
* `Cslib.Analysis.Grothendieck.abs_vecBilinForm_le_l2_opNorm`: spectral (`ℓ²` operator-norm) bound
  on real vector bilinear forms in any real inner product space.
* `Cslib.Analysis.Grothendieck.norm_complexVecBilinForm_le_l2_opNorm`: spectral bound on complex
  vector bilinear forms in any complex inner product space.
* `Cslib.Analysis.Grothendieck.signBilinNorm_chshMatrix`,
  `Cslib.Analysis.Grothendieck.vecBilinForm_chshMatrix_opt`,
  `Cslib.Analysis.Grothendieck.l2_opNorm_chshMatrix`: concrete computations for the `2 × 2` sign
  matrix exhibiting the factor `√2` gap between vector and sign optima.
-/

@[expose] public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix
open Cslib.BitString (signVal)

section RealBilin

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Scalar bilinear form `∑ i, ∑ j, M i j * x i * y j` of a finite real matrix `M`. -/
def bilinForm (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, M i j * x i * y j

/-- Vector inner-product bilinear form `∑ i, ∑ j, M i j * ⟪u i, v j⟫` of a finite real matrix `M`
evaluated on vectors in a real inner product space `E`. -/
noncomputable def vecBilinForm {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Matrix ι κ ℝ) (u : ι → E) (v : κ → E) : ℝ :=
  ∑ i : ι, ∑ j : κ, M i j * inner ℝ (u i) (v j)

/-- The sign (`ℓ∞ → ℓ¹`) bilinear norm of a finite real matrix `M`: the maximum of
`|∑ i, ∑ j, M i j * s i * t j|` over `±1` sign assignments `s, t`. -/
noncomputable def signBilinNorm (M : Matrix ι κ ℝ) : ℝ :=
  ⨆ (a : ι → Bool) (b : κ → Bool),
    |bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))|

theorem bilinForm_neg_left (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm M (fun i => -x i) y = -bilinForm M x y := by
  simp only [bilinForm, mul_neg, neg_mul, sum_neg_distrib]

theorem bilinForm_neg_right (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm M x (fun j => -y j) = -bilinForm M x y := by
  simp only [bilinForm, mul_neg, sum_neg_distrib]

theorem bilinForm_smul (c : ℝ) (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm (c • M) x y = c * bilinForm M x y := by
  simp only [bilinForm, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem bilinForm_add (M N : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    bilinForm (M + N) x y = bilinForm M x y + bilinForm N x y := by
  simp only [bilinForm, Matrix.add_apply, add_mul, sum_add_distrib]

theorem bilinForm_transpose (M : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    bilinForm Mᵀ x y = bilinForm M y x := by
  simp only [bilinForm, Matrix.transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem vecBilinForm_real_eq_bilinForm (M : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    vecBilinForm M x y = bilinForm M x y := by
  simp only [vecBilinForm, bilinForm, RCLike.inner_apply, conj_trivial]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem vecBilinForm_transpose {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Matrix ι κ ℝ) (u : κ → E) (v : ι → E) :
    vecBilinForm Mᵀ u v = vecBilinForm M v u := by
  simp only [vecBilinForm, Matrix.transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm]

theorem vecBilinForm_add {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M N : Matrix ι κ ℝ) (u : ι → E) (v : κ → E) :
    vecBilinForm (M + N) u v = vecBilinForm M u v + vecBilinForm N u v := by
  simp only [vecBilinForm, Matrix.add_apply, add_mul, sum_add_distrib]

theorem vecBilinForm_smul {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (M : Matrix ι κ ℝ) (u : ι → E) (v : κ → E) :
    vecBilinForm (c • M) u v = c * vecBilinForm M u v := by
  simp only [vecBilinForm, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

private theorem bddAbove_signBilin_inner (M : Matrix ι κ ℝ) (a : ι → Bool) :
    BddAbove (Set.range fun b : κ → Bool =>
      |bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))|) :=
  (Set.finite_range _).bddAbove

private theorem bddAbove_signBilin_outer (M : Matrix ι κ ℝ) :
    BddAbove (Set.range fun a : ι → Bool => ⨆ b : κ → Bool,
      |bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))|) :=
  (Set.finite_range _).bddAbove

/-- Every `±1` sign evaluation has absolute value at most `signBilinNorm M`. -/
theorem abs_bilinForm_sign_le_signBilinNorm (M : Matrix ι κ ℝ) (a : ι → Bool) (b : κ → Bool) :
    |bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))| ≤ signBilinNorm M :=
  (le_ciSup (bddAbove_signBilin_inner M a) b).trans (le_ciSup (bddAbove_signBilin_outer M) a)

/-- `signBilinNorm M` is attained by some pair of `±1` sign vectors. -/
theorem exists_sign_eq_signBilinNorm (M : Matrix ι κ ℝ) :
    ∃ (a : ι → Bool) (b : κ → Bool),
      |bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))| = signBilinNorm M := by
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite
    (f := fun a : ι → Bool => ⨆ b : κ → Bool,
      |bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))|)
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite
    (f := fun b : κ → Bool => |bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))|)
  exact ⟨a, b, hb.trans ha⟩

/-- The sign bilinear norm is nonnegative. -/
theorem signBilinNorm_nonneg (M : Matrix ι κ ℝ) : 0 ≤ signBilinNorm M := by
  obtain ⟨a, b, h⟩ := exists_sign_eq_signBilinNorm M
  exact h ▸ abs_nonneg _

/-- `signBilinNorm M` equals the maximum signed evaluation (without absolute values), since
negating all bits of `a` negates the bilinear form. -/
theorem signBilinNorm_eq_iSup_signed (M : Matrix ι κ ℝ) :
    signBilinNorm M =
      ⨆ (a : ι → Bool) (b : κ → Bool),
        bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j)) := by
  have hb1 (a : ι → Bool) : BddAbove (Set.range fun b : κ → Bool =>
      bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))) :=
    (Set.finite_range _).bddAbove
  have hb2 : BddAbove (Set.range fun a : ι → Bool => ⨆ b : κ → Bool,
      bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun a => ciSup_le fun b => ?_
    rcases le_or_gt 0 (bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))) with h | h
    · rw [abs_of_nonneg h]
      exact (le_ciSup (hb1 a) b).trans (le_ciSup hb2 a)
    · rw [abs_of_neg h]
      have hneg : -bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j)) =
          bilinForm M (fun i => signVal (!a i)) (fun j => signVal (b j)) := by
        simp only [Cslib.BitString.signVal_not, bilinForm_neg_left]
      rw [hneg]
      exact (le_ciSup (hb1 (fun i => !a i)) b).trans (le_ciSup hb2 (fun i => !a i))
  · refine ciSup_le fun a => ciSup_le fun b => ?_
    exact (le_abs_self _).trans (abs_bilinForm_sign_le_signBilinNorm M a b)

/-- `signBilinNorm M` is bounded above by `C` whenever every `±1` sign evaluation has absolute
value at most `C`. -/
theorem signBilinNorm_le (M : Matrix ι κ ℝ) {C : ℝ}
    (h : ∀ (a : ι → Bool) (b : κ → Bool),
      |bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))| ≤ C) :
    signBilinNorm M ≤ C :=
  ciSup_le fun a => ciSup_le fun b => h a b

@[simp] theorem signBilinNorm_zero : signBilinNorm (0 : Matrix ι κ ℝ) = 0 := by
  apply le_antisymm
  · exact signBilinNorm_le 0 fun a b => by simp [bilinForm]
  · exact signBilinNorm_nonneg 0

theorem signBilinNorm_smul (c : ℝ) (M : Matrix ι κ ℝ) :
    signBilinNorm (c • M) = |c| * signBilinNorm M := by
  apply le_antisymm
  · refine signBilinNorm_le (c • M) fun a b => ?_
    rw [bilinForm_smul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_bilinForm_sign_le_signBilinNorm M a b) (abs_nonneg c)
  · obtain ⟨a, b, hab⟩ := exists_sign_eq_signBilinNorm M
    rw [← hab, ← abs_mul, ← bilinForm_smul]
    exact abs_bilinForm_sign_le_signBilinNorm (c • M) a b

theorem signBilinNorm_neg (M : Matrix ι κ ℝ) : signBilinNorm (-M) = signBilinNorm M := by
  simpa using signBilinNorm_smul (-1 : ℝ) M

theorem signBilinNorm_add_le (M N : Matrix ι κ ℝ) :
    signBilinNorm (M + N) ≤ signBilinNorm M + signBilinNorm N := by
  refine signBilinNorm_le (M + N) fun a b => ?_
  rw [bilinForm_add]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_bilinForm_sign_le_signBilinNorm M a b)
      (abs_bilinForm_sign_le_signBilinNorm N a b))

theorem signBilinNorm_transpose (M : Matrix ι κ ℝ) : signBilinNorm Mᵀ = signBilinNorm M := by
  apply le_antisymm
  · refine signBilinNorm_le Mᵀ fun a b => ?_
    rw [bilinForm_transpose]
    exact abs_bilinForm_sign_le_signBilinNorm M b a
  · refine signBilinNorm_le M fun a b => ?_
    rw [← bilinForm_transpose]
    exact abs_bilinForm_sign_le_signBilinNorm Mᵀ b a

private theorem exists_sign_linear_ge {α : Type*} [Fintype α] (c x : α → ℝ)
    (hx : ∀ i, |x i| ≤ 1) :
    ∃ a : α → Bool, |∑ i, c i * x i| ≤ ∑ i, c i * signVal (a i) := by
  classical
  refine ⟨fun i => decide (c i < 0), ?_⟩
  calc |∑ i, c i * x i|
      ≤ ∑ i, |c i * x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hx i)
    _ = ∑ i, c i * signVal (decide (c i < 0)) := by
        refine sum_congr rfl fun i _ => ?_
        by_cases h : c i < 0
        · simp [h, abs_of_neg h]
        · push Not at h
          simp [not_lt.mpr h, abs_of_nonneg h]

/-- **Extreme-point theorem on the cube `[-1, 1]^ι × [-1, 1]^κ`**: any real bilinear form evaluated
on vectors with coordinates in `[-1, 1]` has magnitude at most its maximum on `{±1}` vertices. -/
theorem abs_bilinForm_le_signBilinNorm (M : Matrix ι κ ℝ) {x : ι → ℝ} {y : κ → ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    |bilinForm M x y| ≤ signBilinNorm M := by
  have h1 : bilinForm M x y = ∑ i, (∑ j, M i j * y j) * x i := by
    simp only [bilinForm, sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  obtain ⟨a, ha⟩ := exists_sign_linear_ge (fun i => ∑ j, M i j * y j) x hx
  have h2 : ∑ i, (∑ j, M i j * y j) * signVal (a i) =
      ∑ j, (∑ i, M i j * signVal (a i)) * y j := by
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  obtain ⟨b, hb⟩ := exists_sign_linear_ge (fun j => ∑ i, M i j * signVal (a i)) y hy
  have h3 : ∑ j, (∑ i, M i j * signVal (a i)) * signVal (b j) =
      bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j)) := by
    simp only [bilinForm, sum_mul]
    rw [sum_comm]
  calc |bilinForm M x y|
      = |∑ i, (∑ j, M i j * y j) * x i| := by rw [h1]
    _ ≤ ∑ i, (∑ j, M i j * y j) * signVal (a i) := ha
    _ ≤ |∑ i, (∑ j, M i j * y j) * signVal (a i)| := le_abs_self _
    _ = |∑ j, (∑ i, M i j * signVal (a i)) * y j| := by rw [h2]
    _ ≤ ∑ j, (∑ i, M i j * signVal (a i)) * signVal (b j) := hb
    _ ≤ |bilinForm M (fun i => signVal (a i)) (fun j => signVal (b j))| := by
        rw [h3]; exact le_abs_self _
    _ ≤ signBilinNorm M := abs_bilinForm_sign_le_signBilinNorm M a b

omit [Fintype ι] [Fintype κ] in
/-- Every real vector bilinear form in an arbitrary real inner product space can be realized in a
finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)` while preserving all norms and inner
products. -/
theorem exists_euclidean_realization_real [Finite ι] [Finite κ] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ι → E) (v : κ → E) :
    ∃ (d : ℕ) (u' : ι → EuclideanSpace ℝ (Fin d)) (v' : κ → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u' i‖ = ‖u i‖) ∧ (∀ j, ‖v' j‖ = ‖v j‖) ∧
      (∀ i j, inner ℝ (u' i) (v' j) = inner ℝ (u i) (v j)) ∧
      (∀ i i', inner ℝ (u' i) (u' i') = inner ℝ (u i) (u i')) := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range u ∪ Set.range v)
  have hfin : (Set.range u ∪ Set.range v).Finite := (Set.finite_range u).union (Set.finite_range v)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ hfin
  let b := stdOrthonormalBasis ℝ S
  let d := Module.finrank ℝ S
  let hu_mem (i : ι) : u i ∈ S := Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  let hv_mem (j : κ) : v j ∈ S := Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  refine ⟨d, fun i => b.repr ⟨u i, hu_mem i⟩, fun j => b.repr ⟨v j, hv_mem j⟩,
    fun i => by simp, fun j => by simp,
    fun i j => by simp [LinearIsometryEquiv.inner_map_map],
    fun i i' => by simp [LinearIsometryEquiv.inner_map_map]⟩

open scoped Matrix.Norms.L2Operator in
/-- **Spectral (`ℓ²` operator-norm) bound on real vector bilinear forms**: for any real matrix `M`
and vectors `u, v` in a real inner product space,
`|∑ i, ∑ j, M i j * ⟪u i, v j⟫| ≤ ‖M‖ * √(∑ i, ‖u i‖²) * √(∑ j, ‖v j‖²)`. -/
theorem abs_vecBilinForm_le_l2_opNorm [DecidableEq κ] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : Matrix ι κ ℝ) (u : ι → E) (v : κ → E) :
    |vecBilinForm M u v| ≤ ‖M‖ * √(∑ i, ‖u i‖ ^ 2) * √(∑ j, ‖v j‖ ^ 2) := by
  obtain ⟨d, u', v', hu', hv', hinn, _⟩ := exists_euclidean_realization_real u v
  have hrew : vecBilinForm M u v =
      ∑ r : Fin d, ∑ i : ι, ∑ j : κ, (u' i).ofLp r * M i j * (v' j).ofLp r := by
    unfold vecBilinForm
    have h1 : ∑ i : ι, ∑ j : κ, M i j * inner ℝ (u i) (v j) =
        ∑ i : ι, ∑ j : κ, ∑ r : Fin d, (u' i).ofLp r * M i j * (v' j).ofLp r := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← hinn i j, PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [h1]
    simp_rw [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset (Fin d)))]
    rw [sum_comm]
  rw [hrew]
  calc |∑ r : Fin d, ∑ i : ι, ∑ j : κ, (u' i).ofLp r * M i j * (v' j).ofLp r|
      ≤ ∑ r : Fin d, |∑ i : ι, ∑ j : κ, (u' i).ofLp r * M i j * (v' j).ofLp r| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin d,
          ‖M‖ * √(∑ i : ι, (u' i).ofLp r ^ 2) * √(∑ j : κ, (v' j).ofLp r ^ 2) :=
        sum_le_sum fun r _ =>
          Matrix.abs_sum_mul_le_l2_opNorm M (fun i => (u' i).ofLp r) (fun j => (v' j).ofLp r)
    _ = ‖M‖ * ∑ r : Fin d,
          √(∑ i : ι, (u' i).ofLp r ^ 2) * √(∑ j : κ, (v' j).ofLp r ^ 2) := by
        rw [mul_sum]
        exact sum_congr rfl fun r _ => by ring
    _ ≤ ‖M‖ * (√(∑ r : Fin d, √(∑ i : ι, (u' i).ofLp r ^ 2) ^ 2) *
          √(∑ r : Fin d, √(∑ j : κ, (v' j).ofLp r ^ 2) ^ 2)) := by
        exact mul_le_mul_of_nonneg_left
          (Real.sum_mul_le_sqrt_mul_sqrt univ _ _) (norm_nonneg M)
    _ = ‖M‖ * √(∑ i : ι, ‖u i‖ ^ 2) * √(∑ j : κ, ‖v j‖ ^ 2) := by
        have hsu : (∑ r : Fin d, √(∑ i : ι, (u' i).ofLp r ^ 2) ^ 2) = ∑ i : ι, ‖u i‖ ^ 2 := by
          trans ∑ r : Fin d, ∑ i : ι, (u' i).ofLp r ^ 2
          · exact sum_congr rfl fun r _ =>
              Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)
          · rw [sum_comm]
            exact sum_congr rfl fun i _ => by
              rw [← hu' i, EuclideanSpace.real_norm_sq_eq]
        have hsv : (∑ r : Fin d, √(∑ j : κ, (v' j).ofLp r ^ 2) ^ 2) = ∑ j : κ, ‖v j‖ ^ 2 := by
          trans ∑ r : Fin d, ∑ j : κ, (v' j).ofLp r ^ 2
          · exact sum_congr rfl fun r _ =>
              Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
          · rw [sum_comm]
            exact sum_congr rfl fun j _ => by
              rw [← hv' j, EuclideanSpace.real_norm_sq_eq]
        rw [hsu, hsv, mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- Unit-ball spectral bound on real vector bilinear forms: if `‖u i‖ ≤ 1` and `‖v j‖ ≤ 1`, then
`|vecBilinForm M u v| ≤ ‖M‖ * √(|ι| * |κ|)`. -/
theorem abs_vecBilinForm_le_l2_opNorm_card [DecidableEq κ] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : Matrix ι κ ℝ) {u : ι → E} {v : κ → E}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |vecBilinForm M u v| ≤ ‖M‖ * √((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
  have hsu : ∑ i : ι, ‖u i‖ ^ 2 ≤ Fintype.card ι := by
    calc ∑ i : ι, ‖u i‖ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) :=
          sum_le_sum fun i _ => by nlinarith [norm_nonneg (u i), hu i]
      _ = Fintype.card ι := by simp
  have hsv : ∑ j : κ, ‖v j‖ ^ 2 ≤ Fintype.card κ := by
    calc ∑ j : κ, ‖v j‖ ^ 2 ≤ ∑ _j : κ, (1 : ℝ) :=
          sum_le_sum fun j _ => by nlinarith [norm_nonneg (v j), hv j]
      _ = Fintype.card κ := by simp
  calc |vecBilinForm M u v|
      ≤ ‖M‖ * √(∑ i, ‖u i‖ ^ 2) * √(∑ j, ‖v j‖ ^ 2) := abs_vecBilinForm_le_l2_opNorm M u v
    _ ≤ ‖M‖ * √(Fintype.card ι : ℝ) * √(Fintype.card κ : ℝ) := by
        gcongr
    _ = ‖M‖ * √((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
        rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _)]

end RealBilin

section ComplexBilin

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Scalar bilinear form `∑ i, ∑ j, M i j * z i * w j` of a finite complex matrix `M`. -/
def complexBilinForm (M : Matrix ι κ ℂ) (z : ι → ℂ) (w : κ → ℂ) : ℂ :=
  ∑ i : ι, ∑ j : κ, M i j * z i * w j

/-- Vector inner-product bilinear form `∑ i, ∑ j, M i j * ⟪u i, v j⟫_ℂ` of a finite complex
matrix `M` evaluated on vectors in a complex inner product space `E`. -/
noncomputable def complexVecBilinForm {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℂ E] (M : Matrix ι κ ℂ) (u : ι → E) (v : κ → E) : ℂ :=
  ∑ i : ι, ∑ j : κ, M i j * inner ℂ (u i) (v j)

/-- The complex unit-disc (`ℓ∞ → ℓ¹`) bilinear norm of a finite complex matrix `M`: the supremum
of `‖∑ i, ∑ j, M i j * z i * w j‖` over `‖z i‖ ≤ 1` and `‖w j‖ ≤ 1`. -/
noncomputable def complexDiscBilinNorm (M : Matrix ι κ ℂ) : ℝ :=
  ⨆ (z : {z : ι → ℂ // ∀ i, ‖z i‖ ≤ 1}) (w : {w : κ → ℂ // ∀ j, ‖w j‖ ≤ 1}),
    ‖complexBilinForm M z.1 w.1‖

private theorem norm_complexBilinForm_le_sum_norm (M : Matrix ι κ ℂ) {z : ι → ℂ} {w : κ → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖complexBilinForm M z w‖ ≤ ∑ i : ι, ∑ j : κ, ‖M i j‖ := by
  unfold complexBilinForm
  refine (norm_sum_le _ _).trans <| sum_le_sum fun i _ => (norm_sum_le _ _).trans <|
    sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul]
  calc ‖M i j‖ * ‖z i‖ * ‖w j‖ ≤ ‖M i j‖ * 1 * 1 := by
        gcongr
        · exact hz i
        · exact hw j
    _ = ‖M i j‖ := by ring

private theorem bddAbove_complexDisc_inner (M : Matrix ι κ ℂ)
    (z : {z : ι → ℂ // ∀ i, ‖z i‖ ≤ 1}) :
    BddAbove (Set.range fun w : {w : κ → ℂ // ∀ j, ‖w j‖ ≤ 1} =>
      ‖complexBilinForm M z.1 w.1‖) :=
  ⟨∑ i : ι, ∑ j : κ, ‖M i j‖, by
    rintro _ ⟨w, rfl⟩
    exact norm_complexBilinForm_le_sum_norm M z.2 w.2⟩

private theorem bddAbove_complexDisc_outer (M : Matrix ι κ ℂ) :
    BddAbove (Set.range fun z : {z : ι → ℂ // ∀ i, ‖z i‖ ≤ 1} =>
      ⨆ w : {w : κ → ℂ // ∀ j, ‖w j‖ ≤ 1}, ‖complexBilinForm M z.1 w.1‖) := by
  have : Nonempty {w : κ → ℂ // ∀ j, ‖w j‖ ≤ 1} := ⟨⟨fun _ => 0, fun _ => by simp⟩⟩
  exact ⟨∑ i : ι, ∑ j : κ, ‖M i j‖, by
    rintro _ ⟨z, rfl⟩
    exact ciSup_le fun w => norm_complexBilinForm_le_sum_norm M z.2 w.2⟩

/-- Every evaluation of `complexBilinForm M` on unit-disc vectors is bounded by
`complexDiscBilinNorm M`. -/
theorem norm_complexBilinForm_le_complexDiscBilinNorm (M : Matrix ι κ ℂ) {z : ι → ℂ} {w : κ → ℂ}
    (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖complexBilinForm M z w‖ ≤ complexDiscBilinNorm M :=
  (le_ciSup (bddAbove_complexDisc_inner M ⟨z, hz⟩) ⟨w, hw⟩).trans
    (le_ciSup (bddAbove_complexDisc_outer M) ⟨z, hz⟩)

/-- `complexDiscBilinNorm M` is nonnegative. -/
theorem complexDiscBilinNorm_nonneg (M : Matrix ι κ ℂ) : 0 ≤ complexDiscBilinNorm M := by
  have h := norm_complexBilinForm_le_complexDiscBilinNorm M
    (z := fun _ => 0) (w := fun _ => 0) (fun _ => by simp) (fun _ => by simp)
  exact (norm_nonneg _).trans h

/-- Scaling a complex matrix by `ζ : ℂ` scales its complex unit-disc bilinear norm by `‖ζ‖`. -/
theorem complexDiscBilinNorm_smul (ζ : ℂ) (M : Matrix ι κ ℂ) :
    complexDiscBilinNorm (ζ • M) = ‖ζ‖ * complexDiscBilinNorm M := by
  have : Nonempty {z : ι → ℂ // ∀ i, ‖z i‖ ≤ 1} := ⟨⟨fun _ => 0, fun _ => by simp⟩⟩
  have : Nonempty {w : κ → ℂ // ∀ j, ‖w j‖ ≤ 1} := ⟨⟨fun _ => 0, fun _ => by simp⟩⟩
  have hsmul (z : ι → ℂ) (w : κ → ℂ) :
      complexBilinForm (ζ • M) z w = ζ * complexBilinForm M z w := by
    simp only [complexBilinForm, Matrix.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
  apply le_antisymm
  · refine ciSup_le fun z => ciSup_le fun w => ?_
    rw [hsmul, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_complexBilinForm_le_complexDiscBilinNorm M z.2 w.2) (norm_nonneg ζ)
  · by_cases hζ : ζ = 0
    · simp [hζ, complexDiscBilinNorm_nonneg]
    · have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
      rw [← le_div_iff₀' hpos]
      refine ciSup_le fun z => ciSup_le fun w => ?_
      rw [le_div_iff₀' hpos, ← norm_mul, ← hsmul]
      exact norm_complexBilinForm_le_complexDiscBilinNorm (ζ • M) z.2 w.2

/-- The real sign norm of `M.map Complex.re` is at most `complexDiscBilinNorm M`. -/
theorem signBilinNorm_re_le_complexDiscBilinNorm (M : Matrix ι κ ℂ) :
    signBilinNorm (M.map Complex.re) ≤ complexDiscBilinNorm M := by
  refine signBilinNorm_le _ fun a b => ?_
  have hre : bilinForm (M.map Complex.re) (fun i => signVal (a i)) (fun j => signVal (b j)) =
      (complexBilinForm M (fun i => (signVal (a i) : ℂ)) (fun j => (signVal (b j) : ℂ))).re := by
    simp only [bilinForm, complexBilinForm, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre]
  exact (Complex.abs_re_le_norm _).trans
    (norm_complexBilinForm_le_complexDiscBilinNorm M
      (fun i => by simp) (fun j => by simp))

/-- The real sign norm of `M.map Complex.im` is at most `complexDiscBilinNorm M`. -/
theorem signBilinNorm_im_le_complexDiscBilinNorm (M : Matrix ι κ ℂ) :
    signBilinNorm (M.map Complex.im) ≤ complexDiscBilinNorm M := by
  refine signBilinNorm_le _ fun a b => ?_
  have him : bilinForm (M.map Complex.im) (fun i => signVal (a i)) (fun j => signVal (b j)) =
      (complexBilinForm M (fun i => (signVal (a i) : ℂ)) (fun j => (signVal (b j) : ℂ))).im := by
    simp only [bilinForm, complexBilinForm, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, sub_zero]
  rw [him]
  exact (Complex.abs_im_le_norm _).trans
    (norm_complexBilinForm_le_complexDiscBilinNorm M
      (fun i => by simp) (fun j => by simp))

omit [Fintype ι] [Fintype κ] in
/-- Every complex vector bilinear form in an arbitrary complex inner product space can be realized
in `EuclideanSpace ℂ (Fin d)` while preserving all norms and inner products. -/
theorem exists_euclidean_realization_complex [Finite ι] [Finite κ] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u : ι → E) (v : κ → E) :
    ∃ (d : ℕ) (u' : ι → EuclideanSpace ℂ (Fin d)) (v' : κ → EuclideanSpace ℂ (Fin d)),
      (∀ i, ‖u' i‖ = ‖u i‖) ∧ (∀ j, ‖v' j‖ = ‖v j‖) ∧
      (∀ i j, inner ℂ (u' i) (v' j) = inner ℂ (u i) (v j)) := by
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range u ∪ Set.range v)
  have hfin : (Set.range u ∪ Set.range v).Finite := (Set.finite_range u).union (Set.finite_range v)
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ hfin
  let b := stdOrthonormalBasis ℂ S
  let d := Module.finrank ℂ S
  let hu_mem (i : ι) : u i ∈ S := Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  let hv_mem (j : κ) : v j ∈ S := Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  refine ⟨d, fun i => b.repr ⟨u i, hu_mem i⟩, fun j => b.repr ⟨v j, hv_mem j⟩,
    fun i => by simp, fun j => by simp,
    fun i j => by simp [LinearIsometryEquiv.inner_map_map]⟩

open scoped Matrix.Norms.L2Operator in
/-- **Spectral (`ℓ²` operator-norm) bound on complex scalar bilinear forms**:
`‖∑ i, ∑ j, p i * M i j * q j‖ ≤ ‖M‖ * √(∑ i, ‖p i‖²) * √(∑ j, ‖q j‖²)`. -/
theorem norm_sum_mul_le_l2_opNorm_complex [DecidableEq κ] (M : Matrix ι κ ℂ)
    (p : ι → ℂ) (q : κ → ℂ) :
    ‖∑ i, ∑ j, p i * M i j * q j‖ ≤
      ‖M‖ * √(∑ i, ‖p i‖ ^ 2) * √(∑ j, ‖q j‖ ^ 2) := by
  have hcs := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 (star p) : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 (M *ᵥ q) : EuclideanSpace ℂ ι)
  have hinn : inner ℂ (WithLp.toLp 2 (star p) : EuclideanSpace ℂ ι)
      (WithLp.toLp 2 (M *ᵥ q) : EuclideanSpace ℂ ι) = ∑ i, ∑ j, p i * M i j * q j := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, mulVec, Pi.star_apply, star_star, sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hnp : ‖(WithLp.toLp 2 (star p) : EuclideanSpace ℂ ι)‖ = √(∑ i, ‖p i‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact sum_congr rfl fun i _ => by simp
  have hop := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 q)
  have hnq : ‖(WithLp.toLp 2 q : EuclideanSpace ℂ κ)‖ = √(∑ j, ‖q j‖ ^ 2) :=
    EuclideanSpace.norm_eq _
  rw [hinn, hnp] at hcs
  rw [hnq] at hop
  calc ‖∑ i, ∑ j, p i * M i j * q j‖
      ≤ √(∑ i, ‖p i‖ ^ 2) * ‖(WithLp.toLp 2 (M *ᵥ q) : EuclideanSpace ℂ ι)‖ := hcs
    _ ≤ √(∑ i, ‖p i‖ ^ 2) * (‖M‖ * √(∑ j, ‖q j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (by simpa using hop) (Real.sqrt_nonneg _)
    _ = ‖M‖ * √(∑ i, ‖p i‖ ^ 2) * √(∑ j, ‖q j‖ ^ 2) := by ring

open scoped Matrix.Norms.L2Operator in
/-- **Spectral (`ℓ²` operator-norm) bound on complex vector bilinear forms**: for any complex
matrix `M` and vectors `u, v` in a complex inner product space,
`‖∑ i, ∑ j, M i j * ⟪u i, v j⟫_ℂ‖ ≤ ‖M‖ * √(∑ i, ‖u i‖²) * √(∑ j, ‖v j‖²)`. -/
theorem norm_complexVecBilinForm_le_l2_opNorm [DecidableEq κ] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (M : Matrix ι κ ℂ) (u : ι → E) (v : κ → E) :
    ‖complexVecBilinForm M u v‖ ≤ ‖M‖ * √(∑ i, ‖u i‖ ^ 2) * √(∑ j, ‖v j‖ ^ 2) := by
  obtain ⟨d, u', v', hu', hv', hinn⟩ := exists_euclidean_realization_complex u v
  have hrew : complexVecBilinForm M u v =
      ∑ r : Fin d, ∑ i : ι, ∑ j : κ, star ((u' i).ofLp r) * M i j * (v' j).ofLp r := by
    unfold complexVecBilinForm
    have h1 : ∑ i : ι, ∑ j : κ, M i j * inner ℂ (u i) (v j) =
        ∑ i : ι, ∑ j : κ, ∑ r : Fin d, star ((u' i).ofLp r) * M i j * (v' j).ofLp r := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← hinn i j, PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [RCLike.inner_apply, starRingEnd_apply]
      ring
    rw [h1]
    simp_rw [sum_comm (s := (univ : Finset κ)) (t := (univ : Finset (Fin d)))]
    rw [sum_comm]
  rw [hrew]
  calc ‖∑ r : Fin d, ∑ i : ι, ∑ j : κ, star ((u' i).ofLp r) * M i j * (v' j).ofLp r‖
      ≤ ∑ r : Fin d, ‖∑ i : ι, ∑ j : κ, star ((u' i).ofLp r) * M i j * (v' j).ofLp r‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r : Fin d,
          ‖M‖ * √(∑ i : ι, ‖star ((u' i).ofLp r)‖ ^ 2) * √(∑ j : κ, ‖(v' j).ofLp r‖ ^ 2) :=
        sum_le_sum fun r _ =>
          norm_sum_mul_le_l2_opNorm_complex M
            (fun i => star ((u' i).ofLp r)) (fun j => (v' j).ofLp r)
    _ = ‖M‖ * ∑ r : Fin d,
          √(∑ i : ι, ‖(u' i).ofLp r‖ ^ 2) * √(∑ j : κ, ‖(v' j).ofLp r‖ ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => ?_
        simp only [norm_star]
        ring
    _ ≤ ‖M‖ * (√(∑ r : Fin d, √(∑ i : ι, ‖(u' i).ofLp r‖ ^ 2) ^ 2) *
          √(∑ r : Fin d, √(∑ j : κ, ‖(v' j).ofLp r‖ ^ 2) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (Real.sum_mul_le_sqrt_mul_sqrt univ _ _) (norm_nonneg M)
    _ = ‖M‖ * √(∑ i : ι, ‖u i‖ ^ 2) * √(∑ j : κ, ‖v j‖ ^ 2) := by
        have hsu : (∑ r : Fin d, √(∑ i : ι, ‖(u' i).ofLp r‖ ^ 2) ^ 2) = ∑ i : ι, ‖u i‖ ^ 2 := by
          trans ∑ r : Fin d, ∑ i : ι, ‖(u' i).ofLp r‖ ^ 2
          · exact sum_congr rfl fun r _ => Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _)
          · rw [sum_comm]
            exact sum_congr rfl fun i _ => by rw [← hu' i, EuclideanSpace.norm_sq_eq]
        have hsv : (∑ r : Fin d, √(∑ j : κ, ‖(v' j).ofLp r‖ ^ 2) ^ 2) = ∑ j : κ, ‖v j‖ ^ 2 := by
          trans ∑ r : Fin d, ∑ j : κ, ‖(v' j).ofLp r‖ ^ 2
          · exact sum_congr rfl fun r _ => Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
          · rw [sum_comm]
            exact sum_congr rfl fun j _ => by rw [← hv' j, EuclideanSpace.norm_sq_eq]
        rw [hsu, hsv, mul_assoc]

end ComplexBilin

section CHSHWitness

/-- The `2 × 2` sign matrix `[[1, 1], [1, -1]]` indexed by `Bool × Bool`. -/
def chshMatrix : Matrix Bool Bool ℝ :=
  Matrix.of fun x y => if x && y then -1 else 1

/-- Explicit expansion of `bilinForm chshMatrix`. -/
theorem bilinForm_chshMatrix (x y : Bool → ℝ) :
    bilinForm chshMatrix x y =
      x false * y false + x false * y true + x true * y false - x true * y true := by
  simp only [bilinForm, Fintype.sum_bool, chshMatrix, Matrix.of_apply, Bool.and_true,
    Bool.and_false, ↓reduceIte, Bool.false_eq_true]
  ring

/-- The sign bilinear norm of `chshMatrix` is `2`. -/
theorem signBilinNorm_chshMatrix : signBilinNorm chshMatrix = 2 := by
  apply le_antisymm
  · refine signBilinNorm_le chshMatrix fun a b => ?_
    rw [bilinForm_chshMatrix]
    cases a false <;> cases a true <;> cases b false <;> cases b true <;> norm_num
  · have h := abs_bilinForm_sign_le_signBilinNorm chshMatrix (fun _ => false) (fun _ => false)
    rw [bilinForm_chshMatrix] at h
    norm_num at h
    exact h

/-- Optimal unit vectors on Alice's side for `chshMatrix`: standard basis vectors `(1, 0)` and
`(0, 1)` in `ℝ²`. -/
noncomputable def chshOptU (x : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if x then ![0, 1] else ![1, 0])

/-- Optimal unit vectors on Bob's side for `chshMatrix`: `(1/√2, 1/√2)` and `(1/√2, -1/√2)` in
`ℝ²`. -/
noncomputable def chshOptV (y : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (if y then ![1 / √2, -(1 / √2)] else ![1 / √2, 1 / √2])

theorem norm_chshOptU (x : Bool) : ‖chshOptU x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  cases x <;> norm_num [chshOptU]

theorem norm_chshOptV (y : Bool) : ‖chshOptV y‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  cases y <;> simp only [chshOptV, WithLp.ofLp_toLp, ↓reduceIte, Bool.false_eq_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_div, neg_sq, inv_pow,
    Real.sq_sqrt zero_le_two] <;> norm_num

/-- The optimal unit vectors in `ℝ²` achieve `2√2` on `chshMatrix`, witnessing a `√2` ratio over
`signBilinNorm chshMatrix = 2`. -/
theorem vecBilinForm_chshMatrix_opt :
    vecBilinForm chshMatrix chshOptU chshOptV = 2 * √2 := by
  simp only [vecBilinForm, Fintype.sum_bool, chshMatrix, Matrix.of_apply, Bool.and_true,
    Bool.and_false, ↓reduceIte, Bool.false_eq_true, PiLp.inner_apply, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial, chshOptU, chshOptV,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hpos : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp
  nlinarith

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of `chshMatrix` is `√2`. -/
theorem l2_opNorm_chshMatrix : ‖chshMatrix‖ = √2 := by
  have hclm : ‖chshMatrix‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) chshMatrix‖ := rfl
  rw [hclm]
  apply le_antisymm
  · refine Matrix.opNorm_toEuclideanCLM_le_of_inner chshMatrix (Real.sqrt_nonneg 2)
      fun u v hu hv => ?_
    have h1 : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) chshMatrix v) =
        u.ofLp false * (v.ofLp false + v.ofLp true) +
        u.ofLp true * (v.ofLp false - v.ofLp true) := by
      simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Fintype.sum_bool,
        chshMatrix, Matrix.of_apply, Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [h1]
    have hu' : u.ofLp false ^ 2 + u.ofLp true ^ 2 ≤ 1 := by
      have := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).mp hu
      simpa only [Fintype.sum_bool, add_comm] using this
    have hv' : v.ofLp false ^ 2 + v.ofLp true ^ 2 ≤ 1 := by
      have := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).mp hv
      simpa only [Fintype.sum_bool, add_comm] using this
    have hsq : (u.ofLp false * (v.ofLp false + v.ofLp true) +
        u.ofLp true * (v.ofLp false - v.ofLp true)) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (u.ofLp false * (v.ofLp false - v.ofLp true) -
        u.ofLp true * (v.ofLp false + v.ofLp true))]
    calc u.ofLp false * (v.ofLp false + v.ofLp true) +
          u.ofLp true * (v.ofLp false - v.ofLp true)
        ≤ |u.ofLp false * (v.ofLp false + v.ofLp true) +
            u.ofLp true * (v.ofLp false - v.ofLp true)| := le_abs_self _
      _ = √((u.ofLp false * (v.ofLp false + v.ofLp true) +
            u.ofLp true * (v.ofLp false - v.ofLp true)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √2 := Real.sqrt_le_sqrt hsq
  · let u : EuclideanSpace ℝ Bool := WithLp.toLp 2 (fun b => if b then 0 else 1)
    let v : EuclideanSpace ℝ Bool := WithLp.toLp 2 (fun _ => 1 / √2)
    have hu : ‖u‖ ≤ 1 := by
      rw [EuclideanSpace.norm_le_one_iff_sum_sq_le_one, Fintype.sum_bool]
      norm_num [u]
    have hv : ‖v‖ ≤ 1 := by
      rw [EuclideanSpace.norm_le_one_iff_sum_sq_le_one, Fintype.sum_bool]
      simp only [v, one_div, inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hle := Matrix.abs_inner_toEuclideanCLM_le_opNorm chshMatrix hu hv
    have heval : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) chshMatrix v) = √2 := by
      simp only [Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec, Fintype.sum_bool,
        chshMatrix, Matrix.of_apply, Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true,
        u, v]
      have hpos : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp
      linarith
    rw [heval, abs_of_nonneg (Real.sqrt_nonneg 2)] at hle
    exact hle

end CHSHWitness

end Cslib.Analysis.Grothendieck
