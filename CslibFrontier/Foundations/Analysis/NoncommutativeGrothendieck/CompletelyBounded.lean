/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixForms
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completely bounded norms and operator-norm dominance on matrix algebras

This module develops completely bounded norms for linear maps and bilinear forms on
finite-dimensional complex matrix algebras `Matrix m m ℂ` and `Matrix n n ℂ`, together with
operator-norm dominance bounds and concrete non-vacuity witnesses:

1. **Matrix amplifications and completely bounded norm (`cbNorm`)**: for a linear map
   `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`, the `k`-th amplification
   `matrixAmplify k Φ : Matrix (Fin k × m) (Fin k × m) ℂ →ₗ[ℂ] Matrix (Fin k × n) (Fin k × n) ℂ`
   applies `Φ` blockwise. Every linear map on finite matrix algebras is completely bounded with
   `‖Φ‖ ≤ cbNorm Φ`.
2. **Kraus / completely positive operator-norm dominance**: for a Kraus map
   `Φ(X) = ∑ t, V t * X * (W t)ᴴ`,
   `‖matrixAmplify k Φ Z‖ ≤ √‖∑ t, V t * (V t)ᴴ‖ * √‖∑ t, W t * (W t)ᴴ‖ * ‖Z‖` uniformly in `k`,
   yielding `cbNorm (krausMap V V) = ‖krausMap V V 1‖` for completely positive maps.
3. **Bilinear matrix amplifications (`bilinAmplify`, `bilinCBNorm`) and sandwiched dominance**:
   for a bilinear form `B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ`, the matrix-product
   amplification `(bilinAmplify k B X Y) p q = ∑ r, B (block X p r) (block Y r q)` satisfies
   `bilinOpNorm B ≤ bilinCBNorm B`, and every sandwiched form `B(X, Y) = ⟨ξ, X M Y η⟩` obeys
   `bilinCBNorm B ≤ ‖ξ‖ * ‖M‖ * ‖η‖`.
4. **Concrete non-vacuity witness**: on `Matrix Bool Bool ℂ`, `traceBilin X Y = (X * Y).trace`
   has `bilinOpNorm traceBilin = 2`, explicitly verifying non-vacuity of the noncommutative
   Grothendieck and completely bounded bounds.

## Main definitions

* `Cslib.Analysis.Grothendieck.matrixAmplify`: `k`-th matrix amplification of a linear map on
  complex matrices.
* `Cslib.Analysis.Grothendieck.cbNorm`: completely bounded norm `⨆ k, ‖matrixAmplify (k + 1) Φ‖`.
* `Cslib.Analysis.Grothendieck.krausMap`: elementary / Kraus operator `X ↦ ∑ t, V t * X * (W t)ᴴ`.
* `Cslib.Analysis.Grothendieck.bilinAmplify`, `Cslib.Analysis.Grothendieck.bilinCBNorm`:
  bilinear matrix amplification and completely bounded bilinear norm.
* `Cslib.Analysis.Grothendieck.sandwichedBilin`: sandwiched matrix bilinear form
  `(X, Y) ↦ star ξ ⬝ᵥ ((X * M * Y) *ᵥ η)`.
* `Cslib.Analysis.Grothendieck.traceBilin`: trace bilinear form `(X, Y) ↦ (X * Y).trace` on
  `Matrix Bool Bool ℂ`.

## Main results

* `Cslib.Analysis.Grothendieck.opNorm_le_cbNorm`,
  `Cslib.Analysis.Grothendieck.norm_matrixAmplify_le_cbNorm`: operator norm dominance by `cbNorm`.
* `Cslib.Analysis.Grothendieck.norm_matrixAmplify_kraus_le`,
  `Cslib.Analysis.Grothendieck.cbNorm_kraus_le`,
  `Cslib.Analysis.Grothendieck.cbNorm_kraus_self_eq_norm_one`: completely bounded norm bounds for
  Kraus and completely positive maps.
* `Cslib.Analysis.Grothendieck.bilinOpNorm_le_bilinCBNorm`,
  `Cslib.Analysis.Grothendieck.norm_bilinAmplify_sandwiched_le`,
  `Cslib.Analysis.Grothendieck.bilinCBNorm_sandwiched_le`: bilinear completely bounded dominance.
* `Cslib.Analysis.Grothendieck.bilinOpNorm_traceBilin`: concrete `2 × 2` evaluation witness.
-/

@[expose] public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix Cslib.Quantum
open scoped BigOperators Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### Block extraction and Kronecker operator-norm helpers -/

section BlockHelpers

/-- Extract the `(p, q)` matrix block of size `m × n` from a block matrix indexed by
`(k × m) × (l × n)`. -/
def matBlock {k l m n : Type*} (Z : Matrix (k × m) (l × n) ℂ) (p : k) (q : l) :
    Matrix m n ℂ :=
  Matrix.of fun i j => Z (p, i) (q, j)

/-- Extract the `(i, j)` scalar slice of size `k × l` from a block matrix indexed by
`(k × m) × (l × n)`. -/
def matSlice {k l m n : Type*} (Z : Matrix (k × m) (l × n) ℂ) (i : m) (j : n) :
    Matrix k l ℂ :=
  Matrix.of fun p q => Z (p, i) (q, j)

theorem norm_matSlice_le {k l m n : Type*} [Fintype k] [Fintype l] [DecidableEq l]
    [Fintype m] [Fintype n] [DecidableEq n]
    (Z : Matrix (k × m) (l × n) ℂ) (i : m) (j : n) :
    ‖matSlice Z i j‖ ≤ ‖Z‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Z) fun x => ?_
  let x' : EuclideanSpace ℂ (l × n) :=
    WithLp.toLp 2 fun qn => if qn.2 = j then x.ofLp qn.1 else 0
  have hx' : ‖x'‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single j (fun r _ hr => by simp [x', hr]) (fun h => absurd (mem_univ j) h)]
    simp [x']
  have hmul_eq (p : k) : ((matSlice Z i j) *ᵥ x.ofLp) p = (Z *ᵥ x'.ofLp) (p, i) := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, matSlice, Matrix.of_apply]
    refine sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single j (fun r _ hr => by simp [x', hr]) (fun h => absurd (mem_univ j) h)]
    simp [x']
  have hle_norm : ‖(EuclideanSpace.equiv k ℂ).symm ((matSlice Z i j) *ᵥ x.ofLp)‖ ≤
      ‖(EuclideanSpace.equiv (k × m) ℂ).symm (Z *ᵥ x'.ofLp)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine sum_le_sum fun p _ => ?_
    calc ‖((matSlice Z i j) *ᵥ x.ofLp) p‖ ^ 2
        = ‖(Z *ᵥ x'.ofLp) (p, i)‖ ^ 2 := by rw [hmul_eq p]
      _ ≤ ∑ r : m, ‖(Z *ᵥ x'.ofLp) (p, r)‖ ^ 2 :=
          Finset.single_le_sum (f := fun r => ‖(Z *ᵥ x'.ofLp) (p, r)‖ ^ 2)
            (fun r _ => sq_nonneg _) (mem_univ i)
  have hop := Matrix.l2_opNorm_mulVec Z x'
  rw [hx'] at hop
  exact hle_norm.trans hop

theorem l2_opNorm_kronecker_one_left_le {k m n : Type*} [Fintype k] [DecidableEq k]
    [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    ‖(1 : Matrix k k ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun p _ => ?_
  let xp : EuclideanSpace ℂ n := WithLp.toLp 2 fun j => x.ofLp (p, j)
  have hslice (i : m) : (((1 : Matrix k k ℂ) ⊗ₖ B) *ᵥ x.ofLp) (p, i) = (B *ᵥ xp.ofLp) i := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, xp]
    rw [Finset.sum_eq_single p (fun q _ hqp => sum_eq_zero fun j _ => by simp [Ne.symm hqp])
      (fun h => absurd (mem_univ p) h)]
    simp
  have h1 : (∑ i : m, ‖(((1 : Matrix k k ℂ) ⊗ₖ B) *ᵥ x.ofLp) (p, i)‖ ^ 2) =
      ‖(EuclideanSpace.equiv m ℂ).symm (B *ᵥ xp.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun i _ => by rw [hslice i]; rfl
  have hop := Matrix.l2_opNorm_mulVec B xp
  have hsq : ‖(EuclideanSpace.equiv m ℂ).symm (B *ᵥ xp.ofLp)‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖xp‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [EuclideanSpace.norm_sq_eq xp] at hsq
  exact h1 ▸ hsq

theorem l2_opNorm_kronecker_one_right_le {k l n : Type*} [Fintype k]
    [Fintype l] [DecidableEq l] [Fintype n] [DecidableEq n] (A : Matrix k l ℂ) :
    ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖A‖ := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right,
    Fintype.sum_prod_type_right, mul_sum]
  refine sum_le_sum fun j _ => ?_
  let xj : EuclideanSpace ℂ l := WithLp.toLp 2 fun q => x.ofLp (q, j)
  have hslice (p : k) : ((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ x.ofLp) (p, j) = (A *ᵥ xj.ofLp) p := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, xj]
    refine sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single j (fun r _ hr => by simp [Ne.symm hr])
      (fun h => absurd (mem_univ j) h)]
    simp
  have h1 : (∑ p : k, ‖((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ x.ofLp) (p, j)‖ ^ 2) =
      ‖(EuclideanSpace.equiv k ℂ).symm (A *ᵥ xj.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun p _ => by rw [hslice p]; rfl
  have hop := Matrix.l2_opNorm_mulVec A xj
  have hsq : ‖(EuclideanSpace.equiv k ℂ).symm (A *ᵥ xj.ofLp)‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖xj‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [EuclideanSpace.norm_sq_eq xj] at hsq
  exact h1 ▸ hsq

/-- Submultiplicativity of the `ℓ²` operator norm under Kronecker product:
`‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem l2_opNorm_kronecker_le {k l m n : Type*} [Fintype k]
    [Fintype l] [DecidableEq l] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix k l ℂ) (B : Matrix m n ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  have hfac : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix l l ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfac]
  exact (Matrix.l2_opNorm_mul _ _).trans <|
    mul_le_mul (l2_opNorm_kronecker_one_right_le A) (l2_opNorm_kronecker_one_left_le B)
      (norm_nonneg _) (norm_nonneg _)

private theorem matrix_eq_sum_single {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (A : Matrix p q ℂ) :
    A = ∑ i : p, ∑ j : q, A i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a (fun i _ hi => sum_eq_zero fun j _ => by simp [hi])
    (fun h => absurd (mem_univ a) h)]
  rw [Finset.sum_eq_single b (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ b) h)]
  simp

end BlockHelpers

/-! ### Completely bounded norm of linear maps on complex matrix algebras -/

section LinearCB

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The `k`-th matrix amplification of a complex linear map `Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ`,
applying `Φ` entrywise to each `m × m` block of a `(k × m) × (k × m)` matrix. -/
def matrixAmplify (k : ℕ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (Fin k × m) (Fin k × m) ℂ →ₗ[ℂ] Matrix (Fin k × n) (Fin k × n) ℂ where
  toFun Z := Matrix.of fun pi qj => Φ (matBlock Z pi.1 qj.1) pi.2 qj.2
  map_add' Z₁ Z₂ := by
    ext ⟨p, i⟩ ⟨q, j⟩
    have hblk : matBlock (Z₁ + Z₂) p q = matBlock Z₁ p q + matBlock Z₂ p q := rfl
    simp only [Matrix.of_apply, Matrix.add_apply, hblk, map_add]
  map_smul' c Z := by
    ext ⟨p, i⟩ ⟨q, j⟩
    have hblk : matBlock (c • Z) p q = c • matBlock Z p q := rfl
    simp only [Matrix.of_apply, Matrix.smul_apply, hblk, map_smul, RingHom.id_apply, smul_eq_mul]

/-- Uniform-in-`k` upper bound on the operator norm of `matrixAmplify k Φ`. -/
theorem norm_matrixAmplify_le_sum_basis (k : ℕ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Z : Matrix (Fin k × m) (Fin k × m) ℂ) :
    ‖matrixAmplify k Φ Z‖ ≤ (∑ i : m, ∑ j : m, ‖Φ (Matrix.single i j (1 : ℂ))‖) * ‖Z‖ := by
  have hexp : matrixAmplify k Φ Z =
      ∑ i : m, ∑ j : m, (matSlice Z i j) ⊗ₖ Φ (Matrix.single i j (1 : ℂ)) := by
    ext ⟨p, a⟩ ⟨q, b⟩
    have hblk := matrix_eq_sum_single (matBlock Z p q)
    simp only [matrixAmplify, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.sum_apply,
      kroneckerMap_apply, matSlice]
    rw [hblk]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matBlock,
      Matrix.of_apply]
  rw [hexp]
  calc ‖∑ i : m, ∑ j : m, (matSlice Z i j) ⊗ₖ Φ (Matrix.single i j (1 : ℂ))‖
      ≤ ∑ i : m, ∑ j : m, ‖(matSlice Z i j) ⊗ₖ Φ (Matrix.single i j (1 : ℂ))‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i : m, ∑ j : m, ‖matSlice Z i j‖ * ‖Φ (Matrix.single i j (1 : ℂ))‖ :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => l2_opNorm_kronecker_le _ _
    _ ≤ ∑ i : m, ∑ j : m, ‖Z‖ * ‖Φ (Matrix.single i j (1 : ℂ))‖ :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (norm_matSlice_le Z i j) (norm_nonneg _)
    _ = (∑ i : m, ∑ j : m, ‖Φ (Matrix.single i j (1 : ℂ))‖) * ‖Z‖ := by
        simp only [sum_mul]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

/-- The **completely bounded norm** `‖Φ‖_{cb} = sup_{k ≥ 1} ‖Φ^{(k)}‖` of a linear map between
finite-dimensional complex matrix C*-algebras. -/
noncomputable def cbNorm (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : ℝ :=
  ⨆ k : ℕ, ‖LinearMap.toContinuousLinearMap (matrixAmplify (k + 1) Φ)‖

private theorem bddAbove_cbNorm (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    BddAbove (Set.range fun k : ℕ =>
      ‖LinearMap.toContinuousLinearMap (matrixAmplify (k + 1) Φ)‖) := by
  refine ⟨∑ i : m, ∑ j : m, ‖Φ (Matrix.single i j (1 : ℂ))‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) fun Z => ?_
  exact norm_matrixAmplify_le_sum_basis (k + 1) Φ Z

theorem cbNorm_nonneg (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : 0 ≤ cbNorm Φ :=
  (norm_nonneg _).trans (le_ciSup (bddAbove_cbNorm Φ) 0)

theorem cbNorm_le (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (k : ℕ) (Z : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ),
      ‖matrixAmplify (k + 1) Φ Z‖ ≤ C * ‖Z‖) :
    cbNorm Φ ≤ C :=
  ciSup_le fun k => ContinuousLinearMap.opNorm_le_bound _ hC (h k)

/-- Every matrix amplification is bounded in operator norm by `cbNorm Φ`. -/
theorem norm_matrixAmplify_le_cbNorm (k : ℕ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Z : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ) :
    ‖matrixAmplify (k + 1) Φ Z‖ ≤ cbNorm Φ * ‖Z‖ := by
  have h1 := (LinearMap.toContinuousLinearMap (matrixAmplify (k + 1) Φ)).le_opNorm Z
  exact h1.trans (mul_le_mul_of_nonneg_right (le_ciSup (bddAbove_cbNorm Φ) k) (norm_nonneg Z))

/-- Operator norm is dominated by the completely bounded norm: `‖Φ‖ ≤ cbNorm Φ`. -/
theorem opNorm_le_cbNorm (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ‖LinearMap.toContinuousLinearMap Φ‖ ≤ cbNorm Φ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (cbNorm_nonneg Φ) fun X => ?_
  let Z : Matrix (Fin 1 × m) (Fin 1 × m) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ X
  have hZ : ‖Z‖ ≤ ‖X‖ := l2_opNorm_kronecker_one_left_le X
  have hamp : matrixAmplify 1 Φ Z = (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ Φ X := by
    ext ⟨p, i⟩ ⟨q, j⟩
    fin_cases p; fin_cases q
    have hblk : matBlock Z 0 0 = X := by ext a b; simp [matBlock, Z]
    simp [matrixAmplify, hblk]
  have hX_le : ‖Φ X‖ ≤ ‖(1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ Φ X‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let v' : EuclideanSpace ℂ (Fin 1 × n) := WithLp.toLp 2 fun q => v.ofLp q.2
    have hv' : ‖v'‖ = ‖v‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, v']
    have hmv : ‖(EuclideanSpace.equiv n ℂ).symm ((Φ X) *ᵥ v.ofLp)‖ =
        ‖(EuclideanSpace.equiv (Fin 1 × n) ℂ).symm
          (((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ Φ X) *ᵥ v'.ofLp)‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      refine sum_congr rfl fun i _ => ?_
      congr 2
      simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, v']
    change ‖(EuclideanSpace.equiv n ℂ).symm ((Φ X) *ᵥ v.ofLp)‖ ≤ _
    rw [hmv, ← hv']
    exact Matrix.l2_opNorm_mulVec _ v'
  calc ‖(LinearMap.toContinuousLinearMap Φ) X‖ = ‖Φ X‖ := rfl
    _ ≤ ‖matrixAmplify 1 Φ Z‖ := hamp ▸ hX_le
    _ ≤ cbNorm Φ * ‖Z‖ := norm_matrixAmplify_le_cbNorm 0 Φ Z
    _ ≤ cbNorm Φ * ‖X‖ := mul_le_mul_of_nonneg_left hZ (cbNorm_nonneg Φ)

/-! ### Kraus and completely positive operator-norm dominance -/

private theorem kronecker_sum_right {ι k l m n : Type*} (s : Finset ι)
    (A : Matrix k l ℂ) (B : ι → Matrix m n ℂ) :
    A ⊗ₖ (∑ t ∈ s, B t) = ∑ t ∈ s, A ⊗ₖ B t := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, mul_sum]

/-- Elementary / Kraus operator `X ↦ ∑ t, V t * X * (W t)ᴴ` on complex matrices. -/
def krausMap {ι : Type*} [Fintype ι] (V W : ι → Matrix n m ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ∑ t : ι, V t * X * (W t)ᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, sum_add_distrib]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul, smul_sum]

private theorem sum_norm_sq_kronecker_conjTranspose_mulVec_le {ι : Type*} [Fintype ι] (k : ℕ)
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (V : ι → Matrix n m ℂ) {x : EuclideanSpace ℂ (Fin k × n)} (hx : ‖x‖ = 1) :
    ∑ t : ι, ‖(EuclideanSpace.equiv (Fin k × m) ℂ).symm
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp)‖ ^ 2 ≤
      ‖∑ t : ι, V t * (V t)ᴴ‖ := by
  classical
  have heq : ((∑ t : ι, ‖(EuclideanSpace.equiv (Fin k × m) ℂ).symm
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ∑ t : ι, V t * (V t)ᴴ) x) := by
    rw [Complex.ofReal_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      Matrix.ofLp_toEuclideanCLM, kronecker_sum_right, Matrix.sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun t _ => ?_
    let w : EuclideanSpace ℂ (Fin k × m) :=
      (EuclideanSpace.equiv (Fin k × m) ℂ).symm
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp)
    have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = star w.ofLp ⬝ᵥ w.ofLp := by
      rw [EuclideanSpace.norm_sq_eq w, Complex.ofReal_sum, dotProduct]
      refine sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hw]
    change star (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp) ⬝ᵥ
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp) = _
    rw [star_mulVec, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hre := congrArg Complex.re heq
  rw [Complex.ofReal_re] at hre
  rw [hre]
  calc (inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ∑ t : ι, V t * (V t)ᴴ) x)).re
      ≤ ‖inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ∑ t : ι, V t * (V t)ᴴ) x)‖ :=
        Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ∑ t : ι, V t * (V t)ᴴ) x‖ :=
        norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ 1 * (‖(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ∑ t : ι, V t * (V t)ᴴ‖ * 1) := by
        refine mul_le_mul hx.le ?_ (norm_nonneg _) zero_le_one
        exact ((Matrix.toEuclideanCLM (𝕜 := ℂ) _).le_opNorm x).trans
          (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _))
    _ = ‖(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ∑ t : ι, V t * (V t)ᴴ‖ := by ring
    _ ≤ ‖∑ t : ι, V t * (V t)ᴴ‖ := l2_opNorm_kronecker_one_left_le _

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
private theorem matrixAmplify_krausMap_eq {ι : Type*} [Fintype ι] (k : ℕ)
    (V W : ι → Matrix n m ℂ) (Z : Matrix (Fin k × m) (Fin k × m) ℂ) :
    matrixAmplify k (krausMap V W) Z =
      ∑ t : ι, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V t) * Z *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (W t)ᴴ) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [matrixAmplify, krausMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, matBlock]
  refine sum_congr rfl fun t _ => ?_
  symm
  rw [Finset.sum_eq_single q
    (fun a _ haq => sum_eq_zero fun b _ => by simp [haq])
    (fun h => absurd (mem_univ q) h)]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single p
    (fun c _ hcp => sum_eq_zero fun d _ => by simp [Ne.symm hcp])
    (fun h => absurd (mem_univ p) h)]
  simp

/-- **Completely bounded operator-norm dominance for Kraus / elementary maps**:
for every `k`,
`‖matrixAmplify k (krausMap V W) Z‖ ≤ √‖∑ t, V t * (V t)ᴴ‖ * √‖∑ t, W t * (W t)ᴴ‖ * ‖Z‖`. -/
theorem norm_matrixAmplify_kraus_le {ι : Type*} [Fintype ι] (k : ℕ)
    (V W : ι → Matrix n m ℂ) (Z : Matrix (Fin k × m) (Fin k × m) ℂ) :
    ‖matrixAmplify k (krausMap V W) Z‖ ≤
      √‖∑ t : ι, V t * (V t)ᴴ‖ * √‖∑ t : ι, W t * (W t)ᴴ‖ * ‖Z‖ := by
  rw [matrixAmplify_krausMap_eq]
  set S : Matrix (Fin k × n) (Fin k × n) ℂ :=
    ∑ t : ι, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V t) * Z *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (W t)ᴴ)
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) S‖ ≤ _
  set C : ℝ := √‖∑ t : ι, V t * (V t)ᴴ‖ * √‖∑ t : ι, W t * (W t)ᴴ‖ * ‖Z‖
  have hC : 0 ≤ C := by positivity
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hC fun y x hy hx => ?_
  let vx (t : ι) : EuclideanSpace ℂ (Fin k × m) :=
    (EuclideanSpace.equiv (Fin k × m) ℂ).symm
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp)
  let wy (t : ι) : EuclideanSpace ℂ (Fin k × m) :=
    (EuclideanSpace.equiv (Fin k × m) ℂ).symm
      (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (W t)ᴴ) *ᵥ y.ofLp)
  have hxy : inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) S y) =
      ∑ t : ι, inner ℂ (vx t) (Matrix.toEuclideanCLM (𝕜 := ℂ) Z (wy t)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.ofLp_toEuclideanCLM]
    dsimp only [S]
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun t _ => ?_
    conv_rhs =>
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.ofLp_toEuclideanCLM]
    have hvx : (vx t).ofLp = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (V t)ᴴ) *ᵥ x.ofLp := rfl
    have hwy : (wy t).ofLp = ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (W t)ᴴ) *ᵥ y.ofLp := rfl
    rw [hvx, hwy, star_mulVec, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  have hsumV : ∑ t : ι, ‖vx t‖ ^ 2 ≤ ‖∑ t : ι, V t * (V t)ᴴ‖ :=
    sum_norm_sq_kronecker_conjTranspose_mulVec_le k V hx
  have hsumW : ∑ t : ι, ‖wy t‖ ^ 2 ≤ ‖∑ t : ι, W t * (W t)ᴴ‖ :=
    sum_norm_sq_kronecker_conjTranspose_mulVec_le k W hy
  have hre_sym : RCLike.re (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) S y) x) ≤
      ‖inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) S y)‖ := by
    rw [RCLike.re_to_complex, ← inner_conj_symm, Complex.conj_re]
    exact Complex.re_le_norm _
  refine hre_sym.trans ?_
  rw [hxy]
  calc ‖∑ t : ι, inner ℂ (vx t) (Matrix.toEuclideanCLM (𝕜 := ℂ) Z (wy t))‖
      ≤ ∑ t : ι, ‖inner ℂ (vx t) (Matrix.toEuclideanCLM (𝕜 := ℂ) Z (wy t))‖ := norm_sum_le _ _
    _ ≤ ∑ t : ι, ‖vx t‖ * (‖Z‖ * ‖wy t‖) := by
        refine sum_le_sum fun t _ => (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
        exact mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℂ) Z).le_opNorm (wy t))
          (norm_nonneg _)
    _ = ‖Z‖ * ∑ t : ι, ‖vx t‖ * ‖wy t‖ := by
        rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
    _ ≤ ‖Z‖ * (√(∑ t : ι, ‖vx t‖ ^ 2) * √(∑ t : ι, ‖wy t‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ _ _) (norm_nonneg Z)
    _ ≤ ‖Z‖ * (√‖∑ t : ι, V t * (V t)ᴴ‖ * √‖∑ t : ι, W t * (W t)ᴴ‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hsumV) (Real.sqrt_le_sqrt hsumW)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg Z)
    _ = C := by dsimp only [C]; ring

/-- Completely bounded norm bound for a Kraus / elementary operator:
`cbNorm (krausMap V W) ≤ √‖∑ t, V t * (V t)ᴴ‖ * √‖∑ t, W t * (W t)ᴴ‖`. -/
theorem cbNorm_kraus_le {ι : Type*} [Fintype ι] (V W : ι → Matrix n m ℂ) :
    cbNorm (krausMap V W) ≤ √‖∑ t : ι, V t * (V t)ᴴ‖ * √‖∑ t : ι, W t * (W t)ᴴ‖ :=
  cbNorm_le _ (by positivity) fun k Z => norm_matrixAmplify_kraus_le (k + 1) V W Z

/-- **Russo–Dye / Paulsen identity for completely positive Kraus maps**:
`cbNorm (krausMap V V) = ‖krausMap V V 1‖` (attained at the identity matrix). -/
theorem cbNorm_kraus_self_eq_norm_one [Nonempty m] {ι : Type*} [Fintype ι]
    (V : ι → Matrix n m ℂ) :
    cbNorm (krausMap V V) = ‖krausMap V V 1‖ := by
  have hone : krausMap V V 1 = ∑ t : ι, V t * (V t)ᴴ := by
    simp [krausMap]
  apply le_antisymm
  · refine (cbNorm_kraus_le V V).trans_eq ?_
    rw [Real.mul_self_sqrt (norm_nonneg _), hone]
  · have h1 : ‖krausMap V V 1‖ ≤ ‖LinearMap.toContinuousLinearMap (krausMap V V)‖ := by
      have h := (LinearMap.toContinuousLinearMap (krausMap V V)).le_opNorm (1 : Matrix m m ℂ)
      have hnorm1 : ‖(1 : Matrix m m ℂ)‖ = 1 := norm_one
      simpa [hnorm1] using h
    exact h1.trans (opNorm_le_cbNorm _)

end LinearCB

/-! ### Bilinear matrix amplifications and Christensen–Sinclair dominance -/

section BilinCB

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The `k`-th matrix-product amplification of a bilinear form
`B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ`:
`(bilinAmplify k B X Y) p q = ∑ r, B (matBlock X p r) (matBlock Y r q)`. -/
def bilinAmplify (k : ℕ) (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    (X : Matrix (Fin k × m) (Fin k × m) ℂ) (Y : Matrix (Fin k × n) (Fin k × n) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun p q => ∑ r : Fin k, B (matBlock X p r) (matBlock Y r q)

/-- Uniform-in-`k` operator-norm bound on `bilinAmplify k B`. -/
theorem norm_bilinAmplify_le_sum_basis (k : ℕ)
    (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    (X : Matrix (Fin k × m) (Fin k × m) ℂ) (Y : Matrix (Fin k × n) (Fin k × n) ℂ) :
    ‖bilinAmplify k B X Y‖ ≤
      (∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
        ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖) * ‖X‖ * ‖Y‖ := by
  have hexp : bilinAmplify k B X Y =
      ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
        B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ)) •
          (matSlice X i j * matSlice Y a b) := by
    ext p q
    simp only [bilinAmplify, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, matSlice]
    have hterm (r : Fin k) :
        B (matBlock X p r) (matBlock Y r q) =
          ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
            B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ)) *
              (X (p, i) (r, j) * Y (r, a) (q, b)) := by
      have hX := matrix_eq_sum_single (matBlock X p r)
      have hY := matrix_eq_sum_single (matBlock Y r q)
      rw [hX, map_sum, LinearMap.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [map_sum, LinearMap.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [hY, map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [matBlock, Matrix.of_apply]
      ring
    simp_rw [hterm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
  rw [hexp]
  calc ‖∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
          B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ)) •
            (matSlice X i j * matSlice Y a b)‖
      ≤ ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
          ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖ *
            ‖matSlice X i j * matSlice Y a b‖ := by
        refine (norm_sum_le _ _).trans <| sum_le_sum fun i _ => (norm_sum_le _ _).trans <|
          sum_le_sum fun j _ => (norm_sum_le _ _).trans <| sum_le_sum fun a _ =>
            (norm_sum_le _ _).trans <| sum_le_sum fun b _ => ?_
        rw [norm_smul]
    _ ≤ ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
          ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖ * (‖X‖ * ‖Y‖) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun a _ =>
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (norm_matSlice_le X i j) (norm_matSlice_le Y a b)
            (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
        simp only [sum_mul]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ =>
          sum_congr rfl fun b _ => by ring

/-- Completely bounded (Christensen–Sinclair) norm of a complex bilinear form on matrix algebras:
`sup_{k ≥ 1} sup_{‖X‖ ≤ 1, ‖Y‖ ≤ 1} ‖bilinAmplify k B X Y‖`. -/
noncomputable def bilinCBNorm (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) : ℝ :=
  ⨆ (k : ℕ), ⨆ (X : {X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖X‖ ≤ 1}),
    ⨆ (Y : {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1}),
      ‖bilinAmplify (k + 1) B X.1 Y.1‖

private theorem bddAbove_bilinCBNorm_y (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) (k : ℕ)
    (X : {X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖X‖ ≤ 1}) :
    BddAbove (Set.range fun Y : {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1} =>
      ‖bilinAmplify (k + 1) B X.1 Y.1‖) := by
  let C := ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
    ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C, ?_⟩
  rintro _ ⟨Y, rfl⟩
  exact (norm_bilinAmplify_le_sum_basis (k + 1) B X.1 Y.1).trans <| by
    calc C * ‖X.1‖ * ‖Y.1‖
        ≤ C * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left X.2 hC) Y.2
          (norm_nonneg _) (mul_nonneg hC zero_le_one)
      _ = C := by ring

private theorem bddAbove_bilinCBNorm_x (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) (k : ℕ) :
    BddAbove (Set.range fun X : {X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖X‖ ≤ 1} =>
      ⨆ Y : {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1},
        ‖bilinAmplify (k + 1) B X.1 Y.1‖) := by
  have : Nonempty {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  let C := ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
    ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C, ?_⟩
  rintro _ ⟨X, rfl⟩
  refine ciSup_le fun Y => (norm_bilinAmplify_le_sum_basis (k + 1) B X.1 Y.1).trans ?_
  calc C * ‖X.1‖ * ‖Y.1‖
      ≤ C * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left X.2 hC) Y.2
        (norm_nonneg _) (mul_nonneg hC zero_le_one)
    _ = C := by ring

private theorem bddAbove_bilinCBNorm_k (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) :
    BddAbove (Set.range fun k : ℕ =>
      ⨆ (X : {X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖X‖ ≤ 1}),
        ⨆ (Y : {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1}),
          ‖bilinAmplify (k + 1) B X.1 Y.1‖) := by
  let C := ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
    ‖B (Matrix.single i j (1 : ℂ)) (Matrix.single a b (1 : ℂ))‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  have : Nonempty {X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖X‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  have : Nonempty {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  refine ciSup_le fun X => ciSup_le fun Y =>
    (norm_bilinAmplify_le_sum_basis (k + 1) B X.1 Y.1).trans ?_
  calc C * ‖X.1‖ * ‖Y.1‖
      ≤ C * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left X.2 hC) Y.2
        (norm_nonneg _) (mul_nonneg hC zero_le_one)
    _ = C := by ring

theorem bilinCBNorm_le (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ (k : ℕ) (X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ)
        (Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ),
      ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖bilinAmplify (k + 1) B X Y‖ ≤ C) :
    bilinCBNorm B ≤ C := by
  refine ciSup_le fun k => ?_
  have : Nonempty {X : Matrix (Fin (k + 1) × m) (Fin (k + 1) × m) ℂ // ‖X‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  have : Nonempty {Y : Matrix (Fin (k + 1) × n) (Fin (k + 1) × n) ℂ // ‖Y‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  exact ciSup_le fun X => ciSup_le fun Y => h k X.1 Y.1 X.2 Y.2

/-- The bilinear operator norm is dominated by the bilinear completely bounded norm:
`bilinOpNorm B ≤ bilinCBNorm B`. -/
theorem bilinOpNorm_le_bilinCBNorm (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) :
    bilinOpNorm B ≤ bilinCBNorm B := by
  refine bilinOpNorm_le B fun X Y hX hY => ?_
  let X' : Matrix (Fin 1 × m) (Fin 1 × m) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ X
  let Y' : Matrix (Fin 1 × n) (Fin 1 × n) ℂ := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ Y
  have hX' : ‖X'‖ ≤ 1 := (l2_opNorm_kronecker_one_left_le X).trans hX
  have hY' : ‖Y'‖ ≤ 1 := (l2_opNorm_kronecker_one_left_le Y).trans hY
  have hamp : bilinAmplify 1 B X' Y' = Matrix.diagonal (fun _ : Fin 1 => B X Y) := by
    ext p q
    fin_cases p; fin_cases q
    have hbx : matBlock X' 0 0 = X := by ext a b; simp [matBlock, X']
    have hby : matBlock Y' 0 0 = Y := by ext a b; simp [matBlock, Y']
    simp [bilinAmplify, hbx, hby]
  have hnorm_eq : ‖bilinAmplify 1 B X' Y'‖ = ‖B X Y‖ := by
    rw [hamp, Matrix.l2_opNorm_diagonal]
    simp [Pi.norm_def]
  rw [← hnorm_eq]
  exact ((le_ciSup (bddAbove_bilinCBNorm_y B 0 ⟨X', hX'⟩) ⟨Y', hY'⟩).trans
    (le_ciSup (bddAbove_bilinCBNorm_x B 0) ⟨X', hX'⟩)).trans
    (le_ciSup (bddAbove_bilinCBNorm_k B) 0)

/-- Sandwiched bilinear form `B(X, Y) = star ξ ⬝ᵥ ((X * M * Y) *ᵥ η)` on matrix algebras. -/
def sandwichedBilin (ξ : m → ℂ) (M : Matrix m n ℂ) (η : n → ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y => star ξ ⬝ᵥ ((X * M * Y) *ᵥ η)
      map_add' := fun Y₁ Y₂ => by simp [Matrix.mul_add, Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c Y => by simp [Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul] }
  map_add' X₁ X₂ := by
    ext Y
    simp [Matrix.add_mul, Matrix.add_mulVec, dotProduct_add]
  map_smul' c X := by
    ext Y
    simp [Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul]

/-- **Christensen–Sinclair operator-norm dominance for sandwiched bilinear forms**:
for every `k`,
`‖bilinAmplify k (sandwichedBilin ξ M η) X Y‖ ≤ ‖ξ‖₂ * ‖M‖ * ‖η‖₂ * ‖X‖ * ‖Y‖`. -/
theorem norm_bilinAmplify_sandwiched_le (k : ℕ) (ξ : m → ℂ) (M : Matrix m n ℂ) (η : n → ℂ)
    (X : Matrix (Fin k × m) (Fin k × m) ℂ) (Y : Matrix (Fin k × n) (Fin k × n) ℂ) :
    ‖bilinAmplify k (sandwichedBilin ξ M η) X Y‖ ≤
      ‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖M‖ *
        ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ * ‖X‖ * ‖Y‖ := by
  let Lξ : Matrix (Fin k) (Fin k × m) ℂ :=
    Matrix.of fun p qj => if p = qj.1 then star (ξ qj.2) else 0
  let Rη : Matrix (Fin k × n) (Fin k) ℂ :=
    Matrix.of fun pi q => if pi.1 = q then η pi.2 else 0
  have hfac : bilinAmplify k (sandwichedBilin ξ M η) X Y =
      Lξ * X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) * Y * Rη := by
    have hLX (p r : Fin k) (j : m) :
        (Lξ * X) p (r, j) = ∑ i : m, star (ξ i) * X (p, i) (r, j) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Lξ, Matrix.of_apply]
      rw [Finset.sum_eq_single p (fun e _ hep => sum_eq_zero fun i _ => by simp [Ne.symm hep])
        (fun h => absurd (mem_univ p) h)]
      simp
    have hYR (r : Fin k) (l : n) (q : Fin k) :
        (Y * Rη) (r, l) q = ∑ t : n, Y (r, l) (q, t) * η t := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Rη, Matrix.of_apply]
      rw [Finset.sum_eq_single q (fun g _ hgq => sum_eq_zero fun t _ => by simp [hgq])
        (fun h => absurd (mem_univ q) h)]
      simp
    have hMYR (r : Fin k) (j : m) (q : Fin k) :
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) * (Y * Rη)) (r, j) q =
          ∑ l : n, M j l * (Y * Rη) (r, l) q := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single r (fun a _ har => sum_eq_zero fun l _ => by simp [Ne.symm har])
        (fun h => absurd (mem_univ r) h)]
      simp
    have hassoc : Lξ * X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) * Y * Rη =
        (Lξ * X) * (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) * (Y * Rη)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    ext p q
    simp only [bilinAmplify, sandwichedBilin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.mul_apply, Fintype.sum_prod_type, hLX, hMYR, hYR, dotProduct, mulVec, Pi.star_apply,
      matBlock]
    refine sum_congr rfl fun r _ => ?_
    have hL : (∑ i : m, star (ξ i) *
        ∑ t : n, (∑ l : n, (∑ j : m, X (p, i) (r, j) * M j l) * Y (r, l) (q, t)) * η t) =
        ∑ j : m, (∑ i : m, star (ξ i) * X (p, i) (r, j)) *
          ∑ l : n, M j l * ∑ t : n, Y (r, l) (q, t) * η t := by
      calc (∑ i : m, star (ξ i) *
              ∑ t : n, (∑ l : n, (∑ j : m, X (p, i) (r, j) * M j l) * Y (r, l) (q, t)) * η t)
          = ∑ i : m, ∑ t : n, ∑ l : n, ∑ j : m,
              star (ξ i) * X (p, i) (r, j) * M j l * Y (r, l) (q, t) * η t := by
            refine sum_congr rfl fun i _ => ?_
            simp_rw [sum_mul, mul_sum]
            exact sum_congr rfl fun t _ => sum_congr rfl fun l _ =>
              sum_congr rfl fun j _ => by ring
        _ = ∑ j : m, ∑ i : m, ∑ l : n, ∑ t : n,
              star (ξ i) * X (p, i) (r, j) * M j l * Y (r, l) (q, t) * η t := by
            trans ∑ i : m, ∑ j : m, ∑ l : n, ∑ t : n,
                star (ξ i) * X (p, i) (r, j) * M j l * Y (r, l) (q, t) * η t
            · refine sum_congr rfl fun i _ => ?_
              rw [sum_comm]
              trans ∑ l : n, ∑ j : m, ∑ t : n,
                  star (ξ i) * X (p, i) (r, j) * M j l * Y (r, l) (q, t) * η t
              · refine sum_congr rfl fun l _ => sum_comm
              · exact sum_comm
            · exact sum_comm
        _ = ∑ j : m, (∑ i : m, star (ξ i) * X (p, i) (r, j)) *
              ∑ l : n, M j l * ∑ t : n, Y (r, l) (q, t) * η t := by
            refine sum_congr rfl fun j _ => ?_
            simp_rw [sum_mul, mul_sum]
            exact sum_congr rfl fun i _ => sum_congr rfl fun l _ =>
              sum_congr rfl fun t _ => by ring
    exact hL
  have hnorm_Lξ : ‖Lξ‖ ≤ ‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,
      EuclideanSpace.norm_sq_eq
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Lξ x),
      EuclideanSpace.norm_sq_eq x, Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun p _ => ?_
    change ‖(Lξ *ᵥ x.ofLp) p‖ ^ 2 ≤ _
    have hp : (Lξ *ᵥ x.ofLp) p =
        inner ℂ (WithLp.toLp 2 ξ : EuclideanSpace ℂ m) (WithLp.toLp 2 fun j => x.ofLp (p, j)) := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, Lξ, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, starRingEnd_apply]
      rw [Finset.sum_eq_single p (fun q _ hqp => sum_eq_zero fun j _ => by simp [Ne.symm hqp])
        (fun h => absurd (mem_univ p) h)]
      simp [mul_comm]
    rw [hp]
    have hcs := norm_inner_le_norm (𝕜 := ℂ)
      (WithLp.toLp 2 ξ : EuclideanSpace ℂ m) (WithLp.toLp 2 fun j => x.ofLp (p, j))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq (WithLp.toLp 2 fun j => x.ofLp (p, j))] at hsq
    exact hsq
  have hnorm_Rη : ‖Rη‖ ≤ ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,
      EuclideanSpace.norm_sq_eq
        ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) Rη x),
      EuclideanSpace.norm_sq_eq (WithLp.toLp 2 η : EuclideanSpace ℂ n),
      EuclideanSpace.norm_sq_eq x, Fintype.sum_prod_type, mul_sum]
    refine le_of_eq ?_
    refine sum_congr rfl fun p _ => ?_
    change (∑ j : n, ‖(Rη *ᵥ x.ofLp) (p, j)‖ ^ 2) = (∑ j : n, ‖η j‖ ^ 2) * ‖x.ofLp p‖ ^ 2
    have hmv (j : n) : (Rη *ᵥ x.ofLp) (p, j) = η j * x.ofLp p := by
      simp only [mulVec, dotProduct, Rη, Matrix.of_apply]
      rw [Finset.sum_eq_single p (fun q _ hqp => by simp [Ne.symm hqp])
        (fun h => absurd (mem_univ p) h)]
      simp
    simp_rw [hmv, norm_mul, mul_pow, ← sum_mul]
  rw [hfac]
  calc ‖Lξ * X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) * Y * Rη‖
      ≤ ‖Lξ * X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M) * Y‖ * ‖Rη‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Lξ * X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M)‖ * ‖Y‖) * ‖Rη‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((‖Lξ * X‖ * ‖(1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ M‖) * ‖Y‖) * ‖Rη‖ := by
        gcongr; exact Matrix.l2_opNorm_mul _ _
    _ ≤ (((‖Lξ‖ * ‖X‖) * ‖M‖) * ‖Y‖) * ‖Rη‖ := by
        gcongr
        · exact Matrix.l2_opNorm_mul _ _
        · exact l2_opNorm_kronecker_one_left_le M
    _ ≤ (((‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖X‖) * ‖M‖) * ‖Y‖) *
          ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ := by gcongr
    _ = ‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖M‖ *
          ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ * ‖X‖ * ‖Y‖ := by ring

/-- Completely bounded norm bound for a sandwiched bilinear form:
`bilinCBNorm (sandwichedBilin ξ M η) ≤ ‖ξ‖₂ * ‖M‖ * ‖η‖₂`. -/
theorem bilinCBNorm_sandwiched_le (ξ : m → ℂ) (M : Matrix m n ℂ) (η : n → ℂ) :
    bilinCBNorm (sandwichedBilin ξ M η) ≤
      ‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖M‖ *
        ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ := by
  refine bilinCBNorm_le _ fun k X Y hX hY => ?_
  calc ‖bilinAmplify (k + 1) (sandwichedBilin ξ M η) X Y‖
      ≤ ‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖M‖ *
          ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ * ‖X‖ * ‖Y‖ :=
        norm_bilinAmplify_sandwiched_le (k + 1) ξ M η X Y
    _ ≤ ‖(WithLp.toLp 2 ξ : EuclideanSpace ℂ m)‖ * ‖M‖ *
          ‖(WithLp.toLp 2 η : EuclideanSpace ℂ n)‖ * 1 * 1 := by gcongr
    _ = _ := by ring

end BilinCB

/-! ### Concrete non-vacuity witnesses on `2 × 2` complex matrices -/

section ConcreteWitness

/-- The trace bilinear form `B(X, Y) = (X * Y).trace` on `2 × 2` complex matrices. -/
def traceBilin : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y => (X * Y).trace
      map_add' := fun Y₁ Y₂ => by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c Y => by simp [Matrix.trace_smul] }
  map_add' X₁ X₂ := by ext Y; simp [Matrix.add_mul, Matrix.trace_add]
  map_smul' c X := by ext Y; simp [Matrix.trace_smul]

/-- Explicit operator norm of `traceBilin`: `bilinOpNorm traceBilin = 2`, witnessing non-vacuity
of `noncommutative_grothendieck` and `bilinOpNorm_le_bilinCBNorm`. -/
theorem bilinOpNorm_traceBilin : bilinOpNorm traceBilin = 2 := by
  apply le_antisymm
  · refine bilinOpNorm_le traceBilin fun X Y hX hY => ?_
    have htr : traceBilin X Y = ∑ i : Bool, inner ℂ
        (WithLp.toLp 2 fun j : Bool => star (X i j))
        (WithLp.toLp 2 fun j : Bool => Y j i) := by
      simp only [traceBilin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_star]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
    rw [htr]
    have hrow (i : Bool) :
        ‖(WithLp.toLp 2 fun j : Bool => star (X i j) : EuclideanSpace ℂ Bool)‖ ≤ 1 := by
      have h := Matrix.l2_opNorm_mulVec Xᴴ (EuclideanSpace.single i (1 : ℂ))
      have heq :
          ‖(EuclideanSpace.equiv Bool ℂ).symm (Xᴴ *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp)‖ =
          ‖(WithLp.toLp 2 fun j : Bool => star (X i j) : EuclideanSpace ℂ Bool)‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun j _ => ?_
        congr 2
        simp [Matrix.conjTranspose_apply]
      rw [heq, Matrix.l2_opNorm_conjTranspose, PiLp.norm_single, norm_one, mul_one] at h
      exact h.trans hX
    have hcol (i : Bool) :
        ‖(WithLp.toLp 2 fun j : Bool => Y j i : EuclideanSpace ℂ Bool)‖ ≤ 1 := by
      have h := Matrix.l2_opNorm_mulVec Y (EuclideanSpace.single i (1 : ℂ))
      have heq :
          ‖(EuclideanSpace.equiv Bool ℂ).symm (Y *ᵥ (EuclideanSpace.single i (1 : ℂ)).ofLp)‖ =
          ‖(WithLp.toLp 2 fun j : Bool => Y j i : EuclideanSpace ℂ Bool)‖ := by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine sum_congr rfl fun j _ => ?_
        congr 2
        simp
      rw [heq, PiLp.norm_single, norm_one, mul_one] at h
      exact h.trans hY
    calc ‖∑ i : Bool, inner ℂ
            (WithLp.toLp 2 fun j : Bool => star (X i j))
            (WithLp.toLp 2 fun j : Bool => Y j i)‖
        ≤ ∑ i : Bool, ‖inner ℂ
            (WithLp.toLp 2 fun j : Bool => star (X i j))
            (WithLp.toLp 2 fun j : Bool => Y j i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Bool, (1 : ℝ) := sum_le_sum fun i _ =>
          (norm_inner_le_norm (𝕜 := ℂ) _ _).trans <| by
            calc _ ≤ 1 * 1 := mul_le_mul (hrow i) (hcol i) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = 2 := by simp
  · have h := norm_bilin_le_bilinOpNorm_of_norm_le_one traceBilin
      (X := (1 : Matrix Bool Bool ℂ)) (Y := (1 : Matrix Bool Bool ℂ))
      (by simp) (by simp)
    have h1 : ‖traceBilin 1 1‖ = 2 := by
      simp [traceBilin]
    linarith

/-- Concrete non-vacuity witness for the completely positive Russo–Dye identity:
the identity Kraus map on `Matrix Bool Bool ℂ` has `cbNorm = 1`. -/
theorem cbNorm_id_kraus_bool :
    cbNorm (krausMap (fun _ : Fin 1 => (1 : Matrix Bool Bool ℂ))
      (fun _ : Fin 1 => (1 : Matrix Bool Bool ℂ))) = 1 := by
  rw [cbNorm_kraus_self_eq_norm_one]
  simp [krausMap]

end ConcreteWitness

end Cslib.Analysis.Grothendieck
