/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Foundations for Finite-Precision Central-Cut Ellipsoid LP Feasibility

This module establishes the finite-precision perturbation, Loewner-order, determinant-shrink, and
perturbed-polytope geometric invariants used by `EllipsoidLP` to decide rational linear-programming
feasibility (`Cslib.Complexity.LPFeasibility`) in deterministic polynomial time.

## Main results

* `posDef_inv_le_inv_of_le`: Loewner order reversal for positive definite
  inverses (`A ≤ B → B⁻¹ ≤ A⁻¹`).
* `det_le_of_posDef_le`: determinant monotonicity under quadratic form
  domination (`A ≤ λ B → det A ≤ λ^n det B`).
* `centralCutShape_lower_bound` and
  `centralCutShape_upper_bound`: uniform eigenvalue-band bounds
  `(μ / 4) I ≤ centralCutShape A a ≤ (4 / 3) U I` for all `n ≥ 1`.
* `ellipsoid_inter_halfspace_subset_perturbed` and
  `det_perturbed_centralCut_lt`: finite-precision central-cut containment
  and volume contraction.
* `perturbedPolytope_empty_of_notMem` and
  `exists_ball_subset_perturbedPolytope_of_mem`: exact reduction of
  `LPFeasibility` to finding a point in a bounded `ε`-perturbed polytope `P_ε`.-/

public section

namespace CslibFrontier.Computability.Complexity.Problems.LinearProgramming

open Matrix MeasureTheory Cslib.Complexity
open scoped MatrixOrder Nat InnerProductSpace

section LoewnerOrder

variable {ι : Type*} [Fintype ι]

private theorem posDef_dotProduct_mulVec_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx :
      0 < x ⬝ᵥ (A *ᵥ x)).le

/-- Quadratic-form symmetry helper: `v ⬝ᵥ A *ᵥ w = w ⬝ᵥ A *ᵥ v` for symmetric real `A`. -/
private theorem dotProduct_mulVec_symm {A : Matrix ι ι ℝ} (hAT : Aᵀ = A) (v w : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hAT, dotProduct_comm]

/-- A real symmetric matrix satisfying `μ (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x` with `μ > 0` is positive
definite. -/
theorem posDef_of_lower_bound {A : Matrix ι ι ℝ} (hAT : Aᵀ = A) {μ : ℝ} (hμ : 0 < μ)
    (hlo : ∀ x : ι → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hAT], ?_⟩
  intro x hx
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have hpos : 0 < x i * x i := mul_self_pos.mpr hi
    have hge : x i * x i ≤ ∑ j : ι, x j * x j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hpos hge
  simpa only [star_trivial] using lt_of_lt_of_le (mul_pos hμ hxx) (hlo x)

/-- **Loewner order reversal for inverses**: if `A` and `B` are real positive definite matrices
with `xᵀ A x ≤ xᵀ B x` for all `x`, then `uᵀ B⁻¹ u ≤ uᵀ A⁻¹ u` for all `u`. -/
theorem posDef_inv_le_inv_of_le [DecidableEq ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (hle : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) (u : ι → ℝ) :
    u ⬝ᵥ (B⁻¹ *ᵥ u) ≤ u ⬝ᵥ (A⁻¹ *ᵥ u) := by
  let v : ι → ℝ := B⁻¹ *ᵥ u
  let w : ι → ℝ := A⁻¹ *ᵥ u
  have hAw : A *ᵥ w = u := by
    dsimp only [w]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hBv : B *ᵥ v = u := by
    dsimp only [v]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
  have hAT : Aᵀ = A := hA.isHermitian.isSymm.eq
  have hnn : 0 ≤ (w - v) ⬝ᵥ (A *ᵥ (w - v)) := posDef_dotProduct_mulVec_nonneg hA (w - v)
  have hexp : (w - v) ⬝ᵥ (A *ᵥ (w - v)) =
      w ⬝ᵥ (A *ᵥ w) - 2 * (v ⬝ᵥ (A *ᵥ w)) + v ⬝ᵥ (A *ᵥ v) := by
    have hsym : w ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ w) := dotProduct_mulVec_symm hAT w v
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hsym]
    ring
  have hvAB : v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := hle v
  have hwu : w ⬝ᵥ u = u ⬝ᵥ (A⁻¹ *ᵥ u) := dotProduct_comm _ _
  have hvu : v ⬝ᵥ u = u ⬝ᵥ (B⁻¹ *ᵥ u) := dotProduct_comm _ _
  rw [hexp, hAw, hwu, hvu] at hnn
  rw [hBv, hvu] at hvAB
  linarith

/-- Entrywise perturbation bound on quadratic forms: if `|E i j| ≤ δ` for all `i, j`, then
`|x ⬝ᵥ (E *ᵥ x)| ≤ (card ι) * δ * (x ⬝ᵥ x)`. -/
theorem abs_dotProduct_mulVec_le_card_mul {E : Matrix ι ι ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∀ i j, |E i j| ≤ δ) (x : ι → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (Fintype.card ι : ℝ) * δ * (x ⬝ᵥ x) := by
  have hcs : (∑ i : ι, |x i|) ^ 2 ≤ (Fintype.card ι : ℝ) * (x ⬝ᵥ x) := by
    have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, (|x i| - |x j|) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i : ι, ∑ j : ι, (|x i| - |x j|) ^ 2 =
        2 * (Fintype.card ι : ℝ) * (x ⬝ᵥ x) - 2 * (∑ i : ι, |x i|) ^ 2 := by
      have hsq : ∀ i j : ι, (|x i| - |x j|) ^ 2 = x i * x i - 2 * (|x i| * |x j|) + x j * x j := by
        intro i j; nlinarith [sq_abs (x i), sq_abs (x j)]
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      simp only [dotProduct, sq]
      ring
    linarith
  have hsum : |x ⬝ᵥ (E *ᵥ x)| ≤ δ * (∑ i : ι, |x i|) ^ 2 := by
    calc |x ⬝ᵥ (E *ᵥ x)|
        = |∑ i : ι, ∑ j : ι, x i * (E i j * x j)| := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ i : ι, |∑ j : ι, x i * (E i j * x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |x i * (E i j * x j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, δ * (|x i| * |x j|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |E i j| * |x j| ≤ δ * |x j| :=
            mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
          have h2 : |x i| * (|E i j| * |x j|) ≤ |x i| * (δ * |x j|) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          linarith
      _ = δ * (∑ i : ι, |x i|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          simp only [Finset.mul_sum]
  calc |x ⬝ᵥ (E *ᵥ x)| ≤ δ * (∑ i : ι, |x i|) ^ 2 := hsum
    _ ≤ δ * ((Fintype.card ι : ℝ) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hcs hδ
    _ = (Fintype.card ι : ℝ) * δ * (x ⬝ᵥ x) := by ring

/-- **Determinant monotonicity under quadratic-form domination**: if `A` and `B` are positive
definite, and `xᵀ A x ≤ c · xᵀ B x` for all `x`, then `det A ≤ c ^ (card ι) * det B`. -/
theorem det_le_of_posDef_le [DecidableEq ι] {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ} (hle : ∀ x : ι → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ (B *ᵥ x))) :
    A.det ≤ c ^ Fintype.card ι * B.det := by
  set R : Matrix ι ι ℝ := CFC.sqrt B
  have hRn : 0 ≤ R := CFC.sqrt_nonneg B
  have hRpsd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hRn
  have hRR : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hRdet : R.det = √B.det := by
    rw [← Real.sqrt_sq hRpsd.det_nonneg, sq, ← Matrix.det_mul, hRR]
  have hRdet_pos : 0 < R.det := by rw [hRdet]; exact Real.sqrt_pos.mpr hB.det_pos
  have hRunit : IsUnit R :=
    (Matrix.isUnit_iff_isUnit_det R).mpr (isUnit_iff_ne_zero.mpr hRdet_pos.ne')
  have hRpd : R.PosDef := hRpsd.posDef_iff_isUnit.mpr hRunit
  set S : Matrix ι ι ℝ := R⁻¹
  have hSpd : S.PosDef := hRpd.inv
  have hST : Sᵀ = S := hSpd.isHermitian.isSymm.eq
  have hSR : S * R = 1 := nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hRunit)
  have hRS : R * S = 1 := mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hRunit)
  have hSBS : S * B * S = 1 := by
    calc S * B * S = S * (R * R) * S := by rw [hRR]
      _ = (S * R) * (R * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSR, hRS, Matrix.one_mul]
  set M : Matrix ι ι ℝ := S * A * S
  have hMpd : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [M, Matrix.transpose_mul, hST, hA.isHermitian.isSymm.eq, Matrix.mul_assoc]
    · intro x hx
      have hSx_ne : S *ᵥ x ≠ 0 := by
        intro h0
        have h1 : R *ᵥ (S *ᵥ x) = 0 := by rw [h0, mulVec_zero]
        rw [mulVec_mulVec, hRS, one_mulVec] at h1
        exact hx h1
      have hpos : 0 < (S *ᵥ x) ⬝ᵥ (A *ᵥ (S *ᵥ x)) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hSx_ne
      have heq : x ⬝ᵥ (M *ᵥ x) = (S *ᵥ x) ⬝ᵥ (A *ᵥ (S *ᵥ x)) := by
        dsimp only [M]
        rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hST,
          dotProduct_comm, ← mulVec_mulVec, dotProduct_comm]
      simpa only [star_trivial, heq] using hpos
  have heig_le : ∀ i : ι, hMpd.isHermitian.eigenvalues i ≤ c := fun i => by
    let u : ι → ℝ := ⇑(hMpd.isHermitian.eigenvectorBasis i)
    have hu_norm : u ⬝ᵥ u = 1 := by
      have h1 := hMpd.isHermitian.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hMpd.isHermitian.eigenvectorBasis i‖ ^ 2 = u ⬝ᵥ u := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [u, Real.norm_eq_abs, sq_abs]
        simp only [dotProduct, sq]
      nlinarith
    have heig : hMpd.isHermitian.eigenvalues i = u ⬝ᵥ (M *ᵥ u) := by
      simpa only [RCLike.re_to_real, star_trivial, u] using hMpd.isHermitian.eigenvalues_eq i
    have hM_quad : u ⬝ᵥ (M *ᵥ u) = (S *ᵥ u) ⬝ᵥ (A *ᵥ (S *ᵥ u)) := by
      dsimp only [M]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hST,
        dotProduct_comm, ← mulVec_mulVec, dotProduct_comm]
    have hB_quad : (S *ᵥ u) ⬝ᵥ (B *ᵥ (S *ᵥ u)) = u ⬝ᵥ u := by
      calc (S *ᵥ u) ⬝ᵥ (B *ᵥ (S *ᵥ u))
          = u ⬝ᵥ (S *ᵥ (B *ᵥ (S *ᵥ u))) := by
            rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hST, dotProduct_comm]
        _ = u ⬝ᵥ ((S * B * S) *ᵥ u) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = u ⬝ᵥ u := by rw [hSBS, one_mulVec]
    rw [heig, hM_quad]
    calc (S *ᵥ u) ⬝ᵥ (A *ᵥ (S *ᵥ u))
        ≤ c * ((S *ᵥ u) ⬝ᵥ (B *ᵥ (S *ᵥ u))) := hle (S *ᵥ u)
      _ = c := by rw [hB_quad, hu_norm, mul_one]
  have hMdet_le : M.det ≤ c ^ Fintype.card ι := by
    rw [hMpd.isHermitian.det_eq_prod_eigenvalues]
    calc ∏ i : ι, (hMpd.isHermitian.eigenvalues i : ℝ)
        ≤ ∏ _i : ι, c := Finset.prod_le_prod₀ (fun i _ => (hMpd.eigenvalues_pos i).le)
            (fun i _ => heig_le i)
      _ = c ^ Fintype.card ι := by simp
  have hSdet : S.det = (√B.det)⁻¹ := by
    dsimp only [S]
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hRdet]
  have hMdet_eq : M.det * B.det = A.det := by
    have hBpos : 0 < B.det := hB.det_pos
    have hsq : √B.det * √B.det = B.det := Real.mul_self_sqrt hBpos.le
    have hsqrt_ne : √B.det ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, hSdet]
    field_simp
    rw [sq, hsq]
    ring
  rw [← hMdet_eq]
  exact mul_le_mul_of_nonneg_right hMdet_le hB.det_pos.le

end LoewnerOrder

section CentralCutBounds

variable {ι : Type*} [Fintype ι]

/-- **Lower eigenvalue bound for `centralCutShape`**: for every `n ≥ 1`, if `μ • 1 ≤ A`, then
`(μ / 4) • 1 ≤ centralCutShape A a`. -/
theorem centralCutShape_lower_bound {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ} (ha : a ≠ 0)
    {μ : ℝ} (hμ : 0 < μ) (hlo : ∀ x : ι → ℝ, μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) (x : ι → ℝ) :
    (μ / 4) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (centralCutShape A a *ᵥ x) := by
  classical
  have hn_pos : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun _ => ha (Subsingleton.elim _ _))
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hn_pos
  set n : ℝ := (Fintype.card ι : ℝ)
  have hAinv_le : ∀ u : ι → ℝ, u ⬝ᵥ (A⁻¹ *ᵥ u) ≤ μ⁻¹ * (u ⬝ᵥ u) := fun u => by
    have hμI : (μ • (1 : Matrix ι ι ℝ)).PosDef := by
      refine posDef_of_lower_bound (by simp) hμ fun v => ?_
      simp [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have hinv := posDef_inv_le_inv_of_le hμI hA (fun v => by
      simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hlo v) u
    have hμI_inv : (μ • (1 : Matrix ι ι ℝ))⁻¹ = μ⁻¹ • (1 : Matrix ι ι ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hμ.ne', one_smul]
    rw [hμI_inv] at hinv
    simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hinv
  -- Upper bound on `(centralCutShape A a)⁻¹`: `≤ (4 / μ) • 1`.
  have hcut_inv_le : ∀ u : ι → ℝ, u ⬝ᵥ ((centralCutShape A a)⁻¹ *ᵥ u) ≤ (4 / μ) * (u ⬝ᵥ u) := by
    intro u
    rw [inv_centralCutShape hA ha]
    have hs : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa only [star_trivial] using hA.dotProduct_mulVec_pos ha
    -- Cauchy–Schwarz for `A`: `(a ⬝ᵥ u)² ≤ (a ⬝ᵥ A *ᵥ a) * (u ⬝ᵥ A⁻¹ *ᵥ u)`.
    have hcs : (a ⬝ᵥ u) ^ 2 ≤ (a ⬝ᵥ (A *ᵥ a)) * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
      have h1 := hA.star_dotProduct_mulVec_mul_le a (A⁻¹ *ᵥ u)
      have hAAinv : A *ᵥ (A⁻¹ *ᵥ u) = u := by
        rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
      have h2 : (A⁻¹ *ᵥ u) ⬝ᵥ u = u ⬝ᵥ (A⁻¹ *ᵥ u) := dotProduct_comm _ _
      simpa only [star_trivial, hAAinv, h2, ← sq] using h1
    have hW : u ⬝ᵥ (vecMulVec a a *ᵥ u) = (a ⬝ᵥ u) ^ 2 := by
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm u a, sq]
    have hquot : (a ⬝ᵥ u) ^ 2 / (a ⬝ᵥ (A *ᵥ a)) ≤ u ⬝ᵥ (A⁻¹ *ᵥ u) :=
      (div_le_iff₀ hs).2 (by linarith)
    have hcoef_nn : 0 ≤ 2 * (n + 1) / n ^ 2 := by positivity
    have hquad_nn : 0 ≤ u ⬝ᵥ (A⁻¹ *ᵥ u) := posDef_dotProduct_mulVec_nonneg hA.inv u
    have hsum_le : ((n ^ 2 - 1) / n ^ 2 + 2 * (n + 1) / n ^ 2) ≤ 4 := by
      have hn2 : 0 < n ^ 2 := by positivity
      rw [← add_div, div_le_iff₀ hn2]
      nlinarith
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hW]
    have hterm2 : 2 * (n + 1) / (n ^ 2 * (a ⬝ᵥ (A *ᵥ a))) * (a ⬝ᵥ u) ^ 2 =
        (2 * (n + 1) / n ^ 2) * ((a ⬝ᵥ u) ^ 2 / (a ⬝ᵥ (A *ᵥ a))) := by
      field_simp
    rw [hterm2]
    calc (n ^ 2 - 1) / n ^ 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) +
            2 * (n + 1) / n ^ 2 * ((a ⬝ᵥ u) ^ 2 / (a ⬝ᵥ (A *ᵥ a)))
        ≤ (n ^ 2 - 1) / n ^ 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) +
            2 * (n + 1) / n ^ 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by
          linarith [mul_le_mul_of_nonneg_left hquot hcoef_nn]
      _ = ((n ^ 2 - 1) / n ^ 2 + 2 * (n + 1) / n ^ 2) * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := by ring
      _ ≤ 4 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) := mul_le_mul_of_nonneg_right hsum_le hquad_nn
      _ ≤ 4 * (μ⁻¹ * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left (hAinv_le u) (by norm_num)
      _ = (4 / μ) * (u ⬝ᵥ u) := by ring
  -- Invert `(centralCutShape A a)⁻¹ ≤ (4 / μ) • 1` to obtain `(μ / 4) • 1 ≤ centralCutShape A a`.
  have hcut_pd : (centralCutShape A a).PosDef := hA.centralCutShape ha
  have h4μ_pos : 0 < 4 / μ := by positivity
  have h4μI : ((4 / μ) • (1 : Matrix ι ι ℝ)).PosDef := by
    refine posDef_of_lower_bound (by simp) h4μ_pos fun v => ?_
    simp [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hinv2 := posDef_inv_le_inv_of_le hcut_pd.inv h4μI (fun u => by
    simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hcut_inv_le u) x
  have h4μ_inv : ((4 / μ) • (1 : Matrix ι ι ℝ))⁻¹ = (μ / 4) • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    have hmul : (4 / μ) * (μ / 4) = 1 := by field_simp
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hmul, one_smul]
  have hinv_inv : (centralCutShape A a)⁻¹⁻¹ = centralCutShape A a := by
    refine Matrix.inv_eq_left_inv ?_
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hcut_pd.isUnit)
  rw [h4μ_inv, hinv_inv] at hinv2
  simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hinv2

/-- **Upper eigenvalue bound for `centralCutShape`**: for every `n ≥ 1`,
`centralCutShape A a ≤ (4 / 3) • A`. -/
theorem centralCutShape_upper_bound {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ} (ha : a ≠ 0)
    (x : ι → ℝ) :
    x ⬝ᵥ (centralCutShape A a *ᵥ x) ≤ (4 / 3) * (x ⬝ᵥ (A *ᵥ x)) := by
  have hn_pos : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun _ => ha (Subsingleton.elim _ _))
  have hAx_nn : 0 ≤ x ⬝ᵥ (A *ᵥ x) := posDef_dotProduct_mulVec_nonneg hA x
  rcases Nat.eq_or_lt_of_le hn_pos with h1 | h2
  · rw [centralCutShape_of_card_eq_one hA ha h1.symm]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  · rw [centralCutShape_of_two_le_card A a h2]
    set n : ℝ := (Fintype.card ι : ℝ)
    have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 h2
    have hnn : 0 < n ^ 2 - 1 := by nlinarith
    have hcoef_le : n ^ 2 / (n ^ 2 - 1) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hnn (by norm_num)]
      nlinarith
    have hcoef_nn : 0 ≤ n ^ 2 / (n ^ 2 - 1) := by positivity
    have hW : x ⬝ᵥ (vecMulVec (centralCutDir A a) (centralCutDir A a) *ᵥ x) =
        (centralCutDir A a ⬝ᵥ x) ^ 2 := by
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm x, sq]
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul,
      hW]
    have hsub_le : x ⬝ᵥ (A *ᵥ x) - 2 / (n + 1) * (centralCutDir A a ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
      have : 0 ≤ 2 / (n + 1) * (centralCutDir A a ⬝ᵥ x) ^ 2 := by positivity
      linarith
    calc n ^ 2 / (n ^ 2 - 1) * (x ⬝ᵥ (A *ᵥ x) - 2 / (n + 1) * (centralCutDir A a ⬝ᵥ x) ^ 2)
        ≤ n ^ 2 / (n ^ 2 - 1) * (x ⬝ᵥ (A *ᵥ x)) := mul_le_mul_of_nonneg_left hsub_le hcoef_nn
      _ ≤ (4 / 3) * (x ⬝ᵥ (A *ᵥ x)) := mul_le_mul_of_nonneg_right hcoef_le hAx_nn

/-- **Finite-precision central-cut containment**: if `A'` dominates
`(1 + 2 θ) • centralCutShape A a` and `c'` is within squared Euclidean distance `θ² μ* / 2` of
`centralCutCenter A c a`, where `μ* • 1 ≤ centralCutShape A a` and `0 < θ ≤ 1`, then
`E(A, c) ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ E(A', c')`. -/
theorem ellipsoid_inter_halfspace_subset_perturbed [DecidableEq ι] {A A' : Matrix ι ι ℝ}
    (hA : A.PosDef) (hA' : A'.PosDef) {a c c' : ι → ℝ} (ha : a ≠ 0) {θ μs : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hμs : 0 < μs)
    (hlo : ∀ x : ι → ℝ, μs * (x ⬝ᵥ x) ≤ x ⬝ᵥ (centralCutShape A a *ᵥ x))
    (hdom : ∀ x : ι → ℝ, (1 + 2 * θ) * (x ⬝ᵥ (centralCutShape A a *ᵥ x)) ≤ x ⬝ᵥ (A' *ᵥ x))
    (hc_err : (centralCutCenter A c a - c') ⬝ᵥ (centralCutCenter A c a - c') ≤ θ ^ 2 * μs / 2) :
    ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c' := by
  intro x hx
  have hxstar : x ∈ ellipsoid (centralCutShape A a) (centralCutCenter A c a) :=
    ellipsoid_inter_halfspace_subset hA ha c hx
  rw [mem_ellipsoid] at hxstar ⊢
  set As := centralCutShape A a
  set cs := centralCutCenter A c a
  have hAs_pd : As.PosDef := hA.centralCutShape ha
  set u : ι → ℝ := x - cs
  set e : ι → ℝ := cs - c'
  have hxc' : x - c' = u + e := by simp only [u, e]; abel
  -- Bound `eᵀ As⁻¹ e ≤ (e ⬝ᵥ e) / μs ≤ θ² / 2`.
  have he_quad : e ⬝ᵥ (As⁻¹ *ᵥ e) ≤ θ ^ 2 / 2 := by
    have hμI : (μs • (1 : Matrix ι ι ℝ)).PosDef := by
      refine posDef_of_lower_bound (by simp) hμs fun v => ?_
      simp [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have hinv := posDef_inv_le_inv_of_le hμI hAs_pd (fun v => by
      simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hlo v) e
    have hμI_inv : (μs • (1 : Matrix ι ι ℝ))⁻¹ = μs⁻¹ • (1 : Matrix ι ι ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hμs.ne', one_smul]
    rw [hμI_inv] at hinv
    have h1 : e ⬝ᵥ (As⁻¹ *ᵥ e) ≤ μs⁻¹ * (e ⬝ᵥ e) := by
      simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hinv
    have h2 : μs⁻¹ * (e ⬝ᵥ e) ≤ μs⁻¹ * (θ ^ 2 * μs / 2) :=
      mul_le_mul_of_nonneg_left hc_err (inv_nonneg.mpr hμs.le)
    have h3 : μs⁻¹ * (θ ^ 2 * μs / 2) = θ ^ 2 / 2 := by field_simp
    linarith
  -- Triangle quadratic inequality: `(u + e)ᵀ As⁻¹ (u + e) ≤ (1 + θ) uᵀ As⁻¹ u + (1 + 1/θ) eᵀ As⁻¹
  -- e`.
  have hquad_add : (u + e) ⬝ᵥ (As⁻¹ *ᵥ (u + e)) ≤ 1 + 2 * θ := by
    have hnn : 0 ≤ (θ • u - e) ⬝ᵥ (As⁻¹ *ᵥ (θ • u - e)) :=
      posDef_dotProduct_mulVec_nonneg hAs_pd.inv (θ • u - e)
    have hsym : u ⬝ᵥ (As⁻¹ *ᵥ e) = e ⬝ᵥ (As⁻¹ *ᵥ u) :=
      dotProduct_mulVec_symm hAs_pd.inv.isHermitian.isSymm.eq u e
    have hcross : 2 * (u ⬝ᵥ (As⁻¹ *ᵥ e)) ≤
        θ * (u ⬝ᵥ (As⁻¹ *ᵥ u)) + θ⁻¹ * (e ⬝ᵥ (As⁻¹ *ᵥ e)) := by
      have hexp : (θ • u - e) ⬝ᵥ (As⁻¹ *ᵥ (θ • u - e)) =
          θ ^ 2 * (u ⬝ᵥ (As⁻¹ *ᵥ u)) - 2 * θ * (u ⬝ᵥ (As⁻¹ *ᵥ e)) + e ⬝ᵥ (As⁻¹ *ᵥ e) := by
        simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hsym]
        ring
      rw [hexp] at hnn
      have hdiv : 0 ≤ (θ ^ 2 * (u ⬝ᵥ (As⁻¹ *ᵥ u)) - 2 * θ * (u ⬝ᵥ (As⁻¹ *ᵥ e)) +
          e ⬝ᵥ (As⁻¹ *ᵥ e)) / θ := div_nonneg hnn hθ0.le
      have hsimp : (θ ^ 2 * (u ⬝ᵥ (As⁻¹ *ᵥ u)) - 2 * θ * (u ⬝ᵥ (As⁻¹ *ᵥ e)) +
          e ⬝ᵥ (As⁻¹ *ᵥ e)) / θ =
          θ * (u ⬝ᵥ (As⁻¹ *ᵥ u)) - 2 * (u ⬝ᵥ (As⁻¹ *ᵥ e)) + θ⁻¹ * (e ⬝ᵥ (As⁻¹ *ᵥ e)) := by
        field_simp
      linarith
    have hsum_eq : (u + e) ⬝ᵥ (As⁻¹ *ᵥ (u + e)) =
        u ⬝ᵥ (As⁻¹ *ᵥ u) + 2 * (u ⬝ᵥ (As⁻¹ *ᵥ e)) + e ⬝ᵥ (As⁻¹ *ᵥ e) := by
      simp only [mulVec_add, add_dotProduct, dotProduct_add, hsym]; ring
    have h1e : (1 + θ⁻¹) * (e ⬝ᵥ (As⁻¹ *ᵥ e)) ≤ θ := by
      have h1 : (1 + θ⁻¹) * (e ⬝ᵥ (As⁻¹ *ᵥ e)) ≤ (1 + θ⁻¹) * (θ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left he_quad (by positivity)
      have h2 : (1 + θ⁻¹) * (θ ^ 2 / 2) = (θ ^ 2 + θ) / 2 := by field_simp
      have h3 : θ ^ 2 ≤ θ := by nlinarith
      linarith
    have h1u : (1 + θ) * (u ⬝ᵥ (As⁻¹ *ᵥ u)) ≤ 1 + θ := by
      have : 0 ≤ 1 + θ := by positivity
      nlinarith [hxstar]
    linarith
  -- Invert `(1 + 2 θ) • As ≤ A'` to get `(A')⁻¹ ≤ (1 + 2 θ)⁻¹ • As⁻¹`.
  have h12θ_pos : 0 < 1 + 2 * θ := by positivity
  have hscaled_pd : ((1 + 2 * θ) • As).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        hAs_pd.isHermitian.isSymm.eq]
    · simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos h12θ_pos (by simpa only [star_trivial] using hAs_pd.dotProduct_mulVec_pos hv)
  have hinv_dom := posDef_inv_le_inv_of_le hscaled_pd hA' (fun v => by
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hdom v) (x - c')
  have hscaled_inv : ((1 + 2 * θ) • As)⁻¹ = (1 + 2 * θ)⁻¹ • As⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul,
      mul_nonsing_inv As ((isUnit_iff_isUnit_det As).mp hAs_pd.isUnit), smul_smul,
      mul_inv_cancel₀ h12θ_pos.ne', one_smul]
  rw [hscaled_inv] at hinv_dom
  have hinv_le : (x - c') ⬝ᵥ (A'⁻¹ *ᵥ (x - c')) ≤
    (1 + 2 * θ)⁻¹ * ((u + e) ⬝ᵥ (As⁻¹ *ᵥ (u + e))) := by
    rw [hxc'] at hinv_dom ⊢
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hinv_dom
  calc (x - c') ⬝ᵥ (A'⁻¹ *ᵥ (x - c'))
      ≤ (1 + 2 * θ)⁻¹ * ((u + e) ⬝ᵥ (As⁻¹ *ᵥ (u + e))) := hinv_le
    _ ≤ (1 + 2 * θ)⁻¹ * (1 + 2 * θ) :=
        mul_le_mul_of_nonneg_left hquad_add (inv_nonneg.mpr h12θ_pos.le)
    _ = 1 := inv_mul_cancel₀ h12θ_pos.ne'

/-- Elementary central-cut determinant contraction ratio:
`det (centralCutShape A a) < exp (-1 / (n + 1)) * det A`. -/
theorem det_centralCutShape_lt [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ}
    (ha : a ≠ 0) :
    (centralCutShape A a).det < Real.exp (-1 / ((Fintype.card ι : ℝ) + 1)) * A.det := by
  have hv := volume_ellipsoid_centralCut_lt hA ha (0 : ι → ℝ)
  rw [volume_ellipsoid (hA.centralCutShape ha), volume_ellipsoid hA, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hv
  have hdetA : 0 < A.det := hA.det_pos
  have hdetS : 0 < (centralCutShape A a).det := (hA.centralCutShape ha).det_pos
  have hlt := (ENNReal.ofReal_lt_ofReal_iff
      (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hdetA))).mp
    ((ENNReal.mul_lt_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
      volume_ellipsoid_one_zero_lt_top.ne).mp hv)
  have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
  rw [Real.mul_self_sqrt hdetS.le] at hsq
  have hrhs : (Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1))) * √A.det) *
      (Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1))) * √A.det) =
      Real.exp (-1 / ((Fintype.card ι : ℝ) + 1)) * A.det := by
    calc _ = (Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1))) *
              Real.exp (-1 / (2 * ((Fintype.card ι : ℝ) + 1)))) * (√A.det * √A.det) := by ring
      _ = Real.exp (-1 / ((Fintype.card ι : ℝ) + 1)) * A.det := by
          rw [← Real.exp_add, Real.mul_self_sqrt hdetA.le]
          congr 2; field_simp; ring
  linarith

/-- **Finite-precision determinant contraction**: if `A' ≤ (1 + 4 θ) • centralCutShape A a` with
`θ = 1 / (16 * n * (n + 1))`, then `det A' < exp (-3 / (4 (n + 1))) * det A`. -/
theorem det_perturbed_centralCut_lt [DecidableEq ι] {A A' : Matrix ι ι ℝ} (hA : A.PosDef)
    (hA' : A'.PosDef) {a : ι → ℝ} (ha : a ≠ 0) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ_le : 4 * (Fintype.card ι : ℝ) * θ ≤ 1 / (4 * ((Fintype.card ι : ℝ) + 1)))
    (hup : ∀ x : ι → ℝ, x ⬝ᵥ (A' *ᵥ x) ≤ (1 + 4 * θ) * (x ⬝ᵥ (centralCutShape A a *ᵥ x))) :
    A'.det < Real.exp (-3 / (4 * ((Fintype.card ι : ℝ) + 1))) * A.det := by
  have hAs_pd : (centralCutShape A a).PosDef := hA.centralCutShape ha
  have hdet1 : A'.det ≤ (1 + 4 * θ) ^ Fintype.card ι * (centralCutShape A a).det :=
    det_le_of_posDef_le hA' hAs_pd hup
  have hpow_le : (1 + 4 * θ) ^ Fintype.card ι ≤
      Real.exp (1 / (4 * ((Fintype.card ι : ℝ) + 1))) := by
    have h1 : 1 + 4 * θ ≤ Real.exp (4 * θ) := by linarith [Real.add_one_le_exp (4 * θ)]
    calc (1 + 4 * θ) ^ Fintype.card ι
        ≤ Real.exp (4 * θ) ^ Fintype.card ι := pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp ((Fintype.card ι : ℝ) * (4 * θ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 / (4 * ((Fintype.card ι : ℝ) + 1))) :=
          Real.exp_le_exp.mpr (by linarith)
  have hdet2 : (centralCutShape A a).det < Real.exp (-1 / ((Fintype.card ι : ℝ) + 1)) * A.det :=
    det_centralCutShape_lt hA ha
  have hexp_mul : Real.exp (1 / (4 * ((Fintype.card ι : ℝ) + 1))) *
      Real.exp (-1 / ((Fintype.card ι : ℝ) + 1)) =
      Real.exp (-3 / (4 * ((Fintype.card ι : ℝ) + 1))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc A'.det ≤ (1 + 4 * θ) ^ Fintype.card ι * (centralCutShape A a).det := hdet1
    _ ≤ Real.exp (1 / (4 * ((Fintype.card ι : ℝ) + 1))) * (centralCutShape A a).det :=
        mul_le_mul_of_nonneg_right hpow_le hAs_pd.det_pos.le
    _ < Real.exp (1 / (4 * ((Fintype.card ι : ℝ) + 1))) *
          (Real.exp (-1 / ((Fintype.card ι : ℝ) + 1)) * A.det) :=
        mul_lt_mul_of_pos_left hdet2 (Real.exp_pos _)
    _ = Real.exp (-3 / (4 * ((Fintype.card ι : ℝ) + 1))) * A.det := by
        rw [← mul_assoc, hexp_mul]

/-- **Volume contradiction for finite-precision ellipsoid**: if an ellipsoid `E(A, c)` contains a
ball of radius `r > 0` while `det A ≤ exp (-3 N / (4 (n + 1))) * (R ^ 2) ^ n` with `R / r ≤ 2 ^ K`
and `8 * n * (n + 1) * K ≤ 3 * N` (`n ≥ 1`), then `False`. -/
theorem ellipsoid_volume_contradiction [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c z : ι → ℝ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {K N : ℕ} (hK : 0 < K)
    (hball : {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆ ellipsoid A c)
    (hdet : A.det ≤ Real.exp (-(3 * (N : ℝ)) / (4 * ((Fintype.card ι : ℝ) + 1))) *
      (R ^ 2) ^ Fintype.card ι)
    (hratio : R / r ≤ (2 : ℝ) ^ K)
    (hN : 8 * Fintype.card ι * (Fintype.card ι + 1) * K ≤ 3 * N)
    (hn : 0 < Fintype.card ι) : False := by
  set n := Fintype.card ι
  rw [← ellipsoid_sq_smul_one hr.ne'] at hball
  have hvol := measure_mono (μ := volume) hball
  rw [volume_ellipsoid_sq_smul_one hr, volume_ellipsoid hA] at hvol
  have hsqrt_le : r ^ n ≤ √A.det :=
    (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp
      ((ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
        volume_ellipsoid_one_zero_lt_top.ne).mp hvol)
  have hr2n_le : (r ^ 2) ^ n ≤ A.det := by
    have hsq := mul_self_le_mul_self (by positivity) hsqrt_le
    rw [Real.mul_self_sqrt hA.det_pos.le, ← mul_pow, ← sq] at hsq
    exact hsq
  have h1 : (r ^ 2) ^ n ≤ Real.exp (-(3 * (N : ℝ)) / (4 * ((n : ℝ) + 1))) * (R ^ 2) ^ n :=
    hr2n_le.trans hdet
  have h2 : Real.exp ((3 * (N : ℝ)) / (4 * ((n : ℝ) + 1))) ≤ (R / r) ^ (2 * n) := by
    have hr2n_pos : 0 < (r ^ 2) ^ n := by positivity
    have hdiv : (R ^ 2) ^ n / (r ^ 2) ^ n = (R / r) ^ (2 * n) := by
      rw [← div_pow, ← div_pow, ← pow_mul]
    have hexp_pos : 0 < Real.exp ((3 * (N : ℝ)) / (4 * ((n : ℝ) + 1))) := Real.exp_pos _
    have hmul : Real.exp ((3 * (N : ℝ)) / (4 * ((n : ℝ) + 1))) *
        Real.exp (-(3 * (N : ℝ)) / (4 * ((n : ℝ) + 1))) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    have h3 : Real.exp ((3 * (N : ℝ)) / (4 * ((n : ℝ) + 1))) * (r ^ 2) ^ n ≤ (R ^ 2) ^ n := by
      have := mul_le_mul_of_nonneg_left h1 hexp_pos.le
      rwa [← mul_assoc, hmul, one_mul] at this
    rwa [← hdiv, le_div_iff₀ hr2n_pos]
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hr_lt : (R / r) ^ (2 * n) < Real.exp ((2 * n * K : ℕ) : ℝ) := by
    have h2nK_pos : 0 < 2 * n * K := Nat.mul_pos (by omega) hK
    calc (R / r) ^ (2 * n)
        ≤ ((2 : ℝ) ^ K) ^ (2 * n) := pow_le_pow_left₀ (by positivity) hratio _
      _ = (2 : ℝ) ^ (2 * n * K) := by rw [← pow_mul, mul_comm K (2 * n)]
      _ < (Real.exp 1) ^ (2 * n * K) := pow_lt_pow_left₀ h2_lt_e (by norm_num) h2nK_pos.ne'
      _ = Real.exp ((2 * n * K : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have hexp_le : Real.exp ((2 * n * K : ℕ) : ℝ) ≤
      Real.exp ((3 * (N : ℝ)) / (4 * ((n : ℝ) + 1))) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity)]
    have hN' : (8 * n * (n + 1) * K : ℝ) ≤ (3 * N : ℝ) := by exact_mod_cast hN
    push_cast
    linarith
  linarith

end CentralCutBounds

section PerturbedPolytope

/-- The bounded `ε`-perturbed polytope of an integer inequality system `C` in `ℝ^n`:
`a_i ⬝ᵥ x ≤ b_i + ε` for every constraint `i`, and `|x_j| ≤ W` for every coordinate `j`. -/
@[expose] def perturbedPolytope (C : List LinearInequality) (n : ℕ) (ε W : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin C.length,
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
        (LPFeasibility.rhs C i : ℝ) + ε) ∧
    ∀ j : Fin n, |x j| ≤ W}

/-- Every coordinate entry of `C` is bounded in magnitude by `2 ^ (encSystem C).length`. -/
theorem abs_entry_le_two_pow_enc {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C)
    {z : ℤ} (hz : z ∈ c.coeffs ∨ z = c.bound) :
    |z| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) := by
  have hlen : (Turing.MultiTapeTM.encIntBin z).length ≤ (LPFeasibility.encSystem C).length := by
    refine le_trans ?_ (Turing.MultiTapeTM.length_le_encList_of_mem _ hc)
    rcases hz with hz | rfl
    · exact (Turing.MultiTapeTM.length_le_encList_of_mem _ hz).trans
        (encLinearInequality_coeffs_length_le c)
    · exact encLinearInequality_bound_length_le c
  rw [Turing.MultiTapeTM.length_encIntBin] at hlen
  rw [Int.abs_eq_natAbs]
  have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have h2 : 2 ^ z.natAbs.size ≤ 2 ^ (LPFeasibility.encSystem C).length :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast (h1.trans_le h2).le

/-- Every row of `C` has at most `(encSystem C).length` coefficients. -/
theorem coeffs_length_le_encLength {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.coeffs.length ≤ (LPFeasibility.encSystem C).length :=
  (Turing.MultiTapeTM.length_le_length_encList _ _).trans
    ((encLinearInequality_coeffs_length_le c).trans
      (Turing.MultiTapeTM.length_le_encList_of_mem _ hc))

/-- Entry bound on `LPFeasibility.matrix C n`. -/
theorem abs_lpMatrix_le (C : List LinearInequality) (n : ℕ) (i : Fin C.length) (j : Fin n) :
    |LPFeasibility.matrix C n i j| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) := by
  simp only [LPFeasibility.matrix, Matrix.of_apply]
  by_cases hj : (j : ℕ) < C[i.1].coeffs.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact abs_entry_le_two_pow_enc (List.getElem_mem i.2) (Or.inl (List.getElem_mem hj))
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hj)]

/-- Entry bound on `LPFeasibility.rhs C`. -/
theorem abs_lpRhs_le (C : List LinearInequality) (i : Fin C.length) :
    |LPFeasibility.rhs C i| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) :=
  abs_entry_le_two_pow_enc (List.getElem_mem i.2) (Or.inr rfl)

private theorem factorial_bound_two_pow {k l L B : ℕ} (hk : k ≤ 3 * L) (hl : l ≤ L + 1)
    (hB : B + 1 ≤ 2 ^ (L + 1)) :
    k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ 2 ^ ((3 * L + 3) * (6 * L)) := by
  set T := 2 ^ (3 * L + 3) with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hkT : k ≤ T := (by omega : k ≤ 3 * L + 3).trans Nat.lt_two_pow_self.le
  have hbase : l * (B + 1) ^ 2 + 1 ≤ T := by
    have h1 : l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := by
      have : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (L + 1) := (by omega : l + 1 ≤ L + 2).trans Nat.lt_two_pow_self
    have h3 : (B + 1) ^ 2 ≤ 2 ^ (2 * L + 2) :=
      (Nat.pow_le_pow_left hB 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := h1
      _ ≤ 2 ^ (L + 1) * 2 ^ (2 * L + 2) := Nat.mul_le_mul h2 h3
      _ = T := by rw [hT, ← pow_add]; ring_nf
  calc k ! * (l * (B + 1) ^ 2 + 1) ^ k ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
          (Nat.pow_le_pow_left hbase k)
    _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ T ^ (6 * L) := Nat.pow_le_pow_right hT1 (by omega)
    _ = 2 ^ ((3 * L + 3) * (6 * L)) := by rw [hT, ← pow_mul]

/-- **Soundness of perturbation (`C ∉ LPFeasibility → P_ε = ∅`)**: when `ε < 2^(-(E + L + 1))`
with `E = (3 L + 3) * (6 L)`, an infeasible integer system has empty `ε`-perturbed polytope. -/
theorem perturbedPolytope_empty_of_notMem {C : List LinearInequality} {n : ℕ}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n) (hnL : n ≤ (LPFeasibility.encSystem C).length)
    (hC : C ∉ LPFeasibility) {ε W : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε * ((2 ^ ((3 * (LPFeasibility.encSystem C).length + 3) *
        (6 * (LPFeasibility.encSystem C).length) +
        (LPFeasibility.encSystem C).length) : ℕ) : ℝ) < 1) :
    perturbedPolytope C n ε W = ∅ := by
  set L := (LPFeasibility.encSystem C).length
  set E := (3 * L + 3) * (6 * L)
  have hm : C.length ≤ L := Turing.MultiTapeTM.length_le_length_encList _ _
  have hno : ¬∃ x : Fin n → ℚ, (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
      fun i => (LPFeasibility.rhs C i : ℚ) := fun h =>
    hC ((LPFeasibility.mem_iff_exists_mulVec_le hn).2 h)
  obtain ⟨y, hy, hyA, hyb, hyN⟩ :=
    Matrix.exists_int_farkas_certificate (abs_lpMatrix_le C n) (abs_lpRhs_le C) hno
  simp only [Fintype.card_fin] at hyN
  have h2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hN : (C.length ! * ((n + 1) * (2 ^ L + 1) ^ 2 + 1) ^ C.length : ℕ) ≤ 2 ^ E :=
    factorial_bound_two_pow (by omega) (by omega) (by rw [pow_succ]; omega)
  have hNE : ((C.length ! * ((n + 1) * (2 ^ L + 1) ^ 2 + 1) ^ C.length : ℕ) : ℤ) ≤
      ((2 ^ E : ℕ) : ℤ) := by exact_mod_cast hN
  rw [Set.eq_empty_iff_forall_notMem]
  intro x ⟨hx, _⟩
  have hy_nonneg : ∀ i : Fin C.length, (0 : ℝ) ≤ (y i : ℝ) := fun i => by
    exact_mod_cast hy i
  have hsum_lhs : (∑ i : Fin C.length,
      (y i : ℝ) * (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i)) = 0 := by
    have h1 : (fun i => (y i : ℝ)) ⬝ᵥ
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) =
        ((fun i => (y i : ℝ)) ᵥ* (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ)) ⬝ᵥ x :=
      Matrix.dotProduct_mulVec _ _ _
    have h2 : (fun i => (y i : ℝ)) ᵥ* (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) = 0 := by
      funext j
      have hj := congrArg (Int.cast : ℤ → ℝ) (congrFun hyA j)
      simpa [Matrix.vecMul, dotProduct, Matrix.map_apply] using hj
    rw [h2, zero_dotProduct] at h1
    simpa [dotProduct] using h1
  have hsum_le : (0 : ℝ) ≤ (∑ i : Fin C.length, (y i : ℝ) * (LPFeasibility.rhs C i : ℝ)) +
      ε * (∑ i : Fin C.length, (y i : ℝ)) := by
    have h1 : (∑ i : Fin C.length,
        (y i : ℝ) * (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i)) ≤
        ∑ i : Fin C.length, (y i : ℝ) * ((LPFeasibility.rhs C i : ℝ) + ε) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hy_nonneg i)
    rw [hsum_lhs] at h1
    have h2 : (∑ i : Fin C.length, (y i : ℝ) * ((LPFeasibility.rhs C i : ℝ) + ε)) =
        (∑ i : Fin C.length, (y i : ℝ) * (LPFeasibility.rhs C i : ℝ)) +
          ε * (∑ i : Fin C.length, (y i : ℝ)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith
  have hyb_le : (∑ i : Fin C.length, (y i : ℝ) * (LPFeasibility.rhs C i : ℝ)) ≤ -1 := by
    have h1 : y ⬝ᵥ LPFeasibility.rhs C ≤ -1 := by omega
    have h2 : ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) ≤ (-1 : ℝ) := by exact_mod_cast h1
    simpa [dotProduct] using h2
  have hsum_y_le : (∑ i : Fin C.length, (y i : ℝ)) ≤ ((2 ^ (E + L) : ℕ) : ℝ) := by
    have h1 : (∑ i : Fin C.length, (y i : ℝ)) ≤ (C.length : ℝ) * ((2 ^ E : ℕ) : ℝ) := by
      calc (∑ i : Fin C.length, (y i : ℝ))
          ≤ ∑ _i : Fin C.length, ((2 ^ E : ℕ) : ℝ) :=
            Finset.sum_le_sum fun i _ => by exact_mod_cast (hyN i).trans hNE
        _ = (C.length : ℝ) * ((2 ^ E : ℕ) : ℝ) := by simp
    have h2 : C.length ≤ 2 ^ L := hm.trans Nat.lt_two_pow_self.le
    have h2R : (C.length : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h2
    calc (∑ i : Fin C.length, (y i : ℝ))
        ≤ (C.length : ℝ) * ((2 ^ E : ℕ) : ℝ) := h1
      _ ≤ ((2 ^ L : ℕ) : ℝ) * ((2 ^ E : ℕ) : ℝ) := mul_le_mul_of_nonneg_right h2R (by positivity)
      _ = ((2 ^ (E + L) : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
  have hε_term : ε * (∑ i : Fin C.length, (y i : ℝ)) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_y_le hε0) hε
  linarith

/-- **Full-dimensional ball inside `P_ε` for feasible `C`**: if `C ∈ LPFeasibility`, then
`P_ε` contains a Euclidean ball `Ball(x*, r)` with `r = 2^(-(E + 3L + 4))` when
`ε = 2^(-(E + L + 2))` and `W = 2^(E + 2)`. -/
theorem exists_ball_subset_perturbedPolytope_of_mem {C : List LinearInequality} {n : ℕ}
    (hn : ∀ c ∈ C, c.coeffs.length ≤ n) (hnL : n ≤ (LPFeasibility.encSystem C).length)
    (hC : C ∈ LPFeasibility) {ε W r : ℝ} (hr : 0 < r)
    (hr_eps : r * ((n : ℝ) * ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℝ)) ≤ ε)
    (hW : ((2 ^ ((3 * (LPFeasibility.encSystem C).length + 3) *
        (6 * (LPFeasibility.encSystem C).length)) : ℕ) : ℝ) + r ≤ W) :
    ∃ z : Fin n → ℝ, {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆ perturbedPolytope C n ε W := by
  set L := (LPFeasibility.encSystem C).length
  set E := (3 * L + 3) * (6 * L)
  have hm : C.length ≤ L := Turing.MultiTapeTM.length_le_length_encList _ _
  obtain ⟨x, hx⟩ := (LPFeasibility.mem_iff_exists_mulVec_le hn).1 hC
  obtain ⟨d, p, hd, hAp, hdN, hpN⟩ :=
    Matrix.exists_int_mulVec_le (abs_lpMatrix_le C n) (abs_lpRhs_le C) hx
  simp only [Fintype.card_fin] at hdN hpN
  have h2L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hN : ((2 * n + C.length)! * (C.length * (2 ^ L + 1) ^ 2 + 1) ^ (2 * n + C.length) : ℕ) ≤
      2 ^ E := factorial_bound_two_pow (by omega) (by omega) (by rw [pow_succ]; omega)
  have hNE : (((2 * n + C.length)! * (C.length * (2 ^ L + 1) ^ 2 + 1) ^ (2 * n + C.length) : ℕ) :
      ℤ) ≤ ((2 ^ E : ℕ) : ℤ) := by exact_mod_cast hN
  let z : Fin n → ℝ := fun j => (p j : ℝ) / (d : ℝ)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hz_feas : ∀ i : Fin C.length,
      ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤ (LPFeasibility.rhs C i : ℝ) := by
    intro i
    have h1 : (((LPFeasibility.matrix C n *ᵥ p) i : ℤ) : ℝ) ≤
      (d : ℝ) * (LPFeasibility.rhs C i : ℝ) := by
      exact_mod_cast hAp i
    have hmul : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ z) i * (d : ℝ) =
        (((LPFeasibility.matrix C n *ᵥ p) i : ℤ) : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, z, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, div_mul_cancel₀ _ hdR.ne']
    have hle : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ z) i * (d : ℝ) ≤
        (LPFeasibility.rhs C i : ℝ) * (d : ℝ) := by linarith
    exact le_of_mul_le_mul_right hle hdR
  have hz_box : ∀ j : Fin n, |z j| ≤ ((2 ^ E : ℕ) : ℝ) := fun j => by
    dsimp only [z]
    rw [abs_div, abs_of_pos hdR]
    have hpj : |(p j : ℝ)| ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast (hpN j).trans hNE
    exact (div_le_self (abs_nonneg _) hd_ge1).trans hpj
  refine ⟨z, fun y hy => ?_⟩
  change (y - z) ⬝ᵥ (y - z) ≤ r ^ 2 at hy
  have hy_coord : ∀ j : Fin n, |y j - z j| ≤ r := fun j => by
    have h1 : (y j - z j) ^ 2 ≤ (y - z) ⬝ᵥ (y - z) := by
      simpa only [dotProduct, Pi.sub_apply, sq] using
        Finset.single_le_sum (f := fun k : Fin n => (y k - z k) * (y k - z k))
          (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    have h2 : |y j - z j| ^ 2 ≤ r ^ 2 := by rw [sq_abs]; exact h1.trans hy
    nlinarith [abs_nonneg (y j - z j)]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hdiff : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ y) i -
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤ ε := by
      have h1 : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ y) i -
          ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ z) i =
          ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (y j - z j) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      calc ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (y j - z j)
          ≤ ∑ j : Fin n, |(LPFeasibility.matrix C n i j : ℝ) * (y j - z j)| :=
            Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ _j : Fin n, ((2 ^ L : ℕ) : ℝ) * r := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast abs_lpMatrix_le C n i j) (hy_coord j)
              (abs_nonneg _) (by positivity)
        _ = r * ((n : ℝ) * ((2 ^ L : ℕ) : ℝ)) := by simp; ring
        _ ≤ ε := hr_eps
    linarith [hz_feas i]
  · have htri : |y j| ≤ |z j| + |y j - z j| := by
      have := abs_add_le (z j) (y j - z j)
      simpa using this
    linarith [hz_box j, hy_coord j]

/-- The box `|x_j| ≤ W` is contained in the Euclidean ball `Ball(0, R₀)` whenever
`n * W ^ 2 ≤ R₀ ^ 2`. -/
theorem perturbedPolytope_subset_ball {C : List LinearInequality} {n : ℕ} {ε W R₀ : ℝ}
    (hR : (n : ℝ) * W ^ 2 ≤ R₀ ^ 2) :
    perturbedPolytope C n ε W ⊆ {x | (x - 0) ⬝ᵥ (x - 0) ≤ R₀ ^ 2} := by
  intro x ⟨_, hbox⟩
  change (x - 0) ⬝ᵥ (x - 0) ≤ R₀ ^ 2
  rw [sub_zero]
  calc x ⬝ᵥ x = ∑ j : Fin n, |x j| ^ 2 := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
    _ ≤ ∑ _j : Fin n, W ^ 2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (abs_nonneg _) (hbox j) 2
    _ = (n : ℝ) * W ^ 2 := by simp
    _ ≤ R₀ ^ 2 := hR

end PerturbedPolytope

/-! ### Exact Binary-Search Integer Square Root -/

/-- One binary-search step maintaining `lo^2 ≤ m < hi^2` and halving `hi - lo`. -/
@[expose] def natSqrtStep (m : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let mid := (st.1 + st.2) >>> 1
  if mid * mid ≤ m then (mid, st.2) else (st.1, mid)

/-- Exact binary-search integer square root `⌊√m⌋` via `m.size` bisection iterations. -/
@[expose] def natSqrtBin (m : ℕ) : ℕ :=
  ((natSqrtStep m)^[m.size] (0, 2 ^ m.size)).1

/-- Bisection loop invariant for `natSqrtBin`. -/
theorem natSqrtBin_inv (m : ℕ) (i : ℕ) (hi : i ≤ m.size) :
    let st := (natSqrtStep m)^[i] (0, 2 ^ m.size)
    st.1 ^ 2 ≤ m ∧ m < st.2 ^ 2 ∧ st.1 < st.2 ∧
      st.2 - st.1 = 2 ^ (m.size - i) ∧ st.2 ≤ 2 ^ m.size := by
  induction i with
  | zero =>
    dsimp only [Function.iterate_zero_apply]
    have h1 : 1 ≤ 2 ^ m.size := Nat.one_le_two_pow
    have hlt : m < 2 ^ m.size := Nat.lt_size_self m
    have hsq : 2 ^ m.size ≤ (2 ^ m.size) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    exact ⟨by simp, hlt.trans_le hsq, by omega, by simp, le_rfl⟩
  | succ i ih =>
    obtain ⟨hlo, hhi, hlt, hdiff, hle⟩ := ih (Nat.le_of_succ_le hi)
    rw [Function.iterate_succ_apply']
    set st := (natSqrtStep m)^[i] (0, 2 ^ m.size)
    set k := m.size - (i + 1)
    have hsub : m.size - i = k + 1 := by omega
    have hd : st.2 - st.1 = 2 * 2 ^ k := by rw [hdiff, hsub, pow_succ']
    have hmid : (st.1 + st.2) >>> 1 = st.1 + 2 ^ k := by
      rw [Nat.shiftRight_one]
      have : st.1 + st.2 = 2 * (st.1 + 2 ^ k) := by omega
      rw [this, Nat.mul_div_right _ (by norm_num)]
    have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
    dsimp only [natSqrtStep]
    rw [hmid]
    split_ifs with hcond
    · dsimp only; refine ⟨by rw [sq]; exact hcond, hhi, by omega, by omega, hle⟩
    · dsimp only; refine ⟨hlo, by rw [sq]; omega, by omega, by omega, by omega⟩

/-- Exact specification of `natSqrtBin`: `(natSqrtBin m)^2 ≤ m < (natSqrtBin m + 1)^2`. -/
theorem natSqrtBin_spec (m : ℕ) :
    natSqrtBin m ^ 2 ≤ m ∧ m < (natSqrtBin m + 1) ^ 2 := by
  obtain ⟨hlo, hhi, hlt, hdiff, -⟩ := natSqrtBin_inv m m.size le_rfl
  simp only [Nat.sub_self, pow_zero] at hdiff
  have heq : ((natSqrtStep m)^[m.size] (0, 2 ^ m.size)).2 = natSqrtBin m + 1 := by
    dsimp only [natSqrtBin]; omega
  rw [heq] at hhi
  exact ⟨hlo, hhi⟩

end CslibFrontier.Computability.Complexity.Problems.LinearProgramming
