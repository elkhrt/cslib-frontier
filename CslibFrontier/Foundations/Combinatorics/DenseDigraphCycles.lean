/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schur Triangularization, Algebraic Fejér Inequality, and Dense Digraph Cycle Counting

This module establishes complex Schur triangularization for finite-dimensional complex matrices,
spectral properties of real row-stochastic matrices, an algebraic Fejér kernel lower bound on the
unit disk, and a spectral simple-cycle counting lower bound for dense directed graphs.

## Main results

* `CslibFrontier.Foundations.Combinatorics.exists_schur_triangularization`: every complex
  `n × n` matrix is unitarily similar to an upper-triangular matrix.
* `CslibFrontier.Foundations.Combinatorics.exists_eigenvalues_of_rowStochastic`: trace-power,
  Frobenius-norm, spectral-radius, and Perron eigenvalue bounds for real row-stochastic matrices.
* `CslibFrontier.Foundations.Combinatorics.fejer_sum_lower_bound`: algebraic Fejér lower bound
  for complex numbers on the closed unit disk.
* `CslibFrontier.Foundations.Combinatorics.exists_many_simple_cycles_of_min_outdeg`: every
  directed graph on `Fin m` with minimum out-degree at least `β * m` admits an even length
  `t = 2 * s < 2 * L` with at least `(1 / 4) * (β * m) ^ t` simple directed `t`-cycles.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

open Finset Matrix

/-- Complex Schur triangularization: every `n × n` complex matrix `A` is unitarily similar to an
upper-triangular matrix `T`. -/
theorem exists_schur_triangularization : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    ∃ U T : Matrix (Fin n) (Fin n) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i j : Fin n, j < i → T i j = 0) ∧
      Uᴴ * A * U = T
  | 0, A => ⟨1, A, by simp, by simp, fun i => Fin.elim0 i, by simp⟩
  | n + 1, A => by
    let f : Module.End ℂ (EuclideanSpace ℂ (Fin (n + 1))) :=
      (EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm.toLinearEquiv.conj (Matrix.toLin' A)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
    have hfv : f v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let u : EuclideanSpace ℂ (Fin (n + 1)) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hv_norm_pos.ne']
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hfu : f u = μ • u := by
      calc f u = ((‖v‖⁻¹ : ℝ) : ℂ) • f v := map_smul f _ v
        _ = ((‖v‖⁻¹ : ℝ) : ℂ) • (μ • v) := by rw [hfv]
        _ = μ • u := smul_comm _ _ _
    have hAu : A *ᵥ u.ofLp = μ • u.ofLp := by
      have h1 := congrArg (EuclideanSpace.equiv (Fin (n + 1)) ℂ) hfu
      simp only [f, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.apply_symm_apply,
        Matrix.toLin'_apply, map_smul] at h1
      exact h1
    have : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin (n + 1))) = n + 1) :=
      ⟨by simp⟩
    have hfinW : Module.finrank ℂ (ℂ ∙ u)ᗮ = n :=
      Submodule.finrank_orthogonal_span_singleton hu_ne
    let bW : OrthonormalBasis (Fin n) ℂ (ℂ ∙ u)ᗮ :=
      (stdOrthonormalBasis ℂ (ℂ ∙ u)ᗮ).reindex (finCongr hfinW)
    let col (j : Fin (n + 1)) : EuclideanSpace ℂ (Fin (n + 1)) :=
      Fin.cases u (fun j' => (bW j' : EuclideanSpace ℂ (Fin (n + 1)))) j
    have hcol_inner : ∀ j₁ j₂ : Fin (n + 1),
        @inner ℂ _ _ (col j₁) (col j₂) = if j₁ = j₂ then 1 else 0 := by
      intro j₁ j₂
      refine Fin.cases ?_ (fun j₁' => ?_) j₁ <;> refine Fin.cases ?_ (fun j₂' => ?_) j₂
      · simp only [col, Fin.cases_zero, ↓reduceIte, inner_self_eq_norm_sq_to_K, hu_norm]
        norm_num
      · have hne : (0 : Fin (n + 1)) ≠ j₂'.succ := (Fin.succ_ne_zero j₂').symm
        simp only [col, Fin.cases_zero, Fin.cases_succ, hne, ↓reduceIte]
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (bW j₂').2
      · simp only [col, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte]
        have hmem := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (bW j₁').2
        simpa [inner_conj_symm] using congrArg star hmem
      · simp only [col, Fin.cases_succ, Fin.succ_inj]
        have h := orthonormal_iff_ite.mp bW.orthonormal j₁' j₂'
        simpa using h
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j => (col j).ofLp i
    have hQH_Q : Qᴴ * Q = 1 := by
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hinner : ∑ i : Fin (n + 1), star (col j₁).ofLp i * (col j₂).ofLp i =
          @inner ℂ _ _ (col j₁) (col j₂) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      have hsum : ∑ i : Fin (n + 1), Qᴴ j₁ i * Q i j₂ =
          ∑ i : Fin (n + 1), star (col j₁).ofLp i * (col j₂).ofLp i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_apply]; rfl
      rw [hsum, hinner, hcol_inner j₁ j₂]
    have hQ_QH : Q * Qᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hQH_Q
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Qᴴ * A * Q
    have hB_col0 : ∀ i : Fin (n + 1), B i 0 = if i = 0 then μ else 0 := by
      intro i
      have hAQ0 : (A * Q) *ᵥ Pi.single 0 1 = μ • u.ofLp := by
        rw [← Matrix.mulVec_mulVec]
        have hQ0 : Q *ᵥ Pi.single (0 : Fin (n + 1)) (1 : ℂ) = u.ofLp := by
          ext k; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single 0]
          · simp [Q, col]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · simp
        rw [hQ0, hAu]
      have hBi0 : B i 0 = ((Qᴴ * A * Q) *ᵥ Pi.single 0 1) i := by
        simp [B, Matrix.mulVec_single]
      rw [hBi0, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hAQ0, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul]
      have hQHu : (Qᴴ *ᵥ u.ofLp) i = (Qᴴ * Q) i 0 := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [Q, col]
      rw [hQHu, hQH_Q, Matrix.one_apply]
      split_ifs <;> simp
    let B' : Matrix (Fin n) (Fin n) ℂ := fun i j => B i.succ j.succ
    obtain ⟨U', T', hU'1, _, hT'_ut, hB'_eq⟩ := exists_schur_triangularization n B'
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j =>
      Fin.cases (Fin.cases (1 : ℂ) (fun _ => 0) j)
        (fun i' => Fin.cases (0 : ℂ) (fun j' => U' i' j') j) i
    have hVH_apply : ∀ a b : Fin (n + 1), Vᴴ a b = star (V b a) := fun a b =>
      Matrix.conjTranspose_apply V b a
    have hVH_V : Vᴴ * V = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      simp_rw [hVH_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [V]
      · simp [V, (Fin.succ_ne_zero j').symm]
      · simp [V]
      · simp only [V, Fin.cases_zero, Fin.cases_succ, star_zero, mul_zero, zero_add, Fin.succ_inj]
        have h := congrFun (congrFun hU'1 i') j'
        simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] using h
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q * V
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Uᴴ * A * U
    have hUH_U : Uᴴ * U = 1 := by
      dsimp only [U]
      calc (Q * V)ᴴ * (Q * V)
          = Vᴴ * (Qᴴ * Q) * V := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Vᴴ * V := by rw [hQH_Q, Matrix.mul_one]
        _ = 1 := hVH_V
    have hU_UH : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUH_U
    have hT_eq : T = Vᴴ * B * V := by
      dsimp only [T, U, B]
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hT_ut : ∀ i j : Fin (n + 1), j < i → T i j = 0 := by
      intro i j hji
      rw [hT_eq]
      revert hji
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hji; exact absurd hji (Fin.not_lt_zero j)
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          have h0 : (Vᴴ * B) i'.succ 0 * V 0 0 = 0 := by
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp_rw [hVH_apply]
            simp [V, hB_col0]
          have hs : ∑ k : Fin n, (Vᴴ * B) i'.succ k.succ * V k.succ 0 = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [V]
          rw [h0, hs, add_zero]
        · intro hji
          have hlt' : j' < i' := Fin.succ_lt_succ_iff.mp hji
          have hblock : (Vᴴ * B * V) i'.succ j'.succ = (U'ᴴ * B' * U') i' j' := by
            simp only [Matrix.mul_apply, Fin.sum_univ_succ]
            simp_rw [hVH_apply]
            simp only [V, Matrix.conjTranspose_apply, Fin.cases_zero, Fin.cases_succ, star_zero,
              zero_mul, mul_zero, zero_add, B']
          rw [hblock, hB'_eq]
          exact hT'_ut i' j' hlt'
    exact ⟨U, T, hUH_U, hU_UH, hT_ut, rfl⟩

private lemma upperTriangular_pow {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ i j : Fin n, j < i → T i j = 0) :
    ∀ k : ℕ, (∀ i j : Fin n, j < i → (T ^ k) i j = 0) ∧
      (∀ i : Fin n, (T ^ k) i i = (T i i) ^ k)
  | 0 => ⟨fun _ _ h => by simp [ne_of_gt h], fun _ => by simp⟩
  | k + 1 => by
    obtain ⟨ih_ut, ih_diag⟩ := upperTriangular_pow hT k
    constructor
    · intro i j hji
      rw [_root_.pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hli : l < i
      · rw [ih_ut i l hli, zero_mul]
      · have hjl : j < l := lt_of_lt_of_le hji (not_lt.mp hli)
        rw [hT l j hjl, mul_zero]
    · intro i
      rw [_root_.pow_succ, Matrix.mul_apply, _root_.pow_succ]
      rw [Finset.sum_eq_single i]
      · rw [ih_diag i]
      · intro l _ hli
        rcases lt_or_gt_of_ne hli with hlt | hgt
        · rw [ih_ut i l hlt, zero_mul]
        · rw [hT l i hgt, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma unitary_conj_pow {n : ℕ} {U A : Matrix (Fin n) (Fin n) ℂ}
    (hU : U * Uᴴ = 1) (hUH : Uᴴ * U = 1) :
    ∀ k : ℕ, (Uᴴ * A * U) ^ k = Uᴴ * A ^ k * U
  | 0 => by simp [hUH]
  | k + 1 => by
    rw [_root_.pow_succ, unitary_conj_pow hU hUH k, _root_.pow_succ]
    calc (Uᴴ * A ^ k * U) * (Uᴴ * A * U)
        = Uᴴ * A ^ k * (U * Uᴴ) * A * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A ^ k * A) * U := by rw [hU, Matrix.mul_one, ← Matrix.mul_assoc]

private lemma det_upperTriangular_eq_prod {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : ∀ i j : Fin n, j < i → T i j = 0) :
    T.det = ∏ i : Fin n, T i i := by
  have hbt : T.IsUpperTriangular := fun i j h => hT i j h
  simpa using Matrix.det_of_isUpperTriangular hbt

/-- Spectral summary for any real row-stochastic matrix `N`: eigenvalues `λ_i` satisfy
`Tr(N^k) = ∑ λ_i^k`, `∑ ‖λ_i‖^2 ≤ ‖N‖_F^2`, `‖λ_i‖ ≤ 1`, and some `λ_{i₀} = 1`. -/
lemma exists_eigenvalues_of_rowStochastic {m : ℕ} (hm : 1 ≤ m)
    (N : Matrix (Fin m) (Fin m) ℝ)
    (hnn : ∀ i j, 0 ≤ N i j) (hrow : ∀ i, ∑ j, N i j = 1) :
    ∃ lam : Fin m → ℂ,
      (∀ k : ℕ, ((N ^ k).trace : ℂ) = ∑ i, (lam i) ^ k) ∧
      (∑ i, ‖lam i‖ ^ 2 ≤ ∑ i, ∑ j, (N i j) ^ 2) ∧
      (∀ i, ‖lam i‖ ≤ 1) ∧
      (∃ i₀ : Fin m, lam i₀ = 1) := by
  let A : Matrix (Fin m) (Fin m) ℂ := N.map Complex.ofReal
  obtain ⟨U, T, hUH_U, hU_UH, hT_ut, hT_eq⟩ := exists_schur_triangularization m A
  refine ⟨fun i => T i i, ?_, ?_, ?_, ?_⟩
  · intro k
    have hpow_map : (N ^ k).map Complex.ofReal = A ^ k := by
      induction k with
      | zero => ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
      | succ k ih =>
        rw [_root_.pow_succ, _root_.pow_succ, ← ih]
        ext i j; simp [A, Matrix.mul_apply]
    have htr_map : ((N ^ k).trace : ℂ) = (A ^ k).trace := by
      rw [← hpow_map]; simp [Matrix.trace]
    rw [htr_map]
    have htr_conj : (A ^ k).trace = (T ^ k).trace := by
      rw [← hT_eq, unitary_conj_pow hU_UH hUH_U k, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        hU_UH, Matrix.one_mul]
    rw [htr_conj, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => (upperTriangular_pow hT_ut k).2 i
  · have hdiag_le : ∑ i : Fin m, ‖T i i‖ ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖T i j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (fun j _ => sq_nonneg ‖T i j‖) (Finset.mem_univ i)
    have hfrob_T : ((Tᴴ * T).trace).re = ∑ j : Fin m, ∑ i : Fin m, ‖T i j‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [show (star (T i j) * T i j).re = Complex.normSq (T i j) by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re],
        Complex.normSq_eq_norm_sq]
    have hfrob_A : ((Aᴴ * A).trace).re = ∑ j : Fin m, ∑ i : Fin m, (N i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, A, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp [sq]
    have htr_eq : (Tᴴ * T).trace = (Aᴴ * A).trace := by
      rw [← hT_eq]
      have h1 : (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) = Uᴴ * (Aᴴ * A) * U := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        calc Uᴴ * (Aᴴ * (U * (Uᴴ * (A * U))))
            = Uᴴ * (Aᴴ * ((U * Uᴴ) * (A * U))) := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * (Aᴴ * (A * U)) := by rw [hU_UH, Matrix.one_mul]
      rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_UH, Matrix.one_mul]
    calc ∑ i, ‖T i i‖ ^ 2 ≤ ∑ i, ∑ j, ‖T i j‖ ^ 2 := hdiag_le
      _ = ∑ j, ∑ i, ‖T i j‖ ^ 2 := Finset.sum_comm
      _ = ((Tᴴ * T).trace).re := hfrob_T.symm
      _ = ((Aᴴ * A).trace).re := by rw [htr_eq]
      _ = ∑ j, ∑ i, (N i j) ^ 2 := hfrob_A
      _ = ∑ i, ∑ j, (N i j) ^ 2 := Finset.sum_comm
  · intro i
    have hdetT : (T - (T i i) • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 := by
      have hut : ∀ a b : Fin m, b < a →
          (T - (T i i) • (1 : Matrix (Fin m) (Fin m) ℂ)) a b = 0 := by
        intro a b hba
        simp [ne_of_gt hba, hT_ut a b hba]
      rw [det_upperTriangular_eq_prod hut]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hdetA : (A - (T i i) • (1 : Matrix (Fin m) (Fin m) ℂ)).det = 0 := by
      have hconj : Uᴴ * (A - (T i i) • 1) * U = T - (T i i) • 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hT_eq, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hUH_U]
      have hdetU : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, hUH_U, Matrix.det_one]
      have h1 := congrArg Matrix.det hconj
      rw [Matrix.det_mul, Matrix.det_mul, hdetT] at h1
      have h2 : (Uᴴ.det * U.det) * (A - (T i i) • 1).det = 0 := by
        calc (Uᴴ.det * U.det) * (A - (T i i) • 1).det
            = Uᴴ.det * (A - (T i i) • 1).det * U.det := by ring
          _ = 0 := h1
      rwa [hdetU, one_mul] at h2
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetA
    have hAv : A *ᵥ v = (T i i) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
      exact hv_eq
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) hne
    have hv0_pos : 0 < ‖v i₀‖ := by
      by_contra hle
      push Not at hle
      apply hv_ne
      funext j
      have h0 : ‖v j‖ = 0 :=
        le_antisymm ((hi₀_max j (Finset.mem_univ j)).trans hle) (norm_nonneg _)
      exact norm_eq_zero.mp h0
    have hAv_i : (A *ᵥ v) i₀ = T i i * v i₀ := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hAv i₀
    have hbound : ‖T i i‖ * ‖v i₀‖ ≤ ‖v i₀‖ := by
      calc ‖T i i‖ * ‖v i₀‖ = ‖(T i i) * v i₀‖ := (norm_mul _ _).symm
        _ = ‖(A *ᵥ v) i₀‖ := by rw [hAv_i]
        _ = ‖∑ j : Fin m, (N i₀ j : ℂ) * v j‖ := by rfl
        _ ≤ ∑ j : Fin m, ‖(N i₀ j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j : Fin m, N i₀ j * ‖v j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn i₀ j)]
        _ ≤ ∑ j : Fin m, N i₀ j * ‖v i₀‖ :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j)) (hnn i₀ j)
        _ = (∑ j : Fin m, N i₀ j) * ‖v i₀‖ := (Finset.sum_mul ..).symm
        _ = ‖v i₀‖ := by rw [hrow i₀, one_mul]
    nlinarith
  · have hA1 : (A - 1) *ᵥ (fun _ : Fin m => (1 : ℂ)) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, A, Matrix.map_apply,
        mul_one, ← Complex.ofReal_sum, hrow i, Complex.ofReal_one, sub_self]
    have hdetA : (A - 1).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun _ => 1, fun h => by
        have := congrFun h ⟨0, by omega⟩; norm_num at this, hA1⟩
    have hconj : Uᴴ * (A - 1) * U = T - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hT_eq, Matrix.mul_one, hUH_U]
    have hdetT : (T - 1).det = 0 := by
      rw [← hconj, Matrix.det_mul, Matrix.det_mul, hdetA, mul_zero, zero_mul]
    have hut : ∀ a b : Fin m, b < a → (T - 1) a b = 0 := by
      intro a b hba; simp [ne_of_gt hba, hT_ut a b hba]
    rw [det_upperTriangular_eq_prod hut, Finset.prod_eq_zero_iff] at hdetT
    obtain ⟨i₀, _, hi₀⟩ := hdetT
    exact ⟨i₀, sub_eq_zero.mp (by simpa using hi₀)⟩

private lemma norm_geom_sum_sq_eq {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) :
    ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 =
      (k + 1 : ℝ) + 2 * (∑ s ∈ Finset.Ico 1 (k + 1), ((k + 1 - s : ℝ) : ℂ) * u ^ s).re := by
  have hu_mul : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hupow_conj : ∀ a b : ℕ, a ≤ b → u ^ b * star (u ^ a) = u ^ (b - a) := by
    intro a b hab
    induction a generalizing b with
    | zero => simp
    | succ a ih =>
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have hab' : a ≤ b' := by omega
      rw [_root_.pow_succ, _root_.pow_succ, star_mul, show b' + 1 - (a + 1) = b' - a by omega]
      calc u ^ b' * u * (star u * star (u ^ a))
          = u ^ b' * (u * star u) * star (u ^ a) := by ring
        _ = u ^ b' * star (u ^ a) := by rw [hu_mul, mul_one]
        _ = u ^ (b' - a) := ih b' hab'
  have hnorm_eq : ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 =
      ((∑ j₁ ∈ Finset.range (k + 1), u ^ j₁) *
        star (∑ j₂ ∈ Finset.range (k + 1), u ^ j₂)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hnorm_eq, Complex.star_def, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Complex.star_def]
  rw [Complex.re_sum]
  simp_rw [Complex.re_sum]
  clear hnorm_eq
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∑ j₁ ∈ Finset.range (k + 2), ∑ j₂ ∈ Finset.range (k + 2),
        (u ^ j₁ * star (u ^ j₂)).re =
        (∑ j₁ ∈ Finset.range (k + 1), ∑ j₂ ∈ Finset.range (k + 1), (u ^ j₁ * star (u ^ j₂)).re) +
        (u ^ (k + 1) * star (u ^ (k + 1))).re +
        (∑ j ∈ Finset.range (k + 1), (u ^ (k + 1) * star (u ^ j)).re) +
        (∑ j ∈ Finset.range (k + 1), (u ^ j * star (u ^ (k + 1))).re) := by
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib]
      ring
    rw [hsplit, ih]
    have hdiag : (u ^ (k + 1) * star (u ^ (k + 1))).re = 1 := by
      rw [hupow_conj (k + 1) (k + 1) le_rfl]; simp
    have hsym : ∀ j ∈ Finset.range (k + 1),
        (u ^ j * star (u ^ (k + 1))).re = (u ^ (k + 1) * star (u ^ j)).re := by
      intro j _
      have hst := Complex.conj_re (u ^ (k + 1) * star (u ^ j))
      simpa [Complex.star_def, mul_comm] using hst
    have hcross : ∑ j ∈ Finset.range (k + 1), (u ^ (k + 1) * star (u ^ j)).re =
        ∑ s ∈ Finset.Ico 1 (k + 2), (u ^ s).re := by
      refine Finset.sum_bij (fun j _ => k + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
      · intro s hs; rw [Finset.mem_Ico] at hs
        exact ⟨k + 1 - s, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_range] at hj; rw [hupow_conj j (k + 1) (by omega)]
    rw [hdiag, Finset.sum_congr rfl hsym, hcross]
    have hrhs : (∑ s ∈ Finset.Ico 1 (k + 2), (((k + 1 + 1 : ℕ) - s : ℝ) : ℂ) * u ^ s).re =
        (∑ s ∈ Finset.Ico 1 (k + 1), ((k + 1 - s : ℝ) : ℂ) * u ^ s).re +
        ∑ s ∈ Finset.Ico 1 (k + 2), (u ^ s).re := by
      rw [Complex.re_sum, Complex.re_sum]
      rw [show Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) by
            ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hterm : ∀ s ∈ Finset.Ico 1 (k + 1),
          ((((k + 1 + 1 : ℕ) - s : ℝ) : ℂ) * u ^ s).re =
          (((k + 1 - s : ℝ) : ℂ) * u ^ s).re + (u ^ s).re := by
        intro s _
        have h1 : (((k + 1 + 1 : ℕ) - s : ℝ) : ℂ) = ((k + 1 - s : ℝ) : ℂ) + 1 := by
          push_cast; ring
        rw [h1, add_mul, one_mul, Complex.add_re]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hlast : ((((k + 1 + 1 : ℕ) - (k + 1 : ℕ) : ℝ) : ℂ) * u ^ (k + 1)).re =
          (u ^ (k + 1)).re := by
        have h1 : ((k + 1 + 1 : ℕ) - (k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
        rw [h1, Complex.ofReal_one, one_mul]
      rw [hlast]; ring
    rw [Complex.re_sum, Complex.re_sum] at hrhs
    push_cast at hrhs ⊢
    linarith

private lemma second_diff_weighted_sum (b : ℕ → ℝ) (N : ℕ) (hN : ∀ k ≥ N, b k = 0) :
    ∑ m ∈ Finset.range N, ((m + 1 : ℝ) * (b m - 2 * b (m + 1) + b (m + 2))) = b 0 := by
  induction N generalizing b with
  | zero => simp [hN 0 le_rfl]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have hshift := ih (fun m => b (m + 1)) (fun k hk => hN (k + 1) (by omega))
    have hsplit : ∑ m ∈ Finset.range N, (((m + 1 : ℕ) + 1 : ℝ) *
        (b (m + 1) - 2 * b (m + 2) + b (m + 3))) =
        (∑ m ∈ Finset.range N, ((m + 1 : ℝ) * (b (m + 1) - 2 * b (m + 2) + b (m + 3)))) +
        (∑ m ∈ Finset.range N, (b (m + 1) - 2 * b (m + 2) + b (m + 3))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by push_cast; ring
    have htele : ∑ m ∈ Finset.range N, (b (m + 1) - 2 * b (m + 2) + b (m + 3)) =
        b 1 - b 2 := by
      have haux : ∀ M : ℕ, ∑ m ∈ Finset.range M, (b (m + 1) - 2 * b (m + 2) + b (m + 3)) =
          (b 1 - b 2) - (b (M + 1) - b (M + 2)) := by
        intro M
        induction M with
        | zero => simp
        | succ M ihm => rw [Finset.sum_range_succ, ihm]; ring
      rw [haux N, hN (N + 1) (by omega), hN (N + 2) (by omega)]; ring
    rw [hsplit, hshift, htele]
    simp only [Nat.cast_zero, zero_add, one_mul]
    ring

/-- Algebraic Fejér kernel lower bound: for every `z : ℂ` with `‖z‖ ≤ 1` and `L ≥ 2`,
`-(‖z‖^2) ≤ Re ∑_{s=1}^{L-1} (1 - s / L) z^{2s}`. -/
lemma fejer_sum_lower_bound {z : ℂ} (hz : ‖z‖ ≤ 1) {L : ℕ} (hL : 2 ≤ L) :
    -(‖z‖ ^ 2) ≤
      (∑ s ∈ Finset.Ico 1 L, ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * z ^ (2 * s)).re := by
  by_cases hz0 : z = 0
  · subst hz0
    have hsum0 : ∑ s ∈ Finset.Ico 1 L,
        ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * (0 : ℂ) ^ (2 * s) = 0 :=
      Finset.sum_eq_zero fun s hs => by
        have hs1 : 2 * s ≠ 0 := by have := (Finset.mem_Ico.mp hs).1; omega
        simp [zero_pow hs1]
    rw [hsum0]; simp
  · set r : ℝ := ‖z‖ ^ 2
    have hr_pos : 0 < r := sq_pos_of_pos (norm_pos_iff.mpr hz0)
    have hr_le : r ≤ 1 := by nlinarith [norm_nonneg z]
    let u : ℂ := z ^ 2 / (r : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, r]
      exact div_self hr_pos.ne'
    have hz_pow : ∀ s : ℕ, z ^ (2 * s) = ((r ^ s : ℝ) : ℂ) * u ^ s := by
      intro s
      rw [pow_mul]
      have h1 : z ^ 2 = (r : ℂ) * u := by
        dsimp only [u]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      rw [h1, mul_pow, ← Complex.ofReal_pow]
    let a : ℕ → ℝ := fun s => if s < L then (1 - (s : ℝ) / (L : ℝ)) * r ^ s else 0
    have ha_zero : ∀ s ≥ L, a s = 0 := fun s hs => by simp [a, not_lt.mpr hs]
    let c : ℕ → ℝ := fun k => a k - 2 * a (k + 1) + a (k + 2)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hident : ∑ k ∈ Finset.range L, c k * ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 =
        1 + 2 * (∑ s ∈ Finset.Ico 1 L, (a s : ℂ) * u ^ s).re := by
      have hterm_split : ∀ k : ℕ,
          c k * ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 =
          c k * (k + 1 : ℝ) +
          c k * (2 * (∑ s ∈ Finset.Ico 1 (k + 1), ((k + 1 - s : ℝ) : ℂ) * u ^ s).re) := fun k => by
        rw [norm_geom_sum_sq_eq hu_norm k, mul_add]
      simp_rw [hterm_split, Finset.sum_add_distrib]
      have hpart1 : ∑ k ∈ Finset.range L, c k * (k + 1 : ℝ) = 1 := by
        have h := second_diff_weighted_sum a L ha_zero
        have h1 : a 0 = 1 := by simp [a, show 0 < L by omega]
        rw [h1] at h
        simpa [c, mul_comm] using h
      have hpart2 : ∑ k ∈ Finset.range L,
          c k * (2 * (∑ s ∈ Finset.Ico 1 (k + 1), ((k + 1 - s : ℝ) : ℂ) * u ^ s).re) =
          2 * (∑ s ∈ Finset.Ico 1 L, (a s : ℂ) * u ^ s).re := by
        simp_rw [Complex.re_sum, Complex.re_ofReal_mul, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc,
          ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        have hswap : ∑ k ∈ Finset.range L, ∑ s ∈ Finset.Ico 1 (k + 1),
            c k * ((k + 1 - s : ℝ) * (u ^ s).re) =
            ∑ s ∈ Finset.Ico 1 L, ∑ k ∈ Finset.Ico s L,
              c k * ((k + 1 - s : ℝ) * (u ^ s).re) := by
          trans ∑ k ∈ Finset.range L, ∑ s ∈ Finset.Ico 1 L,
              if s ≤ k then c k * ((k + 1 - s : ℝ) * (u ^ s).re) else 0
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext s; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [Finset.mem_Ico] at hs
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext k; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
        rw [hswap]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_Ico] at hs
        have hreindex : ∑ k ∈ Finset.Ico s L, c k * ((k + 1 - s : ℝ) * (u ^ s).re) =
            (∑ m ∈ Finset.range (L - s), ((m + 1 : ℝ) * c (s + m))) * (u ^ s).re := by
          rw [Finset.sum_mul]
          refine Finset.sum_bij (fun k _ => k - s) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro k₁ h₁ k₂ h₂ heq; rw [Finset.mem_Ico] at h₁ h₂; omega
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨s + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Ico] at hk
            have h1 : s + (k - s) = k := by omega
            have h2 : ((k - s : ℕ) : ℝ) + 1 = (k : ℝ) + 1 - (s : ℝ) := by
              rw [Nat.cast_sub hk.1]; ring
            rw [h1, h2]; ring
        rw [hreindex]
        have hsd := second_diff_weighted_sum (fun m => a (s + m)) (L - s)
          (fun m hm => ha_zero (s + m) (by omega))
        have heq_c : ∀ m, c (s + m) = a (s + m) - 2 * a (s + (m + 1)) + a (s + (m + 2)) := by
          intro m; simp only [c, add_assoc]
        simp_rw [heq_c]
        rw [hsd, add_zero]
      rw [hpart1, hpart2]
    have hc0 : 1 - 2 * r ≤ c 0 := by
      have ha0 : a 0 = 1 := by simp [a, show 0 < L by omega]
      have ha1 : a 1 = (1 - 1 / (L : ℝ)) * r := by simp [a, show 1 < L by omega]
      have ha2_nn : 0 ≤ a 2 := by
        dsimp only [a]; split_ifs with h2
        · have : (2 : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast h2.le)
          exact mul_nonneg (by linarith) (pow_nonneg hr_pos.le 2)
        · exact le_rfl
      have hdiv_nn : 0 ≤ 1 / (L : ℝ) := by positivity
      dsimp only [c]; rw [ha0, ha1]
      nlinarith
    have hck_nn : ∀ k ∈ Finset.Ico 1 L, 0 ≤ c k := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      by_cases hlast : k = L - 1
      · subst hlast
        have ha1 : a (L - 1 + 1) = 0 := ha_zero _ (by omega)
        have ha2 : a (L - 1 + 2) = 0 := ha_zero _ (by omega)
        have ha0 : 0 ≤ a (L - 1) := by
          have hltL : L - 1 < L := by omega
          simp only [a, hltL, ↓reduceIte]
          have : ((L - 1 : ℕ) : ℝ) / (L : ℝ) ≤ 1 :=
            (div_le_one hL_pos).mpr (by exact_mod_cast Nat.sub_le L 1)
          exact mul_nonneg (by linarith) (pow_nonneg hr_pos.le _)
        dsimp only [c]; linarith
      · have hk_lt : k + 1 < L := by omega
        have ha_k : a k = (1 - (k : ℝ) / (L : ℝ)) * r ^ k := by simp [a, hk.2]
        have ha_k1 : a (k + 1) = (1 - ((k + 1 : ℕ) : ℝ) / (L : ℝ)) * r ^ (k + 1) := by
          simp [a, hk_lt]
        have ha_k2 : a (k + 2) = (1 - ((k + 2 : ℕ) : ℝ) / (L : ℝ)) * r ^ (k + 2) := by
          by_cases hk2 : k + 2 < L
          · simp [a, hk2]
          · have hEq : k + 2 = L := by omega
            simp only [a, hk2, ↓reduceIte]
            rw [hEq, div_self hL_pos.ne', sub_self, zero_mul]
        have hfactor : c k = r ^ k * ((1 - r) ^ 2 * (1 - ((k : ℝ) + 1) / (L : ℝ)) +
            (1 - r ^ 2) / (L : ℝ)) := by
          dsimp only [c]; rw [ha_k, ha_k1, ha_k2]; push_cast
          field_simp [hL_pos.ne']; ring
        rw [hfactor]
        have h1 : 0 ≤ 1 - ((k : ℝ) + 1) / (L : ℝ) := by
          have : ((k : ℝ) + 1) / (L : ℝ) ≤ 1 :=
            (div_le_one hL_pos).mpr (by exact_mod_cast hk_lt.le)
          linarith
        have h2 : 0 ≤ (1 - r ^ 2) / (L : ℝ) := div_nonneg (by nlinarith) hL_pos.le
        exact mul_nonneg (pow_nonneg hr_pos.le k) (add_nonneg (mul_nonneg (sq_nonneg _) h1) h2)
    have hsum_ge : 1 - 2 * r ≤
        ∑ k ∈ Finset.range L, c k * ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 := by
      rw [show Finset.range L = insert 0 (Finset.Ico 1 L) by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega]
      rw [Finset.sum_insert (by simp)]
      have hrest : 0 ≤ ∑ k ∈ Finset.Ico 1 L, c k * ‖∑ j ∈ Finset.range (k + 1), u ^ j‖ ^ 2 :=
        Finset.sum_nonneg fun k hk => mul_nonneg (hck_nn k hk) (sq_nonneg _)
      have h0 : ‖∑ j ∈ Finset.range (0 + 1), u ^ j‖ ^ 2 = 1 := by simp
      rw [h0, mul_one]
      linarith
    have hsum_eq : ∑ s ∈ Finset.Ico 1 L, (a s : ℂ) * u ^ s =
        ∑ s ∈ Finset.Ico 1 L, ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * z ^ (2 * s) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsL : s < L := (Finset.mem_Ico.mp hs).2
      simp only [a, hsL, ↓reduceIte, hz_pow s]
      push_cast; ring
    rw [hident, hsum_eq] at hsum_ge
    linarith

/-- Cyclic successor on `Fin t` (for `1 ≤ t`). -/
def nextFin {t : ℕ} (ht : 1 ≤ t) (i : Fin t) : Fin t :=
  ⟨(i.val + 1) % t, Nat.mod_lt _ (by omega)⟩

lemma nextFin_val {t : ℕ} (ht : 1 ≤ t) (i : Fin t) :
    (nextFin ht i).val = (i.val + 1) % t := by rfl

private lemma matrix_pow_apply_eq_sum_walks {m : ℕ} (N : Matrix (Fin m) (Fin m) ℝ) :
    ∀ (t : ℕ) (u v : Fin m),
      (N ^ (t + 1)) u v =
        ∑ p : Fin t → Fin m,
          N u (if h : t = 0 then v else p ⟨0, Nat.pos_of_ne_zero h⟩) *
            ∏ i : Fin t, N (p i) (if h : i.val + 1 < t then p ⟨i.val + 1, h⟩ else v)
  | 0, u, v => by simp
  | t + 1, u, v => by
    rw [_root_.pow_succ', Matrix.mul_apply]
    simp_rw [matrix_pow_apply_eq_sum_walks N t, Finset.mul_sum]
    let e : (Fin m × (Fin t → Fin m)) ≃ (Fin (t + 1) → Fin m) :=
      { toFun := fun ⟨x, p'⟩ => Fin.cons x p'
        invFun := fun p => (p 0, fun i => p i.succ)
        left_inv := fun ⟨x, p'⟩ => by ext <;> simp
        right_inv := fun p => by
          funext i; refine Fin.cases ?_ (fun i' => ?_) i <;> simp }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨x, y⟩ => ?_
    rw [Fin.prod_univ_succ]
    simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    have h0 : (if h : (0 : Fin (t + 1)).val + 1 < t + 1 then
          (Fin.cons x y : Fin (t + 1) → Fin m) ⟨(0 : Fin (t + 1)).val + 1, h⟩ else v) =
        (if h : t = 0 then v else y ⟨0, Nat.pos_of_ne_zero h⟩) := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · have hlt : (0 : Fin (t + 1)).val + 1 < t + 1 := by dsimp; omega
        simp only [hlt, ↓reduceDIte, ht0]
        rfl
    have hfirst : (if h : t + 1 = 0 then v else
        (Fin.cons x y : Fin (t + 1) → Fin m) ⟨0, Nat.pos_of_ne_zero h⟩) = x := by
      simp
    rw [hfirst, h0]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.val + 1 < t
    · have hi' : i.succ.val + 1 < t + 1 := by simp; omega
      simp only [hi, hi', ↓reduceDIte]
      rfl
    · simp [hi]

private lemma matrix_trace_pow_eq_sum_closed_walks {m t : ℕ} (ht : 2 ≤ t)
    (N : Matrix (Fin m) (Fin m) ℝ) :
    (N ^ t).trace =
      ∑ w : Fin t → Fin m, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) := by
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  rw [Matrix.trace]
  have hrow : ∀ u : Fin m, (N ^ (r + 1)) u u =
      ∑ p : Fin r → Fin m,
        N u (if h : r = 0 then u else p ⟨0, Nat.pos_of_ne_zero h⟩) *
          ∏ i : Fin r, N (p i) (if h : i.val + 1 < r then p ⟨i.val + 1, h⟩ else u) :=
    fun u => matrix_pow_apply_eq_sum_walks N r u u
  simp_rw [Matrix.diag_apply, hrow]
  let e : (Fin m × (Fin r → Fin m)) ≃ (Fin (r + 1) → Fin m) :=
    { toFun := fun ⟨u, p⟩ => Fin.cons u p
      invFun := fun w => (w 0, fun i => w i.succ)
      left_inv := fun ⟨u, p⟩ => by ext <;> simp
      right_inv := fun w => by
        funext i; refine Fin.cases ?_ (fun i' => ?_) i <;> simp }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨u, p⟩ => ?_
  rw [Fin.prod_univ_succ]
  have hr_pos : 0 < r := by omega
  have hr_ne : r ≠ 0 := by omega
  simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, hr_ne, ↓reduceDIte]
  have hnext0 : nextFin (by omega) (0 : Fin (r + 1)) = (⟨0, hr_pos⟩ : Fin r).succ := by
    ext; simp [nextFin, Nat.mod_eq_of_lt (show 1 < r + 1 by omega)]
  rw [hnext0, Fin.cons_succ]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i.val + 1 < r
  · have hni : nextFin (by omega) i.succ = (⟨i.val + 1, hi⟩ : Fin r).succ := by
      ext; simp [nextFin, Nat.mod_eq_of_lt (show i.val + 1 + 1 < r + 1 by omega)]
    simp only [hi, ↓reduceDIte, hni, Fin.cons_succ]
  · have hi_eq : i.val + 1 = r := by omega
    have hni : nextFin (by omega) i.succ = 0 := by
      ext; simp [nextFin, hi_eq]
    simp only [hi, ↓reduceDIte, hni, Fin.cons_zero]

private lemma rowStochastic_pow_entry_le {m : ℕ} {N : Matrix (Fin m) (Fin m) ℝ} {M : ℝ}
    (hnn : ∀ i j, 0 ≤ N i j) (hrow : ∀ i, ∑ j, N i j = 1) (hM : ∀ i j, N i j ≤ M) :
    ∀ a : ℕ, 1 ≤ a → ∀ i j : Fin m, (N ^ a) i j ≤ M
  | 0, ha => absurd ha (by omega)
  | 1, _ => fun i j => by simpa using hM i j
  | a + 2, _ => fun i j => by
    rw [_root_.pow_succ', Matrix.mul_apply]
    calc ∑ l : Fin m, N i l * (N ^ (a + 1)) l j
        ≤ ∑ l : Fin m, N i l * M :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (rowStochastic_pow_entry_le hnn hrow hM (a + 1)
              (by omega) l j) (hnn i l)
      _ = (∑ l : Fin m, N i l) * M := (Finset.sum_mul ..).symm
      _ = M := by rw [hrow i, one_mul]

private lemma closed_walks_fixed_repeat_eq {m t : ℕ} (ht : 2 ≤ t)
    (N : Matrix (Fin m) (Fin m) ℝ) {a b : Fin t} (hab : a < b) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin m => w a = w b),
        ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) =
      ∑ u : Fin m, (N ^ (b.val - a.val)) u u * (N ^ (t - (b.val - a.val))) u u := by
  classical
  set d₁ : ℕ := b.val - a.val
  set d₂ : ℕ := t - d₁
  have hd₁ : 1 ≤ d₁ := by omega
  have hd₂ : 1 ≤ d₂ := by omega
  have hdt : d₁ + d₂ = t := by omega
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, d₁ = r₁ + 1 := ⟨d₁ - 1, by omega⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, d₂ = r₂ + 1 := ⟨d₂ - 1, by omega⟩
  let shift (j : Fin t) : Fin t := ⟨(a.val + j.val) % t, Nat.mod_lt _ (by omega)⟩
  let shiftInv (i : Fin t) : Fin t := ⟨(i.val + t - a.val) % t, Nat.mod_lt _ (by omega)⟩
  let hshift_eq : Equiv.Perm (Fin t) :=
    { toFun := shift
      invFun := shiftInv
      left_inv := fun j => by
        ext; dsimp [shift, shiftInv]
        have hj := j.isLt; have ha := a.isLt
        by_cases h : a.val + j.val < t
        · rw [Nat.mod_eq_of_lt h, show a.val + j.val + t - a.val = j.val + t by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · rw [show (a.val + j.val) % t = a.val + j.val - t by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
            show a.val + j.val - t + t - a.val = j.val by omega, Nat.mod_eq_of_lt hj]
      right_inv := fun i => by
        ext; dsimp [shift, shiftInv]
        have hi := i.isLt; have ha := a.isLt
        by_cases h : a.val ≤ i.val
        · rw [show i.val + t - a.val = (i.val - a.val) + t by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show i.val - a.val < t by omega),
            show a.val + (i.val - a.val) = i.val by omega, Nat.mod_eq_of_lt hi]
        · rw [Nat.mod_eq_of_lt (show i.val + t - a.val < t by omega),
            show a.val + (i.val + t - a.val) = i.val + t by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  have hnext_shift : ∀ j : Fin t,
      nextFin (by omega) (hshift_eq j) = hshift_eq (nextFin (by omega) j) := by
    intro j; ext
    simp only [nextFin, hshift_eq, Equiv.coe_fn_mk, shift]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]
  let toW (x : Fin m × (Fin r₁ → Fin m) × (Fin r₂ → Fin m)) : Fin t → Fin m := fun i =>
    let j := hshift_eq.symm i
    if hj0 : j.val = 0 then x.1
    else if hj1 : j.val < d₁ then x.2.1 ⟨j.val - 1, by omega⟩
    else if hj2 : j.val = d₁ then x.1
    else x.2.2 ⟨j.val - d₁ - 1, by omega⟩
  have htoW_shift : ∀ x (j : Fin t), toW x (hshift_eq j) =
      if hj0 : j.val = 0 then x.1
      else if hj1 : j.val < d₁ then x.2.1 ⟨j.val - 1, by omega⟩
      else if hj2 : j.val = d₁ then x.1
      else x.2.2 ⟨j.val - d₁ - 1, by omega⟩ := by
    intro x j; simp only [toW, Equiv.symm_apply_apply]
  have hshift_0 : hshift_eq ⟨0, by omega⟩ = a := by
    ext; simp [hshift_eq, shift, Nat.mod_eq_of_lt a.isLt]
  have hshift_d1 : hshift_eq ⟨d₁, by omega⟩ = b := by
    ext; simp [hshift_eq, shift, d₁, show a.val + (b.val - a.val) = b.val by omega,
      Nat.mod_eq_of_lt b.isLt]
  let term1 (u : Fin m) (p1 : Fin r₁ → Fin m) : ℝ :=
    N u (if h : r₁ = 0 then u else p1 ⟨0, Nat.pos_of_ne_zero h⟩) *
      ∏ i : Fin r₁, N (p1 i) (if h : i.val + 1 < r₁ then p1 ⟨i.val + 1, h⟩ else u)
  let term2 (u : Fin m) (p2 : Fin r₂ → Fin m) : ℝ :=
    N u (if h : r₂ = 0 then u else p2 ⟨0, Nat.pos_of_ne_zero h⟩) *
      ∏ i : Fin r₂, N (p2 i) (if h : i.val + 1 < r₂ then p2 ⟨i.val + 1, h⟩ else u)
  have hsum_rhs : ∑ u : Fin m, (N ^ d₁) u u * (N ^ d₂) u u =
      ∑ x : Fin m × (Fin r₁ → Fin m) × (Fin r₂ → Fin m), term1 x.1 x.2.1 * term2 x.1 x.2.2 := by
    rw [hr₁, hr₂]
    simp_rw [matrix_pow_apply_eq_sum_walks N r₁, matrix_pow_apply_eq_sum_walks N r₂]
    change ∑ u : Fin m, (∑ p1 : Fin r₁ → Fin m, term1 u p1) *
        (∑ p2 : Fin r₂ → Fin m, term2 u p2) = _
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hsum_rhs]
  symm
  refine Finset.sum_bij (fun x _ => toW x) ?_ ?_ ?_ ?_
  · intro x _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hwa : toW x a = x.1 := by rw [← hshift_0, htoW_shift]; simp
    have hwb : toW x b = x.1 := by
      rw [← hshift_d1, htoW_shift]; simp [show d₁ ≠ 0 by omega]
    exact hwa.trans hwb.symm
  · intro x₁ _ x₂ _ heq
    have hu : x₁.1 = x₂.1 := by
      have h := congrFun heq a
      rw [← hshift_0, htoW_shift, htoW_shift] at h; simpa using h
    have hp1 : x₁.2.1 = x₂.2.1 := by
      funext k
      have h := congrFun heq (hshift_eq ⟨k.val + 1, by omega⟩)
      rw [htoW_shift, htoW_shift] at h
      have hne0 : k.val + 1 ≠ 0 := by omega
      have hlt : k.val + 1 < d₁ := by omega
      simp only [hne0, ↓reduceDIte, hlt] at h
      simpa using h
    have hp2 : x₁.2.2 = x₂.2.2 := by
      funext k
      have h := congrFun heq (hshift_eq ⟨d₁ + k.val + 1, by omega⟩)
      rw [htoW_shift, htoW_shift] at h
      have hne0 : d₁ + k.val + 1 ≠ 0 := by omega
      have hnlt : ¬ (d₁ + k.val + 1 < d₁) := by omega
      have hne1 : d₁ + k.val + 1 ≠ d₁ := by omega
      simp only [hne0, ↓reduceDIte, hnlt, hne1] at h
      have hfin : (⟨d₁ + k.val + 1 - d₁ - 1, by omega⟩ : Fin r₂) = k := Fin.ext (by dsimp; omega)
      rwa [hfin] at h
    exact Prod.ext hu (Prod.ext hp1 hp2)
  · intro w hw
    have hwab : w a = w b := (Finset.mem_filter.mp hw).2
    refine ⟨(w a, fun k => w (hshift_eq ⟨k.val + 1, by omega⟩),
        fun k => w (hshift_eq ⟨d₁ + k.val + 1, by omega⟩)), Finset.mem_univ _, ?_⟩
    funext i
    obtain ⟨j, rfl⟩ := hshift_eq.surjective i
    rw [htoW_shift]
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      simp only [hj0, ↓reduceDIte]; rw [hj, hshift_0]
    · by_cases hj1 : j.val < d₁
      · simp only [hj0, ↓reduceDIte, hj1]
        congr 2; ext; dsimp; omega
      · by_cases hj2 : j.val = d₁
        · have hj : j = ⟨d₁, by omega⟩ := Fin.ext hj2
          simp only [hj0, ↓reduceDIte]
          simp only [hj1, ↓reduceDIte]
          simp only [hj2, ↓reduceDIte]
          rw [hwab, ← hshift_d1]
          exact congrArg (fun z => w (hshift_eq z)) hj.symm
        · simp only [hj0, ↓reduceDIte, hj1, hj2]
          congr 2; ext; dsimp; omega
  · intro x _
    let step (j : Fin t) : ℝ :=
      N (toW x (hshift_eq j)) (toW x (hshift_eq (nextFin (by omega) j)))
    rw [← Fintype.prod_equiv hshift_eq step
      (fun i => N (toW x i) (toW x (nextFin (by omega) i)))
      (fun j => by dsimp only [step]; rw [hnext_shift])]
    let S₁ : Finset (Fin t) := Finset.univ.filter fun j => j.val < d₁
    rw [← Finset.prod_mul_prod_compl S₁]
    congr 1
    · let e1 : Fin (r₁ + 1) → Fin t := fun k => ⟨k.val, by omega⟩
      have hS1 : S₁ = Finset.univ.image e1 := by
        ext j; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨k, rfl⟩; dsimp [e1]; omega
      have hprod1 : ∏ i ∈ S₁, step i = ∏ k : Fin (r₁ + 1), step (e1 k) := by
        rw [hS1]
        exact Finset.prod_image fun k₁ _ k₂ _ h => Fin.ext (by
          have := congrArg Fin.val h; simpa [e1] using this)
      rw [hprod1, Fin.prod_univ_succ]
      dsimp only [term1, step]
      congr 1
      · rw [htoW_shift, htoW_shift]
        simp only [e1, Fin.val_zero, ↓reduceDIte]
        by_cases hr10 : r₁ = 0
        · have hnxt : (nextFin (by omega) (⟨0, by omega⟩ : Fin t)).val = d₁ := by
            simp [nextFin, hr₁, hr10, Nat.mod_eq_of_lt (show 1 < t by omega)]
          simp [hr10, hnxt, show d₁ ≠ 0 by omega]
        · have hnxt : (nextFin (by omega) (⟨0, by omega⟩ : Fin t)).val = 1 := by
            simp [nextFin, Nat.mod_eq_of_lt (show 1 < t by omega)]
          have h1lt : 1 < d₁ := by omega
          simp only [hr10, ↓reduceDIte, hnxt, one_ne_zero, h1lt]
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [htoW_shift, htoW_shift]
        have hk0 : (e1 k.succ).val ≠ 0 := by simp [e1]
        have hk1 : (e1 k.succ).val < d₁ := by simp [e1]; omega
        have hkfin : (⟨(e1 k.succ).val - 1, by omega⟩ : Fin r₁) = k := Fin.ext (by simp [e1])
        simp only [hk0, ↓reduceDIte, hk1, hkfin]
        have hnxt : (nextFin (by omega) (e1 k.succ)).val = k.val + 2 := by
          simp [nextFin, e1, Nat.mod_eq_of_lt (show k.val + 1 + 1 < t by omega)]
        by_cases hk2 : k.val + 1 < r₁
        · have hlt : k.val + 2 < d₁ := by omega
          simp only [hk2, ↓reduceDIte, hnxt, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
            hlt]
          rfl
        · have heq : k.val + 2 = d₁ := by omega
          simp only [hk2, ↓reduceDIte, hnxt, heq, show d₁ ≠ 0 by omega, lt_irrefl]
    · let e2 : Fin (r₂ + 1) → Fin t := fun k => ⟨d₁ + k.val, by omega⟩
      have hS2 : S₁ᶜ = Finset.univ.image e2 := by
        ext j; simp only [S₁, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_lt, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val - d₁, by omega⟩, Fin.ext (by dsimp [e2]; omega)⟩
        · rintro ⟨k, rfl⟩; dsimp [e2]; omega
      have hprod2 : ∏ i ∈ S₁ᶜ, step i = ∏ k : Fin (r₂ + 1), step (e2 k) := by
        rw [hS2]
        exact Finset.prod_image fun k₁ _ k₂ _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [e2] at this; omega)
      rw [hprod2, Fin.prod_univ_succ]
      dsimp only [term2, step]
      congr 1
      · rw [htoW_shift, htoW_shift]
        simp only [e2, Fin.val_zero, add_zero, show d₁ ≠ 0 by omega, ↓reduceDIte, lt_irrefl]
        by_cases hr20 : r₂ = 0
        · have hnxt : (nextFin (by omega) (⟨d₁, by omega⟩ : Fin t)).val = 0 := by
            simp [nextFin, show d₁ + 1 = t by omega]
          simp [hr20, hnxt]
        · have hnxt : (nextFin (by omega) (⟨d₁, by omega⟩ : Fin t)).val = d₁ + 1 := by
            simp [nextFin, Nat.mod_eq_of_lt (show d₁ + 1 < t by omega)]
          have hne0 : d₁ + 1 ≠ 0 := by omega
          have hnlt : ¬ (d₁ + 1 < d₁) := by omega
          have hne1 : d₁ + 1 ≠ d₁ := by omega
          simp only [hr20, ↓reduceDIte, hnxt, hne0, hnlt, hne1]
          exact congrArg (N x.1) (congrArg x.2.2 (Fin.ext (by dsimp; omega)))
      · refine Finset.prod_congr rfl fun k _ => ?_
        rw [htoW_shift, htoW_shift]
        have hk0 : (e2 k.succ).val ≠ 0 := by simp [e2]
        have hknlt : ¬ ((e2 k.succ).val < d₁) := by simp [e2]
        have hkne1 : (e2 k.succ).val ≠ d₁ := by simp [e2]
        have hkfin : (⟨(e2 k.succ).val - d₁ - 1, by omega⟩ : Fin r₂) = k :=
          Fin.ext (by simp [e2])
        simp only [hk0, ↓reduceDIte, hknlt, hkne1, hkfin]
        by_cases hk2 : k.val + 1 < r₂
        · have hnxt : (nextFin (by omega) (e2 k.succ)).val = d₁ + k.val + 2 := by
            simp [nextFin, e2, show d₁ + (k.val + 1) + 1 = d₁ + k.val + 2 by omega,
              Nat.mod_eq_of_lt (show d₁ + k.val + 2 < t by omega)]
          have hne0 : d₁ + k.val + 2 ≠ 0 := by omega
          have hnlt : ¬ (d₁ + k.val + 2 < d₁) := by omega
          have hne1 : d₁ + k.val + 2 ≠ d₁ := by omega
          simp only [hk2, ↓reduceDIte, hnxt, hne0, hnlt, hne1]
          exact congrArg (N (x.2.2 k)) (congrArg x.2.2 (Fin.ext (by dsimp; omega)))
        · have hnxt : (nextFin (by omega) (e2 k.succ)).val = 0 := by
            simp [nextFin, e2, show d₁ + (k.val + 1) + 1 = t by omega]
          simp [hk2, hnxt]

/-- Dense digraph simple-cycle counting lemma: every digraph on `Fin m` with minimum out-degree
at least `β m` has an even length `t = 2s` (`2 ≤ t < 2L`) with at least `(1/4) (β m)^t` simple
directed `t`-cycles, provided `4 / β ≤ L` and `48 L^2 / β^2 ≤ m`. -/
theorem exists_many_simple_cycles_of_min_outdeg {m L : ℕ} {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hL_ge : 4 / β ≤ (L : ℝ))
    (hm_ge : 48 * (L : ℝ) ^ 2 / β ^ 2 ≤ (m : ℝ))
    (D : Fin m → Fin m → Prop) [DecidableRel D]
    (hdeg : ∀ u : Fin m, β * (m : ℝ) ≤ ((Finset.univ.filter (D u)).card : ℝ)) :
    ∃ s : ℕ, ∃ hs1 : 1 ≤ s, s < L ∧
      (1 / 4 : ℝ) * (β * (m : ℝ)) ^ (2 * s) ≤
        ((Finset.univ.filter fun w : Fin (2 * s) → Fin m =>
          Function.Injective w ∧
            ∀ i : Fin (2 * s), D (w i) (w (nextFin (by omega : 1 ≤ 2 * s) i))).card : ℝ) := by
  classical
  have hL4 : 4 ≤ L := by
    have h1 : (4 : ℝ) ≤ 4 / β := (le_div_iff₀ hβ0).mpr (by linarith)
    have h2 : (4 : ℝ) ≤ (L : ℝ) := h1.trans hL_ge
    exact_mod_cast h2
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ 48 * (L : ℝ) ^ 2 / β ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hβ0)]
      have hL4R : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
      nlinarith
    have h2 : (1 : ℝ) ≤ (m : ℝ) := h1.trans hm_ge
    exact_mod_cast h2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hβm_pos : 0 < β * (m : ℝ) := mul_pos hβ0 hm_pos
  let deg (u : Fin m) : ℕ := (Finset.univ.filter (D u)).card
  have hdeg_pos : ∀ u : Fin m, (0 : ℝ) < (deg u : ℝ) := fun u => lt_of_lt_of_le hβm_pos (hdeg u)
  let N : Matrix (Fin m) (Fin m) ℝ := fun u v => if D u v then (deg u : ℝ)⁻¹ else 0
  have hN_nn : ∀ u v, 0 ≤ N u v := fun u v => by
    dsimp only [N]; split_ifs
    · exact inv_nonneg.mpr (hdeg_pos u).le
    · exact le_rfl
  have hN_row : ∀ u, ∑ v, N u v = 1 := fun u => by
    simp only [N, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (hdeg_pos u).ne'
  have hN_le : ∀ u v, N u v ≤ (β * (m : ℝ))⁻¹ := fun u v => by
    dsimp only [N]; split_ifs
    · exact inv_anti₀ hβm_pos (hdeg u)
    · positivity
  have hN_frob : ∑ u : Fin m, ∑ v : Fin m, (N u v) ^ 2 ≤ β⁻¹ := by
    have hrow_sq : ∀ u : Fin m, ∑ v : Fin m, (N u v) ^ 2 ≤ (β * (m : ℝ))⁻¹ := fun u => by
      calc ∑ v : Fin m, (N u v) ^ 2
          = ∑ v : Fin m, N u v * N u v := by simp_rw [sq]
        _ ≤ ∑ v : Fin m, N u v * (β * (m : ℝ))⁻¹ :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hN_le u v) (hN_nn u v)
        _ = (∑ v : Fin m, N u v) * (β * (m : ℝ))⁻¹ := (Finset.sum_mul ..).symm
        _ = (β * (m : ℝ))⁻¹ := by rw [hN_row u, one_mul]
    calc ∑ u : Fin m, ∑ v : Fin m, (N u v) ^ 2
        ≤ ∑ _u : Fin m, (β * (m : ℝ))⁻¹ := Finset.sum_le_sum fun u _ => hrow_sq u
      _ = (m : ℝ) * (β * (m : ℝ))⁻¹ := by simp
      _ = β⁻¹ := by field_simp [hm_pos.ne', hβ0.ne']
  obtain ⟨lam, htr_lam, hlam_sq, hlam_le, ⟨i₀, hi₀⟩⟩ :=
    exists_eigenvalues_of_rowStochastic hm1 N hN_nn hN_row
  have hsum_w : ∑ s ∈ Finset.Ico 1 L, (1 - (s : ℝ) / (L : ℝ)) = ((L : ℝ) - 1) / 2 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_s : ∑ s ∈ Finset.Ico 1 L, (s : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ s ∈ Finset.Ico 1 L, s = L * (L - 1) := by
        have h1 : ∑ s ∈ Finset.Ico 1 L, s = ∑ s ∈ Finset.range L, s := by
          rw [show Finset.range L = insert 0 (Finset.Ico 1 L) by
                ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
            Finset.sum_insert (by simp), zero_add]
        rw [h1, mul_comm, Finset.sum_range_id_mul_two]
      have hcast : 2 * ∑ s ∈ Finset.Ico 1 L, (s : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
        have h2 : (2 * ∑ s ∈ Finset.Ico 1 L, s : ℝ) = ((L * (L - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h2
        push_cast at h2 ⊢; linarith
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      ← Finset.sum_div, hsum_s, Nat.cast_sub (by omega)]
    field_simp [hL_pos.ne']; ring
  have hfejer_sum : ((L : ℝ) - 1) / 2 - β⁻¹ ≤
      ∑ s ∈ Finset.Ico 1 L, (1 - (s : ℝ) / (L : ℝ)) * (N ^ (2 * s)).trace := by
    have hrhs : ∑ s ∈ Finset.Ico 1 L, (1 - (s : ℝ) / (L : ℝ)) * (N ^ (2 * s)).trace =
        ∑ i : Fin m, (∑ s ∈ Finset.Ico 1 L,
          ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * (lam i) ^ (2 * s)).re := by
      have h1 : ∀ s ∈ Finset.Ico 1 L,
          (1 - (s : ℝ) / (L : ℝ)) * (N ^ (2 * s)).trace =
          (∑ i : Fin m, ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * (lam i) ^ (2 * s)).re := by
        intro s _
        rw [← Finset.mul_sum, ← htr_lam (2 * s)]
        have hc : ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * ((N ^ (2 * s)).trace : ℂ) =
            (((1 - (s : ℝ) / (L : ℝ)) * (N ^ (2 * s)).trace : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.ofReal_re]
      rw [Finset.sum_congr rfl h1]
      simp_rw [Complex.re_sum]
      exact Finset.sum_comm
    rw [hrhs]
    have hsplit : ∑ i : Fin m, (∑ s ∈ Finset.Ico 1 L,
          ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * (lam i) ^ (2 * s)).re =
        (∑ s ∈ Finset.Ico 1 L, ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * (lam i₀) ^ (2 * s)).re +
        ∑ i ∈ Finset.univ.erase i₀, (∑ s ∈ Finset.Ico 1 L,
          ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * (lam i) ^ (2 * s)).re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [hsplit]
    have hi0_val : (∑ s ∈ Finset.Ico 1 L,
        ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * (lam i₀) ^ (2 * s)).re = ((L : ℝ) - 1) / 2 := by
      rw [Complex.re_sum]
      have hre : ∀ s : ℕ, (((1 - (s : ℝ) / (L : ℝ)) : ℂ) * (lam i₀) ^ (2 * s)).re =
          1 - (s : ℝ) / (L : ℝ) := fun s => by
        rw [hi₀, one_pow, mul_one]
        simp
      simp_rw [hre]
      exact hsum_w
    have hrest : -(∑ i ∈ Finset.univ.erase i₀, ‖lam i‖ ^ 2) ≤
        ∑ i ∈ Finset.univ.erase i₀, (∑ s ∈ Finset.Ico 1 L,
          ((1 - (s : ℝ) / (L : ℝ)) : ℂ) * (lam i) ^ (2 * s)).re := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => fejer_sum_lower_bound (hlam_le i) (by omega)
    have hsq_sub : ∑ i ∈ Finset.univ.erase i₀, ‖lam i‖ ^ 2 ≤ β⁻¹ := by
      calc ∑ i ∈ Finset.univ.erase i₀, ‖lam i‖ ^ 2
          ≤ ∑ i : Fin m, ‖lam i‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
        _ ≤ ∑ u, ∑ v, (N u v) ^ 2 := hlam_sq
        _ ≤ β⁻¹ := hN_frob
    linarith
  have hex_s : ∃ s ∈ Finset.Ico 1 L, (1 / 3 : ℝ) ≤ (N ^ (2 * s)).trace := by
    by_contra hall
    push Not at hall
    have hlt : ∑ s ∈ Finset.Ico 1 L, (1 - (s : ℝ) / (L : ℝ)) * (N ^ (2 * s)).trace <
        (1 / 3 : ℝ) * (((L : ℝ) - 1) / 2) := by
      calc ∑ s ∈ Finset.Ico 1 L, (1 - (s : ℝ) / (L : ℝ)) * (N ^ (2 * s)).trace
          < ∑ s ∈ Finset.Ico 1 L, (1 - (s : ℝ) / (L : ℝ)) * (1 / 3 : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
              fun s hs => ?_
            have hsL : (s : ℝ) < (L : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hs).2
            have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
            have hw_pos : 0 < 1 - (s : ℝ) / (L : ℝ) :=
              sub_pos.mpr ((div_lt_one hL_pos).mpr hsL)
            exact mul_lt_mul_of_pos_left (hall s hs) hw_pos
        _ = (1 / 3 : ℝ) * (((L : ℝ) - 1) / 2) := by
            rw [← Finset.sum_mul, hsum_w, mul_comm]
    have hL4R : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    have hinv_le : β⁻¹ ≤ (L : ℝ) / 4 := by
      have h1 : 4 * β⁻¹ ≤ (L : ℝ) := by simpa [div_eq_mul_inv] using hL_ge
      linarith
    linarith
  obtain ⟨s, hs, htr_ge⟩ := hex_s
  have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
  have hsL : s < L := (Finset.mem_Ico.mp hs).2
  refine ⟨s, hs1, hsL, ?_⟩
  set t := 2 * s
  have ht2 : 2 ≤ t := by omega
  have htL : t ≤ 2 * L := by omega
  rw [matrix_trace_pow_eq_sum_closed_walks ht2 N] at htr_ge
  let InjW : Finset (Fin t → Fin m) := Finset.univ.filter fun w => Function.Injective w
  let NonInjW : Finset (Fin t → Fin m) := Finset.univ.filter fun w => ¬ Function.Injective w
  have hsplit_w : ∑ w : Fin t → Fin m, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) =
      (∑ w ∈ InjW, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i))) +
      (∑ w ∈ NonInjW, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i))) := by
    have hdisj : Disjoint InjW NonInjW := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hun : InjW ∪ NonInjW = Finset.univ := by
      ext w; simp [InjW, NonInjW, em]
    rw [← Finset.sum_union hdisj, hun]
  let Pairs : Finset (Fin t × Fin t) := Finset.univ.filter fun p => p.1 < p.2
  have hcov_ni : NonInjW ⊆ Pairs.biUnion fun p =>
      Finset.univ.filter fun w : Fin t → Fin m => w p.1 = w p.2 := by
    intro w hw
    have hni := (Finset.mem_filter.mp hw).2
    unfold Function.Injective at hni
    push Not at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩
  have hni_le : ∑ w ∈ NonInjW, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) ≤ (1 / 12 : ℝ) := by
    have hterm_nn : ∀ w : Fin t → Fin m, 0 ≤ ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) :=
      fun w => Finset.prod_nonneg fun i _ => hN_nn _ _
    have hpair_le : ∀ p ∈ Pairs,
        ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin m => w p.1 = w p.2),
          ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) ≤ (β ^ 2 * (m : ℝ))⁻¹ := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [closed_walks_fixed_repeat_eq ht2 N hlt]
      have hd1 : 1 ≤ p.2.val - p.1.val := by omega
      have hd2 : 1 ≤ t - (p.2.val - p.1.val) := by have := p.2.isLt; omega
      have hNpow_nn : ∀ (a : ℕ) (u v : Fin m), 0 ≤ (N ^ a) u v := by
        intro a; induction a with
        | zero => intro u v; simp [Matrix.one_apply]; split_ifs <;> norm_num
        | succ a ih =>
          intro u v; rw [_root_.pow_succ, Matrix.mul_apply]
          exact Finset.sum_nonneg fun l _ => mul_nonneg (ih u l) (hN_nn l v)
      calc ∑ u : Fin m, (N ^ (p.2.val - p.1.val)) u u * (N ^ (t - (p.2.val - p.1.val))) u u
          ≤ ∑ _u : Fin m, (β * (m : ℝ))⁻¹ * (β * (m : ℝ))⁻¹ := by
            refine Finset.sum_le_sum fun u _ =>
              mul_le_mul (rowStochastic_pow_entry_le hN_nn hN_row hN_le _ hd1 u u)
                (rowStochastic_pow_entry_le hN_nn hN_row hN_le _ hd2 u u)
                (hNpow_nn _ u u) (by positivity)
        _ = (m : ℝ) * ((β * (m : ℝ))⁻¹ * (β * (m : ℝ))⁻¹) := by simp
        _ = (β ^ 2 * (m : ℝ))⁻¹ := by field_simp [hm_pos.ne', hβ0.ne']
    have hPairs_card : Pairs.card ≤ t ^ 2 := by
      calc Pairs.card ≤ (Finset.univ : Finset (Fin t × Fin t)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = t ^ 2 := by simp [sq]
    have hbiUnion_le : ∀ (A : Finset (Fin t × Fin t)),
        ∑ w ∈ A.biUnion (fun p => Finset.univ.filter fun w : Fin t → Fin m => w p.1 = w p.2),
          ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) ≤
        ∑ p ∈ A, ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin m => w p.1 = w p.2),
          ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter
          (s₁ := Finset.univ.filter fun w : Fin t → Fin m => w a.1 = w a.2)
          (s₂ := S.biUnion fun p => Finset.univ.filter fun w : Fin t → Fin m => w p.1 = w p.2)
          (f := fun w => ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)))
        have hinter_nn : 0 ≤ ∑ w ∈ (Finset.univ.filter fun w : Fin t → Fin m => w a.1 = w a.2) ∩
            (S.biUnion fun p => Finset.univ.filter fun w : Fin t → Fin m => w p.1 = w p.2),
            ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) :=
          Finset.sum_nonneg fun w _ => hterm_nn w
        linarith
    have hstep1 : ∑ w ∈ NonInjW, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) ≤
        ∑ p ∈ Pairs, ∑ w ∈ Finset.univ.filter (fun w : Fin t → Fin m => w p.1 = w p.2),
          ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) := by
      calc ∑ w ∈ NonInjW, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i))
          ≤ ∑ w ∈ Pairs.biUnion (fun p =>
              Finset.univ.filter fun w : Fin t → Fin m => w p.1 = w p.2),
              ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov_ni fun w _ _ => hterm_nn w
        _ ≤ _ := hbiUnion_le Pairs
    have hstep2 : (Pairs.card : ℝ) * (β ^ 2 * (m : ℝ))⁻¹ ≤ (1 / 12 : ℝ) := by
      have ht2_le : (Pairs.card : ℝ) ≤ 4 * (L : ℝ) ^ 2 := by
        have h1 : (Pairs.card : ℝ) ≤ (t : ℝ) ^ 2 := by exact_mod_cast hPairs_card
        have h2 : (t : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast htL
        nlinarith
      have hbm : 48 * (L : ℝ) ^ 2 ≤ β ^ 2 * (m : ℝ) := by
        have := (div_le_iff₀ (sq_pos_of_pos hβ0)).mp hm_ge
        linarith
      have hbm_pos : 0 < β ^ 2 * (m : ℝ) := mul_pos (sq_pos_of_pos hβ0) hm_pos
      rw [← div_eq_mul_inv, div_le_iff₀ hbm_pos]
      nlinarith
    calc ∑ w ∈ NonInjW, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i))
        ≤ ∑ p ∈ Pairs, (β ^ 2 * (m : ℝ))⁻¹ := hstep1.trans (Finset.sum_le_sum hpair_le)
      _ = (Pairs.card : ℝ) * (β ^ 2 * (m : ℝ))⁻¹ := by simp
      _ ≤ 1 / 12 := hstep2
  let Cyc : Finset (Fin t → Fin m) := Finset.univ.filter fun w =>
    Function.Injective w ∧ ∀ i : Fin t, D (w i) (w (nextFin (by omega) i))
  have hinj_le : ∑ w ∈ InjW, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) ≤
      (Cyc.card : ℝ) * ((β * (m : ℝ))⁻¹) ^ t := by
    have hzero : ∀ w ∈ InjW, w ∉ Cyc →
        ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) = 0 := by
      intro w hw hnc
      have hinj := (Finset.mem_filter.mp hw).2
      have hnotD : ¬ ∀ i : Fin t, D (w i) (w (nextFin (by omega) i)) := fun hD =>
        hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hD⟩)
      push Not at hnotD
      obtain ⟨i, hi⟩ := hnotD
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [N, hi])
    have hsub : Cyc ⊆ InjW := fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
    rw [← Finset.sum_subset hsub hzero]
    have hprod_le : ∀ w : Fin t → Fin m,
        ∏ i : Fin t, N (w i) (w (nextFin (by omega) i)) ≤ ((β * (m : ℝ))⁻¹) ^ t := by
      intro w
      have haux : ∀ S : Finset (Fin t),
          ∏ i ∈ S, N (w i) (w (nextFin (by omega) i)) ≤ ∏ _i ∈ S, (β * (m : ℝ))⁻¹ := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hN_le _ _) ih (Finset.prod_nonneg fun i _ => hN_nn _ _) (by positivity)
      simpa using haux Finset.univ
    calc ∑ w ∈ Cyc, ∏ i : Fin t, N (w i) (w (nextFin (by omega) i))
        ≤ ∑ _w ∈ Cyc, ((β * (m : ℝ))⁻¹) ^ t := Finset.sum_le_sum fun w _ => hprod_le w
      _ = (Cyc.card : ℝ) * ((β * (m : ℝ))⁻¹) ^ t := by simp
  have h14 : (1 / 4 : ℝ) ≤ (Cyc.card : ℝ) * ((β * (m : ℝ))⁻¹) ^ t := by linarith
  have hpow_pos : 0 < (β * (m : ℝ)) ^ t := pow_pos hβm_pos t
  have hmul := mul_le_mul_of_nonneg_right h14 hpow_pos.le
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hβm_pos.ne', one_pow, mul_one] at hmul
  exact hmul

end CslibFrontier.Foundations.Combinatorics
