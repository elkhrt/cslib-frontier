/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.StateExtraction
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noncommutative Grothendieck inequality on finite-dimensional matrix C*-algebras

This module proves the **Noncommutative Grothendieck Inequality** on finite-dimensional complex
matrix algebras `Matrix m m ℂ` and `Matrix n n ℂ`, combining:

* the spectral clamp decomposition and noncommutative 4th-moment Khintchine inequality from
  `CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral`, and
* the Hahn–Banach state extraction duality theorem from
  `CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.StateExtraction`.

A bootstrap argument via Rademacher averaging and spectral truncation at threshold `a = 3√3 / 4`
yields the Hermitian inequality with explicit constant `81 / 16`, and Cartesian decomposition with
unit-phase rotation lifts it to arbitrary complex matrix bilinear forms without losing any
additional constant factor.

## Main definitions

* `Cslib.Analysis.Grothendieck.ncGrothendieckConst`: explicit constant `81 / 16` for the
  noncommutative Grothendieck inequality.
* `Cslib.Analysis.Grothendieck.symSq`: symmetrized matrix square `Xᴴ * X + X * Xᴴ`.
* `Cslib.Analysis.Grothendieck.stateSymNorm`: state-induced symmetrized Hilbert seminorm
  `√(Re Tr(ρ (Xᴴ X + X Xᴴ)))`.
* `Cslib.Analysis.Grothendieck.rowColOpNorm`: combined row-and-column operator norm
  `√‖∑ k, (X_kᴴ X_k + X_k X_kᴴ)‖` of a finite family of matrices.

## Main results

* `Cslib.Analysis.Grothendieck.symSq_posSemidef`,
  `Cslib.Analysis.Grothendieck.stateSymNorm_le_sqrt_two_mul_opNorm`: positivity and operator-norm
  domination of the symmetrized state seminorm.
* `Cslib.Analysis.Grothendieck.noncommutative_grothendieck_hermitian`: every bounded `ℝ`-bilinear
  form `W` on Hermitian matrices admits density matrices `ρ, σ` with
  `|W A B| ≤ (81 / 16) * M * √(Re Tr(ρ A²)) * √(Re Tr(σ B²))`.
* `Cslib.Analysis.Grothendieck.noncommutative_grothendieck`,
  `Cslib.Analysis.Grothendieck.noncommutative_grothendieck_stateSymNorm`: every complex bilinear
  form `B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ` admits density matrices `ρ, σ` such that
  `‖B X Y‖ ≤ (81 / 16) * bilinOpNorm B * √(Re Tr(ρ (Xᴴ X + X Xᴴ))) * √(Re Tr(σ (Yᴴ Y + Y Yᴴ)))`.
* `Cslib.Analysis.Grothendieck.re_trace_density_mul_le_opNorm`: `Re Tr(ρ S) ≤ ‖S‖` for a density
  matrix `ρ` and positive semidefinite `S`.
* `Cslib.Analysis.Grothendieck.norm_sum_bilin_le_row_col_opNorm`,
  `Cslib.Analysis.Grothendieck.norm_sum_bilin_le_rowColOpNorm`: finite-sum row/column
  operator-norm dominance `‖∑ k, B (X k) (Y k)‖ ≤ ncGrothendieckConst * bilinOpNorm B * ...`.
-/

@[expose] public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix Cslib.Quantum
open Cslib.BitString (signVal)
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section NoncommutativeGrothendieck

/-- Explicit constant `81 / 16` established for the noncommutative Grothendieck inequality via the
Rademacher 4th-moment spectral-clamp bootstrap. -/
noncomputable def ncGrothendieckConst : ℝ := 81 / 16

/-- Symmetrized matrix square `Xᴴ * X + X * Xᴴ`. -/
def symSq {p : Type*} [Fintype p] (X : Matrix p p ℂ) : Matrix p p ℂ :=
  Xᴴ * X + X * Xᴴ

/-- State-induced symmetrized Hilbert seminorm `√(Re Tr(ρ (Xᴴ X + X Xᴴ)))` of a complex matrix
`X` relative to a matrix `ρ`. -/
noncomputable def stateSymNorm {p : Type*} [Fintype p] (ρ X : Matrix p p ℂ) : ℝ :=
  √((ρ * symSq X).trace.re)

/-- Combined row-and-column operator norm `√‖∑ k, (X_kᴴ X_k + X_k X_kᴴ)‖` of a finite family of
complex matrices. -/
noncomputable def rowColOpNorm {p : Type*} [Fintype p] [DecidableEq p] {r : ℕ}
    (X : Fin r → Matrix p p ℂ) : ℝ :=
  √‖∑ k : Fin r, symSq (X k)‖

private theorem trace_le_of_le_one {p : Type*} [Fintype p] [DecidableEq p]
    {S : Matrix p p ℂ} (hS : S ≤ 1) :
    S.trace.re ≤ (Fintype.card p : ℝ) := by
  have h := (Complex.nonneg_iff.mp (Matrix.le_iff.mp hS).trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re, Complex.natCast_re] at h
  linarith

private theorem trace_mul_le_of_le {p : Type*} [Fintype p]
    {ρ A B : Matrix p p ℂ} (hρ : ρ.PosSemidef) (hAB : A ≤ B) :
    (ρ * A).trace.re ≤ (ρ * B).trace.re := by
  have h := (Complex.nonneg_iff.mp (hρ.trace_mul_nonneg (Matrix.le_iff.mp hAB))).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at h
  linarith

private theorem trace_mul_le_one_of_le_one {p : Type*} [Fintype p] [DecidableEq p]
    {ρ S : Matrix p p ℂ} (hρ : IsDensityMatrix ρ) (hS : S ≤ 1) :
    (ρ * S).trace.re ≤ 1 := by
  have h := trace_mul_le_of_le hρ.posSemidef hS
  rwa [Matrix.mul_one, hρ.trace_eq_one, Complex.one_re] at h

private theorem re_trace_posSemidef_mul_sq_nonneg {p : Type*} [Fintype p]
    {D : Matrix p p ℂ} (hD : D.PosSemidef) (H : selfAdjoint (Matrix p p ℂ)) :
    0 ≤ (D * (H.1 * H.1)).trace.re := by
  have hH2 : (H.1 * H.1).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self H.1
    rwa [show H.1ᴴ = H.1 from H.2] at h
  exact (Complex.nonneg_iff.mp (hD.trace_mul_nonneg hH2)).1

private theorem posSemidef_mul_conjTranspose {p : Type*} [Fintype p] (X : Matrix p p ℂ) :
    (X * Xᴴ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self Xᴴ
  rwa [conjTranspose_conjTranspose] at h

/-- Single bootstrap step for the Hermitian noncommutative Grothendieck inequality:
given density matrices `ρ, σ` dominating `W` at constant `C`, Rademacher averaging and spectral
truncation at `a = 3√3 / 4` bound every finite sum by `(27 / 16) * M + (2 / 3) * C`. -/
private theorem bootstrap_hermitian_step {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (W : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ)
    {M C : ℝ} (hM : 0 ≤ M) (hC_nn : 0 ≤ C)
    (hW : ∀ A B, |W A B| ≤ M * ‖A.1‖ * ‖B.1‖)
    {ρ : Matrix m m ℂ} {σ : Matrix n n ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (hdom : ∀ A B, |W A B| ≤ C * √((ρ * (A.1 * A.1)).trace.re) * √((σ * (B.1 * B.1)).trace.re))
    {r : ℕ} (A : Fin r → selfAdjoint (Matrix m m ℂ)) (B : Fin r → selfAdjoint (Matrix n n ℂ))
    (hA : ∑ k : Fin r, (A k).1 * (A k).1 ≤ 1)
    (hB : ∑ k : Fin r, (B k).1 * (B k).1 ≤ 1) :
    |∑ k : Fin r, W (A k) (B k)| ≤ (27 / 16 : ℝ) * M + (2 / 3 : ℝ) * C := by
  let a : ℝ := (3 * √3) / 4
  have ha_pos : 0 < a := by positivity
  have ha_sq : a ^ 2 = 27 / 16 := by
    dsimp only [a]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hcoeff : √(3 / (16 * a ^ 2)) = 1 / 3 := by
    rw [ha_sq]
    have : (3 : ℝ) / (16 * (27 / 16)) = (1 / 3) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  let X (ε : Fin r → Bool) : selfAdjoint (Matrix m m ℂ) :=
    ⟨radSum (fun k => (A k).1) ε, radSum_isHermitian (fun k => (A k).2) ε⟩
  let Y (ε : Fin r → Bool) : selfAdjoint (Matrix n n ℂ) :=
    ⟨radSum (fun k => (B k).1) ε, radSum_isHermitian (fun k => (B k).2) ε⟩
  have hrad_avg : ∑ k : Fin r, W (A k) (B k) =
      (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, W (X ε) (Y ε) := by
    have hX_sum (ε : Fin r → Bool) : X ε = ∑ k : Fin r, signVal (ε k) • A k := by
      apply Subtype.ext; simp [X, radSum]
    have hY_sum (ε : Fin r → Bool) : Y ε = ∑ k : Fin r, signVal (ε k) • B k := by
      apply Subtype.ext; simp [Y, radSum]
    have hWxy (ε : Fin r → Bool) :
        W (X ε) (Y ε) =
          ∑ i : Fin r, ∑ j : Fin r, signVal (ε i) * signVal (ε j) * W (A i) (B j) := by
      rw [hX_sum ε, map_sum, LinearMap.sum_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [hY_sum ε, map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]; ring
    simp_rw [hWxy]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, mul_sum]
    rw [Finset.sum_eq_single i]
    · have : (∑ ε : Fin r → Bool, signVal (ε i) * signVal (ε i) * W (A i) (B i)) =
          (2 ^ r : ℝ) * W (A i) (B i) := by
        trans ∑ _ε : Fin r → Bool, W (A i) (B i)
        · refine sum_congr rfl fun ε _ => by rw [Cslib.BitString.signVal_mul_self, one_mul]
        · simp [Fintype.card_bool, Fintype.card_fin]
      rw [this, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    · intro j _ hji
      rw [← sum_mul, sum_signVal_pair_eq i j, ite_eq_right_iff.mpr fun h => absurd h.symm hji,
        zero_mul, mul_zero]
    · intro hi; exact absurd (mem_univ i) hi
  let X' (ε : Fin r → Bool) : selfAdjoint (Matrix m m ℂ) :=
    ⟨hermitianClamp a (X ε).2, hermitianClamp_isHermitian a (X ε).2⟩
  let X'' (ε : Fin r → Bool) : selfAdjoint (Matrix m m ℂ) :=
    ⟨hermitianTail a (X ε).2, hermitianTail_isHermitian a (X ε).2⟩
  let Y' (ε : Fin r → Bool) : selfAdjoint (Matrix n n ℂ) :=
    ⟨hermitianClamp a (Y ε).2, hermitianClamp_isHermitian a (Y ε).2⟩
  let Y'' (ε : Fin r → Bool) : selfAdjoint (Matrix n n ℂ) :=
    ⟨hermitianTail a (Y ε).2, hermitianTail_isHermitian a (Y ε).2⟩
  have hXsplit (ε : Fin r → Bool) : X ε = X' ε + X'' ε :=
    Subtype.ext (hermitianClamp_add_tail a (X ε).2).symm
  have hYsplit (ε : Fin r → Bool) : Y ε = Y' ε + Y'' ε :=
    Subtype.ext (hermitianClamp_add_tail a (Y ε).2).symm
  have h3terms (ε : Fin r → Bool) :
      |W (X ε) (Y ε)| ≤ M * a ^ 2 +
        C * √((ρ * ((X' ε).1 * (X' ε).1)).trace.re) *
            √((σ * ((Y'' ε).1 * (Y'' ε).1)).trace.re) +
        C * √((ρ * ((X'' ε).1 * (X'' ε).1)).trace.re) *
            √((σ * ((Y ε).1 * (Y ε).1)).trace.re) := by
    have heq : W (X ε) (Y ε) = W (X' ε) (Y' ε) + W (X' ε) (Y'' ε) + W (X'' ε) (Y ε) := by
      calc W (X ε) (Y ε)
          = W (X' ε) (Y ε) + W (X'' ε) (Y ε) := by rw [hXsplit ε, map_add, LinearMap.add_apply]
        _ = W (X' ε) (Y' ε) + W (X' ε) (Y'' ε) + W (X'' ε) (Y ε) := by rw [hYsplit ε, map_add]
    rw [heq]
    have ht1 : |W (X' ε) (Y' ε)| ≤ M * a ^ 2 := by
      calc |W (X' ε) (Y' ε)| ≤ M * ‖(X' ε).1‖ * ‖(Y' ε).1‖ := hW (X' ε) (Y' ε)
        _ ≤ M * a * a :=
            mul_le_mul (mul_le_mul_of_nonneg_left (norm_hermitianClamp_le ha_pos.le (X ε).2) hM)
              (norm_hermitianClamp_le ha_pos.le (Y ε).2) (norm_nonneg _) (mul_nonneg hM ha_pos.le)
        _ = M * a ^ 2 := by ring
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add ht1 (hdom (X' ε) (Y'' ε))) (hdom (X'' ε) (Y ε)))
  have h2r_nn : (0 : ℝ) ≤ (2 ^ r : ℝ)⁻¹ := by positivity
  have havg_X' :
      (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (ρ * ((X' ε).1 * (X' ε).1)).trace.re ≤ 1 := by
    calc (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (ρ * ((X' ε).1 * (X' ε).1)).trace.re
        ≤ (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (ρ * ((X ε).1 * (X ε).1)).trace.re := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => ?_) h2r_nn
          exact trace_mul_le_of_le hρ.posSemidef (hermitianClamp_sq_le ha_pos.le (X ε).2)
      _ = (ρ * ((((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ ε : Fin r → Bool, (X ε).1 * (X ε).1)).trace.re := by
          rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
            Complex.re_ofReal_mul, Complex.re_sum]
      _ = (ρ * ∑ k : Fin r, (A k).1 * (A k).1).trace.re := by
          rw [rademacher_second_moment_eq]
      _ ≤ 1 := trace_mul_le_one_of_le_one hρ hA
  have havg_Y :
      (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (σ * ((Y ε).1 * (Y ε).1)).trace.re ≤ 1 := by
    have heq : (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (σ * ((Y ε).1 * (Y ε).1)).trace.re =
        (σ * ∑ k : Fin r, (B k).1 * (B k).1).trace.re := by
      rw [← rademacher_second_moment_eq (fun k => (B k).1), Matrix.mul_smul, Matrix.mul_sum,
        Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum]
    rw [heq]
    exact trace_mul_le_one_of_le_one hσ hB
  have havg_X'' :
      (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (ρ * ((X'' ε).1 * (X'' ε).1)).trace.re ≤
      3 / (16 * a ^ 2) := by
    have h4 := rademacher_fourth_moment_le_three (fun k => (A k).2) hA
    have htr3 : (ρ * ((3 : ℂ) • (1 : Matrix m m ℂ))).trace.re = 3 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ.trace_eq_one, smul_eq_mul,
        mul_one]
      norm_num
    have htr4 : (ρ * ((((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ ε : Fin r → Bool, (X ε).1 ^ 4)).trace.re ≤ 3 :=
      (trace_mul_le_of_le hρ.posSemidef h4).trans_eq htr3
    calc (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (ρ * ((X'' ε).1 * (X'' ε).1)).trace.re
        ≤ (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool,
            (ρ * ((((16 * a ^ 2)⁻¹ : ℝ) : ℂ) • (X ε).1 ^ 4)).trace.re := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => ?_) h2r_nn
          exact trace_mul_le_of_le hρ.posSemidef (hermitianTail_sq_le ha_pos (X ε).2)
      _ = (16 * a ^ 2)⁻¹ * (ρ * ((((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ ε : Fin r → Bool, (X ε).1 ^ 4)).trace.re := by
          rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
            Complex.re_ofReal_mul, Complex.re_sum]
          simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
          rw [← mul_sum]; ring
      _ ≤ (16 * a ^ 2)⁻¹ * 3 := mul_le_mul_of_nonneg_left htr4 (by positivity)
      _ = 3 / (16 * a ^ 2) := by ring
  have havg_Y'' :
      (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (σ * ((Y'' ε).1 * (Y'' ε).1)).trace.re ≤
      3 / (16 * a ^ 2) := by
    have h4 := rademacher_fourth_moment_le_three (fun k => (B k).2) hB
    have htr3 : (σ * ((3 : ℂ) • (1 : Matrix n n ℂ))).trace.re = 3 := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hσ.trace_eq_one, smul_eq_mul,
        mul_one]
      norm_num
    have htr4 : (σ * ((((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) •
          ∑ ε : Fin r → Bool, (Y ε).1 ^ 4)).trace.re ≤ 3 :=
      (trace_mul_le_of_le hσ.posSemidef h4).trans_eq htr3
    calc (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (σ * ((Y'' ε).1 * (Y'' ε).1)).trace.re
        ≤ (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool,
            (σ * ((((16 * a ^ 2)⁻¹ : ℝ) : ℂ) • (Y ε).1 ^ 4)).trace.re := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => ?_) h2r_nn
          exact trace_mul_le_of_le hσ.posSemidef (hermitianTail_sq_le ha_pos (Y ε).2)
      _ = (16 * a ^ 2)⁻¹ * (σ * ((((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ ε : Fin r → Bool, (Y ε).1 ^ 4)).trace.re := by
          rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
            Complex.re_ofReal_mul, Complex.re_sum]
          simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
          rw [← mul_sum]; ring
      _ ≤ (16 * a ^ 2)⁻¹ * 3 := mul_le_mul_of_nonneg_left htr4 (by positivity)
      _ = 3 / (16 * a ^ 2) := by ring
  have hcs_avg {f g : (Fin r → Bool) → ℝ} (hf : ∀ ε, 0 ≤ f ε) (hg : ∀ ε, 0 ≤ g ε) :
      (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, √(f ε) * √(g ε) ≤
        √((2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, f ε) *
        √((2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, g ε) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin r → Bool))
      (fun ε => √(f ε)) (fun ε => √(g ε))
    have hsqf : ∑ ε : Fin r → Bool, √(f ε) ^ 2 = ∑ ε : Fin r → Bool, f ε :=
      sum_congr rfl fun ε _ => Real.sq_sqrt (hf ε)
    have hsqg : ∑ ε : Fin r → Bool, √(g ε) ^ 2 = ∑ ε : Fin r → Bool, g ε :=
      sum_congr rfl fun ε _ => Real.sq_sqrt (hg ε)
    rw [hsqf, hsqg] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 h2r_nn
    refine h2.trans_eq ?_
    rw [Real.sqrt_mul h2r_nn, Real.sqrt_mul h2r_nn]
    have hsq2 : √((2 ^ r : ℝ)⁻¹) * √((2 ^ r : ℝ)⁻¹) = (2 ^ r : ℝ)⁻¹ := Real.mul_self_sqrt h2r_nn
    linear_combination (√(∑ ε, f ε) * √(∑ ε, g ε)) * hsq2.symm
  have hcard_inv : (2 ^ r : ℝ)⁻¹ * ∑ _ε : Fin r → Bool, M * a ^ 2 = M * a ^ 2 := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ (by positivity),
      one_mul]
  have hterm2 : (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool,
      √((ρ * ((X' ε).1 * (X' ε).1)).trace.re) * √((σ * ((Y'' ε).1 * (Y'' ε).1)).trace.re) ≤
      √1 * √(3 / (16 * a ^ 2)) := by
    refine (hcs_avg (fun ε => re_trace_posSemidef_mul_sq_nonneg hρ.posSemidef (X' ε))
      (fun ε => re_trace_posSemidef_mul_sq_nonneg hσ.posSemidef (Y'' ε))).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt havg_X') (Real.sqrt_le_sqrt havg_Y'')
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hterm3 : (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool,
      √((ρ * ((X'' ε).1 * (X'' ε).1)).trace.re) * √((σ * ((Y ε).1 * (Y ε).1)).trace.re) ≤
      √(3 / (16 * a ^ 2)) * √1 := by
    refine (hcs_avg (fun ε => re_trace_posSemidef_mul_sq_nonneg hρ.posSemidef (X'' ε))
      (fun ε => re_trace_posSemidef_mul_sq_nonneg hσ.posSemidef (Y ε))).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt havg_X'') (Real.sqrt_le_sqrt havg_Y)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc |∑ k : Fin r, W (A k) (B k)|
      = |(2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, W (X ε) (Y ε)| := by rw [hrad_avg]
    _ = (2 ^ r : ℝ)⁻¹ * |∑ ε : Fin r → Bool, W (X ε) (Y ε)| := by
        rw [abs_mul, abs_of_nonneg h2r_nn]
    _ ≤ (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, |W (X ε) (Y ε)| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) h2r_nn
    _ ≤ (2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool, (M * a ^ 2 +
          C * √((ρ * ((X' ε).1 * (X' ε).1)).trace.re) *
              √((σ * ((Y'' ε).1 * (Y'' ε).1)).trace.re) +
          C * √((ρ * ((X'' ε).1 * (X'' ε).1)).trace.re) *
              √((σ * ((Y ε).1 * (Y ε).1)).trace.re)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun ε _ => h3terms ε) h2r_nn
    _ = ((2 ^ r : ℝ)⁻¹ * ∑ _ε : Fin r → Bool, M * a ^ 2) +
        C * ((2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool,
          √((ρ * ((X' ε).1 * (X' ε).1)).trace.re) *
          √((σ * ((Y'' ε).1 * (Y'' ε).1)).trace.re)) +
        C * ((2 ^ r : ℝ)⁻¹ * ∑ ε : Fin r → Bool,
          √((ρ * ((X'' ε).1 * (X'' ε).1)).trace.re) *
          √((σ * ((Y ε).1 * (Y ε).1)).trace.re)) := by
        simp only [sum_add_distrib, mul_add, mul_sum]
        congr 1
        · congr 1
          refine sum_congr rfl fun ε _ => by ring
        · refine sum_congr rfl fun ε _ => by ring
    _ ≤ M * a ^ 2 + C * (√1 * √(3 / (16 * a ^ 2))) + C * (√(3 / (16 * a ^ 2)) * √1) := by
        rw [hcard_inv]
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hterm2 hC_nn))
          (mul_le_mul_of_nonneg_left hterm3 hC_nn)
    _ = (27 / 16 : ℝ) * M + (2 / 3 : ℝ) * C := by
        rw [hcoeff, ha_sq, Real.sqrt_one]; ring

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Hermitian Noncommutative Grothendieck Inequality**: for any `ℝ`-bilinear form `W` on
Hermitian matrices bounded by `M * ‖A‖ * ‖B‖`, there exist density matrices `ρ, σ` such that
`|W A B| ≤ (81 / 16) * M * √(Re Tr(ρ A²)) * √(Re Tr(σ B²))`. -/
theorem noncommutative_grothendieck_hermitian [Nonempty m] [Nonempty n]
    (W : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hW : ∀ A B, |W A B| ≤ M * ‖A.1‖ * ‖B.1‖) :
    ∃ (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      ∀ (A : selfAdjoint (Matrix m m ℂ)) (B : selfAdjoint (Matrix n n ℂ)),
        |W A B| ≤ (81 / 16 : ℝ) * M *
          √((ρ * (A.1 * A.1)).trace.re) * √((σ * (B.1 * B.1)).trace.re) := by
  let Valid : Set ℝ := {K : ℝ | 0 ≤ K ∧
    ∀ (r : ℕ) (A : Fin r → selfAdjoint (Matrix m m ℂ)) (B : Fin r → selfAdjoint (Matrix n n ℂ)),
      (∑ k : Fin r, (A k).1 * (A k).1) ≤ 1 →
      (∑ k : Fin r, (B k).1 * (B k).1) ≤ 1 →
      |∑ k : Fin r, W (A k) (B k)| ≤ K}
  have hValid_ne : Valid.Nonempty := by
    refine ⟨M * √(Fintype.card m : ℝ) * √(Fintype.card n : ℝ), by positivity,
      fun r A B hA hB => ?_⟩
    have hsumA : ∑ k : Fin r, ‖(A k).1‖ ^ 2 ≤ (Fintype.card m : ℝ) := by
      calc ∑ k : Fin r, ‖(A k).1‖ ^ 2
          ≤ ∑ k : Fin r, ((A k).1 * (A k).1).trace.re :=
            sum_le_sum fun k _ => norm_sq_le_trace_sq_herm (A k).2
        _ = (∑ k : Fin r, (A k).1 * (A k).1).trace.re := by
            rw [Matrix.trace_sum, Complex.re_sum]
        _ ≤ (Fintype.card m : ℝ) := trace_le_of_le_one hA
    have hsumB : ∑ k : Fin r, ‖(B k).1‖ ^ 2 ≤ (Fintype.card n : ℝ) := by
      calc ∑ k : Fin r, ‖(B k).1‖ ^ 2
          ≤ ∑ k : Fin r, ((B k).1 * (B k).1).trace.re :=
            sum_le_sum fun k _ => norm_sq_le_trace_sq_herm (B k).2
        _ = (∑ k : Fin r, (B k).1 * (B k).1).trace.re := by
            rw [Matrix.trace_sum, Complex.re_sum]
        _ ≤ (Fintype.card n : ℝ) := trace_le_of_le_one hB
    calc |∑ k : Fin r, W (A k) (B k)|
        ≤ ∑ k : Fin r, |W (A k) (B k)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin r, M * ‖(A k).1‖ * ‖(B k).1‖ := sum_le_sum fun k _ => hW (A k) (B k)
      _ = M * ∑ k : Fin r, ‖(A k).1‖ * ‖(B k).1‖ := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ ≤ M * (√(∑ k : Fin r, ‖(A k).1‖ ^ 2) * √(∑ k : Fin r, ‖(B k).1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ _ _) hM
      _ ≤ M * (√(Fintype.card m : ℝ) * √(Fintype.card n : ℝ)) := by gcongr
      _ = M * √(Fintype.card m : ℝ) * √(Fintype.card n : ℝ) := by ring
  have hValid_bdd : BddBelow Valid := ⟨0, fun _ h => h.1⟩
  let C : ℝ := sInf Valid
  have hC_nn : 0 ≤ C := le_csInf hValid_ne fun _ h => h.1
  have hC_mem : C ∈ Valid := by
    refine ⟨hC_nn, fun r A B hA hB => ?_⟩
    exact le_csInf hValid_ne fun K hK => hK.2 r A B hA hB
  obtain ⟨ρ, σ, hρ, hσ, hdom⟩ := exists_density_dominance_of_sum_sq_le W hC_nn hC_mem.2
  have hboot : (27 / 16 : ℝ) * M + (2 / 3 : ℝ) * C ∈ Valid :=
    ⟨by positivity, fun _ A B hA hB =>
      bootstrap_hermitian_step W hM hC_nn hW hρ hσ hdom A B hA hB⟩
  have hC_le : C ≤ (27 / 16 : ℝ) * M + (2 / 3 : ℝ) * C := csInf_le hValid_bdd hboot
  have hC_final : C ≤ (81 / 16 : ℝ) * M := by linarith
  refine ⟨ρ, σ, hρ, hσ, fun A B => (hdom A B).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_final (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private theorem herm_decomp_sq_sum {p : Type*} [Fintype p] (X : Matrix p p ℂ) :
    let A₁ : Matrix p p ℂ := ((1 / 2 : ℝ) : ℂ) • (X + Xᴴ)
    let A₂ : Matrix p p ℂ := ((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (X - Xᴴ))
    A₁.IsHermitian ∧ A₂.IsHermitian ∧ X = A₁ + Complex.I • A₂ ∧
      A₁ * A₁ + A₂ * A₂ = ((1 / 2 : ℝ) : ℂ) • (Xᴴ * X + X * Xᴴ) := by
  intro A₁ A₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold A₁ Matrix.IsHermitian
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_add,
      conjTranspose_conjTranspose, add_comm]
  · unfold A₂ Matrix.IsHermitian
    rw [conjTranspose_smul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      map_neg, Complex.conj_I, neg_neg, conjTranspose_sub, conjTranspose_conjTranspose]
    congr 1
    rw [smul_sub, smul_sub, neg_smul, neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm]
  · dsimp only [A₁, A₂]
    have hI : Complex.I * ((1 / 2 : ℝ) : ℂ) * (-Complex.I) = ((1 / 2 : ℝ) : ℂ) := by
      have : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      linear_combination ((1 / 2 : ℝ) : ℂ) * this
    have h1 : Complex.I • (((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (X - Xᴴ))) =
        ((1 / 2 : ℝ) : ℂ) • (X - Xᴴ) := by
      rw [smul_smul, smul_smul, hI]
    rw [h1, ← smul_add]
    have h2 : X + Xᴴ + (X - Xᴴ) = (2 : ℂ) • X := by rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num
  · have hA1 : A₁ * A₁ = ((1 / 4 : ℝ) : ℂ) • (X * X + X * Xᴴ + Xᴴ * X + Xᴴ * Xᴴ) := by
      dsimp only [A₁]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hc : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [hc]; congr 1; noncomm_ring
    have hA2 : A₂ * A₂ = ((1 / 4 : ℝ) : ℂ) • (-X * X + X * Xᴴ + Xᴴ * X - Xᴴ * Xᴴ) := by
      dsimp only [A₂]
      rw [smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hc : (((1 / 2 : ℝ) : ℂ) * -Complex.I) * (((1 / 2 : ℝ) : ℂ) * -Complex.I) =
          -((1 / 4 : ℝ) : ℂ) := by
        push_cast
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (1 / 4 : ℂ) * hI
      rw [hc, neg_smul]
      have hneg : -((X - Xᴴ) * (X - Xᴴ)) = -X * X + X * Xᴴ + Xᴴ * X - Xᴴ * Xᴴ := by
        noncomm_ring
      rw [← smul_neg, hneg]
    rw [hA1, hA2, ← smul_add]
    have hsum : (X * X + X * Xᴴ + Xᴴ * X + Xᴴ * Xᴴ) +
        (-X * X + X * Xᴴ + Xᴴ * X - Xᴴ * Xᴴ) = (2 : ℂ) • (Xᴴ * X + X * Xᴴ) := by
      rw [two_smul]; noncomm_ring
    rw [hsum, smul_smul]
    norm_num

/-- **Noncommutative Grothendieck Inequality for finite-dimensional matrix C*-algebras**:
every complex bilinear form `B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ` admits density matrices
`ρ : Matrix m m ℂ` and `σ : Matrix n n ℂ` such that for all `X, Y`,
`‖B X Y‖ ≤ (81 / 16) * bilinOpNorm B * √(Re Tr(ρ (Xᴴ X + X Xᴴ))) * √(Re Tr(σ (Yᴴ Y + Y Yᴴ)))`. -/
theorem noncommutative_grothendieck [Nonempty m] [Nonempty n]
    (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) :
    ∃ (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      ∀ (X : Matrix m m ℂ) (Y : Matrix n n ℂ),
        ‖B X Y‖ ≤ (81 / 16 : ℝ) * bilinOpNorm B *
          √((ρ * (Xᴴ * X + X * Xᴴ)).trace.re) *
          √((σ * (Yᴴ * Y + Y * Yᴴ)).trace.re) := by
  let W_re : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun A =>
        { toFun := fun C => (B A.1 C.1).re
          map_add' := fun C₁ C₂ => by simp
          map_smul' := fun r C => by
            change (B A.1 ((r : ℂ) • C.1)).re = r * (B A.1 C.1).re
            rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul] }
      map_add' := fun A₁ A₂ => by ext C; simp
      map_smul' := fun r A => by
        ext C
        change (B ((r : ℂ) • A.1) C.1).re = r * (B A.1 C.1).re
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] }
  let W_im : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun A =>
        { toFun := fun C => (B A.1 C.1).im
          map_add' := fun C₁ C₂ => by simp
          map_smul' := fun r C => by
            change (B A.1 ((r : ℂ) • C.1)).im = r * (B A.1 C.1).im
            rw [map_smul, smul_eq_mul, Complex.im_ofReal_mul] }
      map_add' := fun A₁ A₂ => by ext C; simp
      map_smul' := fun r A => by
        ext C
        change (B ((r : ℂ) • A.1) C.1).im = r * (B A.1 C.1).im
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.im_ofReal_mul] }
  obtain ⟨ρ₁, σ₁, hρ₁, hσ₁, hdom₁⟩ := noncommutative_grothendieck_hermitian W_re
    (bilinOpNorm_nonneg B) fun A C =>
      (Complex.abs_re_le_norm (B A.1 C.1)).trans (norm_bilin_le_bilinOpNorm B A.1 C.1)
  obtain ⟨ρ₂, σ₂, hρ₂, hσ₂, hdom₂⟩ := noncommutative_grothendieck_hermitian W_im
    (bilinOpNorm_nonneg B) fun A C =>
      (Complex.abs_im_le_norm (B A.1 C.1)).trans (norm_bilin_le_bilinOpNorm B A.1 C.1)
  let ρ : Matrix m m ℂ := ((1 / 2 : ℝ) : ℂ) • (ρ₁ + ρ₂)
  let σ : Matrix n n ℂ := ((1 / 2 : ℝ) : ℂ) • (σ₁ + σ₂)
  have hρ : IsDensityMatrix ρ := by
    refine ⟨(hρ₁.posSemidef.add hρ₂.posSemidef).smul (complex_ofReal_nonneg (by norm_num)), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_add, hρ₁.trace_eq_one, hρ₂.trace_eq_one, smul_eq_mul]
    norm_num
  have hσ : IsDensityMatrix σ := by
    refine ⟨(hσ₁.posSemidef.add hσ₂.posSemidef).smul (complex_ofReal_nonneg (by norm_num)), ?_⟩
    rw [Matrix.trace_smul, Matrix.trace_add, hσ₁.trace_eq_one, hσ₂.trace_eq_one, smul_eq_mul]
    norm_num
  refine ⟨ρ, σ, hρ, hσ, fun X Y => ?_⟩
  have hBnorm_nn : 0 ≤ bilinOpNorm B := bilinOpNorm_nonneg B
  by_cases hB0 : B X Y = 0
  · rw [hB0, norm_zero]; positivity
  let ζ : ℂ := star (B X Y) / (‖B X Y‖ : ℂ)
  have hζ_mul : star ζ * ζ = 1 := by
    dsimp only [ζ]
    have hne : (‖B X Y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hB0).ne'
    rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      Complex.mul_conj', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
      div_self (mul_ne_zero hne hne)]
  have hB_re : ‖B X Y‖ = (B (ζ • X) Y).re := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hmul : ζ * B X Y = (‖B X Y‖ : ℂ) := by
      dsimp only [ζ]
      have hne : (‖B X Y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hB0).ne'
      rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, sq,
        Complex.ofReal_mul]
      field_simp [hne]
    rw [hmul, Complex.ofReal_re]
  let X' : Matrix m m ℂ := ζ • X
  have hX'_sym : X'ᴴ * X' + X' * X'ᴴ = Xᴴ * X + X * Xᴴ := by
    dsimp only [X']
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm ζ (star ζ), hζ_mul, one_smul, one_smul]
  obtain ⟨hA₁, hA₂, hX'eq, hAsq⟩ := herm_decomp_sq_sum X'
  obtain ⟨hB₁, hB₂, hYeq, hBsq⟩ := herm_decomp_sq_sum Y
  let A₁ : selfAdjoint (Matrix m m ℂ) := ⟨((1 / 2 : ℝ) : ℂ) • (X' + X'ᴴ), hA₁⟩
  let A₂ : selfAdjoint (Matrix m m ℂ) := ⟨((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (X' - X'ᴴ)), hA₂⟩
  let B₁ : selfAdjoint (Matrix n n ℂ) := ⟨((1 / 2 : ℝ) : ℂ) • (Y + Yᴴ), hB₁⟩
  let B₂ : selfAdjoint (Matrix n n ℂ) := ⟨((1 / 2 : ℝ) : ℂ) • ((-Complex.I) • (Y - Yᴴ)), hB₂⟩
  have hX'A : X' = A₁.1 + Complex.I • A₂.1 := hX'eq
  have hYB : Y = B₁.1 + Complex.I • B₂.1 := hYeq
  have hre_expand : (B X' Y).re =
      W_re A₁ B₁ - W_re A₂ B₂ - W_im A₁ B₂ - W_im A₂ B₁ := by
    conv_lhs => rw [hX'A, hYB]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    dsimp only [W_re, W_im, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have h4tri : ‖B X Y‖ ≤ |W_re A₁ B₁| + |W_re A₂ B₂| + |W_im A₁ B₂| + |W_im A₂ B₁| := by
    rw [hB_re, hre_expand]
    linarith [le_abs_self (W_re A₁ B₁), neg_le_abs (W_re A₂ B₂), neg_le_abs (W_im A₁ B₂),
      neg_le_abs (W_im A₂ B₁)]
  set a₁ := (ρ₁ * (A₁.1 * A₁.1)).trace.re
  set a₂ := (ρ₁ * (A₂.1 * A₂.1)).trace.re
  set a₃ := (ρ₂ * (A₁.1 * A₁.1)).trace.re
  set a₄ := (ρ₂ * (A₂.1 * A₂.1)).trace.re
  set b₁ := (σ₁ * (B₁.1 * B₁.1)).trace.re
  set b₂ := (σ₁ * (B₂.1 * B₂.1)).trace.re
  set b₃ := (σ₂ * (B₂.1 * B₂.1)).trace.re
  set b₄ := (σ₂ * (B₁.1 * B₁.1)).trace.re
  have ha1 : 0 ≤ a₁ := re_trace_posSemidef_mul_sq_nonneg hρ₁.posSemidef A₁
  have ha2 : 0 ≤ a₂ := re_trace_posSemidef_mul_sq_nonneg hρ₁.posSemidef A₂
  have ha3 : 0 ≤ a₃ := re_trace_posSemidef_mul_sq_nonneg hρ₂.posSemidef A₁
  have ha4 : 0 ≤ a₄ := re_trace_posSemidef_mul_sq_nonneg hρ₂.posSemidef A₂
  have hb1 : 0 ≤ b₁ := re_trace_posSemidef_mul_sq_nonneg hσ₁.posSemidef B₁
  have hb2 : 0 ≤ b₂ := re_trace_posSemidef_mul_sq_nonneg hσ₁.posSemidef B₂
  have hb3 : 0 ≤ b₃ := re_trace_posSemidef_mul_sq_nonneg hσ₂.posSemidef B₂
  have hb4 : 0 ≤ b₄ := re_trace_posSemidef_mul_sq_nonneg hσ₂.posSemidef B₁
  have hsum_a : a₁ + a₂ + a₃ + a₄ = (ρ * (Xᴴ * X + X * Xᴴ)).trace.re := by
    have : a₁ + a₂ + a₃ + a₄ = ((ρ₁ + ρ₂) * (A₁.1 * A₁.1 + A₂.1 * A₂.1)).trace.re := by
      simp only [a₁, a₂, a₃, a₄, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      ring
    rw [this, hAsq, hX'_sym, Matrix.mul_smul, ← Matrix.smul_mul]
  have hsum_b : b₁ + b₂ + b₃ + b₄ = (σ * (Yᴴ * Y + Y * Yᴴ)).trace.re := by
    have : b₁ + b₂ + b₃ + b₄ = ((σ₁ + σ₂) * (B₁.1 * B₁.1 + B₂.1 * B₂.1)).trace.re := by
      simp only [b₁, b₂, b₃, b₄, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      ring
    rw [this, hBsq, Matrix.mul_smul, ← Matrix.smul_mul]
  have hcs4 : √a₁ * √b₁ + √a₂ * √b₂ + √a₃ * √b₃ + √a₄ * √b₄ ≤
      √(a₁ + a₂ + a₃ + a₄) * √(b₁ + b₂ + b₃ + b₄) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Fin 4))
      ![√a₁, √a₂, √a₃, √a₄] ![√b₁, √b₂, √b₃, √b₄]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [Real.sq_sqrt ha1, Real.sq_sqrt ha2, Real.sq_sqrt ha3, Real.sq_sqrt ha4,
      Real.sq_sqrt hb1, Real.sq_sqrt hb2, Real.sq_sqrt hb3, Real.sq_sqrt hb4] at h
    exact h
  have h1 := hdom₁ A₁ B₁
  have h2 := hdom₁ A₂ B₂
  have h3 := hdom₂ A₁ B₂
  have h4 := hdom₂ A₂ B₁
  have hK_nn : 0 ≤ (81 / 16 : ℝ) * bilinOpNorm B := mul_nonneg (by norm_num) hBnorm_nn
  calc ‖B X Y‖
      ≤ |W_re A₁ B₁| + |W_re A₂ B₂| + |W_im A₁ B₂| + |W_im A₂ B₁| := h4tri
    _ ≤ (81 / 16 : ℝ) * bilinOpNorm B * (√a₁ * √b₁ + √a₂ * √b₂ + √a₃ * √b₃ + √a₄ * √b₄) := by
        linarith
    _ ≤ (81 / 16 : ℝ) * bilinOpNorm B * (√(a₁ + a₂ + a₃ + a₄) * √(b₁ + b₂ + b₃ + b₄)) :=
        mul_le_mul_of_nonneg_left hcs4 hK_nn
    _ = (81 / 16 : ℝ) * bilinOpNorm B *
        √((ρ * (Xᴴ * X + X * Xᴴ)).trace.re) *
        √((σ * (Yᴴ * Y + Y * Yᴴ)).trace.re) := by
        rw [hsum_a, hsum_b]; ring

/-- For a density matrix `ρ` and positive semidefinite matrix `S`, `Re Tr(ρ S) ≤ ‖S‖`. -/
theorem re_trace_density_mul_le_opNorm {p : Type*} [Fintype p] [DecidableEq p]
    {ρ S : Matrix p p ℂ} (hρ : IsDensityMatrix ρ) (hS : S.PosSemidef) :
    (ρ * S).trace.re ≤ ‖S‖ := by
  have hH : S.IsHermitian := hS.isHermitian
  have hle : S ≤ ((‖S‖ : ℝ) : ℂ) • (1 : Matrix p p ℂ) := by
    have h1 : ((‖S‖ : ℝ) : ℂ) • (1 : Matrix p p ℂ) = hermitianSpectralMap (fun _ => ‖S‖) hH := by
      have h0 := hermitianSpectralMap_const_one hH
      have hsm := hermitianSpectralMap_smul ‖S‖ (fun _ => 1) hH
      simp only [mul_one] at hsm
      rw [← h0, hsm]
    have hsub := hermitianSpectralMap_sub (fun _ => ‖S‖) id hH
    rw [hermitianSpectralMap_id hH, ← h1] at hsub
    rw [Matrix.le_iff, hsub]
    unfold hermitianSpectralMap
    rw [star_eq_conjTranspose]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i => complex_ofReal_nonneg ?_)
      |>.mul_mul_conjTranspose_same _
    have hv : S *ᵥ (hH.eigenvectorBasis i).ofLp =
        (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
      simpa using hH.mulVec_eigenvectorBasis i
    have hnorm_v : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hop := Matrix.l2_opNorm_mulVec S (hH.eigenvectorBasis i)
    have hlhs : ‖(EuclideanSpace.equiv p ℂ).symm (S *ᵥ (hH.eigenvectorBasis i).ofLp)‖ =
        |hH.eigenvalues i| := by
      rw [hv]
      change ‖(hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i‖ = |hH.eigenvalues i|
      rw [norm_smul, hnorm_v, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hlhs, hnorm_v, mul_one] at hop
    dsimp only [id]
    linarith [le_abs_self (hH.eigenvalues i)]
  have htr := trace_mul_le_of_le hρ.posSemidef hle
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ.trace_eq_one, smul_eq_mul, mul_one,
    Complex.ofReal_re] at htr
  exact htr

/-- **Finite-sum row/column operator-norm dominance**: for any complex bilinear form `B` and finite
families of matrices `X_1, ..., X_r` and `Y_1, ..., Y_r`,
`‖∑ k, B (X k) (Y k)‖ ≤ (81 / 16) * bilinOpNorm B * √‖∑ k, (X_kᴴ X_k + X_k X_kᴴ)‖ *
√‖∑ k, (Y_kᴴ Y_k + Y_k Y_kᴴ)‖`. -/
theorem norm_sum_bilin_le_row_col_opNorm [Nonempty m] [Nonempty n]
    (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) {r : ℕ}
    (X : Fin r → Matrix m m ℂ) (Y : Fin r → Matrix n n ℂ) :
    ‖∑ k : Fin r, B (X k) (Y k)‖ ≤
      (81 / 16 : ℝ) * bilinOpNorm B *
        √‖∑ k : Fin r, ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ)‖ *
        √‖∑ k : Fin r, ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ)‖ := by
  obtain ⟨ρ, σ, hρ, hσ, hdom⟩ := noncommutative_grothendieck B
  have hX_psd (k : Fin r) : ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ).PosSemidef :=
    (posSemidef_conjTranspose_mul_self (X k)).add (posSemidef_mul_conjTranspose (X k))
  have hY_psd (k : Fin r) : ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ).PosSemidef :=
    (posSemidef_conjTranspose_mul_self (Y k)).add (posSemidef_mul_conjTranspose (Y k))
  have hX_nn (k : Fin r) : 0 ≤ (ρ * ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ)).trace.re :=
    (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg (hX_psd k))).1
  have hY_nn (k : Fin r) : 0 ≤ (σ * ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ)).trace.re :=
    (Complex.nonneg_iff.mp (hσ.posSemidef.trace_mul_nonneg (hY_psd k))).1
  have hsumX_le : ∑ k : Fin r, (ρ * ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ)).trace.re ≤
      ‖∑ k : Fin r, ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ)‖ := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    exact re_trace_density_mul_le_opNorm hρ (Matrix.posSemidef_sum univ fun k _ => hX_psd k)
  have hsumY_le : ∑ k : Fin r, (σ * ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ)).trace.re ≤
      ‖∑ k : Fin r, ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ)‖ := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    exact re_trace_density_mul_le_opNorm hσ (Matrix.posSemidef_sum univ fun k _ => hY_psd k)
  have hK_nn : 0 ≤ (81 / 16 : ℝ) * bilinOpNorm B :=
    mul_nonneg (by norm_num) (bilinOpNorm_nonneg B)
  calc ‖∑ k : Fin r, B (X k) (Y k)‖
      ≤ ∑ k : Fin r, ‖B (X k) (Y k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin r, (81 / 16 : ℝ) * bilinOpNorm B *
          √((ρ * ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ)).trace.re) *
          √((σ * ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ)).trace.re) :=
        sum_le_sum fun k _ => hdom (X k) (Y k)
    _ = (81 / 16 : ℝ) * bilinOpNorm B *
          ∑ k : Fin r, √((ρ * ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ)).trace.re) *
            √((σ * ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ)).trace.re) := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ (81 / 16 : ℝ) * bilinOpNorm B *
          (√(∑ k : Fin r, √((ρ * ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ)).trace.re) ^ 2) *
           √(∑ k : Fin r, √((σ * ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ)).trace.re) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ _ _) hK_nn
    _ = (81 / 16 : ℝ) * bilinOpNorm B *
          (√(∑ k : Fin r, (ρ * ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ)).trace.re) *
           √(∑ k : Fin r, (σ * ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ)).trace.re)) := by
        congr 2
        · congr 1; exact sum_congr rfl fun k _ => Real.sq_sqrt (hX_nn k)
        · congr 1; exact sum_congr rfl fun k _ => Real.sq_sqrt (hY_nn k)
    _ ≤ (81 / 16 : ℝ) * bilinOpNorm B *
          (√‖∑ k : Fin r, ((X k)ᴴ * (X k) + (X k) * (X k)ᴴ)‖ *
           √‖∑ k : Fin r, ((Y k)ᴴ * (Y k) + (Y k) * (Y k)ᴴ)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hsumX_le) (Real.sqrt_le_sqrt hsumY_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hK_nn
    _ = _ := by ring

/-- The symmetrized square `symSq X = Xᴴ * X + X * Xᴴ` is positive semidefinite. -/
theorem symSq_posSemidef {p : Type*} [Fintype p] (X : Matrix p p ℂ) :
    (symSq X).PosSemidef :=
  (posSemidef_conjTranspose_mul_self X).add (posSemidef_mul_conjTranspose X)

/-- Every density-matrix symmetrized seminorm is dominated by `√2` times the operator norm:
`stateSymNorm ρ X ≤ √2 * ‖X‖`. -/
theorem stateSymNorm_le_sqrt_two_mul_opNorm {p : Type*} [Fintype p] [DecidableEq p]
    {ρ : Matrix p p ℂ} (hρ : IsDensityMatrix ρ) (X : Matrix p p ℂ) :
    stateSymNorm ρ X ≤ √2 * ‖X‖ := by
  have htr : (ρ * symSq X).trace.re ≤ ‖symSq X‖ :=
    re_trace_density_mul_le_opNorm hρ (symSq_posSemidef X)
  have hnorm : ‖symSq X‖ ≤ 2 * ‖X‖ ^ 2 := by
    have h1 : ‖Xᴴ * X‖ ≤ ‖X‖ ^ 2 := by
      have hm := Matrix.l2_opNorm_mul Xᴴ X
      rwa [Matrix.l2_opNorm_conjTranspose, ← sq] at hm
    have h2 : ‖X * Xᴴ‖ ≤ ‖X‖ ^ 2 := by
      have hm := Matrix.l2_opNorm_mul X Xᴴ
      rw [Matrix.l2_opNorm_conjTranspose, ← sq] at hm
      exact hm
    calc ‖symSq X‖ = ‖Xᴴ * X + X * Xᴴ‖ := rfl
      _ ≤ ‖Xᴴ * X‖ + ‖X * Xᴴ‖ := norm_add_le _ _
      _ ≤ ‖X‖ ^ 2 + ‖X‖ ^ 2 := add_le_add h1 h2
      _ = 2 * ‖X‖ ^ 2 := by ring
  calc stateSymNorm ρ X
      = √((ρ * symSq X).trace.re) := rfl
    _ ≤ √(2 * ‖X‖ ^ 2) := Real.sqrt_le_sqrt (htr.trans hnorm)
    _ = √2 * √(‖X‖ ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = √2 * ‖X‖ := by rw [Real.sqrt_sq (norm_nonneg X)]

/-- Noncommutative Grothendieck inequality stated directly in terms of `ncGrothendieckConst` and
`stateSymNorm`. -/
theorem noncommutative_grothendieck_stateSymNorm [Nonempty m] [Nonempty n]
    (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) :
    ∃ (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      ∀ (X : Matrix m m ℂ) (Y : Matrix n n ℂ),
        ‖B X Y‖ ≤ ncGrothendieckConst * bilinOpNorm B * stateSymNorm ρ X * stateSymNorm σ Y :=
  noncommutative_grothendieck B

/-- Finite-sum row/column operator-norm dominance stated directly in terms of
`ncGrothendieckConst` and `rowColOpNorm`. -/
theorem norm_sum_bilin_le_rowColOpNorm [Nonempty m] [Nonempty n]
    (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) {r : ℕ}
    (X : Fin r → Matrix m m ℂ) (Y : Fin r → Matrix n n ℂ) :
    ‖∑ k : Fin r, B (X k) (Y k)‖ ≤
      ncGrothendieckConst * bilinOpNorm B * rowColOpNorm X * rowColOpNorm Y :=
  norm_sum_bilin_le_row_col_opNorm B X Y

end NoncommutativeGrothendieck

end Cslib.Analysis.Grothendieck
