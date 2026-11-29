/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Synthesis.LieCommutator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.UnitarySpectrum
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Solovay–Kitaev gate synthesis in `SU(d)` and `SU(2)`

This module formalizes exact balanced group commutator decomposition in `SU(2)`, the recursive
Solovay–Kitaev gate-synthesis theorem in arbitrary finite dimension `SU(d)` (and up to global
phase in `U(d)`), and a concrete non-vacuous instantiation on an explicit 4-gate universal set
in `SU(2)`.

Statements mentioning distances or norms on matrices, `Matrix.unitaryGroup`, or
`Matrix.specialUnitaryGroup` use the `ℓ²` operator-norm `CStarAlgebra` instance
`Matrix.Norms.L2Operator`.

## Main definitions

* `Cslib.Quantum.Synthesis.rotZ`, `Cslib.Quantum.Synthesis.rotX`, `Cslib.Quantum.Synthesis.rotY`:
  single-qubit Pauli rotation gates in `SU(2)`.
* `Cslib.Quantum.Synthesis.skExponent`: the Solovay–Kitaev polylogarithmic depth exponent
  `log 5 / log (3 / 2) < 4`.
* `Cslib.Quantum.Synthesis.skConst`: the dimension-dependent contraction constant
  `66 * (max 1 d)²` for `SU(d)`.
* `Cslib.Quantum.Synthesis.universalRotationsSU2`: the explicit finite inverse-closed gate set
  `{R_z(2), R_z(-2), R_x(2), R_x(-2)} ⊆ SU(2)`.

## Main results

* `Cslib.Quantum.Synthesis.exists_exact_balanced_commutator_su2`: exact global balanced group
  commutator factorization `⁅V, W⁆ = Δ` in `SU(2)` with `dist V 1, dist W 1 ≤ √(dist Δ 1)`.
* `Cslib.Quantum.Synthesis.solovayKitaev_exponent_lt_four`: `skExponent < 4`.
* `Cslib.Quantum.Synthesis.solovayKitaev_step`, `Cslib.Quantum.Synthesis.solovayKitaev_iter`:
  one-step and `n`-step recursive net refinement in `SU(d)`.
* `Cslib.Quantum.Synthesis.solovay_kitaev`: any inverse-closed gate set generating a dense
  subgroup of `SU(d)` approximates every `U ∈ SU(d)` to accuracy `ε ∈ (0, 1 / 2]` by a word of
  length `≤ C * (log (1 / ε)) ^ skExponent`.
* `Cslib.Quantum.Synthesis.solovay_kitaev_polylog_four`: quartic-polylogarithmic corollary
  `O((log (1 / ε)) ^ 4)` for `ε ∈ (0, e⁻¹]`.
* `Cslib.Quantum.Synthesis.solovay_kitaev_unitaryGroup`: up-to-global-phase synthesis for `U(d)`.
* `Cslib.Quantum.Synthesis.su2_euler_zxz`,
  `Cslib.Quantum.Synthesis.universalRotationsSU2_dense`,
  `Cslib.Quantum.Synthesis.solovay_kitaev_universalRotationsSU2`: Euler decomposition, density
  of `universalRotationsSU2`, and unconditional concrete Solovay–Kitaev synthesis in `SU(2)`.
-/

public section

namespace Cslib.Quantum.Synthesis

open Matrix Finset Filter
open scoped commutatorElement

/-! ## Exact balanced group commutator and Pauli rotations in `SU(2)` -/

section SU2

open scoped Matrix.Norms.L2Operator

/-- Single-qubit `Z`-rotation `R_z(θ) = diag(e^{-i θ / 2}, e^{i θ / 2})` in `SU(2)`. -/
noncomputable def rotZ (θ : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))),
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.diagonal_mem_unitary, Matrix.det_diagonal]
    have hunit : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ)) ∈ unitary ℂ := fun t => by
      rw [Unitary.mem_iff, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : -(Complex.I * (t : ℂ)) + Complex.I * (t : ℂ) = 0 := by ring
      have h2 : Complex.I * (t : ℂ) + -(Complex.I * (t : ℂ)) = 0 := by ring
      simp only [neg_mul, h1, h2, Complex.exp_zero, and_self]
    have h0 : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((-(θ / 2) : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [Unitary.mem_iff]
      constructor <;> ext i <;> fin_cases i
      · change star (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) *
          Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1
        rw [h0]; exact (hunit (-(θ / 2))).1
      · change star (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1
        exact (hunit (θ / 2)).1
      · change Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) *
          star (Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) = 1
        rw [h0]; exact (hunit (-(θ / 2))).2
      · change Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
          star (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1
        exact (hunit (θ / 2)).2
    · rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero]⟩

private noncomputable def hadamardU2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • !![1, 1; 1, -1], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
        Complex.ofReal_inv, Complex.ofReal_ofNat]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.one_apply, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal, map_neg, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        zero_ne_one, one_ne_zero, mul_one, mul_neg, neg_mul, neg_neg]
    · linear_combination 2 * h2
    · ring
    · ring
    · linear_combination 2 * h2⟩

private noncomputable def phaseSU2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![1, Complex.I], by
    rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> ext i <;> fin_cases i <;> simp⟩

private theorem unitary_conj_mem_specialUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix.unitaryGroup ι ℂ) (U : Matrix.specialUnitaryGroup ι ℂ) :
    (Q : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) * star (Q : Matrix ι ι ℂ) ∈
      Matrix.specialUnitaryGroup ι ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨mul_mem (mul_mem Q.2 U.2.1) (Unitary.star_mem Q.2), ?_⟩
  have hU : (U : Matrix ι ι ℂ).det = 1 := U.2.2
  rw [det_unitary_conj, hU]

/-- Single-qubit `X`-rotation `R_x(θ) = H R_z(θ) Hᴴ` in `SU(2)`. -/
noncomputable def rotX (θ : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨(hadamardU2 : Matrix (Fin 2) (Fin 2) ℂ) * (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) *
      star (hadamardU2 : Matrix (Fin 2) (Fin 2) ℂ),
    unitary_conj_mem_specialUnitary hadamardU2 (rotZ θ)⟩

/-- Single-qubit `Y`-rotation `R_y(θ) = S R_x(θ) Sᴴ` in `SU(2)`. -/
noncomputable def rotY (θ : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨(phaseSU2 : Matrix (Fin 2) (Fin 2) ℂ) * (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) *
      star (phaseSU2 : Matrix (Fin 2) (Fin 2) ℂ),
    unitary_conj_mem_specialUnitary phaseSU2 (rotX θ)⟩

theorem rotZ_zero : rotZ 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ]

theorem rotZ_add (α β : ℝ) : rotZ (α + β) = rotZ α * rotZ β := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, ← Complex.exp_add] <;>
    congr 1 <;> ring

theorem rotZ_inv (θ : ℝ) : (rotZ θ)⁻¹ = rotZ (-θ) := by
  symm
  exact eq_inv_of_mul_eq_one_left (by rw [← rotZ_add, neg_add_cancel, rotZ_zero])

theorem rotZ_four_pi : rotZ (4 * Real.pi) = 1 := by
  apply Subtype.ext
  ext i j
  have hpos : Complex.exp (Complex.I * (4 * (Real.pi : ℂ) / 2)) = 1 := by
    have heq : Complex.I * (4 * (Real.pi : ℂ) / 2) = 2 * Real.pi * Complex.I := by ring
    rw [heq, Complex.exp_two_pi_mul_I]
  have hneg : Complex.exp (-(Complex.I * (4 * (Real.pi : ℂ) / 2))) = 1 := by
    rw [Complex.exp_neg, hpos, inv_one]
  fin_cases i <;> fin_cases j <;> simp [rotZ, hpos, hneg]

theorem rotX_zero : rotX 0 = 1 := by
  apply Subtype.ext
  simp [rotX, rotZ_zero, hadamardU2.2.2]

theorem rotX_add (α β : ℝ) : rotX (α + β) = rotX α * rotX β := by
  apply Subtype.ext
  let H : Matrix (Fin 2) (Fin 2) ℂ := hadamardU2
  have hH : star H * H = 1 := hadamardU2.2.1
  change H * (rotZ (α + β) : Matrix (Fin 2) (Fin 2) ℂ) * star H =
    (H * (rotZ α : Matrix (Fin 2) (Fin 2) ℂ) * star H) *
    (H * (rotZ β : Matrix (Fin 2) (Fin 2) ℂ) * star H)
  rw [rotZ_add, Submonoid.coe_mul]
  calc
    H * ((rotZ α : Matrix (Fin 2) (Fin 2) ℂ) * (rotZ β : Matrix (Fin 2) (Fin 2) ℂ)) * star H
      = H * (rotZ α : Matrix (Fin 2) (Fin 2) ℂ) * (star H * H) *
          (rotZ β : Matrix (Fin 2) (Fin 2) ℂ) * star H := by
        rw [hH, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = (H * (rotZ α : Matrix (Fin 2) (Fin 2) ℂ) * star H) *
        (H * (rotZ β : Matrix (Fin 2) (Fin 2) ℂ) * star H) := by
        simp only [Matrix.mul_assoc]

theorem rotX_inv (θ : ℝ) : (rotX θ)⁻¹ = rotX (-θ) := by
  symm
  exact eq_inv_of_mul_eq_one_left (by rw [← rotX_add, neg_add_cancel, rotX_zero])

theorem rotX_four_pi : rotX (4 * Real.pi) = 1 := by
  apply Subtype.ext
  simp [rotX, rotZ_four_pi, hadamardU2.2.2]

theorem rotX_val (θ : ℝ) :
    (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (θ / 2) : ℂ), -(Complex.I * (Real.sin (θ / 2) : ℂ));
         -(Complex.I * (Real.sin (θ / 2) : ℂ)), (Real.cos (θ / 2) : ℂ)] := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
      Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hp : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) + (Real.sin (θ / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hm : Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      (Real.cos (θ / 2) : ℂ) - (Real.sin (θ / 2) : ℂ) * Complex.I := by
    have h := Complex.exp_mul_I (-((θ / 2 : ℝ) : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    have heq : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = -((θ / 2 : ℝ) : ℂ) * Complex.I := by ring
    rw [heq, h]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotX, hadamardU2, rotZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, smul_eq_mul,
      hp, hm, Complex.star_def, Complex.conj_ofReal, map_neg, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero,
      add_zero, zero_add, mul_one, mul_neg, neg_mul, neg_neg]
  · linear_combination 2 * (Real.cos (θ / 2) : ℂ) * h2
  · linear_combination -2 * Complex.I * (Real.sin (θ / 2) : ℂ) * h2
  · linear_combination -2 * Complex.I * (Real.sin (θ / 2) : ℂ) * h2
  · linear_combination 2 * (Real.cos (θ / 2) : ℂ) * h2

theorem rotY_val (θ : ℝ) :
    (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
         (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotY, phaseSU2, rotX_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_I,
      map_one, map_zero, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one,
      one_ne_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, mul_neg,
      neg_mul, neg_neg]
  · linear_combination (Real.sin (θ / 2) : ℂ) * Complex.I_mul_I
  · linear_combination -(Real.sin (θ / 2) : ℂ) * Complex.I_mul_I
  · linear_combination -(Real.cos (θ / 2) : ℂ) * Complex.I_mul_I

theorem dist_rotZ_one (θ : ℝ) : dist (rotZ θ) 1 = 2 * |Real.sin (θ / 4)| := by
  rw [dist_specialUnitary_eq_norm_sub, OneMemClass.coe_one]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [show (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))),
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))] from rfl,
    h1, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  have h0 : ‖Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) - 1‖ = 2 * |Real.sin (θ / 4)| := by
    have heq : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) = Complex.I * ((-(θ / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, norm_exp_I_mul_sub_one]
    have hdiv : -(θ / 2) / 2 = -(θ / 4) := by ring
    rw [hdiv, Real.sin_neg, abs_neg]
  have h1' : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - 1‖ = 2 * |Real.sin (θ / 4)| := by
    rw [norm_exp_I_mul_sub_one, show θ / 2 / 2 = θ / 4 by ring]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i
    · simpa using le_of_eq h0
    · simpa using le_of_eq h1'
  · let v : Fin 2 → ℂ := fun i =>
      ![Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))),
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))] i - ![1, 1] i
    have h := norm_le_pi_norm v 1
    simpa only [v, Matrix.cons_val_one, Matrix.cons_val_zero, h1'] using h

theorem dist_rotX_one (θ : ℝ) : dist (rotX θ) 1 = 2 * |Real.sin (θ / 4)| := by
  rw [dist_specialUnitary_eq_norm_sub, OneMemClass.coe_one]
  have hsub : (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
      (hadamardU2 : Matrix (Fin 2) (Fin 2) ℂ) * ((rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) - 1) *
        star (hadamardU2 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change (hadamardU2 : Matrix (Fin 2) (Fin 2) ℂ) * (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) *
        star (hadamardU2 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hadamardU2.2.2]
  rw [hsub, norm_unitary_conj]
  simpa only [dist_specialUnitary_eq_norm_sub, OneMemClass.coe_one] using dist_rotZ_one θ

theorem dist_rotY_one (θ : ℝ) : dist (rotY θ) 1 = 2 * |Real.sin (θ / 4)| := by
  rw [dist_specialUnitary_eq_norm_sub, OneMemClass.coe_one]
  have hsub : (rotY θ : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
      (phaseSU2 : Matrix (Fin 2) (Fin 2) ℂ) * ((rotX θ : Matrix (Fin 2) (Fin 2) ℂ) - 1) *
        star (phaseSU2 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change (phaseSU2 : Matrix (Fin 2) (Fin 2) ℂ) * (rotX θ : Matrix (Fin 2) (Fin 2) ℂ) *
        star (phaseSU2 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, phaseSU2.2.2]
  rw [hsub, norm_unitary_conj]
  simpa only [dist_specialUnitary_eq_norm_sub, OneMemClass.coe_one] using dist_rotX_one θ

private theorem trace_commutator_rotX_rotY (φ : ℝ) :
    ((⁅rotX φ, rotY φ⁆ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((2 * (1 - 2 * Real.sin (φ / 2) ^ 4) : ℝ) : ℂ) := by
  have hcs : ((Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  have hXinv : ((rotX φ)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) = rotX (-φ) := rotX_inv φ
  have hYinv : ((rotY φ)⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) = rotY (-φ) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Submonoid.coe_mul, OneMemClass.coe_one, rotY_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, neg_div, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  have hcoe : ((⁅rotX φ, rotY φ⁆ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) =
      (rotX φ : Matrix (Fin 2) (Fin 2) ℂ) * (rotY φ : Matrix (Fin 2) (Fin 2) ℂ) *
        (rotX (-φ) : Matrix (Fin 2) (Fin 2) ℂ) * (rotY (-φ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [commutatorElement_def, Submonoid.coe_mul, hXinv, hYinv]
  have hrhs : ((2 * (1 - 2 * Real.sin (φ / 2) ^ 4) : ℝ) : ℂ) =
      2 * (1 - 2 * (Real.sin (φ / 2) : ℂ) ^ 4) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one]
  rw [hcoe, Matrix.trace_fin_two, hrhs]
  simp only [rotX_val, rotY_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  linear_combination
    2 * ((Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 + 1) * hcs +
    (-2 * (Real.sin (φ / 2) : ℂ) ^ 2 * (Real.cos (φ / 2) : ℂ) ^ 2 +
      2 * (Real.sin (φ / 2) : ℂ) ^ 4) * Complex.I_mul_I

private theorem su2_spectral_diag (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ (Q : Matrix.unitaryGroup (Fin 2) ℂ) (lam : ℂ),
      ‖lam‖ = 1 ∧
      (U : Matrix (Fin 2) (Fin 2) ℂ) =
        (Q : Matrix _ _ ℂ) * Matrix.diagonal ![lam, star lam] * star (Q : Matrix _ _ ℂ) := by
  let R : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Unitary.linearIsometryEquiv
      ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (U : Matrix _ _ ℂ), Unitary.map_mem _ U.2.1⟩
  rcases R.exists_orthonormalBasis_eigenvectors with ⟨b, μ, ν, hunit, heig⟩
  let e : Fin 2 ≃ Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))) :=
    Fintype.equivOfCardEq (by simp [finrank_euclideanSpace])
  let b' : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) := b.reindex e.symm
  let lam : Fin 2 → ℂ := fun j => (μ (e j) : ℂ) + Complex.I * (ν (e j) : ℂ)
  have hlam_norm : ∀ j, ‖lam j‖ = 1 := fun j => by
    rw [Complex.norm_def, show lam j = (μ (e j) : ℂ) + (ν (e j) : ℂ) * Complex.I by
      simp only [lam]; ring, Complex.normSq_add_mul_I, hunit (e j), Real.sqrt_one]
  let Qmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => (b' j).ofLp i
  have hQ_mem : Qmat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_orthonormal_cols]
    exact b'.orthonormal
  let Q : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Qmat, hQ_mem⟩
  have hU_diag : (U : Matrix (Fin 2) (Fin 2) ℂ) =
      (Q : Matrix _ _ ℂ) * Matrix.diagonal lam * star (Q : Matrix _ _ ℂ) := by
    have hmul : (U : Matrix (Fin 2) (Fin 2) ℂ) * (Q : Matrix _ _ ℂ) =
        (Q : Matrix _ _ ℂ) * Matrix.diagonal lam := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      have hj := heig (e j)
      have hRi : (R (b (e j))).ofLp i = ((U : Matrix _ _ ℂ) *ᵥ (b (e j)).ofLp) i := rfl
      have hbi : b' j = b (e j) := by simp [b']
      have hcoord : ((U : Matrix _ _ ℂ) *ᵥ (b (e j)).ofLp) i = lam j * (b (e j)).ofLp i := by
        rw [← hRi, hj]
        simp [lam]
      change ∑ k : Fin 2, (U : Matrix _ _ ℂ) i k * (b' j).ofLp k = (b' j).ofLp i * lam j
      rw [hbi]
      simpa only [Matrix.mulVec, dotProduct, mul_comm] using hcoord
    calc
      (U : Matrix _ _ ℂ) = (U : Matrix _ _ ℂ) * ((Q : Matrix _ _ ℂ) * star (Q : Matrix _ _ ℂ)) := by
        rw [Q.2.2, Matrix.mul_one]
      _ = ((U : Matrix _ _ ℂ) * (Q : Matrix _ _ ℂ)) * star (Q : Matrix _ _ ℂ) := by
        rw [Matrix.mul_assoc]
      _ = (Q : Matrix _ _ ℂ) * Matrix.diagonal lam * star (Q : Matrix _ _ ℂ) := by rw [hmul]
  have hdet : lam 0 * lam 1 = 1 := by
    have h1 : (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := U.2.2
    rw [hU_diag, det_unitary_conj, Matrix.det_diagonal, Fin.prod_univ_two] at h1
    exact h1
  have hstar0 : lam 0 * star (lam 0) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hlam_norm 0, one_pow,
      Complex.ofReal_one]
  have hlam1 : lam 1 = star (lam 0) := by
    have hne : lam 0 ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hdet; exact zero_ne_one hdet
    exact mul_left_cancel₀ hne (hdet.trans hstar0.symm)
  refine ⟨Q, lam 0, hlam_norm 0, ?_⟩
  rw [hU_diag]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hlam1]

private theorem su2_trace_eq_two_sub_dist_sq (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (U : Matrix (Fin 2) (Fin 2) ℂ).trace = ((2 - dist U 1 ^ 2 : ℝ) : ℂ) := by
  rcases su2_spectral_diag U with ⟨Q, lam, hnorm, hU⟩
  have hdist : dist U 1 = ‖lam - 1‖ := by
    rw [dist_specialUnitary_eq_norm_sub, OneMemClass.coe_one, hU]
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (Q : Matrix _ _ ℂ) * Matrix.diagonal ![1, 1] * star (Q : Matrix _ _ ℂ) := by
      have hd1 : (Matrix.diagonal ![1, 1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd1, Matrix.mul_one, Q.2.2]
    have hsub : (Q : Matrix _ _ ℂ) * Matrix.diagonal ![lam, star lam] * star (Q : Matrix _ _ ℂ) -
        (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (Q : Matrix _ _ ℂ) * Matrix.diagonal (fun i => ![lam, star lam] i - ![1, 1] i) *
          star (Q : Matrix _ _ ℂ) := by
      conv_lhs => rw [h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    rw [hsub, norm_unitary_conj, Matrix.l2_opNorm_diagonal]
    have hstar : ‖star lam - 1‖ = ‖lam - 1‖ := by
      simpa only [star_sub, star_one] using norm_star (lam - 1)
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      fin_cases i
      · simp
      · simpa using le_of_eq hstar
    · have h := norm_le_pi_norm (fun i => ![lam, star lam] i - ![1, 1] i) 0
      simpa only [Matrix.cons_val_zero] using h
  rw [hU, trace_unitary_conj, Matrix.trace_diagonal, Fin.sum_univ_two, hdist]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.add_conj]
  have hns : Complex.normSq lam = 1 := by rw [← Complex.sq_norm, hnorm, one_pow]
  have hsq : ‖lam - 1‖ ^ 2 = 2 - 2 * lam.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, hns]
    have hre : (lam * (starRingEnd ℂ) 1).re = lam.re := by simp [map_one]
    linarith
  rw [hsq]
  push_cast
  ring

private theorem su2_unitary_conj_of_trace_eq (A B : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (htr : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = (B : Matrix (Fin 2) (Fin 2) ℂ).trace) :
    ∃ Q : Matrix.unitaryGroup (Fin 2) ℂ,
      (Q : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ) *
        star (Q : Matrix (Fin 2) (Fin 2) ℂ) = (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases su2_spectral_diag A with ⟨Q₁, lam₁, hn₁, hA⟩
  rcases su2_spectral_diag B with ⟨Q₂, lam₂, hn₂, hB⟩
  have hre : lam₁.re = lam₂.re := by
    rw [hA, hB, trace_unitary_conj, trace_unitary_conj, Matrix.trace_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_two, Fin.sum_univ_two] at htr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.add_conj] at htr
    have hreal := Complex.ofReal_injective (by simpa only [← Complex.ofReal_mul,
      ← Complex.ofReal_ofNat] using htr)
    linarith
  have him_sq : lam₁.im ^ 2 = lam₂.im ^ 2 := by
    have h1 : lam₁.re ^ 2 + lam₁.im ^ 2 = 1 := by
      simpa only [Complex.normSq_apply, sq] using
        (by rw [← Complex.sq_norm, hn₁, one_pow] : Complex.normSq lam₁ = 1)
    have h2 : lam₂.re ^ 2 + lam₂.im ^ 2 = 1 := by
      simpa only [Complex.normSq_apply, sq] using
        (by rw [← Complex.sq_norm, hn₂, one_pow] : Complex.normSq lam₂ = 1)
    rw [hre] at h1
    linarith
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := Q₁
  let M₂ : Matrix (Fin 2) (Fin 2) ℂ := Q₂
  have hM₂l : star M₂ * M₂ = 1 := Q₂.2.1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
  · have hlam : lam₁ = lam₂ := Complex.ext hre him
    refine ⟨Q₁ * Q₂⁻¹, ?_⟩
    change (M₁ * star M₂) * (B : Matrix (Fin 2) (Fin 2) ℂ) * star (M₁ * star M₂) =
      (A : Matrix (Fin 2) (Fin 2) ℂ)
    rw [star_mul, star_star, hB, hA, hlam]
    change (M₁ * star M₂) * (M₂ * Matrix.diagonal ![lam₂, star lam₂] * star M₂) * (M₂ * star M₁) =
      M₁ * Matrix.diagonal ![lam₂, star lam₂] * star M₁
    calc
      (M₁ * star M₂) * (M₂ * Matrix.diagonal ![lam₂, star lam₂] * star M₂) * (M₂ * star M₁)
        = M₁ * (star M₂ * M₂) * Matrix.diagonal ![lam₂, star lam₂] * (star M₂ * M₂) * star M₁ := by
          simp only [Matrix.mul_assoc]
      _ = M₁ * Matrix.diagonal ![lam₂, star lam₂] * star M₁ := by
          rw [hM₂l, Matrix.mul_one, Matrix.mul_one]
  · have hlam : lam₁ = star lam₂ := Complex.ext hre (by simpa [Complex.star_def] using him)
    have hdiag : Matrix.diagonal ![lam₁, star lam₁] = Matrix.diagonal ![star lam₂, lam₂] := by
      rw [hlam, star_star]
    let swapU : Matrix.unitaryGroup (Fin 2) ℂ :=
      ⟨!![0, 1; 1, 0], by
        rw [Matrix.mem_unitaryGroup_iff]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose,
            Matrix.conjTranspose_apply]⟩
    let S : Matrix (Fin 2) (Fin 2) ℂ := swapU
    have hswap : S * Matrix.diagonal ![lam₂, star lam₂] * star S =
        Matrix.diagonal ![star lam₂, lam₂] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, swapU, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two,
          star_eq_conjTranspose, Matrix.conjTranspose_apply]
    refine ⟨Q₁ * swapU * Q₂⁻¹, ?_⟩
    change (M₁ * S * star M₂) * (B : Matrix (Fin 2) (Fin 2) ℂ) * star (M₁ * S * star M₂) =
      (A : Matrix (Fin 2) (Fin 2) ℂ)
    rw [star_mul, star_mul, star_star, hB, hA, hdiag]
    change (M₁ * S * star M₂) * (M₂ * Matrix.diagonal ![lam₂, star lam₂] * star M₂) *
        (M₂ * (star S * star M₁)) =
      M₁ * Matrix.diagonal ![star lam₂, lam₂] * star M₁
    calc
      (M₁ * S * star M₂) * (M₂ * Matrix.diagonal ![lam₂, star lam₂] * star M₂) *
          (M₂ * (star S * star M₁))
        = M₁ * (S * ((star M₂ * M₂) * Matrix.diagonal ![lam₂, star lam₂] * (star M₂ * M₂)) *
            star S) * star M₁ := by
          simp only [Matrix.mul_assoc]
      _ = M₁ * Matrix.diagonal ![star lam₂, lam₂] * star M₁ := by
          rw [hM₂l, Matrix.one_mul, Matrix.mul_one, hswap]

private def unitaryConjHom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix.unitaryGroup ι ℂ) :
    Matrix.specialUnitaryGroup ι ℂ →* Matrix.specialUnitaryGroup ι ℂ where
  toFun U :=
    ⟨(Q : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) * star (Q : Matrix ι ι ℂ),
      unitary_conj_mem_specialUnitary Q U⟩
  map_one' := Subtype.ext (by
    change (Q : Matrix ι ι ℂ) * (1 : Matrix ι ι ℂ) * star (Q : Matrix ι ι ℂ) = 1
    rw [Matrix.mul_one, Q.2.2])
  map_mul' U₁ U₂ := Subtype.ext (by
    let M : Matrix ι ι ℂ := Q
    have hM : star M * M = 1 := Q.2.1
    change M * ((U₁ : Matrix ι ι ℂ) * (U₂ : Matrix ι ι ℂ)) * star M =
      (M * (U₁ : Matrix ι ι ℂ) * star M) * (M * (U₂ : Matrix ι ι ℂ) * star M)
    calc
      M * ((U₁ : Matrix ι ι ℂ) * (U₂ : Matrix ι ι ℂ)) * star M
        = M * (U₁ : Matrix ι ι ℂ) * (star M * M) * (U₂ : Matrix ι ι ℂ) * star M := by
          rw [hM, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = (M * (U₁ : Matrix ι ι ℂ) * star M) * (M * (U₂ : Matrix ι ι ℂ) * star M) := by
          simp only [Matrix.mul_assoc])

private theorem dist_unitaryConjHom_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix.unitaryGroup ι ℂ) (U : Matrix.specialUnitaryGroup ι ℂ) :
    dist (unitaryConjHom Q U) 1 = dist U 1 := by
  rw [dist_specialUnitary_eq_norm_sub, dist_specialUnitary_eq_norm_sub, OneMemClass.coe_one]
  have hsub : (unitaryConjHom Q U : Matrix ι ι ℂ) - 1 =
      (Q : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ) - 1) * star (Q : Matrix ι ι ℂ) := by
    change (Q : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) * star (Q : Matrix ι ι ℂ) - 1 = _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Q.2.2]
  rw [hsub, norm_unitary_conj]

/-- **Exact balanced group commutator decomposition in `SU(2)`**: every `Δ ∈ SU(2)` (with no
smallness restriction) is an exact commutator `[V, W] = Δ` of two elements `V, W ∈ SU(2)` with
`dist V 1 ≤ √(dist Δ 1)` and `dist W 1 ≤ √(dist Δ 1)`. -/
theorem exists_exact_balanced_commutator_su2 (Δ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ V W : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ⁅V, W⁆ = Δ ∧
      dist V 1 ≤ Real.sqrt (dist Δ 1) ∧
      dist W 1 ≤ Real.sqrt (dist Δ 1) := by
  have hd_nn : 0 ≤ dist Δ 1 := dist_nonneg
  have hd_le : dist Δ 1 ≤ 2 := dist_specialUnitary_le_two Δ 1
  set s : ℝ := Real.sqrt (dist Δ 1 / 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le : s ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  set φ : ℝ := 2 * Real.arcsin s
  have hsin_half : Real.sin (φ / 2) = s := by
    have hhalf : φ / 2 = Real.arcsin s := by ring
    rw [hhalf, Real.sin_arcsin (by linarith) hs_le]
  have htr : ((⁅rotX φ, rotY φ⁆ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ).trace = (Δ : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [trace_commutator_rotX_rotY, su2_trace_eq_two_sub_dist_sq, hsin_half]
    have hs4 : s ^ 4 = dist Δ 1 ^ 2 / 4 := by
      have hs2 : s ^ 2 = dist Δ 1 / 2 := Real.sq_sqrt (by linarith)
      calc
        s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (dist Δ 1 / 2) ^ 2 := by rw [hs2]
        _ = dist Δ 1 ^ 2 / 4 := by ring
    rw [hs4]
    congr 1
    ring
  rcases su2_unitary_conj_of_trace_eq Δ ⁅rotX φ, rotY φ⁆ htr.symm with ⟨Q, hQ⟩
  let V : Matrix.specialUnitaryGroup (Fin 2) ℂ := unitaryConjHom Q (rotX φ)
  let W : Matrix.specialUnitaryGroup (Fin 2) ℂ := unitaryConjHom Q (rotY φ)
  have hconj_comm : ⁅V, W⁆ = Δ := by
    change ⁅unitaryConjHom Q (rotX φ), unitaryConjHom Q (rotY φ)⁆ = Δ
    rw [← map_commutatorElement]
    exact Subtype.ext hQ
  have hbound : 2 * |Real.sin (φ / 4)| ≤ Real.sqrt (dist Δ 1) := by
    have hq_nn : 0 ≤ φ / 4 := by
      have := Real.arcsin_nonneg.mpr hs_nn
      linarith
    have hq_le : φ / 4 ≤ Real.pi / 4 := by
      have := Real.arcsin_le_pi_div_two s
      linarith
    have hsin_nn : 0 ≤ Real.sin (φ / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hq_nn (by linarith [Real.pi_pos])
    rw [abs_of_nonneg hsin_nn]
    have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (φ / 4) := by
      rw [← Real.cos_pi_div_four]
      exact Real.antitoneOn_cos ⟨hq_nn, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hq_le
    have hdouble : 2 * Real.sin (φ / 4) * Real.cos (φ / 4) = s := by
      have h2 : φ / 2 = 2 * (φ / 4) := by ring
      rw [← Real.sin_two_mul, ← h2, hsin_half]
    have hmul : 2 * Real.sin (φ / 4) * (Real.sqrt 2 / 2) ≤ s := by
      calc
        2 * Real.sin (φ / 4) * (Real.sqrt 2 / 2)
          ≤ 2 * Real.sin (φ / 4) * Real.cos (φ / 4) :=
            mul_le_mul_of_nonneg_left hcos_ge (by positivity)
        _ = s := hdouble
    have hs_eq : Real.sqrt 2 * s = Real.sqrt (dist Δ 1) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    have hle := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg 2)
    rw [show Real.sqrt 2 * (2 * Real.sin (φ / 4) * (Real.sqrt 2 / 2)) =
        2 * Real.sin (φ / 4) * (Real.sqrt 2 * (Real.sqrt 2 / 2)) by ring,
      hsq2, mul_one, hs_eq] at hle
    exact hle
  refine ⟨V, W, hconj_comm, ?_, ?_⟩
  · rw [dist_unitaryConjHom_one, dist_rotX_one]
    exact hbound
  · rw [dist_unitaryConjHom_one, dist_rotY_one]
    exact hbound

end SU2

/-! ## Solovay–Kitaev recursive gate-synthesis theorem -/

section SolovayKitaev

open scoped Matrix.Norms.L2Operator

/-- The Solovay–Kitaev polylogarithmic depth exponent `log 5 / log (3 / 2) ≈ 3.96936 < 4`. -/
@[expose] noncomputable def skExponent : ℝ :=
  Real.log 5 / Real.log (3 / 2)

/-- The dimension-dependent contraction constant `66 * (max 1 d)²` for `SU(d)`. -/
@[expose] def skConst (d : ℕ) : ℝ :=
  66 * ((max 1 d : ℕ) : ℝ) ^ 2

theorem skExponent_pos : 0 < skExponent := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- The Solovay–Kitaev exponent `log 5 / log (3 / 2)` is strictly less than `4`. -/
theorem solovayKitaev_exponent_lt_four : skExponent < 4 := by
  rw [skExponent, div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))]
  have h5 : (5 : ℝ) < (3 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by norm_num) h5
  rw [Real.log_pow] at hlog
  simpa only [Nat.cast_ofNat] using hlog

/-- **One recursive Solovay–Kitaev refinement step in `SU(d)`**: an `ε`-net of words of length
at most `ℓ` over an inverse-closed gate set yields a `(skConst d * ε^(3/2))`-net of words of
length at most `5 * ℓ`. -/
theorem solovayKitaev_step {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Set (Matrix.specialUnitaryGroup ι ℂ)} (hS : IsInverseClosed S)
    {ℓ : ℕ} {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / (8 * (Fintype.card ι : ℝ)))
    (hnet : IsEpsNet (wordsOfLengthLe S ℓ) Set.univ ε) :
    IsEpsNet (wordsOfLengthLe S (5 * ℓ)) Set.univ
      (skConst (Fintype.card ι) * ε ^ ((3 : ℝ) / 2)) := by
  let d : ℕ := Fintype.card ι
  have hd_ge : 1 ≤ d := Fintype.card_pos
  have hdR_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
  have hε_le_one : ε ≤ 1 := hε_le.trans (by
    rw [div_le_one (by positivity)]
    linarith)
  intro U _
  rcases hnet U (Set.mem_univ U) with ⟨U₀, hU₀_mem, hU₀_dist⟩
  let Δ : Matrix.specialUnitaryGroup ι ℂ := U * U₀⁻¹
  have hΔ_dist : dist Δ 1 ≤ ε := by
    rwa [← dist_specialUnitary_eq_dist_mul_inv_one]
  rcases exists_balanced_group_commutator Δ (hΔ_dist.trans hε_le) with
    ⟨V, W, hV_dist, hW_dist, hcomm_dist⟩
  rcases hnet V (Set.mem_univ V) with ⟨V', hV'_mem, hV'_dist⟩
  rcases hnet W (Set.mem_univ W) with ⟨W', hW'_mem, hW'_dist⟩
  let U₁ : Matrix.specialUnitaryGroup ι ℂ := ⁅V', W'⁆ * U₀
  have hU₁_mem : U₁ ∈ wordsOfLengthLe S (5 * ℓ) := by
    have hcomm_mem : ⁅V', W'⁆ ∈ wordsOfLengthLe S (2 * ℓ + 2 * ℓ) :=
      commutator_mem_wordsOfLengthLe hS hV'_mem hW'_mem
    have hmul := mul_mem_wordsOfLengthLe hcomm_mem hU₀_mem
    have hlen : 2 * ℓ + 2 * ℓ + ℓ = 5 * ℓ := by omega
    rwa [hlen] at hmul
  refine ⟨U₁, hU₁_mem, ?_⟩
  have hU_eq : dist U U₁ = dist Δ ⁅V', W'⁆ := by
    calc
      dist U U₁ = dist (Δ * U₀) (⁅V', W'⁆ * U₀) := by
          simp only [Δ, U₁, inv_mul_cancel_right]
      _ = dist Δ ⁅V', W'⁆ := dist_specialUnitary_mul_right Δ ⁅V', W'⁆ U₀
  have hsqrt_le : Real.sqrt (dist Δ 1) ≤ Real.sqrt ε := Real.sqrt_le_sqrt hΔ_dist
  have hV_le : dist V 1 ≤ Real.sqrt (2 * (d : ℝ)) * Real.sqrt ε :=
    hV_dist.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
  have hW_le : dist W 1 ≤ Real.sqrt (2 * (d : ℝ)) * Real.sqrt ε :=
    hW_dist.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
  have hΔ_rpow : (dist Δ 1) ^ ((3 : ℝ) / 2) ≤ ε ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow dist_nonneg hΔ_dist (by norm_num)
  have hε_rpow : ε * Real.sqrt ε = ε ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hε_pos) (by norm_num)]
    norm_num
  have hε_sq : ε ^ 2 ≤ ε ^ ((3 : ℝ) / 2) := by
    have hsqrt_le1 : Real.sqrt ε ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hε_le_one
    calc
      ε ^ 2 = ε * ε := sq ε
      _ = (ε * Real.sqrt ε) * Real.sqrt ε := by
          rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hε_pos)]
      _ ≤ (ε * Real.sqrt ε) * 1 := mul_le_mul_of_nonneg_left hsqrt_le1 (by positivity)
      _ = ε ^ ((3 : ℝ) / 2) := by rw [mul_one, hε_rpow]
  have hd_32 : (2 * (d : ℝ)) ^ ((3 : ℝ) / 2) ≤ 3 * (d : ℝ) ^ 2 := by
    have hsq : ((2 * (d : ℝ)) ^ ((3 : ℝ) / 2)) ^ 2 ≤ (3 * (d : ℝ) ^ 2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hd_12 : Real.sqrt (2 * (d : ℝ)) ≤ 3 * (d : ℝ) ^ 2 := by
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hsq : Real.sqrt (2 * (d : ℝ)) ^ 2 ≤ (3 * (d : ℝ) ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq
  have h1_le : (1 : ℝ) ≤ 3 * (d : ℝ) ^ 2 := by nlinarith
  have hpert := dist_commutator_le V V' W W'
  have hpert_le : dist ⁅V, W⁆ ⁅V', W'⁆ ≤
      4 * Real.sqrt (2 * (d : ℝ)) * ε ^ ((3 : ℝ) / 2) + 2 * ε ^ ((3 : ℝ) / 2) := by
    have h1 : 2 * dist V V' * dist W 1 ≤ 2 * ε * (Real.sqrt (2 * (d : ℝ)) * Real.sqrt ε) := by
      gcongr
    have h2 : 2 * dist W W' * (dist V 1 + dist V V') ≤
        2 * ε * (Real.sqrt (2 * (d : ℝ)) * Real.sqrt ε + ε) := by
      gcongr
    have hsum : 2 * ε * (Real.sqrt (2 * (d : ℝ)) * Real.sqrt ε) +
        2 * ε * (Real.sqrt (2 * (d : ℝ)) * Real.sqrt ε + ε) =
        4 * Real.sqrt (2 * (d : ℝ)) * (ε * Real.sqrt ε) + 2 * ε ^ 2 := by ring
    rw [hε_rpow] at hsum
    linarith [hpert, h1, h2, hsum, hε_sq]
  have hcomm_le : dist Δ ⁅V, W⁆ ≤ 16 * (3 * (d : ℝ) ^ 2) * ε ^ ((3 : ℝ) / 2) := by
    rw [dist_comm]
    calc
      dist ⁅V, W⁆ Δ ≤ 16 * (2 * (d : ℝ)) ^ ((3 : ℝ) / 2) * (dist Δ 1) ^ ((3 : ℝ) / 2) :=
        hcomm_dist
      _ ≤ 16 * (3 * (d : ℝ) ^ 2) * ε ^ ((3 : ℝ) / 2) := by gcongr
  have htri : dist U U₁ ≤ dist Δ ⁅V, W⁆ + dist ⁅V, W⁆ ⁅V', W'⁆ := by
    rw [hU_eq]
    exact dist_triangle Δ ⁅V, W⁆ ⁅V', W'⁆
  have hmax : max 1 d = d := max_eq_right hd_ge
  have hCd : skConst d = 66 * (d : ℝ) ^ 2 := by simp [skConst, hmax]
  rw [hCd]
  have hpert_le' : 4 * Real.sqrt (2 * (d : ℝ)) * ε ^ ((3 : ℝ) / 2) + 2 * ε ^ ((3 : ℝ) / 2) ≤
      4 * (3 * (d : ℝ) ^ 2) * ε ^ ((3 : ℝ) / 2) + 2 * (3 * (d : ℝ) ^ 2) * ε ^ ((3 : ℝ) / 2) := by
    have hA : 4 * Real.sqrt (2 * (d : ℝ)) * ε ^ ((3 : ℝ) / 2) ≤
        4 * (3 * (d : ℝ) ^ 2) * ε ^ ((3 : ℝ) / 2) := by gcongr
    have hB : 2 * ε ^ ((3 : ℝ) / 2) ≤ 2 * (3 * (d : ℝ) ^ 2) * ε ^ ((3 : ℝ) / 2) := by
      have : (2 : ℝ) ≤ 2 * (3 * (d : ℝ) ^ 2) := by linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  linarith

/-- **Iterated Solovay–Kitaev recursion**: `k` recursive levels turn a `(1 / (2 * skConst d ^ 2))`
net of word length `ℓ₀` into a doubly exponentially accurate net of word length `5^k * ℓ₀`. -/
theorem solovayKitaev_iter {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Set (Matrix.specialUnitaryGroup ι ℂ)} (hS : IsInverseClosed S) {ℓ₀ : ℕ}
    (hbase : IsEpsNet (wordsOfLengthLe S ℓ₀) Set.univ
      (1 / (2 * skConst (Fintype.card ι) ^ 2))) (k : ℕ) :
    IsEpsNet (wordsOfLengthLe S (5 ^ k * ℓ₀)) Set.univ
      ((1 / skConst (Fintype.card ι) ^ 2) *
        (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ k)) := by
  let d : ℕ := Fintype.card ι
  let C : ℝ := skConst d
  have hd_ge : 1 ≤ d := Fintype.card_pos
  have hdR_ge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
  have hC_eq : C = 66 * (d : ℝ) ^ 2 := by simp [C, skConst, max_eq_right hd_ge]
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  induction k with
  | zero =>
    simpa only [pow_zero, one_mul, Real.rpow_one, one_div_mul_eq_div, div_div, mul_comm (C ^ 2) 2]
      using hbase
  | succ k ih =>
    let εk : ℝ := (1 / C ^ 2) * (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ k)
    have hεk_pos : 0 < εk := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hhalf_le : (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ k) ≤ 1 / 2 := by
      have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) hpow_ge1
      simpa only [Real.rpow_one] using h
    have hεk_le : εk ≤ 1 / (8 * (d : ℝ)) := by
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      calc
        εk ≤ (1 / C ^ 2) * (1 / 2) := mul_le_mul_of_nonneg_left hhalf_le (by positivity)
        _ = 1 / (2 * C ^ 2) := by ring
        _ ≤ 1 / (8 * (d : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, hC_eq]
            nlinarith
    have hstep := solovayKitaev_step hS hεk_pos hεk_le ih
    have hlen : 5 * (5 ^ k * ℓ₀) = 5 ^ (k + 1) * ℓ₀ := by ring
    have hacc : C * εk ^ ((3 : ℝ) / 2) =
        (1 / C ^ 2) * (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ (k + 1)) := by
      have hC_rpow : (1 / C ^ 2) ^ ((3 : ℝ) / 2) = 1 / C ^ 3 := by
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast C 2,
          ← Real.rpow_mul (le_of_lt hC_pos),
          show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = 3 by norm_num, Real.rpow_ofNat, one_div]
      have h2_rpow : ((1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ k)) ^ ((3 : ℝ) / 2) =
          (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ (k + 1)) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ]
      simp only [εk]
      rw [Real.mul_rpow (by positivity) (by positivity), hC_rpow, h2_rpow]
      field_simp [hC_pos.ne']
    rwa [hlen, hacc] at hstep

/-- **Solovay–Kitaev Gate-Synthesis Theorem for `SU(d)`**:
For any finite-dimensional special unitary group `SU(d)` and any inverse-closed universal gate
set `S ⊆ SU(d)` (`Dense (Subgroup.closure S)`), there exists a constant `C > 0` depending only on
`d` and `S` such that every `U ∈ SU(d)` and every target accuracy `ε ∈ (0, 1 / 2]` admits a gate
word `w` over `S` with `dist w.prod U ≤ ε` and polylogarithmic length
`w.length ≤ C * (log (1 / ε)) ^ (log 5 / log (3 / 2))`. -/
theorem solovay_kitaev {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (Matrix.specialUnitaryGroup ι ℂ)} (hS : IsInverseClosed S)
    (hdense : Dense (Subgroup.closure S : Set (Matrix.specialUnitaryGroup ι ℂ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Matrix.specialUnitaryGroup ι ℂ) (ε : ℝ),
      0 < ε → ε ≤ 1 / 2 →
      ∃ w : List (Matrix.specialUnitaryGroup ι ℂ),
        IsWordOver S w ∧
        dist w.prod U ≤ ε ∧
        (w.length : ℝ) ≤ C * (Real.log (1 / ε)) ^ skExponent := by
  by_cases hne : Nonempty ι
  · let d : ℕ := Fintype.card ι
    let Cd : ℝ := skConst d
    have hCd_ge : (1 : ℝ) ≤ Cd := by
      have hd1 : (1 : ℝ) ≤ ((max 1 d : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 d
      simp only [Cd, skConst]
      nlinarith
    have hε0_pos : 0 < 1 / (2 * Cd ^ 2) := by positivity
    rcases exists_epsNet_specialUnitary hS hdense hε0_pos with ⟨ℓ₀, hbase⟩
    let L₀ : ℝ := max 1 (ℓ₀ : ℝ)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    let C : ℝ := 5 * L₀ / (Real.log 2) ^ skExponent
    refine ⟨C, by positivity, fun U ε hε_pos hε_le => ?_⟩
    have h1div_ge : (2 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε_pos]
      linarith
    have hlog_ge : Real.log 2 ≤ Real.log (1 / ε) :=
      Real.log_le_log (by norm_num) h1div_ge
    let T : ℝ := Real.log (1 / ε) / Real.log 2
    have hT_ge1 : 1 ≤ T := by
      rw [one_le_div hlog2_pos]
      exact hlog_ge
    have hT_pos : 0 < T := by linarith
    let k : ℕ := Nat.ceil (Real.log T / Real.log (3 / 2))
    have hk_ge : Real.log T / Real.log (3 / 2) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_le : (k : ℝ) ≤ Real.log T / Real.log (3 / 2) + 1 := by
      exact le_of_lt (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hT_ge1)
        (le_of_lt hlog32_pos)))
    have h32_ge_T : T ≤ (3 / 2 : ℝ) ^ k := by
      have hmul : Real.log T ≤ (k : ℝ) * Real.log (3 / 2) :=
        (div_le_iff₀ hlog32_pos).mp hk_ge
      rw [← Real.log_pow] at hmul
      exact (Real.log_le_log_iff hT_pos (by positivity)).mp hmul
    have hhalf_le_ε : (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ k) ≤ ε := by
      have hlog_bound : Real.log (1 / ε) ≤ (3 / 2 : ℝ) ^ k * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right h32_ge_T (le_of_lt hlog2_pos)
        rwa [show T * Real.log 2 = Real.log (1 / ε) by
          simp only [T]; field_simp [hlog2_pos.ne']] at this
      have h2_ge : 1 / ε ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) ^ k) := by
        rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_bound
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_bound
      calc
        (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ k) = ((2 : ℝ) ^ ((3 / 2 : ℝ) ^ k))⁻¹ := by
            rw [one_div, Real.inv_rpow (by norm_num)]
        _ ≤ (1 / ε)⁻¹ := inv_anti₀ (by positivity) h2_ge
        _ = ε := by rw [one_div, inv_inv]
    have hacc_le : (1 / Cd ^ 2) * (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ k) ≤ ε := by
      have hinv_le1 : 1 / Cd ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      calc
        (1 / Cd ^ 2) * (1 / 2 : ℝ) ^ ((3 / 2 : ℝ) ^ k)
          ≤ 1 * ε := mul_le_mul hinv_le1 hhalf_le_ε (by positivity) zero_le_one
        _ = ε := one_mul ε
    rcases solovayKitaev_iter hS hbase k U (Set.mem_univ U) with
      ⟨V, ⟨w, hw_over, hw_len, rfl⟩, hw_dist⟩
    refine ⟨w, hw_over, by rw [dist_comm]; exact hw_dist.trans hacc_le, ?_⟩
    have h5k_le : (5 : ℝ) ^ k ≤ 5 * T ^ skExponent := by
      have hexp_eq : (5 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 5) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
      have hmul : (k : ℝ) * Real.log 5 ≤
          Real.log T * skExponent + Real.log 5 := by
        have h1 := mul_le_mul_of_nonneg_right hk_le (le_of_lt hlog5_pos)
        have h2 : (Real.log T / Real.log (3 / 2) + 1) * Real.log 5 =
            Real.log T * skExponent + Real.log 5 := by
          simp only [skExponent]
          ring
        linarith
      rw [hexp_eq]
      calc
        Real.exp ((k : ℝ) * Real.log 5)
          ≤ Real.exp (Real.log T * skExponent + Real.log 5) := Real.exp_le_exp.mpr hmul
        _ = Real.exp (Real.log T * skExponent) * Real.exp (Real.log 5) := Real.exp_add _ _
        _ = T ^ skExponent * 5 := by
            rw [Real.rpow_def_of_pos hT_pos, Real.exp_log (by norm_num)]
        _ = 5 * T ^ skExponent := mul_comm _ _
    have hT_rpow : T ^ skExponent = (Real.log (1 / ε)) ^ skExponent / (Real.log 2) ^ skExponent :=
      Real.div_rpow (by linarith) (le_of_lt hlog2_pos) skExponent
    calc
      (w.length : ℝ) ≤ ((5 ^ k * ℓ₀ : ℕ) : ℝ) := by exact_mod_cast hw_len
      _ = (5 : ℝ) ^ k * (ℓ₀ : ℝ) := by push_cast; ring
      _ ≤ (5 * T ^ skExponent) * L₀ :=
          mul_le_mul h5k_le (le_max_right 1 (ℓ₀ : ℝ)) (Nat.cast_nonneg _) (by positivity)
      _ = C * (Real.log (1 / ε)) ^ skExponent := by
          rw [hT_rpow]
          simp only [C]
          ring
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, fun U ε hε_pos hε_le => ?_⟩
    refine ⟨[], fun _ h => by simp at h, ?_, ?_⟩
    · have hU1 : (1 : Matrix.specialUnitaryGroup ι ℂ) = U := by
        apply Subtype.ext
        exact Subsingleton.elim _ _
      simp [hU1, le_of_lt hε_pos]
    · have hlog_nn : 0 ≤ Real.log (1 / ε) :=
        Real.log_nonneg (by rw [one_le_div hε_pos]; linarith)
      simp only [List.length_nil, Nat.cast_zero, one_mul]
      exact Real.rpow_nonneg hlog_nn _

/-- Corollary of `solovay_kitaev` with explicit quartic-logarithm depth bound
`O((log (1 / ε)) ^ 4)` for `0 < ε ≤ 1 / e`. -/
theorem solovay_kitaev_polylog_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (Matrix.specialUnitaryGroup ι ℂ)} (hS : IsInverseClosed S)
    (hdense : Dense (Subgroup.closure S : Set (Matrix.specialUnitaryGroup ι ℂ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Matrix.specialUnitaryGroup ι ℂ) (ε : ℝ),
      0 < ε → ε ≤ (Real.exp 1)⁻¹ →
      ∃ w : List (Matrix.specialUnitaryGroup ι ℂ),
        IsWordOver S w ∧
        dist w.prod U ≤ ε ∧
        (w.length : ℝ) ≤ C * (Real.log (1 / ε)) ^ (4 : ℕ) := by
  rcases solovay_kitaev hS hdense with ⟨C, hC_pos, hSK⟩
  refine ⟨C, hC_pos, fun U ε hε_pos hε_le => ?_⟩
  have he_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hε_half : ε ≤ 1 / 2 := hε_le.trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) he_ge2)
  rcases hSK U ε hε_pos hε_half with ⟨w, hw_over, hw_dist, hw_len⟩
  refine ⟨w, hw_over, hw_dist, hw_len.trans ?_⟩
  have hlog_ge1 : 1 ≤ Real.log (1 / ε) := by
    conv_lhs => rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    rw [le_div_iff₀ hε_pos]
    have hmul := mul_le_mul_of_nonneg_left hε_le (le_of_lt (Real.exp_pos 1))
    rwa [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at hmul
  have hrpow : (Real.log (1 / ε)) ^ skExponent ≤ (Real.log (1 / ε)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (le_of_lt solovayKitaev_exponent_lt_four)
  exact mul_le_mul_of_nonneg_left hrpow (le_of_lt hC_pos)

/-- **Solovay–Kitaev synthesis for `U(d)` up to global phase**: any universal inverse-closed
gate set `S ⊆ SU(d)` approximates every unitary matrix `U ∈ U(d)` up to a scalar phase `e^{i φ}`
in polylogarithmic depth `O((log (1 / ε)) ^ skExponent)`. -/
theorem solovay_kitaev_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Set (Matrix.specialUnitaryGroup ι ℂ)} (hS : IsInverseClosed S)
    (hdense : Dense (Subgroup.closure S : Set (Matrix.specialUnitaryGroup ι ℂ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Matrix.unitaryGroup ι ℂ) (ε : ℝ),
      0 < ε → ε ≤ 1 / 2 →
      ∃ (φ : ℝ) (w : List (Matrix.specialUnitaryGroup ι ℂ)),
        IsWordOver S w ∧
        ‖Complex.exp (Complex.I * (φ : ℂ)) • (w.prod : Matrix ι ι ℂ) -
          (U : Matrix ι ι ℂ)‖ ≤ ε ∧
        (w.length : ℝ) ≤ C * (Real.log (1 / ε)) ^ skExponent := by
  rcases solovay_kitaev hS hdense with ⟨C, hC_pos, hSK⟩
  refine ⟨C, hC_pos, fun U ε hε_pos hε_le => ?_⟩
  rcases exists_phase_mul_specialUnitary U with ⟨φ, U₀, hU⟩
  rcases hSK U₀ ε hε_pos hε_le with ⟨w, hw_over, hw_dist, hw_len⟩
  refine ⟨φ, w, hw_over, ?_, hw_len⟩
  rw [hU, ← smul_sub, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
  rwa [dist_specialUnitary_eq_norm_sub] at hw_dist

end SolovayKitaev

/-! ## Concrete instantiation: explicit finite universal gate set in `SU(2)` -/

section ConcreteSU2Universal

open scoped Matrix.Norms.L2Operator

/-- Explicit finite inverse-closed single-qubit gate set `{R_z(2), R_z(-2), R_x(2), R_x(-2)}`
in `SU(2)`. -/
noncomputable def universalRotationsSU2 : Finset (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  {rotZ 2, rotZ (-2), rotX 2, rotX (-2)}

theorem universalRotationsSU2_isInverseClosed :
    IsInverseClosed (universalRotationsSU2 : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  intro g hg
  simp only [universalRotationsSU2, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hg ⊢
  rcases hg with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (rotZ_inv 2))
  · exact Or.inl (by rw [rotZ_inv, neg_neg])
  · exact Or.inr (Or.inr (Or.inr (rotX_inv 2)))
  · exact Or.inr (Or.inr (Or.inl (by rw [rotX_inv, neg_neg])))

private theorem su2_entries (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
    (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((U : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ∧
    ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 + ‖(U : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  have hMdet : M.det = 1 := U.2.2
  have hMstar : star M * M = 1 := U.2.1.1
  have hadj : Matrix.adjugate M = star M := by
    have h1 : M * Matrix.adjugate M = 1 := by
      rw [Matrix.mul_adjugate, hMdet, one_smul]
    calc
      Matrix.adjugate M = (star M * M) * Matrix.adjugate M := by rw [hMstar, Matrix.one_mul]
      _ = star M * (M * Matrix.adjugate M) := by rw [Matrix.mul_assoc]
      _ = star M := by rw [h1, Matrix.mul_one]
  have h00 := congrFun (congrFun hadj 0) 0
  have h01 := congrFun (congrFun hadj 0) 1
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    star_eq_conjTranspose, Matrix.conjTranspose_apply] at h00 h01
  have hcol := congrFun (congrFun hMstar 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hcol
  simp only [star_eq_conjTranspose, Matrix.conjTranspose_apply] at hcol
  have hnorm : ‖M 0 0‖ ^ 2 + ‖M 1 0‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hcol
    simp only [Complex.add_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  exact ⟨h00, by linear_combination -h01, hnorm⟩

/-- **Z–X–Z Euler angle decomposition** of `SU(2)`: every `U ∈ SU(2)` factors as
`rotZ α * rotX β * rotZ γ`. -/
theorem su2_euler_zxz (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β γ : ℝ, rotZ α * rotX β * rotZ γ = U := by
  set a : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  rcases su2_entries U with ⟨h11, h01, hnorm⟩
  have ha_le : ‖a‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg b]
  set β : ℝ := 2 * Real.arccos ‖a‖
  have hcos : Real.cos (β / 2) = ‖a‖ := by
    rw [show β / 2 = Real.arccos ‖a‖ by ring,
      Real.cos_arccos (by linarith [norm_nonneg a]) ha_le]
  have hsin : Real.sin (β / 2) = ‖b‖ := by
    rw [show β / 2 = Real.arccos ‖a‖ by ring, Real.sin_arccos,
      show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg b)]
  set φa : ℝ := -Complex.arg a
  set φb : ℝ := Complex.arg (Complex.I * b)
  set α : ℝ := φa + φb
  set γ : ℝ := φa - φb
  refine ⟨α, β, γ, ?_⟩
  have ha_eq : (Real.cos (β / 2) : ℂ) * Complex.exp (-(Complex.I * (φa : ℂ))) = a := by
    rw [hcos]
    have h := Complex.norm_mul_exp_arg_mul_I a
    have heq : -(Complex.I * (φa : ℂ)) = (Complex.arg a : ℂ) * Complex.I := by
      simp only [φa, Complex.ofReal_neg]
      ring
    rw [heq]
    exact h
  have hb_eq : -(Complex.I * (Real.sin (β / 2) : ℂ)) * Complex.exp (Complex.I * (φb : ℂ)) = b := by
    rw [hsin]
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.I * b)
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm ((Complex.arg (Complex.I * b) : ℂ)) Complex.I]
      at h
    have hmul := congrArg (fun z : ℂ => (-Complex.I) * z) h
    have hI : (-Complex.I) * (Complex.I * b) = b := by
      linear_combination -b * Complex.I_mul_I
    rw [hI] at hmul
    simpa only [φb, mul_assoc, neg_mul] using hmul
  let V : Matrix.specialUnitaryGroup (Fin 2) ℂ := rotZ α * rotX β * rotZ γ
  have hV00 : (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a := by
    simp only [V, Submonoid.coe_mul, rotZ, rotX_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero]
    have hexp : Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ))) * (Real.cos (β / 2) : ℂ) *
        Complex.exp (-(Complex.I * ((γ / 2 : ℝ) : ℂ))) =
        (Real.cos (β / 2) : ℂ) * Complex.exp (-(Complex.I * (φa : ℂ))) := by
      rw [mul_right_comm, ← Complex.exp_add, mul_comm]
      congr 2
      simp only [α, γ]
      push_cast
      ring
    rw [hexp, ha_eq]
  have hV10 : (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = b := by
    simp only [V, Submonoid.coe_mul, rotZ, rotX_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte, Fin.isValue, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]
    have hexp : Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
        -(Complex.I * (Real.sin (β / 2) : ℂ)) *
        Complex.exp (-(Complex.I * ((γ / 2 : ℝ) : ℂ))) =
        -(Complex.I * (Real.sin (β / 2) : ℂ)) * Complex.exp (Complex.I * (φb : ℂ)) := by
      rw [mul_right_comm, ← Complex.exp_add, mul_comm]
      congr 2
      simp only [α, γ]
      push_cast
      ring
    rw [hexp, hb_eq]
  rcases su2_entries V with ⟨hV11, hV01, -⟩
  apply Subtype.ext
  ext i j
  change (V : Matrix (Fin 2) (Fin 2) ℂ) i j = (U : Matrix (Fin 2) (Fin 2) ℂ) i j
  fin_cases i <;> fin_cases j
  · exact hV00
  · change (V : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [hV01, hV10, h01]
  · exact hV10
  · change (V : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [hV11, hV00, h11]

private theorem continuous_rotZ : Continuous rotZ := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j
  · change Continuous fun θ : ℝ => Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))
    fun_prop
  · change Continuous fun _ : ℝ => (0 : ℂ)
    fun_prop
  · change Continuous fun _ : ℝ => (0 : ℂ)
    fun_prop
  · change Continuous fun θ : ℝ => Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    fun_prop

private theorem continuous_rotX : Continuous rotX := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun θ : ℝ =>
    (hadamardU2 : Matrix (Fin 2) (Fin 2) ℂ) * (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ) *
      star (hadamardU2 : Matrix (Fin 2) (Fin 2) ℂ)
  have hcont : Continuous (fun θ : ℝ => (rotZ θ : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_subtype_val.comp continuous_rotZ
  exact (continuous_const.mul hcont).mul continuous_const

/-- The finite gate set `universalRotationsSU2` generates a dense subgroup of `SU(2)`. -/
theorem universalRotationsSU2_dense :
    Dense (Subgroup.closure
      (universalRotationsSU2 : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
      Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  let _ : IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    { continuous_mul := continuous_induced_rng.mpr
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd))
      continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star }
  let S : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ) := universalRotationsSU2
  let K : Subgroup (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    (Subgroup.closure S).topologicalClosure
  have hirr : Irrational (2 / (4 * Real.pi)) := by
    have heq : (2 : ℝ) / (4 * Real.pi) = (((2 : ℚ) : ℝ) * Real.pi)⁻¹ := by
      push_cast
      field_simp [Real.pi_pos.ne']
      ring
    rw [heq]
    exact (irrational_pi.ratCast_mul (by norm_num : (2 : ℚ) ≠ 0)).inv
  have hdense_add : Dense (AddSubgroup.closure ({2, 4 * Real.pi} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hirr
  have hrotZ_mem : ∀ θ : ℝ, rotZ θ ∈ K := by
    intro θ
    have himg : rotZ '' (AddSubgroup.closure ({2, 4 * Real.pi} : Set ℝ) : Set ℝ) ⊆
        (Subgroup.closure S : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
      rintro _ ⟨x, hx, rfl⟩
      refine AddSubgroup.closure_induction
        (p := fun y _ => rotZ y ∈ Subgroup.closure S)
        (fun y hy => ?_)
        (by rw [rotZ_zero]; exact one_mem _)
        (fun y z _ _ hy hz => by rw [rotZ_add]; exact mul_mem hy hz)
        (fun y _ hy => by rw [← rotZ_inv]; exact inv_mem hy) hx
      rcases hy with rfl | rfl
      · exact Subgroup.subset_closure (by simp [S, universalRotationsSU2])
      · rw [rotZ_four_pi]; exact one_mem _
    have hcl : rotZ θ ∈ closure
        (rotZ '' (AddSubgroup.closure ({2, 4 * Real.pi} : Set ℝ) : Set ℝ)) :=
      image_closure_subset_closure_image continuous_rotZ ⟨θ, hdense_add θ, rfl⟩
    exact closure_mono himg hcl
  have hrotX_mem : ∀ θ : ℝ, rotX θ ∈ K := by
    intro θ
    have himg : rotX '' (AddSubgroup.closure ({2, 4 * Real.pi} : Set ℝ) : Set ℝ) ⊆
        (Subgroup.closure S : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
      rintro _ ⟨x, hx, rfl⟩
      refine AddSubgroup.closure_induction
        (p := fun y _ => rotX y ∈ Subgroup.closure S)
        (fun y hy => ?_)
        (by rw [rotX_zero]; exact one_mem _)
        (fun y z _ _ hy hz => by rw [rotX_add]; exact mul_mem hy hz)
        (fun y _ hy => by rw [← rotX_inv]; exact inv_mem hy) hx
      rcases hy with rfl | rfl
      · exact Subgroup.subset_closure (by simp [S, universalRotationsSU2])
      · rw [rotX_four_pi]; exact one_mem _
    have hcl : rotX θ ∈ closure
        (rotX '' (AddSubgroup.closure ({2, 4 * Real.pi} : Set ℝ) : Set ℝ)) :=
      image_closure_subset_closure_image continuous_rotX ⟨θ, hdense_add θ, rfl⟩
    exact closure_mono himg hcl
  rw [dense_iff_closure_eq]
  ext U
  simp only [Set.mem_univ, iff_true]
  rcases su2_euler_zxz U with ⟨α, β, γ, rfl⟩
  exact mul_mem (mul_mem (hrotZ_mem α) (hrotX_mem β)) (hrotZ_mem γ)

/-- **Concrete non-vacuous instantiation of Solovay–Kitaev**: every single-qubit special unitary
`U ∈ SU(2)` can be approximated to any accuracy `ε ∈ (0, 1 / 2]` by a word over the explicit
4-gate set `{R_z(2), R_z(-2), R_x(2), R_x(-2)}` of length `≤ C * (log (1 / ε)) ^ skExponent`. -/
theorem solovay_kitaev_universalRotationsSU2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (ε : ℝ),
      0 < ε → ε ≤ 1 / 2 →
      ∃ w : List (Matrix.specialUnitaryGroup (Fin 2) ℂ),
        IsWordOver (universalRotationsSU2 : Set (Matrix.specialUnitaryGroup (Fin 2) ℂ)) w ∧
        dist w.prod U ≤ ε ∧
        (w.length : ℝ) ≤ C * (Real.log (1 / ε)) ^ skExponent :=
  solovay_kitaev universalRotationsSU2_isInverseClosed universalRotationsSU2_dense

end ConcreteSU2Universal

end Cslib.Quantum.Synthesis
