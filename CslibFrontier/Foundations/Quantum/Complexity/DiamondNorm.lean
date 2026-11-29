/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Complexity.Channels
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diamond norm and SDP weak duality for channel distinguishability

This module defines the completely bounded trace norm (**diamond norm**) of finite-dimensional
linear superoperators and establishes its norm laws, its operational Holevo–Helstrom channel
distinguishability bound, and semidefinite programming weak duality via the Choi matrix.

## Main definitions

* `Cslib.Quantum.diamondNorm`: the diamond norm `‖Φ‖_◇ = sup { ‖(Φ ⊗ id)(X)‖₁ | ‖X‖₁ ≤ 1 }`.

## Main results

* `Cslib.Quantum.norm_entry_le_traceNorm`: every entry of a complex matrix has modulus at most
  its trace norm.
* `Cslib.Quantum.diamondNorm_nonneg`, `Cslib.Quantum.diamondNorm_add_le`,
  `Cslib.Quantum.diamondNorm_smul`, `Cslib.Quantum.diamondNorm_eq_zero_iff`: norm axioms for
  the diamond norm.
* `Cslib.Quantum.diamondNorm_eq_one_of_channel`, `Cslib.Quantum.diamondNorm_sub_le_two`:
  every CPTP channel has diamond norm `1`, so any two channels lie within diamond distance `2`.
* `Cslib.Quantum.channel_distinguish_prob_le_diamondNorm`: Holevo–Helstrom bound on
  distinguishing two quantum channels with an entangled probe state.
* `Cslib.Quantum.traceDistance_tensorId_le_of_choi_le`: SDP weak duality bounding channel
  output trace distance via a positive semidefinite majorant of the Choi matrix difference.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

section DiamondNorm

variable {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Every matrix entry has modulus bounded by the matrix's trace norm. -/
theorem norm_entry_le_traceNorm (X : Matrix ι ι ℂ) (i j : ι) : ‖X i j‖ ≤ X.traceNorm := by
  let H := CFC.sqrt (Xᴴ * X)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  obtain ⟨U, hU, hUX⟩ := X.exists_unitary_polar
  let Q := CFC.sqrt H
  have hQ : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hQ2 : Q * Q = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 (Q *ᵥ (Uᴴ *ᵥ Pi.single i 1))
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (Q *ᵥ Pi.single j 1)
  have hinner : inner ℂ u v = X i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (Q *ᵥ (Uᴴ *ᵥ Pi.single i 1)) ⬝ᵥ (Q *ᵥ Pi.single j 1) = X i j
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hQ.isHermitian.eq, hQ2,
      star_mulVec, vecMul_vecMul, conjTranspose_conjTranspose, hUX]
    simp [vecMul, dotProduct, Pi.single_apply]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [hinner] at hcs
  have hnorm_sq (w : ι → ℂ) (hw : ∑ a, ‖w a‖ ^ 2 = 1) :
      ‖WithLp.toLp 2 (Q *ᵥ w)‖ ^ 2 ≤ X.traceNorm := by
    have h1 : ‖WithLp.toLp 2 (Q *ᵥ w)‖ ^ 2 = (star w ⬝ᵥ (H *ᵥ w)).re := by
      have hi : (inner ℂ (WithLp.toLp 2 (Q *ᵥ w)) (WithLp.toLp 2 (Q *ᵥ w))).re =
          ‖WithLp.toLp 2 (Q *ᵥ w)‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (inner_self_eq_norm_sq (𝕜 := ℂ) (WithLp.toLp 2 (Q *ᵥ w)))
      rw [← hi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change (star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)).re = _
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hQ.isHermitian.eq, hQ2,
        ← dotProduct_mulVec]
    rw [h1]
    let P : Matrix ι ι ℂ := vecMulVec w (star w)
    have hP : P.PosSemidef := posSemidef_vecMulVec_self_star w
    have hPle : P ≤ 1 := by
      rw [Matrix.le_iff]
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_one.sub hP.isHermitian) fun z => ?_
      have hcz : ‖dotProduct (star w) z‖ ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 z‖ := by
        have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 w) (WithLp.toLp 2 z)
        rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
      have hwn : ‖WithLp.toLp 2 w‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, hw, one_pow]
      rw [hwn, one_mul] at hcz
      have hsq : ‖dotProduct (star w) z‖ ^ 2 ≤ ‖WithLp.toLp 2 z‖ ^ 2 := by
        nlinarith [norm_nonneg (dotProduct (star w) z), norm_nonneg (WithLp.toLp 2 z)]
      have hquad : star z ⬝ᵥ ((1 - P) *ᵥ z) =
          (((‖WithLp.toLp 2 z‖ ^ 2 - ‖dotProduct (star w) z‖ ^ 2 : ℝ)) : ℂ) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
        have hz1 : star z ⬝ᵥ z = ((‖WithLp.toLp 2 z‖ ^ 2 : ℝ) : ℂ) := by
          have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 z)
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
          change star z ⬝ᵥ z = (‖WithLp.toLp 2 z‖ : ℂ) ^ 2 at h
          rwa [← Complex.ofReal_pow] at h
        have hz2 : star z ⬝ᵥ (P *ᵥ z) = ((‖dotProduct (star w) z‖ ^ 2 : ℝ) : ℂ) := by
          have hPmul : P *ᵥ z = (dotProduct (star w) z) • w := by
            ext a
            simp only [P, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hPmul, dotProduct_smul, smul_eq_mul]
          have hstar : dotProduct (star z) w = star (dotProduct (star w) z) := by
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
          rw [hstar, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        rw [hz1, hz2, Complex.ofReal_sub]
      rw [hquad]
      exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hsq)
    have htr : (P * H).trace = star w ⬝ᵥ (H *ᵥ w) := by
      rw [Matrix.trace_mul_comm, show P = vecMulVec w (star w) from rfl, Matrix.mul_vecMulVec,
        Matrix.trace_vecMulVec, dotProduct_comm]
    have hle := re_trace_mul_mono_right hH hPle
    rw [Matrix.mul_one, Matrix.trace_mul_comm, htr] at hle
    exact hle
  have hu_unit : ∑ a : ι, ‖(Uᴴ *ᵥ Pi.single i (1 : ℂ)) a‖ ^ 2 = 1 := by
    have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
    have h1 : ‖WithLp.toLp 2 (Uᴴ *ᵥ Pi.single i (1 : ℂ))‖ ^ 2 = 1 := by
      have hi : (inner ℂ (WithLp.toLp 2 (Uᴴ *ᵥ Pi.single i (1 : ℂ)))
          (WithLp.toLp 2 (Uᴴ *ᵥ Pi.single i (1 : ℂ)))).re =
          ‖WithLp.toLp 2 (Uᴴ *ᵥ Pi.single i (1 : ℂ))‖ ^ 2 := by
        simpa only [RCLike.re_to_complex] using
          (inner_self_eq_norm_sq (𝕜 := ℂ) (WithLp.toLp 2 (Uᴴ *ᵥ Pi.single i (1 : ℂ))))
      rw [← hi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change (star (Uᴴ *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ *ᵥ Pi.single i (1 : ℂ))).re = 1
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, conjTranspose_conjTranspose,
        ← dotProduct_mulVec, hUU, Matrix.one_mulVec]
      simp [dotProduct_single]
    rwa [EuclideanSpace.norm_sq_eq] at h1
  have hv_unit : ∑ a : ι, ‖(Pi.single j (1 : ℂ) : ι → ℂ) a‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    simp
  have hu_le : ‖u‖ ^ 2 ≤ X.traceNorm := hnorm_sq _ hu_unit
  have hv_le : ‖v‖ ^ 2 ≤ X.traceNorm := hnorm_sq _ hv_unit
  have htr_nn : 0 ≤ X.traceNorm := traceNorm_nonneg X
  have hprod : (‖u‖ * ‖v‖) ^ 2 ≤ X.traceNorm ^ 2 := by
    rw [mul_pow, sq X.traceNorm]
    exact mul_le_mul hu_le hv_le (sq_nonneg _) htr_nn
  have huv_le : ‖u‖ * ‖v‖ ≤ X.traceNorm := by
    nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]
  exact hcs.trans huv_le

/-- The trace norm of a finite sum of square matrices is at most the sum of their trace norms. -/
private theorem traceNorm_sum_le {β : Type*} (s : Finset β) (f : β → Matrix κ κ ℂ) :
    (∑ x ∈ s, f x).traceNorm ≤ ∑ x ∈ s, (f x).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add_right ih _)

/-- The **diamond norm** (completely bounded trace norm) of a linear superoperator `Φ`:
`‖Φ‖_◇ = sup { ‖(Φ ⊗ id_ι)(X)‖₁ | ‖X‖₁ ≤ 1 }`. -/
@[expose] noncomputable def diamondNorm (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : ℝ :=
  sSup { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 ∧
    r = (tensorId Φ ι X).traceNorm }

private theorem diamondNorm_set_nonempty (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 ∧
      r = (tensorId Φ ι X).traceNorm }.Nonempty :=
  ⟨0, 0, by simp, by simp⟩

private theorem diamondNorm_set_bddAbove (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    BddAbove { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 ∧
      r = (tensorId Φ ι X).traceNorm } := by
  refine ⟨∑ p : ι × ι, ∑ q : ι × ι, (tensorId Φ ι (Matrix.single p q 1)).traceNorm, ?_⟩
  rintro r ⟨X, hX, rfl⟩
  calc
    (tensorId Φ ι X).traceNorm
        = (∑ p : ι × ι, ∑ q : ι × ι, X p q • tensorId Φ ι (Matrix.single p q 1)).traceNorm := by
          conv_lhs => rw [matrix_eq_sum_single X]
          simp only [map_sum, map_smul]
    _ ≤ ∑ p : ι × ι, ∑ q : ι × ι, (X p q • tensorId Φ ι (Matrix.single p q 1)).traceNorm :=
          (traceNorm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => traceNorm_sum_le _ _)
    _ = ∑ p : ι × ι, ∑ q : ι × ι, ‖X p q‖ * (tensorId Φ ι (Matrix.single p q 1)).traceNorm := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => traceNorm_smul _ _
    _ ≤ ∑ p : ι × ι, ∑ q : ι × ι, (tensorId Φ ι (Matrix.single p q 1)).traceNorm := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          have hle : ‖X p q‖ ≤ 1 := (norm_entry_le_traceNorm X p q).trans hX
          calc
            ‖X p q‖ * (tensorId Φ ι (Matrix.single p q 1)).traceNorm
                ≤ 1 * (tensorId Φ ι (Matrix.single p q 1)).traceNorm :=
                  mul_le_mul_of_nonneg_right hle (traceNorm_nonneg _)
            _ = (tensorId Φ ι (Matrix.single p q 1)).traceNorm := one_mul _

/-- The diamond norm is nonnegative. -/
theorem diamondNorm_nonneg (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : 0 ≤ diamondNorm Φ := by
  have h0 : (0 : ℝ) ∈ { r : ℝ | ∃ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 ∧
      r = (tensorId Φ ι X).traceNorm } := ⟨0, by simp, by simp⟩
  exact le_csSup (diamondNorm_set_bddAbove Φ) h0

/-- For every matrix `X` with `‖X‖₁ ≤ 1`, `‖(Φ ⊗ id)(X)‖₁ ≤ ‖Φ‖_◇`. -/
theorem traceNorm_tensorId_le_diamondNorm_of_le_one (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    {X : Matrix (ι × ι) (ι × ι) ℂ} (hX : X.traceNorm ≤ 1) :
    (tensorId Φ ι X).traceNorm ≤ diamondNorm Φ :=
  le_csSup (diamondNorm_set_bddAbove Φ) ⟨X, hX, rfl⟩

/-- Scaling bound: `‖(Φ ⊗ id)(X)‖₁ ≤ ‖Φ‖_◇ · ‖X‖₁` for every matrix `X`. -/
theorem traceNorm_tensorId_le_diamondNorm (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (ι × ι) (ι × ι) ℂ) :
    (tensorId Φ ι X).traceNorm ≤ diamondNorm Φ * X.traceNorm := by
  by_cases h0 : X.traceNorm = 0
  · have hX0 : X = 0 := (traceNorm_eq_zero_iff X).mp h0
    simp [hX0]
  · have hpos : 0 < X.traceNorm := lt_of_le_of_ne (traceNorm_nonneg X) (Ne.symm h0)
    let Y : Matrix (ι × ι) (ι × ι) ℂ := ((X.traceNorm⁻¹ : ℝ) : ℂ) • X
    have hY : Y.traceNorm ≤ 1 := by
      rw [traceNorm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    have hle := traceNorm_tensorId_le_diamondNorm_of_le_one Φ hY
    rw [map_smul, traceNorm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos] at hle
    exact hle.trans_eq (mul_comm _ _)

/-- Upper-bound characterization of the diamond norm. -/
theorem diamondNorm_le_iff (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) {b : ℝ} :
    diamondNorm Φ ≤ b ↔
      ∀ X : Matrix (ι × ι) (ι × ι) ℂ, X.traceNorm ≤ 1 → (tensorId Φ ι X).traceNorm ≤ b := by
  constructor
  · intro h X hX
    exact (traceNorm_tensorId_le_diamondNorm_of_le_one Φ hX).trans h
  · intro h
    refine csSup_le (diamondNorm_set_nonempty Φ) ?_
    rintro r ⟨X, hX, rfl⟩
    exact h X hX

/-- The zero superoperator has diamond norm zero. -/
@[simp] theorem diamondNorm_zero :
    diamondNorm (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) = 0 := by
  refine le_antisymm ?_ (diamondNorm_nonneg _)
  rw [diamondNorm_le_iff]
  intro X _
  have hz : tensorId (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) ι X = 0 := by
    ext p q
    rfl
  rw [hz, traceNorm_zero]

/-- Negation preserves the diamond norm. -/
@[simp] theorem diamondNorm_neg (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondNorm (-Φ) = diamondNorm Φ := by
  have hneg (X : Matrix (ι × ι) (ι × ι) ℂ) : tensorId (-Φ) ι X = -(tensorId Φ ι X) := by
    ext p q
    rfl
  refine le_antisymm ?_ ?_
  · rw [diamondNorm_le_iff]
    intro X hX
    rw [hneg, traceNorm_neg]
    exact traceNorm_tensorId_le_diamondNorm_of_le_one Φ hX
  · rw [diamondNorm_le_iff]
    intro X hX
    have h1 := traceNorm_tensorId_le_diamondNorm_of_le_one (-Φ) hX
    rwa [hneg, traceNorm_neg] at h1

/-- **Triangle inequality** for the diamond norm. -/
theorem diamondNorm_add_le (Φ₁ Φ₂ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondNorm (Φ₁ + Φ₂) ≤ diamondNorm Φ₁ + diamondNorm Φ₂ := by
  rw [diamondNorm_le_iff]
  intro X hX
  rw [tensorId_add]
  exact (traceNorm_add_le _ _).trans
    (add_le_add (traceNorm_tensorId_le_diamondNorm_of_le_one Φ₁ hX)
      (traceNorm_tensorId_le_diamondNorm_of_le_one Φ₂ hX))

/-- Absolute homogeneity of the diamond norm. -/
theorem diamondNorm_smul (c : ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondNorm (c • Φ) = ‖c‖ * diamondNorm Φ := by
  refine le_antisymm ?_ ?_
  · rw [diamondNorm_le_iff]
    intro X hX
    rw [tensorId_smul, traceNorm_smul]
    exact mul_le_mul_of_nonneg_left (traceNorm_tensorId_le_diamondNorm_of_le_one Φ hX)
      (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos, diamondNorm_le_iff]
      intro X hX
      rw [le_div_iff₀' hcpos, ← traceNorm_smul, ← tensorId_smul]
      exact traceNorm_tensorId_le_diamondNorm_of_le_one (c • Φ) hX

/-- A superoperator has diamond norm zero if and only if it is zero. -/
theorem diamondNorm_eq_zero_iff (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondNorm Φ = 0 ↔ Φ = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, diamondNorm_zero]⟩
  ext X k₁ k₂
  by_cases hι : IsEmpty ι
  · have hX : X = 0 := by ext i; exact hι.elim i
    rw [hX, map_zero]
    rfl
  · rw [not_isEmpty_iff] at hι
    let i₀ : ι := Classical.choice hι
    let E : Matrix ι ι ℂ := Matrix.single i₀ i₀ 1
    have hzero : (tensorId Φ ι (X ⊗ₖ E)).traceNorm = 0 := by
      have hle := traceNorm_tensorId_le_diamondNorm Φ (X ⊗ₖ E)
      rw [h, zero_mul] at hle
      exact le_antisymm hle (traceNorm_nonneg _)
    rw [tensorId_kronecker, traceNorm_eq_zero_iff] at hzero
    have hval := congrFun (congrFun hzero (k₁, i₀)) (k₂, i₀)
    change Φ X k₁ k₂ = 0
    simpa only [kroneckerMap_apply, E, Matrix.single_apply, and_self, ite_true, mul_one,
      Matrix.zero_apply] using hval

/-- Every CPTP quantum channel on a nonempty register has diamond norm equal to `1`. -/
theorem diamondNorm_eq_one_of_channel [Nonempty ι] (Φ : QuantumChannel ι κ) :
    diamondNorm Φ.toLinearMap = 1 := by
  refine le_antisymm ?_ ?_
  · rw [diamondNorm_le_iff]
    intro X hX
    exact ((Φ.tensorId ι).traceNorm_le X).trans hX
  · let ρ : Matrix (ι × ι) (ι × ι) ℂ := maximallyMixed (ι × ι)
    have hρ : IsDensityMatrix ρ := isDensityMatrix_maximallyMixed
    have hΦρ : IsDensityMatrix (Φ.tensorId ι ρ) := (Φ.tensorId ι).map_isDensityMatrix hρ
    have hle := traceNorm_tensorId_le_diamondNorm_of_le_one Φ.toLinearMap hρ.traceNorm_eq_one.le
    change (Φ.tensorId ι ρ).traceNorm ≤ diamondNorm Φ.toLinearMap at hle
    rwa [hΦρ.traceNorm_eq_one] at hle

/-- The diamond distance between any two CPTP channels is at most `2`. -/
theorem diamondNorm_sub_le_two [Nonempty ι] (Φ₁ Φ₂ : QuantumChannel ι κ) :
    diamondNorm (Φ₁.toLinearMap - Φ₂.toLinearMap) ≤ 2 := by
  calc
    diamondNorm (Φ₁.toLinearMap - Φ₂.toLinearMap)
        = diamondNorm (Φ₁.toLinearMap + (-Φ₂.toLinearMap)) := by rw [sub_eq_add_neg]
    _ ≤ diamondNorm Φ₁.toLinearMap + diamondNorm (-Φ₂.toLinearMap) := diamondNorm_add_le _ _
    _ = 1 + 1 := by rw [diamondNorm_neg, diamondNorm_eq_one_of_channel,
        diamondNorm_eq_one_of_channel]
    _ = 2 := by norm_num

/-- Post-processing by a CPTP channel cannot increase the diamond norm. -/
theorem diamondNorm_channel_comp_le [Fintype γ] [DecidableEq γ]
    (Ψ : QuantumChannel κ γ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    diamondNorm (Ψ.toLinearMap.comp Φ) ≤ diamondNorm Φ := by
  rw [diamondNorm_le_iff]
  intro X hX
  rw [tensorId_comp, LinearMap.comp_apply]
  exact ((Ψ.tensorId ι).traceNorm_le _).trans (traceNorm_tensorId_le_diamondNorm_of_le_one Φ hX)

/-- **Operational Holevo–Helstrom channel distinguishability bound**: for any two CPTP channels
`Φ₁, Φ₂`, any joint probe state `ρ` on `ι × ι`, and any two-outcome measurement `M` on `κ × ι`,
the equal-prior discrimination success probability is at most `1/2 + ‖Φ₁ - Φ₂‖_◇ / 4`. -/
theorem channel_distinguish_prob_le_diamondNorm (Φ₁ Φ₂ : QuantumChannel ι κ)
    {ρ : Matrix (ι × ι) (ι × ι) ℂ} (hρ : IsDensityMatrix ρ)
    (M : POVM Bool (κ × ι)) :
    (1 / 2 : ℝ) * (M.densityProb (Φ₁.tensorId ι ρ) false +
      M.densityProb (Φ₂.tensorId ι ρ) true) ≤
      1 / 2 + diamondNorm (Φ₁.toLinearMap - Φ₂.toLinearMap) / 4 := by
  have hhel := helstrom_success_le M ((Φ₁.tensorId ι).map_isDensityMatrix hρ)
    ((Φ₂.tensorId ι).map_isDensityMatrix hρ)
  have htd : traceDistance (Φ₁.tensorId ι ρ) (Φ₂.tensorId ι ρ) ≤
      diamondNorm (Φ₁.toLinearMap - Φ₂.toLinearMap) / 2 := by
    unfold traceDistance
    have hsub : Φ₁.tensorId ι ρ - Φ₂.tensorId ι ρ =
        tensorId (Φ₁.toLinearMap - Φ₂.toLinearMap) ι ρ := by
      rw [tensorId_sub]
      rfl
    rw [hsub]
    exact div_le_div_of_nonneg_right
      (traceNorm_tensorId_le_diamondNorm_of_le_one _ hρ.traceNorm_eq_one.le) (by norm_num)
  linarith

/-- **SDP weak duality for channel distinguishability**: if `Y ≥ 0` majorizes the Choi difference
`J(Φ₁) - J(Φ₂) ≤ Y` and `Tr_κ(Y) ≤ c • 1`, then for every probe density matrix `ρ` on `ι × ι`,
`traceDistance ((Φ₁ ⊗ id)(ρ)) ((Φ₂ ⊗ id)(ρ)) ≤ c`. -/
theorem traceDistance_tensorId_le_of_choi_le (Φ₁ Φ₂ : QuantumChannel ι κ)
    {Y : Matrix (κ × ι) (κ × ι) ℂ} (hY : Y.PosSemidef)
    (hJ : choiMatrix Φ₁.toLinearMap - choiMatrix Φ₂.toLinearMap ≤ Y)
    {c : ℝ} (hpt : partialTraceLeft Y ≤ c • (1 : Matrix ι ι ℂ))
    {ρ : Matrix (ι × ι) (ι × ι) ℂ} (hρ : IsDensityMatrix ρ) :
    traceDistance (Φ₁.tensorId ι ρ) (Φ₂.tensorId ι ρ) ≤ c := by
  have hpure (ψ : EuclideanSpace ℂ (ι × ι)) (hψ : ‖ψ‖ = 1) :
      traceDistance (Φ₁.tensorId ι (pureState ψ)) (Φ₂.tensorId ι (pureState ψ)) ≤ c := by
    let σ₁ := Φ₁.tensorId ι (pureState ψ)
    let σ₂ := Φ₂.tensorId ι (pureState ψ)
    have hσ₁ : IsDensityMatrix σ₁ :=
      (Φ₁.tensorId ι).map_isDensityMatrix (isDensityMatrix_pureState hψ)
    have hσ₂ : IsDensityMatrix σ₂ :=
      (Φ₂.tensorId ι).map_isDensityMatrix (isDensityMatrix_pureState hψ)
    let M := helstromPOVM (hσ₁.posSemidef.isHermitian.sub hσ₂.posSemidef.isHermitian)
    have hsucc := helstromPOVM_success hσ₁ hσ₂
    have hsum : M.densityProb σ₂ false + M.densityProb σ₂ true = 1 := by
      have hs := M.sum_densityProb σ₂
      rw [Fintype.sum_bool, hσ₂.trace_eq_one, Complex.one_re, add_comm] at hs
      exact hs
    have htd : traceDistance σ₁ σ₂ = (M.effect false * (σ₁ - σ₂)).trace.re := by
      have h1 : M.densityProb σ₁ false - M.densityProb σ₂ false = traceDistance σ₁ σ₂ := by
        linarith
      rw [← h1, POVM.densityProb, POVM.densityProb, Matrix.mul_sub, trace_sub, Complex.sub_re]
    rw [htd]
    let B : Matrix ι ι ℂ := Matrix.of fun j i => ψ.ofLp (i, j)
    let W : Matrix (κ × ι) (κ × ι) ℂ := (1 : Matrix κ κ ℂ) ⊗ₖ B
    have hdiff : σ₁ - σ₂ = W * (choiMatrix Φ₁.toLinearMap - choiMatrix Φ₂.toLinearMap) * Wᴴ := by
      change tensorId Φ₁.toLinearMap ι (pureState ψ) -
          tensorId Φ₂.toLinearMap ι (pureState ψ) = _
      rw [tensorId_pureState_eq_choi Φ₁.toLinearMap ψ,
        tensorId_pureState_eq_choi Φ₂.toLinearMap ψ, Matrix.mul_sub, Matrix.sub_mul]
    have hle1 : W * (choiMatrix Φ₁.toLinearMap - choiMatrix Φ₂.toLinearMap) * Wᴴ ≤ W * Y * Wᴴ := by
      rw [Matrix.le_iff, ← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (Matrix.le_iff.mp hJ).mul_mul_conjTranspose_same W
    have hP_psd : (M.effect false).PosSemidef := M.posSemidef false
    have hP_le : M.effect false ≤ 1 := by
      rw [Matrix.le_iff]
      have hs : M.effect false + M.effect true = 1 := by
        simpa only [Fintype.sum_bool, add_comm] using M.sum_effect
      have hsub : (1 : Matrix (κ × ι) (κ × ι) ℂ) - M.effect false = M.effect true := by
        rw [← hs]; abel
      rw [hsub]
      exact M.posSemidef true
    have hWY_psd : (W * Y * Wᴴ).PosSemidef := hY.mul_mul_conjTranspose_same W
    have hstep1 : (M.effect false * (σ₁ - σ₂)).trace.re ≤
        (M.effect false * (W * Y * Wᴴ)).trace.re := by
      rw [hdiff]
      exact re_trace_mul_mono_right hP_psd hle1
    have hstep2 : (M.effect false * (W * Y * Wᴴ)).trace.re ≤ (W * Y * Wᴴ).trace.re := by
      rw [trace_mul_comm (M.effect false)]
      simpa only [Matrix.mul_one] using re_trace_mul_mono_right hWY_psd hP_le
    have htrWY : (W * Y * Wᴴ).trace = ((Bᴴ * B) * partialTraceLeft Y).trace := by
      let M : Matrix ι ι ℂ := Bᴴ * B
      have hWW : Wᴴ * W = (1 : Matrix κ κ ℂ) ⊗ₖ M := by
        simp only [W, M, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
          Matrix.one_mul]
      rw [trace_mul_cycle, hWW]
      change (((1 : Matrix κ κ ℂ) ⊗ₖ M) * Y).trace = (M * partialTraceLeft Y).trace
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, partialTraceLeft_apply]
      have hcol : ∀ k : κ, ∀ i : ι,
          (∑ k' : κ, ∑ i' : ι, if k = k' then M i i' * Y (k', i') (k, i) else 0) =
          ∑ i' : ι, M i i' * Y (k, i') (k, i) := by
        intro k i
        rw [Finset.sum_eq_single k
          (fun k' _ hk' => Finset.sum_eq_zero fun i' _ => by simp [Ne.symm hk']) (by simp)]
        simp only [ite_true]
      have hlhs : (∑ k : κ, ∑ i : ι,
          ∑ k' : κ, ∑ i' : ι, if k = k' then M i i' * Y (k', i') (k, i) else 0) =
          ∑ k : κ, ∑ i : ι, ∑ i' : ι, M i i' * Y (k, i') (k, i) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => hcol k i
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => by rw [Finset.mul_sum]
    have hBB_tr : (Bᴴ * B).trace.re = 1 := by
      have h1 : (Bᴴ * B).trace = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Matrix.trace]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        change star (ψ.ofLp (i, j)) * ψ.ofLp (i, j) = ((‖ψ.ofLp (i, j)‖ : ℂ) ^ 2)
        rw [Complex.star_def, Complex.conj_mul']
      rw [h1, hψ, one_pow, Complex.ofReal_one, Complex.one_re]
    have hstep3 : (W * Y * Wᴴ).trace.re ≤ c := by
      rw [htrWY]
      have h := re_trace_mul_le_of_le_smul_one (posSemidef_conjTranspose_mul_self B) hpt
      rwa [hBB_tr, mul_one] at h
    exact hstep1.trans (hstep2.trans hstep3)
  let hH := hρ.posSemidef.isHermitian
  let w : ι × ι → ℝ := hH.eigenvalues
  let v : ι × ι → EuclideanSpace ℂ (ι × ι) := fun a => hH.eigenvectorBasis a
  have hw_nn : ∀ a, 0 ≤ w a := hρ.posSemidef.eigenvalues_nonneg
  have hw_sum : ∑ a, w a = 1 := by
    have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at h
    have hre : (∑ a, (RCLike.ofReal (K := ℂ) (w a)).re) = ∑ a, w a :=
      Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
    rw [hre] at h
    exact h.symm
  have hρ_decomp : ρ = ∑ a, (w a : ℂ) • pureState (v a) := by
    have hU : ρ = (hH.eigenvectorUnitary : Matrix (ι × ι) (ι × ι) ℂ) *
        diagonal (RCLike.ofReal ∘ w) *
        (hH.eigenvectorUnitary : Matrix (ι × ι) (ι × ι) ℂ)ᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, w] using hH.spectral_theorem
    rw [hU]
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
      pureState_apply, smul_eq_mul, v]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [diagonal_apply_ne _ hx]) (by simp)]
    simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    have hv1 : (hH.eigenvectorBasis a).ofLp p =
        (hH.eigenvectorUnitary : Matrix (ι × ι) (ι × ι) ℂ) p a := rfl
    have hv2 : (hH.eigenvectorBasis a).ofLp q =
        (hH.eigenvectorUnitary : Matrix (ι × ι) (ι × ι) ℂ) q a := rfl
    rw [hv1, hv2]
    ring
  have hconv : traceDistance (Φ₁.tensorId ι ρ) (Φ₂.tensorId ι ρ) ≤
      ∑ a, w a * traceDistance (Φ₁.tensorId ι (pureState (v a)))
        (Φ₂.tensorId ι (pureState (v a))) := by
    rw [hρ_decomp]
    simp only [map_sum, map_smul]
    exact traceDistance_sum_smul_le univ w (fun a _ => hw_nn a) _ _
  calc
    traceDistance (Φ₁.tensorId ι ρ) (Φ₂.tensorId ι ρ)
        ≤ ∑ a, w a * traceDistance (Φ₁.tensorId ι (pureState (v a)))
            (Φ₂.tensorId ι (pureState (v a))) := hconv
    _ ≤ ∑ a, w a * c := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hpure (v a) (hH.eigenvectorBasis.orthonormal.1 a)) (hw_nn a)
    _ = c := by rw [← Finset.sum_mul, hw_sum, one_mul]

end DiamondNorm

end Cslib.Quantum
