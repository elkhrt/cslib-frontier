module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unitary Householder Reflections on Finite-Dimensional Complex Euclidean Space

This module defines the unitary Householder reflection across the hyperplane orthogonal to any
nonzero vector in `EuclideanSpace ℂ α` as a `LinearIsometryEquiv`, together with its explicit
formula, involutivity, and its action exchanging any two distinct unit vectors whose inner product
is real.

## Main definitions

* `CslibFrontier.Foundations.Quantum.householderReflect`: the unitary Householder reflection
  `ψ ↦ ψ - (2 / ‖w‖^2) * ⟪w, ψ⟫ • w` on `EuclideanSpace ℂ α`.

## Main results

* `CslibFrontier.Foundations.Quantum.householderReflect_apply`: explicit action formula.
* `CslibFrontier.Foundations.Quantum.householderReflect_involutive`: the Householder reflection is
  an involution.
* `CslibFrontier.Foundations.Quantum.householderReflect_unit_to_unit`: reflecting across the
  hyperplane orthogonal to `u - e` swaps distinct unit vectors `u` and `e` whenever `⟪e, u⟫` is
  real.
-/

public section

noncomputable section

namespace CslibFrontier.Foundations.Quantum

open scoped ComplexConjugate InnerProductSpace

/-- Householder reflection across the hyperplane orthogonal to a nonzero vector `w`:
`ψ ↦ ψ - (2 / ‖w‖^2) * ⟪w, ψ⟫_ℂ • w`. It is Hermitian, involutive, and unitary. -/
def householderReflect {α : Type*} [Fintype α] (w : EuclideanSpace ℂ α) (hw : w ≠ 0) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  let c : ℂ := ((2 : ℝ) / ‖w‖ ^ 2 : ℝ)
  let T : EuclideanSpace ℂ α →ₗ[ℂ] EuclideanSpace ℂ α :=
    { toFun := fun ψ => ψ - (c * ⟪w, ψ⟫_ℂ) • w
      map_add' := fun ψ₁ ψ₂ => by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun a ψ => by
        rw [inner_smul_right, RingHom.id_apply]
        simp only [smul_sub, smul_smul]
        congr 1
        congr 1
        ring }
  have hc_w : c * ⟪w, w⟫_ℂ = 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    have hnw : (‖w‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    change ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * ((‖w‖ : ℂ) ^ 2) = (2 : ℂ)
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, div_mul_cancel₀ (2 : ℝ) hnw,
      Complex.ofReal_ofNat]
  have hinv : ∀ ψ, T (T ψ) = ψ := fun ψ => by
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_right, inner_smul_right, mul_sub, mul_left_comm c _ ⟪w, w⟫_ℂ, hc_w]
    have hcoeff : c * ⟪w, ψ⟫_ℂ - c * ⟪w, ψ⟫_ℂ * 2 = -(c * ⟪w, ψ⟫_ℂ) := by ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hnorm : ∀ ψ, ‖T ψ‖ = ‖ψ‖ := fun ψ => by
    have hsq : ‖T ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_mul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by norm_num) (sq_nonneg _)),
        mul_pow, mul_pow, inner_smul_right]
      have hnw : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      have hre : (c * ⟪w, ψ⟫_ℂ * ⟪ψ, w⟫_ℂ).re = (2 / ‖w‖ ^ 2) * ‖⟪w, ψ⟫_ℂ‖ ^ 2 := by
        have hconj : ⟪ψ, w⟫_ℂ = conj ⟪w, ψ⟫_ℂ := (inner_conj_symm ψ w).symm
        rw [hconj, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        dsimp only [c]
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      rw [show RCLike.re (c * ⟪w, ψ⟫_ℂ * ⟪ψ, w⟫_ℂ) = (c * ⟪w, ψ⟫_ℂ * ⟪ψ, w⟫_ℂ).re from rfl, hre]
      field_simp
      ring
    nlinarith [norm_nonneg (T ψ), norm_nonneg ψ]
  LinearIsometryEquiv.ofBounds
    { toLinearMap := T
      invFun := T
      left_inv := hinv
      right_inv := hinv }
    (fun ψ => (hnorm ψ).le)
    (fun ψ => (hnorm ψ).le)

/-- Explicit action of `householderReflect w hw` on a vector `ψ`. -/
theorem householderReflect_apply {α : Type*} [Fintype α] (w : EuclideanSpace ℂ α) (hw : w ≠ 0)
    (ψ : EuclideanSpace ℂ α) :
    householderReflect w hw ψ = ψ - ((((2 : ℝ) / ‖w‖ ^ 2 : ℝ) : ℂ) * ⟪w, ψ⟫_ℂ) • w := by
  unfold householderReflect
  rfl

/-- Every Householder reflection is an involution. -/
theorem householderReflect_involutive {α : Type*} [Fintype α] (w : EuclideanSpace ℂ α) (hw : w ≠ 0)
    (ψ : EuclideanSpace ℂ α) :
    householderReflect w hw (householderReflect w hw ψ) = ψ :=
  (householderReflect w hw).symm_apply_apply ψ

/-- Householder reflection sending unit vector `u` to unit vector `e` and `e` to `u` when
`⟪e, u⟫_ℂ` is real and `u ≠ e`. -/
theorem householderReflect_unit_to_unit {α : Type*} [Fintype α]
    {u e : EuclideanSpace ℂ α} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hne : u ≠ e) (hreal : (⟪e, u⟫_ℂ).im = 0) :
    householderReflect (u - e) (sub_ne_zero.mpr hne) e = u ∧
    householderReflect (u - e) (sub_ne_zero.mpr hne) u = e := by
  have hsym : ⟪u, e⟫_ℂ = ⟪e, u⟫_ℂ := by
    rw [← inner_conj_symm u e]
    exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, hreal, neg_zero])
  have hnorm_sq : ((‖u - e‖ ^ 2 : ℝ) : ℂ) = 2 * (1 - ⟪e, u⟫_ℂ) := by
    rw [norm_sub_sq (𝕜 := ℂ), hu, he, one_pow]
    have hre : ((RCLike.re (⟪u, e⟫_ℂ) : ℝ) : ℂ) = ⟪e, u⟫_ℂ := by
      rw [hsym]
      exact Complex.ext (by simp) (by simp [hreal])
    push_cast
    rw [hre]
    ring
  have h1sub : (1 : ℂ) - ⟪e, u⟫_ℂ ≠ 0 := by
    intro h0
    have hnw : ((‖u - e‖ ^ 2 : ℝ) : ℂ) = 0 := by rw [hnorm_sq, h0, mul_zero]
    have hnw' : ‖u - e‖ ^ 2 = 0 := by exact_mod_cast hnw
    exact sub_ne_zero.mpr hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnw'))
  have hce : ((((2 : ℝ) / ‖u - e‖ ^ 2 : ℝ) : ℂ) * ⟪u - e, e⟫_ℂ) = -1 := by
    rw [inner_sub_left, hsym, inner_self_eq_norm_sq_to_K, he, Complex.ofReal_div,
      Complex.ofReal_ofNat, hnorm_sq]
    push_cast
    rw [one_pow]
    field_simp
    ring
  have hcu : ((((2 : ℝ) / ‖u - e‖ ^ 2 : ℝ) : ℂ) * ⟪u - e, u⟫_ℂ) = 1 := by
    rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu, Complex.ofReal_div,
      Complex.ofReal_ofNat, hnorm_sq]
    push_cast
    rw [one_pow]
    field_simp
  constructor
  · rw [householderReflect_apply, hce, neg_one_smul, sub_neg_eq_add]
    abel
  · rw [householderReflect_apply, hcu, one_smul]
    abel

end CslibFrontier.Foundations.Quantum
