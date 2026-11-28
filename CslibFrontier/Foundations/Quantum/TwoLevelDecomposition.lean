module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Level Unitary Decomposition and 2 × 2 Unitary Square Roots

This module formalizes exact two-level unitary decomposition for finite-dimensional unitary
matrices and the existence of unitary square roots in `U(2)`.

## Main definitions

* `CslibFrontier.Foundations.Quantum.twoLevelUnitary`: a two-level unitary acting on two basis
  states `a ≠ b` via a `2 × 2` unitary matrix and as the identity on all other basis states.

## Main results

* `CslibFrontier.Foundations.Quantum.exists_sq_eq_unitary_fin_two`: every `2 × 2` unitary matrix
  has a unitary square root.
* `CslibFrontier.Foundations.Quantum.exists_twoLevel_decomposition`: every `N × N` unitary matrix
  (`N ≥ 2`) factors as a product of at most `N * (N + 1) / 2` two-level unitaries.
-/

public section

namespace CslibFrontier.Foundations.Quantum

open Matrix Finset
open scoped Real

/-! ### Part 1: Explicit square root of every `2 × 2` unitary matrix -/

/-- A `2 × 2` unitary matrix of determinant `1` has a unitary square root. -/
private theorem exists_sq_eq_of_det_one (S : Matrix.unitaryGroup (Fin 2) ℂ)
    (hdet : (S : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    ∃ R : Matrix.unitaryGroup (Fin 2) ℂ, R * R = S := by
  let a : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let b : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let c : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  let d : ℂ := (S : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hSS : (S : Matrix (Fin 2) (Fin 2) ℂ) * star (S : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp S.2
  have hSstarS : star (S : Matrix (Fin 2) (Fin 2) ℂ) * (S : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp S.2
  have hcol0 : starRingEnd ℂ a * a + starRingEnd ℂ b * b = 1 := by
    have h := congr_fun (congr_fun hSstarS 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b] using h
  have hcol1 : starRingEnd ℂ c * c + starRingEnd ℂ d * d = 1 := by
    have h := congr_fun (congr_fun hSstarS 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, c, d] using h
  have hcol01 : starRingEnd ℂ a * c + starRingEnd ℂ b * d = 0 := by
    have h := congr_fun (congr_fun hSstarS 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] using h
  have hdet' : a * d - c * b = 1 := by
    simpa [Matrix.det_fin_two, a, b, c, d] using hdet
  -- From `det S = 1` and `S† S = I`, we have `c = -star b` and `d = star a`.
  have hd_eq : d = starRingEnd ℂ a := by
    have h1 : d = (starRingEnd ℂ a * a + starRingEnd ℂ b * b) * d := by rw [hcol0, one_mul]
    have h2 : starRingEnd ℂ a * (a * d - c * b) = starRingEnd ℂ a := by rw [hdet', mul_one]
    have h3 : b * (starRingEnd ℂ a * c + starRingEnd ℂ b * d) = 0 := by rw [hcol01, mul_zero]
    linear_combination h1 + h2 + h3
  have hc_eq : c = -starRingEnd ℂ b := by
    have h1 : c = (starRingEnd ℂ a * a + starRingEnd ℂ b * b) * c := by rw [hcol0, one_mul]
    have h2 : starRingEnd ℂ b * (a * d - c * b) = starRingEnd ℂ b := by rw [hdet', mul_one]
    have h3 : a * (starRingEnd ℂ a * c + starRingEnd ℂ b * d) = 0 := by rw [hcol01, mul_zero]
    linear_combination h1 - h2 + h3
  -- Notice `S + S† = (2 * a.re) • I` and `(S + I)^2 = (2 + 2 * a.re) • S`.
  have ha_add_star : a + starRingEnd ℂ a = ((2 * a.re : ℝ) : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hsum_star : (S : Matrix (Fin 2) (Fin 2) ℂ) + star (S : Matrix (Fin 2) (Fin 2) ℂ) =
      ((2 * a.re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, b, c, d, hd_eq, hc_eq, Matrix.star_apply, ha_add_star, add_comm]
  have hch : (S : Matrix (Fin 2) (Fin 2) ℂ) * (S : Matrix (Fin 2) (Fin 2) ℂ) + 1 =
      ((2 * a.re : ℝ) : ℂ) • (S : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h := congrArg (· * (S : Matrix (Fin 2) (Fin 2) ℂ)) hsum_star
    simpa [add_mul, hSstarS, Algebra.smul_mul_assoc] using h
  -- Bounds on `a.re`: `|a|^2 ≤ 1`, hence `-1 ≤ a.re ≤ 1`.
  have hnorm_a_sq : a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2) = 1 := by
    have hre := congrArg Complex.re hcol0
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at hre
    linarith
  have hare_ge : -1 ≤ a.re := by nlinarith
  by_cases hneg1 : 2 + 2 * a.re = 0
  · -- Case `a = -1, b = 0`, so `S = -1`; take `R = diag(I, -I)`.
    have ha_re : a.re = -1 := by linarith
    have ha_im : a.im = 0 := by nlinarith
    have hb_re : b.re = 0 := by nlinarith
    have hb_im : b.im = 0 := by nlinarith
    have ha_eq : a = -1 := Complex.ext (by simp [ha_re]) (by simp [ha_im])
    have hb_eq : b = 0 := Complex.ext (by simp [hb_re]) (by simp [hb_im])
    let Rm : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]
    have hRm : Rm ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Rm, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    refine ⟨⟨Rm, hRm⟩, Subtype.ext ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rm, show (S : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a from rfl,
        show (S : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = b from rfl,
        show (S : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = c from rfl,
        show (S : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = d from rfl, hd_eq, hc_eq, ha_eq, hb_eq]
  · -- General case `2 + 2 * a.re > 0`: `R = (1 / √(2 + 2 * a.re)) • (S + I)`.
    have hpos : 0 < 2 + 2 * a.re := lt_of_le_of_ne (by linarith) (Ne.symm hneg1)
    let r : ℝ := Real.sqrt (2 + 2 * a.re)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : (r : ℂ) * (r : ℂ) = ((2 + 2 * a.re : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hpos.le
    have hinv_sq : ((r⁻¹ : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) * ((2 + 2 * a.re : ℝ) : ℂ) = 1 := by
      rw [← hr_sq]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      field_simp [hr0]
    let Rm : Matrix (Fin 2) (Fin 2) ℂ := ((r⁻¹ : ℝ) : ℂ) • ((S : Matrix (Fin 2) (Fin 2) ℂ) + 1)
    have hRm : Rm ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simp only [Rm, star_smul, star_add, star_one, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hprod : ((S : Matrix (Fin 2) (Fin 2) ℂ) + 1) *
          (star (S : Matrix (Fin 2) (Fin 2) ℂ) + 1) =
          ((2 + 2 * a.re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        calc ((S : Matrix (Fin 2) (Fin 2) ℂ) + 1) * (star (S : Matrix (Fin 2) (Fin 2) ℂ) + 1)
            = (S : Matrix (Fin 2) (Fin 2) ℂ) * star (S : Matrix (Fin 2) (Fin 2) ℂ) + 1 +
                ((S : Matrix (Fin 2) (Fin 2) ℂ) + star (S : Matrix (Fin 2) (Fin 2) ℂ)) := by
              noncomm_ring
          _ = (1 + 1) + ((2 * a.re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
              rw [hSS, hsum_star]
          _ = ((2 + 2 * a.re : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
              push_cast; rw [add_smul, two_smul]
      rw [hprod, smul_smul, hinv_sq, one_smul]
    refine ⟨⟨Rm, hRm⟩, Subtype.ext ?_⟩
    change Rm * Rm = (S : Matrix (Fin 2) (Fin 2) ℂ)
    simp only [Rm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsq : ((S : Matrix (Fin 2) (Fin 2) ℂ) + 1) * ((S : Matrix (Fin 2) (Fin 2) ℂ) + 1) =
        ((2 + 2 * a.re : ℝ) : ℂ) • (S : Matrix (Fin 2) (Fin 2) ℂ) := by
      calc ((S : Matrix (Fin 2) (Fin 2) ℂ) + 1) * ((S : Matrix (Fin 2) (Fin 2) ℂ) + 1)
          = ((S : Matrix (Fin 2) (Fin 2) ℂ) * (S : Matrix (Fin 2) (Fin 2) ℂ) + 1) +
              (2 : ℂ) • (S : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [two_smul]; noncomm_ring
        _ = ((2 * a.re : ℝ) : ℂ) • (S : Matrix (Fin 2) (Fin 2) ℂ) +
              (2 : ℂ) • (S : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hch]
        _ = ((2 + 2 * a.re : ℝ) : ℂ) • (S : Matrix (Fin 2) (Fin 2) ℂ) := by
            push_cast; rw [add_smul, add_comm]
    rw [hsq, smul_smul, hinv_sq, one_smul]

/-- Every `2 × 2` unitary matrix has a unitary square root `V * V = U`. -/
theorem exists_sq_eq_unitary_fin_two (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ V : Matrix.unitaryGroup (Fin 2) ℂ, V * V = U := by
  let z : ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ).det
  have hz_norm : ‖z‖ = 1 := by
    have hmul : z * starRingEnd ℂ z = 1 := by
      have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp U.2)
      rw [Matrix.det_mul, Matrix.det_one, star_eq_conjTranspose, Matrix.det_conjTranspose] at h
      exact h
    have hsq : ‖z‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hmul
      rw [Complex.mul_conj'] at hre
      simpa [pow_two] using hre
    nlinarith [norm_nonneg z]
  let θ : ℝ := Complex.arg z
  have hz_exp : z = Complex.exp (Complex.I * θ) := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz_norm, Complex.ofReal_one, one_mul, mul_comm (z.arg : ℂ)] at h
    exact h.symm
  let ω : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
  let ω_half : ℂ := Complex.exp (Complex.I * ((θ / 4 : ℝ) : ℂ))
  have hω_sq : ω * ω = z := by
    rw [hz_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hωh_sq : ω_half * ω_half = ω := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hω_conj : starRingEnd ℂ ω * ω = 1 := by
    simp only [ω, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    ring_nf; simp
  have hω_mul_conj : ω * starRingEnd ℂ ω = 1 := by rw [mul_comm, hω_conj]
  have hωh_mul_conj : ω_half * starRingEnd ℂ ω_half = 1 := by
    simp only [ω_half, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    ring_nf; simp
  have hωh_conj : starRingEnd ℂ ω_half * ω_half = 1 := by rw [mul_comm, hωh_mul_conj]
  let Sm : Matrix (Fin 2) (Fin 2) ℂ := starRingEnd ℂ ω • (U : Matrix (Fin 2) (Fin 2) ℂ)
  have hSm_unit : Sm ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [Sm, star_smul, Complex.star_def, starRingEnd_self_apply, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hω_mul_conj, one_smul, Matrix.mem_unitaryGroup_iff.mp U.2]
  have hSm_det : Sm.det = 1 := by
    simp only [Sm, Matrix.det_smul, Fintype.card_fin]
    have h2 : (starRingEnd ℂ ω) ^ 2 * z = 1 := by
      rw [← hω_sq, sq]
      calc starRingEnd ℂ ω * starRingEnd ℂ ω * (ω * ω)
          = (starRingEnd ℂ ω * ω) * (starRingEnd ℂ ω * ω) := by ring
        _ = 1 := by rw [hω_conj, one_mul]
    exact h2
  obtain ⟨R, hR⟩ := exists_sq_eq_of_det_one ⟨Sm, hSm_unit⟩ hSm_det
  let Vm : Matrix (Fin 2) (Fin 2) ℂ := ω_half • (R : Matrix (Fin 2) (Fin 2) ℂ)
  have hVm_unit : Vm ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [Vm, star_smul, Complex.star_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hωh_conj, one_smul, Matrix.mem_unitaryGroup_iff.mp R.2]
  refine ⟨⟨Vm, hVm_unit⟩, Subtype.ext ?_⟩
  change Vm * Vm = (U : Matrix (Fin 2) (Fin 2) ℂ)
  have hR2 : (R : Matrix (Fin 2) (Fin 2) ℂ) * (R : Matrix (Fin 2) (Fin 2) ℂ) = Sm :=
    congrArg Subtype.val hR
  simp only [Vm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hR2, Sm]
  rw [← mul_assoc, hωh_sq, hω_mul_conj, one_smul]

/-! ### Part 2: Two-level unitary decomposition of `U(N)` -/

/-- A two-level unitary on an arbitrary finite index set `ι`: acts as `W ∈ U(2)` on the
2-dimensional subspace spanned by distinct indices `a ≠ b`, and as the identity elsewhere. -/
noncomputable def twoLevelUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (W : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup ι ℂ :=
  ⟨Matrix.of fun y x =>
      if y = a then
        if x = a then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 0
        else if x = b then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1
        else 0
      else if y = b then
        if x = a then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 0
        else if x = b then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 1
        else 0
      else if y = x then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hW := Matrix.mem_unitaryGroup_iff.mp W.2
    have hW_ij (r s : Fin 2) :
        (W : Matrix (Fin 2) (Fin 2) ℂ) r 0 * starRingEnd ℂ ((W : Matrix (Fin 2) (Fin 2) ℂ) s 0) +
        (W : Matrix (Fin 2) (Fin 2) ℂ) r 1 * starRingEnd ℂ ((W : Matrix (Fin 2) (Fin 2) ℂ) s 1) =
        if r = s then 1 else 0 := by
      have h := congr_fun (congr_fun hW r) s
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply] using h
    ext y z
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply, Complex.star_def]
    by_cases hya : y = a
    · subst hya
      have hsum :
          ∑ x : ι,
            (if x = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 0
              else if x = b then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1 else 0) *
            starRingEnd ℂ (if z = y then
                if x = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 0
                else if x = b then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1 else 0
              else if z = b then
                if x = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 0
                else if x = b then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 1 else 0
              else if z = x then 1 else 0) =
          (W : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
            starRingEnd ℂ (if z = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 0
              else if z = b then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 0 else 0) +
          (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1 *
            starRingEnd ℂ (if z = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1
              else if z = b then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 1 else 0) := by
        rw [Finset.sum_eq_add y b hab]
        · by_cases hzy : z = y <;> by_cases hzb : z = b <;> simp [hzy, hzb, hab.symm]
        · rintro x _ ⟨hxy, hxb⟩; simp [hxy, hxb]
        · intro h; exact (h (mem_univ y)).elim
        · intro h; exact (h (mem_univ b)).elim
      simp only [↓reduceIte]
      rw [hsum]
      by_cases hzy : z = y
      · subst hzy; simpa using hW_ij 0 0
      · by_cases hzb : z = b
        · subst hzb; simpa [hab, Ne.symm hab] using hW_ij 0 1
        · simp [hzy, hzb, Ne.symm hzy]
    · by_cases hyb : y = b
      · subst hyb
        have hsum :
            ∑ x : ι,
              (if x = a then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 0
                else if x = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 1 else 0) *
              starRingEnd ℂ (if z = a then
                  if x = a then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 0
                  else if x = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1 else 0
                else if z = y then
                  if x = a then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 0
                  else if x = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 1 else 0
                else if z = x then 1 else 0) =
            (W : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
              starRingEnd ℂ (if z = a then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 0
                else if z = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 0 else 0) +
            (W : Matrix (Fin 2) (Fin 2) ℂ) 1 1 *
              starRingEnd ℂ (if z = a then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1
                else if z = y then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 1 else 0) := by
          rw [Finset.sum_eq_add a y hab]
          · by_cases hza : z = a <;> by_cases hzy : z = y <;> simp [hza, hzy, hab.symm]
          · rintro x _ ⟨hxa, hxy⟩; simp [hxa, hxy]
          · intro h; exact (h (mem_univ a)).elim
          · intro h; exact (h (mem_univ y)).elim
        simp only [hya, ↓reduceIte]
        rw [hsum]
        by_cases hza : z = a
        · subst hza; simpa [hab, Ne.symm hab] using hW_ij 1 0
        · by_cases hzy : z = y
          · subst hzy; simpa [hza] using hW_ij 1 1
          · simp [hza, hzy, Ne.symm hzy]
      · simp only [hya, hyb, ↓reduceIte]
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte, one_mul]
          by_cases hza : z = a
          · subst hza; simp [hya, hyb]
          · by_cases hzb : z = b
            · subst hzb; simp [hya, hyb]
            · by_cases hzy : z = y
              · subst hzy; simp [hza, hzb]
              · simp [hza, hzb, hzy, Ne.symm hzy]
        · intro x _ hxy; simp [Ne.symm hxy]
        · intro h; exact (h (mem_univ y)).elim⟩

theorem twoLevelUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (W : Matrix.unitaryGroup (Fin 2) ℂ) (y x : ι) :
    (twoLevelUnitary a b hab W : Matrix ι ι ℂ) y x =
      if y = a then
        if x = a then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 0
        else if x = b then (W : Matrix (Fin 2) (Fin 2) ℂ) 0 1 else 0
      else if y = b then
        if x = a then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 0
        else if x = b then (W : Matrix (Fin 2) (Fin 2) ℂ) 1 1 else 0
      else if y = x then 1 else 0 := by rfl

/-- Predicate expressing that a unitary matrix on `Fin N` is already reduced to the identity on
columns `0, …, m - 1`. -/
private def IsBlockId {N : ℕ} (m : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) : Prop :=
  ∀ j : Fin N, j.val < m → ∀ i : Fin N, (U : Matrix (Fin N) (Fin N) ℂ) i j = if i = j then 1 else 0

private theorem isBlockId_row {N : ℕ} {m : ℕ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    (hU : IsBlockId m U) {i : Fin N} (hi : i.val < m) (j : Fin N) :
    (U : Matrix (Fin N) (Fin N) ℂ) i j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simpa using hU i hi i
  · rw [ite_eq_right hij]
    have hrow : ∑ k : Fin N, ‖(U : Matrix (Fin N) (Fin N) ℂ) i k‖ ^ 2 = 1 := by
      have h := congrArg Complex.re (congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp U.2) i) i)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
        Complex.re_sum] at h
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
      simp [pow_two]
    have hii : ‖(U : Matrix (Fin N) (Fin N) ℂ) i i‖ ^ 2 = 1 := by
      have := hU i hi i
      simp [this]
    have hrest : ∑ k ∈ Finset.univ.erase i, ‖(U : Matrix (Fin N) (Fin N) ℂ) i k‖ ^ 2 = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k => ‖(U : Matrix (Fin N) (Fin N) ℂ) i k‖ ^ 2) (mem_univ i)
      linarith
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hrest j hj_mem
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)

private theorem isBlockId_zero {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) : IsBlockId 0 U :=
  fun _ hj => (Nat.not_lt_zero _ hj).elim

private theorem eq_one_of_isBlockId_full {N : ℕ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    (hU : IsBlockId N U) : U = 1 := by
  apply Subtype.ext
  ext i j
  simpa [Matrix.one_apply] using hU j j.2 i

/-- A `2 × 2` Givens unitary killing the second coordinate of `(u, v)`. -/
private noncomputable def givensTwo (u v : ℂ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  if h : u = 0 ∧ v = 0 then 1
  else
    let r : ℝ := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)
    ⟨Matrix.of ![![starRingEnd ℂ u / r, starRingEnd ℂ v / r], ![v / r, -u / r]], by
      have hpos : 0 < ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        by_contra hle
        push Not at hle
        have hu : ‖u‖ = 0 := by nlinarith [norm_nonneg u, norm_nonneg v]
        have hv : ‖v‖ = 0 := by nlinarith [norm_nonneg u, norm_nonneg v]
        exact h ⟨norm_eq_zero.mp hu, norm_eq_zero.mp hv⟩
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hnorm : u * starRingEnd ℂ u + v * starRingEnd ℂ v = (r : ℂ) * (r : ℂ) := by
        have hsq : (r : ℝ) * r = ‖u‖ ^ 2 + ‖v‖ ^ 2 := Real.mul_self_sqrt hpos.le
        have h1 : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        have h2 : v * starRingEnd ℂ v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        rw [h1, h2]
        exact_mod_cast hsq.symm
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply,
          Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq, Complex.star_def, map_div₀,
          map_neg, Complex.conj_ofReal, starRingEnd_self_apply]
      · field_simp [hr0]
        linear_combination (by ring :
          starRingEnd ℂ u * u + starRingEnd ℂ v * v = u * starRingEnd ℂ u + v * starRingEnd ℂ v)
          + hnorm
      · field_simp [hr0]; ring
      · field_simp [hr0]; ring
      · field_simp [hr0]
        linear_combination hnorm⟩

private theorem givensTwo_mul_second_eq_zero (u v : ℂ) :
    (givensTwo u v : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * u +
      (givensTwo u v : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * v = 0 := by
  unfold givensTwo
  split_ifs with h
  · simp [h.1, h.2]
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- Multiplying `U` on the left by a `twoLevelUnitary a b hab W` preserves `IsBlockId m` whenever
`m ≤ a.val` and `m ≤ b.val`. -/
private theorem isBlockId_twoLevel_mul {N : ℕ} {m : ℕ} {U : Matrix.unitaryGroup (Fin N) ℂ}
    (hU : IsBlockId m U) {a b : Fin N} (hab : a ≠ b) (ha : m ≤ a.val) (hb : m ≤ b.val)
    (W : Matrix.unitaryGroup (Fin 2) ℂ) :
    IsBlockId m (twoLevelUnitary a b hab W * U) := by
  intro j hj i
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  have hja : j ≠ a := fun h => by omega
  have hjb : j ≠ b := fun h => by omega
  rw [Finset.sum_eq_single j]
  · rw [hU j hj j, ite_eq_left rfl, mul_one]
    by_cases hia : i = a
    · subst hia; simp [twoLevelUnitary, hja, hjb, Ne.symm hja]
    · by_cases hib : i = b
      · subst hib; simp [twoLevelUnitary, hia, hja, hjb, Ne.symm hjb]
      · simp [twoLevelUnitary, hia, hib]
  · intro k _ hkj
    rw [hU j hj k, ite_eq_right hkj, mul_zero]
  · intro h; exact (h (mem_univ j)).elim

/-- Zeroing out entries `(k, m)` for `k > m` in column `m` using at most `N - 1 - m` two-level
unitaries. -/
private theorem exists_clear_column {N : ℕ} (hN : 2 ≤ N) (m : ℕ) (hm : m < N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) (hU : IsBlockId m U) :
    ∃ (L : List (Matrix.unitaryGroup (Fin N) ℂ)),
      L.length ≤ N - m ∧
      (∀ V ∈ L, ∃ (a b : Fin N) (hab : a ≠ b) (W : Matrix.unitaryGroup (Fin 2) ℂ),
        V = twoLevelUnitary a b hab W) ∧
      IsBlockId (m + 1) (L.prod * U) := by
  -- Inner induction: clear entries `k` with `m + 1 ≤ k < t` for `t = m + 1, …, N`.
  have hinner : ∀ t : ℕ, m + 1 ≤ t → t ≤ N →
      ∃ (L : List (Matrix.unitaryGroup (Fin N) ℂ)),
        L.length ≤ t - (m + 1) ∧
        (∀ V ∈ L, ∃ (a b : Fin N) (hab : a ≠ b) (W : Matrix.unitaryGroup (Fin 2) ℂ),
          V = twoLevelUnitary a b hab W) ∧
        IsBlockId m (L.prod * U) ∧
        ∀ i : Fin N, m < i.val → i.val < t →
          ((L.prod * U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) i ⟨m, hm⟩ =
            0 := by
    intro t hmt htN
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases hbase : m + 1 = t + 1
      · refine ⟨[], by simp, by simp, by simpa using hU, fun i hi1 hi2 => by omega⟩
      · obtain ⟨L, hlen, htwo, hblk, hclr⟩ := ih (by omega) (by omega)
        let M : Matrix.unitaryGroup (Fin N) ℂ := L.prod * U
        let a : Fin N := ⟨m, hm⟩
        let b : Fin N := ⟨t, htN⟩
        have hab : a ≠ b := fun h => by
          have : m = t := congrArg Fin.val h
          omega
        let u : ℂ := (M : Matrix (Fin N) (Fin N) ℂ) a a
        let v : ℂ := (M : Matrix (Fin N) (Fin N) ℂ) b a
        let G : Matrix.unitaryGroup (Fin N) ℂ := twoLevelUnitary a b hab (givensTwo u v)
        refine ⟨G :: L, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · intro V hV
          rcases List.mem_cons.mp hV with rfl | hV
          · exact ⟨a, b, hab, givensTwo u v, rfl⟩
          · exact htwo V hV
        · rw [List.prod_cons, mul_assoc]
          exact isBlockId_twoLevel_mul hblk hab le_rfl (show m ≤ t by omega) (givensTwo u v)
        · intro i hi1 hi2
          rw [List.prod_cons, mul_assoc, Submonoid.coe_mul, Matrix.mul_apply]
          by_cases hib : i = b
          · subst hib
            have hsum :
                ∑ k : Fin N, (G : Matrix (Fin N) (Fin N) ℂ) b k *
                  (M : Matrix (Fin N) (Fin N) ℂ) k a =
                (givensTwo u v : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * u +
                  (givensTwo u v : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * v := by
              rw [Finset.sum_eq_add a b hab]
              · simp [G, twoLevelUnitary, hab.symm, u, v]
              · rintro k _ ⟨hka, hkb⟩
                simp [G, twoLevelUnitary, hab.symm, hka, hkb]
              · intro h; exact (h (mem_univ a)).elim
              · intro h; exact (h (mem_univ b)).elim
            rw [hsum]
            exact givensTwo_mul_second_eq_zero u v
          · have hia : i ≠ a := fun h => by
              have : i.val = m := congrArg Fin.val h
              omega
            have hit : i.val < t := by
              have : i.val ≠ t := fun h => hib (Fin.ext h)
              omega
            rw [Finset.sum_eq_single i]
            · simp only [G, twoLevelUnitary, Matrix.of_apply, hia, hib, ↓reduceIte, one_mul]
              exact hclr i hi1 hit
            · intro k _ hki
              simp [G, twoLevelUnitary, hia, hib, Ne.symm hki]
            · intro h; exact (h (mem_univ i)).elim
  obtain ⟨L, hlen, htwo, hblk, hclr⟩ := hinner N (by omega) le_rfl
  let M : Matrix.unitaryGroup (Fin N) ℂ := L.prod * U
  let a : Fin N := ⟨m, hm⟩
  -- Every off-diagonal entry in column `a` of `M` is `0`, so `‖M a a‖ = 1`.
  have hcol_off : ∀ i : Fin N, i ≠ a → (M : Matrix (Fin N) (Fin N) ℂ) i a = 0 := by
    intro i hia
    by_cases hlt : i.val < m
    · rw [isBlockId_row hblk hlt a, ite_eq_right hia]
    · have hgt : m < i.val := by
        have : i.val ≠ m := fun h => hia (Fin.ext h)
        omega
      exact hclr i hgt i.2
  have hdiag_norm : starRingEnd ℂ ((M : Matrix (Fin N) (Fin N) ℂ) a a) *
      (M : Matrix (Fin N) (Fin N) ℂ) a a = 1 := by
    have h := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp M.2) a) a
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    rw [Finset.sum_eq_single a] at h
    · simpa [Matrix.star_apply] using h
    · intro k _ hka
      simp [hcol_off k hka]
    · intro hmem; exact (hmem (mem_univ a)).elim
  let ζ : ℂ := starRingEnd ℂ ((M : Matrix (Fin N) (Fin N) ℂ) a a)
  have hζ_mul : ζ * starRingEnd ℂ ζ = 1 := by
    simpa [ζ, mul_comm] using hdiag_norm
  -- Pick a partner index `b ≠ a` to embed the phase gate `diag(ζ, 1)` as a two-level unitary.
  let b : Fin N := if m = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hab : a ≠ b := by
    dsimp only [a, b]
    split_ifs with hm0
    · intro h; have hv : m = 1 := congrArg Fin.val h; omega
    · intro h; have hv : m = 0 := congrArg Fin.val h; omega
  let Wphase : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨Matrix.diagonal ![ζ, 1], by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hζ_mul]⟩
  let P : Matrix.unitaryGroup (Fin N) ℂ := twoLevelUnitary a b hab Wphase
  refine ⟨P :: L, ?_, ?_, ?_⟩
  · simp only [List.length_cons]; omega
  · intro V hV
    rcases List.mem_cons.mp hV with rfl | hV
    · exact ⟨a, b, hab, Wphase, rfl⟩
    · exact htwo V hV
  · intro j hj i
    rw [List.prod_cons, mul_assoc, Submonoid.coe_mul, Matrix.mul_apply]
    by_cases hjm : j.val < m
    · rw [Finset.sum_eq_single j]
      · rw [hblk j hjm j, ite_eq_left rfl, mul_one]
        have hja : j ≠ a := fun h => by
          have hv : j.val = m := congrArg Fin.val h; omega
        simp only [P, twoLevelUnitary, Wphase, Matrix.of_apply, Matrix.diagonal]
        by_cases hia : i = a
        · subst hia
          have hjb : j ≠ b ∨ j = b := ne_or_eq j b
          rcases hjb with hjb | rfl
          · simp [hja, hjb, Ne.symm hja]
          · simp [hja, Ne.symm hja]
        · by_cases hib : i = b
          · subst hib
            by_cases hjb : j = b
            · subst hjb; simp [hia]
            · simp [hia, hja, hjb, Ne.symm hjb]
          · simp [hia, hib]
      · intro k _ hkj
        rw [hblk j hjm k, ite_eq_right hkj, mul_zero]
      · intro hmem; exact (hmem (mem_univ j)).elim
    · have hja : j = a := Fin.ext (show j.val = m by omega)
      subst hja
      rw [Finset.sum_eq_single a]
      · by_cases hia : i = a
        · subst hia
          rw [ite_eq_left rfl]
          change (P : Matrix (Fin N) (Fin N) ℂ) a a * (M : Matrix (Fin N) (Fin N) ℂ) a a = 1
          simpa [P, twoLevelUnitary, Wphase, ζ] using hdiag_norm
        · rw [ite_eq_right hia]
          by_cases hib : i = b
          · subst hib
            simp [P, twoLevelUnitary, Wphase, hia]
          · simp [P, twoLevelUnitary, hia, hib]
      · intro k _ hka
        rw [hcol_off k hka, mul_zero]
      · intro hmem; exact (hmem (mem_univ a)).elim

/-- **Reck et al. Two-Level Decomposition**: Every `N × N` unitary matrix (`N ≥ 2`) is a
product of at most `N * (N + 1) / 2` two-level unitaries.
-/
theorem exists_twoLevel_decomposition {N : ℕ} (hN : 2 ≤ N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ L : List (Matrix.unitaryGroup (Fin N) ℂ),
      L.length ≤ N * (N + 1) / 2 ∧
      (∀ V ∈ L, ∃ (a b : Fin N) (hab : a ≠ b) (W : Matrix.unitaryGroup (Fin 2) ℂ),
        V = twoLevelUnitary a b hab W) ∧
      L.prod = U := by
  -- Actually tighten the length bound using exact sum `∑_{r=0}^{m-1} (N - r)`.
  have hstep_tight : ∀ m : ℕ, m ≤ N →
      ∃ L : List (Matrix.unitaryGroup (Fin N) ℂ),
        2 * L.length ≤ m * (2 * N - m + 1) ∧
        (∀ V ∈ L, ∃ (a b : Fin N) (hab : a ≠ b) (W : Matrix.unitaryGroup (Fin 2) ℂ),
          V = twoLevelUnitary a b hab W) ∧
        IsBlockId m (L.prod * U) := by
    intro m hmN
    induction m with
    | zero => exact ⟨[], by simp, by simp, by simpa using isBlockId_zero U⟩
    | succ m ih =>
      obtain ⟨L₁, hlen₁, htwo₁, hblk₁⟩ := ih (by omega)
      obtain ⟨L₂, hlen₂, htwo₂, hblk₂⟩ := exists_clear_column hN m (by omega) (L₁.prod * U) hblk₁
      refine ⟨L₂ ++ L₁, ?_, ?_, ?_⟩
      · rw [List.length_append]
        have hcalc : (m + 1) * (2 * N - (m + 1) + 1) =
            m * (2 * N - m + 1) + 2 * (N - m) := by
          zify [hmN, show m ≤ N by omega, show m + 1 ≤ 2 * N by omega, show m ≤ 2 * N by omega]
          ring
        omega
      · intro V hV
        rcases List.mem_append.mp hV with hV | hV
        · exact htwo₂ V hV
        · exact htwo₁ V hV
      · simpa [List.prod_append, mul_assoc] using hblk₂
  obtain ⟨L, hlen, htwo, hfull⟩ := hstep_tight N le_rfl
  have hprod1 : L.prod * U = 1 := eq_one_of_isBlockId_full hfull
  have hU_eq : (L.reverse.map (·⁻¹)).prod = U := by
    have hinv : (L.reverse.map (·⁻¹)).prod = L.prod⁻¹ := by
      clear hlen htwo hfull hprod1
      induction L with
      | nil => simp
      | cons V L ih =>
        rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ih, List.prod_cons, _root_.mul_inv_rev]
    rw [hinv]
    exact eq_inv_of_mul_eq_one_right hprod1 |>.symm
  have htwo_inv : ∀ V ∈ L.reverse.map (·⁻¹),
      ∃ (a b : Fin N) (hab : a ≠ b) (W : Matrix.unitaryGroup (Fin 2) ℂ),
        V = twoLevelUnitary a b hab W := by
    intro V hV
    obtain ⟨V₀, hV₀, rfl⟩ := List.mem_map.mp hV
    obtain ⟨a, b, hab, W, rfl⟩ := htwo V₀ (List.mem_reverse.mp hV₀)
    refine ⟨a, b, hab, W⁻¹, ?_⟩
    symm
    apply eq_inv_of_mul_eq_one_left
    apply Subtype.ext
    ext y z
    rw [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply]
    have hW1 := Matrix.mem_unitaryGroup_iff'.mp W.2
    have hWij (r s : Fin 2) :
        starRingEnd ℂ ((W : Matrix (Fin 2) (Fin 2) ℂ) 0 r) * (W : Matrix (Fin 2) (Fin 2) ℂ) 0 s +
        starRingEnd ℂ ((W : Matrix (Fin 2) (Fin 2) ℂ) 1 r) * (W : Matrix (Fin 2) (Fin 2) ℂ) 1 s =
        if r = s then 1 else 0 := by
      have h := congr_fun (congr_fun hW1 r) s
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply] using h
    by_cases hya : y = a
    · subst hya
      rw [Finset.sum_eq_add y b hab]
      · by_cases hzy : z = y
        · subst hzy; simpa [twoLevelUnitary, hab.symm] using hWij 0 0
        · by_cases hzb : z = b
          · subst hzb; simpa [twoLevelUnitary, hab, hab.symm] using hWij 0 1
          · simp [twoLevelUnitary, hzy, hzb, Ne.symm hzy, hab.symm]
      · rintro x _ ⟨hxy, hxb⟩; simp [twoLevelUnitary, hxy, hxb]
      · intro h; exact (h (mem_univ y)).elim
      · intro h; exact (h (mem_univ b)).elim
    · by_cases hyb : y = b
      · subst hyb
        rw [Finset.sum_eq_add a y hab]
        · by_cases hza : z = a
          · subst hza; simpa [twoLevelUnitary, hab, hab.symm] using hWij 1 0
          · by_cases hzy : z = y
            · subst hzy; simpa [twoLevelUnitary, hza, hab.symm] using hWij 1 1
            · simp [twoLevelUnitary, hza, hzy, Ne.symm hzy, hab.symm]
        · rintro x _ ⟨hxa, hxy⟩; simp [twoLevelUnitary, hya, hxa, hxy]
        · intro h; exact (h (mem_univ a)).elim
        · intro h; exact (h (mem_univ y)).elim
      · rw [Finset.sum_eq_single y]
        · by_cases hzy : y = z
          · subst hzy; simp [twoLevelUnitary, hya, hyb]
          · simp [twoLevelUnitary, hya, hyb, hzy]
        · intro x _ hxy; simp [twoLevelUnitary, hya, hyb, Ne.symm hxy]
        · intro h; exact (h (mem_univ y)).elim
  refine ⟨L.reverse.map (·⁻¹), ?_, htwo_inv, hU_eq⟩
  simp only [List.length_map, List.length_reverse]
  have : N * (2 * N - N + 1) = N * (N + 1) := by congr 1; omega
  omega

end CslibFrontier.Foundations.Quantum
