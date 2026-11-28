module

public import CslibFrontier.Computability.Complexity.ConvexOracle.SupportLMO

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Convergence of Inexact Frank-Wolfe Weak Membership

Deterministic convergence and soundness analysis of an inexact Frank-Wolfe Euclidean projection
procedure (`frankWolfeWmem`) solving weak membership (`WMEM`) on well-bounded centered compact
convex bodies given a weak-validity (`WVAL`) oracle at polynomial relative precision `R / δ ≤ D`:

- Normalized rational query point (`normalizedPoint`), precision schedule (`fwPrecExp`, `fwSteps`),
  and integer-accumulator iterate decoding (`fwIterateList`).
- Weighted descent analysis and unconditional `ValidWmemReply` soundness (`frankWolfeWmem_valid`).
-/

public section

namespace CslibFrontier.Complexity

open scoped RealInnerProductSpace

/-- Normalized query point `y₁ = (y - a₀) / R` as a rational list. -/
@[expose] def normalizedPoint (inp : CenteredWmemInput) : List ℚ :=
  (inp.point.zip inp.center).map fun p ↦ (p.1 - p.2) / inp.R

theorem length_normalizedPoint {inp : CenteredWmemInput}
    (h : inp.point.length = inp.center.length) :
    (normalizedPoint inp).length = inp.center.length := by
  simp [normalizedPoint, h]

theorem ratListToEuclid_normalizedPoint {m : ℕ} {inp : CenteredWmemInput}
    (hm : inp.center.length = m) (hp : inp.point.length = m) :
    ratListToEuclid m (normalizedPoint inp) =
      ((inp.R : ℝ)⁻¹) • (ratListToEuclid m inp.point - ratListToEuclid m inp.center) := by
  ext i
  have hi : i.1 < (normalizedPoint inp).length := by
    rw [length_normalizedPoint (hp.trans hm.symm), hm]; exact i.2
  rw [ratListToEuclid_apply, List.getD_eq_getElem _ _ hi]
  simp only [normalizedPoint, List.getElem_map, List.getElem_zip, PiLp.smul_apply, PiLp.sub_apply,
    ratListToEuclid_apply, smul_eq_mul]
  rw [List.getD_eq_getElem _ _ (hp ▸ i.2), List.getD_eq_getElem _ _ (hm ▸ i.2)]
  push_cast; ring

/-- Precision exponent `g` for coordinate LMO inside Frank–Wolfe: satisfies
`64 * (m + 1) * D^2 < 2^g`. -/
@[expose] def fwPrecExp (m D : ℕ) : ℕ :=
  Nat.log 2 (64 * (m + 1) * D * D) + 1

theorem fwPrecExp_eq_log (m D : ℕ) :
    fwPrecExp m D = Nat.log 2 (64 * (m + 1) * D * D) + 1 := rfl

@[gcongr]
theorem fwPrecExp_mono {m₁ m₂ D₁ D₂ : ℕ} (hm : m₁ ≤ m₂) (hD : D₁ ≤ D₂) :
    fwPrecExp m₁ D₁ ≤ fwPrecExp m₂ D₂ := by
  dsimp [fwPrecExp]; gcongr

/-- Number of Frank–Wolfe iterations `T = 128 * D^2`. -/
@[expose] def fwSteps (D : ℕ) : ℕ :=
  128 * D * D

theorem fwSteps_eq_mul (D : ℕ) : fwSteps D = 128 * D * D := rfl

@[gcongr]
theorem fwSteps_mono {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) : fwSteps D₁ ≤ fwSteps D₂ := by
  dsimp [fwSteps]; gcongr

/-- Scaled iterate vector `x^(t)` represented from the weighted integer sum `S : List ℤ` at step
`t`: `x^(0) = 0` and `x^(t) = (2 / (t (t + 1) * 2^(g + 5))) • S` for `t ≥ 1`. -/
@[expose] def fwIterateList (g t : ℕ) (S : List ℤ) : List ℚ :=
  if decide (t = 0) then S.map fun _ ↦ 0
  else
    let den : ℤ := ((t * (t + 1) : ℕ) : ℤ) * (2 : ℤ) ^ (g + 5)
    S.map fun z ↦ Rat.divInt (2 * z) den

@[simp]
theorem fwIterateList_zero (g : ℕ) (S : List ℤ) :
    fwIterateList g 0 S = S.map fun _ ↦ 0 := by
  simp [fwIterateList]

@[simp]
theorem length_fwIterateList (g t : ℕ) (S : List ℤ) :
    (fwIterateList g t S).length = S.length := by
  dsimp only [fwIterateList]; split_ifs <;> simp

/-- Single deterministic step of inexact Frank–Wolfe minimizing `(1/2) ‖z - y₁‖²` over `K₁`. -/
@[expose] def frankWolfeStep (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (y1 : List ℚ) (g : ℕ) (st : ℕ × List ℤ) : ℕ × List ℤ :=
  let t := st.1
  let xList := fwIterateList g t st.2
  let cList := (y1.zip xList).map fun p ↦ p.1 - p.2
  let sInt := coordLmoLoop oracle inp cList g
  let w : ℤ := ((t + 1 : ℕ) : ℤ)
  let S' := (st.2.zip sInt).map fun p ↦ p.1 + w * p.2
  (t + 1, S')

theorem frankWolfeStep_eq_pair (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (y1 : List ℚ) (g : ℕ) (st : ℕ × List ℤ) :
    frankWolfeStep oracle inp y1 g st =
      let xList := fwIterateList g st.1 st.2
      let sInt := coordLmoLoop oracle inp ((y1.zip xList).map fun p ↦ p.1 - p.2) g
      (st.1 + 1, (st.2.zip sInt).map fun p ↦ p.1 + ((st.1 + 1 : ℕ) : ℤ) * p.2) := rfl

/-- Deterministic Frank–Wolfe weak-membership decision procedure on `(inp, invRelTol)` using a
`WVAL` reply function `oracle`. -/
@[expose] def frankWolfeWmem (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (invRelTol : ℕ) : Bool :=
  if inp.center.isEmpty then true
  else
    let m := inp.center.length
    let D := if decide (invRelTol = 0) then 1 else invRelTol
    let g := fwPrecExp m D
    let T := fwSteps D
    let y1 := normalizedPoint inp
    let fin := (frankWolfeStep oracle inp y1 g)^[T] (0, List.replicate m 0)
    let xFin := fwIterateList g T fin.2
    let diff := (xFin.zip y1).map fun p ↦ p.1 - p.2
    let normSq := sumRatList (diff.map fun q ↦ q * q)
    let δ1 := inp.tol / inp.R
    decide (normSq ≤ δ1 * δ1 / 2)

@[simp]
theorem frankWolfeWmem_empty (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (invRelTol : ℕ) (h : inp.center.isEmpty = true) :
    frankWolfeWmem oracle inp invRelTol = true := by
  simp [frankWolfeWmem, h]

theorem frankWolfeWmem_nonempty (oracle : WvalQuery → Bool) (inp : CenteredWmemInput)
    (invRelTol : ℕ) (h : inp.center.isEmpty = false) :
    frankWolfeWmem oracle inp invRelTol =
      let D := if decide (invRelTol = 0) then 1 else invRelTol
      let g := fwPrecExp inp.center.length D
      let T := fwSteps D
      let y1 := normalizedPoint inp
      let fin := (frankWolfeStep oracle inp y1 g)^[T] (0, List.replicate inp.center.length 0)
      let diff := ((fwIterateList g T fin.2).zip y1).map fun p ↦ p.1 - p.2
      decide (sumRatList (diff.map fun q ↦ q * q) ≤ (inp.tol / inp.R) * (inp.tol / inp.R) / 2) := by
  simp [frankWolfeWmem, h]

/-- Weighted quadratic Frank–Wolfe descent step on the unit ball `‖·‖ ≤ 1`. -/
private theorem fw_weighted_descent {m : ℕ}
    {z_t s_star z_star y1E : EuclideanSpace ℝ (Fin m)} {t : ℕ} {err : ℝ}
    (hz_t1 : ‖z_t‖ ≤ 1) (hs1 : ‖s_star‖ ≤ 1) (hprev :
      (t : ℝ) * ((t : ℝ) + 1) * ((1 / 2 : ℝ) * ‖z_t - y1E‖ ^ 2 -
        (1 / 2 : ℝ) * ‖z_star - y1E‖ ^ 2) ≤
      (t : ℝ) * ((t : ℝ) + 1) * err + 8 * (t : ℝ))
    (hlmo : ⟪z_t - y1E, s_star - z_t⟫ ≤ ⟪z_t - y1E, z_star - z_t⟫ + err) :
    let η : ℝ := 2 / ((t : ℝ) + 2)
    let z_next : EuclideanSpace ℝ (Fin m) := (1 - η) • z_t + η • s_star
    ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1) * ((1 / 2 : ℝ) * ‖z_next - y1E‖ ^ 2 -
      (1 / 2 : ℝ) * ‖z_star - y1E‖ ^ 2) ≤
    ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) + 1) * err + 8 * ((t + 1 : ℕ) : ℝ) := by
  intro η z_next
  have hη0 : 0 ≤ η := by positivity
  have hquad : (1 / 2 : ℝ) * ‖z_next - y1E‖ ^ 2 =
      (1 / 2 : ℝ) * ‖z_t - y1E‖ ^ 2 + η * ⟪z_t - y1E, s_star - z_t⟫ +
        (η ^ 2 / 2) * ‖s_star - z_t‖ ^ 2 := by
    have hdecomp : z_next - y1E = (z_t - y1E) + η • (s_star - z_t) := by
      dsimp only [z_next]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hdecomp, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη0,
      inner_smul_right]
    ring
  have hdiam : ‖s_star - z_t‖ ≤ 2 := by
    calc ‖s_star - z_t‖ ≤ ‖s_star‖ + ‖z_t‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add hs1 hz_t1
      _ = 2 := by norm_num
  have hdiam_sq : ‖s_star - z_t‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s_star - z_t)]
  have hconv_f : ⟪z_t - y1E, z_star - z_t⟫ ≤
      (1 / 2 : ℝ) * ‖z_star - y1E‖ ^ 2 - (1 / 2 : ℝ) * ‖z_t - y1E‖ ^ 2 := by
    have hid : ‖z_star - y1E‖ ^ 2 =
        ‖z_t - y1E‖ ^ 2 + 2 * ⟪z_t - y1E, z_star - z_t⟫ + ‖z_star - z_t‖ ^ 2 := by
      have hdecomp : z_star - y1E = (z_t - y1E) + (z_star - z_t) := by abel
      rw [hdecomp, norm_add_sq_real]
    nlinarith [sq_nonneg ‖z_star - z_t‖]
  let g_t := (1 / 2 : ℝ) * ‖z_t - y1E‖ ^ 2 - (1 / 2 : ℝ) * ‖z_star - y1E‖ ^ 2
  let g_next := (1 / 2 : ℝ) * ‖z_next - y1E‖ ^ 2 - (1 / 2 : ℝ) * ‖z_star - y1E‖ ^ 2
  have hdesc : g_next ≤ (1 - η) * g_t + η * err + 2 * η ^ 2 := by
    have h1 : η * ⟪z_t - y1E, s_star - z_t⟫ ≤ η * (-g_t + err) :=
      mul_le_mul_of_nonneg_left (by dsimp only [g_t]; linarith) hη0
    have h2 : (η ^ 2 / 2) * ‖s_star - z_t‖ ^ 2 ≤ 2 * η ^ 2 := by
      nlinarith [sq_nonneg η]
    dsimp only [g_next, g_t] at h1 ⊢
    linarith
  have hweight_pos : (0 : ℝ) < ((t : ℝ) + 1) * ((t : ℝ) + 2) := by positivity
  have hmul_desc := mul_le_mul_of_nonneg_left hdesc hweight_pos.le
  have h1_eq : ((t : ℝ) + 1) * ((t : ℝ) + 2) * (1 - η) = (t : ℝ) * ((t : ℝ) + 1) := by
    dsimp [η]; field_simp; ring
  have h2_eq : ((t : ℝ) + 1) * ((t : ℝ) + 2) * η = 2 * ((t : ℝ) + 1) := by
    dsimp [η]; field_simp
  have h3_le : ((t : ℝ) + 1) * ((t : ℝ) + 2) * (2 * η ^ 2) ≤ 8 := by
    have heq : ((t : ℝ) + 1) * ((t : ℝ) + 2) * (2 * η ^ 2) =
        8 * (((t : ℝ) + 1) / ((t : ℝ) + 2)) := by
      dsimp [η]; field_simp; ring
    rw [heq]
    have hfrac : ((t : ℝ) + 1) / ((t : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hleft_id : ((t : ℝ) + 1) * ((t : ℝ) + 2) *
      ((1 - η) * g_t + η * err + 2 * η ^ 2) =
      ((t : ℝ) * ((t : ℝ) + 1)) * g_t + 2 * ((t : ℝ) + 1) * err +
        ((t : ℝ) + 1) * ((t : ℝ) + 2) * (2 * η ^ 2) := by
    calc _ = (((t : ℝ) + 1) * ((t : ℝ) + 2) * (1 - η)) * g_t +
          (((t : ℝ) + 1) * ((t : ℝ) + 2) * η) * err +
          ((t : ℝ) + 1) * ((t : ℝ) + 2) * (2 * η ^ 2) := by ring
      _ = _ := by rw [h1_eq, h2_eq]
  rw [hleft_id] at hmul_desc
  push_cast
  have hcast_eq : ((t : ℝ) + 1 + 1) = (t : ℝ) + 2 := by ring
  rw [hcast_eq]
  have hrhs_id : ((t : ℝ) + 1) * ((t : ℝ) + 2) * err + 8 * ((t : ℝ) + 1) =
      ((t : ℝ) * ((t : ℝ) + 1) * err + 8 * (t : ℝ)) + 2 * ((t : ℝ) + 1) * err + 8 := by ring
  have hprev' : (t : ℝ) * ((t : ℝ) + 1) * g_t ≤ (t : ℝ) * ((t : ℝ) + 1) * err + 8 * (t : ℝ) := hprev
  change ((t : ℝ) + 1) * ((t : ℝ) + 2) * g_next ≤ _
  linarith only [hprev', hmul_desc, h3_le, hrhs_id]

/-- **Unconditional soundness of `frankWolfeWmem`**: for every well-bounded centered convex body
`K ⊆ EuclideanSpace ℝ (Fin inp.center.length)`, every valid `WVAL` oracle on `K`, and every
`invRelTol ≥ R / δ`, `frankWolfeWmem oracle inp invRelTol` outputs a `ValidWmemReply K inp.point
inp.tol`. -/
theorem frankWolfeWmem_valid {inp : CenteredWmemInput}
    {K : Set (EuclideanSpace ℝ (Fin inp.center.length))} {invRelTol : ℕ}
    (hlen : inp.point.length = inp.center.length)
    (htol : 0 < inp.tol)
    (hinv : (inp.R : ℝ) / (inp.tol : ℝ) ≤ (invRelTol : ℝ))
    (hbody : IsWellBoundedCenteredBody K
      (ratListToEuclid inp.center.length inp.center) (inp.r : ℝ) (inp.R : ℝ))
    {oracle : WvalQuery → Bool}
    (horacle : ∀ w : WvalQuery, w.coeffs.length = inp.center.length → 0 < w.tol →
      ValidWvalReply K w.coeffs w.rhs w.tol (oracle w)) :
    ValidWmemReply K inp.point inp.tol (frankWolfeWmem oracle inp invRelTol) := by
  dsimp only [frankWolfeWmem]
  by_cases hemp : inp.center.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hm0 : inp.center.length = 0 := by simp [List.isEmpty_iff.mp hemp]
    obtain ⟨z, hz⟩ := hbody.nonempty
    refine ⟨z, hz, ?_⟩
    have heq : ratListToEuclid inp.center.length inp.point = z := by
      ext i; exact absurd i.2 (by omega)
    rw [heq, sub_self, norm_zero]
    exact_mod_cast htol.le
  · have hemp_f : inp.center.isEmpty = false := Bool.eq_false_iff.mpr hemp
    simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
    let m := inp.center.length
    let a₀ := ratListToEuclid m inp.center
    set D : ℕ := if decide (invRelTol = 0) then 1 else invRelTol
    have hD_pos : 1 ≤ D := by
      dsimp [D]; split_ifs with h0
      · exact le_rfl
      · have : invRelTol ≠ 0 := mt decide_eq_true h0; omega
    have hD_ge : (inp.R : ℝ) / (inp.tol : ℝ) ≤ (D : ℝ) := by
      dsimp [D]; split_ifs with h0
      · have h0' : invRelTol = 0 := of_decide_eq_true h0
        rw [h0', Nat.cast_zero] at hinv
        have hR : 0 < (inp.R : ℝ) := lt_of_lt_of_le hbody.r_pos hbody.r_le_R
        have htolR : 0 < (inp.tol : ℝ) := by exact_mod_cast htol
        have : 0 < (inp.R : ℝ) / (inp.tol : ℝ) := div_pos hR htolR
        linarith
      · exact hinv
    set g := fwPrecExp m D
    set T := fwSteps D
    set y1L := normalizedPoint inp
    set y1E := ratListToEuclid m y1L
    have hy1_len : y1L.length = m := length_normalizedPoint hlen
    have hy1_eq : y1E = ((inp.R : ℝ)⁻¹) • (ratListToEuclid m inp.point - a₀) :=
      ratListToEuclid_normalizedPoint rfl hlen
    have hR_pos : 0 < (inp.R : ℝ) := lt_of_lt_of_le hbody.r_pos hbody.r_le_R
    have htol_pos : 0 < (inp.tol : ℝ) := by exact_mod_cast htol
    set δ1 : ℝ := (inp.tol : ℝ) / (inp.R : ℝ)
    have hδ1_pos : 0 < δ1 := div_pos htol_pos hR_pos
    have hinvD_le_δ1 : 1 / (D : ℝ) ≤ δ1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (D : ℝ))]
      have hmul := mul_le_mul_of_nonneg_right hD_ge hδ1_pos.le
      have hid : (inp.R : ℝ) / (inp.tol : ℝ) * δ1 = 1 := by
        dsimp [δ1]; field_simp [hR_pos.ne', htol_pos.ne']
      linarith
    have hinvD_le_one : 1 / (D : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hD_pos
    set γ : ℝ := 1 / (2 : ℝ) ^ g
    have h2g_gt : 64 * (m + 1) * D * D < 2 ^ g := by
      dsimp [g, fwPrecExp]
      exact Nat.lt_pow_succ_log_self one_lt_two _
    have hγ_le : γ ≤ 1 / (64 * ((m : ℝ) + 1) * (D : ℝ) ^ 2) := by
      dsimp only [γ]
      have hcast : 64 * ((m : ℝ) + 1) * (D : ℝ) ^ 2 < (2 : ℝ) ^ g := by
        have : ((64 * (m + 1) * D * D : ℕ) : ℝ) < ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast h2g_gt
        push_cast at this; linarith
      exact one_div_le_one_div_of_le (by positivity) hcast.le
    have hγ_δ1 : ((m : ℝ) + 1) * γ ≤ δ1 ^ 2 / 64 := by
      calc ((m : ℝ) + 1) * γ
          ≤ ((m : ℝ) + 1) * (1 / (64 * ((m : ℝ) + 1) * (D : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hγ_le (by positivity)
        _ = (1 / (D : ℝ)) ^ 2 / 64 := by field_simp
        _ ≤ δ1 ^ 2 / 64 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinvD_le_δ1 2)
              (by norm_num)
    have hsqrt_m_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) + 1 := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hsq : Real.sqrt (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt hm_nn]; nlinarith
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    have hshadow_err_le : Real.sqrt (m : ℝ) * γ ≤ δ1 / 64 := by
      calc Real.sqrt (m : ℝ) * γ
          ≤ ((m : ℝ) + 1) * γ := mul_le_mul_of_nonneg_right hsqrt_m_le (by positivity)
        _ ≤ (1 / (D : ℝ)) ^ 2 / 64 := by
            calc ((m : ℝ) + 1) * γ
                ≤ ((m : ℝ) + 1) * (1 / (64 * ((m : ℝ) + 1) * (D : ℝ) ^ 2)) :=
                  mul_le_mul_of_nonneg_left hγ_le (by positivity)
              _ = (1 / (D : ℝ)) ^ 2 / 64 := by field_simp
        _ ≤ (1 / (D : ℝ)) / 64 := by
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            have h1 : (1 / (D : ℝ)) ^ 2 = (1 / (D : ℝ)) * (1 / (D : ℝ)) := sq _
            rw [h1]
            exact mul_le_of_le_one_right (by positivity) hinvD_le_one
        _ ≤ δ1 / 64 := div_le_div_of_nonneg_right hinvD_le_δ1 (by norm_num)
    set step := frankWolfeStep oracle inp y1L g
    set init : ℕ × List ℤ := (0, List.replicate m 0)
    have htraj : ∀ t : ℕ,
        let st := step^[t] init
        st.1 = t ∧ st.2.length = m ∧
        (∀ z ∈ st.2, z.natAbs ≤ t * (t + 1) * 2 ^ (g + 4)) ∧
        ∃ z_t ∈ normBody K a₀ (inp.R : ℝ),
          ‖ratListToEuclid m (fwIterateList g t st.2) - z_t‖ ≤ Real.sqrt (m : ℝ) * γ ∧
          ∀ z_star ∈ normBody K a₀ (inp.R : ℝ),
            (t : ℝ) * ((t : ℝ) + 1) * ((1 / 2 : ℝ) * ‖z_t - y1E‖ ^ 2 -
              (1 / 2 : ℝ) * ‖z_star - y1E‖ ^ 2) ≤
            (t : ℝ) * ((t : ℝ) + 1) * ((2 * Real.sqrt (m : ℝ) + 1) * γ) + 8 * (t : ℝ) := by
      intro t
      induction t with
      | zero =>
        refine ⟨rfl, List.length_replicate, fun z hz ↦ ?_, 0, zero_mem_normBody hbody, ?_, ?_⟩
        · have hz0 : z = 0 := List.eq_of_mem_replicate hz; simp [hz0]
        · simp only [Function.iterate_zero, id_eq, init]
          have hx0 : ratListToEuclid m (fwIterateList g 0 (List.replicate m 0)) = 0 := by
            ext i; simp [fwIterateList_zero, ratListToEuclid_apply]
          rw [hx0, sub_zero, norm_zero]; positivity
        · intro _ _; simp
      | succ t ih =>
        obtain ⟨ht1, htlen, ht_abs, z_t, hz_t, hxz_t, hgap_t⟩ := ih
        rw [Function.iterate_succ_apply']
        set st := step^[t] init
        set xList := fwIterateList g t st.2
        have hx_len : xList.length = m := by
          dsimp [xList, fwIterateList]; split_ifs <;> simp [htlen]
        set cList := (y1L.zip xList).map fun p ↦ p.1 - p.2
        have hc_len : cList.length = m := by simp [cList, hy1_len, hx_len]
        have hc_euclid : ratListToEuclid m cList = y1E - ratListToEuclid m xList := by
          ext i
          rw [ratListToEuclid_apply, List.getD_eq_getElem _ _ (by rw [hc_len]; exact i.2)]
          simp only [cList, List.getElem_map, List.getElem_zip, PiLp.sub_apply, y1E,
            ratListToEuclid_apply]
          rw [List.getD_eq_getElem _ _ (by rw [hy1_len]; exact i.2),
            List.getD_eq_getElem _ _ (by rw [hx_len]; exact i.2)]
          push_cast; rfl
        set sInt := coordLmoLoop oracle inp cList g
        obtain ⟨hs_len, hs_abs, s_star, hs_mem, hs_inf, hs_opt⟩ :=
          coordLmoLoop_spec rfl hbody horacle hc_len g
        have hs_len' : sInt.length = m := hs_len
        have hstep_eq : step st =
            (t + 1, (st.2.zip sInt).map fun p ↦ p.1 + ((t + 1 : ℕ) : ℤ) * p.2) := by
          dsimp only [step, frankWolfeStep]; rw [ht1]
        rw [hstep_eq]
        set S' := (st.2.zip sInt).map fun p ↦ p.1 + ((t + 1 : ℕ) : ℤ) * p.2
        have hS'_len : S'.length = m := by simp [S', htlen, hs_len']
        have hS'_abs : ∀ z ∈ S', z.natAbs ≤ (t + 1) * (t + 2) * 2 ^ (g + 4) := by
          intro z hz
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hz
          have ha := ht_abs a (List.of_mem_zip hab).1
          have hb := hs_abs b (List.of_mem_zip hab).2
          have htri : (a + ((t + 1 : ℕ) : ℤ) * b).natAbs ≤ a.natAbs + (t + 1) * b.natAbs := by
            calc (a + ((t + 1 : ℕ) : ℤ) * b).natAbs
                ≤ a.natAbs + (((t + 1 : ℕ) : ℤ) * b).natAbs := Int.natAbs_add_le _ _
              _ = a.natAbs + (t + 1) * b.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
          have h2eq : 2 ^ (g + 5) = 2 * 2 ^ (g + 4) := by rw [pow_succ, mul_comm]
          have hmul_b : (t + 1) * b.natAbs ≤ (t + 1) * (2 * 2 ^ (g + 4)) :=
            Nat.mul_le_mul_left _ (h2eq ▸ hb)
          have hsum_eq : t * (t + 1) * 2 ^ (g + 4) + (t + 1) * (2 * 2 ^ (g + 4)) =
              (t + 1) * (t + 2) * 2 ^ (g + 4) := by ring
          exact htri.trans ((Nat.add_le_add ha hmul_b).trans hsum_eq.le)
        set η : ℝ := 2 / ((t : ℝ) + 2)
        have hη0 : 0 ≤ η := by positivity
        have hη1 : η ≤ 1 := by
          dsimp [η]; rw [div_le_one (by positivity)]; linarith
        set sHatE : EuclideanSpace ℝ (Fin m) :=
          WithLp.toLp 2 fun i : Fin m ↦ ((sInt.getD i.1 0 : ℤ) : ℝ) / (2 : ℝ) ^ (g + 5)
        have hsHat_norm : ‖sHatE - s_star‖ ≤ Real.sqrt (m : ℝ) * γ := by
          have hsq : ‖sHatE - s_star‖ ^ 2 ≤ (Real.sqrt (m : ℝ) * γ) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            calc ∑ i : Fin m, ‖(sHatE - s_star) i‖ ^ 2
                ≤ ∑ _ : Fin m, γ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  have hi := hs_inf i
                  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm]
                  exact pow_le_pow_left₀ (abs_nonneg _) hi 2
              _ = (m : ℝ) * γ ^ 2 := by simp
          nlinarith [norm_nonneg (sHatE - s_star),
            mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (by positivity : (0 : ℝ) ≤ γ)]
        have hx_upd : ratListToEuclid m (fwIterateList g (t + 1) S') =
            (1 - η) • ratListToEuclid m xList + η • sHatE := by
          ext i
          have hiS' : i.1 < (fwIterateList g (t + 1) S').length := by
            simp [fwIterateList, hS'_len, i.2]
          rw [ratListToEuclid_apply, List.getD_eq_getElem _ _ hiS']
          simp only [fwIterateList, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
            List.getElem_map, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sHatE]
          have hiS'0 : i.1 < S'.length := by rw [hS'_len]; exact i.2
          have hit0 : i.1 < st.2.length := by rw [htlen]; exact i.2
          have his0 : i.1 < sInt.length := by rw [hs_len]; exact i.2
          have hS'_i : S'[i.1]'hiS'0 = st.2[i.1]'hit0 + ((t + 1 : ℕ) : ℤ) * sInt[i.1]'his0 := by
            simp [S', List.getElem_zip]
          rw [hS'_i, List.getD_eq_getElem _ _ his0, Rat.divInt_eq_div]
          push_cast
          by_cases ht0 : t = 0
          · subst ht0
            have hx0 : ratListToEuclid m xList i = 0 := by
              simp [xList, fwIterateList_zero, ratListToEuclid_apply]
            have hst0 : st.2[i.1]'hit0 = 0 := by
              simp [st, init]
            rw [hx0, hst0]
            dsimp only [η]
            push_cast
            field_simp
            ring
          · have hxt : ratListToEuclid m xList i =
                (2 * (st.2[i.1]'hit0 : ℝ)) /
                  (((t : ℝ) * ((t : ℝ) + 1)) * (2 : ℝ) ^ (g + 5)) := by
              have hix : i.1 < xList.length := by rw [hx_len]; exact i.2
              rw [ratListToEuclid_apply, List.getD_eq_getElem _ _ hix]
              dsimp only [xList, fwIterateList]
              simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte, List.getElem_map]
              rw [Rat.divInt_eq_div]
              push_cast; ring
            rw [hxt]
            dsimp only [η]
            have htR_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
            field_simp [htR_pos.ne']
            ring
        let z_next : EuclideanSpace ℝ (Fin m) := (1 - η) • z_t + η • s_star
        have hz_next : z_next ∈ normBody K a₀ (inp.R : ℝ) :=
          convex_normBody hbody hz_t hs_mem (by linarith) hη0 (by ring)
        have hxz_next : ‖ratListToEuclid m (fwIterateList g (t + 1) S') - z_next‖ ≤
            Real.sqrt (m : ℝ) * γ := by
          rw [hx_upd]
          have hdiff : ((1 - η) • ratListToEuclid m xList + η • sHatE) -
              ((1 - η) • z_t + η • s_star) =
              (1 - η) • (ratListToEuclid m xList - z_t) + η • (sHatE - s_star) := by
            rw [smul_sub, smul_sub]; abel
          rw [hdiff]
          calc ‖(1 - η) • (ratListToEuclid m xList - z_t) + η • (sHatE - s_star)‖
              ≤ ‖(1 - η) • (ratListToEuclid m xList - z_t)‖ + ‖η • (sHatE - s_star)‖ :=
                norm_add_le _ _
            _ = (1 - η) * ‖ratListToEuclid m xList - z_t‖ + η * ‖sHatE - s_star‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_nonneg (by linarith), abs_of_nonneg hη0]
            _ ≤ (1 - η) * (Real.sqrt (m : ℝ) * γ) + η * (Real.sqrt (m : ℝ) * γ) :=
                add_le_add (mul_le_mul_of_nonneg_left hxz_t (by linarith))
                  (mul_le_mul_of_nonneg_left hsHat_norm hη0)
            _ = Real.sqrt (m : ℝ) * γ := by ring
        refine ⟨rfl, hS'_len, hS'_abs, z_next, hz_next, hxz_next, fun z_star hz_star ↦ ?_⟩
        have hz_t1 : ‖z_t‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using normBody_subset_unitBall hbody hz_t
        have hs1 : ‖s_star‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using normBody_subset_unitBall hbody hs_mem
        have hdiam_zstar : ‖z_star - s_star‖ ≤ 2 := by
          have h1 : ‖z_star‖ ≤ 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              normBody_subset_unitBall hbody hz_star
          calc ‖z_star - s_star‖ ≤ ‖z_star‖ + ‖s_star‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add h1 hs1
            _ = 2 := by norm_num
        have hlmo_gap : ⟪z_t - y1E, s_star - z_t⟫ ≤
            ⟪z_t - y1E, z_star - z_t⟫ + (2 * Real.sqrt (m : ℝ) + 1) * γ := by
          have hsup_zstar : ⟪ratListToEuclid m cList, z_star⟫ ≤
              supNormBody K a₀ (inp.R : ℝ) (ratListToEuclid m cList) := by
            obtain ⟨_, _, heq, hmax⟩ := exists_max_supNormBody hbody (ratListToEuclid m cList)
            rw [← heq]; exact hmax z_star hz_star
          have h1 : ⟪ratListToEuclid m xList - y1E, s_star - z_star⟫ ≤ γ := by
            have heq : ⟪ratListToEuclid m xList - y1E, s_star - z_star⟫ =
                ⟪ratListToEuclid m cList, z_star⟫ - ⟪ratListToEuclid m cList, s_star⟫ := by
              rw [hc_euclid, inner_sub_right, inner_sub_left, inner_sub_left,
                inner_sub_left, inner_sub_left]
              ring
            rw [heq]; linarith
          have h2 : ⟪z_t - ratListToEuclid m xList, s_star - z_star⟫ ≤
              2 * Real.sqrt (m : ℝ) * γ := by
            have hnorm_symm : ‖z_t - ratListToEuclid m xList‖ ≤ Real.sqrt (m : ℝ) * γ := by
              rwa [norm_sub_rev]
            have hnorm_symm2 : ‖s_star - z_star‖ ≤ 2 := by rwa [norm_sub_rev]
            calc ⟪z_t - ratListToEuclid m xList, s_star - z_star⟫
                ≤ |⟪z_t - ratListToEuclid m xList, s_star - z_star⟫| := le_abs_self _
              _ ≤ ‖z_t - ratListToEuclid m xList‖ * ‖s_star - z_star‖ := abs_real_inner_le_norm _ _
              _ ≤ (Real.sqrt (m : ℝ) * γ) * 2 :=
                  mul_le_mul hnorm_symm hnorm_symm2 (norm_nonneg _) (by positivity)
              _ = 2 * Real.sqrt (m : ℝ) * γ := by ring
          have hsplit : ⟪z_t - y1E, s_star - z_t⟫ - ⟪z_t - y1E, z_star - z_t⟫ =
              ⟪ratListToEuclid m xList - y1E, s_star - z_star⟫ +
                ⟪z_t - ratListToEuclid m xList, s_star - z_star⟫ := by
            have hs1' : s_star - z_t - (z_star - z_t) = s_star - z_star := by abel
            have hs2 : z_t - y1E = (ratListToEuclid m xList - y1E) +
                (z_t - ratListToEuclid m xList) := by abel
            rw [← inner_sub_right, hs1', hs2, inner_add_left]
          linarith
        exact fw_weighted_descent hz_t1 hs1 (hgap_t z_star hz_star) hlmo_gap
    obtain ⟨_, hT_len, _, z_T, hz_T, hxz_T, hgap_T⟩ := htraj T
    set fin := step^[T] init
    set xFinL := fwIterateList g T fin.2
    have hxFin_len : xFinL.length = m := by
      dsimp [xFinL, fwIterateList]; split_ifs <;> simp [hT_len]
    set xFinE := ratListToEuclid m xFinL
    set diffL := (xFinL.zip y1L).map fun p ↦ p.1 - p.2
    have hdiff_len : diffL.length = m := by simp [diffL, hxFin_len, hy1_len]
    set normSqQ : ℚ := sumRatList (diffL.map fun q ↦ q * q)
    have hnormSq_R : (normSqQ : ℝ) = ‖xFinE - y1E‖ ^ 2 := by
      have hsq : normSqQ = dotRatList diffL diffL := (dotRatList_self diffL).symm
      rw [hsq, dotRatList_cast_eq_inner hdiff_len hdiff_len, real_inner_self_eq_norm_sq]
      congr 2
      ext i
      rw [ratListToEuclid_apply, List.getD_eq_getElem _ _ (by rw [hdiff_len]; exact i.2)]
      simp only [diffL, List.getElem_map, List.getElem_zip, PiLp.sub_apply, xFinE, y1E,
        ratListToEuclid_apply]
      rw [List.getD_eq_getElem _ _ (by rw [hxFin_len]; exact i.2),
        List.getD_eq_getElem _ _ (by rw [hy1_len]; exact i.2)]
      push_cast; rfl
    set δ1Q : ℚ := inp.tol / inp.R
    have hδ1Q_R : ((δ1Q * δ1Q / 2 : ℚ) : ℝ) = δ1 ^ 2 / 2 := by
      dsimp [δ1Q, δ1]; push_cast; ring
    by_cases hdec : normSqQ ≤ δ1Q * δ1Q / 2
    · rw [decide_eq_true hdec, validWmemReply_true]
      have hnorm_x_le : ‖xFinE - y1E‖ ^ 2 ≤ δ1 ^ 2 / 2 := by
        have h1 : (normSqQ : ℝ) ≤ ((δ1Q * δ1Q / 2 : ℚ) : ℝ) := by exact_mod_cast hdec
        rwa [hnormSq_R, hδ1Q_R] at h1
      have hnorm_x : ‖xFinE - y1E‖ ≤ (3 / 4 : ℝ) * δ1 := by
        have hsq : ‖xFinE - y1E‖ ^ 2 ≤ ((3 / 4 : ℝ) * δ1) ^ 2 := by nlinarith
        nlinarith [norm_nonneg (xFinE - y1E)]
      have hnorm_z : ‖z_T - y1E‖ ≤ δ1 := by
        have htri : ‖z_T - y1E‖ ≤ ‖xFinE - y1E‖ + ‖xFinE - z_T‖ := by
          have heq : z_T - y1E = (xFinE - y1E) - (xFinE - z_T) := by abel
          rw [heq]; exact norm_sub_le _ _
        linarith
      obtain ⟨zK, hzK, rfl⟩ := hz_T
      refine ⟨zK, hzK, ?_⟩
      have hscaled : ((inp.R : ℝ)⁻¹) • (zK - ratListToEuclid m inp.point) =
          ((inp.R : ℝ)⁻¹) • (zK - a₀) - y1E := by
        rw [hy1_eq, ← smul_sub]
        congr 1; abel
      have hnorm_eq : ‖ratListToEuclid m inp.point - zK‖ =
          (inp.R : ℝ) * ‖((inp.R : ℝ)⁻¹) • (zK - a₀) - y1E‖ := by
        rw [← hscaled, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos),
          ← mul_assoc, mul_inv_cancel₀ hR_pos.ne', one_mul, norm_sub_rev]
      rw [hnorm_eq]
      calc (inp.R : ℝ) * ‖((inp.R : ℝ)⁻¹) • (zK - a₀) - y1E‖
          ≤ (inp.R : ℝ) * δ1 := mul_le_mul_of_nonneg_left hnorm_z hR_pos.le
        _ = (inp.tol : ℝ) := by dsimp [δ1]; field_simp [hR_pos.ne']
    · rw [decide_eq_false hdec, validWmemReply_false]
      intro hy_in
      have hy_K : ratListToEuclid m inp.point ∈ K := innerParallel_subset htol_pos.le hy_in
      have hy1_mem : y1E ∈ normBody K a₀ (inp.R : ℝ) :=
        ⟨ratListToEuclid m inp.point, hy_K, hy1_eq.symm⟩
      have hgap := hgap_T y1E hy1_mem
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hgap
      have hT_pos : (0 : ℝ) < (T : ℝ) := by dsimp [T, fwSteps]; positivity
      have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
      have hT_ge : 128 * (D : ℝ) ^ 2 ≤ (T : ℝ) := by
        dsimp [T, fwSteps]; push_cast; linarith
      have h8_div : 8 / ((T : ℝ) + 1) ≤ δ1 ^ 2 / 16 := by
        calc 8 / ((T : ℝ) + 1)
            ≤ 8 / (128 * (D : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          _ = (1 / (D : ℝ)) ^ 2 / 16 := by field_simp; ring
          _ ≤ δ1 ^ 2 / 16 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinvD_le_δ1 2)
                (by norm_num)
      have h3γ : (2 * Real.sqrt (m : ℝ) + 1) * γ ≤ 3 * δ1 ^ 2 / 64 := by
        have h1 : 2 * Real.sqrt (m : ℝ) + 1 ≤ 3 * ((m : ℝ) + 1) := by linarith
        calc (2 * Real.sqrt (m : ℝ) + 1) * γ
            ≤ (3 * ((m : ℝ) + 1)) * γ := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 3 * (((m : ℝ) + 1) * γ) := by ring
          _ ≤ 3 * (δ1 ^ 2 / 64) := mul_le_mul_of_nonneg_left hγ_δ1 (by norm_num)
          _ = 3 * δ1 ^ 2 / 64 := by ring
      have hf_le : (1 / 2 : ℝ) * ‖z_T - y1E‖ ^ 2 ≤ 7 * δ1 ^ 2 / 64 := by
        have hdiv := div_le_div_of_nonneg_right hgap (mul_pos hT_pos hT1_pos).le
        have hL : (T : ℝ) * ((T : ℝ) + 1) * ((1 / 2 : ℝ) * ‖z_T - y1E‖ ^ 2) /
            ((T : ℝ) * ((T : ℝ) + 1)) = (1 / 2 : ℝ) * ‖z_T - y1E‖ ^ 2 :=
          mul_div_cancel_left₀ _ (mul_pos hT_pos hT1_pos).ne'
        have hR : ((T : ℝ) * ((T : ℝ) + 1) * ((2 * Real.sqrt (m : ℝ) + 1) * γ) + 8 * (T : ℝ)) /
            ((T : ℝ) * ((T : ℝ) + 1)) =
            (2 * Real.sqrt (m : ℝ) + 1) * γ + 8 / ((T : ℝ) + 1) := by
          field_simp [hT_pos.ne', hT1_pos.ne']
        rw [hL, hR] at hdiv
        linarith only [hdiv, h3γ, h8_div]
      have hnorm_z_lt : ‖z_T - y1E‖ ≤ δ1 / 2 := by
        have hsq : ‖z_T - y1E‖ ^ 2 ≤ (δ1 / 2) ^ 2 := by nlinarith only [hf_le, hδ1_pos]
        nlinarith only [hsq, hδ1_pos, norm_nonneg (z_T - y1E)]
      have hnorm_x_lt : ‖xFinE - y1E‖ ≤ (33 / 64 : ℝ) * δ1 := by
        have htri : ‖xFinE - y1E‖ ≤ ‖xFinE - z_T‖ + ‖z_T - y1E‖ := by
          have heq : xFinE - y1E = (xFinE - z_T) + (z_T - y1E) := by abel
          rw [heq]; exact norm_add_le _ _
        linarith only [htri, hxz_T, hshadow_err_le, hnorm_z_lt]
      have hnorm_sq_lt : ‖xFinE - y1E‖ ^ 2 < δ1 ^ 2 / 2 := by
        have hsq : ‖xFinE - y1E‖ ^ 2 ≤ ((33 / 64 : ℝ) * δ1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_x_lt 2
        nlinarith only [hsq, hδ1_pos]
      have hgt_R : δ1 ^ 2 / 2 < ‖xFinE - y1E‖ ^ 2 := by
        have hgtQ : δ1Q * δ1Q / 2 < normSqQ := not_le.mp hdec
        have hgtR : ((δ1Q * δ1Q / 2 : ℚ) : ℝ) < (normSqQ : ℝ) := by exact_mod_cast hgtQ
        rwa [hnormSq_R, hδ1Q_R] at hgtR
      linarith only [hnorm_sq_lt, hgt_R]

end CslibFrontier.Complexity
