module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Base-2 Binary Entropy and Quadratic Lower Bounds

Defines the base-2 binary entropy function `H(p) = binEntropy p / log 2` and proves basic
analytic properties together with the tight quadratic lower bound `1 - (1 - 2 p)^2 ≤ H(p)` on
`[0, 1]` (with exact equality characterization `{0, 1/2, 1}`) and the derived strict sum
inequality `H(p) + H(1/2 - √(p (1 - p))) > 1` on `(0, 1/2)`.
-/

public section

namespace CslibFrontier.Foundations.Analysis

open Real

section BinaryEntropy

/-- The base-2 binary entropy function `H(p) = -p log₂ p - (1 - p) log₂ (1 - p)`, defined via
Mathlib's natural-logarithm `Real.binEntropy`. -/
@[expose] noncomputable def binEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Base-2 logarithmic expansion of `binEntropyBits`. -/
theorem binEntropyBits_eq_logb (p : ℝ) :
    binEntropyBits p = -(p * Real.logb 2 p) - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.logb]
  ring

@[simp]
theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

@[simp]
theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [binEntropyBits, one_div, Real.binEntropy_two_inv, div_self hlog]

/-- Symmetry of base-2 binary entropy: `H(1 - p) = H(p)`. -/
theorem binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  rw [binEntropyBits, binEntropyBits, Real.binEntropy_one_sub]

/-- Nonnegativity of `binEntropyBits` on `[0, 1]`. -/
theorem binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_nonneg (by norm_num))

/-- Strict positivity of `binEntropyBits` on `(0, 1)`. -/
theorem binEntropyBits_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < binEntropyBits p :=
  div_pos (Real.binEntropy_pos hp0 hp1) (Real.log_pos (by norm_num))

/-- Upper bound `H(p) ≤ 1`. -/
theorem binEntropyBits_le_one (p : ℝ) : binEntropyBits p ≤ 1 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_le_one hlog).mpr Real.binEntropy_le_log_two

/-- `binEntropyBits` is strictly increasing on `[0, 1 / 2]`. -/
theorem binEntropyBits_strictMonoOn : StrictMonoOn binEntropyBits (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [one_div] at hx hy
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn hx hy hxy) hlog

/-- Continuity of `binEntropyBits`. -/
@[fun_prop]
theorem binEntropyBits_continuous : Continuous binEntropyBits :=
  Real.binEntropy_continuous.div_const _

end BinaryEntropy

section BinaryEntropyBounds

/-- Helper: `log 2 ∈ (0.69, 0.70)`. -/
private theorem log_two_bounds : (0.69 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.70 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- Strict quadratic lower bound on `(0, 1 / 2)`: `1 - (1 - 2 * p) ^ 2 < H(p)`. -/
private theorem one_sub_sq_lt_binEntropyBits_of_Ioo {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    1 - (1 - 2 * p) ^ 2 < binEntropyBits p := by
  let g : ℝ → ℝ := fun x ↦ binEntropyBits x - (1 - (1 - 2 * x) ^ 2)
  let g' : ℝ → ℝ := fun x ↦ Real.log ((1 - x) / x) / Real.log 2 - 4 * (1 - 2 * x)
  let g'' : ℝ → ℝ := fun x ↦ -1 / (Real.log 2 * x * (1 - x)) + 8
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo : (0.69 : ℝ) < Real.log 2 := log_two_bounds.1
  have hlog2_hi : Real.log 2 < 0.70 := log_two_bounds.2
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := fun x hx ↦ by
    have h1 : HasDerivAt binEntropyBits (Real.log ((1 - x) / x) / Real.log 2) x := by
      unfold binEntropyBits
      rw [Real.log_div (sub_pos.mpr hx.2).ne' hx.1.ne']
      exact (Real.hasDerivAt_binEntropy hx.1.ne' hx.2.ne).div_const _
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - 2 * t) ^ 2) (4 * (1 - 2 * x)) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
        simpa [mul_one] using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) ^ 2) (2 * (1 - 2 * x) ^ 1 * (-2)) x :=
        ha.pow 2
      convert hb.const_sub (1 : ℝ) using 1; ring
    exact h1.sub h2
  have hg'_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g' (g'' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hq_pos : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx.2) hx.1
    have hq : HasDerivAt (fun t : ℝ ↦ (1 - t) / t) ((-1) / (x ^ 2)) x := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) / t) ((-1 * x - (1 - x) * 1) / x ^ 2) x :=
        hnum.fun_div (hasDerivAt_id x) hx0
      convert hd using 1; ring
    have hlogq : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) / t))
        (((-1) / (x ^ 2)) / ((1 - x) / x)) x := hq.log hq_pos.ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) / t) / Real.log 2)
        (-1 / (Real.log 2 * x * (1 - x))) x := by
      convert hlogq.div_const (Real.log 2) using 1
      field_simp [hx0, hx1, hlog2.ne']
    have h2 : HasDerivAt (fun t : ℝ ↦ 4 * (1 - 2 * t)) (-8) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
        simpa [mul_one] using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (1 : ℝ)
      convert ha.const_mul 4 using 1; norm_num
    convert h1.sub h2 using 1; dsimp [g'']; ring
  -- Inflection point `p₀ ∈ (0, 1 / 2)` where `8 * log 2 * p₀ * (1 - p₀) = 1`.
  have hdisc_pos : 0 < 1 - 1 / (2 * Real.log 2) := by
    have : 1 / (2 * Real.log 2) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith
  have hdisc_lt1 : 1 - 1 / (2 * Real.log 2) < 1 := by
    have : 0 < 1 / (2 * Real.log 2) := by positivity
    linarith
  let p₀ : ℝ := (1 - Real.sqrt (1 - 1 / (2 * Real.log 2))) / 2
  have hp₀_pos : 0 < p₀ := by
    have hsq : Real.sqrt (1 - 1 / (2 * Real.log 2)) < 1 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    dsimp [p₀]; linarith
  have hp₀_lt : p₀ < 1 / 2 := by
    have hsq : 0 < Real.sqrt (1 - 1 / (2 * Real.log 2)) := Real.sqrt_pos.mpr hdisc_pos
    dsimp [p₀]; linarith
  have hp₀_eq : p₀ * (1 - p₀) = 1 / (8 * Real.log 2) := by
    dsimp [p₀]
    have hsq : Real.sqrt (1 - 1 / (2 * Real.log 2)) ^ 2 = 1 - 1 / (2 * Real.log 2) :=
      Real.sq_sqrt hdisc_pos.le
    calc
      (1 - Real.sqrt (1 - 1 / (2 * Real.log 2))) / 2 *
          (1 - (1 - Real.sqrt (1 - 1 / (2 * Real.log 2))) / 2)
          = (1 - Real.sqrt (1 - 1 / (2 * Real.log 2)) ^ 2) / 4 := by ring
      _ = (1 - (1 - 1 / (2 * Real.log 2))) / 4 := by rw [hsq]
      _ = 1 / (8 * Real.log 2) := by field_simp [hlog2.ne']; ring
  have hg''_sign : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (x < p₀ → g'' x < 0) ∧ (p₀ < x → 0 < g'' x) := fun x hx ↦ by
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hden : 0 < Real.log 2 * x * (1 - x) := mul_pos (mul_pos hlog2 hx.1) hx1
    have hdiff : x * (1 - x) - p₀ * (1 - p₀) = (x - p₀) * (1 - x - p₀) := by ring
    have hsum : 0 < 1 - x - p₀ := by linarith [hx.2]
    have hg''_eq : g'' x = (8 * Real.log 2 * x * (1 - x) - 1) / (Real.log 2 * x * (1 - x)) := by
      dsimp [g'']
      field_simp [hlog2.ne', hx.1.ne', hx1.ne']
      ring
    have h8 : 8 * Real.log 2 * (p₀ * (1 - p₀)) = 1 := by
      rw [hp₀_eq]; field_simp [hlog2.ne']
    constructor
    · intro hlt
      rw [hg''_eq]
      refine div_neg_of_neg_of_pos ?_ hden
      have hprod : x * (1 - x) < p₀ * (1 - p₀) := by nlinarith
      nlinarith
    · intro hgt
      rw [hg''_eq]
      refine div_pos ?_ hden
      have hprod : p₀ * (1 - p₀) < x * (1 - x) := by nlinarith
      nlinarith
  -- Step 1: On `[p₀, 1 / 2]`, `g'` is strictly increasing with `g'(1 / 2) = 0`, so `g' < 0` on
  -- `[p₀, 1 / 2)`, hence `g` is strictly decreasing on `[p₀, 1 / 2]` and `g(x) > g(1 / 2) = 0`.
  have hg'_strictMono : StrictMonoOn g' (Set.Icc p₀ (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.div_const (ContinuousOn.log ?_ ?_) _
      · exact (continuousOn_const.sub continuousOn_id).div continuousOn_id
          fun x hx ↦ (lt_of_lt_of_le hp₀_pos hx.1).ne'
      · intro x hx
        exact (div_pos (by linarith [hx.2]) (lt_of_lt_of_le hp₀_pos hx.1)).ne'
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hg'_deriv x ⟨hp₀_pos.trans hx.1, hx.2.trans (by norm_num)⟩).deriv]
      exact (hg''_sign x ⟨hp₀_pos.trans hx.1, hx.2⟩).2 hx.1
  have hg'_half : g' (1 / 2) = 0 := by
    dsimp [g']; norm_num
  have hg_strictAnti : StrictAntiOn g (Set.Icc p₀ (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · exact (binEntropyBits_continuous.sub (by fun_prop)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hg_deriv x ⟨hp₀_pos.trans hx.1, hx.2.trans (by norm_num)⟩).deriv]
      rw [← hg'_half]
      exact hg'_strictMono ⟨hx.1.le, hx.2.le⟩ ⟨hp₀_lt.le, le_rfl⟩ hx.2
  have hg_half : g (1 / 2) = 0 := by
    dsimp [g]; rw [binEntropyBits_half]; norm_num
  have hg_pos_right : ∀ x ∈ Set.Ico p₀ (1 / 2), 0 < g x := fun x hx ↦ by
    rw [← hg_half]
    exact hg_strictAnti ⟨hx.1, hx.2.le⟩ ⟨hp₀_lt.le, le_rfl⟩ hx.2
  -- Step 2: On `(0, p₀)`, `g'` is antitone, so MVT on `[0, p]` and `[p, p₀]` yields
  -- `(g p₀ - g p) / (p₀ - p) ≤ g p / p`, whence `g p > 0`.
  rcases le_or_gt p₀ p with hge | hlt
  · exact sub_pos.mp (hg_pos_right p ⟨hge, hp1⟩)
  · have hg'_anti : AntitoneOn g' (Set.Ioo 0 p₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (by fun_prop)
        refine ContinuousOn.div_const (ContinuousOn.log ?_ ?_) _
        · exact (continuousOn_const.sub continuousOn_id).div continuousOn_id fun x hx ↦ hx.1.ne'
        · intro x hx; exact (div_pos (by linarith [hx.2]) hx.1).ne'
      · intro x hx
        rw [isOpen_Ioo.interior_eq] at hx
        exact (hg'_deriv x ⟨hx.1,
          hx.2.trans (hp₀_lt.trans (by norm_num))⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [isOpen_Ioo.interior_eq] at hx
        rw [(hg'_deriv x ⟨hx.1, hx.2.trans (hp₀_lt.trans (by norm_num))⟩).deriv]
        exact ((hg''_sign x ⟨hx.1, hx.2.trans hp₀_lt⟩).1 hx.2).le
    have hg_cont : Continuous g := binEntropyBits_continuous.sub (by fun_prop)
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' hp0 hg_cont.continuousOn
      fun x hx ↦ hg_deriv x ⟨hx.1, hx.2.trans (hlt.trans (hp₀_lt.trans (by norm_num)))⟩
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont.continuousOn
      fun x hx ↦ hg_deriv x ⟨hp0.trans hx.1, hx.2.trans (hp₀_lt.trans (by norm_num))⟩
    have hc_le : g' c₂ ≤ g' c₁ :=
      hg'_anti ⟨hc₁.1, hc₁.2.trans hlt⟩ ⟨hp0.trans hc₂.1, hc₂.2⟩ (hc₁.2.trans hc₂.1).le
    have hg0 : g 0 = 0 := by dsimp [g]; simp
    have hgp₀ : 0 < g p₀ := hg_pos_right p₀ ⟨le_rfl, hp₀_lt⟩
    rw [hslope₁, hslope₂, hg0, sub_zero, sub_zero] at hc_le
    have hp₀p : 0 < p₀ - p := sub_pos.mpr hlt
    have hcross : (g p₀ - g p) * p ≤ g p * (p₀ - p) := by
      have h1 := mul_le_mul_of_nonneg_right hc_le (mul_pos hp₀p hp0).le
      have hL : (g p₀ - g p) / (p₀ - p) * ((p₀ - p) * p) = (g p₀ - g p) * p := by
        field_simp [hp₀p.ne']
      have hR : g p / p * ((p₀ - p) * p) = g p * (p₀ - p) := by
        field_simp [hp0.ne']
      linarith
    have hgp_pos : 0 < g p := by nlinarith
    exact sub_pos.mp hgp_pos

/-- **Lemma**: for every `p ∈ [0, 1]`, `1 - (1 - 2 * p) ^ 2 ≤ H(p)`. -/
theorem one_sub_sq_le_binEntropyBits {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (1 - 2 * p) ^ 2 ≤ binEntropyBits p := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · norm_num
  rcases lt_trichotomy p (1 / 2) with hlt | rfl | hgt
  · exact (one_sub_sq_lt_binEntropyBits_of_Ioo hp0' hlt).le
  · rw [binEntropyBits_half]; norm_num
  · have h := one_sub_sq_lt_binEntropyBits_of_Ioo (p := 1 - p) (by linarith) (by linarith)
    rw [binEntropyBits_one_sub] at h
    have hsq : (1 - 2 * (1 - p)) ^ 2 = (1 - 2 * p) ^ 2 := by ring
    linarith

/-- Equality characterization in the result: for `p ∈ [0, 1]`,
`H(p) = 1 - (1 - 2 * p) ^ 2 ↔ p = 0 ∨ p = 1 / 2 ∨ p = 1`. -/
theorem binEntropyBits_eq_one_sub_sq_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropyBits p = 1 - (1 - 2 * p) ^ 2 ↔ p = 0 ∨ p = 1 / 2 ∨ p = 1 := by
  constructor
  · intro heq
    by_contra hne
    push Not at hne
    rcases hne with ⟨h0, hhalf, h1⟩
    have hp0' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
    have hp1' : p < 1 := lt_of_le_of_ne hp1 h1
    rcases lt_or_gt_of_ne hhalf with hlt | hgt
    · linarith [one_sub_sq_lt_binEntropyBits_of_Ioo hp0' hlt]
    · have h := one_sub_sq_lt_binEntropyBits_of_Ioo (p := 1 - p) (by linarith) (by linarith)
      rw [binEntropyBits_one_sub] at h
      have hsq : (1 - 2 * (1 - p)) ^ 2 = (1 - 2 * p) ^ 2 := by ring
      linarith
  · rintro (rfl | rfl | rfl)
    · simp
    · rw [binEntropyBits_half]; norm_num
    · rw [binEntropyBits_one]; norm_num

/-- **Lemma**: for every `p ∈ (0, 1 / 2)`,
`H(p) + H(1 / 2 - √((1 - p) * p)) - 1 > 0`. -/
theorem binEntropyBits_add_gt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    0 < binEntropyBits p + binEntropyBits (1 / 2 - Real.sqrt ((1 - p) * p)) - 1 := by
  have hprod_pos : 0 < (1 - p) * p := mul_pos (by linarith) hp0
  have hprod_lt : (1 - p) * p < (1 / 2) ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt ((1 - p) * p) := Real.sqrt_pos.mpr hprod_pos
  have hsqrt_lt : Real.sqrt ((1 - p) * p) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact hprod_lt
  have h1 := one_sub_sq_lt_binEntropyBits_of_Ioo hp0 hp1
  have h2 := one_sub_sq_lt_binEntropyBits_of_Ioo (p := 1 / 2 - Real.sqrt ((1 - p) * p))
    (by linarith) (by linarith)
  have hsq : (1 - 2 * (1 / 2 - Real.sqrt ((1 - p) * p))) ^ 2 = 4 * ((1 - p) * p) := by
    have hs : Real.sqrt ((1 - p) * p) ^ 2 = (1 - p) * p := Real.sq_sqrt hprod_pos.le
    calc
      (1 - 2 * (1 / 2 - Real.sqrt ((1 - p) * p))) ^ 2 = 4 * Real.sqrt ((1 - p) * p) ^ 2 := by ring
      _ = 4 * ((1 - p) * p) := by rw [hs]
  linarith

end BinaryEntropyBounds

end CslibFrontier.Foundations.Analysis
