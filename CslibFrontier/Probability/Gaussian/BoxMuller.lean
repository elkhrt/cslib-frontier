module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Box–Muller Transform and Uniform Grid Discretization Coupling

Formalizes the Box–Muller transform mapping independent `Uniform(0, 1)` random variables to
independent standard Gaussian random variables, together with an explicit dyadic grid rounding and
uniform-jitter coupling with quantitative discretization error bounds:

* `unitUniform`: Lebesgue measure restricted to the open unit interval `(0, 1)`.
* `boxMuller`, `boxMuller2`: the 1D and 2D Box–Muller transforms
  `(u, v) ↦ √(-2 log u) cos(2π v)` and `(u, v) ↦ (√(-2 log u) cos(2π v), √(-2 log u) sin(2π v))`.
* `boxMuller2_map_unitUniform`, `boxMuller_map_unitUniform`: exact pushforward laws proving that
  `boxMuller2` maps `Uniform(0, 1) × Uniform(0, 1)` to `𝒩(0, 1) × 𝒩(0, 1)` and `boxMuller` maps
  it to `𝒩(0, 1)`.
* `unifOfGrid`, `gridPoint`, `unifFinMeasure`, `unifOfGrid_map_eq_unitUniform`: exact coupling
  between an `M`-bit dyadic grid index with independent `Uniform(0, 1)` jitter and `Uniform(0, 1)`.
* `abs_boxMuller_sub_le`: explicit worst-case discretization bound
  `|boxMuller u' v' - boxMuller u v| ≤ 2^{-⌊M/4⌋}` for `M ≥ 24` whenever
  `|u' - u|, |v' - v| ≤ 2^{-M} / 2` and `u ≥ 2^{-⌊M/3⌋}`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace CslibFrontier.Probability.Gaussian

/-! ### Uniform Measure on `(0, 1)` and Box–Muller Transform -/

/-- Lebesgue measure restricted to the open unit interval `(0, 1)`. -/
@[expose] noncomputable def unitUniform : Measure ℝ :=
  volume.restrict (Set.Ioo (0 : ℝ) 1)

instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform := ⟨by
  rw [unitUniform, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num⟩

/-- 1D Box–Muller transform `√(-2 log u) cos(2π v)`. -/
@[expose] noncomputable def boxMuller (u v : ℝ) : ℝ :=
  Real.sqrt (-2 * Real.log u) * Real.cos (2 * Real.pi * v)

/-- 2D Box–Muller transform `(√(-2 log u) cos(2π v), √(-2 log u) sin(2π v))`. -/
@[expose] noncomputable def boxMuller2 (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (-2 * Real.log p.1) * Real.cos (2 * Real.pi * p.2),
   Real.sqrt (-2 * Real.log p.1) * Real.sin (2 * Real.pi * p.2))

/-- The 1D Box–Muller map `(u, v) ↦ boxMuller u v` is measurable. -/
theorem measurable_boxMuller : Measurable (fun p : ℝ × ℝ ↦ boxMuller p.1 p.2) := by
  unfold boxMuller
  fun_prop

/-- The 2D Box–Muller map `boxMuller2` is measurable. -/
theorem measurable_boxMuller2 : Measurable boxMuller2 := by
  unfold boxMuller2
  fun_prop

/-- Angular periodicity and rescaling lemma: for any `2π`-periodic measurable `g : ℝ → ℝ≥0∞`,
`(2π)⁻¹ ∫_{-π}^{π} g(θ) dθ = ∫_0^1 g(2π v) dv`. -/
private theorem lintegral_Ioo_neg_pi_pi_eq_unit {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hper : ∀ θ : ℝ, g (θ + 2 * Real.pi) = g θ) :
    ENNReal.ofReal (2 * Real.pi)⁻¹ * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ =
      ∫⁻ v in Set.Ioo (0 : ℝ) 1, g (2 * Real.pi * v) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hsplit1 : (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ) =
      (∫⁻ θ in Set.Ioo (-Real.pi) 0, g θ) + ∫⁻ θ in Set.Ioo 0 Real.pi, g θ := by
    have hae : Set.Ioo (-Real.pi) Real.pi =ᵐ[volume]
        (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi) := by
      have hdiff : Set.Ioo (-Real.pi) Real.pi \ (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi) ⊆
          ({0} : Set ℝ) := by
        intro x hx
        simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and_or, not_lt] at hx
        have h1 : x ≤ 0 := by rcases hx.2.2 with h | h <;> linarith [hx.1.2]
        have h2 : 0 ≤ x := by rcases hx.2.1 with h | h <;> linarith [hx.1.1]
        exact Set.mem_singleton_iff.mpr (le_antisymm h1 h2)
      have hsub : Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi ⊆ Set.Ioo (-Real.pi) Real.pi := by
        intro x hx; rcases hx with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · exact measure_mono_null hdiff (volume_singleton (a := (0 : ℝ)))
      · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioo (by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1])]
  have hshift : (∫⁻ θ in Set.Ioo (-Real.pi) 0, g θ) =
      ∫⁻ θ in Set.Ioo Real.pi (2 * Real.pi), g θ := by
    have h1 := lintegral_add_right_eq_self (μ := volume)
      (fun θ ↦ (Set.Ioo Real.pi (2 * Real.pi)).indicator g θ) (2 * Real.pi)
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← h1]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) 0
    · have hθ' : θ + 2 * Real.pi ∈ Set.Ioo Real.pi (2 * Real.pi) :=
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ', hper θ]
    · have hθ' : θ + 2 * Real.pi ∉ Set.Ioo Real.pi (2 * Real.pi) := fun h ↦
        hθ ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ']
  have hcombine : (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g θ) =
      ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), g θ := by
    rw [hsplit1, hshift, add_comm]
    have hae : Set.Ioo (0 : ℝ) (2 * Real.pi) =ᵐ[volume]
        (Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) := by
      have hdiff : Set.Ioo (0 : ℝ) (2 * Real.pi) \
          (Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi)) ⊆ ({Real.pi} : Set ℝ) := by
        intro x hx
        simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or, not_and_or, not_lt] at hx
        have h1 : x ≤ Real.pi := by rcases hx.2.2 with h | h <;> linarith [hx.1.2]
        have h2 : Real.pi ≤ x := by rcases hx.2.1 with h | h <;> linarith [hx.1.1]
        exact Set.mem_singleton_iff.mpr (le_antisymm h1 h2)
      have hsub : Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) ⊆
          Set.Ioo (0 : ℝ) (2 * Real.pi) := by
        intro x hx; rcases hx with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · exact measure_mono_null hdiff (volume_singleton (a := Real.pi))
      · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
    rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioo (by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1])]
  rw [hcombine]
  have hmap := Real.map_volume_mul_left h2pi_pos.ne'
  have hlin := lintegral_map (μ := volume)
    (f := (Set.Ioo (0 : ℝ) (2 * Real.pi)).indicator g)
    (g := fun v : ℝ ↦ 2 * Real.pi * v)
    (hg.indicator measurableSet_Ioo) (measurable_const_mul (2 * Real.pi))
  rw [hmap, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr h2pi_pos),
    lintegral_indicator measurableSet_Ioo] at hlin
  rw [hlin, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
  · have hv' : 2 * Real.pi * v ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
      ⟨mul_pos h2pi_pos hv.1, by nlinarith [hv.2]⟩
    rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv']
  · have hv' : 2 * Real.pi * v ∉ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun h ↦ by
      have h1 : 0 < v := by nlinarith [h.1]
      have h2 : v < 1 := by nlinarith [h.2]
      exact hv ⟨h1, h2⟩
    rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']

/-- Radial substitution `u = exp(-r²/2)` for the Box–Muller transform:
`∫_{r > 0} r exp(-r²/2) h(r) dr = ∫_{u ∈ (0,1)} h(√(-2 log u)) du`. -/
private theorem lintegral_radial_boxMuller (h : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) * h r =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, h (Real.sqrt (-2 * Real.log u)) := by
  let phi : ℝ → ℝ := fun r ↦ Real.exp (-(r ^ 2) / 2)
  have hphi_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt phi (-r * Real.exp (-(r ^ 2) / 2)) (Set.Ioi 0) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / 2) (-r) r := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      simpa [neg_div] using (hsq.neg.div_const 2)
    have h2 := (Real.hasDerivAt_exp (-(r ^ 2) / 2)).comp r h1
    rw [mul_comm (-r)]
    exact h2.hasDerivWithinAt
  have hphi_inj : Set.InjOn phi (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by
      have h1 := Real.exp_injective heq
      linarith
    have hr1 : 0 < r₁ := hr₁
    have hr2 : 0 < r₂ := hr₂
    nlinarith
  have hphi_img : phi '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
      have : 0 < r ^ 2 := sq_pos_of_pos hr
      linarith
    · rintro ⟨hu0, hu1⟩
      have hlog_neg : Real.log u < 0 := Real.log_neg hu0 hu1
      refine ⟨Real.sqrt (-2 * Real.log u), Real.sqrt_pos.mpr (by linarith), ?_⟩
      dsimp only [phi]
      rw [Real.sq_sqrt (by linarith)]
      have heq : -(-2 * Real.log u) / 2 = Real.log u := by ring
      rw [heq, Real.exp_log hu0]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioi hphi_deriv hphi_inj (fun u ↦ h (Real.sqrt (-2 * Real.log u)))
  rw [hphi_img] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have habs : |-r * Real.exp (-(r ^ 2) / 2)| = r * Real.exp (-(r ^ 2) / 2) := by
    rw [abs_mul, abs_neg, abs_of_pos hr_pos, abs_of_pos (Real.exp_pos _)]
  have hinv : Real.sqrt (-2 * Real.log (phi r)) = r := by
    dsimp only [phi]
    rw [Real.log_exp]
    have heq : -2 * (-(r ^ 2) / 2) = r ^ 2 := by ring
    rw [heq, Real.sqrt_sq hr_pos.le]
  rw [habs, hinv]

/-- **2D Box–Muller theorem**: pushing `Uniform(0, 1) × Uniform(0, 1)` through `boxMuller2`
produces `𝒩(0, 1) × 𝒩(0, 1)`. -/
theorem boxMuller2_map_unitUniform :
    (unitUniform.prod unitUniform).map boxMuller2 =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_boxMuller2 hs]
  have hlhs : (unitUniform.prod unitUniform) (boxMuller2 ⁻¹' s) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ∫⁻ v in Set.Ioo (0 : ℝ) 1, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (boxMuller2 (u, v)) := by
    rw [← lintegral_indicator_one (measurable_boxMuller2 hs)]
    change ∫⁻ a : ℝ × ℝ, (boxMuller2 ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) a
      ∂(unitUniform.prod unitUniform) = _
    rw [lintegral_prod _ ((measurable_const.indicator (measurable_boxMuller2 hs)).aemeasurable)]
    refine lintegral_congr fun u ↦ lintegral_congr fun v ↦ ?_
    by_cases h : boxMuller2 (u, v) ∈ s <;> simp [h]
  have hrhs : ((gaussianReal 0 1).prod (gaussianReal 0 1)) s =
      ∫⁻ q : ℝ × ℝ, s.indicator
        (fun q ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2))) q := by
    rw [Measure.prod_apply hs]
    have hinner : ∀ x : ℝ, (gaussianReal 0 1) (Prod.mk x ⁻¹' s) =
        ∫⁻ y : ℝ, s.indicator (fun q ↦ gaussianPDF 0 1 q.2) (x, y) := fun x ↦ by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurable_prodMk_left hs),
        ← lintegral_indicator (measurable_prodMk_left hs)]
      refine lintegral_congr fun y ↦ ?_
      by_cases h : (x, y) ∈ s <;> simp [h]
    simp_rw [hinner]
    have hmeas_y : Measurable (fun x : ℝ ↦
        ∫⁻ y : ℝ, s.indicator (fun q : ℝ × ℝ ↦ gaussianPDF 0 1 q.2) (x, y)) :=
      (((measurable_gaussianPDF 0 1).comp measurable_snd).indicator hs).lintegral_prod_right'
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeas_y]
    have hpdf_mul : ∀ x y : ℝ, gaussianPDF 0 1 x * gaussianPDF 0 1 y =
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2)) := fun x y ↦ by
      rw [gaussianPDF_def]
      dsimp only
      rw [gaussianPDFReal_def]
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2) / 2))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-(x ^ 2) / 2) * Real.exp (-(y ^ 2) / 2)) := by ring
        _ = (2 * Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2) / 2) := by
            rw [hsq, ← Real.exp_add]; congr 2; ring
    have hmeas_ind : Measurable (fun q : ℝ × ℝ ↦
        s.indicator (fun q ↦ ENNReal.ofReal
          ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2))) q) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator hs
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod _ hmeas_ind.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply]
    have hmeas_gx : Measurable (fun y : ℝ ↦
        s.indicator (fun q : ℝ × ℝ ↦ gaussianPDF 0 1 q.2) (x, y)) :=
      (((measurable_gaussianPDF 0 1).comp measurable_snd).indicator hs).comp measurable_prodMk_left
    rw [← lintegral_const_mul _ hmeas_gx]
    refine lintegral_congr fun y ↦ ?_
    by_cases h : (x, y) ∈ s
    · simp only [Set.indicator_of_mem h]; exact hpdf_mul x y
    · simp [h]
  rw [hlhs, hrhs, ← lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, show (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi) =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      from Measure.prod_restrict _ _ |>.symm]
  have hmeas_pol : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 • s.indicator
        (fun q ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2)))
        (polarCoord.symm p)) := by
    have h1 : Measurable (fun q : ℝ × ℝ ↦
        s.indicator (fun q ↦ ENNReal.ofReal
          ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2))) q) :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator hs
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (h1.comp continuous_polarCoord_symm.measurable)
  rw [lintegral_prod _ hmeas_pol.aemeasurable]
  have hstep1 : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r • s.indicator
          (fun q ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2)))
          (polarCoord.symm (r, θ))) =
      ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) *
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ)) := by
    intro r hr
    have hr_pos : 0 < r := hr
    have hpt : ∀ θ : ℝ,
        ENNReal.ofReal r • s.indicator
          (fun q ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2)))
          (polarCoord.symm (r, θ)) =
        (ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) * ENNReal.ofReal (2 * Real.pi)⁻¹) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ) := fun θ ↦ by
      have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      change ENNReal.ofReal r * s.indicator _ (r * Real.cos θ, r * Real.sin θ) = _
      by_cases hmem : (r * Real.cos θ, r * Real.sin θ) ∈ s
      · simp only [Set.indicator_of_mem hmem, mul_one, hsq]
        rw [← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · simp [hmem]
    simp_rw [hpt]
    have hmeas_g : Measurable (fun θ : ℝ ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ)) :=
      (measurable_const.indicator hs).comp
        ((measurable_const.mul Real.continuous_cos.measurable).prodMk
          (measurable_const.mul Real.continuous_sin.measurable))
    rw [lintegral_const_mul _ hmeas_g, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep1]
  have hstep2 : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ) =
      ∫⁻ v in Set.Ioo (0 : ℝ) 1,
        s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (r * Real.cos (2 * Real.pi * v), r * Real.sin (2 * Real.pi * v)) := by
    intro r _
    refine lintegral_Ioo_neg_pi_pi_eq_unit ?_ ?_
    · exact (measurable_const.indicator hs).comp
        ((measurable_const.mul Real.continuous_cos.measurable).prodMk
          (measurable_const.mul Real.continuous_sin.measurable))
    · intro θ; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hstep3 : (∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) *
        (ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r * Real.cos θ, r * Real.sin θ))) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r * Real.exp (-(r ^ 2) / 2)) *
          (∫⁻ v in Set.Ioo (0 : ℝ) 1,
            s.indicator (fun _ ↦ (1 : ℝ≥0∞))
              (r * Real.cos (2 * Real.pi * v), r * Real.sin (2 * Real.pi * v))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [hstep2 r hr]
  rw [hstep3, lintegral_radial_boxMuller]
  rfl

/-- **1D Box–Muller theorem**: for independent `u, v ~ Uniform(0, 1)`,
`boxMuller u v = √(-2 log u) cos(2π v)` has exact law `𝒩(0, 1)`. -/
theorem boxMuller_map_unitUniform :
    (unitUniform.prod unitUniform).map (fun p : ℝ × ℝ ↦ boxMuller p.1 p.2) =
      gaussianReal 0 1 := by
  have hcomp : (fun p : ℝ × ℝ ↦ boxMuller p.1 p.2) = Prod.fst ∘ boxMuller2 := rfl
  rw [hcomp, ← Measure.map_map measurable_fst measurable_boxMuller2, boxMuller2_map_unitUniform,
    Measure.map_fst_prod, measure_univ, one_smul]

/-! ### Dyadic Grid Rounding, Uniform Jitter Coupling, and Discretization Error -/

/-- Continuous uniform point in `(0, 1)` reconstructed from an `M`-bit grid index `k` and
jitter `η ∈ (0, 1)`. -/
@[expose] noncomputable def unifOfGrid (M : ℕ) (k : Fin (2 ^ M)) (η : ℝ) : ℝ :=
  ((k.val : ℝ) + η) / (2 : ℝ) ^ M

/-- Discrete midpoint representative of bucket `k : Fin (2 ^ M)` in `(0, 1)`. -/
@[expose] noncomputable def gridPoint (M : ℕ) (k : Fin (2 ^ M)) : ℝ :=
  ((k.val : ℝ) + 1 / 2) / (2 : ℝ) ^ M

/-- Uniform probability measure on any finite discrete measurable space `α`. -/
@[expose] noncomputable def unifFinMeasure (α : Type*) [Fintype α] [MeasurableSpace α] :
    Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

instance instIsProbabilityMeasureUnifFinMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (unifFinMeasure α) := ⟨by
  rw [unifFinMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card]
  have hne0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top _)⟩

/-- Reconstructed grid points `unifOfGrid M k η` lie in `(0, 1)` whenever `η ∈ (0, 1)`. -/
theorem unifOfGrid_mem_Ioo {M : ℕ} (k : Fin (2 ^ M)) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    unifOfGrid M k η ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold unifOfGrid
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  refine ⟨div_pos (by linarith [hη.1, Nat.cast_nonneg (α := ℝ) k.val]) h2pos, ?_⟩
  rw [div_lt_one h2pos]
  have hk : (k.val : ℝ) + 1 ≤ (2 : ℝ) ^ M := by
    have : k.val + 1 ≤ 2 ^ M := k.isLt
    exact_mod_cast this
  linarith [hη.2]

/-- Bucket midpoints `gridPoint M k` lie in `(0, 1)`. -/
theorem gridPoint_mem_Ioo {M : ℕ} (k : Fin (2 ^ M)) :
    gridPoint M k ∈ Set.Ioo (0 : ℝ) 1 :=
  unifOfGrid_mem_Ioo k ⟨by norm_num, by norm_num⟩

/-- Every jittered point in bucket `k` is within `(1/2) · 2^{-M}` of the bucket midpoint. -/
theorem abs_gridPoint_sub_unifOfGrid {M : ℕ} (k : Fin (2 ^ M)) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    |gridPoint M k - unifOfGrid M k η| ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹ := by
  unfold gridPoint unifOfGrid
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ M), div_eq_mul_inv]
  have hsub : ((k.val : ℝ) + 1 / 2) - ((k.val : ℝ) + η) = 1 / 2 - η := by ring
  rw [hsub]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [abs_le]; constructor <;> linarith [hη.1, hη.2]

/-- A uniformly random `M`-bit grid index plus independent `Uniform(0, 1)` jitter produces an
exact `Uniform(0, 1)` random variable. -/
theorem unifOfGrid_map_eq_unitUniform (M : ℕ) :
    ((unifFinMeasure (Fin (2 ^ M))).prod unitUniform).map
        (fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) = unitUniform := by
  have hmeas : Measurable (fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) := by
    unfold unifOfGrid
    refine Measurable.div_const ?_ _
    exact (measurable_of_finite (fun k : Fin (2 ^ M) ↦ (k.val : ℝ)) |>.comp measurable_fst).add
      measurable_snd
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  have hsum : ∀ f : Fin (2 ^ M) → ℝ≥0∞,
      ∫⁻ k, f k ∂unifFinMeasure (Fin (2 ^ M)) =
        ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹ * ∑ k : Fin (2 ^ M), f k := fun f ↦ by
    rw [unifFinMeasure, lintegral_smul_measure, smul_eq_mul, lintegral_count, tsum_fintype,
      Fintype.card_fin]
  rw [hsum]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hbucket : ∀ k : Fin (2 ^ M),
      ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹ *
        unitUniform (Prod.mk k ⁻¹' ((fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) ⁻¹' s)) =
      volume (s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M) (((k.val : ℝ) + 1) / (2 : ℝ) ^ M)) := by
    intro k
    let phi : ℝ → ℝ := fun η ↦ ((2 : ℝ) ^ M)⁻¹ * (η + (k.val : ℝ))
    have hpre : Prod.mk k ⁻¹' ((fun p : Fin (2 ^ M) × ℝ ↦ unifOfGrid M p.1 p.2) ⁻¹' s) =
        phi ⁻¹' s := by
      ext η; simp [phi, unifOfGrid, div_eq_inv_mul, add_comm]
    rw [hpre, unitUniform, Measure.restrict_apply (by
      have hm : Measurable phi := measurable_const.mul (measurable_id.add measurable_const)
      exact hm hs)]
    have hmap_add : Measure.map (fun η : ℝ ↦ η + (k.val : ℝ)) volume = volume :=
      (measurePreserving_add_right volume (k.val : ℝ)).map_eq
    have hmap_phi : Measure.map phi volume = ENNReal.ofReal ((2 : ℝ) ^ M) • volume := by
      have hcomp : phi = (fun x : ℝ ↦ ((2 : ℝ) ^ M)⁻¹ * x) ∘ (fun η : ℝ ↦ η + (k.val : ℝ)) := rfl
      rw [hcomp, ← Measure.map_map (measurable_const_mul _) (measurable_add_const _),
        hmap_add, Real.map_volume_mul_left (inv_ne_zero h2pos.ne'), inv_inv, abs_of_pos h2pos]
    have himg : phi ⁻¹' (s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M)
        (((k.val : ℝ) + 1) / (2 : ℝ) ^ M)) = phi ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 := by
      ext η
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, phi]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, ?_⟩
        · rw [div_eq_inv_mul] at h2
          have := (mul_lt_mul_iff_right₀ (inv_pos.mpr h2pos)).mp h2
          linarith
        · rw [div_eq_inv_mul] at h3
          have := (mul_lt_mul_iff_right₀ (inv_pos.mpr h2pos)).mp h3
          linarith
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, ?_⟩
        · rw [div_eq_inv_mul]; exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h2pos)
        · rw [div_eq_inv_mul]; exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h2pos)
    have hmphi : Measurable phi := measurable_const.mul (measurable_id.add measurable_const)
    have h1 := congrArg (fun m : Measure ℝ ↦ m (s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M)
      (((k.val : ℝ) + 1) / (2 : ℝ) ^ M))) hmap_phi
    rw [Measure.map_apply hmphi (hs.inter measurableSet_Ioo), himg,
      smul_apply, smul_eq_mul] at h1
    rw [h1, ← mul_assoc, show ((2 ^ M : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ M) by
      rw [ENNReal.ofReal_pow zero_le_two]; norm_cast,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  rw [Finset.mul_sum]
  simp_rw [hbucket]
  have hdisj : ∀ k₁ k₂ : Fin (2 ^ M), k₁ ≠ k₂ →
      Disjoint (s ∩ Set.Ioo ((k₁.val : ℝ) / (2 : ℝ) ^ M) (((k₁.val : ℝ) + 1) / (2 : ℝ) ^ M))
        (s ∩ Set.Ioo ((k₂.val : ℝ) / (2 : ℝ) ^ M) (((k₂.val : ℝ) + 1) / (2 : ℝ) ^ M)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hne' : k₁.val ≠ k₂.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hk : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
      have hdiv : ((k₁.val : ℝ) + 1) / (2 : ℝ) ^ M ≤ (k₂.val : ℝ) / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right hk h2pos.le
      linarith [hx1.2.2, hx2.2.1]
    · have hk : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
      have hdiv : ((k₂.val : ℝ) + 1) / (2 : ℝ) ^ M ≤ (k₁.val : ℝ) / (2 : ℝ) ^ M :=
        div_le_div_of_nonneg_right hk h2pos.le
      linarith [hx2.2.2, hx1.2.1]
  rw [← measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hdisj k₁ k₂ hne)
    (fun k _ ↦ hs.inter measurableSet_Ioo)]
  rw [unitUniform, Measure.restrict_apply hs]
  refine measure_congr ?_
  have hsub : (⋃ k ∈ (Finset.univ : Finset (Fin (2 ^ M))),
      s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M) (((k.val : ℝ) + 1) / (2 : ℝ) ^ M)) ⊆
      s ∩ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff,
      Set.mem_Ioo] at hx ⊢
    rcases hx with ⟨k, hxs, h1, h2⟩
    refine ⟨hxs, lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) h2pos.le) h1, ?_⟩
    have hk : ((k.val : ℝ) + 1) / (2 : ℝ) ^ M ≤ 1 := by
      rw [div_le_one h2pos]
      have : k.val + 1 ≤ 2 ^ M := k.isLt
      exact_mod_cast this
    linarith
  have hdiff_sub : (s ∩ Set.Ioo (0 : ℝ) 1) \
      (⋃ k ∈ (Finset.univ : Finset (Fin (2 ^ M))),
        s ∩ Set.Ioo ((k.val : ℝ) / (2 : ℝ) ^ M) (((k.val : ℝ) + 1) / (2 : ℝ) ^ M)) ⊆
      (Finset.univ.image fun k : Fin (2 ^ M) ↦ (k.val : ℝ) / (2 : ℝ) ^ M : Set ℝ) := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left, not_exists, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at hx ⊢
    set m : ℕ := Nat.floor (x * (2 : ℝ) ^ M)
    have hx0 : 0 ≤ x := hx.1.2.1.le
    have hm_lt : m < 2 ^ M := by
      have h1 : x * (2 : ℝ) ^ M < (2 : ℝ) ^ M := by
        simpa using mul_lt_mul_of_pos_right hx.1.2.2 h2pos
      have h2 : (m : ℝ) ≤ x * (2 : ℝ) ^ M := Nat.floor_le (by positivity)
      have h3 : (m : ℝ) < ((2 ^ M : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h3
    have hm_le : (m : ℝ) / (2 : ℝ) ^ M ≤ x := by
      rw [div_le_iff₀ h2pos]; exact Nat.floor_le (by positivity)
    have hm_gt : x < ((m : ℝ) + 1) / (2 : ℝ) ^ M := by
      rw [lt_div_iff₀ h2pos]; exact Nat.lt_floor_add_one _
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    by_contra hne
    have hlt : (m : ℝ) / (2 : ℝ) ^ M < x := lt_of_le_of_ne hm_le hne
    exact hx.2 ⟨m, hm_lt⟩ ⟨hx.1.1, hlt, hm_gt⟩
  refine ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  · exact measure_mono_null hdiff_sub ((Finset.finite_toSet _).measure_zero volume)

/-- Elementary `√`-Lipschitz inequality: `|√a - √b| ≤ √|a - b|` for all `a, b ≥ 0`. -/
private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hsq : |Real.sqrt a - Real.sqrt b| ^ 2 ≤ |a - b| := by
    rw [sq_abs]
    have h1 : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
    have h2 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
      rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    calc (Real.sqrt a - Real.sqrt b) ^ 2
        = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := by rw [← sq_abs, sq]
      _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |(Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)| := by
          rw [abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
      _ = |a - b| := by rw [h1]
  calc |Real.sqrt a - Real.sqrt b| = Real.sqrt (|Real.sqrt a - Real.sqrt b| ^ 2) :=
        (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt |a - b| := Real.sqrt_le_sqrt hsq

/-- Elementary bound `|log x - log y| ≤ |x - y| / min x y` for `x, y > 0`. -/
private theorem abs_log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ |x - y| / min x y := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx hxy)), neg_sub,
        ← Real.log_div hy.ne' hx.ne']
    calc Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
      _ = (y - x) / x := by field_simp [hx.ne']
  · rw [min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hyx)), ← Real.log_div hx.ne' hy.ne']
    calc Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
      _ = (x - y) / y := by field_simp [hy.ne']

/-- Explicit discretization error for the Box–Muller transform: if `M ≥ 24`,
`u, u' ∈ (0, 1)`, `|u' - u| ≤ (1/2) 2^{-M}`, `|v' - v| ≤ (1/2) 2^{-M}`, and
`u ≥ 2^{-⌊M/3⌋}`, then `|boxMuller u' v' - boxMuller u v| ≤ 2^{-⌊M/4⌋}`. -/
theorem abs_boxMuller_sub_le {M : ℕ} (hM : 24 ≤ M) {u u' v v' : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hu' : u' ∈ Set.Ioo (0 : ℝ) 1)
    (hdu : |u' - u| ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹)
    (hdv : |v' - v| ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹)
    (hu_lo : ((2 : ℝ) ^ (M / 3))⁻¹ ≤ u) :
    |boxMuller u' v' - boxMuller u v| ≤ ((2 : ℝ) ^ (M / 4))⁻¹ := by
  set u_min : ℝ := (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹
  have humin_pos : 0 < u_min := by positivity
  have h2M_ge : (2 : ℝ) ^ (M / 3) ≤ (2 : ℝ) ^ M :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_le_self M 3)
  have hmin_ge : u_min ≤ min u' u := by
    have hinv_pos : (0 : ℝ) ≤ ((2 : ℝ) ^ (M / 3))⁻¹ := by positivity
    refine le_min ?_ (by dsimp only [u_min]; linarith)
    have hinv_le : ((2 : ℝ) ^ M)⁻¹ ≤ ((2 : ℝ) ^ (M / 3))⁻¹ :=
      inv_anti₀ (by positivity) h2M_ge
    have hdiff := (abs_le.mp hdu).1
    dsimp only [u_min]; linarith
  have hlog_nn : 0 ≤ -2 * Real.log u := by
    have : Real.log u < 0 := Real.log_neg hu.1 hu.2
    linarith
  have hlog'_nn : 0 ≤ -2 * Real.log u' := by
    have : Real.log u' < 0 := Real.log_neg hu'.1 hu'.2
    linarith
  have hrad_diff : |Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)| ≤
      Real.sqrt 2 * ((2 : ℝ) ^ (M / 3))⁻¹ := by
    have hstep1 := abs_sqrt_sub_sqrt_le hlog'_nn hlog_nn
    have hdiff_eq : |-2 * Real.log u' - -2 * Real.log u| = 2 * |Real.log u' - Real.log u| := by
      rw [show -2 * Real.log u' - -2 * Real.log u = (-2) * (Real.log u' - Real.log u) by ring,
        abs_mul]
      norm_num
    have hlog_bd : 2 * |Real.log u' - Real.log u| ≤ 2 * ((2 : ℝ) ^ (M / 3))⁻¹ ^ 2 := by
      have h1 := abs_log_sub_log_le hu'.1 hu.1
      have h2 : |u' - u| / min u' u ≤ ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) / u_min := by
        exact div_le_div₀ (by positivity) hdu humin_pos hmin_ge
      have h3 : ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) / u_min =
          ((2 : ℝ) ^ (M / 3)) / ((2 : ℝ) ^ M) := by
        dsimp only [u_min]; field_simp
      have h3m : 3 * (M / 3) ≤ M := Nat.mul_div_le M 3
      have hpow : (2 : ℝ) ^ (3 * (M / 3)) ≤ (2 : ℝ) ^ M :=
        pow_le_pow_right₀ (by norm_num) h3m
      have hdiv_le : (2 : ℝ) ^ (M / 3) / (2 : ℝ) ^ M ≤ ((2 : ℝ) ^ (M / 3))⁻¹ ^ 2 := by
        rw [inv_pow, div_le_iff₀ (by positivity)]
        have h1 : (2 : ℝ) ^ (M / 3) =
            (((2 : ℝ) ^ (M / 3)) ^ 2)⁻¹ * (2 : ℝ) ^ (3 * (M / 3)) := by
          rw [show 3 * (M / 3) = M / 3 + (M / 3 + M / 3) by omega, pow_add, pow_add]
          field_simp
        calc (2 : ℝ) ^ (M / 3)
            = (((2 : ℝ) ^ (M / 3)) ^ 2)⁻¹ * (2 : ℝ) ^ (3 * (M / 3)) := h1
          _ ≤ (((2 : ℝ) ^ (M / 3)) ^ 2)⁻¹ * (2 : ℝ) ^ M :=
            mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (sq_nonneg _))
      linarith
    calc |Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)|
        ≤ Real.sqrt (2 * |Real.log u' - Real.log u|) := by rw [← hdiff_eq]; exact hstep1
      _ ≤ Real.sqrt (2 * ((2 : ℝ) ^ (M / 3))⁻¹ ^ 2) := Real.sqrt_le_sqrt hlog_bd
      _ = Real.sqrt 2 * ((2 : ℝ) ^ (M / 3))⁻¹ := by
          rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
  have hang_diff : Real.sqrt (-2 * Real.log u') *
      |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)| ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ := by
    have hcos : |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)| ≤
        Real.pi * ((2 : ℝ) ^ M)⁻¹ := by
      have hlip := Real.lipschitzWith_cos.dist_le_mul (2 * Real.pi * v') (2 * Real.pi * v)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
      have h2pi : |2 * Real.pi * v' - 2 * Real.pi * v| = 2 * Real.pi * |v' - v| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      rw [h2pi] at hlip
      calc |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)|
          ≤ 2 * Real.pi * |v' - v| := hlip
        _ ≤ 2 * Real.pi * ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) := by gcongr
        _ = Real.pi * ((2 : ℝ) ^ M)⁻¹ := by ring
    have hrad_ub : Real.sqrt (-2 * Real.log u') ≤ (M : ℝ) := by
      have hu'_ge : u_min ≤ u' := hmin_ge.trans (min_le_left _ _)
      have hlog_le : -2 * Real.log u' ≤ (M : ℝ) ^ 2 := by
        have h1 : Real.log u_min ≤ Real.log u' := Real.log_le_log humin_pos hu'_ge
        have hlog2 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          exact (Real.log_le_log zero_lt_two this).trans_eq (Real.log_exp 1)
        have humin_log : -Real.log u_min ≤ (1 + (M / 3 : ℕ)) * Real.log 2 := by
          dsimp only [u_min]
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_inv, Real.log_pow,
            show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
          linarith
        have hM_ge : (24 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hM3_le : ((M / 3 : ℕ) : ℝ) ≤ (M : ℝ) / 3 := by
          have : (M / 3) * 3 ≤ M := Nat.div_mul_le_self M 3
          have : ((M / 3 : ℕ) : ℝ) * 3 ≤ (M : ℝ) := by exact_mod_cast this
          linarith
        have hprod : (1 + ((M / 3 : ℕ) : ℝ)) * Real.log 2 ≤ 1 + (M : ℝ) / 3 := by
          have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
          calc (1 + ((M / 3 : ℕ) : ℝ)) * Real.log 2
              ≤ (1 + (M : ℝ) / 3) * 1 := by gcongr
            _ = 1 + (M : ℝ) / 3 := mul_one _
        have hM_sq : 2 * (1 + (M : ℝ) / 3) ≤ (M : ℝ) ^ 2 := by
          have hsq1 : (24 : ℝ) * (M : ℝ) ≤ (M : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hM_ge (by positivity)
          linarith
        linarith
      calc Real.sqrt (-2 * Real.log u') ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt hlog_le
        _ = (M : ℝ) := Real.sqrt_sq (Nat.cast_nonneg M)
    have hpow_M : 8 * (M : ℝ) ≤ (2 : ℝ) ^ (M - M / 3) := by
      have hnat : ∀ k : ℕ, 16 ≤ k → 12 * k ≤ 2 ^ k := by
        intro k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction j with
        | zero => norm_num
        | succ j ih =>
          rw [show 16 + (j + 1) = (16 + j) + 1 by omega, pow_succ]
          omega
      have hge16 : 16 ≤ M - M / 3 := by omega
      have h1 := hnat (M - M / 3) hge16
      have h2 : 8 * M ≤ 12 * (M - M / 3) := by omega
      exact_mod_cast (h2.trans h1)
    have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
    calc Real.sqrt (-2 * Real.log u') *
          |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)|
        ≤ (M : ℝ) * (Real.pi * ((2 : ℝ) ^ M)⁻¹) :=
          mul_le_mul hrad_ub hcos (abs_nonneg _) (Nat.cast_nonneg M)
      _ ≤ (M : ℝ) * (4 * ((2 : ℝ) ^ M)⁻¹) := by gcongr
      _ = (8 * (M : ℝ)) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) := by ring
      _ ≤ (2 : ℝ) ^ (M - M / 3) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ M)⁻¹) := by gcongr
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ := by
          have hadd : (2 : ℝ) ^ (M - M / 3) * (2 : ℝ) ^ (M / 3) = (2 : ℝ) ^ M := by
            rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self M 3)]
          rw [← hadd, mul_inv]
          have hrew : (2 : ℝ) ^ (M - M / 3) *
              ((1 / 2 : ℝ) * (((2 : ℝ) ^ (M - M / 3))⁻¹ * ((2 : ℝ) ^ (M / 3))⁻¹)) =
              ((2 : ℝ) ^ (M - M / 3) * ((2 : ℝ) ^ (M - M / 3))⁻¹) *
                ((1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹) := by ring
          rw [hrew, mul_inv_cancel₀ (by positivity), one_mul]
  have htri : |boxMuller u' v' - boxMuller u v| ≤
      |Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)| * |Real.cos (2 * Real.pi * v)| +
      Real.sqrt (-2 * Real.log u') *
        |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)| := by
    unfold boxMuller
    have hdecomp : Real.sqrt (-2 * Real.log u') * Real.cos (2 * Real.pi * v') -
        Real.sqrt (-2 * Real.log u) * Real.cos (2 * Real.pi * v) =
        (Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)) * Real.cos (2 * Real.pi * v) +
        Real.sqrt (-2 * Real.log u') *
          (Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)) := by ring
    rw [hdecomp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hcomb : |boxMuller u' v' - boxMuller u v| ≤ 2 * ((2 : ℝ) ^ (M / 3))⁻¹ := by
    calc |boxMuller u' v' - boxMuller u v|
        ≤ |Real.sqrt (-2 * Real.log u') - Real.sqrt (-2 * Real.log u)| * 1 +
            Real.sqrt (-2 * Real.log u') *
              |Real.cos (2 * Real.pi * v') - Real.cos (2 * Real.pi * v)| :=
            htri.trans (by gcongr; exact Real.abs_cos_le_one _)
      _ ≤ Real.sqrt 2 * ((2 : ℝ) ^ (M / 3))⁻¹ + (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ := by
            rw [mul_one]; exact add_le_add hrad_diff hang_diff
      _ ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ + (1 / 2 : ℝ) * ((2 : ℝ) ^ (M / 3))⁻¹ := by gcongr
      _ = 2 * ((2 : ℝ) ^ (M / 3))⁻¹ := by ring
  refine hcomb.trans ?_
  have hgap : M / 4 + 1 ≤ M / 3 := by omega
  have hpow : (2 : ℝ) ^ (M / 4 + 1) ≤ (2 : ℝ) ^ (M / 3) := pow_le_pow_right₀ (by norm_num) hgap
  rw [pow_succ'] at hpow
  rw [mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end CslibFrontier.Probability.Gaussian
