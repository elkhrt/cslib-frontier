/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Log-concave functions and the Prékopa–Leindler inequality

A nonnegative real-valued function `f` on a real vector space is *log-concave*
(`ProbabilityTheory.IsLogConcave`) when `f x ^ a * f y ^ b ≤ f (a • x + b • y)` for all
`a, b ≥ 0` with `a + b = 1`. A *log-concave probability density*
(`ProbabilityTheory.IsLogConcaveDensity`) is a measurable log-concave function integrating to `1`
with respect to ambient volume.

We establish the one-dimensional Brunn–Minkowski inequality for nonempty measurable subsets of `ℝ`,
deduce the one-dimensional Prékopa–Leindler inequality via the layer-cake representation and
weighted AM–GM, and lift it by Tonelli's theorem to `Fin m → ℝ` for every dimension `m`. As a
consequence, marginals of log-concave functions are log-concave. We also verify closure of
log-concavity under products, truncations, convex-set indicators, affine pullbacks, and finite
product measures, along with concrete examples (nondegenerate Gaussians, uniform densities on
compact intervals, and the standard exponential density).

## Main definitions

* `ProbabilityTheory.IsLogConcave`: log-concavity of a nonnegative real function.
* `ProbabilityTheory.IsLogConcaveDensity`: measurable log-concave probability density.

## Main results

* `ProbabilityTheory.volume_add_le_volume_add_of_measurableSet`: the one-dimensional
  Brunn–Minkowski inequality.
* `ProbabilityTheory.prekopaLeindler_real`, `ProbabilityTheory.prekopaLeindler_fin`: the
  Prékopa–Leindler inequality on `ℝ` and on `Fin m → ℝ`.
* `ProbabilityTheory.IsLogConcave.integral_snd`: marginals of log-concave functions are
  log-concave.
* `ProbabilityTheory.isLogConcaveDensity_gaussianPDFReal`,
  `ProbabilityTheory.isLogConcaveDensity_pi`,
  `ProbabilityTheory.pi_gaussianReal_eq_withDensity`: Gaussian and product log-concave densities.
-/

public section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Pointwise BigOperators Topology

namespace ProbabilityTheory

/-! ### Log-concave functions and densities -/

/-- A nonnegative function `f : E → ℝ` is **log-concave** if
`f x ^ a * f y ^ b ≤ f (a • x + b • y)` for all `x, y : E` and all `a, b : ℝ` with
`0 ≤ a`, `0 ≤ b`, and `a + b = 1`. -/
@[expose] def IsLogConcave {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x y : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    f x ^ a * f y ^ b ≤ f (a • x + b • y)

/-- A **log-concave probability density** on a measure space `(E, volume)` is a measurable
log-concave function `f : E → ℝ` with total integral `1`. -/
structure IsLogConcaveDensity {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasureSpace E] (f : E → ℝ) : Prop where
  /-- The density is measurable. -/
  measurable : Measurable f
  /-- The density is log-concave. -/
  logConcave : IsLogConcave f
  /-- The density integrates to `1` with respect to `volume`. -/
  integral_eq_one : ∫ x, f x = 1

section BasicProperties

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

theorem IsLogConcave.nonneg {f : E → ℝ} (hf : IsLogConcave f) (x : E) : 0 ≤ f x :=
  hf.1 x

theorem IsLogConcave.le {f : E → ℝ} (hf : IsLogConcave f) {x y : E} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f x ^ a * f y ^ b ≤ f (a • x + b • y) :=
  hf.2 x y a b ha hb hab

/-- A constant nonnegative function is log-concave. -/
theorem isLogConcave_const {c : ℝ} (hc : 0 ≤ c) : IsLogConcave (fun _ : E => c) := by
  refine ⟨fun _ => hc, fun _ _ a b ha hb hab => ?_⟩
  rcases hc.eq_or_lt with rfl | hpos
  · by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      simp [hb1]
    · rw [Real.zero_rpow ha0, zero_mul]
  · rw [← Real.rpow_add hpos, hab, Real.rpow_one]

/-- Scaling by a nonnegative constant preserves log-concavity. -/
theorem IsLogConcave.const_mul {f : E → ℝ} (hf : IsLogConcave f) {c : ℝ} (hc : 0 ≤ c) :
    IsLogConcave (fun x => c * f x) := by
  refine ⟨fun x => mul_nonneg hc (hf.nonneg x), fun x y a b ha hb hab => ?_⟩
  rw [Real.mul_rpow hc (hf.nonneg x), Real.mul_rpow hc (hf.nonneg y)]
  calc c ^ a * f x ^ a * (c ^ b * f y ^ b)
      = (c ^ a * c ^ b) * (f x ^ a * f y ^ b) := by ring
    _ ≤ c * f (a • x + b • y) := by
        have hc_eq : c ^ a * c ^ b ≤ c :=
          (isLogConcave_const (E := Unit) hc).le (x := ()) (y := ()) ha hb hab
        exact mul_le_mul hc_eq (hf.le ha hb hab)
          (mul_nonneg (Real.rpow_nonneg (hf.nonneg x) a) (Real.rpow_nonneg (hf.nonneg y) b)) hc

/-- Dividing by a nonnegative constant preserves log-concavity. -/
theorem IsLogConcave.div_const {f : E → ℝ} (hf : IsLogConcave f) {c : ℝ} (hc : 0 ≤ c) :
    IsLogConcave (fun x => f x / c) := by
  simpa only [div_eq_inv_mul] using hf.const_mul (inv_nonneg.2 hc)

/-- The pointwise product of two log-concave functions is log-concave. -/
theorem IsLogConcave.mul {f g : E → ℝ} (hf : IsLogConcave f) (hg : IsLogConcave g) :
    IsLogConcave (fun x => f x * g x) := by
  refine ⟨fun x => mul_nonneg (hf.nonneg x) (hg.nonneg x), fun x y a b ha hb hab => ?_⟩
  rw [Real.mul_rpow (hf.nonneg x) (hg.nonneg x), Real.mul_rpow (hf.nonneg y) (hg.nonneg y)]
  calc f x ^ a * g x ^ a * (f y ^ b * g y ^ b)
      = (f x ^ a * f y ^ b) * (g x ^ a * g y ^ b) := by ring
    _ ≤ f (a • x + b • y) * g (a • x + b • y) :=
        mul_le_mul (hf.le ha hb hab) (hg.le ha hb hab)
          (mul_nonneg (Real.rpow_nonneg (hg.nonneg x) a) (Real.rpow_nonneg (hg.nonneg y) b))
          (hf.nonneg _)

/-- Truncating a log-concave function above at `M ≥ 0` preserves log-concavity. -/
theorem IsLogConcave.min_const {f : E → ℝ} (hf : IsLogConcave f) {M : ℝ} (hM : 0 ≤ M) :
    IsLogConcave (fun x => min (f x) M) := by
  refine ⟨fun x => le_min (hf.nonneg x) hM, fun x y a b ha hb hab => ?_⟩
  have h1 := le_min (hf.nonneg x) hM
  have h2 := le_min (hf.nonneg y) hM
  refine le_min ?_ ?_
  · exact (mul_le_mul (Real.rpow_le_rpow h1 (min_le_left _ _) ha)
      (Real.rpow_le_rpow h2 (min_le_left _ _) hb)
      (Real.rpow_nonneg h2 b) (Real.rpow_nonneg (hf.nonneg x) a)).trans (hf.le ha hb hab)
  · exact (mul_le_mul (Real.rpow_le_rpow h1 (min_le_right _ _) ha)
      (Real.rpow_le_rpow h2 (min_le_right _ _) hb)
      (Real.rpow_nonneg h2 b) (Real.rpow_nonneg hM a)).trans
      ((isLogConcave_const (E := Unit) hM).le (x := ()) (y := ()) ha hb hab)

/-- Restricting a log-concave function to a convex set preserves log-concavity. -/
theorem IsLogConcave.indicator_convex {f : E → ℝ} (hf : IsLogConcave f) {s : Set E}
    (hs : Convex ℝ s) : IsLogConcave (s.indicator f) := by
  refine ⟨fun x => Set.indicator_nonneg (fun y _ => hf.nonneg y) x, fun x y a b ha hb hab => ?_⟩
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hs hx hy ha hb hab)]
      exact hf.le ha hb hab
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hy]
      rcases hb.eq_or_lt with rfl | hbpos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp [Set.indicator_of_mem hx]
      · rw [Real.zero_rpow hbpos.ne', mul_zero]
        exact Set.indicator_nonneg (fun z _ => hf.nonneg z) _
  · simp only [Set.indicator_of_notMem hx]
    rcases ha.eq_or_lt with rfl | hapos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · rw [Real.zero_rpow hapos.ne', zero_mul]
      exact Set.indicator_nonneg (fun z _ => hf.nonneg z) _

/-- The indicator of a convex set is log-concave. -/
theorem isLogConcave_indicator_one {s : Set E} (hs : Convex ℝ s) :
    IsLogConcave (s.indicator (fun _ : E => (1 : ℝ))) :=
  (isLogConcave_const zero_le_one).indicator_convex hs

/-- Precomposing a log-concave function with an affine map `y ↦ x₀ + L y` preserves
log-concavity. -/
theorem IsLogConcave.comp_add_linearMap {f : E → ℝ} (hf : IsLogConcave f) (x₀ : E)
    (L : F →ₗ[ℝ] E) : IsLogConcave (fun y => f (x₀ + L y)) := by
  refine ⟨fun y => hf.nonneg _, fun x y a b ha hb hab => ?_⟩
  dsimp only
  have hcomb : a • (x₀ + L x) + b • (x₀ + L y) = x₀ + L (a • x + b • y) := by
    rw [smul_add, smul_add, map_add, map_smul, map_smul]
    calc a • x₀ + a • L x + (b • x₀ + b • L y)
        = (a • x₀ + b • x₀) + (a • L x + b • L y) := by abel
      _ = (a + b) • x₀ + (a • L x + b • L y) := by rw [add_smul]
      _ = x₀ + (a • L x + b • L y) := by rw [hab, one_smul]
  rw [← hcomb]
  exact hf.le ha hb hab

/-- `exp ∘ (-g)` is log-concave whenever `g` is convex on `Set.univ`. -/
theorem isLogConcave_exp_neg_of_convexOn {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    IsLogConcave (fun x => exp (-g x)) := by
  refine ⟨fun x => (exp_pos _).le, fun x y a b ha hb hab => ?_⟩
  rw [← exp_mul, ← exp_mul, ← exp_add]
  refine exp_le_exp.2 ?_
  have h := hg.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  linarith

/-- Real power distributes over a finite product of nonnegative reals. -/
private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) (r : ℝ) :
    (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, g i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hg a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

/-- A finite product of coordinatewise log-concave functions is log-concave on `ι → ℝ`. -/
theorem isLogConcave_fintype_prod {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, IsLogConcave (f i)) :
    IsLogConcave (fun z : ι → ℝ => ∏ i, f i (z i)) := by
  refine ⟨fun z => Finset.prod_nonneg fun i _ => (hf i).nonneg _, fun x y a b ha hb hab => ?_⟩
  dsimp only
  rw [finset_prod_rpow Finset.univ (fun i _ => (hf i).nonneg _),
    finset_prod_rpow Finset.univ (fun i _ => (hf i).nonneg _), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · exact mul_nonneg (Real.rpow_nonneg ((hf i).nonneg _) a)
      (Real.rpow_nonneg ((hf i).nonneg _) b)
  · simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (hf i).le ha hb hab

end BasicProperties

section DensityProperties

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasureSpace E]

theorem IsLogConcaveDensity.integrable {f : E → ℝ} (hf : IsLogConcaveDensity f) :
    Integrable f :=
  integrable_of_integral_eq_one hf.integral_eq_one

theorem IsLogConcaveDensity.isProbabilityMeasure {f : E → ℝ} (hf : IsLogConcaveDensity f) :
    IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x)) := by
  rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable
      (Eventually.of_forall hf.logConcave.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]

/-- The nondegenerate real Gaussian density `gaussianPDFReal μ v` is a log-concave probability
density. -/
theorem isLogConcaveDensity_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsLogConcaveDensity (gaussianPDFReal μ v) where
  measurable := measurable_gaussianPDFReal μ v
  logConcave := by
    have hvpos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => (x - μ) ^ 2 / (2 * (v : ℝ))) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      have ha' : a = 1 - b := by linarith
      have hcomb : a * x + b * y - μ = a * (x - μ) + b * (y - μ) := by
        rw [ha']; ring
      rw [hcomb, div_le_iff₀ (by positivity)]
      have hdiff :
          (a * (x - μ) ^ 2 + b * (y - μ) ^ 2) - (a * (x - μ) + b * (y - μ)) ^ 2 =
            a * b * ((x - μ) - (y - μ)) ^ 2 := by
        rw [ha']; ring
      have hsq : (a * (x - μ) + b * (y - μ)) ^ 2 ≤ a * (x - μ) ^ 2 + b * (y - μ) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x - μ) - (y - μ)))]
      have hrhs :
          (a * ((x - μ) ^ 2 / (2 * (v : ℝ))) + b * ((y - μ) ^ 2 / (2 * (v : ℝ)))) *
              (2 * (v : ℝ)) =
            a * (x - μ) ^ 2 + b * (y - μ) ^ 2 := by
        field_simp
      linarith
    have hbase := (isLogConcave_exp_neg_of_convexOn hconv).const_mul
      (inv_nonneg.2 (Real.sqrt_nonneg (2 * π * v)))
    simpa only [gaussianPDFReal_def, neg_div] using hbase
  integral_eq_one := integral_gaussianPDFReal_eq_one μ hv

/-- The uniform density on a compact interval `[a, b]` with `a < b` is a log-concave probability
density. -/
theorem isLogConcaveDensity_uniformIcc {a b : ℝ} (hab : a < b) :
    IsLogConcaveDensity ((Icc a b).indicator fun _ : ℝ => (b - a)⁻¹) where
  measurable := measurable_const.indicator measurableSet_Icc
  logConcave := (isLogConcave_const (inv_nonneg.2 (sub_pos.2 hab).le)).indicator_convex
    (convex_Icc a b)
  integral_eq_one := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hab.le, mul_inv_cancel₀ (sub_pos.2 hab).ne']

/-- The standard exponential density `t ↦ if 0 ≤ t then exp (-t) else 0` is a log-concave
probability density. -/
theorem isLogConcaveDensity_exp :
    IsLogConcaveDensity ((Ici (0 : ℝ)).indicator fun t : ℝ => exp (-t)) where
  measurable := (measurable_neg.exp).indicator measurableSet_Ici
  logConcave := (isLogConcave_exp_neg_of_convexOn (convexOn_id convex_univ)).indicator_convex
    (convex_Ici 0)
  integral_eq_one := by
    rw [integral_indicator measurableSet_Ici,
      show ∫ x in Ici (0 : ℝ), exp (-x) = ∫ x in Ioi (0 : ℝ), exp (-x) by
        rw [integral_Ici_eq_integral_Ioi]]
    simpa using integral_exp_neg_Ioi_zero

/-- The product of one-dimensional log-concave probability densities is a log-concave probability
density on `ι → ℝ`. -/
theorem isLogConcaveDensity_pi {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, IsLogConcaveDensity (f i)) :
    IsLogConcaveDensity (fun z : ι → ℝ => ∏ i, f i (z i)) where
  measurable := Finset.measurable_prod _ fun i _ => (hf i).measurable.comp (measurable_pi_apply i)
  logConcave := isLogConcave_fintype_prod fun i => (hf i).logConcave
  integral_eq_one := by
    rw [show (volume : Measure (ι → ℝ)) = Measure.pi fun _ : ι => (volume : Measure ℝ) from rfl,
      integral_fintype_prod_eq_prod]
    simp [fun i => (hf i).integral_eq_one]

/-- A product of measures with nonnegative measurable densities equals `volume.withDensity` of the
product density. -/
theorem pi_withDensity_eq_withDensity_prod {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hm : ∀ i, Measurable (f i)) (hnn : ∀ i t, 0 ≤ f i t) :
    Measure.pi (fun i => volume.withDensity fun t => ENNReal.ofReal (f i t)) =
      volume.withDensity (fun z : ι → ℝ => ENNReal.ofReal (∏ i, f i (z i))) := by
  have h := Measure.pi_withDensity (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun i t => ENNReal.ofReal (f i t)) (fun i => (hm i).ennreal_ofReal)
  rw [h]
  congr 1
  funext z
  exact (ENNReal.ofReal_prod_of_nonneg fun i _ => hnn i (z i)).symm

/-- The standard Gaussian product measure on `ι → ℝ` is `volume.withDensity` of the product of
standard Gaussian densities. -/
theorem pi_gaussianReal_eq_withDensity (ι : Type*) [Fintype ι] :
    (Measure.pi fun _ : ι => gaussianReal 0 1) =
      volume.withDensity (fun z : ι → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) := by
  have h1 : (fun _ : ι => gaussianReal 0 1) =
      fun _ : ι => volume.withDensity fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t) := by
    funext _
    exact gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [h1]
  exact pi_withDensity_eq_withDensity_prod (fun _ => measurable_gaussianPDFReal 0 1)
    (fun _ t => gaussianPDFReal_nonneg 0 1 t)

end DensityProperties

/-! ### One-dimensional Brunn–Minkowski inequality -/

section BrunnMinkowski

/-- Every measurable subset of `ℝ` is exhausted in Lebesgue measure by compact subsets. -/
private theorem exists_compact_subset_gt {S : Set ℝ} (hS : MeasurableSet S) {r : ℝ≥0∞}
    (hr : r < volume S) : ∃ K ⊆ S, IsCompact K ∧ r < volume K := by
  have hUnion : ⋃ n : ℕ, S ∩ Icc (-(n : ℝ)) n = S := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, hx, by linarith [(abs_le.1 hn).1], by linarith [(abs_le.1 hn).2]⟩
  have hmono : Monotone fun n : ℕ => S ∩ Icc (-(n : ℝ)) n := by
    intro m n hmn x ⟨hx, h1, h2⟩
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    exact ⟨hx, by linarith, by linarith⟩
  have hlim : Tendsto (fun n : ℕ => volume (S ∩ Icc (-(n : ℝ)) n)) atTop (𝓝 (volume S)) := by
    have h := tendsto_measure_iUnion_atTop (μ := volume) hmono
    rwa [hUnion] at h
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).1 r hr).exists
  have hfin : volume (S ∩ Icc (-(n : ℝ)) n) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Icc])).ne
  obtain ⟨K, hKS, hKcomp, hrK⟩ :=
    (hS.inter measurableSet_Icc).exists_lt_isCompact_of_ne_top hfin hn
  exact ⟨K, hKS.trans inter_subset_left, hKcomp, hrK⟩

/-- **One-dimensional Brunn–Minkowski inequality for compact sets**: for nonempty compact sets
`A, B ⊆ ℝ`, `volume A + volume B ≤ volume (A + B)`. -/
theorem volume_add_le_volume_add_of_isCompact {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  set a₀ := sSup A
  set b₀ := sInf B
  have ha₀_mem : a₀ ∈ A := hA.isClosed.csSup_mem hAne hA.bddAbove
  have hb₀_mem : b₀ ∈ B := hB.isClosed.csInf_mem hBne hB.bddBelow
  have hA_le : ∀ x ∈ A, x ≤ a₀ := fun x hx => le_csSup hA.bddAbove hx
  have hB_ge : ∀ y ∈ B, b₀ ≤ y := fun y hy => csInf_le hB.bddBelow hy
  set S₁ : Set ℝ := (· + b₀) '' A
  set S₂ : Set ℝ := (a₀ + ·) '' B
  have hS₁_sub : S₁ ⊆ A + B := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.add_mem_add hx hb₀_mem
  have hS₂_sub : S₂ ⊆ A + B := by
    rintro _ ⟨y, hy, rfl⟩
    exact Set.add_mem_add ha₀_mem hy
  have hS₂_meas : MeasurableSet S₂ := (hB.image (continuous_const_add a₀)).measurableSet
  have hS₁_vol : volume S₁ = volume A := by
    simp [S₁, Set.image_add_right]
  have hS₂_vol : volume S₂ = volume B := by
    simp [S₂, Set.image_add_left]
  have hinter : S₁ ∩ S₂ ⊆ {a₀ + b₀} := by
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have h1 : x + b₀ ≤ a₀ + b₀ := by linarith [hA_le x hx]
    have h2 : a₀ + b₀ ≤ a₀ + y := by linarith [hB_ge y hy]
    exact Set.mem_singleton_iff.2 (le_antisymm h1 (hxy ▸ h2))
  have hinter_zero : volume (S₁ ∩ S₂) = 0 :=
    measure_mono_null hinter volume_singleton
  have hunion : volume (S₁ ∪ S₂) = volume S₁ + volume S₂ := by
    have h := measure_union_add_inter S₁ hS₂_meas (μ := volume)
    rw [hinter_zero, add_zero] at h
    exact h
  calc volume A + volume B = volume S₁ + volume S₂ := by rw [hS₁_vol, hS₂_vol]
    _ = volume (S₁ ∪ S₂) := hunion.symm
    _ ≤ volume (A + B) := measure_mono (Set.union_subset hS₁_sub hS₂_sub)

/-- If `x, y ≠ 0` and every pair `r < x` and `s < y` in `ℝ≥0∞` satisfies `r + s ≤ z`, then
`x + y ≤ z`. -/
private theorem ennreal_add_le_of_forall_lt {x y z : ℝ≥0∞} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h : ∀ r < x, ∀ s < y, r + s ≤ z) : x + y ≤ z := by
  rcases eq_or_ne z ⊤ with rfl | hz
  · exact le_top
  have hx_fin : x ≠ ⊤ := by
    intro hx_top
    subst hx_top
    obtain ⟨s, hs⟩ := exists_between (pos_iff_ne_zero.2 hy0)
    have hle : ∀ r < (⊤ : ℝ≥0∞), r ≤ z := fun r hr => le_self_add.trans (h r hr s hs.2)
    have htop : (⊤ : ℝ≥0∞) ≤ z := le_of_forall_lt_imp_le_of_dense hle
    exact hz (top_unique htop)
  have hy_fin : y ≠ ⊤ := by
    intro hy_top
    subst hy_top
    obtain ⟨r, hr⟩ := exists_between (pos_iff_ne_zero.2 hx0)
    have hle : ∀ s < (⊤ : ℝ≥0∞), s ≤ z := fun s hs => le_add_self.trans (h r hr.2 s hs)
    have htop : (⊤ : ℝ≥0∞) ≤ z := le_of_forall_lt_imp_le_of_dense hle
    exact hz (top_unique htop)
  rw [← ENNReal.ofReal_toReal hx_fin, ← ENNReal.ofReal_toReal hy_fin,
    ← ENNReal.ofReal_toReal hz, ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hx_pos : 0 < x.toReal := ENNReal.toReal_pos hx0 hx_fin
  have hy_pos : 0 < y.toReal := ENNReal.toReal_pos hy0 hy_fin
  set δ := min (ε / 2) (min (x.toReal / 2) (y.toReal / 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_x : δ ≤ x.toReal / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_y : δ ≤ y.toReal / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hr_lt : ENNReal.ofReal (x.toReal - δ) < x := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hx_fin]
    exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).2 (by linarith)
  have hs_lt : ENNReal.ofReal (y.toReal - δ) < y := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hy_fin]
    exact (ENNReal.ofReal_lt_ofReal_iff hy_pos).2 (by linarith)
  have hstep := h _ hr_lt _ hs_lt
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_toReal hz, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hstep
  linarith

/-- **One-dimensional Brunn–Minkowski inequality**: for nonempty measurable sets `A, B ⊆ ℝ`,
`volume A + volume B ≤ volume (A + B)`. -/
theorem volume_add_le_volume_add_of_measurableSet {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A + volume B ≤ volume (A + B) := by
  rcases eq_or_ne (volume A) 0 with hA0 | hA0
  · obtain ⟨a, ha⟩ := hAne
    rw [hA0, zero_add]
    have hsub : (a + ·) '' B ⊆ A + B := by
      rintro _ ⟨b, hb, rfl⟩
      exact Set.add_mem_add ha hb
    have hvol : volume ((a + ·) '' B) = volume B := by
      simp [Set.image_add_left]
    exact hvol ▸ measure_mono hsub
  rcases eq_or_ne (volume B) 0 with hB0 | hB0
  · obtain ⟨b, hb⟩ := hBne
    rw [hB0, add_zero]
    have hsub : (· + b) '' A ⊆ A + B := by
      rintro _ ⟨a, ha, rfl⟩
      exact Set.add_mem_add ha hb
    have hvol : volume ((· + b) '' A) = volume A := by
      simp [Set.image_add_right]
    exact hvol ▸ measure_mono hsub
  refine ennreal_add_le_of_forall_lt hA0 hB0 fun r hr s hs => ?_
  obtain ⟨K₁, hK₁A, hK₁c, hK₁r⟩ := exists_compact_subset_gt hA hr
  obtain ⟨K₂, hK₂B, hK₂c, hK₂s⟩ := exists_compact_subset_gt hB hs
  have hK₁ne : K₁.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, measure_empty] at hK₁r
    exact not_lt_zero hK₁r
  have hK₂ne : K₂.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.1 h, measure_empty] at hK₂s
    exact not_lt_zero hK₂s
  calc r + s ≤ volume K₁ + volume K₂ := add_le_add hK₁r.le hK₂s.le
    _ ≤ volume (K₁ + K₂) := volume_add_le_volume_add_of_isCompact hK₁c hK₂c hK₁ne hK₂ne
    _ ≤ volume (A + B) := measure_mono (Set.add_subset_add hK₁A hK₂B)

end BrunnMinkowski

/-! ### Prékopa–Leindler inequality -/

section PrekopaLeindler

/-- Weighted one-dimensional Brunn–Minkowski: for `a, b > 0` and nonempty measurable
`A, B ⊆ ℝ`, `a * volume A + b * volume B ≤ volume (a • A + b • B)`. -/
private theorem ofReal_mul_volume_add_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ENNReal.ofReal a * volume A + ENNReal.ofReal b * volume B ≤
      volume ((a • A) + (b • B)) := by
  have hA' : MeasurableSet (a • A) := by
    rw [show a • A = (a⁻¹ * ·) ⁻¹' A by
      ext x
      simp only [Set.mem_smul_set, Set.mem_preimage, smul_eq_mul]
      exact ⟨fun ⟨y, hy, h⟩ => by rw [← h, inv_mul_cancel_left₀ ha.ne']; exact hy,
        fun hx => ⟨a⁻¹ * x, hx, mul_inv_cancel_left₀ ha.ne' x⟩⟩]
    exact hA.preimage (measurable_const_mul a⁻¹)
  have hB' : MeasurableSet (b • B) := by
    rw [show b • B = (b⁻¹ * ·) ⁻¹' B by
      ext x
      simp only [Set.mem_smul_set, Set.mem_preimage, smul_eq_mul]
      exact ⟨fun ⟨y, hy, h⟩ => by rw [← h, inv_mul_cancel_left₀ hb.ne']; exact hy,
        fun hx => ⟨b⁻¹ * x, hx, mul_inv_cancel_left₀ hb.ne' x⟩⟩]
    exact hB.preimage (measurable_const_mul b⁻¹)
  have hvolA : volume (a • A) = ENNReal.ofReal a * volume A := by
    simp [Measure.addHaar_smul_of_nonneg volume ha.le A]
  have hvolB : volume (b • B) = ENNReal.ofReal b * volume B := by
    simp [Measure.addHaar_smul_of_nonneg volume hb.le B]
  rw [← hvolA, ← hvolB]
  exact volume_add_le_volume_add_of_measurableSet hA' hB' hAne.smul_set hBne.smul_set

/-- **One-dimensional Prékopa–Leindler inequality** for bounded, nonnegative, measurable functions
with supremum `1` (the normalized core of the layer-cake proof). -/
private theorem prekopaLeindler_real_of_sSup_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) (hh0 : ∀ z, 0 ≤ h z)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ y, g y ≤ 1)
    (hfSup : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x, t ≤ f x) (hgSup : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ y, t ≤ g y)
    (hfg : ∀ x y, f x ^ a * g y ^ b ≤ h (a * x + b * y))
    (hh : Measurable h) :
    ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (f x)) +
      ENNReal.ofReal b * (∫⁻ y, ENNReal.ofReal (g y)) ≤
        ∫⁻ z, ENNReal.ofReal (h z) := by
  have hL (φ : ℝ → ℝ) (hφm : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
      ∫⁻ x, ENNReal.ofReal (φ x) = ∫⁻ t in Ioo (0 : ℝ) 1, volume {x | t ≤ φ x} := by
    rw [lintegral_eq_lintegral_meas_le volume (Eventually.of_forall hφ0) hφm.aemeasurable]
    have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) :=
      (Ioo_union_Ici_eq_Ioi zero_lt_one).symm
    have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici (1 : ℝ)) :=
      Set.disjoint_left.2 fun _ h1 h2 => not_lt_of_ge h2 h1.2
    rw [hsplit, lintegral_union measurableSet_Ici hdisj]
    have htail : ∫⁻ t in Ici (1 : ℝ), volume {x | t ≤ φ x} = 0 := by
      rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      calc ∫⁻ t in Ioi (1 : ℝ), volume {x | t ≤ φ x}
          = ∫⁻ _ in Ioi (1 : ℝ), (0 : ℝ≥0∞) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            have hempty : {x | t ≤ φ x} = ∅ := by
              ext x
              simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
              exact (hφ1 x).trans_lt ht
            rw [hempty, measure_empty]
        _ = 0 := lintegral_zero
    rw [htail, add_zero]
  have hmeas_ge : ∀ {φ : ℝ → ℝ}, Measurable φ → Measurable (fun t : ℝ => volume {x | t ≤ φ x}) :=
    fun {φ} _ => Antitone.measurable fun _ _ h => measure_mono fun _ hx => h.trans hx
  rw [hL f hf hf0 hf1, hL g hg hg0 hg1,
    lintegral_eq_lintegral_meas_le volume (Eventually.of_forall hh0) hh.aemeasurable]
  calc (ENNReal.ofReal a * ∫⁻ t in Ioo (0 : ℝ) 1, volume {x | t ≤ f x}) +
        ENNReal.ofReal b * ∫⁻ t in Ioo (0 : ℝ) 1, volume {y | t ≤ g y}
      = ∫⁻ t in Ioo (0 : ℝ) 1,
          (ENNReal.ofReal a * volume {x | t ≤ f x} + ENNReal.ofReal b * volume {y | t ≤ g y}) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_add_left]
        exact (hmeas_ge hf).const_mul _
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, volume {z | t ≤ h z} := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
        have hAt : MeasurableSet {x | t ≤ f x} := measurableSet_le measurable_const hf
        have hBt : MeasurableSet {y | t ≤ g y} := measurableSet_le measurable_const hg
        have hsub : (a • {x | t ≤ f x}) + (b • {y | t ≤ g y}) ⊆ {z | t ≤ h z} := by
          rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
          simp only [mem_ofPred_eq, smul_eq_mul] at hx hy ⊢
          calc t = t ^ a * t ^ b := by rw [← Real.rpow_add ht.1, hab, Real.rpow_one]
            _ ≤ f x ^ a * g y ^ b :=
                mul_le_mul (Real.rpow_le_rpow ht.1.le hx ha.le)
                  (Real.rpow_le_rpow ht.1.le hy hb.le)
                  (Real.rpow_nonneg ht.1.le b) (Real.rpow_nonneg (ht.1.le.trans hx) a)
            _ ≤ h (a * x + b * y) := hfg x y
        exact (ofReal_mul_volume_add_le ha hb hAt hBt (hfSup t ht) (hgSup t ht)).trans
          (measure_mono hsub)
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), volume {z | t ≤ h z} :=
        lintegral_mono_set Ioo_subset_Ioi_self

/-- **One-dimensional Prékopa–Leindler inequality**: for `a, b > 0` with `a + b = 1` and
measurable nonnegative `f, g, h : ℝ → ℝ` satisfying `f x ^ a * g y ^ b ≤ h (a * x + b * y)` for
all `x, y : ℝ`,
`(∫⁻ x, ofReal (f x)) ^ a * (∫⁻ y, ofReal (g y)) ^ b ≤ ∫⁻ z, ofReal (h z)`. -/
theorem prekopaLeindler_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) (hh0 : ∀ z, 0 ≤ h z)
    (hfg : ∀ x y, f x ^ a * g y ^ b ≤ h (a * x + b * y)) :
    (∫⁻ x, ENNReal.ofReal (f x)) ^ a * (∫⁻ y, ENNReal.ofReal (g y)) ^ b ≤
      ∫⁻ z, ENNReal.ofReal (h z) := by
  have hbdd : ∀ {f' g' : ℝ → ℝ} (_hf' : Measurable f') (_hg' : Measurable g')
      (_hf'0 : ∀ x, 0 ≤ f' x) (_hg'0 : ∀ y, 0 ≤ g' y)
      (_hf'b : BddAbove (range f')) (_hg'b : BddAbove (range g'))
      (_hfg' : ∀ x y, f' x ^ a * g' y ^ b ≤ h (a * x + b * y)),
      (∫⁻ x, ENNReal.ofReal (f' x)) ^ a * (∫⁻ y, ENNReal.ofReal (g' y)) ^ b ≤
        ∫⁻ z, ENNReal.ofReal (h z) := by
    intro f' g' hf' hg' hf'0 hg'0 hf'b hg'b hfg'
    set Mf := sSup (range f')
    set Mg := sSup (range g')
    have hMf0 : 0 ≤ Mf := le_csSup_of_le hf'b (mem_range_self 0) (hf'0 0)
    have hMg0 : 0 ≤ Mg := le_csSup_of_le hg'b (mem_range_self 0) (hg'0 0)
    rcases hMf0.eq_or_lt with hMf_eq | hMf_pos
    · have hf'z : ∀ x, f' x = 0 := fun x =>
        le_antisymm ((le_csSup hf'b (mem_range_self x)).trans hMf_eq.symm.le) (hf'0 x)
      simp [hf'z, ENNReal.zero_rpow_of_pos ha]
    rcases hMg0.eq_or_lt with hMg_eq | hMg_pos
    · have hg'z : ∀ y, g' y = 0 := fun y =>
        le_antisymm ((le_csSup hg'b (mem_range_self y)).trans hMg_eq.symm.le) (hg'0 y)
      simp [hg'z, ENNReal.zero_rpow_of_pos hb]
    set F := fun x => f' x / Mf
    set G := fun y => g' y / Mg
    set H := fun z => h z / (Mf ^ a * Mg ^ b)
    have hCpos : 0 < Mf ^ a * Mg ^ b := mul_pos (Real.rpow_pos_of_pos hMf_pos a)
      (Real.rpow_pos_of_pos hMg_pos b)
    have hlin : ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (F x)) +
        ENNReal.ofReal b * (∫⁻ y, ENNReal.ofReal (G y)) ≤ ∫⁻ z, ENNReal.ofReal (H z) := by
      refine prekopaLeindler_real_of_sSup_eq_one ha hb hab
        (hf'.div_const Mf) (hg'.div_const Mg)
        (fun x => div_nonneg (hf'0 x) hMf_pos.le) (fun y => div_nonneg (hg'0 y) hMg_pos.le)
        (fun z => div_nonneg (hh0 z) hCpos.le)
        (fun x => (div_le_one hMf_pos).2 (le_csSup hf'b (mem_range_self x)))
        (fun y => (div_le_one hMg_pos).2 (le_csSup hg'b (mem_range_self y)))
        (fun t ht => by
          have hlt : t * Mf < sSup (range f') := (mul_lt_iff_lt_one_left hMf_pos).2 ht.2
          obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty f') hlt
          exact ⟨x, (le_div_iff₀ hMf_pos).2 hx.le⟩)
        (fun t ht => by
          have hlt : t * Mg < sSup (range g') := (mul_lt_iff_lt_one_left hMg_pos).2 ht.2
          obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty g') hlt
          exact ⟨y, (le_div_iff₀ hMg_pos).2 hy.le⟩)
        (fun x y => by
          simp only [F, G, H]
          rw [Real.div_rpow (hf'0 x) hMf_pos.le, Real.div_rpow (hg'0 y) hMg_pos.le,
            div_mul_div_comm]
          exact div_le_div_of_nonneg_right (hfg' x y) hCpos.le)
        (hh.div_const _)
    have hgeom : (∫⁻ x, ENNReal.ofReal (F x)) ^ a * (∫⁻ y, ENNReal.ofReal (G y)) ^ b ≤
        ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (F x)) +
          ENNReal.ofReal b * (∫⁻ y, ENNReal.ofReal (G y)) := by
      let a' : ℝ≥0 := ⟨a, ha.le⟩
      let b' : ℝ≥0 := ⟨b, hb.le⟩
      have hab' : a' + b' = 1 := by
        apply NNReal.eq
        change a + b = 1
        exact hab
      have h := ENNReal.geom_mean_le_arith_mean2_weighted a' b'
        (∫⁻ x, ENNReal.ofReal (F x)) (∫⁻ y, ENNReal.ofReal (G y)) hab'
      rw [ENNReal.ofReal_eq_coe_nnreal ha.le, ENNReal.ofReal_eq_coe_nnreal hb.le]
      exact h
    have hFGH := hgeom.trans hlin
    have hIF : ∫⁻ x, ENNReal.ofReal (f' x) =
        ENNReal.ofReal Mf * ∫⁻ x, ENNReal.ofReal (F x) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1 with x
      rw [← ENNReal.ofReal_mul hMf_pos.le, mul_div_cancel₀ _ hMf_pos.ne']
    have hIG : ∫⁻ y, ENNReal.ofReal (g' y) =
        ENNReal.ofReal Mg * ∫⁻ y, ENNReal.ofReal (G y) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1 with y
      rw [← ENNReal.ofReal_mul hMg_pos.le, mul_div_cancel₀ _ hMg_pos.ne']
    have hIH : ∫⁻ z, ENNReal.ofReal (h z) =
        ENNReal.ofReal (Mf ^ a * Mg ^ b) * ∫⁻ z, ENNReal.ofReal (H z) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1 with z
      rw [← ENNReal.ofReal_mul hCpos.le, mul_div_cancel₀ _ hCpos.ne']
    rw [hIF, hIG, hIH, ENNReal.mul_rpow_of_nonneg _ _ ha.le,
      ENNReal.mul_rpow_of_nonneg _ _ hb.le,
      ENNReal.ofReal_mul (Real.rpow_pos_of_pos hMf_pos a).le,
      ← ENNReal.ofReal_rpow_of_pos hMf_pos, ← ENNReal.ofReal_rpow_of_pos hMg_pos]
    calc (ENNReal.ofReal Mf ^ a * (∫⁻ x, ENNReal.ofReal (F x)) ^ a) *
          (ENNReal.ofReal Mg ^ b * (∫⁻ y, ENNReal.ofReal (G y)) ^ b)
        = (ENNReal.ofReal Mf ^ a * ENNReal.ofReal Mg ^ b) *
            ((∫⁻ x, ENNReal.ofReal (F x)) ^ a * (∫⁻ y, ENNReal.ofReal (G y)) ^ b) := by ring
      _ ≤ (ENNReal.ofReal Mf ^ a * ENNReal.ofReal Mg ^ b) * ∫⁻ z, ENNReal.ofReal (H z) := by
          gcongr
  rcases eq_or_ne (∫⁻ x, ENNReal.ofReal (f x)) 0 with hfzero | hfne
  · rw [hfzero, ENNReal.zero_rpow_of_pos ha, zero_mul]; exact bot_le
  rcases eq_or_ne (∫⁻ y, ENNReal.ofReal (g y)) 0 with hgzero | hgne
  · rw [hgzero, ENNReal.zero_rpow_of_pos hb, mul_zero]; exact bot_le
  set fn : ℕ → ℝ → ℝ := fun n x => min (f x) (n : ℝ)
  set gn : ℕ → ℝ → ℝ := fun n y => min (g y) (n : ℝ)
  have hfn_lim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (fn n x)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f x))) := by
    have hmono : Monotone fun n x => ENNReal.ofReal (fn n x) := fun m n hmn x =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn))
    have hsup : (fun x => ⨆ n, ENNReal.ofReal (fn n x)) = fun x => ENNReal.ofReal (f x) := by
      funext x
      apply le_antisymm
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      · obtain ⟨n, hn⟩ := exists_nat_ge (f x)
        exact le_iSup_of_le n (by simp [fn, min_eq_left hn])
    rw [← hsup, lintegral_iSup (fun n => (hf.min measurable_const).ennreal_ofReal) hmono]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono (hmono hmn)
  have hgn_lim : Tendsto (fun n => ∫⁻ y, ENNReal.ofReal (gn n y)) atTop
      (𝓝 (∫⁻ y, ENNReal.ofReal (g y))) := by
    have hmono : Monotone fun n y => ENNReal.ofReal (gn n y) := fun m n hmn y =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hmn))
    have hsup : (fun y => ⨆ n, ENNReal.ofReal (gn n y)) = fun y => ENNReal.ofReal (g y) := by
      funext y
      apply le_antisymm
      · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
      · obtain ⟨n, hn⟩ := exists_nat_ge (g y)
        exact le_iSup_of_le n (by simp [gn, min_eq_left hn])
    rw [← hsup, lintegral_iSup (fun n => (hg.min measurable_const).ennreal_ofReal) hmono]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono (hmono hmn)
  have hfa_ne : (∫⁻ x, ENNReal.ofReal (f x)) ^ a ≠ 0 := by
    intro h0
    exact hfne ((ENNReal.rpow_eq_zero_iff.1 h0).resolve_right (by intro ⟨_, hlt⟩; linarith)).1
  have hgb_ne : (∫⁻ y, ENNReal.ofReal (g y)) ^ b ≠ 0 := by
    intro h0
    exact hgne ((ENNReal.rpow_eq_zero_iff.1 h0).resolve_right (by intro ⟨_, hlt⟩; linarith)).1
  have hprod_lim : Tendsto
      (fun n => (∫⁻ x, ENNReal.ofReal (fn n x)) ^ a * (∫⁻ y, ENNReal.ofReal (gn n y)) ^ b)
      atTop
      (𝓝 ((∫⁻ x, ENNReal.ofReal (f x)) ^ a * (∫⁻ y, ENNReal.ofReal (g y)) ^ b)) :=
    ENNReal.Tendsto.mul
      ((ENNReal.continuous_rpow_const (y := a)).continuousAt.tendsto.comp hfn_lim)
      (Or.inl hfa_ne)
      ((ENNReal.continuous_rpow_const (y := b)).continuousAt.tendsto.comp hgn_lim)
      (Or.inl hgb_ne)
  refine le_of_tendsto hprod_lim (Eventually.of_forall fun n => ?_)
  refine hbdd (hf.min measurable_const) (hg.min measurable_const)
    (fun x => le_min (hf0 x) (Nat.cast_nonneg n)) (fun y => le_min (hg0 y) (Nat.cast_nonneg n))
    ⟨(n : ℝ), by rintro _ ⟨x, rfl⟩; exact min_le_right _ _⟩
    ⟨(n : ℝ), by rintro _ ⟨y, rfl⟩; exact min_le_right _ _⟩
    (fun x y => ?_)
  have h1 := le_min (hf0 x) (Nat.cast_nonneg n)
  have h2 := le_min (hg0 y) (Nat.cast_nonneg n)
  exact (mul_le_mul (Real.rpow_le_rpow h1 (min_le_left _ _) ha.le)
    (Real.rpow_le_rpow h2 (min_le_left _ _) hb.le)
    (Real.rpow_nonneg h2 b) (Real.rpow_nonneg (hf0 x) a)).trans (hfg x y)

/-- **Multivariate Prékopa–Leindler inequality on `Fin m → ℝ`**: for `a, b > 0` with `a + b = 1`
and measurable nonnegative `f, g, h : (Fin m → ℝ) → ℝ` satisfying
`f x ^ a * g y ^ b ≤ h (a • x + b • y)` for all `x, y`,
`(∫⁻ x, ofReal (f x)) ^ a * (∫⁻ y, ofReal (g y)) ^ b ≤ ∫⁻ z, ofReal (h z)`. -/
theorem prekopaLeindler_fin : ∀ {m : ℕ} {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b) (_hab : a + b = 1)
    {f g h : (Fin m → ℝ) → ℝ} (_hf : Measurable f) (_hg : Measurable g) (_hh : Measurable h)
    (_hf0 : ∀ x, 0 ≤ f x) (_hg0 : ∀ y, 0 ≤ g y) (_hh0 : ∀ z, 0 ≤ h z)
    (_hfg : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)),
    (∫⁻ x, ENNReal.ofReal (f x)) ^ a * (∫⁻ y, ENNReal.ofReal (g y)) ^ b ≤
      ∫⁻ z, ENNReal.ofReal (h z)
  | 0, a, b, ha, hb, hab, f, g, h, _, _, _, hf0, hg0, hh0, hfg => by
    have hvol (φ : (Fin 0 → ℝ) → ℝ) :
        ∫⁻ x, ENNReal.ofReal (φ x) = ENNReal.ofReal (φ 0) := by
      have hdirac : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac 0 := by
        change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) = Measure.dirac 0
        exact Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) 0
      rw [hdirac, lintegral_dirac]
    rw [hvol f, hvol g, hvol h, ENNReal.ofReal_rpow_of_nonneg (hf0 0) ha.le,
      ENNReal.ofReal_rpow_of_nonneg (hg0 0) hb.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf0 0) a)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa only [smul_zero, add_zero] using hfg 0 0
  | m + 1, a, b, ha, hb, hab, f, g, h, hf, hg, hh, hf0, hg0, hh0, hfg => by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have he : MeasurePreserving e.symm (volume.prod (volume : Measure (Fin m → ℝ))) volume :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
    have hsplit (φ : (Fin (m + 1) → ℝ) → ℝ) (hφ : Measurable φ) :
        ∫⁻ x, ENNReal.ofReal (φ x) =
          ∫⁻ t : ℝ, ∫⁻ u : Fin m → ℝ, ENNReal.ofReal (φ (e.symm (t, u))) := by
      rw [← he.lintegral_comp_emb e.symm.measurableEmbedding]
      exact lintegral_prod _ (hφ.comp e.symm.measurable).ennreal_ofReal.aemeasurable
    rw [hsplit f hf, hsplit g hg, hsplit h hh]
    set F : ℝ → ℝ≥0∞ := fun t => ∫⁻ u : Fin m → ℝ, ENNReal.ofReal (f (e.symm (t, u)))
    set G : ℝ → ℝ≥0∞ := fun s => ∫⁻ v : Fin m → ℝ, ENNReal.ofReal (g (e.symm (s, v)))
    set H : ℝ → ℝ≥0∞ := fun r => ∫⁻ w : Fin m → ℝ, ENNReal.ofReal (h (e.symm (r, w)))
    have hFm : Measurable F := (hf.comp e.symm.measurable).ennreal_ofReal.lintegral_prod_right'
    have hGm : Measurable G := (hg.comp e.symm.measurable).ennreal_ofReal.lintegral_prod_right'
    have hHm : Measurable H := (hh.comp e.symm.measurable).ennreal_ofReal.lintegral_prod_right'
    have hslice : ∀ t s : ℝ, F t ^ a * G s ^ b ≤ H (a * t + b * s) := fun t s => by
      refine prekopaLeindler_fin (f := fun u => f (e.symm (t, u)))
        (g := fun v => g (e.symm (s, v))) (h := fun w => h (e.symm (a * t + b * s, w)))
        ha hb hab
        (hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        (hh.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        (fun u => hf0 _) (fun v => hg0 _) (fun w => hh0 _) (fun u v => ?_)
      have hlin :
          a • e.symm (t, u) + b • e.symm (s, v) = e.symm (a * t + b * s, a • u + b • v) := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [e]
        · simp [e]
      rw [← hlin]
      exact hfg _ _
    by_cases hHtop : ∫⁻ r, H r = ⊤
    · rw [hHtop]; exact le_top
    have hH_ae : ∀ᵐ r, H r ≠ ⊤ := (ae_lt_top hHm hHtop).mono fun _ h => h.ne
    rcases eq_or_ne (∫⁻ t, F t) 0 with hF0 | hFne
    · rw [hF0, ENNReal.zero_rpow_of_pos ha, zero_mul]; exact bot_le
    rcases eq_or_ne (∫⁻ s, G s) 0 with hG0 | hGne
    · rw [hG0, ENNReal.zero_rpow_of_pos hb, mul_zero]; exact bot_le
    set Fn : ℕ → ℝ → ℝ := fun n t => (min (F t) (n : ℝ≥0∞)).toReal
    set Gn : ℕ → ℝ → ℝ := fun n s => (min (G s) (n : ℝ≥0∞)).toReal
    have hFn_eq (n : ℕ) (t : ℝ) : ENNReal.ofReal (Fn n t) = min (F t) (n : ℝ≥0∞) :=
      ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
    have hGn_eq (n : ℕ) (s : ℝ) : ENNReal.ofReal (Gn n s) = min (G s) (n : ℝ≥0∞) :=
      ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne
    have hFn_lim : Tendsto (fun n => ∫⁻ t, ENNReal.ofReal (Fn n t)) atTop (𝓝 (∫⁻ t, F t)) := by
      simp_rw [hFn_eq]
      have hmono : Monotone fun (n : ℕ) (t : ℝ) => min (F t) (n : ℝ≥0∞) := fun k l hkl t =>
        min_le_min_left _ (by exact_mod_cast hkl)
      have hsup : (fun t => ⨆ n : ℕ, min (F t) (n : ℝ≥0∞)) = F := by
        funext t
        apply le_antisymm (iSup_le fun n => min_le_left _ _)
        rcases eq_or_ne (F t) ⊤ with htop | hfin
        · rw [htop, top_le_iff]
          simp only [min_eq_right le_top, ENNReal.iSup_natCast]
        · obtain ⟨n, hn⟩ := exists_nat_ge (F t).toReal
          refine le_iSup_of_le n ?_
          rw [min_eq_left]
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hn
      have hlim : ∫⁻ t, F t = ⨆ n : ℕ, ∫⁻ t, min (F t) (n : ℝ≥0∞) := by
        conv_lhs => rw [← hsup]
        exact lintegral_iSup (fun n => hFm.min measurable_const) hmono
      rw [hlim]
      exact tendsto_atTop_iSup fun k l hkl => lintegral_mono (hmono hkl)
    have hGn_lim : Tendsto (fun n => ∫⁻ s, ENNReal.ofReal (Gn n s)) atTop (𝓝 (∫⁻ s, G s)) := by
      simp_rw [hGn_eq]
      have hmono : Monotone fun (n : ℕ) (s : ℝ) => min (G s) (n : ℝ≥0∞) := fun k l hkl s =>
        min_le_min_left _ (by exact_mod_cast hkl)
      have hsup : (fun s => ⨆ n : ℕ, min (G s) (n : ℝ≥0∞)) = G := by
        funext s
        apply le_antisymm (iSup_le fun n => min_le_left _ _)
        rcases eq_or_ne (G s) ⊤ with htop | hfin
        · rw [htop, top_le_iff]
          simp only [min_eq_right le_top, ENNReal.iSup_natCast]
        · obtain ⟨n, hn⟩ := exists_nat_ge (G s).toReal
          refine le_iSup_of_le n ?_
          rw [min_eq_left]
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hn
      have hlim : ∫⁻ s, G s = ⨆ n : ℕ, ∫⁻ s, min (G s) (n : ℝ≥0∞) := by
        conv_lhs => rw [← hsup]
        exact lintegral_iSup (fun n => hGm.min measurable_const) hmono
      rw [hlim]
      exact tendsto_atTop_iSup fun k l hkl => lintegral_mono (hmono hkl)
    have hFa_ne : (∫⁻ t, F t) ^ a ≠ 0 := by
      intro h0
      exact hFne ((ENNReal.rpow_eq_zero_iff.1 h0).resolve_right (by intro ⟨_, hlt⟩; linarith)).1
    have hGb_ne : (∫⁻ s, G s) ^ b ≠ 0 := by
      intro h0
      exact hGne ((ENNReal.rpow_eq_zero_iff.1 h0).resolve_right (by intro ⟨_, hlt⟩; linarith)).1
    have hprod_lim : Tendsto
        (fun n => (∫⁻ t, ENNReal.ofReal (Fn n t)) ^ a * (∫⁻ s, ENNReal.ofReal (Gn n s)) ^ b)
        atTop (𝓝 ((∫⁻ t, F t) ^ a * (∫⁻ s, G s) ^ b)) :=
      ENNReal.Tendsto.mul
        ((ENNReal.continuous_rpow_const (y := a)).continuousAt.tendsto.comp hFn_lim)
        (Or.inl hFa_ne)
        ((ENNReal.continuous_rpow_const (y := b)).continuousAt.tendsto.comp hGn_lim)
        (Or.inl hGb_ne)
    refine le_of_tendsto hprod_lim (Eventually.of_forall fun n => ?_)
    set Hn : ℝ → ℝ := fun r => if H r = ⊤ then (n : ℝ) else (H r).toReal
    have hHn_ae : (fun r => ENNReal.ofReal (Hn r)) =ᵐ[volume] H := by
      filter_upwards [hH_ae] with r hr
      simp [Hn, hr, ENNReal.ofReal_toReal hr]
    rw [← lintegral_congr_ae hHn_ae]
    refine prekopaLeindler_real ha hb hab
      ((hFm.min measurable_const).ennreal_toReal) ((hGm.min measurable_const).ennreal_toReal)
      (Measurable.ite (hHm (measurableSet_singleton ⊤)) measurable_const hHm.ennreal_toReal)
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
      (fun r => by dsimp only [Hn]; split_ifs <;> positivity)
      (fun t s => ?_)
    dsimp only [Fn, Gn, Hn]
    split_ifs with hr
    · calc (min (F t) (n : ℝ≥0∞)).toReal ^ a * (min (G s) (n : ℝ≥0∞)).toReal ^ b
          ≤ (n : ℝ) ^ a * (n : ℝ) ^ b := by
            refine mul_le_mul
              (Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ ha.le)
              (Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ hb.le)
              (by positivity) (by positivity)
            · exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right _ _)).trans_eq
                (ENNReal.toReal_natCast n)
            · exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right _ _)).trans_eq
                (ENNReal.toReal_natCast n)
        _ ≤ (n : ℝ) :=
            (isLogConcave_const (E := Unit) (Nat.cast_nonneg n)).le (x := ()) (y := ())
              ha.le hb.le hab
    · have hle : (min (F t) (n : ℝ≥0∞)) ^ a * (min (G s) (n : ℝ≥0∞)) ^ b ≤ H (a * t + b * s) :=
        (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ha.le)
          (ENNReal.rpow_le_rpow (min_le_left _ _) hb.le)).trans (hslice t s)
      have h1 : (min (F t) (n : ℝ≥0∞)).toReal ^ a * (min (G s) (n : ℝ≥0∞)).toReal ^ b =
          ((min (F t) (n : ℝ≥0∞)) ^ a * (min (G s) (n : ℝ≥0∞)) ^ b).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_rpow]
      rw [h1]
      exact ENNReal.toReal_mono hr hle

/-- **Marginals of log-concave functions are log-concave**: if `F : ℝ × (Fin m → ℝ) → ℝ` is
measurable and log-concave, and every slice `y ↦ F (t, y)` is integrable, then the marginal
`t ↦ ∫ y, F (t, y)` is log-concave on `ℝ`. -/
theorem IsLogConcave.integral_snd {m : ℕ} {F : ℝ × (Fin m → ℝ) → ℝ} (hFm : Measurable F)
    (hF : IsLogConcave F) (hFint : ∀ t : ℝ, Integrable (fun y => F (t, y))) :
    IsLogConcave (fun t : ℝ => ∫ y, F (t, y)) := by
  refine ⟨fun t => integral_nonneg fun y => hF.nonneg (t, y), fun t₁ t₂ a b ha hb hab => ?_⟩
  rcases ha.eq_or_lt with rfl | hapos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hbpos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  have h1 := prekopaLeindler_fin (m := m) (f := fun y => F (t₁, y))
    (g := fun y => F (t₂, y)) (h := fun y => F (a * t₁ + b * t₂, y))
    hapos hbpos hab
    (hFm.comp (measurable_const.prodMk measurable_id))
    (hFm.comp (measurable_const.prodMk measurable_id))
    (hFm.comp (measurable_const.prodMk measurable_id))
    (fun y => hF.nonneg (t₁, y)) (fun y => hF.nonneg (t₂, y))
    (fun y => hF.nonneg (a * t₁ + b * t₂, y))
    (fun y₁ y₂ => by
      have hcomb : a • (t₁, y₁) + b • (t₂, y₂) = (a * t₁ + b * t₂, a • y₁ + b • y₂) := by
        ext <;> simp [smul_eq_mul]
      rw [← hcomb]
      exact hF.le ha hb hab)
  have heq (t : ℝ) :
      ∫⁻ y, ENNReal.ofReal (F (t, y)) = ENNReal.ofReal (∫ y, F (t, y)) :=
    (ofReal_integral_eq_lintegral_ofReal (hFint t) (Eventually.of_forall fun y => hF.nonneg _)).symm
  rw [heq t₁, heq t₂, heq (a * t₁ + b * t₂),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => hF.nonneg (t₁, y)) ha,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun y => hF.nonneg (t₂, y)) hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fun y => hF.nonneg (t₁, y)) a)] at h1
  simpa only [smul_eq_mul] using
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y => hF.nonneg _)).1 h1

end PrekopaLeindler

end ProbabilityTheory
