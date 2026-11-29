/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.CarberyWrightAnticoncentration.Hypercontractivity
public import CslibFrontier.Foundations.Probability.CarberyWrightAnticoncentration.PrekopaLeindler
public import CslibFrontier.Foundations.Probability.CarberyWrightAnticoncentration.Univariate
public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Multivariate Carbery–Wright anti-concentration for log-concave and Gaussian polynomials

This module establishes dimension-free small-ball anti-concentration inequalities of
Carbery–Wright type for multivariate real polynomials of total degree at most `d` under arbitrary
log-concave probability densities, finite products of one-dimensional log-concave measures, and
standard Gaussian measures:

* **Finite moments under log-concave densities**
  (`ProbabilityTheory.integrable_abs_eval_pow_mul_of_isLogConcaveDensity`,
  `ProbabilityTheory.memLp_eval_of_isLogConcaveDensity`): every one-dimensional coordinate marginal
  of a multivariate log-concave probability density is a one-dimensional log-concave density by the
  Prékopa–Leindler inequality, hence every multivariate polynomial has finite moments of every
  order.
* **Multivariate log-concave Carbery–Wright anti-concentration**
  (`ProbabilityTheory.measureReal_abs_eval_le_of_isLogConcaveDensity_mv`,
  `ProbabilityTheory.measureReal_abs_eval_sub_le_sqrt_variance_of_isLogConcaveDensity`,
  `ProbabilityTheory.measureReal_abs_eval_le_sqrt_variance_of_isLogConcaveDensity`): for any finite
  type `ι`, any log-concave probability density `φ` on `ι → ℝ` with associated measure
  `μ = volume.withDensity (ENNReal.ofReal ∘ φ)`, any polynomial `p` of total degree at most `d`
  (`1 ≤ d`), any `t : ℝ`, and any `ε ≥ 0`,
  `μ.real {x | |p(x) - t| ≤ ε * √(Var[p; μ])} ≤ carberyWrightConst * d * ε ^ (1 / d)`
  whenever `0 < Var[p; μ]`, and likewise with `√(∫ p ^ 2 ∂μ)` in place of `√(Var[p; μ])`.
* **Product log-concave and Gaussian specializations**
  (`ProbabilityTheory.measureReal_abs_eval_le_sqrt_variance_pi_of_isLogConcaveDensity`,
  `ProbabilityTheory.measureReal_abs_eval_le_pi_gaussianReal`,
  `ProbabilityTheory.measureReal_abs_eval_sub_le_sqrt_variance_pi_gaussianReal`,
  `ProbabilityTheory.measureReal_abs_eval_le_sqrt_variance_pi_gaussianReal`,
  `ProbabilityTheory.measureReal_abs_eval_le_sqrt_variance_stdGaussian`,
  `ProbabilityTheory.measureReal_abs_eval_le_rpow_pi_gaussianReal`): specializations to products of
  one-dimensional log-concave densities, independent standard Gaussian coordinates `γⁿ`,
  `stdGaussian (EuclideanSpace ℝ ι)`, and the `L^q`-normalized Gaussian form (`q ≥ 2`) obtained by
  combining Carbery–Wright with Gaussian hypercontractivity.
* **Concrete non-vacuity examples**: explicit instantiations for Gaussian linear forms, the
  centered quadratic `x₀ ^ 2 - 1` (with `Var = 2`), the multilinear degree-`d` monomial
  `∏ i : Fin d, xᵢ` (with `Var = 1`), and product exponential measures.

The multivariate inequality is proved by finite-step hyperplane bisection localization on
`EuclideanSpace ℝ (Fin n)`: assuming a counterexample, we smooth the indicator of `{|p| ≤ α}` and
truncate the density and domain to a compact ball `K₀`, then iteratively bisect `K_m` by rotating
hyperplanes through an enumeration of rational codimension-2 subspaces via the intermediate value
theorem while preserving strict positivity of both target functionals. The nested intersection
`K_∞ = ⋂ m, K_m` cannot contain three non-collinear points, so it lies on a line `x₀ + ℝ • e`; by
compactness, some finite stage `K_m` lies inside an arbitrarily thin cylindrical tube around that
line, reducing the inequality to the one-dimensional log-concave Carbery–Wright theorem via the
Prékopa–Leindler marginal theorem.

## Main definitions

* `ProbabilityTheory.levyConcentration`: the Lévy concentration function
  `Q(X, μ; r) = ⨆ t : ℝ, μ.real {ω | |X ω - t| ≤ r}` of a real random variable `X` under `μ`.

## Main results

* `ProbabilityTheory.levyConcentration_nonneg`, `ProbabilityTheory.levyConcentration_le_one`,
  `ProbabilityTheory.levyConcentration_mono`, `ProbabilityTheory.levyConcentration_add_const`,
  `ProbabilityTheory.levyConcentration_const_mul`: basic properties, shift invariance, and scale
  equivariance of the Lévy concentration function.
* `ProbabilityTheory.memLp_eval_of_isLogConcaveDensity`: multivariate polynomials lie in `L^q` for
  every finite `q ≠ ∞` under any log-concave probability density.
* `ProbabilityTheory.measureReal_abs_eval_le_of_isLogConcaveDensity_mv`: `L²`-normalized
  multivariate log-concave Carbery–Wright inequality.
* `ProbabilityTheory.measureReal_abs_eval_sub_le_sqrt_variance_of_isLogConcaveDensity`,
  `ProbabilityTheory.measureReal_abs_eval_le_sqrt_variance_of_isLogConcaveDensity`,
  `ProbabilityTheory.levyConcentration_eval_le_of_isLogConcaveDensity`: variance-normalized
  multivariate log-concave Carbery–Wright inequalities and Lévy concentration bound.
* `ProbabilityTheory.measureReal_abs_eval_le_sqrt_variance_pi_of_isLogConcaveDensity`,
  `ProbabilityTheory.levyConcentration_eval_le_pi_of_isLogConcaveDensity`: product log-concave
  Carbery–Wright inequalities.
* `ProbabilityTheory.measureReal_abs_eval_le_sqrt_variance_pi_gaussianReal`,
  `ProbabilityTheory.measureReal_abs_eval_le_sqrt_variance_stdGaussian`,
  `ProbabilityTheory.levyConcentration_eval_le_pi_gaussianReal`,
  `ProbabilityTheory.levyConcentration_eval_le_stdGaussian`: standard Gaussian Carbery–Wright
  inequalities and Lévy concentration bounds.
* `ProbabilityTheory.measureReal_abs_eval_le_rpow_pi_gaussianReal`: `L^q`-normalized Gaussian
  Carbery–Wright inequality (`q ≥ 2`).
-/

public section

open MeasureTheory Real Finset Filter Set
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Lévy concentration function -/

section LevyConcentration

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The **Lévy concentration function** of a real random variable `X` under a measure `μ` at
radius `r`:
`levyConcentration X μ r = ⨆ t : ℝ, μ.real {ω | |X ω - t| ≤ r}`.
It measures the supremum probability mass placed by `X` in any closed interval `[t - r, t + r]`
of half-width `r`. -/
@[expose] noncomputable def levyConcentration (X : Ω → ℝ) (μ : Measure Ω) (r : ℝ) : ℝ :=
  ⨆ t : ℝ, μ.real {ω | |X ω - t| ≤ r}

/-- The Lévy concentration function is nonnegative. -/
theorem levyConcentration_nonneg (X : Ω → ℝ) (μ : Measure Ω) (r : ℝ) :
    0 ≤ levyConcentration X μ r :=
  Real.iSup_nonneg fun _ => measureReal_nonneg

/-- Upper bound criterion for the Lévy concentration function. -/
theorem levyConcentration_le {X : Ω → ℝ} {μ : Measure Ω} {r c : ℝ}
    (h : ∀ t : ℝ, μ.real {ω | |X ω - t| ≤ r} ≤ c) :
    levyConcentration X μ r ≤ c :=
  ciSup_le h

/-- On a probability space, the Lévy concentration function is at most `1`. -/
theorem levyConcentration_le_one (X : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (r : ℝ) :
    levyConcentration X μ r ≤ 1 :=
  levyConcentration_le fun _ => measureReal_le_one

/-- Every small-ball probability `μ.real {ω | |X ω - t| ≤ r}` is bounded by `levyConcentration`. -/
theorem measureReal_abs_sub_le_levyConcentration (X : Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (t r : ℝ) :
    μ.real {ω | |X ω - t| ≤ r} ≤ levyConcentration X μ r :=
  le_ciSup (f := fun s : ℝ => μ.real {ω | |X ω - s| ≤ r})
    ⟨μ.real Set.univ, Set.forall_mem_range.2 fun _ => measureReal_mono (Set.subset_univ _)⟩ t

/-- The centered small-ball probability `μ.real {ω | |X ω| ≤ r}` is bounded by
`levyConcentration`. -/
theorem measureReal_abs_le_levyConcentration (X : Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (r : ℝ) :
    μ.real {ω | |X ω| ≤ r} ≤ levyConcentration X μ r := by
  simpa only [sub_zero] using measureReal_abs_sub_le_levyConcentration X μ 0 r

/-- The Lévy concentration function is monotone in the radius `r`. -/
theorem levyConcentration_mono (X : Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) :
    levyConcentration X μ r₁ ≤ levyConcentration X μ r₂ :=
  levyConcentration_le fun t =>
    (measureReal_mono fun _ h => le_trans h hr).trans
      (measureReal_abs_sub_le_levyConcentration X μ t r₂)

/-- The Lévy concentration function is invariant under additive shifts of the random variable. -/
theorem levyConcentration_add_const (X : Ω → ℝ) (μ : Measure Ω) (c r : ℝ) :
    levyConcentration (fun ω => X ω + c) μ r = levyConcentration X μ r := by
  unfold levyConcentration
  rw [← Equiv.iSup_comp (Equiv.addRight c)]
  refine iSup_congr fun t => ?_
  congr 1
  ext ω
  simp only [Equiv.coe_addRight, Set.mem_ofPred_eq, add_sub_add_right_eq_sub]

/-- The Lévy concentration function is equivariant under nonzero scaling of the random variable. -/
theorem levyConcentration_const_mul (X : Ω → ℝ) (μ : Measure Ω) {c : ℝ} (hc : c ≠ 0) (r : ℝ) :
    levyConcentration (fun ω => c * X ω) μ (|c| * r) = levyConcentration X μ r := by
  unfold levyConcentration
  rw [← Equiv.iSup_comp (Equiv.mulLeft₀ c hc)]
  refine iSup_congr fun t => ?_
  congr 1
  ext ω
  simp only [Equiv.mulLeft₀_apply, Set.mem_ofPred_eq, ← mul_sub, abs_mul]
  exact mul_le_mul_iff_right₀ (abs_pos.2 hc)

end LevyConcentration

/-! ### Finite polynomial moments under multivariate log-concave densities -/

section MultivariateMoments

/-- Evaluation of a multivariate polynomial on `ι → ℝ` is continuous. -/
private lemma continuous_mvPolynomial_eval {ι : Type*} [Finite ι] (p : MvPolynomial ι ℝ) :
    Continuous fun x : ι → ℝ => MvPolynomial.eval x p := by
  have := Fintype.ofFinite ι
  simp only [MvPolynomial.eval_eq']
  refine continuous_finsetSum _ fun m _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ => (continuous_apply i).pow _

/-- Elementary sum-of-powers inequality for nonnegative terms. -/
private lemma one_add_sum_pow_le_mv {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (N : ℕ) :
    (1 + ∑ i, a i) ^ N ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ N * (1 + ∑ i, a i ^ N) := by
  classical
  set S : Finset (Option ι) := Finset.univ
  let b : Option ι → ℝ := fun o => Option.elim o 1 a
  have hb : ∀ o, 0 ≤ b o := fun o => by cases o <;> simp [b, ha]
  have hsum : 1 + ∑ i, a i = ∑ o ∈ S, b o := by simp [S, b, Fintype.sum_option]
  have hsumN : 1 + ∑ i, a i ^ N = ∑ o ∈ S, b o ^ N := by simp [S, b, Fintype.sum_option]
  have hcard : S.card = Fintype.card ι + 1 := by simp [S, Fintype.card_option]
  rw [hsum, hsumN, ← hcard]
  obtain ⟨o₀, -, ho₀⟩ := Finset.exists_max_image S b ⟨none, Finset.mem_univ _⟩
  have hle : ∑ o ∈ S, b o ≤ (S.card : ℝ) * b o₀ := by
    calc ∑ o ∈ S, b o ≤ ∑ _o ∈ S, b o₀ := Finset.sum_le_sum fun o ho => ho₀ o ho
      _ = (S.card : ℝ) * b o₀ := by simp
  calc (∑ o ∈ S, b o) ^ N
      ≤ ((S.card : ℝ) * b o₀) ^ N :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun o _ => hb o) hle N
    _ = (S.card : ℝ) ^ N * b o₀ ^ N := mul_pow _ _ _
    _ ≤ (S.card : ℝ) ^ N * ∑ o ∈ S, b o ^ N :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun o _ => pow_nonneg (hb o) N) (Finset.mem_univ o₀))
          (by positivity)

/-- Every 1D coordinate marginal of a multivariate log-concave probability density on `ι → ℝ` has
finite absolute moments of every order. -/
theorem integrable_abs_coord_pow_mul_of_isLogConcaveDensity {ι : Type*} [Fintype ι]
    {φ : (ι → ℝ) → ℝ} (hφ : IsLogConcaveDensity φ) (i : ι) (k : ℕ) :
    Integrable (fun x : ι → ℝ => |x i| ^ k * φ x) := by
  classical
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  set m : ℕ := Fintype.card ι - 1
  have hm : Fintype.card ι = m + 1 := (Nat.sub_add_cancel hcard_pos).symm
  let e₀ : ι ≃ Fin (m + 1) := (Fintype.equivFin ι).trans (finCongr hm)
  let e : ι ≃ Fin (m + 1) := e₀.trans (Equiv.swap (e₀ i) 0)
  have hei : e i = 0 := by simp [e]
  let Ψ₁ : (ι → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => ℝ) e
  let Ψ₂ : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let Ψ : (ι → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) := Ψ₁.trans Ψ₂
  have hΨ₁_mp : MeasurePreserving Ψ₁ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ℝ) e
  have hΨ₂_mp : MeasurePreserving Ψ₂ volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hΨ_mp : MeasurePreserving Ψ volume (volume.prod volume) := hΨ₂_mp.comp hΨ₁_mp
  have hΨ_symm_mp : MeasurePreserving Ψ.symm (volume.prod volume) volume := hΨ_mp.symm
  have hΨ_symm_apply : ∀ (t : ℝ) (y : Fin m → ℝ) (j : ι),
      Ψ.symm (t, y) j = Fin.cons (α := fun _ => ℝ) t y (e j) := fun t y j => by
    change Ψ₁.symm (Ψ₂.symm (t, y)) j = Fin.cons (α := fun _ => ℝ) t y (e j)
    have h2 : Ψ₂.symm (t, y) = Fin.cons (α := fun _ => ℝ) t y := by
      funext k
      simp [Ψ₂]
    rw [h2]
    simp [Ψ₁, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hΨ_symm_coord : ∀ p : ℝ × (Fin m → ℝ), Ψ.symm p i = p.1 := fun ⟨t, y⟩ => by
    rw [hΨ_symm_apply t y i, hei, Fin.cons_zero]
  have hΨ_symm_linear : ∀ (p q : ℝ × (Fin m → ℝ)) (a b : ℝ),
      Ψ.symm (a • p + b • q) = a • Ψ.symm p + b • Ψ.symm q := fun ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ a b => by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show a • (t₁, y₁) + b • (t₂, y₂) = (a * t₁ + b * t₂, a • y₁ + b • y₂) from rfl,
      hΨ_symm_apply, hΨ_symm_apply, hΨ_symm_apply]
    refine Fin.cases ?_ ?_ (e j)
    · simp
    · intro r; simp
  set F : ℝ × (Fin m → ℝ) → ℝ := fun p => φ (Ψ.symm p)
  have hFm : Measurable F := hφ.measurable.comp Ψ.symm.measurable
  have hFlc : IsLogConcave F := ⟨fun p => hφ.logConcave.nonneg _, fun p q a b ha hb hab => by
    dsimp only [F]
    rw [hΨ_symm_linear p q a b]
    exact hφ.logConcave.le ha hb hab⟩
  have hF_int : Integrable F (volume.prod volume) :=
    hΨ_symm_mp.integrable_comp_of_integrable hφ.integrable
  have hF_one : ∫ p, F p ∂(volume.prod volume) = 1 := by
    have heq := hΨ_symm_mp.integral_comp' (g := φ)
    exact heq.trans hφ.integral_eq_one
  -- Every slice `y ↦ F (t, y)` has finite lintegral via Prékopa–Leindler.
  set H : ℝ → ℝ≥0∞ := fun t => ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (F (t, y))
  have hH_lint : ∫⁻ t, H t = 1 := by
    have hprod : ∫⁻ p : ℝ × (Fin m → ℝ), ENNReal.ofReal (F p) ∂(volume.prod volume) =
        ∫⁻ t, H t := lintegral_prod _ (hFm.ennreal_ofReal.aemeasurable)
    rw [← hprod, ← ofReal_integral_eq_lintegral_ofReal hF_int
      (ae_of_all _ fun p => hFlc.nonneg p), hF_one, ENNReal.ofReal_one]
  have hH_lt_top : ∀ t : ℝ, H t < ⊤ := by
    intro t₀
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hexists : ∃ t₁ : ℝ, t₁ ≠ t₀ ∧ H t₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hae0 : H =ᵐ[volume] 0 := by
        have hnull : (volume : Measure ℝ) {t₀} = 0 := Real.volume_singleton
        filter_upwards [compl_mem_ae_iff.2 hnull] with t ht
        exact hall t (Set.mem_compl_singleton_iff.1 ht)
      have h0 : ∫⁻ t, H t = 0 := by
        rw [lintegral_congr_ae hae0]
        simp only [Pi.zero_apply, lintegral_zero]
      rw [hH_lint] at h0
      exact one_ne_zero h0
    obtain ⟨t₁, ht₁_ne, ht₁_pos⟩ := hexists
    set u := min t₀ t₁
    set v := max t₀ t₁
    have huv : u < v := by
      rcases lt_or_gt_of_ne ht₁_ne with h | h
      · simp [u, v, min_eq_right h.le, max_eq_left h.le, h]
      · simp [u, v, min_eq_left h.le, max_eq_right h.le, h]
    have htop_on : ∀ t ∈ Set.Ioo u v, H t = ⊤ := by
      intro t ht
      set a : ℝ := (t₁ - t) / (t₁ - t₀)
      set b : ℝ := (t - t₀) / (t₁ - t₀)
      have hpos_ab : 0 < a ∧ 0 < b := by
        rcases lt_or_gt_of_ne ht₁_ne with hlt | hgt
        · have hu : u = t₁ := min_eq_right hlt.le
          have hv : v = t₀ := max_eq_left hlt.le
          rw [hu, hv] at ht
          exact ⟨div_pos_of_neg_of_neg (by linarith [ht.1]) (by linarith),
            div_pos_of_neg_of_neg (by linarith [ht.2]) (by linarith)⟩
        · have hu : u = t₀ := min_eq_left hgt.le
          have hv : v = t₁ := max_eq_right hgt.le
          rw [hu, hv] at ht
          exact ⟨div_pos (by linarith [ht.2]) (by linarith),
            div_pos (by linarith [ht.1]) (by linarith)⟩
      have hab : a + b = 1 := by
        dsimp only [a, b]
        have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.2 ht₁_ne
        field_simp [hne]
        ring
      have hcomb : a * t₀ + b * t₁ = t := by
        dsimp only [a, b]
        have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.2 ht₁_ne
        field_simp [hne]
        ring
      have hpl := prekopaLeindler_fin (m := m) (f := fun y => F (t₀, y))
        (g := fun y => F (t₁, y)) (h := fun y => F (t, y)) hpos_ab.1 hpos_ab.2 hab
        (hFm.comp (measurable_const.prodMk measurable_id))
        (hFm.comp (measurable_const.prodMk measurable_id))
        (hFm.comp (measurable_const.prodMk measurable_id))
        (fun y => hFlc.nonneg _) (fun y => hFlc.nonneg _) (fun y => hFlc.nonneg _)
        (fun y₁ y₂ => by
          have hpt : a • (t₀, y₁) + b • (t₁, y₂) = (t, a • y₁ + b • y₂) := by
            ext <;> simp [smul_eq_mul, hcomb]
          rw [← hpt]
          exact hFlc.le hpos_ab.1.le hpos_ab.2.le hab)
      have ha_top : H t₀ ^ a = ⊤ := by rw [htop, ENNReal.top_rpow_of_pos hpos_ab.1]
      have hb_ne0 : H t₁ ^ b ≠ 0 := by
        intro h0
        have := (ENNReal.rpow_eq_zero_iff).1 h0
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ht₁_pos h1
        · linarith [hpos_ab.2]
      have hmul_top : H t₀ ^ a * H t₁ ^ b = ⊤ := by
        rw [ha_top, ENNReal.top_mul hb_ne0]
      exact top_unique (hmul_top ▸ hpl)
    have hge : ⊤ ≤ ∫⁻ t, H t := by
      have hvol_pos : (volume : Measure ℝ) (Set.Ioo u v) ≠ 0 := by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.2 (sub_pos.2 huv)).ne'
      calc (⊤ : ℝ≥0∞) = ⊤ * volume (Set.Ioo u v) := (ENNReal.top_mul hvol_pos).symm
        _ = ∫⁻ _ in Set.Ioo u v, (⊤ : ℝ≥0∞) := by rw [setLIntegral_const]
        _ = ∫⁻ t in Set.Ioo u v, H t :=
            setLIntegral_congr_fun measurableSet_Ioo fun t ht => (htop_on t ht).symm
        _ ≤ ∫⁻ t, H t := setLIntegral_le_lintegral _ _
    rw [hH_lint] at hge
    exact absurd hge (by simp)
  have hslice_int : ∀ t : ℝ, Integrable (fun y : Fin m → ℝ => F (t, y)) := fun t => by
    refine ⟨(hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_eq_of_lt ?_ (hH_lt_top t)
    refine lintegral_congr fun y => ?_
    exact Real.eNorm_eq_ofReal (hFlc.nonneg _)
  set w : ℝ → ℝ := fun t => ∫ y : Fin m → ℝ, F (t, y)
  have hw_meas : Measurable w := hFm.stronglyMeasurable.integral_prod_right'.measurable
  have hw_lc : IsLogConcave w := hFlc.integral_snd hFm hslice_int
  have hw_one : ∫ t, w t = 1 := by
    rw [← integral_prod F hF_int]
    exact hF_one
  have hw : IsLogConcaveDensity w := ⟨hw_meas, hw_lc, hw_one⟩
  have hwk_int : Integrable (fun t : ℝ => |t| ^ k * w t) :=
    integrable_abs_pow_mul_of_isLogConcaveDensity hw k
  -- Lift integrability back to `ℝ × (Fin m → ℝ)` via Tonelli, then pull back along `Ψ`.
  have hprod_int :
      Integrable (fun p : ℝ × (Fin m → ℝ) => |p.1| ^ k * F p) (volume.prod volume) := by
    refine ⟨((continuous_abs.pow k).comp continuous_fst).measurable.mul hFm
        |>.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ p : ℝ × (Fin m → ℝ), ‖|p.1| ^ k * F p‖ₑ ∂(volume.prod volume) =
        ∫⁻ t : ℝ, ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (|t| ^ k * F (t, y)) := by
      rw [← lintegral_prod (fun p : ℝ × (Fin m → ℝ) => ENNReal.ofReal (|p.1| ^ k * F p))
        ((((continuous_abs.pow k).comp continuous_fst).measurable.mul hFm).ennreal_ofReal
          |>.aemeasurable)]
      refine lintegral_congr fun p => ?_
      exact Real.eNorm_eq_ofReal (mul_nonneg (pow_nonneg (abs_nonneg _) _) (hFlc.nonneg _))
    rw [h1]
    have h2 : ∀ t : ℝ, ∫⁻ y : Fin m → ℝ, ENNReal.ofReal (|t| ^ k * F (t, y)) =
        ENNReal.ofReal (|t| ^ k * w t) := fun t => by
      have heq : (fun y : Fin m → ℝ => ENNReal.ofReal (|t| ^ k * F (t, y))) =
          fun y => ENNReal.ofReal (|t| ^ k) * ENNReal.ofReal (F (t, y)) := by
        funext y
        exact ENNReal.ofReal_mul (pow_nonneg (abs_nonneg t) k)
      rw [heq, lintegral_const_mul _
          (show Measurable fun y : Fin m → ℝ => ENNReal.ofReal (F (t, y)) from
            (hFm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal),
        ← ofReal_integral_eq_lintegral_ofReal (hslice_int t)
          (ae_of_all _ fun y => hFlc.nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg t) k)]
    simp_rw [h2]
    rw [← ofReal_integral_eq_lintegral_ofReal hwk_int
      (ae_of_all _ fun t => mul_nonneg (pow_nonneg (abs_nonneg t) k) (hw.logConcave.nonneg t))]
    exact ENNReal.ofReal_lt_top
  have hcomp := hΨ_mp.integrable_comp_of_integrable hprod_int
  refine hcomp.congr (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_apply, F]
  have hx_eq : Ψ.symm (Ψ x) = x := Ψ.symm_apply_apply x
  have h1_eq : (Ψ x).1 = x i := by
    have := hΨ_symm_coord (Ψ x)
    rw [hx_eq] at this
    exact this.symm
  rw [hx_eq, h1_eq]

/-- Every multivariate polynomial has finite absolute moments of every natural order against any
log-concave probability density on `ι → ℝ`. -/
theorem integrable_abs_eval_pow_mul_of_isLogConcaveDensity {ι : Type*} [Fintype ι]
    {φ : (ι → ℝ) → ℝ} (hφ : IsLogConcaveDensity φ) (p : MvPolynomial ι ℝ) (k : ℕ) :
    Integrable (fun x : ι → ℝ => |MvPolynomial.eval x p| ^ k * φ x) := by
  set d := p.totalDegree
  set C_p : ℝ := ∑ m ∈ p.support, |p.coeff m|
  have hC0 : 0 ≤ C_p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set N : ℕ := k * d
  set A : ℝ := C_p ^ k * ((Fintype.card ι + 1 : ℕ) : ℝ) ^ N
  have hdom : Integrable (fun x : ι → ℝ => A * (1 + ∑ i : ι, |x i| ^ N) * φ x) := by
    have hsum : Integrable (fun x : ι → ℝ => ∑ i : ι, |x i| ^ N * φ x) :=
      integrable_finsetSum _ fun i _ => integrable_abs_coord_pow_mul_of_isLogConcaveDensity hφ i N
    have h1 : Integrable (fun x : ι → ℝ => (1 + ∑ i : ι, |x i| ^ N) * φ x) := by
      refine (hφ.integrable.add hsum).congr (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]
      rw [add_mul, one_mul, Finset.sum_mul]
    exact (h1.const_mul A).congr (ae_of_all _ fun x => by dsimp only; ring)
  have hmeas : AEStronglyMeasurable (fun x : ι → ℝ => |MvPolynomial.eval x p| ^ k * φ x) :=
    (((continuous_mvPolynomial_eval p).abs.pow k).measurable.mul hφ.measurable).aestronglyMeasurable
  refine hdom.mono' hmeas (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _)
    (hφ.logConcave.nonneg x))]
  refine mul_le_mul_of_nonneg_right ?_ (hφ.logConcave.nonneg x)
  set S : ℝ := 1 + ∑ i : ι, |x i|
  have hS1 : 1 ≤ S := by
    have : 0 ≤ ∑ i : ι, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg (x i)
    linarith
  have hxi : ∀ i : ι, |x i| ≤ S := fun i => by
    have : |x i| ≤ ∑ j : ι, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    linarith
  have heval : |MvPolynomial.eval x p| ≤ C_p * S ^ d := by
    rw [MvPolynomial.eval_eq']
    calc |∑ m ∈ p.support, p.coeff m * ∏ i, x i ^ m i|
        ≤ ∑ m ∈ p.support, |p.coeff m * ∏ i, x i ^ m i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ p.support, |p.coeff m| * S ^ d := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ∏ i, |x i ^ m i|
              ≤ ∏ i, S ^ m i := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
                rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hxi i) _
            _ = S ^ (∑ i, m i) := by rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ S ^ d := by
                refine pow_le_pow_right₀ hS1 ?_
                have hdeg : m.sum (fun _ r => r) ≤ d := MvPolynomial.le_totalDegree hm
                rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
      _ = C_p * S ^ d := by rw [← Finset.sum_mul]
  have hS_pow : S ^ N ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ N * (1 + ∑ i : ι, |x i| ^ N) :=
    one_add_sum_pow_le_mv (fun i => abs_nonneg (x i)) N
  calc |MvPolynomial.eval x p| ^ k
      ≤ (C_p * S ^ d) ^ k := pow_le_pow_left₀ (abs_nonneg _) heval k
    _ = C_p ^ k * S ^ N := by rw [mul_pow, ← pow_mul, mul_comm d k]
    _ ≤ C_p ^ k * (((Fintype.card ι + 1 : ℕ) : ℝ) ^ N * (1 + ∑ i : ι, |x i| ^ N)) :=
        mul_le_mul_of_nonneg_left hS_pow (by positivity)
    _ = A * (1 + ∑ i : ι, |x i| ^ N) := by dsimp only [A]; ring

/-- Every multivariate polynomial lies in `L^q` for every finite `q ≠ ∞` under any log-concave
probability measure on `ι → ℝ`. -/
theorem memLp_eval_of_isLogConcaveDensity {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ}
    (hφ : IsLogConcaveDensity φ) (p : MvPolynomial ι ℝ) {q : ℝ≥0∞} (hq : q ≠ ∞) :
    MemLp (fun x : ι → ℝ => MvPolynomial.eval x p) q
      (volume.withDensity fun x => ENNReal.ofReal (φ x)) := by
  set μ : Measure (ι → ℝ) := volume.withDensity fun x => ENNReal.ofReal (φ x)
  have := hφ.isProbabilityMeasure
  set k : ℕ := Nat.ceil q.toReal + 1
  have hk_ge : q ≤ (k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hq]
    have h1 : q.toReal ≤ (k : ℕ) := by
      have : q.toReal ≤ (Nat.ceil q.toReal : ℝ) := Nat.le_ceil _
      push_cast [k]; linarith
    exact (ENNReal.ofReal_le_ofReal h1).trans_eq (by simp)
  have hmemk : MemLp (fun x : ι → ℝ => MvPolynomial.eval x p) (k : ℝ≥0∞) μ := by
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by
      have : 0 < k := by omega
      exact_mod_cast this.ne'
    have hktop : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
    have hmeas : AEStronglyMeasurable (fun x : ι → ℝ => MvPolynomial.eval x p) μ :=
      (continuous_mvPolynomial_eval p).aestronglyMeasurable
    rw [memLp_iff, eLpNorm_eq_eLpNorm' hk0 hktop hmeas, eLpNorm']
    have htoReal : ((k : ℝ≥0∞)).toReal = (k : ℝ) := by simp
    rw [htoReal]
    have hlint : ∫⁻ x, ‖MvPolynomial.eval x p‖ₑ ^ (k : ℝ) ∂μ < ∞ := by
      have h1 : ∫⁻ x, ‖MvPolynomial.eval x p‖ₑ ^ (k : ℝ) ∂μ =
          ∫⁻ x, ENNReal.ofReal (|MvPolynomial.eval x p| ^ k * φ x) := by
        have hmeas_en : Measurable fun x : ι → ℝ => ‖MvPolynomial.eval x p‖ₑ ^ (k : ℝ) := by
          have heq : (fun x : ι → ℝ => ‖MvPolynomial.eval x p‖ₑ ^ (k : ℝ)) =
              fun x => ENNReal.ofReal |MvPolynomial.eval x p| ^ (k : ℝ) :=
            funext fun x => by rw [Real.eNorm_eq_ofReal_abs]
          rw [heq]
          exact ((continuous_mvPolynomial_eval p).abs.measurable.ennreal_ofReal).pow_const _
        rw [lintegral_withDensity_eq_lintegral_mul _ hφ.measurable.ennreal_ofReal hmeas_en]
        refine lintegral_congr fun x => ?_
        dsimp only [Pi.mul_apply]
        rw [Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (Nat.cast_nonneg k), Real.rpow_natCast,
          ← ENNReal.ofReal_mul (hφ.logConcave.nonneg x), mul_comm]
      rw [h1, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_abs_eval_pow_mul_of_isLogConcaveDensity hφ p k)
        (ae_of_all _ fun x => mul_nonneg (pow_nonneg (abs_nonneg _) _) (hφ.logConcave.nonneg x))]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint.ne
  exact hmemk.mono_exponent hk_ge

end MultivariateMoments

/-! ### Finite-step hyperplane bisection localization on `EuclideanSpace ℝ (Fin n)` -/

section HyperplaneLocalization

/-- Every affine hyperplane in `EuclideanSpace ℝ (Fin n)` has Lebesgue measure zero. -/
private lemma volume_affine_hyperplane_eq_zero {n : ℕ} (p₀ w : EuclideanSpace ℝ (Fin n))
    (hw : w ≠ 0) :
    volume {x : EuclideanSpace ℝ (Fin n) | ⟪x - p₀, w⟫ = 0} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (innerSL ℝ w).ker
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hw_mem : w ∈ S := htop ▸ Submodule.mem_top
    have h0 : ⟪w, w⟫ = 0 := hw_mem
    exact hw (inner_self_eq_zero.1 h0)
  have hS_vol : volume (S : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    Measure.addHaar_submodule volume S hS_ne_top
  have hset : {x : EuclideanSpace ℝ (Fin n) | ⟪x - p₀, w⟫ = 0} =
      (fun x => x + (-p₀)) ⁻¹' (S : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp [S, SetLike.mem_coe, real_inner_comm, sub_eq_add_neg]
  rw [hset, measure_preimage_add_right, hS_vol]

/-- Rotating hyperplane bisection step: given a compact convex set `K` with strictly positive
integrals of `g` and `h`, and a plane spanned by `u, v` (with `cos θ • u + sin θ • v ≠ 0` for all
`θ`), there exists a closed halfspace passing through `p₀` with nonzero normal in `span{u, v}`
whose intersection with `K` preserves strict positivity of both integrals. -/
private lemma exists_bisecting_halfspace {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IntegrableOn g K) (hh : IntegrableOn h K)
    (hg_pos : 0 < ∫ x in K, g x) (hh_pos : 0 < ∫ x in K, h x)
    (p₀ u v : EuclideanSpace ℝ (Fin n))
    (huv : ∀ θ : ℝ, Real.cos θ • u + Real.sin θ • v ≠ 0) :
    ∃ (c₁ c₂ : ℝ), c₁ ^ 2 + c₂ ^ 2 = 1 ∧
      let K' := K ∩ {x | 0 ≤ ⟪x - p₀, c₁ • u + c₂ • v⟫}
      IsCompact K' ∧ Convex ℝ K' ∧ K' ⊆ K ∧
        0 < ∫ x in K', g x ∧ 0 < ∫ x in K', h x := by
  set w : ℝ → EuclideanSpace ℝ (Fin n) := fun θ => Real.cos θ • u + Real.sin θ • v
  set Hpos : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun θ => {x | 0 ≤ ⟪x - p₀, w θ⟫}
  set G : ℝ → ℝ := fun θ => ∫ x in K ∩ Hpos θ, g x
  set H : ℝ → ℝ := fun θ => ∫ x in K ∩ Hpos θ, h x
  have hw_cont : Continuous w :=
    (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
  have hHpos_closed : ∀ θ : ℝ, IsClosed (Hpos θ) := fun θ =>
    isClosed_le continuous_const
      ((continuous_id.sub continuous_const).inner continuous_const)
  have hHpos_conv : ∀ θ : ℝ, Convex ℝ (Hpos θ) := fun θ x hx y hy a b ha hb hab => by
    simp only [Hpos, Set.mem_ofPred_eq] at hx hy ⊢
    have hlin : (a • x + b • y) - p₀ = a • (x - p₀) + b • (y - p₀) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hlin, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  -- Continuity of `θ ↦ ∫ x in K ∩ Hpos θ, f x` for any `f` integrable on `K`.
  have hcont_int : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ}, IntegrableOn f K →
      Continuous fun θ : ℝ => ∫ x in K ∩ Hpos θ, f x := by
    intro f hf
    rw [continuous_iff_continuousAt]
    intro θ₀
    have hind_eq : ∀ θ : ℝ, ∫ x in K ∩ Hpos θ, f x =
        ∫ x, (K ∩ Hpos θ).indicator f x := fun θ =>
      (integral_indicator (hKc.measurableSet.inter (hHpos_closed θ).measurableSet)).symm
    simp_rw [hind_eq]
    have hdom : Integrable (fun x => ‖K.indicator f x‖) :=
      (integrable_indicator_iff hKc.measurableSet).2 hf |>.norm
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖K.indicator f x‖)
      (Eventually.of_forall fun θ =>
        ((hf.mono_set Set.inter_subset_left).integrable_indicator
          (hKc.measurableSet.inter (hHpos_closed θ).measurableSet)).aestronglyMeasurable)
      (Eventually.of_forall fun θ => ae_of_all _ fun x => ?_) hdom ?_
    · by_cases hx : x ∈ K ∩ Hpos θ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
    · have hnull := volume_affine_hyperplane_eq_zero p₀ (w θ₀) (huv θ₀)
      filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
      have hne : ⟪x - p₀, w θ₀⟫ ≠ 0 := hx
      have hcont_x : Continuous fun θ : ℝ => ⟪x - p₀, w θ⟫ :=
        continuous_const.inner hw_cont
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ θ in 𝓝 θ₀, ⟪x - p₀, w θ⟫ < 0 :=
          hcont_x.continuousAt.eventually (Iio_mem_nhds hlt)
        refine tendsto_const_nhds.congr' (hev.mono fun θ hθ => ?_)
        dsimp only
        have h1 : x ∉ K ∩ Hpos θ₀ := fun h => not_lt_of_ge h.2 hlt
        have h2 : x ∉ K ∩ Hpos θ := fun h => not_lt_of_ge h.2 hθ
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      · have hev : ∀ᶠ θ in 𝓝 θ₀, 0 < ⟪x - p₀, w θ⟫ :=
          hcont_x.continuousAt.eventually (Ioi_mem_nhds hgt)
        refine tendsto_const_nhds.congr' (hev.mono fun θ hθ => ?_)
        dsimp only
        by_cases hxK : x ∈ K
        · have h1 : x ∈ K ∩ Hpos θ₀ := ⟨hxK, hgt.le⟩
          have h2 : x ∈ K ∩ Hpos θ := ⟨hxK, hθ.le⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : x ∉ K ∩ Hpos θ₀ := fun h => hxK h.1
          have h2 : x ∉ K ∩ Hpos θ := fun h => hxK h.1
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  -- Complement sum: `∫_{K ∩ Hpos θ} f + ∫_{K ∩ Hpos (θ + π)} f = ∫_K f`.
  have hsum_pi : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f K) (θ : ℝ),
      (∫ x in K ∩ Hpos θ, f x) + (∫ x in K ∩ Hpos (θ + π), f x) = ∫ x in K, f x := by
    intro f hf θ
    have hw_pi : w (θ + π) = -w θ := by
      simp only [w, Real.cos_add_pi, Real.sin_add_pi, neg_smul]
      abel
    have hdisj : (K ∩ Hpos θ) ∩ (K ∩ Hpos (θ + π)) ⊆ {x | ⟪x - p₀, w θ⟫ = 0} := by
      intro x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
      simp only [Hpos, Set.mem_ofPred_eq, hw_pi, inner_neg_right, Left.nonneg_neg_iff] at h1 h2
      exact le_antisymm h2 h1
    have hnull : volume ((K ∩ Hpos θ) ∩ (K ∩ Hpos (θ + π))) = 0 :=
      measure_mono_null hdisj (volume_affine_hyperplane_eq_zero p₀ (w θ) (huv θ))
    have hunion : (K ∩ Hpos θ) ∪ (K ∩ Hpos (θ + π)) = K := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Hpos, Set.mem_ofPred_eq, hw_pi,
        inner_neg_right, Left.nonneg_neg_iff]
      exact ⟨fun h => h.elim And.left And.left, fun hxK =>
        (le_total 0 ⟪x - p₀, w θ⟫).elim (fun h => Or.inl ⟨hxK, h⟩) (fun h => Or.inr ⟨hxK, h⟩)⟩
    have hm1 : MeasurableSet (K ∩ Hpos θ) := hKc.measurableSet.inter (hHpos_closed θ).measurableSet
    have hm2 : MeasurableSet (K ∩ Hpos (θ + π)) :=
      hKc.measurableSet.inter (hHpos_closed (θ + π)).measurableSet
    rw [← integral_indicator hm1, ← integral_indicator hm2, ← integral_indicator hKc.measurableSet,
      ← integral_add ((hf.mono_set Set.inter_subset_left).integrable_indicator hm1)
        ((hf.mono_set Set.inter_subset_left).integrable_indicator hm2)]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      by_cases hx1 : x ∈ K ∩ Hpos θ
      · have hx2 : x ∉ K ∩ Hpos (θ + π) := fun h2 => hx ⟨hx1, h2⟩
        rw [Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2, add_zero]
      · have hx2 : x ∈ K ∩ Hpos (θ + π) := by
          have hmem : x ∈ (K ∩ Hpos θ) ∪ (K ∩ Hpos (θ + π)) := hunion.symm ▸ hxK
          exact hmem.resolve_left hx1
        rw [Set.indicator_of_notMem hx1, Set.indicator_of_mem hx2, zero_add]
    · have h1 : x ∉ K ∩ Hpos θ := fun h => hxK h.1
      have h2 : x ∉ K ∩ Hpos (θ + π) := fun h => hxK h.1
      rw [Set.indicator_of_notMem hxK, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        add_zero]
  set I_g := ∫ x in K, g x
  set I_h := ∫ x in K, h x
  set Φ : ℝ → ℝ := fun θ => G θ * I_h - H θ * I_g
  have hΦ_cont : Continuous Φ :=
    ((hcont_int hg).mul continuous_const).sub ((hcont_int hh).mul continuous_const)
  have hΦ_pi : Φ π = -Φ 0 := by
    have hG0 := hsum_pi hg 0
    have hH0 := hsum_pi hh 0
    rw [zero_add] at hG0 hH0
    dsimp only [Φ, G, H, I_g, I_h]
    nlinarith
  have hexists_θ : ∃ θ ∈ Set.Icc (0 : ℝ) π, Φ θ = 0 := by
    rcases le_total (Φ 0) 0 with hle | hge
    · exact intermediate_value_Icc Real.pi_pos.le hΦ_cont.continuousOn ⟨hle, by linarith⟩
    · exact intermediate_value_Icc' Real.pi_pos.le hΦ_cont.continuousOn ⟨by linarith, hge⟩
  obtain ⟨θ, -, hΦθ⟩ := hexists_θ
  have hbal : G θ * I_h = H θ * I_g := sub_eq_zero.1 hΦθ
  by_cases hGpos : 0 < G θ
  · have hHpos : 0 < H θ := by nlinarith
    refine ⟨Real.cos θ, Real.sin θ, Real.cos_sq_add_sin_sq θ,
      hKc.inter_right (hHpos_closed θ), hKconv.inter (hHpos_conv θ), Set.inter_subset_left,
      hGpos, hHpos⟩
  · push Not at hGpos
    have hGpi : 0 < G (θ + π) := by linarith [hsum_pi hg θ]
    have hHle : H θ ≤ 0 := by nlinarith
    have hHpi : 0 < H (θ + π) := by linarith [hsum_pi hh θ]
    refine ⟨Real.cos (θ + π), Real.sin (θ + π), Real.cos_sq_add_sin_sq (θ + π),
      hKc.inter_right (hHpos_closed (θ + π)), hKconv.inter (hHpos_conv (θ + π)),
      Set.inter_subset_left, hGpi, hHpi⟩

/-- 2D determinant helper for collinearity via barycentric coordinates. -/
private def det2 (X Y : ℝ × ℝ) : ℝ := X.1 * Y.2 - X.2 * Y.1

/-- Rational vectors are dense in `EuclideanSpace ℝ (Fin n)`. -/
private lemma denseRange_toLp_rat (n : ℕ) :
    DenseRange (fun q : Fin n → ℚ => WithLp.toLp 2 (fun i : Fin n => (q i : ℝ))) := by
  have h1 : DenseRange (fun q : Fin n → ℚ => (fun i : Fin n => (q i : ℝ))) := by
    rw [denseRange_iff_closure_range]
    have hrange : Set.range (fun q : Fin n → ℚ => (fun i : Fin n => (q i : ℝ))) =
        Set.univ.pi (fun _ : Fin n => Set.range ((↑) : ℚ → ℝ)) := by
      ext x
      simp only [Set.mem_range, Set.mem_univ_pi]
      exact ⟨fun ⟨q, hq⟩ i => ⟨q i, congrFun hq i⟩,
        fun h => ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩⟩
    rw [hrange, closure_pi_set]
    simp [Rat.denseRange_cast.closure_range]
  exact ((WithLp.toLp_surjective 2).denseRange).comp h1 (PiLp.continuous_toLp 2 _)

/-- Finite-step hyperplane bisection localization: given a compact convex set `K₀` with strictly
positive integrals of `g` and `h` on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), and any `δ > 0`, there
exist a point `x₀`, a unit vector `e`, and a compact convex subset `K ⊆ K₀` contained in the open
`δ`-cylinder around `x₀ + ℝ • e` that preserves strict positivity of both integrals. -/
private lemma exists_thin_tube_subset {n : ℕ} (hn : 1 ≤ n)
    {K₀ : Set (EuclideanSpace ℝ (Fin n))} (hK₀c : IsCompact K₀) (hK₀conv : Convex ℝ K₀)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IntegrableOn g K₀) (hh : IntegrableOn h K₀)
    (hg_pos : 0 < ∫ x in K₀, g x) (hh_pos : 0 < ∫ x in K₀, h x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x₀ e : EuclideanSpace ℝ (Fin n)) (K : Set (EuclideanSpace ℝ (Fin n))),
      ‖e‖ = 1 ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ K₀ ∧
        (∀ x ∈ K, ‖(x - x₀) - ⟪x - x₀, e⟫ • e‖ < δ) ∧
        0 < ∫ x in K, g x ∧ 0 < ∫ x in K, h x := by
  classical
  let Q := (Fin n → ℚ) × (Fin n → ℚ) × (Fin n → ℚ)
  have hQne : Nonempty Q := ⟨(0, 0, 0)⟩
  obtain ⟨seq, hseq_surj⟩ := exists_surjective_nat Q
  let toE : (Fin n → ℚ) → EuclideanSpace ℝ (Fin n) := fun q => WithLp.toLp 2 fun i => (q i : ℝ)
  -- State carried along the recursive bisection sequence.
  let State := {K : Set (EuclideanSpace ℝ (Fin n)) //
    IsCompact K ∧ Convex ℝ K ∧ K ⊆ K₀ ∧ 0 < ∫ x in K, g x ∧ 0 < ∫ x in K, h x}
  let init : State := ⟨K₀, hK₀c, hK₀conv, Set.Subset.rfl, hg_pos, hh_pos⟩
  let step : ℕ → State → State := fun m st =>
    let p_m := toE (seq m).1
    let u_m := toE (seq m).2.1
    let v_m := toE (seq m).2.2
    if huv : ∀ θ : ℝ, Real.cos θ • u_m + Real.sin θ • v_m ≠ 0 then
      let hbis := exists_bisecting_halfspace st.2.1 st.2.2.1
        (hg.mono_set st.2.2.2.1) (hh.mono_set st.2.2.2.1) st.2.2.2.2.1 st.2.2.2.2.2
        p_m u_m v_m huv
      let c₁ := hbis.choose
      let c₂ := hbis.choose_spec.choose
      let hspec := hbis.choose_spec.choose_spec
      ⟨st.1 ∩ {x | 0 ≤ ⟪x - p_m, c₁ • u_m + c₂ • v_m⟫},
        hspec.2.1, hspec.2.2.1, hspec.2.2.2.1.trans st.2.2.2.1,
        hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩
    else st
  let seqSt : ℕ → State := fun m => Nat.rec init step m
  let Kseq : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m => (seqSt m).1
  have hK_anti : ∀ m : ℕ, Kseq (m + 1) ⊆ Kseq m := fun m => by
    change (step m (seqSt m)).1 ⊆ (seqSt m).1
    dsimp only [step]
    by_cases huv : ∀ θ : ℝ, Real.cos θ • toE (seq m).2.1 + Real.sin θ • toE (seq m).2.2 ≠ 0
    · rw [dite_eq_left_of_eq_true (eq_true huv)]
      exact Set.inter_subset_left
    · rw [dite_eq_right_of_eq_false (eq_false huv)]
  have hstep_half : ∀ m : ℕ,
      (∀ θ : ℝ, Real.cos θ • toE (seq m).2.1 + Real.sin θ • toE (seq m).2.2 ≠ 0) →
      ∃ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 = 1 ∧
        Kseq (m + 1) ⊆
          {x | 0 ≤ ⟪x - toE (seq m).1, c₁ • toE (seq m).2.1 + c₂ • toE (seq m).2.2⟫} := by
    intro m huv
    have hK_eq : Kseq (m + 1) = (step m (seqSt m)).1 := rfl
    rw [hK_eq]
    dsimp only [step]
    rw [dite_eq_left_of_eq_true (eq_true huv)]
    exact ⟨_, _,
      (exists_bisecting_halfspace (seqSt m).2.1 (seqSt m).2.2.1
        (hg.mono_set (seqSt m).2.2.2.1) (hh.mono_set (seqSt m).2.2.2.1)
        (seqSt m).2.2.2.2.1 (seqSt m).2.2.2.2.2
        (toE (seq m).1) (toE (seq m).2.1) (toE (seq m).2.2) huv).choose_spec.choose_spec.1,
      Set.inter_subset_right⟩
  have hK_nonempty : ∀ m : ℕ, (Kseq m).Nonempty := fun m => by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpos := (seqSt m).2.2.2.2.1
    change 0 < ∫ x in Kseq m, g x at hpos
    rw [hemp, setIntegral_empty] at hpos
    exact lt_irrefl 0 hpos
  let Kinf : Set (EuclideanSpace ℝ (Fin n)) := ⋂ m : ℕ, Kseq m
  have hKinf_ne : Kinf.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Kseq hK_anti hK_nonempty
      (seqSt 0).2.1 (fun m => (seqSt m).2.1.isClosed)
  -- No three points of `Kinf` can be non-collinear.
  have hcollinear : ∀ a ∈ Kinf, ∀ b ∈ Kinf, ∀ c ∈ Kinf,
      ∀ (t : ℝ), b - a ≠ 0 → (c - a) - (⟪c - a, b - a⟫ / ‖b - a‖ ^ 2) • (b - a) = 0 := by
    intro a ha b hb c hc _ hba_ne
    by_contra hr_ne
    set u_star : EuclideanSpace ℝ (Fin n) := ‖b - a‖⁻¹ • (b - a)
    have hba_pos : 0 < ‖b - a‖ := norm_pos_iff.2 hba_ne
    have hu_norm : ‖u_star‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hba_pos.ne']
    set r : EuclideanSpace ℝ (Fin n) :=
      (c - a) - (⟪c - a, b - a⟫ / ‖b - a‖ ^ 2) • (b - a)
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr_ne
    have hru : ⟪r, u_star⟫ = 0 := by
      dsimp only [r, u_star]
      rw [inner_sub_left, inner_smul_right, inner_smul_right, inner_smul_left,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hba_pos.ne']
      ring
    set v_star : EuclideanSpace ℝ (Fin n) := ‖r‖⁻¹ • r
    have hv_norm : ‖v_star‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr_pos.ne']
    have huv_orth : ⟪u_star, v_star⟫ = 0 := by
      rw [real_inner_comm, show v_star = ‖r‖⁻¹ • r from rfl, inner_smul_left,
        RCLike.conj_to_real, hru, mul_zero]
    set p_star : EuclideanSpace ℝ (Fin n) := (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c
    -- Define the four continuous open positivity witnesses on triples `(p, u, v)`.
    let Trip := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
    let proj : Trip → EuclideanSpace ℝ (Fin n) → ℝ × ℝ :=
      fun T x => (⟪x - T.1, T.2.1⟫, ⟪x - T.1, T.2.2⟫)
    let D₁ : Trip → ℝ := fun T => det2 (proj T b) (proj T c)
    let D₂ : Trip → ℝ := fun T => det2 (proj T c) (proj T a)
    let D₃ : Trip → ℝ := fun T => det2 (proj T a) (proj T b)
    let Gdet : Trip → ℝ := fun T => ‖T.2.1‖ ^ 2 * ‖T.2.2‖ ^ 2 - ⟪T.2.1, T.2.2⟫ ^ 2
    have hproj_cont : ∀ x, Continuous fun T => proj T x := fun x =>
      ((continuous_const.sub continuous_fst).inner (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_const.sub continuous_fst).inner (continuous_snd.comp continuous_snd))
    have hdet2_cont : ∀ {f₁ f₂ : Trip → ℝ × ℝ}, Continuous f₁ → Continuous f₂ →
        Continuous fun T => det2 (f₁ T) (f₂ T) := fun hf₁ hf₂ =>
      ((continuous_fst.comp hf₁).mul (continuous_snd.comp hf₂)).sub
        ((continuous_snd.comp hf₁).mul (continuous_fst.comp hf₂))
    have hD₁_cont : Continuous D₁ := hdet2_cont (hproj_cont b) (hproj_cont c)
    have hD₂_cont : Continuous D₂ := hdet2_cont (hproj_cont c) (hproj_cont a)
    have hD₃_cont : Continuous D₃ := hdet2_cont (hproj_cont a) (hproj_cont b)
    have hGdet_cont : Continuous Gdet :=
      (((continuous_fst.comp continuous_snd).norm.pow 2).mul
        ((continuous_snd.comp continuous_snd).norm.pow 2)).sub
        (((continuous_fst.comp continuous_snd).inner (continuous_snd.comp continuous_snd)).pow 2)
    -- Evaluate at `T_star = (p_star, u_star, v_star)`.
    set T_star := (p_star, u_star, v_star)
    have hsum0 : (a - p_star) + (b - p_star) + (c - p_star) = 0 := by
      dsimp only [p_star]
      module
    have hy_sum1 : (proj T_star a).1 + (proj T_star b).1 + (proj T_star c).1 = 0 := by
      simp only [proj, T_star, ← inner_add_left, hsum0, inner_zero_left]
    have hy_sum2 : (proj T_star a).2 + (proj T_star b).2 + (proj T_star c).2 = 0 := by
      simp only [proj, T_star, ← inner_add_left, hsum0, inner_zero_left]
    have hdiff_b1 : (proj T_star b).1 - (proj T_star a).1 = ‖b - a‖ := by
      simp only [proj, T_star, ← inner_sub_left, sub_sub_sub_cancel_right]
      dsimp only [u_star]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hba_pos.ne']
    have hdiff_b2 : (proj T_star b).2 - (proj T_star a).2 = 0 := by
      simp only [proj, T_star, ← inner_sub_left, sub_sub_sub_cancel_right]
      have hba_eq : b - a = ‖b - a‖ • u_star := by
        dsimp only [u_star]
        rw [smul_smul, mul_inv_cancel₀ hba_pos.ne', one_smul]
      rw [hba_eq, inner_smul_left, RCLike.conj_to_real, huv_orth, mul_zero]
    have hdiff_c2 : (proj T_star c).2 - (proj T_star a).2 = ‖r‖ := by
      simp only [proj, T_star, ← inner_sub_left, sub_sub_sub_cancel_right]
      have hca_eq : c - a = r + (⟪c - a, b - a⟫ / ‖b - a‖ ^ 2) • (b - a) := by
        dsimp only [r]; abel
      have hba_eq : b - a = ‖b - a‖ • u_star := by
        dsimp only [u_star]
        rw [smul_smul, mul_inv_cancel₀ hba_pos.ne', one_smul]
      rw [hca_eq, hba_eq, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real, huv_orth, mul_zero, mul_zero, add_zero]
      dsimp only [v_star]
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hr_pos.ne']
    have hdet_pos : 0 < ‖b - a‖ * ‖r‖ / 3 := by positivity
    have hy22 : (proj T_star b).2 = -‖r‖ / 3 := by linarith
    have hy32 : (proj T_star c).2 = 2 * ‖r‖ / 3 := by linarith
    have hy23 : 2 * (proj T_star b).1 + (proj T_star c).1 = ‖b - a‖ := by linarith
    have ha1 : (proj T_star a).1 = -(proj T_star b).1 - (proj T_star c).1 := by linarith
    have ha2 : (proj T_star a).2 = -(proj T_star b).2 - (proj T_star c).2 := by linarith
    have hD₁_pos : 0 < D₁ T_star := by
      have heq : D₁ T_star = ‖b - a‖ * ‖r‖ / 3 := by
        dsimp only [D₁, det2]
        rw [hy22, hy32]
        calc (proj T_star b).1 * (2 * ‖r‖ / 3) - -‖r‖ / 3 * (proj T_star c).1
            = (2 * (proj T_star b).1 + (proj T_star c).1) * ‖r‖ / 3 := by ring
          _ = ‖b - a‖ * ‖r‖ / 3 := by rw [hy23]
      linarith
    have hD₂_pos : 0 < D₂ T_star := by
      have heq : D₂ T_star = D₁ T_star := by
        dsimp only [D₁, D₂, det2]
        rw [ha1, ha2]; ring
      linarith
    have hD₃_pos : 0 < D₃ T_star := by
      have heq : D₃ T_star = D₁ T_star := by
        dsimp only [D₁, D₃, det2]
        rw [ha1, ha2]; ring
      linarith
    have hGdet_pos : 0 < Gdet T_star := by
      dsimp only [Gdet, T_star]
      rw [hu_norm, hv_norm, huv_orth]
      norm_num
    -- Open neighborhood of `T_star` where all four quantities stay positive.
    let U : Set _ := {T | 0 < D₁ T} ∩ {T | 0 < D₂ T} ∩ {T | 0 < D₃ T} ∩ {T | 0 < Gdet T}
    have hU_open : IsOpen U :=
      (((isOpen_lt continuous_const hD₁_cont).inter (isOpen_lt continuous_const hD₂_cont)).inter
        (isOpen_lt continuous_const hD₃_cont)).inter (isOpen_lt continuous_const hGdet_cont)
    have hU_ne : U.Nonempty := ⟨T_star, ⟨⟨⟨hD₁_pos, hD₂_pos⟩, hD₃_pos⟩, hGdet_pos⟩⟩
    have hdense_triple : DenseRange fun q : Q => (toE q.1, toE q.2.1, toE q.2.2) := by
      have hd := denseRange_toLp_rat n
      exact hd.prodMap (hd.prodMap hd)
    obtain ⟨q₀, hq₀⟩ := hdense_triple.exists_mem_open hU_open hU_ne
    obtain ⟨m, hm_eq⟩ := hseq_surj q₀
    set T_m := (toE (seq m).1, toE (seq m).2.1, toE (seq m).2.2)
    have hTm_mem : T_m ∈ U := by simpa [T_m, hm_eq] using hq₀
    obtain ⟨⟨⟨hmD1, hmD2⟩, hmD3⟩, hmG⟩ := hTm_mem
    -- Positive Gram determinant implies `cos θ • u_m + sin θ • v_m ≠ 0` for all `θ`.
    have huv_m : ∀ θ : ℝ, Real.cos θ • T_m.2.1 + Real.sin θ • T_m.2.2 ≠ 0 := by
      intro θ h0
      have hsq : ‖Real.cos θ • T_m.2.1 + Real.sin θ • T_m.2.2‖ ^ 2 = 0 := by
        rw [h0, norm_zero, zero_pow two_ne_zero]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
        mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsq
      -- Complete the square using the Gram determinant `Gdet T_m > 0`.
      have hident : ‖T_m.2.1‖ ^ 2 *
          (Real.cos θ ^ 2 * ‖T_m.2.1‖ ^ 2 + 2 * (Real.cos θ * (Real.sin θ * ⟪T_m.2.1, T_m.2.2⟫)) +
            Real.sin θ ^ 2 * ‖T_m.2.2‖ ^ 2) =
          (Real.cos θ * ‖T_m.2.1‖ ^ 2 + Real.sin θ * ⟪T_m.2.1, T_m.2.2⟫) ^ 2 +
            Real.sin θ ^ 2 * Gdet T_m := by
        dsimp only [Gdet]; ring
      have hident2 : ‖T_m.2.2‖ ^ 2 *
          (Real.cos θ ^ 2 * ‖T_m.2.1‖ ^ 2 + 2 * (Real.cos θ * (Real.sin θ * ⟪T_m.2.1, T_m.2.2⟫)) +
            Real.sin θ ^ 2 * ‖T_m.2.2‖ ^ 2) =
          (Real.sin θ * ‖T_m.2.2‖ ^ 2 + Real.cos θ * ⟪T_m.2.1, T_m.2.2⟫) ^ 2 +
            Real.cos θ ^ 2 * Gdet T_m := by
        dsimp only [Gdet]; ring
      have hsum_cs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      rw [hsq, mul_zero] at hident hident2
      have hmG' : 0 < Gdet T_m := hmG
      have h1 : Real.sin θ ^ 2 * Gdet T_m ≤ 0 := by
        linarith [sq_nonneg (Real.cos θ * ‖T_m.2.1‖ ^ 2 + Real.sin θ * ⟪T_m.2.1, T_m.2.2⟫)]
      have h2 : Real.cos θ ^ 2 * Gdet T_m ≤ 0 := by
        linarith [sq_nonneg (Real.sin θ * ‖T_m.2.2‖ ^ 2 + Real.cos θ * ⟪T_m.2.1, T_m.2.2⟫)]
      have h3 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) * Gdet T_m ≤ 0 := by linarith
      rw [hsum_cs, one_mul] at h3
      linarith
    -- Extract the bisection halfspace at step `m`.
    obtain ⟨c₁, c₂, hc12, hKm1_sub⟩ := hstep_half m huv_m
    have hhalf : ∀ x ∈ Kinf, 0 ≤ c₁ * (proj T_m x).1 + c₂ * (proj T_m x).2 := fun x hx => by
      have hx1 : x ∈ Kseq (m + 1) := Set.mem_iInter.1 hx (m + 1)
      have hnn := hKm1_sub hx1
      simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hnn
      exact hnn
    set A := proj T_m a
    set B := proj T_m b
    set C := proj T_m c
    have ht1 : 0 ≤ c₁ * A.1 + c₂ * A.2 := hhalf a ha
    have ht2 : 0 ≤ c₁ * B.1 + c₂ * B.2 := hhalf b hb
    have ht3 : 0 ≤ c₁ * C.1 + c₂ * C.2 := hhalf c hc
    have hbary : D₁ T_m * (c₁ * A.1 + c₂ * A.2) + D₂ T_m * (c₁ * B.1 + c₂ * B.2) +
        D₃ T_m * (c₁ * C.1 + c₂ * C.2) = 0 := by
      dsimp only [D₁, D₂, D₃, det2, A, B, C]
      ring
    have hmD1' : 0 < D₁ T_m := hmD1
    have hmD2' : 0 < D₂ T_m := hmD2
    have hmD3' : 0 < D₃ T_m := hmD3
    have hp1 : 0 ≤ D₁ T_m * (c₁ * A.1 + c₂ * A.2) := mul_nonneg hmD1'.le ht1
    have hp2 : 0 ≤ D₂ T_m * (c₁ * B.1 + c₂ * B.2) := mul_nonneg hmD2'.le ht2
    have hp3 : 0 ≤ D₃ T_m * (c₁ * C.1 + c₂ * C.2) := mul_nonneg hmD3'.le ht3
    have hp1_0 : D₁ T_m * (c₁ * A.1 + c₂ * A.2) = 0 := by linarith
    have hp2_0 : D₂ T_m * (c₁ * B.1 + c₂ * B.2) = 0 := by linarith
    have ht1_0 : c₁ * A.1 + c₂ * A.2 = 0 := (mul_eq_zero.1 hp1_0).resolve_left hmD1'.ne'
    have ht2_0 : c₁ * B.1 + c₂ * B.2 = 0 := (mul_eq_zero.1 hp2_0).resolve_left hmD2'.ne'
    have hdet_zero : (c₁ ^ 2 + c₂ ^ 2) * D₃ T_m = 0 := by
      have hc1 : c₁ * D₃ T_m = (c₁ * A.1 + c₂ * A.2) * B.2 - (c₁ * B.1 + c₂ * B.2) * A.2 := by
        dsimp only [D₃, det2, A, B]; ring
      have hc2 : c₂ * D₃ T_m = (c₁ * B.1 + c₂ * B.2) * A.1 - (c₁ * A.1 + c₂ * A.2) * B.1 := by
        dsimp only [D₃, det2, A, B]; ring
      rw [ht1_0, ht2_0, zero_mul, zero_mul, sub_self] at hc1 hc2
      calc (c₁ ^ 2 + c₂ ^ 2) * D₃ T_m
          = c₁ * (c₁ * D₃ T_m) + c₂ * (c₂ * D₃ T_m) := by ring
        _ = c₁ * 0 + c₂ * 0 := by rw [hc1, hc2]
        _ = 0 := by ring
    rw [hc12, one_mul] at hdet_zero
    linarith
  -- Pick `x₀ ∈ Kinf` and a unit direction `e` such that `Kinf ⊆ x₀ + ℝ • e`.
  obtain ⟨x₀, hx₀⟩ := hKinf_ne
  have hexists_e : ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 ∧
      ∀ x ∈ Kinf, (x - x₀) - ⟪x - x₀, e⟫ • e = 0 := by
    by_cases hex : ∃ x₁ ∈ Kinf, x₁ ≠ x₀
    · obtain ⟨x₁, hx₁, hx₁_ne⟩ := hex
      have hdiff_ne : x₁ - x₀ ≠ 0 := sub_ne_zero.2 hx₁_ne
      have hdiff_pos : 0 < ‖x₁ - x₀‖ := norm_pos_iff.2 hdiff_ne
      refine ⟨‖x₁ - x₀‖⁻¹ • (x₁ - x₀), ?_, fun x hx => ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdiff_pos.ne']
      · have hcol := hcollinear x₀ hx₀ x₁ hx₁ x hx 0 hdiff_ne
        have heq : ⟪x - x₀, ‖x₁ - x₀‖⁻¹ • (x₁ - x₀)⟫ • (‖x₁ - x₀‖⁻¹ • (x₁ - x₀)) =
            (⟪x - x₀, x₁ - x₀⟫ / ‖x₁ - x₀‖ ^ 2) • (x₁ - x₀) := by
          rw [inner_smul_right, smul_smul]
          congr 1
          field_simp [hdiff_pos.ne']
        rwa [heq]
    · push Not at hex
      refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_, fun x hx => ?_⟩
      · simp
      · rw [hex x hx, sub_self, inner_zero_left, zero_smul, sub_zero]
  obtain ⟨e, he_norm, hKinf_line⟩ := hexists_e
  -- By Cantor intersection, some finite stage `Kseq m` lies in the open `δ`-cylinder.
  let Tube : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖(x - x₀) - ⟪x - x₀, e⟫ • e‖ < δ}
  have hTube_open : IsOpen Tube := isOpen_lt (by fun_prop) continuous_const
  have hexists_m : ∃ m : ℕ, Kseq m ⊆ Tube := by
    by_contra hnone
    push Not at hnone
    have hne : ∀ m : ℕ, (Kseq m \ Tube).Nonempty := fun m =>
      Set.sdiff_nonempty.2 (hnone m)
    have hanti : ∀ m : ℕ, Kseq (m + 1) \ Tube ⊆ Kseq m \ Tube := fun m =>
      Set.sdiff_subset_sdiff_left (hK_anti m)
    have hcomp0 : IsCompact (Kseq 0 \ Tube) := (seqSt 0).2.1.diff hTube_open
    have hcl : ∀ m : ℕ, IsClosed (Kseq m \ Tube) := fun m =>
      (seqSt m).2.1.isClosed.sdiff hTube_open
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun m => Kseq m \ Tube) hanti hne hcomp0 hcl
    have hx_inf : x ∈ Kinf := Set.mem_iInter.2 fun m => (Set.mem_iInter.1 hx m).1
    have hx_not : x ∉ Tube := (Set.mem_iInter.1 hx 0).2
    have hx_in : x ∈ Tube := by
      simp only [Tube, Set.mem_ofPred_eq, hKinf_line x hx_inf, norm_zero]
      exact hδ
    exact hx_not hx_in
  obtain ⟨m, hm_sub⟩ := hexists_m
  exact ⟨x₀, e, Kseq m, he_norm, (seqSt m).2.1, (seqSt m).2.2.1, (seqSt m).2.2.2.1,
    fun x hx => hm_sub hx, (seqSt m).2.2.2.2.1, (seqSt m).2.2.2.2.2⟩

/-- Restricting a multivariate polynomial of total degree `≤ d` to an affine line `t ↦ x₀ + t • e`
yields a univariate polynomial of degree at most `d`. -/
private lemma exists_univariate_restrict_line {n d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ d) (x₀ e : EuclideanSpace ℝ (Fin n)) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧
      ∀ t : ℝ, q.eval t = MvPolynomial.eval (WithLp.ofLp (x₀ + t • e)) p := by
  let lin : Fin n → Polynomial ℝ := fun i =>
    Polynomial.C (WithLp.ofLp x₀ i) + Polynomial.C (WithLp.ofLp e i) * Polynomial.X
  let q : Polynomial ℝ := MvPolynomial.aeval lin p
  have hlin_deg : ∀ i : Fin n, (lin i).natDegree ≤ 1 := fun i =>
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_mul_le.trans (by simp)))
  have hq_deg : q.natDegree ≤ d := by
    have hq_sum : q = ∑ m ∈ p.support, Polynomial.C (p.coeff m) * ∏ i, lin i ^ m i := by
      dsimp only [q]
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hq_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun m hm => ?_⟩
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin n, (lin i ^ m i).natDegree
        ≤ ∑ i : Fin n, m i * (lin i).natDegree :=
          Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
      _ ≤ ∑ i : Fin n, m i * 1 :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (m i) (hlin_deg i)
      _ = ∑ i : Fin n, m i := by simp
      _ ≤ d := by
          have hdeg : m.sum (fun _ r => r) ≤ d := (MvPolynomial.le_totalDegree hm).trans hp
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
  refine ⟨q, hq_deg, fun t => ?_⟩
  dsimp only [q]
  rw [MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  have h1 : (Polynomial.evalRingHom t).comp (algebraMap ℝ (Polynomial ℝ)) = RingHom.id ℝ := by
    ext r; simp
  rw [h1]
  change MvPolynomial.eval (fun i => (lin i).eval t) p =
    MvPolynomial.eval (WithLp.ofLp (x₀ + t • e)) p
  refine congrArg (fun f => MvPolynomial.eval f p) (funext fun i => ?_)
  simp only [lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Multivariate Carbery–Wright inequality on `Fin n → ℝ` for `1 ≤ n` via hyperplane bisection
localization and the one-dimensional Carbery–Wright inequality. -/
private lemma carberyWright_fin_pos {n : ℕ} (hn : 1 ≤ n) {φ : (Fin n → ℝ) → ℝ}
    (hφ : IsLogConcaveDensity φ) {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hL2 : 0 < ∫ x, MvPolynomial.eval x p ^ 2 ∂(volume.withDensity fun x => ENNReal.ofReal (φ x))) :
    let μ := volume.withDensity fun x => ENNReal.ofReal (φ x)
    μ.real {x | |MvPolynomial.eval x p| ≤ ε * √(∫ y, MvPolynomial.eval y p ^ 2 ∂μ)} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  intro μ
  have := hφ.isProbabilityMeasure
  set B := ∫ y, MvPolynomial.eval y p ^ 2 ∂μ
  set α := ε * √B
  have hB_pos : 0 < B := hL2
  have hα_nn : 0 ≤ α := mul_nonneg hε (Real.sqrt_nonneg _)
  -- Prove the bound for all `ε' > 0`; the `ε = 0` case follows by letting `ε' → 0⁺`.
  suffices hpos_eps : ∀ ε' : ℝ, 0 < ε' →
      μ.real {x | |MvPolynomial.eval x p| ≤ ε' * √B} ≤
        carberyWrightConst * (d : ℝ) * ε' ^ (1 / (d : ℝ)) by
    rcases hε.eq_or_lt with rfl | hε_pos
    · rw [Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 (by omega))), mul_zero]
      have hle : ∀ ε' : ℝ, 0 < ε' →
          μ.real {x | |MvPolynomial.eval x p| ≤ 0 * √B} ≤
            carberyWrightConst * (d : ℝ) * ε' ^ (1 / (d : ℝ)) := fun ε' hε' =>
        (measureReal_mono fun x hx => by
          simp only [Set.mem_ofPred_eq, zero_mul] at hx ⊢
          exact hx.trans (mul_nonneg hε'.le (Real.sqrt_nonneg _))).trans (hpos_eps ε' hε')
      have htend : Tendsto (fun ε' : ℝ => carberyWrightConst * (d : ℝ) * ε' ^ (1 / (d : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : carberyWrightConst * (d : ℝ) * (0 : ℝ) ^ (1 / (d : ℝ)) = 0 := by
          rw [Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.2 (by omega))), mul_zero]
        have hc : Tendsto (fun ε' : ℝ => ε' ^ (1 / (d : ℝ))) (𝓝 (0 : ℝ))
            (𝓝 ((0 : ℝ) ^ (1 / (d : ℝ)))) :=
          (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))).continuousAt.tendsto
        have hmul := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
          (hc.const_mul (carberyWrightConst * (d : ℝ)))
        rwa [h0] at hmul
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hle)
    · exact hpos_eps ε hε_pos
  intro ε' hε'
  set α' := ε' * √B
  have hα'_pos : 0 < α' := mul_pos hε' (Real.sqrt_pos.2 hB_pos)
  by_contra hlt
  push Not at hlt
  -- Transfer everything to `E := EuclideanSpace ℝ (Fin n)`.
  let E := EuclideanSpace ℝ (Fin n)
  let φE : E → ℝ := fun x => φ (WithLp.ofLp x)
  let pE : E → ℝ := fun x => MvPolynomial.eval (WithLp.ofLp x) p
  have hmp_to : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → E) volume volume :=
    PiLp.volume_preserving_toLp (Fin n)
  have hmp_of : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hφE_meas : Measurable φE := hφ.measurable.comp (PiLp.continuous_ofLp 2 _).measurable
  have hφE_lc : IsLogConcave φE := ⟨fun x => hφ.logConcave.nonneg _, fun x y a b ha hb hab =>
    hφ.logConcave.le ha hb hab⟩
  have hφE_int : Integrable φE := hmp_of.integrable_comp_of_integrable hφ.integrable
  have hφE_one : ∫ x : E, φE x = 1 :=
    (hmp_of.integral_comp' (g := φ)).trans hφ.integral_eq_one
  have hpE_cont : Continuous pE :=
    (continuous_mvPolynomial_eval p).comp (PiLp.continuous_ofLp 2 _)
  have hpE2_int : Integrable (fun x : E => pE x ^ 2 * φE x) := by
    have h1 : Integrable (fun z : Fin n → ℝ => MvPolynomial.eval z p ^ 2 * φ z) := by
      refine (integrable_abs_eval_pow_mul_of_isLogConcaveDensity hφ p 2).congr
        (ae_of_all _ fun z => by dsimp only; rw [sq_abs])
    exact hmp_of.integrable_comp_of_integrable h1
  have hB_eq : ∫ x : E, pE x ^ 2 * φE x = B := by
    have h1 : ∫ x : E, pE x ^ 2 * φE x =
        ∫ z : Fin n → ℝ, MvPolynomial.eval z p ^ 2 * φ z :=
      hmp_of.integral_comp' (g := fun z => MvPolynomial.eval z p ^ 2 * φ z)
    rw [h1]
    dsimp only [B, μ]
    rw [integral_withDensity_eq_integral_toReal_smul hφ.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hφ.logConcave.nonneg z), smul_eq_mul, mul_comm]
  set A := μ.real {z | |MvPolynomial.eval z p| ≤ α'}
  have hA_eq : ∫ x : E, ({x : E | |pE x| ≤ α'}.indicator (fun _ => (1 : ℝ)) x) * φE x = A := by
    have hset_m : MeasurableSet {z : Fin n → ℝ | |MvPolynomial.eval z p| ≤ α'} :=
      measurableSet_le (continuous_mvPolynomial_eval p).abs.measurable measurable_const
    have h1 : ∫ x : E, ({x : E | |pE x| ≤ α'}.indicator (fun _ => (1 : ℝ)) x) * φE x =
        ∫ z : Fin n → ℝ,
          ({z | |MvPolynomial.eval z p| ≤ α'}.indicator (fun _ => (1 : ℝ)) z) * φ z :=
      hmp_of.integral_comp'
        (g := fun z => ({z | |MvPolynomial.eval z p| ≤ α'}.indicator (fun _ => (1 : ℝ)) z) * φ z)
    rw [h1]
    dsimp only [A, μ]
    rw [measureReal_def, withDensity_apply _ hset_m]
    have h2 : ∫⁻ z in {z | |MvPolynomial.eval z p| ≤ α'}, ENNReal.ofReal (φ z) =
        ∫⁻ z, ENNReal.ofReal
          (({z | |MvPolynomial.eval z p| ≤ α'}.indicator (fun _ => (1 : ℝ)) z) * φ z) := by
      rw [← lintegral_indicator hset_m]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ {z | |MvPolynomial.eval z p| ≤ α'} <;> simp [hz]
    rw [h2, ← ofReal_integral_eq_lintegral_ofReal _
      (ae_of_all _ fun z => by
        by_cases hz : z ∈ {z | |MvPolynomial.eval z p| ≤ α'}
        · simp [hz, hφ.logConcave.nonneg z]
        · simp [hz]),
      ENNReal.toReal_ofReal (integral_nonneg fun z => by
        by_cases hz : z ∈ {z | |MvPolynomial.eval z p| ≤ α'}
        · simp [hz, hφ.logConcave.nonneg z]
        · simp [hz])]
    have h3 : (fun z : Fin n → ℝ =>
          ({z | |MvPolynomial.eval z p| ≤ α'}.indicator (fun _ => (1 : ℝ)) z) * φ z) =
        {z | |MvPolynomial.eval z p| ≤ α'}.indicator φ := by
      funext z; by_cases hz : z ∈ {z | |MvPolynomial.eval z p| ≤ α'} <;> simp [hz]
    rw [h3]
    exact hφ.integrable.indicator hset_m
  -- Choose `lam > 1`, `A' < A`, `B' < B`, `η > 0` keeping strict inequality.
  have hcw_lt : carberyWrightConst * (d : ℝ) * (α' / √B) ^ (1 / (d : ℝ)) < A := by
    have hdiv : α' / √B = ε' := by
      dsimp only [α']
      exact mul_div_cancel_right₀ ε' (Real.sqrt_pos.2 hB_pos).ne'
    rwa [hdiv]
  -- Use continuity at `0` to perturb `(1, A, B, 0)` while keeping strict inequality.
  have hgap : ∃ (lam A' B' η : ℝ), 1 < lam ∧ A' < A ∧ 0 < B' ∧ B' < B ∧ 0 < η ∧ η < B' ∧
      carberyWrightConst * (d : ℝ) * (lam * α' / √(B' - η)) ^ (1 / (d : ℝ)) < A' - η := by
    let F_gap : ℝ → ℝ := fun s =>
      (A - 2 * s) - carberyWrightConst * (d : ℝ) * ((1 + s) * α' / √(B - 2 * s)) ^ (1 / (d : ℝ))
    have hF0 : 0 < F_gap 0 := by
      dsimp only [F_gap]
      simp only [mul_zero, sub_zero, add_zero, one_mul]
      linarith
    have hF_cont : ContinuousAt F_gap 0 := by
      have h1 : ContinuousAt (fun s : ℝ => A - 2 * s) 0 := by fun_prop
      have h2 : ContinuousAt (fun s : ℝ => (1 + s) * α' / √(B - 2 * s)) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        simp only [mul_zero, sub_zero]
        exact (Real.sqrt_pos.2 hB_pos).ne'
      have h3 : ContinuousAt (fun s : ℝ => ((1 + s) * α' / √(B - 2 * s)) ^ (1 / (d : ℝ))) 0 :=
        (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))).continuousAt.comp h2
      exact h1.sub (h3.const_mul _)
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < F_gap s := hF_cont.eventually (Ioi_mem_nhds hF0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r₀, hr₀, hr₀_mem⟩ := hev
    set s : ℝ := min (r₀ / 2) (B / 4)
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have hs_r0 : dist s 0 < r₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hFs : 0 < F_gap s := hr₀_mem hs_r0
    have hs_B : 2 * s < B := by
      have : s ≤ B / 4 := min_le_right _ _
      linarith
    refine ⟨1 + s, A - s, B - s, s, by linarith, by linarith, by linarith, by linarith, hs_pos,
      by linarith, ?_⟩
    dsimp only [F_gap] at hFs
    have h1 : A - s - s = A - 2 * s := by ring
    have h2 : B - s - s = B - 2 * s := by ring
    rw [h1, h2]
    linarith
  obtain ⟨lam, A', B', η, hlam1, hA'lt, hB'pos, hB'lt, hη_pos, hη_lt, hstrict⟩ := hgap
  -- Smooth cutoff `ψ : E → ℝ` with `1_{|pE| ≤ α'} ≤ ψ ≤ 1_{|pE| ≤ lam * α'}`.
  set ψ : E → ℝ := fun x => max 0 (min 1 ((lam * α' - |pE x|) / ((lam - 1) * α')))
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.min
      ((continuous_const.sub hpE_cont.abs).div_const _))
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x => le_max_left _ _
  have hψ_le_one : ∀ x, ψ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  have hψ_ge_ind : ∀ x, {x : E | |pE x| ≤ α'}.indicator (fun _ => (1 : ℝ)) x ≤ ψ x := fun x => by
    by_cases hx : |pE x| ≤ α'
    · rw [Set.indicator_of_mem hx]
      have hge1 : 1 ≤ (lam * α' - |pE x|) / ((lam - 1) * α') := by
        rw [one_le_div (mul_pos (by linarith) hα'_pos)]
        nlinarith
      dsimp only [ψ]
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    · rw [Set.indicator_of_notMem hx]
      exact hψ_nonneg x
  have hψ_le_ind : ∀ x, ψ x ≤ {x : E | |pE x| ≤ lam * α'}.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : |pE x| ≤ lam * α'
    · rw [Set.indicator_of_mem hx]
      exact hψ_le_one x
    · rw [Set.indicator_of_notMem hx]
      push Not at hx
      have hneg : (lam * α' - |pE x|) / ((lam - 1) * α') ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (by linarith) hα'_pos.le)
      dsimp only [ψ]
      rw [min_eq_right (hneg.trans zero_le_one), max_eq_left hneg]
  have hψφ_int : Integrable (fun x : E => ψ x * φE x) := by
    refine hφE_int.mono' (hψ_cont.measurable.mul hφE_meas).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ_nonneg x) (hφE_lc.nonneg x))]
    exact mul_le_of_le_one_left (hφE_lc.nonneg x) (hψ_le_one x)
  have hψ_int_ge : A ≤ ∫ x : E, ψ x * φE x := by
    rw [← hA_eq]
    have hind_int : Integrable
        (fun x : E => {x : E | |pE x| ≤ α'}.indicator (fun _ => (1 : ℝ)) x * φE x) := by
      have hset_m : MeasurableSet {x : E | |pE x| ≤ α'} :=
        measurableSet_le hpE_cont.abs.measurable measurable_const
      have hEq : (fun x : E => {x : E | |pE x| ≤ α'}.indicator (fun _ => (1 : ℝ)) x * φE x) =
          {x : E | |pE x| ≤ α'}.indicator φE := by
        funext x; by_cases hx : |pE x| ≤ α' <;> simp [hx]
      rw [hEq]
      exact hφE_int.indicator hset_m
    exact integral_mono hind_int hψφ_int fun x =>
      mul_le_mul_of_nonneg_right (hψ_ge_ind x) (hφE_lc.nonneg x)
  -- Truncate density `φE` to `φ_M := min φE M` for large `M : ℕ`.
  have hpos_g_full : 0 < ∫ x : E, (ψ x - A') * φE x := by
    have hsplit : ∫ x : E, (ψ x - A') * φE x = (∫ x : E, ψ x * φE x) - A' * ∫ x : E, φE x := by
      have heq : (fun x : E => (ψ x - A') * φE x) = fun x => ψ x * φE x - A' * φE x := by
        funext x; ring
      rw [heq, integral_sub hψφ_int (hφE_int.const_mul A'), integral_const_mul]
    rw [hsplit, hφE_one, mul_one]
    linarith
  have hpos_h_full : 0 < ∫ x : E, (pE x ^ 2 - B') * φE x := by
    have hsplit : ∫ x : E, (pE x ^ 2 - B') * φE x =
        (∫ x : E, pE x ^ 2 * φE x) - B' * ∫ x : E, φE x := by
      have heq : (fun x : E => (pE x ^ 2 - B') * φE x) = fun x => pE x ^ 2 * φE x - B' * φE x := by
        funext x; ring
      rw [heq, integral_sub hpE2_int (hφE_int.const_mul B'), integral_const_mul]
    rw [hsplit, hB_eq, hφE_one, mul_one]
    linarith
  have htend_trunc : ∀ {f : E → ℝ}, Continuous f → Integrable (fun x => |f x| * φE x) →
      Tendsto (fun M : ℕ => ∫ x : E, f x * min (φE x) (M : ℝ)) atTop
        (nhds (∫ x : E, f x * φE x)) := by
    intro f hf hdom_f
    refine tendsto_integral_of_dominated_convergence (fun x => |f x| * φE x)
      (fun M => (hf.measurable.mul (hφE_meas.min measurable_const)).aestronglyMeasurable)
      hdom_f (fun M => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_min (hφE_lc.nonneg x) (Nat.cast_nonneg M))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (φE x))] with M hM
      have hle : φE x ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hM)
      rw [min_eq_left hle]
  have hdom_g : Integrable (fun x : E => |ψ x - A'| * φE x) := by
    refine (hφE_int.const_mul (1 + |A'|)).mono'
      ((hψ_cont.sub continuous_const).abs.measurable.mul hφE_meas).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hφE_lc.nonneg x))]
    refine mul_le_mul_of_nonneg_right ?_ (hφE_lc.nonneg x)
    have h1 : |ψ x - A'| ≤ |ψ x| + |A'| := abs_sub _ _
    rw [abs_of_nonneg (hψ_nonneg x)] at h1
    linarith [hψ_le_one x]
  have hdom_h : Integrable (fun x : E => |pE x ^ 2 - B'| * φE x) := by
    refine (hpE2_int.add (hφE_int.const_mul |B'|)).mono'
      (((hpE_cont.pow 2).sub continuous_const).abs.measurable.mul hφE_meas).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hφE_lc.nonneg x))]
    have h1 : |pE x ^ 2 - B'| ≤ pE x ^ 2 + |B'| := by
      have := abs_sub (pE x ^ 2) B'
      rwa [abs_of_nonneg (sq_nonneg (pE x))] at this
    calc |pE x ^ 2 - B'| * φE x
        ≤ (pE x ^ 2 + |B'|) * φE x := mul_le_mul_of_nonneg_right h1 (hφE_lc.nonneg x)
      _ = pE x ^ 2 * φE x + |B'| * φE x := by ring
  have hev_M1 := (htend_trunc (hψ_cont.sub continuous_const) hdom_g).eventually
    (Ioi_mem_nhds hpos_g_full)
  have hev_M2 := (htend_trunc ((hpE_cont.pow 2).sub continuous_const) hdom_h).eventually
    (Ioi_mem_nhds hpos_h_full)
  obtain ⟨M, hMg, hMh⟩ := (hev_M1.and hev_M2).exists
  set φM : E → ℝ := fun x => min (φE x) (M : ℝ)
  have hφM_meas : Measurable φM := hφE_meas.min measurable_const
  have hφM_lc : IsLogConcave φM := hφE_lc.min_const (Nat.cast_nonneg M)
  have hφM_le_M : ∀ x, φM x ≤ (M : ℝ) := fun x => min_le_right _ _
  -- Truncate domain to a compact closed ball `Metric.closedBall 0 R` for large `R : ℕ`.
  have htend_ball : ∀ {f : E → ℝ}, Continuous f → Integrable (fun x => |f x| * φE x) →
      Tendsto (fun R : ℕ => ∫ x in Metric.closedBall (0 : E) (R : ℝ), f x * φM x) atTop
        (nhds (∫ x : E, f x * φM x)) := by
    intro f hf hdom_f
    simp_rw [← integral_indicator measurableSet_closedBall]
    refine tendsto_integral_of_dominated_convergence (fun x => |f x| * φE x)
      (fun R =>
        ((hf.measurable.mul hφM_meas).indicator measurableSet_closedBall).aestronglyMeasurable)
      hdom_f (fun R => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · by_cases hx : x ∈ Metric.closedBall (0 : E) (R : ℝ)
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hφM_lc.nonneg x)]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hx, norm_zero]
        exact mul_nonneg (abs_nonneg _) (hφE_lc.nonneg x)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with R hR
      have hx : x ∈ Metric.closedBall (0 : E) (R : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil ‖x‖).trans (Nat.cast_le.2 hR)
      rw [Set.indicator_of_mem hx]
  have hev_R1 := (htend_ball (hψ_cont.sub continuous_const) hdom_g).eventually (Ioi_mem_nhds hMg)
  have hev_R2 := (htend_ball ((hpE_cont.pow 2).sub continuous_const) hdom_h).eventually
    (Ioi_mem_nhds hMh)
  obtain ⟨R, hRg, hRh⟩ := (hev_R1.and hev_R2).exists
  set K₀ : Set E := Metric.closedBall (0 : E) (R : ℝ)
  set K₁ : Set E := Metric.closedBall (0 : E) ((R : ℝ) + 1)
  have hK₀c : IsCompact K₀ := isCompact_closedBall 0 (R : ℝ)
  have hK₀conv : Convex ℝ K₀ := convex_closedBall 0 (R : ℝ)
  have hK₁c : IsCompact K₁ := isCompact_closedBall 0 ((R : ℝ) + 1)
  -- Uniform continuity of `ψ` and `pE ^ 2` on the compact ball `K₁`.
  have hψ_uc := hK₁c.uniformContinuousOn_of_continuous hψ_cont.continuousOn
  have hp2_uc := hK₁c.uniformContinuousOn_of_continuous (hpE_cont.pow 2).continuousOn
  rw [Metric.uniformContinuousOn_iff] at hψ_uc hp2_uc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hψ_uc η hη_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hp2_uc η hη_pos
  set δ : ℝ := min 1 (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁_pos hδ₂_pos)
  have hg_int_K0 : IntegrableOn (fun x => (ψ x - A') * φM x) K₀ := by
    refine (hdom_g.integrableOn).mono'
      (((hψ_cont.sub continuous_const).measurable.mul hφM_meas).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφM_lc.nonneg x)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
  have hh_int_K0 : IntegrableOn (fun x => (pE x ^ 2 - B') * φM x) K₀ := by
    refine (hdom_h.integrableOn).mono'
      ((((hpE_cont.pow 2).sub continuous_const).measurable.mul hφM_meas).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφM_lc.nonneg x)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
  -- Apply finite-step hyperplane bisection localization!
  obtain ⟨x₀, e, K, he_norm, hKc, hKconv, hKsub, hKtube, hKg_pos, hKh_pos⟩ :=
    exists_thin_tube_subset hn hK₀c hK₀conv hg_int_K0 hh_int_K0 hRg hRh hδ_pos
  -- Extend `e` to an orthonormal basis `b` of `E` with `b 0 = e`.
  have hfinrank : Module.finrank ℝ E = Fintype.card (Fin n) := by
    simp [E]
  set i0 : Fin n := ⟨0, hn⟩
  have he_ortho : Orthonormal ℝ (({i0} : Set (Fin n)).domRestrict (fun _ => e)) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i = j := by
      simp only [Set.mem_singleton_iff] at hi hj
      exact hi.trans hj.symm
    have hsub : (⟨i, hi⟩ : ({i0} : Set (Fin n))) = ⟨j, hj⟩ := Subtype.ext hij
    simp only [Set.domRestrict_apply, hsub, ↓reduceIte, real_inner_self_eq_norm_sq, he_norm,
      one_pow]
  obtain ⟨b, hb⟩ := he_ortho.exists_orthonormalBasis_extension_of_card_eq hfinrank
  have hb0 : b i0 = e := hb i0 (Set.mem_singleton i0)
  -- Set up volume-preserving affine parameterization `T : ℝ × (Fin (n - 1) → ℝ) ≃ᵐ E`.
  set m : ℕ := n - 1
  have hm : m + 1 = n := Nat.sub_add_cancel hn
  let eFin : Fin (m + 1) ≃ Fin n := finCongr hm
  have heFin0 : eFin 0 = i0 := Fin.ext rfl
  let Φ₁ : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  let Φ₂ : (Fin (m + 1) → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) eFin
  let Φ₃ : (Fin n → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  let Φ₄ : E ≃ᵐ E := b.measurableEquiv.symm
  let Φ₅ : E ≃ᵐ E := MeasurableEquiv.addLeft x₀
  let T : ℝ × (Fin m → ℝ) ≃ᵐ E := (((Φ₁.trans Φ₂).trans Φ₃).trans Φ₄).trans Φ₅
  have hT_mp : MeasurePreserving T (volume.prod volume) volume := by
    have h1 : MeasurePreserving Φ₁ (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
    have h2 : MeasurePreserving Φ₂ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) eFin
    have h3 : MeasurePreserving Φ₃ volume volume :=
      PiLp.volume_preserving_toLp (Fin n)
    have h4 : MeasurePreserving Φ₄ volume volume :=
      b.measurePreserving_repr_symm
    have h5 : MeasurePreserving Φ₅ volume volume :=
      measurePreserving_add_left volume x₀
    exact h5.comp (h4.comp (h3.comp (h2.comp h1)))
  -- Explicit formula for `T (t, y)` and its linear part `L (t, y) := T (t, y) - x₀`.
  have hT_formula : ∀ (t : ℝ) (y : Fin m → ℝ),
      T (t, y) = x₀ + b.repr.symm (WithLp.toLp 2 (Φ₂ (Fin.cons (α := fun _ => ℝ) t y))) :=
    fun t y => by
      have h1 : Φ₁ (t, y) = Fin.cons (α := fun _ => ℝ) t y := by
        funext k; simp [Φ₁]
      change x₀ + b.repr.symm (WithLp.toLp 2 (Φ₂ (Φ₁ (t, y)))) = _
      rw [h1]
  have hL_linear : ∀ (p₁ p₂ : ℝ × (Fin m → ℝ)) (a₁ a₂ : ℝ),
      (T (a₁ • p₁ + a₂ • p₂) - x₀) = a₁ • (T p₁ - x₀) + a₂ • (T p₂ - x₀) := by
    intro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ a₁ a₂
    simp only [hT_formula, add_sub_cancel_left]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply WithLp.ofLp_injective 2
    funext k
    change (Φ₂ (Fin.cons (α := fun _ => ℝ) (a₁ * t₁ + a₂ * t₂) (a₁ • y₁ + a₂ • y₂))) k =
      a₁ * (Φ₂ (Fin.cons (α := fun _ => ℝ) t₁ y₁)) k +
        a₂ * (Φ₂ (Fin.cons (α := fun _ => ℝ) t₂ y₂)) k
    have hPhi2 : ∀ (f : Fin (m + 1) → ℝ), Φ₂ f k = f (eFin.symm k) := fun f => by
      simp [Φ₂, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hPhi2, hPhi2, hPhi2]
    refine Fin.cases ?_ ?_ (eFin.symm k)
    · simp
    · intro r; simp
  have hT_affine : ∀ (p₁ p₂ : ℝ × (Fin m → ℝ)) (a₁ a₂ : ℝ), a₁ + a₂ = 1 →
      T (a₁ • p₁ + a₂ • p₂) = a₁ • T p₁ + a₂ • T p₂ := fun p₁ p₂ a₁ a₂ hab => by
    have h := hL_linear p₁ p₂ a₁ a₂
    have h1 : a₁ • T p₁ + a₂ • T p₂ - x₀ = a₁ • (T p₁ - x₀) + a₂ • (T p₂ - x₀) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    exact sub_left_injective (h.trans h1.symm)
  have hT_inner_e : ∀ (t : ℝ) (y : Fin m → ℝ), ⟪T (t, y) - x₀, e⟫ = t := fun t y => by
    rw [hT_formula, add_sub_cancel_left, ← hb0]
    have hrep :=
      b.repr_apply_apply (b.repr.symm (WithLp.toLp 2 (Φ₂ (Fin.cons (α := fun _ => ℝ) t y)))) i0
    rw [b.repr.apply_symm_apply] at hrep
    rw [real_inner_comm]
    calc ⟪b i0, b.repr.symm (WithLp.toLp 2 (Φ₂ (Fin.cons (α := fun _ => ℝ) t y)))⟫
        = (WithLp.toLp 2 (Φ₂ (Fin.cons (α := fun _ => ℝ) t y))) i0 := hrep.symm
      _ = Φ₂ (Fin.cons (α := fun _ => ℝ) t y) i0 := rfl
      _ = Fin.cons (α := fun _ => ℝ) t y (eFin.symm i0) := by
          simp [Φ₂, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      _ = t := by
          have : eFin.symm i0 = 0 := eFin.symm_apply_eq.2 heFin0.symm
          rw [this]; rfl
  -- Define `F (t, y) := K.indicator φM (T (t, y))` on `ℝ × (Fin m → ℝ)`.
  set F : ℝ × (Fin m → ℝ) → ℝ := fun z => K.indicator φM (T z)
  have hFm : Measurable F := (hφM_meas.indicator hKc.measurableSet).comp T.measurable
  have hFlc : IsLogConcave F := by
    have hKφM : IsLogConcave (K.indicator φM) := hφM_lc.indicator_convex hKconv
    refine ⟨fun z => hKφM.nonneg (T z), fun p₁ p₂ a₁ a₂ ha₁ ha₂ hab => ?_⟩
    dsimp only [F]
    rw [hT_affine p₁ p₂ a₁ a₂ hab]
    exact hKφM.le ha₁ ha₂ hab
  -- Every slice `y ↦ F (t, y)` is bounded by `M` and supported in a bounded box, hence integrable!
  have hslice_int : ∀ t : ℝ, Integrable (fun y : Fin m → ℝ => F (t, y)) := fun t => by
    set R' : ℝ := (R : ℝ) + ‖x₀‖
    set Box : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Icc (-R') R'
    have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hBox_fin : volume Box < ∞ := by
      rw [volume_pi_pi]
      refine ENNReal.prod_lt_top fun _ _ => ?_
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hdom : Integrable (Box.indicator fun _ : Fin m → ℝ => (M : ℝ)) :=
      (integrableOn_const hBox_fin.ne).integrable_indicator hBox_meas
    refine hdom.mono' (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hFlc.nonneg (t, y))]
    by_cases hyK : T (t, y) ∈ K
    · have hy_box : y ∈ Box := by
        have hnorm_T : ‖T (t, y)‖ ≤ (R : ℝ) := by
          have := hKsub hyK
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hnorm_L : ‖T (t, y) - x₀‖ ≤ R' := by
          have := norm_sub_le (T (t, y)) x₀
          linarith
        have hnorm_iso :
            ‖WithLp.toLp 2 (Φ₂ (Fin.cons (α := fun _ => ℝ) t y))‖ = ‖T (t, y) - x₀‖ := by
          rw [hT_formula, add_sub_cancel_left, b.repr.symm.norm_map]
        intro j _
        rw [Set.mem_Icc, ← abs_le]
        have hcoord_le : |y j| ≤ ‖WithLp.toLp 2 (Φ₂ (Fin.cons (α := fun _ => ℝ) t y))‖ := by
          have h1 := PiLp.norm_apply_le
            (WithLp.toLp 2 (Φ₂ (Fin.cons (α := fun _ => ℝ) t y))) (eFin j.succ)
          have h2 : Φ₂ (Fin.cons (α := fun _ => ℝ) t y) (eFin j.succ) = y j := by
            simp [Φ₂, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
          simpa [h2, Real.norm_eq_abs] using h1
        exact hcoord_le.trans (hnorm_iso.le.trans hnorm_L)
      rw [Set.indicator_of_mem hy_box]
      dsimp only [F]
      rw [Set.indicator_of_mem hyK]
      exact hφM_le_M _
    · dsimp only [F]
      rw [Set.indicator_of_notMem hyK]
      exact Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg M) y
  have hF_int : Integrable F (volume.prod volume) := by
    have hK_φM_int : Integrable (K.indicator φM) := by
      have h1 : IntegrableOn φM K :=
        (hφE_int.integrableOn).mono' hφM_meas.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφM_lc.nonneg x)]
          exact min_le_left _ _)
      exact h1.integrable_indicator hKc.measurableSet
    exact hT_mp.integrable_comp_of_integrable hK_φM_int
  -- Marginal `W(t) = ∫ y, F(t, y)` is log-concave with positive total mass `Z = ∫ x in K, φM x`.
  set W : ℝ → ℝ := fun t => ∫ y : Fin m → ℝ, F (t, y)
  have hW_meas : Measurable W := hFm.stronglyMeasurable.integral_prod_right'.measurable
  have hW_lc : IsLogConcave W := hFlc.integral_snd hFm hslice_int
  set Z : ℝ := ∫ x in K, φM x
  have hZ_eq : ∫ t : ℝ, W t = Z := by
    rw [← integral_prod F hF_int, hT_mp.integral_comp' (g := K.indicator φM),
      integral_indicator hKc.measurableSet]
  have hZ_pos : 0 < Z := by
    have hnn : 0 ≤ Z := setIntegral_nonneg hKc.measurableSet fun x _ => hφM_lc.nonneg x
    refine hnn.lt_of_ne' fun h0 => ?_
    have hae0 : ∀ᵐ x ∂volume.restrict K, φM x = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => hφM_lc.nonneg x)
        ((hφE_int.integrableOn).mono' hφM_meas.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφM_lc.nonneg x)]
          exact min_le_left _ _))).1 (show ∫ x in K, φM x = 0 from h0)
    have hzero : (fun x => (ψ x - A') * φM x) =ᵐ[volume.restrict K] fun _ => (0 : ℝ) :=
      hae0.mono fun x hx => by dsimp only; rw [hx, mul_zero]
    have hg0 : ∫ x in K, (ψ x - A') * φM x = 0 := by
      rw [integral_congr_ae hzero, integral_zero]
    linarith [hKg_pos]
  set w : ℝ → ℝ := fun t => W t / Z
  have hw : IsLogConcaveDensity w := by
    refine ⟨hW_meas.div_const Z, hW_lc.div_const hZ_pos.le, ?_⟩
    rw [integral_div, hZ_eq, div_self hZ_pos.ne']
  -- Build the 1D polynomial `q(t) = pE(x₀ + t • e)` of degree `≤ d`.
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_univariate_restrict_line p hp x₀ e
  have hq_eq : ∀ t : ℝ, q.eval t = pE (x₀ + t • e) := hq_eval
  -- Compare `(ψ - A')` and `(pE^2 - B')` on `K` against their values on the line `x₀ + t • e`.
  have hnear : ∀ (t : ℝ) (y : Fin m → ℝ), T (t, y) ∈ K →
      ψ (T (t, y)) ≤ ψ (x₀ + t • e) + η ∧
        pE (T (t, y)) ^ 2 ≤ q.eval t ^ 2 + η := fun t y hyK => by
    have hdist_lt : dist (T (t, y)) (x₀ + t • e) < δ := by
      have ht_eq := hT_inner_e t y
      rw [dist_eq_norm, show T (t, y) - (x₀ + t • e) = (T (t, y) - x₀) - t • e by abel,
        show (T (t, y) - x₀) - t • e = (T (t, y) - x₀) - ⟪T (t, y) - x₀, e⟫ • e by rw [ht_eq]]
      exact hKtube (T (t, y)) hyK
    have hmem1 : T (t, y) ∈ K₁ := by
      have h0 := hKsub hyK
      rw [Metric.mem_closedBall] at h0 ⊢
      linarith
    have hmem2 : x₀ + t • e ∈ K₁ := by
      have h0 := hKsub hyK
      rw [Metric.mem_closedBall] at h0 ⊢
      have hδ1 : δ ≤ 1 := min_le_left _ _
      calc dist (x₀ + t • e) 0 ≤ dist (x₀ + t • e) (T (t, y)) + dist (T (t, y)) 0 :=
            dist_triangle _ _ _
        _ = dist (T (t, y)) (x₀ + t • e) + dist (T (t, y)) 0 := by rw [dist_comm]
        _ ≤ 1 + (R : ℝ) := by linarith
        _ = (R : ℝ) + 1 := by ring
    have hψ_diff := hδ₁ (T (t, y)) hmem1 (x₀ + t • e) hmem2
      (lt_of_lt_of_le hdist_lt ((min_le_right _ _).trans (min_le_left _ _)))
    have hp2_diff := hδ₂ (T (t, y)) hmem1 (x₀ + t • e) hmem2
      (lt_of_lt_of_le hdist_lt ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at hψ_diff hp2_diff
    change |pE (T (t, y)) ^ 2 - pE (x₀ + t • e) ^ 2| < η at hp2_diff
    rw [abs_lt] at hψ_diff hp2_diff
    rw [hq_eq t]
    exact ⟨by linarith, by linarith⟩
  -- Pull the two positive integrals on `K` through `T` to `w`.
  set ν : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (w t)
  have hν_prob := hw.isProbabilityMeasure
  have hψ_line_int : Integrable (fun t : ℝ => ψ (x₀ + t • e) * W t) := by
    have hW_int : Integrable W := hF_int.integral_prod_left
    refine hW_int.mono'
      (((hψ_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).measurable.mul
        hW_meas).aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ_nonneg _) (hW_lc.nonneg t))]
    exact mul_le_of_le_one_left (hW_lc.nonneg t) (hψ_le_one _)
  have hq2_W_int : Integrable (fun t : ℝ => q.eval t ^ 2 * W t) := by
    have h1 := (integrable_eval_mul_of_isLogConcaveDensity hw (q ^ 2)).const_mul Z
    refine h1.congr (ae_of_all _ fun t => ?_)
    dsimp only [w]
    rw [Polynomial.eval_pow]
    field_simp [hZ_pos.ne']
  have hA_low : A' - η < ν.real {t : ℝ | |q.eval t| ≤ lam * α'} := by
    have h1 : A' * Z < ∫ x in K, ψ x * φM x := by
      have hK_ψφM : IntegrableOn (fun x => ψ x * φM x) K :=
        (hψφ_int.integrableOn).mono' (hψ_cont.measurable.mul hφM_meas).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ_nonneg x) (hφM_lc.nonneg x))]
            exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hψ_nonneg x))
      have hK_φM : IntegrableOn φM K :=
        (hφE_int.integrableOn).mono' hφM_meas.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφM_lc.nonneg x)]
          exact min_le_left _ _)
      have hsplit : ∫ x in K, (ψ x - A') * φM x =
          (∫ x in K, ψ x * φM x) - A' * Z := by
        have heq : (fun x => (ψ x - A') * φM x) = fun x => ψ x * φM x - A' * φM x := by
          funext x; ring
        rw [heq, integral_sub hK_ψφM (hK_φM.const_mul A'), integral_const_mul]
      linarith
    have h2 : ∫ x in K, ψ x * φM x ≤ ∫ t : ℝ, (ψ (x₀ + t • e) + η) * W t := by
      have hpull : ∫ x in K, ψ x * φM x =
          ∫ z : ℝ × (Fin m → ℝ), ψ (T z) * F z ∂(volume.prod volume) := by
        rw [← integral_indicator hKc.measurableSet,
          ← hT_mp.integral_comp' (g := K.indicator fun x => ψ x * φM x)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only [F]
        by_cases hz : T z ∈ K <;> simp [hz]
      have hprod_lhs :
          Integrable (fun z : ℝ × (Fin m → ℝ) => ψ (T z) * F z) (volume.prod volume) := by
        refine hF_int.mono' ((hψ_cont.measurable.comp T.measurable).mul hFm).aestronglyMeasurable
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ_nonneg _) (hFlc.nonneg z))]
        exact mul_le_of_le_one_left (hFlc.nonneg z) (hψ_le_one _)
      have hprod_rhs : Integrable (fun z : ℝ × (Fin m → ℝ) => (ψ (x₀ + z.1 • e) + η) * F z)
          (volume.prod volume) := by
        refine (hF_int.const_mul (1 + η)).mono'
          ((((hψ_cont.comp (continuous_const.add (continuous_fst.smul continuous_const))).add
            continuous_const).measurable.mul hFm).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (add_nonneg (hψ_nonneg _) hη_pos.le) (hFlc.nonneg z))]
        exact mul_le_mul_of_nonneg_right (by linarith [hψ_le_one (x₀ + z.1 • e)]) (hFlc.nonneg z)
      rw [hpull]
      calc ∫ z : ℝ × (Fin m → ℝ), ψ (T z) * F z ∂(volume.prod volume)
          ≤ ∫ z : ℝ × (Fin m → ℝ), (ψ (x₀ + z.1 • e) + η) * F z ∂(volume.prod volume) := by
            refine integral_mono hprod_lhs hprod_rhs fun ⟨t, y⟩ => ?_
            by_cases hyK : T (t, y) ∈ K
            · exact mul_le_mul_of_nonneg_right (hnear t y hyK).1 (hFlc.nonneg (t, y))
            · dsimp only [F]; rw [Set.indicator_of_notMem hyK, mul_zero, mul_zero]
        _ = ∫ t : ℝ, ∫ y : Fin m → ℝ, (ψ (x₀ + t • e) + η) * F (t, y) := integral_prod _ hprod_rhs
        _ = ∫ t : ℝ, (ψ (x₀ + t • e) + η) * W t :=
            integral_congr_ae (ae_of_all _ fun t => integral_const_mul _ _)
    have h3 : ∫ t : ℝ, (ψ (x₀ + t • e) + η) * W t = (∫ t : ℝ, ψ (x₀ + t • e) * W t) + η * Z := by
      have heq : (fun t : ℝ => (ψ (x₀ + t • e) + η) * W t) =
          fun t => ψ (x₀ + t • e) * W t + η * W t := by funext t; ring
      rw [heq, integral_add hψ_line_int (hF_int.integral_prod_left.const_mul η),
        integral_const_mul, hZ_eq]
    have h4 : (∫ t : ℝ, ψ (x₀ + t • e) * W t) / Z ≤ ν.real {t : ℝ | |q.eval t| ≤ lam * α'} := by
      have hset_m : MeasurableSet {t : ℝ | |q.eval t| ≤ lam * α'} :=
        measurableSet_le q.continuous.abs.measurable measurable_const
      have hν_eq : ν.real {t : ℝ | |q.eval t| ≤ lam * α'} =
          ∫ t : ℝ, {t : ℝ | |q.eval t| ≤ lam * α'}.indicator w t := by
        rw [measureReal_def, withDensity_apply _ hset_m]
        have hlint : ∫⁻ t in {t : ℝ | |q.eval t| ≤ lam * α'}, ENNReal.ofReal (w t) =
            ∫⁻ t, ENNReal.ofReal ({t : ℝ | |q.eval t| ≤ lam * α'}.indicator w t) := by
          rw [← lintegral_indicator hset_m]
          refine lintegral_congr fun t => ?_
          by_cases ht : |q.eval t| ≤ lam * α' <;> simp [ht]
        rw [hlint, ← ofReal_integral_eq_lintegral_ofReal (hw.integrable.indicator hset_m)
            (ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => hw.logConcave.nonneg _) t),
          ENNReal.toReal_ofReal (integral_nonneg fun t =>
            Set.indicator_nonneg (fun _ _ => hw.logConcave.nonneg _) t)]
      rw [hν_eq, ← integral_div]
      refine integral_mono (hψ_line_int.div_const Z) (hw.integrable.indicator hset_m) fun t => ?_
      have hle := hψ_le_ind (x₀ + t • e)
      have hmem_iff : |pE (x₀ + t • e)| ≤ lam * α' ↔ |q.eval t| ≤ lam * α' := by rw [hq_eq t]
      by_cases ht : |q.eval t| ≤ lam * α'
      · rw [Set.indicator_of_mem ht, mul_div_assoc]
        exact mul_le_of_le_one_left (hw.logConcave.nonneg t) (hψ_le_one _)
      · have hnot : ¬ |pE (x₀ + t • e)| ≤ lam * α' := fun h => ht (hmem_iff.1 h)
        rw [Set.indicator_of_notMem hnot] at hle
        have hψ0 : ψ (x₀ + t • e) = 0 := le_antisymm hle (hψ_nonneg _)
        rw [Set.indicator_of_notMem ht, hψ0, zero_mul, zero_div]
    have hdiv : A' - η < (∫ t : ℝ, ψ (x₀ + t • e) * W t) / Z := by
      rw [lt_div_iff₀ hZ_pos]
      linarith
    exact lt_of_lt_of_le hdiv h4
  have hB_low : B' - η < ∫ t : ℝ, q.eval t ^ 2 ∂ν := by
    have h1 : B' * Z < ∫ x in K, pE x ^ 2 * φM x := by
      have hK_p2 : IntegrableOn (fun x => pE x ^ 2 * φM x) K :=
        (hpE2_int.integrableOn).mono'
          ((hpE_cont.pow 2).measurable.mul hφM_meas).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hφM_lc.nonneg x))]
            exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
      have hK_φM : IntegrableOn φM K :=
        (hφE_int.integrableOn).mono' hφM_meas.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφM_lc.nonneg x)]
          exact min_le_left _ _)
      have hsplit : ∫ x in K, (pE x ^ 2 - B') * φM x =
          (∫ x in K, pE x ^ 2 * φM x) - B' * Z := by
        have heq : (fun x => (pE x ^ 2 - B') * φM x) = fun x => pE x ^ 2 * φM x - B' * φM x := by
          funext x; ring
        rw [heq, integral_sub hK_p2 (hK_φM.const_mul B'), integral_const_mul]
      linarith
    have h2 : ∫ x in K, pE x ^ 2 * φM x ≤ ∫ t : ℝ, (q.eval t ^ 2 + η) * W t := by
      have hpull : ∫ x in K, pE x ^ 2 * φM x =
          ∫ z : ℝ × (Fin m → ℝ), pE (T z) ^ 2 * F z ∂(volume.prod volume) := by
        rw [← integral_indicator hKc.measurableSet,
          ← hT_mp.integral_comp' (g := K.indicator fun x => pE x ^ 2 * φM x)]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        dsimp only [F]
        by_cases hz : T z ∈ K <;> simp [hz]
      have hK_bound : ∃ C_p2 : ℝ, ∀ x ∈ K₁, pE x ^ 2 ≤ C_p2 := by
        obtain ⟨C_p2, hC_p2⟩ := hK₁c.exists_bound_of_continuousOn (hpE_cont.pow 2).continuousOn
        exact ⟨C_p2, fun x hx =>
          le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hC_p2 x hx)⟩
      obtain ⟨C_p2, hC_p2⟩ := hK_bound
      have hprod_lhs : Integrable (fun z : ℝ × (Fin m → ℝ) => pE (T z) ^ 2 * F z)
          (volume.prod volume) := by
        refine (hF_int.const_mul (max C_p2 0)).mono'
          (((hpE_cont.pow 2).measurable.comp T.measurable).mul hFm).aestronglyMeasurable
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hFlc.nonneg z))]
        by_cases hzK : T z ∈ K
        · have hz1 : T z ∈ K₁ := by
            have := hKsub hzK
            rw [Metric.mem_closedBall] at this ⊢
            linarith
          exact mul_le_mul_of_nonneg_right ((hC_p2 _ hz1).trans (le_max_left _ _)) (hFlc.nonneg z)
        · dsimp only [F]; rw [Set.indicator_of_notMem hzK, mul_zero, mul_zero]
      have hprod_rhs : Integrable (fun z : ℝ × (Fin m → ℝ) => (q.eval z.1 ^ 2 + η) * F z)
          (volume.prod volume) := by
        refine (hF_int.const_mul (max C_p2 0 + η)).mono'
          ((((q.continuous.pow 2).comp continuous_fst).add continuous_const).measurable.mul
            hFm).aestronglyMeasurable (ae_of_all _ fun ⟨t, y⟩ => ?_)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) hη_pos.le) (hFlc.nonneg (t, y)))]
        by_cases hyK : T (t, y) ∈ K
        · have hdist_lt : dist (T (t, y)) (x₀ + t • e) < δ := by
            have ht_eq := hT_inner_e t y
            rw [dist_eq_norm, show T (t, y) - (x₀ + t • e) = (T (t, y) - x₀) - t • e by abel,
              show (T (t, y) - x₀) - t • e = (T (t, y) - x₀) - ⟪T (t, y) - x₀, e⟫ • e by rw [ht_eq]]
            exact hKtube (T (t, y)) hyK
          have hmem2 : x₀ + t • e ∈ K₁ := by
            have h0 := hKsub hyK
            rw [Metric.mem_closedBall] at h0 ⊢
            have hδ1 : δ ≤ 1 := min_le_left _ _
            calc dist (x₀ + t • e) 0 ≤ dist (x₀ + t • e) (T (t, y)) + dist (T (t, y)) 0 :=
                  dist_triangle _ _ _
              _ = dist (T (t, y)) (x₀ + t • e) + dist (T (t, y)) 0 := by rw [dist_comm]
              _ ≤ 1 + (R : ℝ) := by linarith
              _ = (R : ℝ) + 1 := by ring
          rw [hq_eq t]
          exact mul_le_mul_of_nonneg_right
            (by linarith [hC_p2 _ hmem2, le_max_left C_p2 0]) (hFlc.nonneg (t, y))
        · dsimp only [F]; rw [Set.indicator_of_notMem hyK, mul_zero, mul_zero]
      rw [hpull]
      calc ∫ z : ℝ × (Fin m → ℝ), pE (T z) ^ 2 * F z ∂(volume.prod volume)
          ≤ ∫ z : ℝ × (Fin m → ℝ), (q.eval z.1 ^ 2 + η) * F z ∂(volume.prod volume) := by
            refine integral_mono hprod_lhs hprod_rhs fun ⟨t, y⟩ => ?_
            by_cases hyK : T (t, y) ∈ K
            · exact mul_le_mul_of_nonneg_right (hnear t y hyK).2 (hFlc.nonneg (t, y))
            · dsimp only [F]; rw [Set.indicator_of_notMem hyK, mul_zero, mul_zero]
        _ = ∫ t : ℝ, ∫ y : Fin m → ℝ, (q.eval t ^ 2 + η) * F (t, y) := integral_prod _ hprod_rhs
        _ = ∫ t : ℝ, (q.eval t ^ 2 + η) * W t :=
            integral_congr_ae (ae_of_all _ fun t => integral_const_mul _ _)
    have h3 : ∫ t : ℝ, (q.eval t ^ 2 + η) * W t = (∫ t : ℝ, q.eval t ^ 2 * W t) + η * Z := by
      have heq : (fun t : ℝ => (q.eval t ^ 2 + η) * W t) =
          fun t => q.eval t ^ 2 * W t + η * W t := by funext t; ring
      rw [heq, integral_add hq2_W_int (hF_int.integral_prod_left.const_mul η),
        integral_const_mul, hZ_eq]
    have hν_int_eq : ∫ t : ℝ, q.eval t ^ 2 ∂ν = (∫ t : ℝ, q.eval t ^ 2 * W t) / Z := by
      rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hw.logConcave.nonneg t), smul_eq_mul]
      dsimp only [w]
      ring
    rw [hν_int_eq, lt_div_iff₀ hZ_pos]
    linarith
  -- Apply the 1D log-concave Carbery–Wright inequality to `(w, q)` and reach a contradiction!
  have hlam0 : 0 ≤ lam := by linarith
  have hcw0 : (0 : ℝ) ≤ carberyWrightConst := carberyWrightConst_pos.le
  have h1d := measureReal_abs_eval_le_mul_rpow_of_isLogConcaveDensity hw hd hq_deg
    (mul_nonneg hlam0 hα'_pos.le)
  have hL2_q_pos : 0 < ∫ t : ℝ, q.eval t ^ 2 ∂ν := lt_trans (by linarith) hB_low
  have hsqrt_le : √(B' - η) ≤ √(∫ t : ℝ, q.eval t ^ 2 ∂ν) := Real.sqrt_le_sqrt hB_low.le
  have hS_pos : 0 < √(∫ t : ℝ, q.eval t ^ 2 ∂ν) := Real.sqrt_pos.2 hL2_q_pos
  have hdiv_le : lam * α' / √(∫ t : ℝ, q.eval t ^ 2 ∂ν) ≤ lam * α' / √(B' - η) :=
    div_le_div_of_nonneg_left (mul_nonneg hlam0 hα'_pos.le)
      (Real.sqrt_pos.2 (by linarith)) hsqrt_le
  have hcw_1d : ν.real {t : ℝ | |q.eval t| ≤ lam * α'} ≤
      carberyWrightConst * (d : ℝ) * (lam * α' / √(B' - η)) ^ (1 / (d : ℝ)) := by
    have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hS_pos _)).2 h1d
    rw [mul_div_assoc, ← Real.div_rpow (mul_nonneg hlam0 hα'_pos.le) hS_pos.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (mul_nonneg hlam0 hα'_pos.le) hS_pos.le) hdiv_le
        (by positivity))
      (mul_nonneg hcw0 (Nat.cast_nonneg d)))
  linarith

end HyperplaneLocalization

/-! ### Multivariate log-concave Carbery–Wright anti-concentration inequalities -/

section MultivariateCarberyWright

/-- **Multivariate log-concave Carbery–Wright anti-concentration (`L²`-normalized form)**:
for any finite type `ι`, any log-concave probability density `φ` on `ι → ℝ` with associated
probability measure `μ = volume.withDensity (ENNReal.ofReal ∘ φ)`, any multivariate polynomial `p`
of total degree at most `d` (`1 ≤ d`) with positive `L²` norm, and any `ε ≥ 0`,
`μ.real {x | |p(x)| ≤ ε * √(∫ y, p(y) ^ 2 ∂μ)} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_le_of_isLogConcaveDensity_mv {ι : Type*} [Fintype ι]
    {φ : (ι → ℝ) → ℝ} (hφ : IsLogConcaveDensity φ) {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hL2 : 0 < ∫ x, MvPolynomial.eval x p ^ 2 ∂(volume.withDensity fun x => ENNReal.ofReal (φ x))) :
    let μ := volume.withDensity fun x => ENNReal.ofReal (φ x)
    μ.real {x | |MvPolynomial.eval x p| ≤ ε * √(∫ y, MvPolynomial.eval y p ^ 2 ∂μ)} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  intro μ
  have := hφ.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard0 | hcard_pos
  · -- Degenerate 0-dimensional case: `ι` is empty, so `p` is constant.
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard0
    let x₀ : ι → ℝ := isEmptyElim
    have hx_eq : ∀ x : ι → ℝ, x = x₀ := fun x => funext fun i => isEmptyElim i
    have hconst : ∀ x : ι → ℝ, MvPolynomial.eval x p = MvPolynomial.eval x₀ p := fun x => by
      rw [hx_eq x]
    have hL2_val : ∫ y, MvPolynomial.eval y p ^ 2 ∂μ = MvPolynomial.eval x₀ p ^ 2 := by
      simp_rw [hconst]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hc_pos : 0 < |MvPolynomial.eval x₀ p| := by
      rw [hL2_val] at hL2
      exact abs_pos.2 (fun h0 => by rw [h0, zero_pow two_ne_zero] at hL2; exact lt_irrefl 0 hL2)
    have hsqrt_val : √(∫ y, MvPolynomial.eval y p ^ 2 ∂μ) = |MvPolynomial.eval x₀ p| := by
      rw [hL2_val, Real.sqrt_sq_eq_abs]
    rw [hsqrt_val]
    have hcw1 : (1 : ℝ) ≤ carberyWrightConst := by norm_num [carberyWrightConst]
    by_cases hε1 : ε < 1
    · have hemp : {x : ι → ℝ | |MvPolynomial.eval x p| ≤ ε * |MvPolynomial.eval x₀ p|} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hconst x]
        nlinarith
      rw [hemp, measureReal_empty]
      exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg d)) (Real.rpow_nonneg hε _)
    · push Not at hε1
      have h1 : (1 : ℝ) ≤ carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.2 hd
        have he1 : (1 : ℝ) ≤ ε ^ (1 / (d : ℝ)) := Real.one_le_rpow hε1 (by positivity)
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by gcongr
      exact measureReal_le_one.trans h1
  · -- Positive dimension `n = Fintype.card ι ≥ 1`: transfer along `e : ι ≃ Fin n`.
    set n := Fintype.card ι
    let e : ι ≃ Fin n := Fintype.equivFin ι
    let Ψ : (ι → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
    have hΨ_mp : MeasurePreserving Ψ volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e
    have hΨ_symm_mp : MeasurePreserving Ψ.symm volume volume := hΨ_mp.symm
    let φn : (Fin n → ℝ) → ℝ := fun z => φ (Ψ.symm z)
    have hφn : IsLogConcaveDensity φn := by
      refine ⟨hφ.measurable.comp Ψ.symm.measurable,
        ⟨fun z => hφ.logConcave.nonneg _, fun z₁ z₂ a b ha hb hab => ?_⟩,
        (hΨ_symm_mp.integral_comp' (g := φ)).trans hφ.integral_eq_one⟩
      have hlin : Ψ.symm (a • z₁ + b • z₂) = a • Ψ.symm z₁ + b • Ψ.symm z₂ := by
        funext i; simp [Ψ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      dsimp only [φn]
      rw [hlin]
      exact hφ.logConcave.le ha hb hab
    let pn : MvPolynomial (Fin n) ℝ := MvPolynomial.rename e p
    have hpn_deg : pn.totalDegree ≤ d := (MvPolynomial.totalDegree_rename_le e p).trans hp
    have hpn_eval : ∀ z : Fin n → ℝ, MvPolynomial.eval z pn = MvPolynomial.eval (Ψ.symm z) p :=
      fun z => by
        rw [MvPolynomial.eval_rename]
        rfl
    set μn : Measure (Fin n → ℝ) := volume.withDensity fun z => ENNReal.ofReal (φn z)
    have hμ_map : μn.map Ψ.symm = μ := by
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply Ψ.symm.measurable hs, withDensity_apply _ (Ψ.symm.measurable hs),
        withDensity_apply _ hs]
      rw [← lintegral_indicator (Ψ.symm.measurable hs), ← lintegral_indicator hs]
      have hcomp := hΨ_symm_mp.lintegral_comp_emb Ψ.symm.measurableEmbedding
        (s.indicator fun x => ENNReal.ofReal (φ x))
      refine Eq.trans ?_ hcomp
      refine lintegral_congr fun z => ?_
      by_cases hz : Ψ.symm z ∈ s <;> simp [hz, φn]
    have hL2_eq : ∫ z, MvPolynomial.eval z pn ^ 2 ∂μn = ∫ x, MvPolynomial.eval x p ^ 2 ∂μ := by
      rw [← hμ_map, integral_map (f := fun x : ι → ℝ => MvPolynomial.eval x p ^ 2)
        Ψ.symm.measurable.aemeasurable
        ((continuous_mvPolynomial_eval p).pow 2).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [hpn_eval])
    have hset_eq : μ.real {x | |MvPolynomial.eval x p| ≤ ε * √(∫ y, MvPolynomial.eval y p ^ 2 ∂μ)} =
        μn.real {z | |MvPolynomial.eval z pn| ≤ ε * √(∫ y, MvPolynomial.eval y pn ^ 2 ∂μn)} := by
      rw [← hL2_eq, ← hμ_map, map_measureReal_apply Ψ.symm.measurable
        (measurableSet_le (continuous_mvPolynomial_eval p).abs.measurable measurable_const)]
      congr 1
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hpn_eval]
    rw [hset_eq]
    exact carberyWright_fin_pos hcard_pos hφn hd hpn_deg hε (hL2_eq.symm ▸ hL2)

/-- **Multivariate log-concave Carbery–Wright anti-concentration inequality (variance-normalized,
arbitrary shift `t : ℝ`)**: for any finite type `ι`, any log-concave probability density `φ` on
`ι → ℝ` with measure `μ = volume.withDensity (ENNReal.ofReal ∘ φ)`, any polynomial `p` of total
degree at most `d` (`1 ≤ d`) with `0 < Var[p; μ]`, any `t : ℝ`, and any `ε ≥ 0`,
`μ.real {x | |p(x) - t| ≤ ε * √(Var[p; μ])} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_sub_le_sqrt_variance_of_isLogConcaveDensity {ι : Type*} [Fintype ι]
    {φ : (ι → ℝ) → ℝ} (hφ : IsLogConcaveDensity φ) {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : ι → ℝ => MvPolynomial.eval x p;
      volume.withDensity fun x => ENNReal.ofReal (φ x)]) :
    let μ := volume.withDensity fun x => ENNReal.ofReal (φ x)
    μ.real {x | |MvPolynomial.eval x p - t| ≤ ε * √(Var[fun y => MvPolynomial.eval y p; μ])} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  intro μ
  have := hφ.isProbabilityMeasure
  have hp_mem2 : MemLp (fun x : ι → ℝ => MvPolynomial.eval x p) 2 μ :=
    memLp_eval_of_isLogConcaveDensity hφ p (by norm_num)
  have hp_int : Integrable (fun x : ι → ℝ => MvPolynomial.eval x p) μ :=
    hp_mem2.integrable one_le_two
  set m := ∫ y, MvPolynomial.eval y p ∂μ
  set q : MvPolynomial ι ℝ := p - MvPolynomial.C t
  have hq_deg : q.totalDegree ≤ d := by
    dsimp only [q]
    rw [sub_eq_add_neg, ← map_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le hp ?_)
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le d
  have hq_eval : ∀ x : ι → ℝ, MvPolynomial.eval x q = MvPolynomial.eval x p - t := fun x => by
    simp [q]
  have hvar_le : Var[fun y => MvPolynomial.eval y p; μ] ≤ ∫ y, MvPolynomial.eval y q ^ 2 ∂μ := by
    rw [variance_eq_integral hp_mem2.aemeasurable]
    have hdiff_int : Integrable (fun y => (MvPolynomial.eval y p - m) ^ 2) μ :=
      (hp_mem2.sub (memLp_const m)).integrable_sq
    have hcross_int : Integrable (fun y => 2 * (m - t) * (MvPolynomial.eval y p - m)) μ :=
      (hp_int.sub (integrable_const m)).const_mul _
    have hcross_zero : ∫ y, 2 * (m - t) * (MvPolynomial.eval y p - m) ∂μ = 0 := by
      rw [integral_const_mul, integral_sub hp_int (integrable_const m), integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
    have hexpand : ∫ y, MvPolynomial.eval y q ^ 2 ∂μ =
        (∫ y, (MvPolynomial.eval y p - m) ^ 2 ∂μ) + (m - t) ^ 2 := by
      have heq : (fun y => MvPolynomial.eval y q ^ 2) = fun y =>
          ((MvPolynomial.eval y p - m) ^ 2 + 2 * (m - t) * (MvPolynomial.eval y p - m)) +
            (m - t) ^ 2 := by
        funext y; rw [hq_eval]; ring
      rw [heq, integral_add
        (f := fun y => (MvPolynomial.eval y p - m) ^ 2 + 2 * (m - t) * (MvPolynomial.eval y p - m))
        (g := fun _ => (m - t) ^ 2) (hdiff_int.add hcross_int) (integrable_const _),
        integral_add hdiff_int hcross_int, hcross_zero, add_zero, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [hexpand]
    linarith [sq_nonneg (m - t)]
  have hL2_pos : 0 < ∫ y, MvPolynomial.eval y q ^ 2 ∂μ := lt_of_lt_of_le hvar hvar_le
  have hsub : {x : ι → ℝ | |MvPolynomial.eval x p - t| ≤
        ε * √(Var[fun y => MvPolynomial.eval y p; μ])} ⊆
      {x : ι → ℝ | |MvPolynomial.eval x q| ≤ ε * √(∫ y, MvPolynomial.eval y q ^ 2 ∂μ)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hq_eval x]
    exact hx.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar_le) hε)
  exact (measureReal_mono hsub).trans
    (measureReal_abs_eval_le_of_isLogConcaveDensity_mv hφ hd hq_deg hε hL2_pos)

/-- **Multivariate log-concave Carbery–Wright anti-concentration inequality (variance-normalized)**:
for any finite type `ι`, any log-concave probability density `φ` on `ι → ℝ` with measure
`μ = volume.withDensity (ENNReal.ofReal ∘ φ)`, any polynomial `p` of total degree at most `d`
(`1 ≤ d`) with `0 < Var[p; μ]`, and any `ε ≥ 0`,
`μ.real {x | |p(x)| ≤ ε * √(Var[p; μ])} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_le_sqrt_variance_of_isLogConcaveDensity {ι : Type*} [Fintype ι]
    {φ : (ι → ℝ) → ℝ} (hφ : IsLogConcaveDensity φ) {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : ι → ℝ => MvPolynomial.eval x p;
      volume.withDensity fun x => ENNReal.ofReal (φ x)]) :
    let μ := volume.withDensity fun x => ENNReal.ofReal (φ x)
    μ.real {x | |MvPolynomial.eval x p| ≤ ε * √(Var[fun y => MvPolynomial.eval y p; μ])} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  simpa only [sub_zero] using
    measureReal_abs_eval_sub_le_sqrt_variance_of_isLogConcaveDensity hφ hd hp 0 hε hvar

/-- **Lévy concentration bound for multivariate log-concave polynomials**: under any log-concave
probability density `φ` on `ι → ℝ`,
`levyConcentration (eval · p) μ (ε * √(Var[p; μ])) ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem levyConcentration_eval_le_of_isLogConcaveDensity {ι : Type*} [Fintype ι]
    {φ : (ι → ℝ) → ℝ} (hφ : IsLogConcaveDensity φ) {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : ι → ℝ => MvPolynomial.eval x p;
      volume.withDensity fun x => ENNReal.ofReal (φ x)]) :
    let μ := volume.withDensity fun x => ENNReal.ofReal (φ x)
    levyConcentration (fun x => MvPolynomial.eval x p) μ
        (ε * √(Var[fun y => MvPolynomial.eval y p; μ])) ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) :=
  levyConcentration_le fun t =>
    measureReal_abs_eval_sub_le_sqrt_variance_of_isLogConcaveDensity hφ hd hp t hε hvar

end MultivariateCarberyWright

/-! ### Product log-concave and Gaussian Carbery–Wright inequalities -/

section ProductAndGaussian

variable {ι : Type*} [Fintype ι]

/-- **Product log-concave Carbery–Wright anti-concentration inequality (`L²`-normalized)**:
if `w i` is a 1D log-concave probability density for each `i : ι` and
`μ = Measure.pi fun i => volume.withDensity (ENNReal.ofReal ∘ w i)`, then for any polynomial `p`
of total degree at most `d` (`1 ≤ d`) with positive `L²` norm and any `ε ≥ 0`,
`μ.real {x | |p(x)| ≤ ε * √(∫ y, p(y) ^ 2 ∂μ)} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_le_pi_of_isLogConcaveDensity {w : ι → ℝ → ℝ}
    (hw : ∀ i, IsLogConcaveDensity (w i)) {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hL2 : 0 < ∫ x, MvPolynomial.eval x p ^ 2 ∂Measure.pi
      fun i => volume.withDensity fun t => ENNReal.ofReal (w i t)) :
    let μ := Measure.pi fun i => volume.withDensity fun t => ENNReal.ofReal (w i t)
    μ.real {x | |MvPolynomial.eval x p| ≤ ε * √(∫ y, MvPolynomial.eval y p ^ 2 ∂μ)} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have hpi := pi_withDensity_eq_withDensity_prod (fun i => (hw i).measurable)
    (fun i s => (hw i).logConcave.nonneg s)
  have hlc := isLogConcaveDensity_pi hw
  simpa only [hpi] using
    measureReal_abs_eval_le_of_isLogConcaveDensity_mv hlc hd hp hε (hpi ▸ hL2)

/-- **Product log-concave Carbery–Wright anti-concentration inequality (variance-normalized,
arbitrary shift `t : ℝ`)**: under a finite product `μ` of one-dimensional log-concave probability
measures,
`μ.real {x | |p(x) - t| ≤ ε * √(Var[p; μ])} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_sub_le_sqrt_variance_pi_of_isLogConcaveDensity {w : ι → ℝ → ℝ}
    (hw : ∀ i, IsLogConcaveDensity (w i)) {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : ι → ℝ => MvPolynomial.eval x p;
      Measure.pi fun i => volume.withDensity fun s => ENNReal.ofReal (w i s)]) :
    let μ := Measure.pi fun i => volume.withDensity fun s => ENNReal.ofReal (w i s)
    μ.real {x | |MvPolynomial.eval x p - t| ≤ ε * √(Var[fun y => MvPolynomial.eval y p; μ])} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have hpi := pi_withDensity_eq_withDensity_prod (fun i => (hw i).measurable)
    (fun i s => (hw i).logConcave.nonneg s)
  have hlc := isLogConcaveDensity_pi hw
  simpa only [hpi] using
    measureReal_abs_eval_sub_le_sqrt_variance_of_isLogConcaveDensity hlc hd hp t hε (hpi ▸ hvar)

/-- **Product log-concave Carbery–Wright anti-concentration inequality (variance-normalized)**:
under a finite product `μ` of one-dimensional log-concave probability measures,
`μ.real {x | |p(x)| ≤ ε * √(Var[p; μ])} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_le_sqrt_variance_pi_of_isLogConcaveDensity {w : ι → ℝ → ℝ}
    (hw : ∀ i, IsLogConcaveDensity (w i)) {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : ι → ℝ => MvPolynomial.eval x p;
      Measure.pi fun i => volume.withDensity fun s => ENNReal.ofReal (w i s)]) :
    let μ := Measure.pi fun i => volume.withDensity fun s => ENNReal.ofReal (w i s)
    μ.real {x | |MvPolynomial.eval x p| ≤ ε * √(Var[fun y => MvPolynomial.eval y p; μ])} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  simpa only [sub_zero] using
    measureReal_abs_eval_sub_le_sqrt_variance_pi_of_isLogConcaveDensity hw hd hp 0 hε hvar

/-- **Gaussian Carbery–Wright anti-concentration inequality (`L²`-normalized)**: under independent
standard Gaussian coordinates `γⁿ = Measure.pi fun _ : ι => gaussianReal 0 1`,
`γⁿ.real {x | |p(x)| ≤ ε * √(∫ y, p(y) ^ 2 ∂γⁿ)} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_le_pi_gaussianReal {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hL2 : 0 < ∫ x, MvPolynomial.eval x p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1) :
    let γ := Measure.pi fun _ : ι => gaussianReal 0 1
    γ.real {x | |MvPolynomial.eval x p| ≤ ε * √(∫ y, MvPolynomial.eval y p ^ 2 ∂γ)} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have hpi := pi_gaussianReal_eq_withDensity (ι := ι)
  have hlc : IsLogConcaveDensity (fun x : ι → ℝ => ∏ i : ι, gaussianPDFReal 0 1 (x i)) :=
    isLogConcaveDensity_pi fun _ => isLogConcaveDensity_gaussianPDFReal 0 one_ne_zero
  simpa only [hpi] using
    measureReal_abs_eval_le_of_isLogConcaveDensity_mv hlc hd hp hε (hpi ▸ hL2)

/-- **Gaussian Carbery–Wright anti-concentration inequality (variance-normalized, arbitrary shift
`t : ℝ`)**: under independent standard Gaussian coordinates `γⁿ`,
`γⁿ.real {x | |p(x) - t| ≤ ε * √(Var[p; γⁿ])} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_sub_le_sqrt_variance_pi_gaussianReal {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : ι → ℝ => MvPolynomial.eval x p;
      Measure.pi fun _ : ι => gaussianReal 0 1]) :
    let γ := Measure.pi fun _ : ι => gaussianReal 0 1
    γ.real {x | |MvPolynomial.eval x p - t| ≤ ε * √(Var[fun y => MvPolynomial.eval y p; γ])} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  have hpi := pi_gaussianReal_eq_withDensity (ι := ι)
  have hlc : IsLogConcaveDensity (fun x : ι → ℝ => ∏ i : ι, gaussianPDFReal 0 1 (x i)) :=
    isLogConcaveDensity_pi fun _ => isLogConcaveDensity_gaussianPDFReal 0 one_ne_zero
  simpa only [hpi] using
    measureReal_abs_eval_sub_le_sqrt_variance_of_isLogConcaveDensity hlc hd hp t hε (hpi ▸ hvar)

/-- **Gaussian Carbery–Wright anti-concentration inequality (variance-normalized)**: under
independent standard Gaussian coordinates `γⁿ`,
`γⁿ.real {x | |p(x)| ≤ ε * √(Var[p; γⁿ])} ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_le_sqrt_variance_pi_gaussianReal {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : ι → ℝ => MvPolynomial.eval x p;
      Measure.pi fun _ : ι => gaussianReal 0 1]) :
    let γ := Measure.pi fun _ : ι => gaussianReal 0 1
    γ.real {x | |MvPolynomial.eval x p| ≤ ε * √(Var[fun y => MvPolynomial.eval y p; γ])} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  simpa only [sub_zero] using
    measureReal_abs_eval_sub_le_sqrt_variance_pi_gaussianReal hd hp 0 hε hvar

/-- **Gaussian Carbery–Wright anti-concentration on `EuclideanSpace ℝ ι`**: under
`stdGaussian (EuclideanSpace ℝ ι)`,
`Pr[|p(x) - t| ≤ ε * √(Var[p])] ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_sub_le_sqrt_variance_stdGaussian {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (WithLp.ofLp x) p;
      stdGaussian (EuclideanSpace ℝ ι)]) :
    let γ := stdGaussian (EuclideanSpace ℝ ι)
    γ.real {x | |MvPolynomial.eval (WithLp.ofLp x) p - t| ≤
        ε * √(Var[fun y => MvPolynomial.eval (WithLp.ofLp y) p; γ])} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  intro γ
  have hmp := measurePreserving_toLp_pi_gaussianReal ι
  set γ_pi : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  have hcont : Continuous fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (WithLp.ofLp x) p :=
    (continuous_mvPolynomial_eval p).comp (PiLp.continuous_ofLp 2 _)
  have hvar_eq : Var[fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (WithLp.ofLp x) p; γ] =
      Var[fun x : ι → ℝ => MvPolynomial.eval x p; γ_pi] := by
    have hmean : ∫ x, MvPolynomial.eval (WithLp.ofLp x) p ∂γ =
        ∫ x, MvPolynomial.eval x p ∂γ_pi := by
      dsimp only [γ, γ_pi]
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hcont.aestronglyMeasurable]
    rw [variance_eq_integral hcont.aemeasurable,
      variance_eq_integral (continuous_mvPolynomial_eval p).aemeasurable, hmean]
    dsimp only [γ, γ_pi]
    rw [← hmp.map_eq, integral_map (f := fun x : EuclideanSpace ℝ ι =>
        (MvPolynomial.eval (WithLp.ofLp x) p - ∫ x, MvPolynomial.eval x p ∂γ_pi) ^ 2)
      hmp.measurable.aemeasurable ((hcont.sub continuous_const).pow 2).aestronglyMeasurable]
  have hmeas_set : MeasurableSet {x : EuclideanSpace ℝ ι |
      |MvPolynomial.eval (WithLp.ofLp x) p - t| ≤
        ε * √(Var[fun y => MvPolynomial.eval (WithLp.ofLp y) p; γ])} :=
    measurableSet_le (hcont.sub continuous_const).abs.measurable measurable_const
  have hreal_eq := measureReal_pi_gaussianReal_eq hmeas_set
  rw [← hreal_eq, hvar_eq]
  exact measureReal_abs_eval_sub_le_sqrt_variance_pi_gaussianReal hd hp t hε (hvar_eq ▸ hvar)

/-- **Gaussian Carbery–Wright anti-concentration on `EuclideanSpace ℝ ι` (unshifted)**:
`Pr[|p(x)| ≤ ε * √(Var[p])] ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_le_sqrt_variance_stdGaussian {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (WithLp.ofLp x) p;
      stdGaussian (EuclideanSpace ℝ ι)]) :
    let γ := stdGaussian (EuclideanSpace ℝ ι)
    γ.real {x | |MvPolynomial.eval (WithLp.ofLp x) p| ≤
        ε * √(Var[fun y => MvPolynomial.eval (WithLp.ofLp y) p; γ])} ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  simpa only [sub_zero] using
    measureReal_abs_eval_sub_le_sqrt_variance_stdGaussian hd hp 0 hε hvar

/-- **`L^q`-normalized Gaussian Carbery–Wright anti-concentration (`q ≥ 2`)**: combining Gaussian
hypercontractivity (`‖p‖_q ≤ √(q - 1) ^ d * ‖p‖_2`) with the `L²`-normalized Carbery–Wright
inequality yields
`Pr[|p(x)| ≤ ε * ‖p‖_q] ≤ carberyWrightConst * √(q - 1) * d * ε ^ (1 / d)`. -/
theorem measureReal_abs_eval_le_rpow_pi_gaussianReal {d : ℕ} (hd : 1 ≤ d)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) {q : ℝ} (hq : 2 ≤ q) {ε : ℝ} (hε : 0 ≤ ε)
    (hL2 : 0 < ∫ x, MvPolynomial.eval x p ^ 2 ∂Measure.pi fun _ : ι => gaussianReal 0 1) :
    let γ := Measure.pi fun _ : ι => gaussianReal 0 1
    γ.real {x | |MvPolynomial.eval x p| ≤
        ε * (∫ y, |MvPolynomial.eval y p| ^ q ∂γ) ^ (1 / q)} ≤
      carberyWrightConst * √(q - 1) * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  intro γ
  have hhyp := rpow_integral_abs_eval_rpow_le_pi_gaussianReal hp hq
  have hsub : {x : ι → ℝ | |MvPolynomial.eval x p| ≤
        ε * (∫ y, |MvPolynomial.eval y p| ^ q ∂γ) ^ (1 / q)} ⊆
      {x : ι → ℝ | |MvPolynomial.eval x p| ≤
        (ε * √(q - 1) ^ d) * √(∫ y, MvPolynomial.eval y p ^ 2 ∂γ)} := fun x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.trans ((mul_le_mul_of_nonneg_left hhyp hε).trans_eq (mul_assoc _ _ _).symm)
  have hcw := measureReal_abs_eval_le_pi_gaussianReal hd hp (ε := ε * √(q - 1) ^ d)
    (mul_nonneg hε (pow_nonneg (Real.sqrt_nonneg _) d)) hL2
  refine (measureReal_mono hsub).trans (hcw.trans_eq ?_)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Real.mul_rpow hε (pow_nonneg (Real.sqrt_nonneg _) d),
    show (1 / (d : ℝ)) = ((d : ℝ))⁻¹ by rw [one_div],
    Real.pow_rpow_inv_natCast (Real.sqrt_nonneg _) (by omega)]
  ring

/-- **Lévy concentration bound for product log-concave polynomials**:
`levyConcentration (eval · p) μ (ε * √(Var[p; μ])) ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem levyConcentration_eval_le_pi_of_isLogConcaveDensity {w : ι → ℝ → ℝ}
    (hw : ∀ i, IsLogConcaveDensity (w i)) {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : ι → ℝ => MvPolynomial.eval x p;
      Measure.pi fun i => volume.withDensity fun s => ENNReal.ofReal (w i s)]) :
    let μ := Measure.pi fun i => volume.withDensity fun s => ENNReal.ofReal (w i s)
    levyConcentration (fun x => MvPolynomial.eval x p) μ
        (ε * √(Var[fun y => MvPolynomial.eval y p; μ])) ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) :=
  levyConcentration_le fun t =>
    measureReal_abs_eval_sub_le_sqrt_variance_pi_of_isLogConcaveDensity hw hd hp t hε hvar

/-- **Lévy concentration bound for Gaussian polynomials (`Measure.pi`)**:
`levyConcentration (eval · p) γⁿ (ε * √(Var[p; γⁿ])) ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem levyConcentration_eval_le_pi_gaussianReal {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : ι → ℝ => MvPolynomial.eval x p;
      Measure.pi fun _ : ι => gaussianReal 0 1]) :
    let γ := Measure.pi fun _ : ι => gaussianReal 0 1
    levyConcentration (fun x => MvPolynomial.eval x p) γ
        (ε * √(Var[fun y => MvPolynomial.eval y p; γ])) ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) :=
  levyConcentration_le fun t =>
    measureReal_abs_eval_sub_le_sqrt_variance_pi_gaussianReal hd hp t hε hvar

/-- **Lévy concentration bound for Gaussian polynomials (`stdGaussian`)**:
`levyConcentration (eval · p) γ (ε * √(Var[p; γ])) ≤ carberyWrightConst * d * ε ^ (1 / d)`. -/
theorem levyConcentration_eval_le_stdGaussian {d : ℕ} (hd : 1 ≤ d) {p : MvPolynomial ι ℝ}
    (hp : p.totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε)
    (hvar : 0 < Var[fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (WithLp.ofLp x) p;
      stdGaussian (EuclideanSpace ℝ ι)]) :
    let γ := stdGaussian (EuclideanSpace ℝ ι)
    levyConcentration (fun x => MvPolynomial.eval (WithLp.ofLp x) p) γ
        (ε * √(Var[fun y => MvPolynomial.eval (WithLp.ofLp y) p; γ])) ≤
      carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) :=
  levyConcentration_le fun t =>
    measureReal_abs_eval_sub_le_sqrt_variance_stdGaussian hd hp t hε hvar

end ProductAndGaussian

/-! ### Concrete non-vacuity examples -/

section NonVacuityExamples

/-- **Non-vacuity example 1 (Gaussian linear form, `d = 1`)**: for any nonzero vector `a : ι → ℝ`
and shift `b : ℝ`, the affine linear polynomial `p(x) = ∑ i, a i * x i + b` has positive variance
`a ⬝ᵥ a > 0` under `γⁿ`, satisfying the degree-`1` Gaussian Carbery–Wright bound. -/
theorem example_gaussian_linearForm_carberyWright {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : a ≠ 0)
    (b : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    let γ := Measure.pi fun _ : ι => gaussianReal 0 1
    let p : MvPolynomial ι ℝ := (∑ i : ι, MvPolynomial.C (a i) * MvPolynomial.X i) +
      MvPolynomial.C b
    Var[fun x => MvPolynomial.eval x p; γ] = a ⬝ᵥ a ∧
      0 < Var[fun x => MvPolynomial.eval x p; γ] ∧
      γ.real {x | |MvPolynomial.eval x p| ≤ ε * √(Var[fun y => MvPolynomial.eval y p; γ])} ≤
        carberyWrightConst * ε := by
  intro γ p
  have hp_eval : ∀ x : ι → ℝ, MvPolynomial.eval x p = a ⬝ᵥ x + b := fun x => by
    simp [p, dotProduct]
  have hp_deg : p.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro i _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hmean : ∫ x, MvPolynomial.eval x p ∂γ = b := by
    simp_rw [hp_eval]
    rw [integral_add (integrable_dotProduct_pi_gaussianReal a) (integrable_const b),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hdot0 : ∫ x, a ⬝ᵥ x ∂γ = 0 := by
      have hlaw : HasLaw (fun x : ι → ℝ => a ⬝ᵥ x)
          (gaussianReal 0 (‖WithLp.toLp 2 a‖₊ ^ 2)) γ :=
        ⟨by fun_prop, pi_gaussianReal_map_dotProduct a⟩
      rw [hlaw.integral_eq, integral_id_gaussianReal]
    rw [hdot0, zero_add]
  have hvar_eq : Var[fun x => MvPolynomial.eval x p; γ] = a ⬝ᵥ a := by
    rw [variance_eq_integral (continuous_mvPolynomial_eval p).aemeasurable, hmean]
    have hsub : (fun x : ι → ℝ => (MvPolynomial.eval x p - b) ^ 2) = fun x => (a ⬝ᵥ x) ^ 2 := by
      funext x; rw [hp_eval, add_sub_cancel_right]
    rw [hsub]
    have hlaw : HasLaw (fun x : ι → ℝ => a ⬝ᵥ x)
        ((gaussianReal 0 1).map (√(a ⬝ᵥ a) * ·)) γ :=
      ⟨by fun_prop, pi_gaussianReal_map_dotProduct_eq_map_const_mul a⟩
    have hcomp := hlaw.integral_comp (f := fun s : ℝ => s ^ 2) (by fun_prop)
    change ∫ x, ((fun s : ℝ => s ^ 2) ∘ fun x => a ⬝ᵥ x) x ∂γ = a ⬝ᵥ a
    rw [hcomp,
      integral_map (measurable_const_mul _).aemeasurable (continuous_pow 2).aestronglyMeasurable]
    simp only [mul_pow, integral_const_mul, integral_sq_gaussianReal, mul_one]
    exact Real.sq_sqrt
      (by simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (a i))
  have hvar_pos : 0 < Var[fun x => MvPolynomial.eval x p; γ] := by
    rw [hvar_eq]
    have h := sqrt_dotProduct_self_pos ha
    exact Real.sqrt_pos.1 h
  refine ⟨hvar_eq, hvar_pos, ?_⟩
  have hcw := measureReal_abs_eval_le_sqrt_variance_pi_gaussianReal (d := 1) le_rfl hp_deg hε
    hvar_pos
  simpa [Real.rpow_one] using hcw

/-- **Non-vacuity example 2 (Gaussian quadratic `x₀ ^ 2 - 1`, `d = 2`)**: for `n ≥ 1`, the centered
degree-`2` Hermite polynomial `p(x) = x₀ ^ 2 - 1` has mean `0`, variance `2 > 0`, is
`81`-reasonable, and satisfies the degree-`2` Carbery–Wright bound
`Pr[|x₀ ^ 2 - 1| ≤ ε * √2] ≤ 2 * carberyWrightConst * √ε`. -/
theorem example_gaussian_quadratic_carberyWright {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
    let p : MvPolynomial (Fin n) ℝ := MvPolynomial.X ⟨0, hn⟩ ^ 2 - 1
    Var[fun x => MvPolynomial.eval x p; γ] = 2 ∧
      IsReasonable (9 ^ 2) (fun x => MvPolynomial.eval x p) γ ∧
      γ.real {x | |x ⟨0, hn⟩ ^ 2 - 1| ≤ ε * √2} ≤ 2 * carberyWrightConst * √ε := by
  intro γ p
  have hp_eval : ∀ x : Fin n → ℝ, MvPolynomial.eval x p = x ⟨0, hn⟩ ^ 2 - 1 := fun x => by
    simp [p]
  have hp_deg : p.totalDegree ≤ 2 := by
    dsimp only [p]
    rw [sub_eq_add_neg, show (-1 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (-1) by simp]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 2
  have hcoord : ∀ {g : ℝ → ℝ}, Continuous g →
      ∫ x, g (x ⟨0, hn⟩) ∂γ = ∫ s, g s ∂gaussianReal 0 1 := fun {g} hg => by
    have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) ⟨0, hn⟩
    conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm
  have hmean : ∫ x, MvPolynomial.eval x p ∂γ = 0 := by
    simp_rw [hp_eval]
    rw [hcoord (g := fun s : ℝ => s ^ 2 - 1) ((continuous_pow 2).sub continuous_const),
      integral_sub (f := fun s : ℝ => s ^ 2) (g := fun _ => (1 : ℝ))
        (memLp_id_gaussianReal 2).integrable_sq (integrable_const 1),
      integral_sq_gaussianReal, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hvar_eq : Var[fun x => MvPolynomial.eval x p; γ] = 2 := by
    rw [variance_eq_integral (continuous_mvPolynomial_eval p).aemeasurable, hmean]
    simp_rw [sub_zero, hp_eval]
    rw [hcoord (g := fun s : ℝ => (s ^ 2 - 1) ^ 2)
      (((continuous_pow 2).sub continuous_const).pow 2)]
    have heq : (fun s : ℝ => (s ^ 2 - 1) ^ 2) = fun s => s ^ 4 - 2 * s ^ 2 + 1 := by
      funext s; ring
    have h4 : Integrable (fun s : ℝ => s ^ 4) (gaussianReal 0 1) :=
      integrable_pow_of_mem_interior_integrableExpSet (X := fun s : ℝ => s)
        (μ := gaussianReal 0 1) (by simp) 4
    have h2 : Integrable (fun s : ℝ => s ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [heq, integral_add (f := fun s : ℝ => s ^ 4 - 2 * s ^ 2) (g := fun _ => (1 : ℝ))
        (h4.sub (h2.const_mul 2)) (integrable_const 1),
      integral_sub h4 (h2.const_mul 2), integral_const_mul, integral_pow_four_gaussianReal,
      integral_sq_gaussianReal, integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have hvar_pos : 0 < Var[fun x => MvPolynomial.eval x p; γ] := by rw [hvar_eq]; norm_num
  refine ⟨hvar_eq, isReasonable_eval_pi_gaussianReal hp_deg, ?_⟩
  have hcw := measureReal_abs_eval_le_sqrt_variance_pi_gaussianReal (d := 2) (by omega) hp_deg hε
    hvar_pos
  dsimp only at hcw
  rw [hvar_eq] at hcw
  simp_rw [hp_eval] at hcw
  push_cast at hcw
  rw [← Real.sqrt_eq_rpow] at hcw
  exact hcw.trans_eq (by ring)

/-- **Non-vacuity example 3 (Multilinear degree-`d` monomial `∏ i : Fin d, x i`)**: for every
`d ≥ 1`, the multilinear monomial `∏ i : Fin d, X i` has mean `0`, variance `1 > 0`, and satisfies
both the degree-`d` Gaussian Carbery–Wright inequality and `9 ^ d`-reasonableness. -/
theorem example_gaussian_multilinearMonomial_carberyWright {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 ≤ ε) :
    let γ := Measure.pi fun _ : Fin d => gaussianReal 0 1
    let p : MvPolynomial (Fin d) ℝ := ∏ i : Fin d, MvPolynomial.X i
    Var[fun x => MvPolynomial.eval x p; γ] = 1 ∧
      IsReasonable (9 ^ d) (fun x => MvPolynomial.eval x p) γ ∧
      γ.real {x | |∏ i : Fin d, x i| ≤ ε} ≤ carberyWrightConst * (d : ℝ) * ε ^ (1 / (d : ℝ)) := by
  intro γ p
  have hp_eval : ∀ x : Fin d → ℝ, MvPolynomial.eval x p = ∏ i : Fin d, x i := fun x => by
    simp [p]
  have hp_deg : p.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp
  have hmean : ∫ x, MvPolynomial.eval x p ∂γ = 0 := by
    simp_rw [hp_eval]
    rw [integral_fintype_prod_eq_prod (f := fun _ (s : ℝ) => s)]
    simp only [integral_id_gaussianReal]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) rfl
  have hvar_eq : Var[fun x => MvPolynomial.eval x p; γ] = 1 := by
    rw [variance_eq_integral (continuous_mvPolynomial_eval p).aemeasurable, hmean]
    simp_rw [sub_zero, hp_eval, ← Finset.prod_pow]
    rw [integral_fintype_prod_eq_prod (f := fun _ (s : ℝ) => s ^ 2)]
    simp [integral_sq_gaussianReal]
  have hvar_pos : 0 < Var[fun x => MvPolynomial.eval x p; γ] := by rw [hvar_eq]; norm_num
  refine ⟨hvar_eq, isReasonable_eval_pi_gaussianReal hp_deg, ?_⟩
  have hcw := measureReal_abs_eval_le_sqrt_variance_pi_gaussianReal hd hp_deg hε hvar_pos
  dsimp only at hcw
  rw [hvar_eq, Real.sqrt_one, mul_one] at hcw
  simpa only [hp_eval] using hcw

/-- **Non-vacuity example 4 (Product of exponential log-concave measures)**: for independent
standard exponential coordinates `w(t) = 1_{[0, ∞)}(t) exp(-t)` on `Fin 2 → ℝ`, the linear
difference `x 0 - x 1` has positive `L²` norm and satisfies the product log-concave
Carbery–Wright inequality. -/
theorem example_product_exponential_carberyWright {ε : ℝ} (hε : 0 ≤ ε) :
    let w : ℝ → ℝ := fun t => (Set.Ici (0 : ℝ)).indicator (fun s => Real.exp (-s)) t
    let μ := Measure.pi fun _ : Fin 2 => volume.withDensity fun t => ENNReal.ofReal (w t)
    0 < ∫ x, (x 0 - x 1) ^ 2 ∂μ ∧
      μ.real {x | |x 0 - x 1| ≤ ε * √(∫ y, (y 0 - y 1) ^ 2 ∂μ)} ≤ carberyWrightConst * ε := by
  intro w μ
  have hw : IsLogConcaveDensity w := isLogConcaveDensity_exp
  have hprob : IsProbabilityMeasure (volume.withDensity fun t => ENNReal.ofReal (w t)) :=
    hw.isProbabilityMeasure
  let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.X 1
  have hp_eval : ∀ x : Fin 2 → ℝ, MvPolynomial.eval x p = x 0 - x 1 := fun x => by simp [p]
  have hp_deg : p.totalDegree ≤ 1 := by
    dsimp only [p]
    rw [sub_eq_add_neg, show -(MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.C (-1) * MvPolynomial.X 1 by simp]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
  have hL2_pos : 0 < ∫ x, (x 0 - x 1) ^ 2 ∂μ := by
    have hpi := pi_withDensity_eq_withDensity_prod (fun _ : Fin 2 => hw.measurable)
      (fun _ t => hw.logConcave.nonneg t)
    have hlc := isLogConcaveDensity_pi (fun _ : Fin 2 => hw)
    have hsq_int : Integrable (fun x : Fin 2 → ℝ => (x 0 - x 1) ^ 2) μ := by
      have hm :=
        (memLp_eval_of_isLogConcaveDensity hlc p (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).integrable_sq
      rw [← hpi] at hm
      exact hm.congr (ae_of_all _ fun x => by dsimp only; rw [hp_eval])
    have hge : 0 < ∫ x in Set.univ.pi (fun i : Fin 2 => if i = 0 then Set.Icc (0 : ℝ) 1
        else Set.Icc (2 : ℝ) 3), (x 0 - x 1) ^ 2 ∂μ := by
      set S : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 =>
        if i = 0 then Set.Icc (0 : ℝ) 1 else Set.Icc (2 : ℝ) 3
      have hSm : MeasurableSet S :=
        MeasurableSet.univ_pi fun i => by split_ifs <;> exact measurableSet_Icc
      have hS_pos : 0 < μ.real S := by
        rw [measureReal_def, Measure.pi_pi]
        have hI1 : 0 < (volume.withDensity fun t => ENNReal.ofReal (w t)) (Set.Icc (0 : ℝ) 1) := by
          rw [withDensity_apply _ measurableSet_Icc]
          have hle : ENNReal.ofReal (Real.exp (-1)) * volume (Set.Icc (0 : ℝ) 1) ≤
              ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (w t) := by
            rw [← setLIntegral_const]
            refine setLIntegral_mono_ae hw.measurable.ennreal_ofReal.aemeasurable
              (ae_of_all _ fun t ht => ?_)
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [w]
            rw [Set.indicator_of_mem ht.1]
            exact Real.exp_le_exp.2 (by linarith [ht.2])
          refine lt_of_lt_of_le ?_ hle
          rw [Real.volume_Icc]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            (ENNReal.ofReal_pos.2 (by norm_num)).ne'
        have hI2 : 0 < (volume.withDensity fun t => ENNReal.ofReal (w t)) (Set.Icc (2 : ℝ) 3) := by
          rw [withDensity_apply _ measurableSet_Icc]
          have hle : ENNReal.ofReal (Real.exp (-3)) * volume (Set.Icc (2 : ℝ) 3) ≤
              ∫⁻ t in Set.Icc (2 : ℝ) 3, ENNReal.ofReal (w t) := by
            rw [← setLIntegral_const]
            refine setLIntegral_mono_ae hw.measurable.ennreal_ofReal.aemeasurable
              (ae_of_all _ fun t ht => ?_)
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [w]
            rw [Set.indicator_of_mem (show (0 : ℝ) ≤ t by linarith [ht.1])]
            exact Real.exp_le_exp.2 (by linarith [ht.2])
          refine lt_of_lt_of_le ?_ hle
          rw [Real.volume_Icc]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
            (ENNReal.ofReal_pos.2 (by norm_num)).ne'
        rw [Fin.prod_univ_two]
        simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        exact ENNReal.toReal_pos (ENNReal.mul_pos hI1.ne' hI2.ne').ne'
          (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      have hge1 : μ.real S ≤ ∫ x in S, (x 0 - x 1) ^ 2 ∂μ := by
        calc μ.real S = ∫ _ in S, (1 : ℝ) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_one]
          _ ≤ ∫ x in S, (x 0 - x 1) ^ 2 ∂μ := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                hsq_int.integrableOn hSm fun x hx => ?_
              have h0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := by simpa using hx 0 (Set.mem_univ 0)
              have h1 : x 1 ∈ Set.Icc (2 : ℝ) 3 := by simpa using hx 1 (Set.mem_univ 1)
              nlinarith [h0.1, h0.2, h1.1, h1.2]
      linarith
    exact lt_of_lt_of_le hge
      (setIntegral_le_integral hsq_int (ae_of_all _ fun _ => sq_nonneg _))
  refine ⟨hL2_pos, ?_⟩
  have hcw := measureReal_abs_eval_le_pi_of_isLogConcaveDensity (fun _ : Fin 2 => hw) (d := 1)
    le_rfl hp_deg hε (by simpa only [hp_eval] using hL2_pos)
  simpa only [hp_eval, Nat.cast_one, mul_one, div_one, Real.rpow_one] using hcw

end NonVacuityExamples

end ProbabilityTheory
