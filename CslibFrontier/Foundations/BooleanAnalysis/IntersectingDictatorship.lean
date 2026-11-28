module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Multilinear.BiasedInvariance
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Invariance
public import CslibFrontier.Foundations.BooleanAnalysis.ReverseHypercontractivity

import CslibFrontier.Foundations.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# `p`-Biased Fourier Analysis and Intersecting-Family Influential-Coordinate Theorem

Constructs the `p`-biased orthonormal Boolean Fourier basis, the `p`-biased noise operator, and
proves the dimension-free intersecting-family influential-coordinate theorem (Dinur–Safra /
Khot–Regev): for every `p ∈ [1 / 4, 1 / 2)` and `γ > 0`, there exist constants `θ ∈ (0, 1)` and
`τ > 0` such that every `[0, 1]`-valued function `g : (ι → Bool) → ℝ` with `p`-biased expectation
at least `γ` satisfying `g x * g y = 0` on all disjoint pairs `(x, y)` has a coordinate with
`p`-biased noisy influence at least `τ`.
-/

public section

namespace CslibFrontier.BooleanAnalysis

open CslibFrontier.Multilinear

open MeasureTheory ProbabilityTheory Finset Cslib.BitString
open scoped BigOperators ENNReal NNReal

/-! ### Helper Inequalities for Finite Expectations -/

private theorem abs_expect_le {α : Type*} [Fintype α] (f : α → ℝ) :
    |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  have hcard : |(Fintype.card α : ℝ)| = Fintype.card α := abs_of_nonneg (Nat.cast_nonneg _)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, abs_div, hcard]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem sq_expect_le_expect_sq {α : Type*} [Fintype α] (f : α → ℝ) :
    (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  have h := expect_mul_sq_le_sq_mul_sq univ f (fun _ => (1 : ℝ))
  simpa only [mul_one, one_pow, Fintype.expect_const] using h

/-! ### `p`-Biased Boolean Cube and Orthonormal Basis -/

/-- Standardized `p`-biased sign: maps `false ↦ √(p / (1 - p))` and `true ↦ -√((1 - p) / p)`.
At `p = 1 / 2` this agrees identically with `Cslib.BitString.signVal`. -/
noncomputable def biasedSign (p : ℝ) (b : Bool) : ℝ :=
  if b then -Real.sqrt ((1 - p) / p) else Real.sqrt (p / (1 - p))

private theorem biasedSign_mean_zero {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    p * biasedSign p true + (1 - p) * biasedSign p false = 0 := by
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : 1 - p ≠ 0 := by linarith
  have h1 : (p * Real.sqrt ((1 - p) / p)) ^ 2 = p * (1 - p) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ 1 - p) hp.le)]
    field_simp
  have h2 : ((1 - p) * Real.sqrt (p / (1 - p))) ^ 2 = p * (1 - p) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hp.le (by linarith : 0 ≤ 1 - p))]
    field_simp
  have ha : 0 ≤ p * Real.sqrt ((1 - p) / p) := mul_nonneg hp.le (Real.sqrt_nonneg _)
  have hb : 0 ≤ (1 - p) * Real.sqrt (p / (1 - p)) :=
    mul_nonneg (by linarith : 0 ≤ 1 - p) (Real.sqrt_nonneg _)
  have heq : p * Real.sqrt ((1 - p) / p) = (1 - p) * Real.sqrt (p / (1 - p)) := by
    nlinarith
  simp only [biasedSign, ↓reduceIte, Bool.false_eq_true]
  linarith

private theorem biasedSign_injective {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Function.Injective (biasedSign p) := by
  intro a b h
  have h1 : 0 < Real.sqrt (p / (1 - p)) := Real.sqrt_pos.2 (div_pos hp (by linarith))
  have h2 : 0 < Real.sqrt ((1 - p) / p) := Real.sqrt_pos.2 (div_pos (by linarith) hp)
  cases a <;> cases b <;> simp only [biasedSign, Bool.false_eq_true, ↓reduceIte] at h <;>
    first | rfl | linarith

private theorem measurableEmbedding_biasedSign {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    MeasurableEmbedding (biasedSign p) :=
  .of_countable (biasedSign_injective hp hp')

/-- Bernoulli(`p`) probability mass function on `Bool` (`Pr[true] = p`, `Pr[false] = 1 - p`). -/
noncomputable def boolBernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => ENNReal.ofReal (if b then p else 1 - p), by
    have hsum : ∑ b : Bool, ENNReal.ofReal (if b then p else 1 - p) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Law of a standardized `p`-biased random sign. -/
noncomputable def biasedRademacher (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure ℝ :=
  (boolBernoulliPMF p hp0 hp1).toMeasure.map (biasedSign p)

instance instIsProbabilityMeasureBiasedRademacher (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (biasedRademacher p hp0 hp1) := by
  rw [biasedRademacher]; infer_instance

/-- Expectation under `biasedRademacher p`. -/
theorem integral_biasedRademacher {p : ℝ} (hp : 0 < p) (hp' : p < 1) (g : ℝ → ℝ) :
    ∫ s, g s ∂biasedRademacher p hp.le hp'.le =
      p * g (biasedSign p true) + (1 - p) * g (biasedSign p false) := by
  rw [biasedRademacher, (measurableEmbedding_biasedSign hp hp').integral_map,
    integral_fintype .of_finite, Fintype.sum_bool]
  simp only [Measure.real, smul_eq_mul]
  rw [PMF.toMeasure_apply_singleton _ true (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ false (measurableSet_singleton _)]
  simp only [boolBernoulliPMF, DFunLike.coe, ↓reduceIte, Bool.false_eq_true,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]

/-- Standardized `p`-biased signs for `p ∈ [1/4, 1/2]` satisfy `HasFourthMomentBound 3`. -/
theorem hasFourthMomentBound_biasedRademacher {p : ℝ} (hp1 : 1 / 4 ≤ p) (hp2 : p ≤ 1 / 2) :
    HasFourthMomentBound 3 (biasedRademacher p (by linarith) (by linarith)) where
  one_le := by norm_num
  memLp_four := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_of_countable _).aemeasurable).2 ?_
    exact .of_discrete
  integral_id := by
    rw [integral_biasedRademacher (by linarith) (by linarith)]
    exact biasedSign_mean_zero (by linarith) (by linarith)
  integral_sq := by
    have hp : 0 < p := by linarith
    have hp' : p < 1 := by linarith
    rw [integral_biasedRademacher hp hp']
    simp only [biasedSign, ↓reduceIte, Bool.false_eq_true, neg_sq,
      Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ 1 - p) hp.le),
      Real.sq_sqrt (div_nonneg hp.le (by linarith : 0 ≤ 1 - p))]
    field_simp
    ring
  integral_pow_four_le := by
    have hp : 0 < p := by linarith
    have hp' : p < 1 := by linarith
    rw [integral_biasedRademacher hp hp']
    simp only [biasedSign, ↓reduceIte, Bool.false_eq_true]
    have h4a : Real.sqrt ((1 - p) / p) ^ 4 = ((1 - p) / p) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
        Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ 1 - p) hp.le)]
    have h4b : Real.sqrt (p / (1 - p)) ^ 4 = (p / (1 - p)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
        Real.sq_sqrt (div_nonneg hp.le (by linarith : 0 ≤ 1 - p))]
    rw [show (-Real.sqrt ((1 - p) / p)) ^ 4 = Real.sqrt ((1 - p) / p) ^ 4 by ring, h4a, h4b]
    have hpq : 3 / 16 ≤ p * (1 - p) := by nlinarith
    have hnum : p * ((1 - p) / p) ^ 2 + (1 - p) * (p / (1 - p)) ^ 2 =
        1 / (p * (1 - p)) - 3 := by
      have hp0 : p ≠ 0 := hp.ne'
      have hq0 : 1 - p ≠ 0 := by linarith
      field_simp
      ring
    rw [hnum]
    have hdiv : 1 / (p * (1 - p)) ≤ 16 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

/-- Uniform `±1` signs satisfy `HasFourthMomentBound 3`. -/
theorem hasFourthMomentBound_rademacher : HasFourthMomentBound 3 rademacher where
  one_le := by norm_num
  memLp_four := hasInvarianceMoments_rademacher.memLp_four
  integral_id := hasInvarianceMoments_rademacher.integral_id
  integral_sq := hasInvarianceMoments_rademacher.integral_sq
  integral_pow_four_le := by
    rw [integral_rademacher]; norm_num

/-- Product of `biasedRademacher p` equals `bernoulliAverage p` evaluated at `biasedSign p ∘ x`. -/
theorem integral_pi_biasedRademacher {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (g : (ι → ℝ) → ℝ) :
    ∫ z, g z ∂Measure.pi (fun _ : ι => biasedRademacher p hp.le hp'.le) =
      bernoulliAverage p (fun x : ι → Bool => g (fun i => biasedSign p (x i))) := by
  have hmap : Measure.pi (fun _ : ι => biasedRademacher p hp.le hp'.le) =
      (Measure.pi fun _ : ι => (boolBernoulliPMF p hp.le hp'.le).toMeasure).map
        (fun x i => biasedSign p (x i)) := by
    rw [biasedRademacher, Measure.pi_map_pi fun _ => (measurable_of_countable _).aemeasurable]
  have hemb : MeasurableEmbedding (fun (x : ι → Bool) i => biasedSign p (x i)) :=
    .of_countable fun x y h => funext fun i => biasedSign_injective hp hp' (congrFun h i)
  rw [hmap, hemb.integral_map, integral_fintype .of_finite, bernoulliAverage]
  refine sum_congr rfl fun x _ => ?_
  rw [← Set.univ_pi_singleton, Measure.real, Measure.pi_pi, smul_eq_mul, bernoulliWeight]
  congr 1
  rw [ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ (x i) (measurableSet_singleton _)]
  simp only [boolBernoulliPMF, DFunLike.coe]
  cases x i
  · simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
  · simp [ENNReal.toReal_ofReal hp.le]

/-- The `p`-biased orthonormal basis function `φ_S(x) = ∏ i ∈ S, biasedSign p (x i)`. -/
noncomputable def biasedPhi {ι : Type*} (p : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, biasedSign p (x i)

/-- The `p`-biased Fourier coefficient `f̂(S) = E_{μ_p}[f(x) * φ_S(x)]`. -/
noncomputable def biasedFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  bernoulliAverage p (fun x => f x * biasedPhi p S x)

/-- Orthonormality of the `p`-biased basis functions `biasedPhi p S`. -/
theorem bernoulliAverage_biasedPhi_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (S T : Finset ι) :
    bernoulliAverage p (fun x => biasedPhi p S x * biasedPhi p T x) =
      if S = T then 1 else 0 := by
  have hprod : (fun x : ι → Bool => biasedPhi p S x * biasedPhi p T x) =
      fun x => ∏ i, ((if i ∈ S then biasedSign p (x i) else 1) *
        (if i ∈ T then biasedSign p (x i) else 1)) := by
    funext x
    simp only [biasedPhi, prod_mul_distrib, prod_ite_mem, univ_inter]
  rw [hprod, bernoulliAverage_prod p fun i b =>
    (if i ∈ S then biasedSign p b else 1) * (if i ∈ T then biasedSign p b else 1)]
  have h1 : (1 - p) * biasedSign p false + p * biasedSign p true = 0 := by
    linarith [biasedSign_mean_zero hp hp']
  have h2 : (1 - p) * (biasedSign p false * biasedSign p false) +
      p * (biasedSign p true * biasedSign p true) = 1 := by
    have hbf : biasedSign p false * biasedSign p false = p / (1 - p) := by
      simp only [biasedSign, Bool.false_eq_true, ↓reduceIte]
      exact Real.mul_self_sqrt (div_nonneg hp.le (by linarith : 0 ≤ 1 - p))
    have hbt : biasedSign p true * biasedSign p true = (1 - p) / p := by
      simp only [biasedSign, ↓reduceIte, neg_mul_neg]
      exact Real.mul_self_sqrt (div_nonneg (by linarith : 0 ≤ 1 - p) hp.le)
    rw [hbf, hbt]
    have hp0 : p ≠ 0 := hp.ne'
    have hq0 : 1 - p ≠ 0 := by linarith
    field_simp
    ring
  split_ifs with hST
  · subst hST
    refine prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, h2]
    · simp only [hi, ↓reduceIte, mul_one]; ring
  · have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      push Not at hall
      exact hST (Finset.ext fun i => ⟨fun hi => (hall i).1 hi,
        fun hi => by_contra fun hS => (hall i).2 hS hi⟩)
    obtain ⟨i, hi⟩ := hex
    refine prod_eq_zero (mem_univ i) ?_
    rcases hi with ⟨hS, hT⟩ | ⟨hS, hT⟩
    · simp only [hS, hT, ↓reduceIte, mul_one, h1]
    · simp only [hS, hT, ↓reduceIte, one_mul, h1]

/-- **`p`-Biased Fourier inversion**: `f(x) = ∑_S f̂(S) φ_S(x)`. -/
theorem multilinearEval_biasedFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    multilinearEval (biasedFourierCoeff p f) (fun i => biasedSign p (x i)) = f x := by
  have hkernel : ∀ y : ι → Bool,
      ∑ S : Finset ι, biasedPhi p S y * biasedPhi p S x =
        if y = x then (bernoulliWeight p x)⁻¹ else 0 := by
    intro y
    have hprod : ∑ S : Finset ι, biasedPhi p S y * biasedPhi p S x =
        ∏ i : ι, (biasedSign p (y i) * biasedSign p (x i) + 1) := by
      rw [Fintype.prod_add]
      refine sum_congr rfl fun S _ => ?_
      simp only [biasedPhi, prod_mul_distrib, prod_const_one, mul_one]
    rw [hprod]
    have hbit : ∀ a b : Bool, biasedSign p a * biasedSign p b + 1 =
        if a = b then (if b then p else 1 - p)⁻¹ else 0 := by
      intro a b
      cases a <;> cases b <;>
        simp only [biasedSign, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
          mul_neg, neg_mul, neg_neg]
      · rw [← sq, Real.sq_sqrt (div_nonneg hp.le (by linarith : 0 ≤ 1 - p))]
        have hq : 1 - p ≠ 0 := by linarith
        field_simp
        ring
      · rw [← Real.sqrt_mul (div_nonneg hp.le (by linarith : 0 ≤ 1 - p))]
        have h1 : p / (1 - p) * ((1 - p) / p) = 1 := by
          have hp0 : p ≠ 0 := hp.ne'
          have hq0 : 1 - p ≠ 0 := by linarith
          field_simp
        rw [h1, Real.sqrt_one]; ring
      · rw [← Real.sqrt_mul (div_nonneg (by linarith : 0 ≤ 1 - p) hp.le)]
        have h1 : (1 - p) / p * (p / (1 - p)) = 1 := by
          have hp0 : p ≠ 0 := hp.ne'
          have hq0 : 1 - p ≠ 0 := by linarith
          field_simp
        rw [h1, Real.sqrt_one]; ring
      · rw [← sq, Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ 1 - p) hp.le)]
        have hp0 : p ≠ 0 := hp.ne'
        field_simp
        ring
    simp_rw [hbit]
    split_ifs with hyx
    · subst hyx
      simp only [↓reduceIte, bernoulliWeight, prod_inv_distrib]
    · have hex : ∃ i, y i ≠ x i := Function.ne_iff.1 hyx
      obtain ⟨i, hi⟩ := hex
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp only [multilinearEval_def, biasedFourierCoeff, bernoulliAverage, sum_mul]
  rw [sum_comm]
  have hinner : ∀ y : ι → Bool,
      ∑ S : Finset ι, bernoulliWeight p y * (f y * biasedPhi p S y) * ∏ i ∈ S, biasedSign p (x i) =
        bernoulliWeight p y * f y * ∑ S : Finset ι, biasedPhi p S y * biasedPhi p S x := by
    intro y
    rw [mul_sum]
    refine sum_congr rfl fun S _ => ?_
    simp only [biasedPhi]; ring
  simp_rw [hinner, hkernel]
  rw [sum_eq_single x]
  · simp only [↓reduceIte]
    have hw : bernoulliWeight p x ≠ 0 := (bernoulliWeight_pos hp hp' x).ne'
    field_simp
  · intro y _ hyx
    rw [ite_eq_right hyx, mul_zero]
  · intro hx; exact absurd (mem_univ x) hx

/-- **`p`-Biased Parseval identity**: `E_{μ_p}[f(x) * g(x)] = ∑_S f̂(S) * ĝ(S)`. -/
theorem bernoulliAverage_mul_eq_sum_biasedFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (f g : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x * g x) =
      ∑ S, biasedFourierCoeff p f S * biasedFourierCoeff p g S := by
  have hfun : (fun x => f x * g x) = fun x =>
      ∑ S, ∑ T, (biasedFourierCoeff p f S * biasedFourierCoeff p g T) *
        (biasedPhi p S x * biasedPhi p T x) := by
    funext x
    rw [← multilinearEval_biasedFourierCoeff hp hp' f x,
      ← multilinearEval_biasedFourierCoeff hp hp' g x,
      multilinearEval_def, multilinearEval_def, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun T _ => ?_
    simp only [biasedPhi]; ring
  rw [hfun, bernoulliAverage_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [bernoulliAverage_sum]
  simp_rw [bernoulliAverage_const_mul, bernoulliAverage_biasedPhi_mul hp hp']
  simp

/-- **`p`-Biased Parseval identity for squares**: `E_{μ_p}[f(x)²] = ∑_S f̂(S)²`. -/
theorem bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x ^ 2) = ∑ S, biasedFourierCoeff p f S ^ 2 := by
  simpa only [sq] using bernoulliAverage_mul_eq_sum_biasedFourierCoeff hp hp' f f

/-- The empty-set `p`-biased Fourier coefficient is the `μ_p`-expectation. -/
@[simp]
theorem biasedFourierCoeff_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (f : (ι → Bool) → ℝ) :
    biasedFourierCoeff p f ∅ = bernoulliAverage p f := by
  simp [biasedFourierCoeff, biasedPhi]

/-- Uniqueness of the `p`-biased multilinear expansion: the Fourier coefficients of
`multilinearEval c (biasedSign p ∘ ·)` are `c`. -/
theorem biasedFourierCoeff_multilinearEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (c : Finset ι → ℝ) (S : Finset ι) :
    biasedFourierCoeff p (fun x => multilinearEval c (fun i => biasedSign p (x i))) S = c S := by
  unfold biasedFourierCoeff
  have hfun : (fun x => multilinearEval c (fun i => biasedSign p (x i)) * biasedPhi p S x) =
      fun x => ∑ T, c T * (biasedPhi p T x * biasedPhi p S x) := by
    funext x
    rw [multilinearEval_def, sum_mul]
    refine sum_congr rfl fun T _ => ?_
    simp only [biasedPhi]; ring
  rw [hfun, bernoulliAverage_sum]
  simp_rw [bernoulliAverage_const_mul, bernoulliAverage_biasedPhi_mul hp hp']
  simp

/-- Uniqueness on the uniform cube: the uniform Fourier coefficients of
`multilinearEval c (signVal ∘ ·)` are `c`. -/
theorem fourierCoeff_multilinearEval_signVal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Finset ι → ℝ) (S : Finset ι) :
    fourierCoeff (fun x => multilinearEval c (fun i => signVal (x i))) S = c S := by
  have hfun : (fun x : ι → Bool => multilinearEval c (fun i => signVal (x i))) =
      fun x => ∑ T, c T * chi ℝ T x := by
    funext x
    rw [multilinearEval_def]
    refine sum_congr rfl fun T _ => ?_
    rw [chi_eq_prod_signVal]
  rw [hfun, fourierCoeff_sum_mul_chi]

/-- `p`-Biased noisy influence of coordinate `i` at noise parameter `θ`:
`Inf_i^{(p)}(T_θ f) = ∑_{S ∋ i} θ ^ (2 * |S|) * f̂(S) ^ 2`. -/
noncomputable def biasedNoisyInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p θ : ℝ) (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  ∑ S with i ∈ S, θ ^ (2 * #S) * biasedFourierCoeff p f S ^ 2

theorem biasedNoisyInfluence_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p θ : ℝ) (f : (ι → Bool) → ℝ) (i : ι) : 0 ≤ biasedNoisyInfluence p θ f i := by
  refine sum_nonneg fun S _ => mul_nonneg ?_ (sq_nonneg _)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg θ) #S

private theorem natCast_mul_pow_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    (m : ℝ) * x ^ m ≤ 1 / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  rw [le_div_iff₀ h1x]
  have hsum : (m : ℝ) * x ^ m ≤ ∑ j ∈ range m, x ^ j := by
    calc (m : ℝ) * x ^ m = ∑ _j ∈ range m, x ^ m := by simp
      _ ≤ ∑ j ∈ range m, x ^ j := sum_le_sum fun j hj =>
          pow_le_pow_of_le_one hx0 hx1.le (le_of_lt (mem_range.1 hj))
  have hgeom : (∑ j ∈ range m, x ^ j) * (1 - x) = 1 - x ^ m := by
    have := geom_sum_mul_neg x m
    linarith
  have hxpow : 0 ≤ x ^ m := pow_nonneg hx0 m
  nlinarith

/-- **Total `p`-biased noisy influence bound**: for `[0, 1]`-valued `f` and `0 ≤ θ < 1`,
`∑ i, biasedNoisyInfluence p θ f i ≤ 1 / (1 - θ ^ 2)`. -/
theorem sum_biasedNoisyInfluence_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p θ : ℝ} (hp : 0 < p) (hp' : p < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∑ i, biasedNoisyInfluence p θ f i ≤ 1 / (1 - θ ^ 2) := by
  have hθ2_0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hθ2_1 : θ ^ 2 < 1 := by nlinarith
  have hsum : ∑ i, biasedNoisyInfluence p θ f i =
      ∑ S, (#S : ℝ) * (θ ^ 2) ^ #S * biasedFourierCoeff p f S ^ 2 := by
    simp only [biasedNoisyInfluence, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, pow_mul, mul_assoc]
  rw [hsum]
  calc ∑ S, (#S : ℝ) * (θ ^ 2) ^ #S * biasedFourierCoeff p f S ^ 2
      ≤ ∑ S, (1 / (1 - θ ^ 2)) * biasedFourierCoeff p f S ^ 2 :=
        sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
          (natCast_mul_pow_le_inv_one_sub hθ2_0 hθ2_1 #S) (sq_nonneg _)
    _ = (1 / (1 - θ ^ 2)) * ∑ S, biasedFourierCoeff p f S ^ 2 := by rw [← mul_sum]
    _ = (1 / (1 - θ ^ 2)) * bernoulliAverage p (fun x => f x ^ 2) := by
        rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp']
    _ ≤ (1 / (1 - θ ^ 2)) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc bernoulliAverage p (fun x => f x ^ 2)
            ≤ bernoulliAverage p (fun _ => 1) :=
              bernoulliAverage_mono hp.le hp'.le fun x => by
                have := hf x; nlinarith
          _ = 1 := bernoulliAverage_const p 1
    _ = 1 / (1 - θ ^ 2) := mul_one _

/-- **Convexity (Jensen's inequality) for `p`-biased noisy influence**: averaging functions over any
finite index type can only decrease each coordinate's noisy influence. -/
theorem biasedNoisyInfluence_expect_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p θ : ℝ) (f : α → (ι → Bool) → ℝ) (i : ι) :
    biasedNoisyInfluence p θ (fun x => 𝔼 a : α, f a x) i ≤
      𝔼 a : α, biasedNoisyInfluence p θ (f a) i := by
  simp only [biasedNoisyInfluence, expect_sum_comm]
  refine sum_le_sum fun S _ => ?_
  rw [← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (by rw [pow_mul]; exact pow_nonneg (sq_nonneg θ) #S)
  have hlin : biasedFourierCoeff p (fun x => 𝔼 a : α, f a x) S =
      𝔼 a : α, biasedFourierCoeff p (f a) S := by
    simp only [biasedFourierCoeff, expect_mul, bernoulliAverage_expect_comm]
  rw [hlin]
  exact sq_expect_le_expect_sq (fun a => biasedFourierCoeff p (f a) S)

/-- **Coordinate permutation equivariance** for `p`-biased noisy influence. -/
theorem biasedNoisyInfluence_comp_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p θ : ℝ) (π : ι ≃ ι) (f : (ι → Bool) → ℝ) (i : ι) :
    biasedNoisyInfluence p θ (fun x => f (fun j => x (π.symm j))) i =
      biasedNoisyInfluence p θ f (π i) := by
  have hcoeff : ∀ S : Finset ι,
      biasedFourierCoeff p (fun x => f (fun j => x (π.symm j))) S =
        biasedFourierCoeff p f (S.map π.toEmbedding) := by
    intro S
    unfold biasedFourierCoeff
    have hphi : ∀ x : ι → Bool,
        biasedPhi p S x = biasedPhi p (S.map π.toEmbedding) (fun j => x (π.symm j)) := by
      intro x
      simp only [biasedPhi, prod_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
    simp_rw [hphi]
    exact bernoulliAverage_reindex π p (fun y => f y * biasedPhi p (S.map π.toEmbedding) y)
  unfold biasedNoisyInfluence
  simp_rw [hcoeff]
  refine sum_nbij (fun S => S.map π.toEmbedding) (fun S hS => ?_) (fun S₁ _ S₂ _ h => ?_)
    (fun T hT => ?_) (fun S _ => by simp)
  · simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply] at hS ⊢
    exact ⟨i, hS, rfl⟩
  · exact Finset.map_injective π.toEmbedding h
  · simp only [mem_coe, mem_filter, mem_univ, true_and] at hT
    refine ⟨T.map π.symm.toEmbedding, ?_, ?_⟩
    · simp only [mem_coe, mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
      exact ⟨π i, hT, π.symm_apply_apply i⟩
    · ext j
      simp

/-- One-coordinate `p`-biased noise transition kernel: keep `a` with probability `θ` and resample
from `Bernoulli(p)` with probability `1 - θ`. -/
def pNoiseKernel (p θ : ℝ) (a b : Bool) : ℝ :=
  (if a = b then θ else 0) + (1 - θ) * (if b then p else 1 - p)

/-- The `p`-biased noise operator `T_θ^{(p)}`. -/
def pBiasedNoiseOp {ι : Type*} [Fintype ι] [DecidableEq ι] (p θ : ℝ) (g : (ι → Bool) → ℝ)
    (x : ι → Bool) : ℝ :=
  ∑ y : ι → Bool, (∏ i, pNoiseKernel p θ (x i) (y i)) * g y

/-- `pBiasedNoiseOp` preserves `[0, 1]`-valuedness when `p, θ ∈ [0, 1]`. -/
theorem pBiasedNoiseOp_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] {p θ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) (x : ι → Bool) :
    0 ≤ pBiasedNoiseOp p θ g x ∧ pBiasedNoiseOp p θ g x ≤ 1 := by
  have hk0 : ∀ a b, 0 ≤ pNoiseKernel p θ a b := by
    intro a b
    unfold pNoiseKernel
    have : 0 ≤ (if b then p else 1 - p) := by split_ifs <;> linarith
    have : 0 ≤ (if a = b then θ else 0) := by split_ifs <;> linarith
    nlinarith
  have hksum : ∀ a, ∑ b : Bool, pNoiseKernel p θ a b = 1 := by
    intro a
    rw [Fintype.sum_bool]
    cases a <;> simp [pNoiseKernel] <;> ring
  have hwsum : ∑ y : ι → Bool, ∏ i, pNoiseKernel p θ (x i) (y i) = 1 := by
    rw [← Fintype.prod_sum (fun i b => pNoiseKernel p θ (x i) b)]
    exact prod_eq_one fun i _ => hksum (x i)
  constructor
  · exact sum_nonneg fun y _ => mul_nonneg (prod_nonneg fun i _ => hk0 _ _) (hg y).1
  · calc pBiasedNoiseOp p θ g x
        ≤ ∑ y : ι → Bool, (∏ i, pNoiseKernel p θ (x i) (y i)) * 1 :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg y).2 (prod_nonneg fun i _ => hk0 _ _)
      _ = 1 := by simpa using hwsum

/-- Action of `pBiasedNoiseOp` on the `p`-biased basis: `T_θ^{(p)} φ_S = θ ^ |S| φ_S`. -/
theorem pBiasedNoiseOp_biasedPhi {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (θ : ℝ) (S : Finset ι) (x : ι → Bool) :
    pBiasedNoiseOp p θ (biasedPhi p S) x = θ ^ #S * biasedPhi p S x := by
  unfold pBiasedNoiseOp biasedPhi
  have hprod : ∀ y : ι → Bool,
      (∏ i, pNoiseKernel p θ (x i) (y i)) * ∏ i ∈ S, biasedSign p (y i) =
        ∏ i, (pNoiseKernel p θ (x i) (y i) * if i ∈ S then biasedSign p (y i) else 1) := by
    intro y
    rw [prod_mul_distrib, prod_ite_mem, univ_inter]
  simp_rw [hprod]
  rw [← Fintype.prod_sum
    (fun i b => pNoiseKernel p θ (x i) b * if i ∈ S then biasedSign p b else 1)]
  have hmean := biasedSign_mean_zero hp hp'
  have hbit : ∀ i : ι,
      ∑ b : Bool, pNoiseKernel p θ (x i) b * (if i ∈ S then biasedSign p b else 1) =
        if i ∈ S then θ * biasedSign p (x i) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    split_ifs with hi
    · cases hx : x i <;>
        simp only [pNoiseKernel, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
        linear_combination (1 - θ) * hmean
    · cases hx : x i <;>
        simp only [pNoiseKernel, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
        ring
  simp_rw [hbit, prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]

/-- Fourier expansion of `pBiasedNoiseOp p θ g`. -/
theorem pBiasedNoiseOp_eq_multilinearEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (θ : ℝ) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    pBiasedNoiseOp p θ g x =
      multilinearEval (fun S => θ ^ #S * biasedFourierCoeff p g S)
        (fun i => biasedSign p (x i)) := by
  have hg : g = fun y => ∑ S, biasedFourierCoeff p g S * biasedPhi p S y := by
    funext y
    rw [← multilinearEval_biasedFourierCoeff hp hp' g y, multilinearEval_def]
    rfl
  conv_lhs => rw [hg]
  unfold pBiasedNoiseOp
  simp_rw [mul_sum]
  rw [sum_comm]
  rw [multilinearEval_def]
  refine sum_congr rfl fun S _ => ?_
  have hpull : ∑ y : ι → Bool, (∏ i, pNoiseKernel p θ (x i) (y i)) *
        (biasedFourierCoeff p g S * biasedPhi p S y) =
      biasedFourierCoeff p g S * pBiasedNoiseOp p θ (biasedPhi p S) x := by
    rw [pBiasedNoiseOp, mul_sum]
    refine sum_congr rfl fun y _ => by ring
  rw [hpull, pBiasedNoiseOp_biasedPhi hp hp' θ S x, biasedPhi]
  ring

/-- One-coordinate disjoint coupling distribution for `0 < p < 1 / 2`. -/
private def disjointCoupleWeight (p : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | true, true => 0
  | true, false => p
  | false, true => p
  | false, false => 1 - 2 * p

/-- **Vanishing `ρ`-correlation for disjoint-zero functions**: if `0 < p < 1 / 2` and
`g x * g y = 0` whenever `x` and `y` have disjoint `true`-supports, then with `ρ = -p / (1 - p)`,
`∑ S, ρ ^ |S| * ĝ(S) ^ 2 = 0`. -/
theorem sum_rho_pow_mul_biasedFourierCoeff_sq_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) {g : (ι → Bool) → ℝ}
    (hdisj : ∀ x y : ι → Bool, (∀ i, ¬ (x i = true ∧ y i = true)) → g x * g y = 0) :
    ∑ S, (-p / (1 - p)) ^ #S * biasedFourierCoeff p g S ^ 2 = 0 := by
  have hp1 : p < 1 := by linarith
  have hzero : ∑ xy : (ι → Bool) × (ι → Bool),
      (∏ i, disjointCoupleWeight p (xy.1 i) (xy.2 i)) * (g xy.1 * g xy.2) = 0 := by
    refine sum_eq_zero fun xy _ => ?_
    by_cases h : ∀ i, ¬ (xy.1 i = true ∧ xy.2 i = true)
    · rw [hdisj xy.1 xy.2 h, mul_zero]
    · push Not at h
      obtain ⟨i, h1, h2⟩ := h
      have hw : ∏ j, disjointCoupleWeight p (xy.1 j) (xy.2 j) = 0 :=
        prod_eq_zero (mem_univ i) (by simp [disjointCoupleWeight, h1, h2])
      rw [hw, zero_mul]
  have hexp : ∑ xy : (ι → Bool) × (ι → Bool),
      (∏ i, disjointCoupleWeight p (xy.1 i) (xy.2 i)) * (g xy.1 * g xy.2) =
      ∑ S, ∑ T, (biasedFourierCoeff p g S * biasedFourierCoeff p g T) *
        ∑ xy : (ι → Bool) × (ι → Bool),
          (∏ i, disjointCoupleWeight p (xy.1 i) (xy.2 i)) *
            (biasedPhi p S xy.1 * biasedPhi p T xy.2) := by
    have hpt (xy : (ι → Bool) × (ι → Bool)) :
        (∏ i, disjointCoupleWeight p (xy.1 i) (xy.2 i)) * (g xy.1 * g xy.2) =
          ∑ S, ∑ T, (biasedFourierCoeff p g S * biasedFourierCoeff p g T) *
            ((∏ i, disjointCoupleWeight p (xy.1 i) (xy.2 i)) *
              (biasedPhi p S xy.1 * biasedPhi p T xy.2)) := by
      rw [← multilinearEval_biasedFourierCoeff hp hp1 g xy.1,
        ← multilinearEval_biasedFourierCoeff hp hp1 g xy.2,
        multilinearEval_def, multilinearEval_def, sum_mul, mul_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun T _ => ?_
      simp only [biasedPhi]; ring
    simp_rw [hpt]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← mul_sum]
  have h1bit_mean := biasedSign_mean_zero hp hp1
  have h1bit_both :
      ∑ ab : Bool × Bool, disjointCoupleWeight p ab.1 ab.2 *
        (biasedSign p ab.1 * biasedSign p ab.2) = -p / (1 - p) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, disjointCoupleWeight, biasedSign, ↓reduceIte, Bool.false_eq_true]
    have hcross : Real.sqrt ((1 - p) / p) * Real.sqrt (p / (1 - p)) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg (by linarith : 0 ≤ 1 - p) hp.le)]
      have hq : 1 - p ≠ 0 := by linarith
      have hp0 : p ≠ 0 := hp.ne'
      rw [show (1 - p) / p * (p / (1 - p)) = 1 by field_simp, Real.sqrt_one]
    have hff : Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p)) = p / (1 - p) :=
      Real.mul_self_sqrt (div_nonneg hp.le (by linarith : 0 ≤ 1 - p))
    have hq : 1 - p ≠ 0 := by linarith
    have hlin : 0 * (-Real.sqrt ((1 - p) / p) * -Real.sqrt ((1 - p) / p)) +
        p * (-Real.sqrt ((1 - p) / p) * Real.sqrt (p / (1 - p))) +
        (p * (Real.sqrt (p / (1 - p)) * -Real.sqrt ((1 - p) / p)) +
        (1 - 2 * p) * (Real.sqrt (p / (1 - p)) * Real.sqrt (p / (1 - p)))) =
        -2 * p + (1 - 2 * p) * (p / (1 - p)) := by
      rw [hff]
      have hcross' : Real.sqrt (p / (1 - p)) * Real.sqrt ((1 - p) / p) = 1 := by
        rw [mul_comm, hcross]
      nlinarith
    rw [hlin]
    field_simp
    ring
  let pairEquiv : ((ι → Bool) × (ι → Bool)) ≃ (ι → Bool × Bool) :=
    ⟨fun xy i => (xy.1 i, xy.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
      fun _ => rfl, fun _ => rfl⟩
  have hcouple (S T : Finset ι) :
      ∑ xy : (ι → Bool) × (ι → Bool),
        (∏ i, disjointCoupleWeight p (xy.1 i) (xy.2 i)) *
          (biasedPhi p S xy.1 * biasedPhi p T xy.2) =
        if S = T then (-p / (1 - p)) ^ #S else 0 := by
    have hprod_equiv :
        ∑ xy : (ι → Bool) × (ι → Bool),
          (∏ i, disjointCoupleWeight p (xy.1 i) (xy.2 i)) *
            (biasedPhi p S xy.1 * biasedPhi p T xy.2) =
        ∏ i : ι, ∑ ab : Bool × Bool, disjointCoupleWeight p ab.1 ab.2 *
          ((if i ∈ S then biasedSign p ab.1 else 1) *
            (if i ∈ T then biasedSign p ab.2 else 1)) := by
      rw [Fintype.prod_sum]
      refine Fintype.sum_equiv pairEquiv _ _ fun xy => ?_
      dsimp only [pairEquiv, Equiv.coe_fn_mk, biasedPhi]
      have hS : ∏ i ∈ S, biasedSign p (xy.1 i) =
          ∏ i : ι, if i ∈ S then biasedSign p (xy.1 i) else 1 := by
        rw [prod_ite_mem, univ_inter]
      have hT : ∏ i ∈ T, biasedSign p (xy.2 i) =
          ∏ i : ι, if i ∈ T then biasedSign p (xy.2 i) else 1 := by
        rw [prod_ite_mem, univ_inter]
      rw [hS, hT, ← prod_mul_distrib, ← prod_mul_distrib]
    rw [hprod_equiv]
    have h1bit_left : ∑ ab : Bool × Bool, disjointCoupleWeight p ab.1 ab.2 *
        (biasedSign p ab.1 * 1) = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, disjointCoupleWeight, mul_one]
      linarith
    have h1bit_right : ∑ ab : Bool × Bool, disjointCoupleWeight p ab.1 ab.2 *
        (1 * biasedSign p ab.2) = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, disjointCoupleWeight, one_mul]
      linarith
    have h1bit_none : ∑ ab : Bool × Bool, disjointCoupleWeight p ab.1 ab.2 * (1 * 1) = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, disjointCoupleWeight]
      ring
    split_ifs with hST
    · subst hST
      have hterm : ∀ i : ι,
          ∑ ab : Bool × Bool, disjointCoupleWeight p ab.1 ab.2 *
            ((if i ∈ S then biasedSign p ab.1 else 1) *
              (if i ∈ S then biasedSign p ab.2 else 1)) =
            if i ∈ S then -p / (1 - p) else 1 := by
        intro i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, h1bit_both]
        · simp only [hi, ↓reduceIte, h1bit_none]
      simp_rw [hterm, prod_ite_mem, univ_inter, prod_const]
    · have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
        by_contra hall
        push Not at hall
        exact hST (Finset.ext fun i => ⟨fun hi => (hall i).1 hi,
          fun hi => by_contra fun hS => (hall i).2 hS hi⟩)
      obtain ⟨i, hi⟩ := hex
      refine prod_eq_zero (mem_univ i) ?_
      rcases hi with ⟨hS, hT⟩ | ⟨hS, hT⟩
      · simp only [hS, hT, ↓reduceIte, h1bit_left]
      · simp only [hS, hT, ↓reduceIte, h1bit_right]
  rw [hexp] at hzero
  simp_rw [hcouple] at hzero
  simpa [sq, mul_comm] using hzero

/-! ### Clamping Test Function and Reverse Hypercontractivity for Negative Correlation -/

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clamp01_mem_Icc (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem abs_sub_clamp01_le_abs_sub {t y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |t - clamp01 t| ≤ |t - y| := by
  unfold clamp01
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [min_eq_right (by linarith), max_eq_left ht0, sub_zero, abs_of_nonpos ht0,
      abs_of_nonpos (by linarith)]
    linarith
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht0.le, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left ht1.le, max_eq_right zero_le_one, abs_of_pos (by linarith),
        abs_of_pos (by linarith)]
      linarith

private theorem sq_sub_clamp01_le_sq (t : ℝ) : (t - clamp01 t) ^ 2 ≤ t ^ 2 := by
  have h := abs_sub_clamp01_le_abs_sub (t := t) (y := 0) le_rfl zero_le_one
  rw [sub_zero] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

private def truncSqDist (M t : ℝ) : ℝ := min (M ^ 2) ((t - clamp01 t) ^ 2)

private theorem truncSqDist_nonneg (M t : ℝ) : 0 ≤ truncSqDist M t :=
  le_min (sq_nonneg M) (sq_nonneg _)

private theorem truncSqDist_le_sq_sub_clamp01 (M t : ℝ) :
    truncSqDist M t ≤ (t - clamp01 t) ^ 2 :=
  min_le_right _ _

private theorem sq_sub_clamp01_le_truncSqDist_add_div {M : ℝ} (hM : 0 < M) (t : ℝ) :
    (t - clamp01 t) ^ 2 ≤ truncSqDist M t + t ^ 4 / M ^ 2 := by
  by_cases h : (t - clamp01 t) ^ 2 ≤ M ^ 2
  · rw [truncSqDist, min_eq_right h]
    linarith [div_nonneg (by positivity : 0 ≤ t ^ 4) (sq_nonneg M)]
  · push Not at h
    have ht2 : M ^ 2 ≤ t ^ 2 := h.le.trans (sq_sub_clamp01_le_sq t)
    have h4 : (t - clamp01 t) ^ 2 ≤ t ^ 4 / M ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hM)]
      calc (t - clamp01 t) ^ 2 * M ^ 2 ≤ t ^ 2 * M ^ 2 :=
            mul_le_mul_of_nonneg_right (sq_sub_clamp01_le_sq t) (sq_nonneg M)
        _ ≤ t ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)
        _ = t ^ 4 := by ring
    linarith [truncSqDist_nonneg M t]

private theorem lipschitzWith_truncSqDist {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith (Real.toNNReal (2 * M)) (truncSqDist M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simp only [Real.dist_eq, Real.coe_toNNReal (2 * M) (by positivity)]
  have hd_lip : |(|u - clamp01 u| - |v - clamp01 v|)| ≤ |u - v| := by
    have h1 : |u - clamp01 u| - |v - clamp01 v| ≤ |u - v| := by
      have hcv := clamp01_mem_Icc v
      have htri : |u - clamp01 u| ≤ |u - clamp01 v| :=
        abs_sub_clamp01_le_abs_sub hcv.1 hcv.2
      have htri2 : |u - clamp01 v| ≤ |u - v| + |v - clamp01 v| := by
        simpa [sub_add_sub_cancel] using abs_add_le (u - v) (v - clamp01 v)
      linarith
    have h2 : |v - clamp01 v| - |u - clamp01 u| ≤ |u - v| := by
      have hcu := clamp01_mem_Icc u
      have htri : |v - clamp01 v| ≤ |v - clamp01 u| :=
        abs_sub_clamp01_le_abs_sub hcu.1 hcu.2
      have htri2 : |v - clamp01 u| ≤ |v - u| + |u - clamp01 u| := by
        simpa [sub_add_sub_cancel] using abs_add_le (v - u) (u - clamp01 u)
      rw [abs_sub_comm v u] at htri2
      linarith
    exact abs_le.2 ⟨by linarith, h1⟩
  have hrew (t : ℝ) : truncSqDist M t = (min M |t - clamp01 t|) ^ 2 := by
    unfold truncSqDist
    rcases le_or_gt M |t - clamp01 t| with h | h
    · rw [min_eq_left h, min_eq_left]
      simpa only [sq_abs] using pow_le_pow_left₀ hM h 2
    · rw [min_eq_right h.le, min_eq_right, sq_abs]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h.le 2
  rw [hrew u, hrew v]
  set a := min M |u - clamp01 u|
  set b := min M |v - clamp01 v|
  have ha0 : 0 ≤ a := le_min hM (abs_nonneg _)
  have hb0 : 0 ≤ b := le_min hM (abs_nonneg _)
  have haM : a ≤ M := min_le_left _ _
  have hbM : b ≤ M := min_le_left _ _
  have hab : |a - b| ≤ |(|u - clamp01 u| - |v - clamp01 v|)| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
      (LipschitzWith.id.const_min M).dist_le_mul |u - clamp01 u| |v - clamp01 v|
  calc |a ^ 2 - b ^ 2| = |(a + b) * (a - b)| := by ring_nf
    _ = (a + b) * |a - b| := by rw [abs_mul, abs_of_nonneg (by linarith)]
    _ ≤ (2 * M) * |u - v| :=
        mul_le_mul (by linarith) (hab.trans hd_lip) (abs_nonneg _) (by positivity)

private theorem reverse_hypercontractivity_neg_corr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r μ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hμ0 : 0 ≤ μ)
    {H : (ι → Bool) → ℝ} (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) (hmean : μ ≤ 𝔼 x, H x) :
    μ ^ (2 / (1 - r)) ≤ 𝔼 x, H x * noiseOp (-r) H x := by
  let flipBit : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let flip : (ι → Bool) ≃ (ι → Bool) := Equiv.piCongrRight fun _ => flipBit
  let H' : (ι → Bool) → ℝ := fun x => H (flip x)
  have hfc_flip (S : Finset ι) : fourierCoeff H' S = (-1) ^ #S * fourierCoeff H S := by
    simp only [fourierCoeff, H', flip, flipBit]
    have hchi (x : ι → Bool) : chi ℝ S (fun i => !x i) = (-1) ^ #S * chi ℝ S x := by
      simp only [chi_eq_prod_signVal]
      have hbit (b : Bool) : signVal (!b) = -1 * signVal b := by cases b <;> norm_num [signVal]
      simp_rw [hbit, prod_mul_distrib, prod_const]
    have hfl : (fun x : ι → Bool => H (fun i => !x i) * chi ℝ S x) =
        fun x => (-1) ^ #S * (H (fun i => !x i) * chi ℝ S (fun i => !x i)) := by
      funext x
      rw [hchi x]
      have hsq : ((-1 : ℝ) ^ #S) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc H (fun i => !x i) * chi ℝ S x
          = ((-1 : ℝ) ^ #S) ^ 2 * (H (fun i => !x i) * chi ℝ S x) := by rw [hsq, one_mul]
        _ = (-1) ^ #S * (H (fun i => !x i) * ((-1) ^ #S * chi ℝ S x)) := by ring
    change 𝔼 x : ι → Bool, H (fun i => !x i) * chi ℝ S x = _
    rw [hfl, ← mul_expect]
    congr 1
    exact Fintype.expect_equiv flip (fun x => H (flip x) * chi ℝ S (flip x))
      (fun y => H y * chi ℝ S y) (fun _ => rfl)
  have hcorr_eq : 𝔼 x, H x * noiseOp (-r) H x = 𝔼 x, H x * noiseOp r H' x := by
    rw [expect_mul_noiseOp_eq_sum, expect_mul_noiseOp_eq_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [hfc_flip S, show -r = r * (-1) by ring, mul_pow]
    ring
  rw [hcorr_eq]
  have hrhc := Cslib.BitString.lpNorm_mul_lpNorm_le_expect_mul_noiseOp
    (r := -r) (s := -r) (ρ := r) (by linarith) (by linarith) (by linarith) (by linarith) hr0.le
    (by rw [show (-r) * (-r) = r ^ 2 by ring, Real.sqrt_sq hr0.le])
    (f := H) (g := H') (fun x => (hH x).1) (fun x => (hH (flip x)).1)
  have hnorm_eq : Cslib.lpNorm (1 + -r) H' = Cslib.lpNorm (1 + -r) H :=
    Cslib.lpNorm_equiv flip (1 + -r) H
  have h1r : 0 < 1 - r := by linarith
  have hnorm_lb : μ ^ (1 / (1 - r)) ≤ Cslib.lpNorm (1 + -r) H := by
    rw [Cslib.lpNorm_of_nonneg _ (fun x => (hH x).1), show (1 : ℝ) + -r = 1 - r by ring, one_div]
    refine Real.rpow_le_rpow hμ0 (hmean.trans (expect_le_expect fun x _ => ?_))
      (inv_nonneg.2 h1r.le)
    rcases (hH x).1.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow h1r.ne']
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hpos (hH x).2 (by linarith : 1 - r ≤ 1)
  have hprod : μ ^ (2 / (1 - r)) ≤ Cslib.lpNorm (1 + -r) H * Cslib.lpNorm (1 + -r) H' := by
    rw [hnorm_eq]
    calc μ ^ (2 / (1 - r)) = μ ^ (1 / (1 - r) + 1 / (1 - r)) := by ring_nf
      _ = μ ^ (1 / (1 - r)) * μ ^ (1 / (1 - r)) := by
          rcases hμ0.eq_or_lt with rfl | hμpos
          · rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul]
          · exact Real.rpow_add hμpos _ _
      _ ≤ Cslib.lpNorm (1 + -r) H * Cslib.lpNorm (1 + -r) H :=
          mul_le_mul hnorm_lb hnorm_lb (by positivity) (Cslib.lpNorm_nonneg _ _)
  exact hprod.trans hrhc

/-! ### Intersecting-Family Influential-Coordinate Theorem -/

/-- **Intersecting-family influential-coordinate theorem (`p`-biased dictatorship test)**:
for any `p ∈ [1/4, 1/2)` and `γ > 0`, there exist dimension-free constants `θ ∈ (0, 1)` and
`τ > 0` such that every function `g : (ι → Bool) → [0, 1]` with `μ_p`-expectation at least `γ`
and `g x * g y = 0` on every disjoint pair `(x, y)` has a coordinate `i : ι` with `p`-biased noisy
influence `biasedNoisyInfluence p θ g i > τ`. -/
theorem exists_large_biasedNoisyInfluence_of_disjoint_zero {p γ : ℝ}
    (hp1 : 1 / 4 ≤ p) (hp2 : p < 1 / 2) (hγ : 0 < γ) :
    ∃ θ τ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < τ ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ),
        (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        γ ≤ bernoulliAverage p g →
        (∀ x y : ι → Bool, (∀ i, ¬ (x i = true ∧ y i = true)) → g x * g y = 0) →
        ∃ i : ι, τ < biasedNoisyInfluence p θ g i := by
  have hp0 : 0 < p := by linarith
  have hp_lt1 : p < 1 := by linarith
  set r := p / (1 - p)
  have hr0 : 0 < r := div_pos hp0 (by linarith)
  have hr1 : r < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1r : 0 < 1 - r := by linarith
  set cRHC := (γ / 2) ^ (2 / (1 - r))
  have hcRHC : 0 < cRHC := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨d₀, hd₀⟩ := exists_pow_lt_of_lt_one (div_pos hcRHC (by norm_num : (0 : ℝ) < 4)) hr1
  have hθ_ex : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 1 - θ ^ (2 * d₀) ≤ cRHC / 4 := by
    have hpos : 0 < min (1 / 2) (cRHC / (8 * (d₀ : ℝ) + 8)) := by positivity
    refine ⟨1 - min (1 / 2) (cRHC / (8 * (d₀ : ℝ) + 8)), ?_, ?_, ?_⟩
    · linarith [min_le_left (1 / 2 : ℝ) (cRHC / (8 * (d₀ : ℝ) + 8))]
    · linarith
    · set δ := min (1 / 2) (cRHC / (8 * (d₀ : ℝ) + 8))
      have hδ0 : 0 ≤ δ := hpos.le
      have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hbern := one_add_mul_sub_le_pow (a := 1 - δ) (by linarith) (2 * d₀)
      have hδc : (2 * d₀ : ℝ) * δ ≤ cRHC / 4 := by
        have hle : δ ≤ cRHC / (8 * (d₀ : ℝ) + 8) := min_le_right _ _
        calc (2 * d₀ : ℝ) * δ ≤ (2 * d₀ : ℝ) * (cRHC / (8 * (d₀ : ℝ) + 8)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ ≤ cRHC / 4 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
              nlinarith
      push_cast at hbern
      linarith
  obtain ⟨θ, hθ0, hθ1, hθ_d₀⟩ := hθ_ex
  set η₀ := min (γ / 2) (cRHC / 4)
  have hη₀ : 0 < η₀ := lt_min (by linarith) (by positivity)
  set δ₀ := η₀ ^ 2
  have hδ₀ : 0 < δ₀ := sq_pos_of_pos hη₀
  have hθ2_1 : θ ^ 2 < 1 := by nlinarith
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (div_pos hδ₀ (by norm_num : (0 : ℝ) < 3)) hθ2_1
  set k := max d₀ (max 1 k₀)
  have hk_d₀ : d₀ ≤ k := le_max_left _ _
  have hk_pos : 1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_θ : θ ^ (2 * k) ≤ δ₀ / 3 := by
    rw [pow_mul]
    exact (pow_le_pow_of_le_one (sq_nonneg θ) hθ2_1.le
      (le_trans (le_max_right _ _) (le_max_right _ _))).trans hk₀.le
  set M := Real.sqrt (3 * (9 : ℝ) ^ k / δ₀)
  have hM_pos : 0 < M := Real.sqrt_pos.2 (by positivity)
  have hM_tail : (9 : ℝ) ^ k / M ^ 2 ≤ δ₀ / 3 := by
    rw [Real.sq_sqrt (by positivity)]
    have hδ₀_ne : δ₀ ≠ 0 := hδ₀.ne'
    have h9_ne : (9 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    rfl
  set A := 10 * (2 * M)
  have hA_pos : 0 < A := by positivity
  set Cfac := Real.sqrt 3 / 3 * Real.sqrt (max 13 (5 * 3)) ^ k * (k : ℝ)
  have hCfac_pos : 0 < Cfac := by
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    positivity
  set τ := ((δ₀ / (4 * A)) ^ 3 / Cfac) ^ 2
  have hτ_pos : 0 < τ := by positivity
  have hinv_lt : A * (Cfac * Real.sqrt τ) ^ ((1 : ℝ) / 3) < δ₀ / 3 := by
    rw [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hCfac_pos.ne',
      show ((δ₀ / (4 * A)) ^ 3 : ℝ) = (δ₀ / (4 * A)) ^ (3 : ℝ) by norm_cast,
      ← Real.rpow_mul (by positivity)]
    norm_num
    have hA_ne : A ≠ 0 := hA_pos.ne'
    rw [show A * (δ₀ / (4 * A)) = δ₀ / 4 by field_simp]
    linarith
  refine ⟨θ, τ, hθ0, hθ1, hτ_pos, ?_⟩
  intro ι _ _ g hg hmean hdisj
  by_contra hno
  push Not at hno
  let qCoeff : Finset ι → ℝ := fun S =>
    if #S ≤ k then θ ^ #S * biasedFourierCoeff p g S else 0
  have hq_deg : ∀ S, k < #S → qCoeff S = 0 := fun S hS => ite_eq_right (not_le.2 hS)
  have hg_sq_le : ∑ S, biasedFourierCoeff p g S ^ 2 ≤ 1 := by
    rw [← bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp0 hp_lt1]
    calc bernoulliAverage p (fun x => g x ^ 2)
        ≤ bernoulliAverage p (fun _ => 1) :=
          bernoulliAverage_mono hp0.le hp_lt1.le fun x => by
            have := hg x; nlinarith
      _ = 1 := bernoulliAverage_const p 1
  have hq_sq_le : ∑ S, qCoeff S ^ 2 ≤ 1 := by
    refine le_trans (sum_le_sum fun S _ => ?_) hg_sq_le
    dsimp only [qCoeff]
    split_ifs
    · rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (sq_nonneg θ) (by nlinarith) |> fun h => by
          simpa only [← pow_mul, mul_comm 2] using h)
    · simpa using sq_nonneg (biasedFourierCoeff p g S)
  have hq_var : ∑ S with S ≠ ∅, qCoeff S ^ 2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans hq_sq_le
  have hq_inf : ∀ t : ι, multilinearInfluence qCoeff t ≤ τ := by
    intro t
    refine le_trans ?_ (hno t)
    rw [multilinearInfluence_def, biasedNoisyInfluence]
    refine sum_le_sum fun S _ => ?_
    dsimp only [qCoeff]
    split_ifs
    · rw [mul_pow, ← pow_mul, mul_comm #S 2]
    · rw [zero_pow two_ne_zero]
      exact mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg θ) #S) (sq_nonneg _)
  let μp : ι → Measure ℝ := fun _ => biasedRademacher p hp0.le hp_lt1.le
  let νu : ι → Measure ℝ := fun _ => rademacher
  have hμp : ∀ i, HasFourthMomentBound 3 (μp i) :=
    fun _ => hasFourthMomentBound_biasedRademacher hp1 hp2.le
  have hνu : ∀ i, HasFourthMomentBound 3 (νu i) :=
    fun _ => hasFourthMomentBound_rademacher
  have hψ_μp : ∫ z, truncSqDist M (multilinearEval qCoeff z) ∂Measure.pi μp ≤ δ₀ / 3 := by
    rw [integral_pi_biasedRademacher hp0 hp_lt1]
    have hpt (x : ι → Bool) :
        truncSqDist M (multilinearEval qCoeff (fun i => biasedSign p (x i))) ≤
          (multilinearEval qCoeff (fun i => biasedSign p (x i)) - pBiasedNoiseOp p θ g x) ^ 2 := by
      have hT_Icc := pBiasedNoiseOp_mem_Icc hp0.le hp_lt1.le hθ0.le hθ1.le hg x
      have h1 := truncSqDist_le_sq_sub_clamp01 M
        (multilinearEval qCoeff (fun i => biasedSign p (x i)))
      have h2 := abs_sub_clamp01_le_abs_sub
        (t := multilinearEval qCoeff (fun i => biasedSign p (x i))) hT_Icc.1 hT_Icc.2
      exact h1.trans (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2)
    have hdiff_coeff (S : Finset ι) :
        biasedFourierCoeff p (fun x =>
          multilinearEval qCoeff (fun i => biasedSign p (x i)) - pBiasedNoiseOp p θ g x) S =
          if #S ≤ k then 0 else -(θ ^ #S * biasedFourierCoeff p g S) := by
      have hsub : (fun x => multilinearEval qCoeff (fun i => biasedSign p (x i)) -
            pBiasedNoiseOp p θ g x) =
          fun x => multilinearEval
            (fun T => qCoeff T - θ ^ #T * biasedFourierCoeff p g T)
            (fun i => biasedSign p (x i)) := by
        funext x
        rw [pBiasedNoiseOp_eq_multilinearEval hp0 hp_lt1 θ g x,
          multilinearEval_def, multilinearEval_def, multilinearEval_def, ← sum_sub_distrib]
        exact sum_congr rfl fun T _ => by ring
      rw [hsub, biasedFourierCoeff_multilinearEval hp0 hp_lt1]
      dsimp only [qCoeff]
      split_ifs <;> ring
    calc bernoulliAverage p (fun x =>
            truncSqDist M (multilinearEval qCoeff (fun i => biasedSign p (x i))))
        ≤ bernoulliAverage p (fun x =>
            (multilinearEval qCoeff (fun i => biasedSign p (x i)) -
              pBiasedNoiseOp p θ g x) ^ 2) :=
          bernoulliAverage_mono hp0.le hp_lt1.le hpt
      _ = ∑ S, (if #S ≤ k then (0 : ℝ) else -(θ ^ #S * biasedFourierCoeff p g S)) ^ 2 := by
          rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp0 hp_lt1]
          exact sum_congr rfl fun S _ => by rw [hdiff_coeff S]
      _ ≤ ∑ S, θ ^ (2 * k) * biasedFourierCoeff p g S ^ 2 := by
          refine sum_le_sum fun S _ => ?_
          split_ifs with hS
          · simp only [zero_pow two_ne_zero]
            exact mul_nonneg (pow_nonneg hθ0.le _) (sq_nonneg _)
          · push Not at hS
            rw [neg_sq, mul_pow, ← pow_mul, mul_comm #S 2]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one hθ0.le hθ1.le (by omega)) (sq_nonneg _)
      _ = θ ^ (2 * k) * ∑ S, biasedFourierCoeff p g S ^ 2 := by rw [← mul_sum]
      _ ≤ θ ^ (2 * k) * 1 := mul_le_mul_of_nonneg_left hg_sq_le (pow_nonneg hθ0.le _)
      _ ≤ δ₀ / 3 := by linarith
  have hinv := abs_integral_comp_multilinearEval_sub_le_of_lipschitzWith μp νu hμp hνu hq_deg
    hq_var hq_inf (lipschitzWith_truncSqDist hM_pos.le)
  have hinv' : |∫ z, truncSqDist M (multilinearEval qCoeff z) ∂Measure.pi μp -
        ∫ z, truncSqDist M (multilinearEval qCoeff z) ∂Measure.pi νu| < δ₀ / 3 := by
    refine hinv.trans_lt ?_
    rw [Real.coe_toNNReal (2 * M) (by positivity)]
    have heq_rhs : 10 * (2 * M) *
        (Real.sqrt 3 / 3 * Real.sqrt (max 13 (5 * 3)) ^ k * Real.sqrt τ * k) ^ ((1 : ℝ) / 3) =
        A * (Cfac * Real.sqrt τ) ^ ((1 : ℝ) / 3) := by
      dsimp only [A, Cfac]
      congr 2
      ring
    rw [heq_rhs]
    exact hinv_lt
  have hψ_νu : ∫ z, truncSqDist M (multilinearEval qCoeff z) ∂Measure.pi νu < 2 * δ₀ / 3 := by
    linarith [(abs_sub_lt_iff.1 hinv').2]
  let Qu : (ι → Bool) → ℝ := fun x => multilinearEval qCoeff (fun i => signVal (x i))
  let H : (ι → Bool) → ℝ := fun x => clamp01 (Qu x)
  have hQ4_νu : ∫ z, multilinearEval qCoeff z ^ 4 ∂Measure.pi νu ≤ (9 : ℝ) ^ k := by
    have hbon := integral_multilinearEval_pow_four_le νu (fun _ => hasInvarianceMoments_rademacher)
      hq_deg
    have hsq1 : (∑ S, qCoeff S ^ 2) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ ∑ S, qCoeff S ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    calc ∫ z, multilinearEval qCoeff z ^ 4 ∂Measure.pi νu
        ≤ (9 : ℝ) ^ k * (∑ S, qCoeff S ^ 2) ^ 2 := hbon
      _ ≤ (9 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = (9 : ℝ) ^ k := mul_one _
  have hL2_lt : 𝔼 x, (Qu x - H x) ^ 2 < δ₀ := by
    have hE2 : 𝔼 x, truncSqDist M (Qu x) =
        ∫ z, truncSqDist M (multilinearEval qCoeff z) ∂Measure.pi νu :=
      (integral_pi_rademacher (fun z => truncSqDist M (multilinearEval qCoeff z))).symm
    have hE3 : 𝔼 x, Qu x ^ 4 = ∫ z, multilinearEval qCoeff z ^ 4 ∂Measure.pi νu :=
      (integral_pi_rademacher (fun z => multilinearEval qCoeff z ^ 4)).symm
    have hpt_le : 𝔼 x, (Qu x - H x) ^ 2 ≤
        𝔼 x, (truncSqDist M (Qu x) + Qu x ^ 4 / M ^ 2) :=
      expect_le_expect fun x _ => sq_sub_clamp01_le_truncSqDist_add_div hM_pos (Qu x)
    rw [expect_add_distrib, ← expect_div, hE2, hE3] at hpt_le
    have hdiv : (∫ z, multilinearEval qCoeff z ^ 4 ∂Measure.pi νu) / M ^ 2 ≤ δ₀ / 3 :=
      (div_le_div_of_nonneg_right hQ4_νu (sq_nonneg M)).trans hM_tail
    linarith
  set η := Real.sqrt (𝔼 x, (Qu x - H x) ^ 2)
  have hη_nonneg : 0 ≤ η := Real.sqrt_nonneg _
  have hη_lt : η < η₀ := by
    rw [Real.sqrt_lt' hη₀]
    exact hL2_lt
  have hQu_mean : 𝔼 x, Qu x = bernoulliAverage p g := by
    have h1 := fourierCoeff_multilinearEval_signVal qCoeff ∅
    rw [fourierCoeff_empty] at h1
    rw [h1]
    dsimp only [qCoeff]
    simp only [card_empty, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, biasedFourierCoeff_empty]
  have hmean_diff : |𝔼 x, Qu x - 𝔼 x, H x| ≤ η := by
    rw [← expect_sub_distrib]
    have habs : |𝔼 x, (Qu x - H x)| ≤ 𝔼 x, |Qu x - H x| :=
      abs_expect_le _
    have hcs : (𝔼 x, |Qu x - H x|) ^ 2 ≤ 𝔼 x, (Qu x - H x) ^ 2 := by
      simpa only [sq_abs] using sq_expect_le_expect_sq (fun x => |Qu x - H x|)
    exact habs.trans (Real.le_sqrt_of_sq_le hcs)
  have hH_mean : γ / 2 ≤ 𝔼 x, H x := by
    have hη_le_half : η ≤ γ / 2 := hη_lt.le.trans (min_le_left _ _)
    have hsub := (abs_sub_le_iff.1 hmean_diff).1
    linarith
  have hH_rhc : cRHC ≤ 𝔼 x, H x * noiseOp (-r) H x :=
    reverse_hypercontractivity_neg_corr hr0 hr1 (by linarith) (fun x => clamp01_mem_Icc (Qu x))
      hH_mean
  have hQu_corr : |𝔼 x, Qu x * noiseOp (-r) Qu x| ≤ cRHC / 4 := by
    rw [expect_mul_noiseOp_eq_sum]
    dsimp only [Qu]
    simp_rw [fourierCoeff_multilinearEval_signVal qCoeff]
    have hvanish := sum_rho_pow_mul_biasedFourierCoeff_sq_eq_zero hp0 hp2 hdisj
    have hrho_eq : -p / (1 - p) = -r := by dsimp only [r]; rw [neg_div]
    rw [hrho_eq] at hvanish
    have hdiff : ∑ S, (-r) ^ #S * (qCoeff S * qCoeff S) =
        ∑ S, (-r) ^ #S * ((if #S ≤ k then θ ^ (2 * #S) else 0) - 1) *
          biasedFourierCoeff p g S ^ 2 := by
      calc ∑ S, (-r) ^ #S * (qCoeff S * qCoeff S)
          = ∑ S, (-r) ^ #S * (qCoeff S * qCoeff S) -
              ∑ S, (-r) ^ #S * biasedFourierCoeff p g S ^ 2 := by
                rw [hvanish, sub_zero]
        _ = ∑ S, ((-r) ^ #S * (qCoeff S * qCoeff S) -
              (-r) ^ #S * biasedFourierCoeff p g S ^ 2) := (sum_sub_distrib _ _).symm
        _ = ∑ S, (-r) ^ #S * ((if #S ≤ k then θ ^ (2 * #S) else 0) - 1) *
              biasedFourierCoeff p g S ^ 2 := by
            refine sum_congr rfl fun S _ => ?_
            dsimp only [qCoeff]
            split_ifs
            · rw [show θ ^ (2 * #S) = (θ ^ #S) ^ 2 by rw [mul_comm, pow_mul]]
              ring
            · ring
    rw [hdiff]
    calc |∑ S, (-r) ^ #S * ((if #S ≤ k then θ ^ (2 * #S) else 0) - 1) *
            biasedFourierCoeff p g S ^ 2|
        ≤ ∑ S, |(-r) ^ #S * ((if #S ≤ k then θ ^ (2 * #S) else 0) - 1) *
            biasedFourierCoeff p g S ^ 2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ S, (cRHC / 4) * biasedFourierCoeff p g S ^ 2 := by
          refine sum_le_sum fun S _ => ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hr0,
            abs_of_nonneg (sq_nonneg (biasedFourierCoeff p g S))]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          by_cases hS : #S < d₀
          · have hSk : #S ≤ k := le_trans hS.le hk_d₀
            rw [ite_eq_left hSk]
            have hθle : θ ^ (2 * #S) ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
            have hθge : θ ^ (2 * d₀) ≤ θ ^ (2 * #S) :=
              pow_le_pow_of_le_one hθ0.le hθ1.le (by omega)
            rw [abs_of_nonpos (by linarith)]
            calc r ^ #S * -(θ ^ (2 * #S) - 1) ≤ 1 * (1 - θ ^ (2 * d₀)) :=
                  mul_le_mul (pow_le_one₀ hr0.le hr1.le) (by linarith) (by linarith) zero_le_one
              _ ≤ cRHC / 4 := by linarith
          · push Not at hS
            have hcoeff_le : |(if #S ≤ k then θ ^ (2 * #S) else 0) - 1| ≤ 1 := by
              split_ifs
              · have h0 : 0 ≤ θ ^ (2 * #S) := pow_nonneg hθ0.le _
                have h1 : θ ^ (2 * #S) ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
                rw [abs_of_nonpos (by linarith)]; linarith
              · norm_num
            calc r ^ #S * |(if #S ≤ k then θ ^ (2 * #S) else 0) - 1|
                ≤ r ^ d₀ * 1 :=
                  mul_le_mul (pow_le_pow_of_le_one hr0.le hr1.le hS) hcoeff_le
                    (abs_nonneg _) (pow_nonneg hr0.le _)
              _ ≤ cRHC / 4 := by linarith [hd₀]
      _ = (cRHC / 4) * ∑ S, biasedFourierCoeff p g S ^ 2 := by rw [← mul_sum]
      _ ≤ (cRHC / 4) * 1 := mul_le_mul_of_nonneg_left hg_sq_le (by positivity)
      _ = cRHC / 4 := mul_one _
  have hT_contr (f : (ι → Bool) → ℝ) : 𝔼 x, noiseOp (-r) f x ^ 2 ≤ 𝔼 x, f x ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq, expect_sq_eq_sum_fourierCoeff_sq]
    refine sum_le_sum fun S _ => sq_fourierCoeff_noiseOp_le ?_ f S
    rw [abs_neg, abs_of_pos hr0]
    exact hr1.le
  have hH_L2 : 𝔼 x, H x ^ 2 ≤ 1 := by
    calc 𝔼 x, H x ^ 2 ≤ 𝔼 x, (1 : ℝ) :=
          expect_le_expect fun x _ => by
            have := clamp01_mem_Icc (Qu x); nlinarith
      _ = 1 := Fintype.expect_const 1
  have hQu_L2 : 𝔼 x, Qu x ^ 2 ≤ 1 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    dsimp only [Qu]
    simp_rw [fourierCoeff_multilinearEval_signVal qCoeff]
    exact hq_sq_le
  have hcs_bound (a b : (ι → Bool) → ℝ) :
      |𝔼 x, a x * b x| ≤ Real.sqrt (𝔼 x, a x ^ 2) * Real.sqrt (𝔼 x, b x ^ 2) := by
    have hsq := expect_mul_sq_le_sq_mul_sq univ a b
    have h0 : 0 ≤ Real.sqrt (𝔼 x, a x ^ 2) * Real.sqrt (𝔼 x, b x ^ 2) := by positivity
    refine abs_le_of_sq_le_sq ?_ h0
    rw [mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    exact hsq
  have hterm1 : |𝔼 x, (H x - Qu x) * noiseOp (-r) H x| ≤ η := by
    have h1 := hcs_bound (fun x => H x - Qu x) (noiseOp (-r) H)
    have hsym : 𝔼 x, (H x - Qu x) ^ 2 = 𝔼 x, (Qu x - H x) ^ 2 :=
      expect_congr rfl fun x _ => by ring
    have hT : Real.sqrt (𝔼 x, noiseOp (-r) H x ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt ((hT_contr H).trans hH_L2)).trans_eq Real.sqrt_one
    rw [hsym] at h1
    exact h1.trans (mul_le_of_le_one_right hη_nonneg hT)
  have hterm2 : |𝔼 x, Qu x * noiseOp (-r) (fun y => H y - Qu y) x| ≤ η := by
    have h1 := hcs_bound Qu (noiseOp (-r) (fun y => H y - Qu y))
    have hQ1 : Real.sqrt (𝔼 x, Qu x ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt hQu_L2).trans_eq Real.sqrt_one
    have hsym : 𝔼 x, (H x - Qu x) ^ 2 = 𝔼 x, (Qu x - H x) ^ 2 :=
      expect_congr rfl fun x _ => by ring
    have hT : Real.sqrt (𝔼 x, noiseOp (-r) (fun y => H y - Qu y) x ^ 2) ≤ η := by
      have := hT_contr (fun y => H y - Qu y)
      rw [hsym] at this
      exact Real.sqrt_le_sqrt this
    exact h1.trans (by
      calc Real.sqrt (𝔼 x, Qu x ^ 2) * Real.sqrt (𝔼 x, noiseOp (-r) (fun y => H y - Qu y) x ^ 2)
          ≤ 1 * η := mul_le_mul hQ1 hT (Real.sqrt_nonneg _) zero_le_one
        _ = η := one_mul η)
  have hsplit_corr : 𝔼 x, H x * noiseOp (-r) H x - 𝔼 x, Qu x * noiseOp (-r) Qu x =
      𝔼 x, (H x - Qu x) * noiseOp (-r) H x +
        𝔼 x, Qu x * noiseOp (-r) (fun y => H y - Qu y) x := by
    rw [← expect_sub_distrib, ← expect_add_distrib]
    refine expect_congr rfl fun x _ => ?_
    rw [noiseOp_sub]
    ring
  have hH_upper : 𝔼 x, H x * noiseOp (-r) H x < 3 * cRHC / 4 := by
    have hη_lt_q : η < cRHC / 4 := hη_lt.trans_le (min_le_right _ _)
    have h1 := le_abs_self (𝔼 x, Qu x * noiseOp (-r) Qu x)
    have h2 := le_abs_self (𝔼 x, (H x - Qu x) * noiseOp (-r) H x)
    have h3 := le_abs_self (𝔼 x, Qu x * noiseOp (-r) (fun y => H y - Qu y) x)
    linarith
  linarith

end CslibFrontier.BooleanAnalysis
