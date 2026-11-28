module

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.Probability.Gaussian.Quadrant
public import CslibFrontier.Foundations.Probability.Gaussian.BorellTwoFunction
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.MeasureTheory.MeasurableSpace.Embedding
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Gaussian.NoiseOperator
public import CslibFrontier.Foundations.Probability.Multilinear.Basic
public import CslibFrontier.Foundations.Probability.SmoothTests
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# `q`-Biased Boolean Analysis and General `B`-Reasonable Invariance Principle

This module develops `q`-biased Fourier analysis on the product space `{0, 1}^ι_{(q)}`:
* standardized `q`-biased characters, Fourier coefficients, inversion, and Plancherel/Parseval;
* coordinate influence (`biasedInfluence`), the Beckner noise operator (`becknerOp`), noise
  stability (`biasedNoiseStability`), and notable-coordinate cardinality bounds
  (`card_filter_biasedInfluence_becknerOp_ge_le`);
* a general `B`-reasonable Bonami fourth-moment bound and `C³` Lindeberg invariance principle for
  independent random variables with matching first two moments (without requiring vanishing third
  moments).

## Main definitions

* `Cslib.BitString.biasedBit`, `Cslib.BitString.biasedChi`, `Cslib.BitString.biasedFourierCoeff`:
  the orthonormal `q`-biased Fourier basis.
* `Cslib.BitString.biasedInfluence`: coordinate influence on `{0, 1}^ι_{(q)}`.
* `Cslib.BitString.becknerOp`: the `q`-biased Beckner noise operator `T_ρ`.
* `Cslib.BitString.biasedNoiseStability`: `q`-biased noise stability `S_ρ(f)`.
* `Cslib.BitString.HasSecondMoments`: matching-first-two-moments and `B`-reasonableness interface.

## Main results

* `Cslib.BitString.biasedInfluence_eq_sum_sq`, `Cslib.BitString.biasedFourierCoeff_becknerOp`,
  `Cslib.BitString.biasedNoiseStability_eq_sum`: Fourier characterizations of influence, noise, and
  stability.
* `Cslib.BitString.card_filter_biasedInfluence_becknerOp_ge_le`: bound on the number of notable
  coordinates of a smoothed function.
* `Cslib.BitString.integral_multilinearEval_pow_four_le_general`,
  `Cslib.BitString.abs_integral_comp_multilinearEval_sub_le_general`: general `B`-reasonable Bonami
  bound and `C³` Lindeberg invariance principle.
-/

public section

open MeasureTheory ProbabilityTheory Cslib.BitString Finset Real Filter
open scoped BigOperators ENNReal NNReal

namespace Cslib.BitString

/-! ### `q`-biased Fourier basis -/

/-- The standardized `q`-biased bit: `(1 - q) / √(q (1 - q))` at `true` and `-q / √(q (1 - q))`
at `false`. It has mean `0` and variance `1` under `Bernoulli(q)`. -/
noncomputable def biasedBit (q : ℝ) (b : Bool) : ℝ :=
  (if b then 1 - q else -q) / √(q * (1 - q))

theorem biasedBit_false (q : ℝ) : biasedBit q false = -q / √(q * (1 - q)) := by
  simp [biasedBit]

theorem biasedBit_true (q : ℝ) : biasedBit q true = (1 - q) / √(q * (1 - q)) := by
  simp [biasedBit]

/-- The `q`-biased Walsh character `χ_S(x) = ∏_{i ∈ S} φ_q(x_i)`. -/
noncomputable def biasedChi {ι : Type*} (q : ℝ) (S : Finset ι) (x : ι → Bool) : ℝ :=
  ∏ i ∈ S, biasedBit q (x i)

theorem biasedChi_eq {ι : Type*} (q : ℝ) (S : Finset ι) (x : ι → Bool) :
    biasedChi q S x = ∏ i ∈ S, biasedBit q (x i) := by
  rw [biasedChi]

/-- The `q`-biased Fourier coefficient `f̂(S) = E_q[f(x) χ_S(x)]`. -/
noncomputable def biasedFourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (f : (ι → Bool) → ℝ) (S : Finset ι) : ℝ :=
  bernoulliAverage q (fun x => f x * biasedChi q S x)

/-- The `q`-biased variance `Var_q[f] = E_q[(f - E_q[f])²]`. -/
noncomputable def biasedVariance {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (f : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage q (fun x => (f x - bernoulliAverage q f) ^ 2)

theorem biasedBit_mean (q : ℝ) :
    (1 - q) * biasedBit q false + q * biasedBit q true = 0 := by
  simp only [biasedBit, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem biasedBit_sq_mean {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (1 - q) * biasedBit q false ^ 2 + q * biasedBit q true ^ 2 = 1 := by
  have hpos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.2 hq1)
  simp only [biasedBit, Bool.false_eq_true, ite_false, ite_true, div_pow, sq_sqrt hpos.le]
  have hne : q * (1 - q) ≠ 0 := hpos.ne'
  field_simp
  ring

private theorem one_add_biasedBit_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : Bool) :
    1 + biasedBit q a * biasedBit q b = if a = b then (if a then q else 1 - q)⁻¹ else 0 := by
  have hpos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.2 hq1)
  have hq' : q ≠ 0 := hq0.ne'
  have h1q' : 1 - q ≠ 0 := (sub_pos.2 hq1).ne'
  have hsq : √(q * (1 - q)) * √(q * (1 - q)) = q * (1 - q) := mul_self_sqrt hpos.le
  cases a <;> cases b <;>
    simp only [biasedBit, Bool.false_eq_true, ite_false, ite_true,
      Bool.true_eq_false, div_mul_div_comm, hsq]
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring

section BiasedFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Orthonormality of the `q`-biased Walsh characters. -/
theorem bernoulliAverage_biasedChi_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (S T : Finset ι) :
    bernoulliAverage q (fun x => biasedChi q S x * biasedChi q T x) = if S = T then 1 else 0 := by
  have hprod (x : ι → Bool) :
      biasedChi q S x * biasedChi q T x =
        ∏ i : ι, (if i ∈ S then biasedBit q (x i) else 1) *
          (if i ∈ T then biasedBit q (x i) else 1) := by
    simp only [biasedChi, prod_mul_distrib, prod_ite_mem, univ_inter]
  simp_rw [hprod]
  rw [bernoulliAverage_prod (g := fun i b =>
    (if i ∈ S then biasedBit q b else 1) * (if i ∈ T then biasedBit q b else 1))]
  by_cases hST : S = T
  · subst hST
    simp only [ite_true]
    refine prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, ← sq, biasedBit_sq_mean hq0 hq1]
    · simp only [hi, ite_false, mul_one]; ring
  · simp only [hST, ite_false]
    have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h
      push Not at h
      exact hST (Finset.ext fun i => ⟨fun hi => (h i).1 hi,
        fun hi => by_contra fun hS => (h i).2 hS hi⟩)
    obtain ⟨i, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩ := hex
    · refine prod_eq_zero (mem_univ i) ?_
      simp only [hiS, hiT, ite_true, ite_false, mul_one, biasedBit_mean q]
    · refine prod_eq_zero (mem_univ i) ?_
      simp only [hiS, hiT, ite_true, ite_false, one_mul, biasedBit_mean q]

/-- Fourier inversion on `{0, 1}^ι_{(q)}`. -/
theorem sum_biasedFourierCoeff_mul_biasedChi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S, biasedFourierCoeff q f S * biasedChi q S x = f x := by
  have hprod_one_add (a : ι → ℝ) (s : Finset ι) :
      ∏ i ∈ s, (1 + a i) = ∑ S ∈ s.powerset, ∏ i ∈ S, a i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, ih, powerset_insert, sum_union, sum_image]
      · rw [add_mul, one_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun S hS => ?_
        rw [prod_insert (fun h => hi (mem_powerset.1 hS h))]
      · intro S hS T hT hST
        have hiS : i ∉ S := fun h => hi (mem_powerset.1 hS h)
        have hiT : i ∉ T := fun h => hi (mem_powerset.1 hT h)
        rw [← erase_insert hiS, hST, erase_insert hiT]
      · rw [disjoint_left]
        intro S hS hS'
        rcases mem_image.1 hS' with ⟨T, _, rfl⟩
        exact hi (mem_powerset.1 hS (mem_insert_self i T))
  have hkernel (y : ι → Bool) :
      ∑ S : Finset ι, biasedChi q S y * biasedChi q S x =
        if y = x then (bernoulliWeight q x)⁻¹ else 0 := by
    have hexp : ∑ S : Finset ι, biasedChi q S y * biasedChi q S x =
        ∏ i : ι, (1 + biasedBit q (y i) * biasedBit q (x i)) := by
      rw [hprod_one_add, powerset_univ]
      refine sum_congr rfl fun S _ => ?_
      simp only [biasedChi, prod_mul_distrib]
    rw [hexp]
    simp_rw [one_add_biasedBit_mul hq0 hq1]
    by_cases hyx : y = x
    · subst hyx
      simp [bernoulliWeight, prod_inv_distrib]
    · simp only [hyx, ite_false]
      have hex : ∃ i, y i ≠ x i := Function.ne_iff.1 hyx
      obtain ⟨i, hi⟩ := hex
      exact prod_eq_zero (mem_univ i) (by simp [hi])
  simp only [biasedFourierCoeff, bernoulliAverage, sum_mul]
  rw [sum_comm]
  have hterm (y : ι → Bool) :
      ∑ S : Finset ι, bernoulliWeight q y * (f y * biasedChi q S y) * biasedChi q S x =
        bernoulliWeight q y * f y * ∑ S : Finset ι, biasedChi q S y * biasedChi q S x := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hterm, hkernel]
  rw [sum_eq_single x (fun y _ hyx => by simp [hyx]) (by simp)]
  simp only [ite_true]
  have hw : bernoulliWeight q x ≠ 0 := (bernoulliWeight_pos hq0 hq1 x).ne'
  field_simp

/-- Plancherel's identity on `{0, 1}^ι_{(q)}`. -/
theorem bernoulliAverage_mul_eq_sum_biasedFourierCoeff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (f g : (ι → Bool) → ℝ) :
    bernoulliAverage q (fun x => f x * g x) =
      ∑ S, biasedFourierCoeff q f S * biasedFourierCoeff q g S := by
  have h1 : (fun x => f x * g x) =
      fun x => ∑ S, (biasedFourierCoeff q f S * (g x * biasedChi q S x)) := by
    funext x
    conv_lhs => rw [← sum_biasedFourierCoeff_mul_biasedChi hq0 hq1 f x]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [h1, bernoulliAverage_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [bernoulliAverage_const_mul]
  rfl

/-- Parseval's identity on `{0, 1}^ι_{(q)}`. -/
theorem bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (f : (ι → Bool) → ℝ) :
    bernoulliAverage q (fun x => f x ^ 2) = ∑ S, biasedFourierCoeff q f S ^ 2 := by
  simpa only [sq] using bernoulliAverage_mul_eq_sum_biasedFourierCoeff hq0 hq1 f f

/-- The empty Fourier coefficient is the `q`-biased mean. -/
theorem biasedFourierCoeff_empty (q : ℝ) (f : (ι → Bool) → ℝ) :
    biasedFourierCoeff q f ∅ = bernoulliAverage q f := by
  simp [biasedFourierCoeff, biasedChi]

/-- The `q`-biased variance equals the sum of squared nonempty Fourier coefficients. -/
theorem biasedVariance_eq_sum_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : (ι → Bool) → ℝ) :
    biasedVariance q f = ∑ S with S ≠ ∅, biasedFourierCoeff q f S ^ 2 := by
  set μ := bernoulliAverage q f
  have h1 : biasedVariance q f = bernoulliAverage q (fun x => f x ^ 2) - μ ^ 2 := by
    have hpt : (fun x => (f x - μ) ^ 2) = fun x => f x ^ 2 - (2 * μ) * f x + μ ^ 2 :=
      funext fun x => by ring
    rw [biasedVariance, hpt, bernoulliAverage_add, bernoulliAverage_sub,
      bernoulliAverage_const_mul, bernoulliAverage_const]
    ring
  have hμ : μ = biasedFourierCoeff q f ∅ := (biasedFourierCoeff_empty q f).symm
  rw [h1, bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hq0 hq1 f, hμ]
  have hsplit := Finset.add_sum_erase (univ : Finset (Finset ι))
    (fun S => biasedFourierCoeff q f S ^ 2) (mem_univ (∅ : Finset ι))
  have herase : (univ.erase (∅ : Finset ι)) = univ.filter (fun S : Finset ι => S ≠ ∅) := by
    ext S; simp
  rw [herase] at hsplit
  linarith

/-- Every `[0, 1]`-valued function has `q`-biased variance at most `1`. -/
theorem biasedVariance_le_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {f : (ι → Bool) → ℝ}
    (hf01 : ∀ x, f x ∈ Set.Icc 0 1) :
    biasedVariance q f ≤ 1 := by
  have hsq : bernoulliAverage q (fun x => f x ^ 2) ≤ 1 := by
    calc bernoulliAverage q (fun x => f x ^ 2)
        ≤ bernoulliAverage q (fun _ => (1 : ℝ)) :=
          bernoulliAverage_mono hq0.le hq1.le fun x => by
            nlinarith [(hf01 x).1, (hf01 x).2]
      _ = 1 := bernoulliAverage_const q 1
  have h1 : biasedVariance q f =
      bernoulliAverage q (fun x => f x ^ 2) - bernoulliAverage q f ^ 2 := by
    set μ := bernoulliAverage q f
    have hpt : (fun x => (f x - μ) ^ 2) = fun x => f x ^ 2 - (2 * μ) * f x + μ ^ 2 :=
      funext fun x => by ring
    rw [biasedVariance, hpt, bernoulliAverage_add, bernoulliAverage_sub,
      bernoulliAverage_const_mul, bernoulliAverage_const]
    ring
  nlinarith [sq_nonneg (bernoulliAverage q f)]

/-- Fourier coefficients of a linear combination of characters recover the coefficients. -/
theorem biasedFourierCoeff_sum_mul_biasedChi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (c : Finset ι → ℝ) (T : Finset ι) :
    biasedFourierCoeff q (fun x => ∑ S, c S * biasedChi q S x) T = c T := by
  simp only [biasedFourierCoeff]
  have hpt : (fun x => (∑ S, c S * biasedChi q S x) * biasedChi q T x) =
      fun x => ∑ S, c S * (biasedChi q S x * biasedChi q T x) := by
    funext x; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  rw [hpt, bernoulliAverage_sum]
  simp_rw [bernoulliAverage_const_mul, bernoulliAverage_biasedChi_mul hq0 hq1]
  simp

/-! ### Coordinate influence, Beckner noise operator, and noise stability -/

/-- Coordinate influence on `{0, 1}^ι_{(q)}`:
`Inf_i(f) = E_{x_{-i}}[Var_{x_i}[f(x)]] = q (1 - q) E_q[(f(x^{i↦1}) - f(x^{i↦0}))²]`. -/
@[expose] noncomputable def biasedInfluence (q : ℝ) (i : ι) (f : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage q (fun x =>
    q * (1 - q) * (f (Function.update x i true) - f (Function.update x i false)) ^ 2)

theorem biasedInfluence_eq (q : ℝ) (i : ι) (f : (ι → Bool) → ℝ) :
    biasedInfluence q i f = bernoulliAverage q (fun x =>
      q * (1 - q) * (f (Function.update x i true) - f (Function.update x i false)) ^ 2) :=
  rfl

/-- Fourier formula for coordinate influence: `Inf_i(f) = ∑_{S ∋ i} f̂(S)²`. -/
theorem biasedInfluence_eq_sum_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : ι)
    (f : (ι → Bool) → ℝ) :
    biasedInfluence q i f = ∑ S with i ∈ S, biasedFourierCoeff q f S ^ 2 := by
  have hpos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.2 hq1)
  have hdiff_bit : biasedBit q true - biasedBit q false = (√(q * (1 - q)))⁻¹ := by
    simp only [biasedBit, ite_true, Bool.false_eq_true, ite_false]
    ring_nf
  let d : Finset ι → ℝ := fun T => if i ∈ T then 0 else biasedFourierCoeff q f (insert i T)
  let g : (ι → Bool) → ℝ := fun x => ∑ T, d T * biasedChi q T x
  have hg_eq (x : ι → Bool) :
      √(q * (1 - q)) * (f (Function.update x i true) - f (Function.update x i false)) = g x := by
    conv_lhs =>
      rw [← sum_biasedFourierCoeff_mul_biasedChi hq0 hq1 f (Function.update x i true),
        ← sum_biasedFourierCoeff_mul_biasedChi hq0 hq1 f (Function.update x i false),
        ← sum_sub_distrib, mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun S : Finset ι => i ∈ S)]
    have hnot : ∑ S ∈ univ.filter (fun S : Finset ι => i ∉ S),
        √(q * (1 - q)) * (biasedFourierCoeff q f S * biasedChi q S (Function.update x i true) -
          biasedFourierCoeff q f S * biasedChi q S (Function.update x i false)) = 0 := by
      refine sum_eq_zero fun S hS => ?_
      have hiS : i ∉ S := (mem_filter.1 hS).2
      have h1 : biasedChi q S (Function.update x i true) = biasedChi q S x :=
        prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hiS)]
      have h2 : biasedChi q S (Function.update x i false) = biasedChi q S x :=
        prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hiS)]
      rw [h1, h2, sub_self, mul_zero]
    rw [hnot, add_zero, sum_filter_mem_eq_sum_filter_notMem i]
    simp only [g, d, sum_filter]
    refine sum_congr rfl fun T _ => ?_
    by_cases hiT : i ∈ T
    · simp [hiT]
    · simp only [hiT, not_false_eq_true, ite_false, ite_true, biasedChi, prod_insert hiT,
        Function.update_self]
      have hprod (b : Bool) : ∏ j ∈ T, biasedBit q (Function.update x i b j) =
          ∏ j ∈ T, biasedBit q (x j) :=
        prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hiT)]
      rw [hprod true, hprod false]
      have hfac : √(q * (1 - q)) *
          (biasedFourierCoeff q f (insert i T) * (biasedBit q true * ∏ j ∈ T, biasedBit q (x j)) -
           biasedFourierCoeff q f (insert i T) * (biasedBit q false * ∏ j ∈ T, biasedBit q (x j))) =
          (√(q * (1 - q)) * (biasedBit q true - biasedBit q false)) *
            (biasedFourierCoeff q f (insert i T) * ∏ j ∈ T, biasedBit q (x j)) := by ring
      rw [hfac, hdiff_bit, mul_inv_cancel₀ (sqrt_pos.2 hpos).ne', one_mul]
  have hsq_eq : (fun x => q * (1 - q) *
        (f (Function.update x i true) - f (Function.update x i false)) ^ 2) = fun x => g x ^ 2 := by
    funext x
    rw [← hg_eq x, mul_pow, sq_sqrt hpos.le]
  rw [biasedInfluence, hsq_eq, bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hq0 hq1 g]
  simp_rw [g, biasedFourierCoeff_sum_mul_biasedChi hq0 hq1 d]
  rw [sum_filter_mem_eq_sum_filter_notMem i, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases hiT : i ∈ T <;> simp [d, hiT]

/-- Coordinate influence is nonnegative. -/
theorem biasedInfluence_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : ι) (f : (ι → Bool) → ℝ) :
    0 ≤ biasedInfluence q i f := by
  rw [biasedInfluence_eq_sum_sq hq0 hq1]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- Convexity of coordinate influence over finite averages:
`Inf_i(𝔼_{a ∈ s} f a) ≤ 𝔼_{a ∈ s} Inf_i(f a)`. -/
theorem biasedInfluence_average_le {α : Type*} {s : Finset α} (hs : s.Nonempty) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (i : ι) (f : α → (ι → Bool) → ℝ) :
    biasedInfluence q i (fun x => (∑ a ∈ s, f a x) / s.card) ≤
      (∑ a ∈ s, biasedInfluence q i (f a)) / s.card := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hcoeff (S : Finset ι) :
      biasedFourierCoeff q (fun x => (∑ a ∈ s, f a x) / s.card) S =
        (∑ a ∈ s, biasedFourierCoeff q (f a) S) / s.card := by
    have hpt : (fun x => (∑ a ∈ s, f a x) / s.card * biasedChi q S x) =
        fun x => (s.card : ℝ)⁻¹ * ∑ a ∈ s, f a x * biasedChi q S x := by
      funext x
      rw [div_eq_inv_mul, mul_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun a _ => by ring
    rw [biasedFourierCoeff, hpt, bernoulliAverage_const_mul, bernoulliAverage_sum, div_eq_inv_mul]
    rfl
  rw [biasedInfluence_eq_sum_sq hq0 hq1]
  simp_rw [biasedInfluence_eq_sum_sq hq0 hq1, hcoeff]
  rw [sum_comm, sum_div]
  refine sum_le_sum fun S _ => ?_
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcard) hcard]
  have hcs : (∑ a ∈ s, biasedFourierCoeff q (f a) S) ^ 2 ≤
      (s.card : ℝ) * ∑ a ∈ s, biasedFourierCoeff q (f a) S ^ 2 := by
    have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s,
        (biasedFourierCoeff q (f a) S - biasedFourierCoeff q (f b) S) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ s, ∑ b ∈ s,
          (biasedFourierCoeff q (f a) S - biasedFourierCoeff q (f b) S) ^ 2 =
        2 * ((s.card : ℝ) * ∑ a ∈ s, biasedFourierCoeff q (f a) S ^ 2 -
          (∑ a ∈ s, biasedFourierCoeff q (f a) S) ^ 2) := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        ← sum_mul, sq]
      rw [← mul_sum]
      ring
    linarith
  nlinarith

/-- One-coordinate Markov transition probability for the `q`-biased Beckner operator `T_ρ`. -/
@[expose] def becknerStep (q ρ : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | true, true => q + ρ * (1 - q)
  | true, false => (1 - ρ) * (1 - q)
  | false, true => (1 - ρ) * q
  | false, false => (1 - q) + ρ * q

theorem becknerStep_false_false (q ρ : ℝ) : becknerStep q ρ false false = (1 - q) + ρ * q := rfl
theorem becknerStep_false_true (q ρ : ℝ) : becknerStep q ρ false true = (1 - ρ) * q := rfl
theorem becknerStep_true_false (q ρ : ℝ) : becknerStep q ρ true false = (1 - ρ) * (1 - q) := rfl
theorem becknerStep_true_true (q ρ : ℝ) : becknerStep q ρ true true = q + ρ * (1 - q) := rfl

/-- The `q`-biased Beckner noise operator `T_ρ` on `{0, 1}^ι_{(q)}`. -/
@[expose] def becknerOp (q ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ y : ι → Bool, (∏ i, becknerStep q ρ (x i) (y i)) * f y

theorem becknerOp_apply (q ρ : ℝ) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    becknerOp q ρ f x = ∑ y : ι → Bool, (∏ i, becknerStep q ρ (x i) (y i)) * f y :=
  rfl

theorem becknerStep_nonneg {q ρ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hρ0 : -(q / (1 - q)) ≤ ρ) (hρ1 : ρ ≤ 1) (a b : Bool) :
    0 ≤ becknerStep q ρ a b := by
  have h1q : 0 < 1 - q := by linarith
  have hρ_mul : -q ≤ ρ * (1 - q) := by
    have := mul_le_mul_of_nonneg_right hρ0 h1q.le
    rwa [neg_mul, div_mul_cancel₀ _ h1q.ne'] at this
  cases a <;> cases b <;> simp only [becknerStep]
  · nlinarith
  · nlinarith
  · nlinarith
  · linarith

theorem becknerStep_sum_eq_one (q ρ : ℝ) (a : Bool) :
    becknerStep q ρ a false + becknerStep q ρ a true = 1 := by
  cases a <;> simp only [becknerStep] <;> ring

private theorem becknerStep_biasedBit (q ρ : ℝ) (a : Bool) :
    becknerStep q ρ a false * biasedBit q false + becknerStep q ρ a true * biasedBit q true =
      ρ * biasedBit q a := by
  cases a <;> simp only [becknerStep, biasedBit, Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- `T_ρ` preserves `[0, 1]`-valued functions for `q ∈ (0, 1/2]` and `ρ ∈ [-q / (1 - q), 1]`. -/
theorem becknerOp_mem_Icc {q ρ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hρ0 : -(q / (1 - q)) ≤ ρ) (hρ1 : ρ ≤ 1) {f : (ι → Bool) → ℝ}
    (hf01 : ∀ x, f x ∈ Set.Icc 0 1) (x : ι → Bool) :
    becknerOp q ρ f x ∈ Set.Icc 0 1 := by
  have hw_nn (y : ι → Bool) : 0 ≤ ∏ i, becknerStep q ρ (x i) (y i) :=
    prod_nonneg fun i _ => becknerStep_nonneg hq0 hq1 hρ0 hρ1 (x i) (y i)
  have hw_sum : ∑ y : ι → Bool, ∏ i, becknerStep q ρ (x i) (y i) = 1 := by
    rw [← Fintype.prod_sum (fun i b => becknerStep q ρ (x i) b)]
    refine prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool, add_comm]
    exact becknerStep_sum_eq_one q ρ (x i)
  refine ⟨sum_nonneg fun y _ => mul_nonneg (hw_nn y) (hf01 y).1, ?_⟩
  calc becknerOp q ρ f x
      ≤ ∑ y : ι → Bool, (∏ i, becknerStep q ρ (x i) (y i)) * 1 :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf01 y).2 (hw_nn y)
    _ = 1 := by simpa only [mul_one] using hw_sum

/-- `T_ρ` scales the character `χ_S` by `ρ ^ |S|`. -/
theorem becknerOp_biasedChi (q ρ : ℝ) (S : Finset ι) (x : ι → Bool) :
    becknerOp q ρ (biasedChi q S) x = ρ ^ #S * biasedChi q S x := by
  have hprod (y : ι → Bool) :
      (∏ i, becknerStep q ρ (x i) (y i)) * biasedChi q S y =
        ∏ i, becknerStep q ρ (x i) (y i) * (if i ∈ S then biasedBit q (y i) else 1) := by
    simp only [biasedChi, prod_mul_distrib, prod_ite_mem, univ_inter]
  simp only [becknerOp, hprod]
  rw [← Fintype.prod_sum fun i b =>
    becknerStep q ρ (x i) b * (if i ∈ S then biasedBit q b else 1)]
  have hfac (i : ι) :
      ∑ b : Bool, becknerStep q ρ (x i) b * (if i ∈ S then biasedBit q b else 1) =
        if i ∈ S then ρ * biasedBit q (x i) else 1 := by
    rw [Fintype.sum_bool, add_comm]
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, becknerStep_biasedBit]
    · simp only [hi, ite_false, mul_one, becknerStep_sum_eq_one]
  simp_rw [hfac]
  rw [prod_ite_mem, univ_inter, prod_mul_distrib, prod_const, biasedChi]

/-- Fourier coefficients of `T_ρ f`: `(T_ρ f)^(S) = ρ ^ |S| f̂(S)`. -/
theorem biasedFourierCoeff_becknerOp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ρ : ℝ)
    (f : (ι → Bool) → ℝ) (S : Finset ι) :
    biasedFourierCoeff q (becknerOp q ρ f) S = ρ ^ #S * biasedFourierCoeff q f S := by
  have hlin : becknerOp q ρ f = fun x =>
      ∑ T, (ρ ^ #T * biasedFourierCoeff q f T) * biasedChi q T x := by
    funext x
    have hpt : (fun y => (∏ i, becknerStep q ρ (x i) (y i)) * f y) =
        fun y => ∑ T, biasedFourierCoeff q f T *
          ((∏ i, becknerStep q ρ (x i) (y i)) * biasedChi q T y) := by
      funext y
      conv_lhs => rw [← sum_biasedFourierCoeff_mul_biasedChi hq0 hq1 f y]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [becknerOp, hpt, sum_comm]
    refine sum_congr rfl fun T _ => ?_
    rw [← mul_sum, ← becknerOp, becknerOp_biasedChi]
    ring
  rw [hlin, biasedFourierCoeff_sum_mul_biasedChi hq0 hq1]

/-- `T_ρ` preserves the `q`-biased mean. -/
theorem bernoulliAverage_becknerOp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ρ : ℝ)
    (f : (ι → Bool) → ℝ) :
    bernoulliAverage q (becknerOp q ρ f) = bernoulliAverage q f := by
  rw [← biasedFourierCoeff_empty, biasedFourierCoeff_becknerOp hq0 hq1, card_empty, pow_zero,
    one_mul, biasedFourierCoeff_empty]

/-- The `q`-biased noise stability `S_ρ(f) = E_q[f(x) (T_ρ f)(x)]`. -/
@[expose] noncomputable def biasedNoiseStability (q ρ : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  bernoulliAverage q (fun x => f x * becknerOp q ρ f x)

theorem biasedNoiseStability_eq (q ρ : ℝ) (f : (ι → Bool) → ℝ) :
    biasedNoiseStability q ρ f = bernoulliAverage q (fun x => f x * becknerOp q ρ f x) :=
  rfl

/-- Fourier formula for `q`-biased noise stability: `S_ρ(f) = ∑_S ρ ^ |S| f̂(S)²`. -/
theorem biasedNoiseStability_eq_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ρ : ℝ)
    (f : (ι → Bool) → ℝ) :
    biasedNoiseStability q ρ f = ∑ S, ρ ^ #S * biasedFourierCoeff q f S ^ 2 := by
  rw [biasedNoiseStability, bernoulliAverage_mul_eq_sum_biasedFourierCoeff hq0 hq1]
  refine sum_congr rfl fun S _ => ?_
  rw [biasedFourierCoeff_becknerOp hq0 hq1]
  ring

/-! ### Bound on the number of notable coordinates -/

private theorem nat_mul_pow_le_inv_two_e_log {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (k : ℝ) * r ^ (2 * k) ≤ 1 / (2 * rexp 1 * Real.log (1 / r)) := by
  have hlog : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr1)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  set u := 2 * (k : ℝ) * Real.log (1 / r)
  have hu : 0 < u := by positivity
  have hexp_u : rexp 1 * u ≤ rexp u := by
    have h1 : u ≤ rexp (u - 1) := by linarith [add_one_le_exp (u - 1)]
    have h2 : rexp 1 * rexp (u - 1) = rexp u := by rw [← Real.exp_add]; ring_nf
    linarith [mul_le_mul_of_nonneg_left h1 (exp_nonneg 1)]
  have hr_pow : r ^ (2 * k) = (rexp u)⁻¹ := by
    rw [← Real.exp_neg]
    have hneg : -u = (2 * k : ℕ) * Real.log r := by
      simp only [u, one_div, Real.log_inv, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hneg, Real.exp_nat_mul, Real.exp_log hr0]
  rw [hr_pow, div_eq_mul_inv, one_mul]
  have hle : (k : ℝ) * (rexp u)⁻¹ ≤ (k : ℝ) * (rexp 1 * u)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp_u) (Nat.cast_nonneg k)
  refine hle.trans_eq ?_
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hlog' : Real.log (1 / r) ≠ 0 := hlog.ne'
  have he' : rexp 1 ≠ 0 := (exp_pos 1).ne'
  simp only [u]
  field_simp

/-- Sum of influences of `T_ρ f`:
`∑_i Inf_i(T_ρ f) ≤ Var_q[f] / (2 e ln(1 / |ρ|))` for `0 < |ρ| < 1`. -/
theorem sum_biasedInfluence_becknerOp_le {q ρ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) (f : (ι → Bool) → ℝ) :
    ∑ i, biasedInfluence q i (becknerOp q ρ f) ≤
      biasedVariance q f / (2 * rexp 1 * Real.log (1 / |ρ|)) := by
  have hsum : ∑ i, biasedInfluence q i (becknerOp q ρ f) =
      ∑ S with S ≠ ∅, (#S : ℝ) * |ρ| ^ (2 * #S) * biasedFourierCoeff q f S ^ 2 := by
    simp_rw [biasedInfluence_eq_sum_sq hq0 hq1, biasedFourierCoeff_becknerOp hq0 hq1]
    have hswap : ∑ i : ι, ∑ S with i ∈ S, (ρ ^ #S * biasedFourierCoeff q f S) ^ 2 =
        ∑ S : Finset ι, (#S : ℝ) * (ρ ^ #S * biasedFourierCoeff q f S) ^ 2 := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [Fintype.sum_ite_mem, sum_const, nsmul_eq_mul]
    rw [hswap, sum_filter]
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp
    · simp only [hS, ne_eq, not_false_eq_true, ite_true]
      rw [mul_pow, ← pow_mul, mul_comm (#S) 2, pow_mul, pow_mul |ρ| 2 (#S), sq_abs]
      ring
  rw [hsum, biasedVariance_eq_sum_sq hq0 hq1, sum_div]
  refine sum_le_sum fun S _ => ?_
  have hbound := nat_mul_pow_le_inv_two_e_log hρ0 hρ1 (#S)
  calc (#S : ℝ) * |ρ| ^ (2 * #S) * biasedFourierCoeff q f S ^ 2
      ≤ (1 / (2 * rexp 1 * Real.log (1 / |ρ|))) * biasedFourierCoeff q f S ^ 2 :=
        mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    _ = biasedFourierCoeff q f S ^ 2 / (2 * rexp 1 * Real.log (1 / |ρ|)) := by ring

/-- Sharp bound on the number of notable coordinates: for `0 < |ρ| < 1` and `τ > 0`,
`#{i | Inf_i(T_ρ f) ≥ τ} ≤ Var_q[f] / (2 e τ ln(1 / |ρ|))`. -/
theorem card_filter_biasedInfluence_becknerOp_ge_le_sharp {q ρ τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) (hτ : 0 < τ) (f : (ι → Bool) → ℝ) :
    ((univ.filter fun i : ι => τ ≤ biasedInfluence q i (becknerOp q ρ f)).card : ℝ) ≤
      biasedVariance q f / (2 * rexp 1 * τ * Real.log (1 / |ρ|)) := by
  have hmarkov : τ * ((univ.filter fun i : ι => τ ≤
    biasedInfluence q i (becknerOp q ρ f)).card : ℝ) ≤
      ∑ i, biasedInfluence q i (becknerOp q ρ f) := by
    calc τ * ((univ.filter fun i : ι => τ ≤ biasedInfluence q i (becknerOp q ρ f)).card : ℝ)
        = ∑ _i ∈ univ.filter (fun i : ι => τ ≤ biasedInfluence q i (becknerOp q ρ f)), τ := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ univ.filter (fun i : ι => τ ≤ biasedInfluence q i (becknerOp q ρ f)),
            biasedInfluence q i (becknerOp q ρ f) :=
          sum_le_sum fun i hi => (mem_filter.1 hi).2
      _ ≤ ∑ i : ι, biasedInfluence q i (becknerOp q ρ f) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun i _ _ => biasedInfluence_nonneg hq0 hq1 i _
  have hsum := sum_biasedInfluence_becknerOp_le hq0 hq1 hρ0 hρ1 f
  have hlog : 0 < Real.log (1 / |ρ|) := Real.log_pos ((one_lt_div hρ0).2 hρ1)
  have h1 : ((univ.filter fun i : ι => τ ≤ biasedInfluence q i (becknerOp q ρ f)).card : ℝ) ≤
      (biasedVariance q f / (2 * rexp 1 * Real.log (1 / |ρ|))) / τ :=
    (le_div_iff₀' hτ).2 (hmarkov.trans hsum)
  refine h1.trans_eq ?_
  ring

/-- Bound on the number of notable coordinates: for `0 < |ρ| < 1` and `τ > 0`,
`#{i | Inf_i(T_ρ f) ≥ τ} ≤ Var_q[f] / (τ ln(1 / |ρ|))`. -/
theorem card_filter_biasedInfluence_becknerOp_ge_le {q ρ τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) (hτ : 0 < τ) (f : (ι → Bool) → ℝ) :
    ((univ.filter fun i : ι => τ ≤ biasedInfluence q i (becknerOp q ρ f)).card : ℝ) ≤
      biasedVariance q f / (τ * Real.log (1 / |ρ|)) := by
  have hsharp := card_filter_biasedInfluence_becknerOp_ge_le_sharp hq0 hq1 hρ0 hρ1 hτ f
  have hvar : 0 ≤ biasedVariance q f := by
    rw [biasedVariance_eq_sum_sq hq0 hq1]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hlog : 0 < Real.log (1 / |ρ|) := Real.log_pos ((one_lt_div hρ0).2 hρ1)
  have h2e : (1 : ℝ) ≤ 2 * rexp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  refine hsharp.trans ?_
  rw [show 2 * rexp 1 * τ * Real.log (1 / |ρ|) = (2 * rexp 1) * (τ * Real.log (1 / |ρ|)) by ring]
  exact div_le_div_of_nonneg_left hvar (by positivity)
    (le_mul_of_one_le_left (by positivity) h2e)

end BiasedFourier

/-! ### General `B`-reasonable Bonami lemma and `C³` invariance principle -/

/-- Moment assumptions for the `C³` invariance principle without requiring `E[z³] = 0`:
mean `0`, variance `1`, and fourth moment at most `B`. -/
structure HasSecondMoments (B : ℝ) (μ : Measure ℝ) : Prop where
  memLp_four : MemLp id 4 μ
  integral_id : ∫ z, z ∂μ = 0
  integral_sq : ∫ z, z ^ 2 ∂μ = 1
  integral_pow_four_le : ∫ z, z ^ 4 ∂μ ≤ B

theorem hasSecondMoments_gaussianReal {B : ℝ} (hB : 3 ≤ B) :
    HasSecondMoments B (gaussianReal 0 1) where
  memLp_four := by exact_mod_cast memLp_id_gaussianReal (μ := 0) (v := 1) 4
  integral_id := integral_id_gaussianReal
  integral_sq := integral_sq_gaussianReal
  integral_pow_four_le := by rw [integral_pow_four_gaussianReal]; exact hB

private theorem HasSecondMoments.integral_abs_pow_three_le {B : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hB : 0 ≤ B) (hμ : HasSecondMoments B μ) :
    ∫ s, |s| ^ 3 ∂μ ≤ √B := by
  have h := sq_integral_abs_pow_three_le hμ.memLp_four
  rw [hμ.integral_sq, one_mul] at h
  have h0 : 0 ≤ ∫ s, |s| ^ 3 ∂μ := integral_nonneg fun _ => by positivity
  exact (pow_le_pow_iff_left₀ h0 (sqrt_nonneg B) two_ne_zero).1
    (by rw [sq_sqrt hB]; exact h.trans hμ.integral_pow_four_le)

private theorem HasSecondMoments.abs_integral_pow_three_le {B : ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hB : 0 ≤ B) (hμ : HasSecondMoments B μ) :
    |∫ s, s ^ 3 ∂μ| ≤ √B := by
  calc |∫ s, s ^ 3 ∂μ| ≤ ∫ s, |s ^ 3| ∂μ := abs_integral_le_integral_abs
    _ = ∫ s, |s| ^ 3 ∂μ := integral_congr_ae (ae_of_all _ fun s => abs_pow s 3)
    _ ≤ √B := hμ.integral_abs_pow_three_le hB

private theorem integral_add_mul_pow_four_le_general {B : ℝ} {m : Measure ℝ}
    [IsProbabilityMeasure m] (hB : 1 ≤ B) (hm : HasSecondMoments B m) (e d : ℝ) :
    ∫ z, (e + z * d) ^ 4 ∂m ≤ e ^ 4 + 8 * (e ^ 2 * d ^ 2) + 3 * B * d ^ 4 := by
  have hint (j : ℕ) (hj : j ≤ 4) : Integrable (fun z : ℝ => z ^ j) m :=
    integrable_pow_of_memLp (by exact_mod_cast hm.memLp_four) hj
  have hint1 : Integrable (fun z : ℝ => z) m := by simpa only [pow_one] using hint 1 (by norm_num)
  have hexp : (fun z : ℝ => (e + z * d) ^ 4) =
      fun z => e ^ 4 + (4 * e ^ 3 * d) * z + (6 * e ^ 2 * d ^ 2) * z ^ 2 +
        (4 * e * d ^ 3) * z ^ 3 + d ^ 4 * z ^ 4 :=
    funext fun z => by ring
  have h1 : Integrable (fun z : ℝ => e ^ 4 + (4 * e ^ 3 * d) * z) m :=
    (integrable_const _).add (hint1.const_mul _)
  have h2 : Integrable (fun z : ℝ => e ^ 4 + (4 * e ^ 3 * d) * z + (6 * e ^ 2 * d ^ 2) * z ^ 2) m :=
    h1.add ((hint 2 (by norm_num)).const_mul _)
  have h3 : Integrable (fun z : ℝ => e ^ 4 + (4 * e ^ 3 * d) * z + (6 * e ^ 2 * d ^ 2) * z ^ 2 +
      (4 * e * d ^ 3) * z ^ 3) m :=
    h2.add ((hint 3 (by norm_num)).const_mul _)
  rw [hexp, integral_add h3 ((hint 4 le_rfl).const_mul _),
    integral_add h2 ((hint 3 (by norm_num)).const_mul _),
    integral_add h1 ((hint 2 (by norm_num)).const_mul _),
    integral_add (integrable_const _) (hint1.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [hm.integral_id, hm.integral_sq, mul_zero, add_zero, mul_one]
  have hm3 : |∫ z, z ^ 3 ∂m| ≤ √B := hm.abs_integral_pow_three_le (by linarith)
  have hterm3 : 4 * e * d ^ 3 * ∫ z, z ^ 3 ∂m ≤ 2 * (e ^ 2 * d ^ 2) + 2 * B * d ^ 4 := by
    have h1' : 4 * e * d ^ 3 * ∫ z, z ^ 3 ∂m ≤ 4 * √B * (|e * d| * d ^ 2) := by
      have habs : |4 * e * d ^ 3 * ∫ z, z ^ 3 ∂m| = 4 * |∫ z, z ^ 3 ∂m| * (|e * d| * d ^ 2) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_pow,
          abs_mul, pow_succ', sq_abs]
        ring
      calc 4 * e * d ^ 3 * ∫ z, z ^ 3 ∂m ≤ |4 * e * d ^ 3 * ∫ z, z ^ 3 ∂m| := le_abs_self _
        _ = 4 * |∫ z, z ^ 3 ∂m| * (|e * d| * d ^ 2) := habs
        _ ≤ 4 * √B * (|e * d| * d ^ 2) := by gcongr
    have hsq : 0 ≤ (√2 * |e * d| - √(2 * B) * d ^ 2) ^ 2 := sq_nonneg _
    have hsq_exp : (√2 * |e * d| - √(2 * B) * d ^ 2) ^ 2 =
        2 * (e ^ 2 * d ^ 2) + 2 * B * d ^ 4 - 4 * √B * (|e * d| * d ^ 2) := by
      rw [sub_sq, mul_pow, mul_pow, sq_sqrt (by norm_num), sq_sqrt (by linarith),
        sq_abs, mul_pow]
      have h2B : √2 * √(2 * B) = 2 * √B := by
        rw [Real.sqrt_mul (by norm_num), ← mul_assoc, mul_self_sqrt (by norm_num)]
      linear_combination -2 * (|e * d| * d ^ 2) * h2B
    linarith
  have hterm4 : d ^ 4 * ∫ z, z ^ 4 ∂m ≤ B * d ^ 4 := by
    have := mul_le_mul_of_nonneg_left hm.integral_pow_four_le (by positivity : 0 ≤ d ^ 4)
    linarith
  linarith

private theorem bonami_step_general {B C a₂ b₂ X Y Z : ℝ} {k : ℕ} (hB : 1 ≤ B)
    (hC16 : 16 ≤ C) (hCB : 3 * B ≤ C) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hX : X ≤ C ^ (k + 1) * a₂ ^ 2) (hYk : Y ≤ C ^ k * b₂ ^ 2) (hCS : Z ^ 2 ≤ X * Y) :
    X + 8 * Z + 3 * B * Y ≤ C ^ (k + 1) * (a₂ + b₂) ^ 2 := by
  have hC0 : 0 ≤ C := by linarith
  have hZ4 : 4 * Z ≤ C ^ (k + 1) * a₂ * b₂ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (4 * Z) ^ 2 = 16 * Z ^ 2 := by ring
      _ ≤ 16 * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by gcongr; exact hCS.trans (by gcongr)
      _ ≤ C * ((C ^ (k + 1) * a₂ ^ 2) * (C ^ k * b₂ ^ 2)) := by gcongr
      _ = (C ^ (k + 1) * a₂ * b₂) ^ 2 := by ring
  have hYm : 3 * B * Y ≤ C * (C ^ k * b₂ ^ 2) :=
    (mul_le_mul_of_nonneg_left hYk (by positivity)).trans
      (mul_le_mul_of_nonneg_right hCB (by positivity))
  calc X + 8 * Z + 3 * B * Y
      ≤ C ^ (k + 1) * a₂ ^ 2 + 2 * (C ^ (k + 1) * a₂ * b₂) + C * (C ^ k * b₂ ^ 2) := by linarith
    _ = C ^ (k + 1) * (a₂ + b₂) ^ 2 := by ring

private theorem integral_multilinearEval_pow_four_le_general_aux {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {B C : ℝ} (hB : 1 ≤ B)
    (hC16 : 16 ≤ C) (hCB : 3 * B ≤ C) (hμ : ∀ i, HasSecondMoments B (μ i)) (T : Finset ι) :
    ∀ (k : ℕ) (c : Finset ι → ℝ), (∀ S, ¬ S ⊆ T → c S = 0) → (∀ S, k < #S → c S = 0) →
      ∫ z, multilinearEval c z ^ 4 ∂Measure.pi μ ≤
        C ^ k * (∫ z, multilinearEval c z ^ 2 ∂Measure.pi μ) ^ 2 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro k c hc _
    simp only [multilinearEval_of_forall_nonempty fun S hS => hc S (by
      simpa [subset_empty, nonempty_iff_ne_empty] using hS), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    have : (1 : ℝ) ≤ C ^ k := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg (c ∅ ^ 2)]
  | insert a T _ ih =>
    intro k c hc hk
    have h4 (i : ι) : MemLp id 4 (μ i) := (hμ i).memLp_four
    have hint (c' : Finset ι → ℝ) {j : ℕ} (hj : j ≤ 4) :=
      integrable_multilinearEval_pow μ h4 c' hj
    set P := Measure.pi μ
    set E := multilinearEval (multilinearExpectCoeff c a)
    set D := multilinearEval (multilinearDerivCoeff c a)
    have hE4 : Integrable (fun v => E v ^ 4) P := hint _ le_rfl
    have hD4 : Integrable (fun v => D v ^ 4) P := hint _ le_rfl
    have hED : Integrable (fun v => E v ^ 2 * D v ^ 2) P := by
      refine ((hE4.add hD4).div_const 2).mono'
        ((((continuous_multilinearEval _).pow 2).mul
          ((continuous_multilinearEval _).pow 2)).aestronglyMeasurable) (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
      nlinarith [sq_nonneg (E v ^ 2 - D v ^ 2)]
    rw [← integral_integral_update μ (hint c (j := 4) le_rfl) a,
      ← integral_integral_update μ (hint c (j := 2) (by norm_num)) a]
    simp_rw [multilinearEval_update c a,
      integral_add_mul_sq ((h4 a).mono_exponent (by norm_num)) (hμ a).integral_id,
      (hμ a).integral_sq, mul_one]
    have hEDc : Integrable (fun v => 8 * (E v ^ 2 * D v ^ 2)) P := hED.const_mul 8
    have hE4D : Integrable (fun v => E v ^ 4 + 8 * (E v ^ 2 * D v ^ 2)) P := hE4.add hEDc
    have hD4c : Integrable (fun v => 3 * B * D v ^ 4) P := hD4.const_mul (3 * B)
    have hle_inner : ∫ v, (∫ x, (E v + x * D v) ^ 4 ∂μ a) ∂P ≤
        ∫ v, (E v ^ 4 + 8 * (E v ^ 2 * D v ^ 2) + 3 * B * D v ^ 4) ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => by positivity)
        (hE4D.add hD4c)
        (ae_of_all _ fun v => integral_add_mul_pow_four_le_general hB (hμ a) (E v) (D v))
    refine hle_inner.trans ?_
    rw [integral_add hE4D hD4c, integral_add hE4 hEDc, integral_const_mul, integral_const_mul,
      integral_add (hint _ (by norm_num)) (hint _ (by norm_num))]
    have hX := ih k _ (multilinearExpectCoeff_eq_zero_of_not_subset hc)
      (multilinearExpectCoeff_eq_zero_of_card_lt hk a)
    rcases k with _ | k
    · have hD0 : multilinearDerivCoeff c a = 0 :=
        multilinearDerivCoeff_eq_zero_of_degree_zero hk a
      simpa [D, hD0] using hX
    · have hCS := sq_integral_mul_le (f := fun v => E v ^ 2) (g := fun v => D v ^ 2) (P := P)
        (by simpa only [← pow_mul] using hE4) (by simpa only [← pow_mul] using hD4) hED
      simp only [← pow_mul] at hCS
      exact bonami_step_general hB hC16 hCB (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => by positivity)
        (integral_nonneg fun _ => by positivity) hX
        (ih k _ (multilinearDerivCoeff_eq_zero_of_not_subset hc)
          (multilinearDerivCoeff_eq_zero_of_card_lt hk a)) hCS

/-- **General Bonami Lemma** without `E[z³] = 0`: for independent variables with `E[z] = 0`,
`E[z²] = 1`, `E[z⁴] ≤ B` (`B ≥ 1`), and `F` of degree `≤ k`,
`E[F(z)⁴] ≤ max(16, 3 B) ^ k * (∑_S F̂(S)²)²`. -/
theorem integral_multilinearEval_pow_four_le_general {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {B : ℝ} (hB : 1 ≤ B)
    (hμ : ∀ i, HasSecondMoments B (μ i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) :
    ∫ z, multilinearEval c z ^ 4 ∂Measure.pi μ ≤ max 16 (3 * B) ^ k * (∑ S, c S ^ 2) ^ 2 := by
  rw [← integral_multilinearEval_sq μ (fun i => (hμ i).memLp_four)
    (fun i => (hμ i).integral_id) (fun i => (hμ i).integral_sq)]
  exact integral_multilinearEval_pow_four_le_general_aux μ hB (le_max_left _ _) (le_max_right _ _)
    hμ univ k c (fun S hS => absurd (subset_univ S) hS) hc

/-- **General `C³` Invariance Principle** (without `E[z³] = 0`): for independent `μ_i, ν_i` with
mean `0`, variance `1`, and fourth moment `≤ B` (`B ≥ 1`), and `F` of degree `≤ k` with
`Var[F] ≤ 1` and `∀ t, Inf_t[F] ≤ τ`, every `C³` test `ψ` with `|ψ'''| ≤ C₃` satisfies
`|E_μ[ψ(F)] - E_ν[ψ(F)]| ≤ (C₃ / 3) * √B * (√(max 16 (3 B))) ^ k * k * √τ`. -/
theorem abs_integral_comp_multilinearEval_sub_le_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {B : ℝ} (hB : 1 ≤ B) (hμ : ∀ i, HasSecondMoments B (μ i))
    (hν : ∀ i, HasSecondMoments B (ν i)) {k : ℕ} {c : Finset ι → ℝ}
    (hc : ∀ S, k < #S → c S = 0) (hvar : ∑ S with S ≠ ∅, c S ^ 2 ≤ 1)
    {τ : ℝ} (hτ : ∀ t, multilinearInfluence c t ≤ τ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) {C₃ : ℝ} (hC₃ : ∀ y, |iteratedDeriv 3 ψ y| ≤ C₃) :
    |∫ z, ψ (multilinearEval c z) ∂Measure.pi μ - ∫ z, ψ (multilinearEval c z) ∂Measure.pi ν| ≤
      C₃ / 3 * √B * √(max 16 (3 * B)) ^ k * k * √τ := by
  set M := max 16 (3 * B)
  have hM : 16 ≤ M := le_max_left _ _
  have hC₃0 : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  have hpw (s : Finset ι) (i : ι) : HasSecondMoments B (s.piecewise ν μ i) := by
    by_cases h : i ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ h]; exact hν i
    · rw [Finset.piecewise_eq_of_notMem _ _ _ h]; exact hμ i
  have hint (s : Finset ι) :
      Integrable (fun z => ψ (multilinearEval c z)) (Measure.pi (s.piecewise ν μ)) := by
    have := isProbabilityMeasure_piecewise μ ν s
    exact integrable_comp_of_memLp hψ hC₃
      ((memLp_multilinearEval _ (p := 4) (by norm_num)
        (fun i => by exact_mod_cast (hpw s i).memLp_four) c).mono_exponent (by norm_num))
  -- One-coordinate replacement bound.
  have hstep1 (t : ι) (a b : ℝ) :
      |∫ s, ψ (a + s * b) ∂ν t - ∫ s, ψ (a + s * b) ∂μ t| ≤ C₃ / 3 * √B * |b| ^ 3 := by
    have h := abs_integral_sub_integral_le_of_moments (n := 2)
      (by exact_mod_cast (hν t).memLp_four.mono_exponent (by norm_num))
      (by exact_mod_cast (hμ t).memLp_four.mono_exponent (by norm_num)) ?_ hψ hC₃ a b
    · refine h.trans ((mul_le_mul_of_nonneg_left
        (add_le_add ((hν t).integral_abs_pow_three_le (by linarith))
          ((hμ t).integral_abs_pow_three_le (by linarith))) (by positivity)).trans_eq ?_)
      rw [show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num [Nat.factorial]]
      ring
    · intro j hj
      interval_cases j
      · simp
      · simpa using (hν t).integral_id.trans (hμ t).integral_id.symm
      · rw [(hν t).integral_sq, (hμ t).integral_sq]
  -- Bound `E|D_t F|³ ≤ √M ^ k * Inf_t^(3/2)` via Cauchy-Schwarz + general Bonami.
  have hD3 (s : Finset ι) (t : ι) :
      ∫ z, |multilinearEval (multilinearDerivCoeff c t) z| ^ 3 ∂Measure.pi (s.piecewise ν μ) ≤
        √M ^ k * multilinearInfluence c t ^ ((3 : ℝ) / 2) := by
    have := isProbabilityMeasure_piecewise μ ν s
    set P := Measure.pi (s.piecewise ν μ)
    set D := multilinearEval (multilinearDerivCoeff c t)
    set I := multilinearInfluence c t
    have hI0 : 0 ≤ I := multilinearInfluence_nonneg c t
    have h4 : ∫ z, D z ^ 4 ∂P ≤ M ^ k * I ^ 2 := by
      rcases k with _ | k'
      · have hD0 := multilinearDerivCoeff_eq_zero_of_degree_zero hc t
        have hI : I = 0 := by
          rw [show I = multilinearInfluence c t from rfl,
            multilinearInfluence_eq_sum_multilinearDerivCoeff_sq, hD0]
          simp
        simp [D, hD0, hI]
      · have hb := integral_multilinearEval_pow_four_le_general (s.piecewise ν μ) hB (hpw s)
          (multilinearDerivCoeff_eq_zero_of_card_lt hc t)
        rw [← multilinearInfluence_eq_sum_multilinearDerivCoeff_sq] at hb
        change ∫ z, D z ^ 4 ∂P ≤ M ^ k' * I ^ 2 at hb
        refine hb.trans ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (Nat.le_succ k'))
          (sq_nonneg I)
    have hm4 (i : ι) := (hpw s i).memLp_four
    have h2 : ∫ z, D z ^ 2 ∂P = I := by
      rw [integral_multilinearEval_sq _ hm4 (fun i => (hpw s i).integral_id)
        (fun i => (hpw s i).integral_sq), ← multilinearInfluence_eq_sum_multilinearDerivCoeff_sq]
    have hD2i := integrable_multilinearEval_pow _ hm4 (multilinearDerivCoeff c t) (j :=
      2) (by norm_num)
    have hD4i := integrable_multilinearEval_pow _ hm4 (multilinearDerivCoeff c t) (j := 4) le_rfl
    have hD3i := integrable_abs_multilinearEval_pow _ hm4 (multilinearDerivCoeff c t) (j :=
      3) (by norm_num)
    have hCS := sq_integral_mul_le (P := P) (f := fun z => |D z|) (g := fun z => D z ^ 2)
      (by simpa using hD2i) (by simpa only [← pow_mul] using hD4i)
      (hD3i.congr (ae_of_all _ fun z => by simp only; rw [← sq_abs (D z)]; ring))
    have h3eq : ∫ z, |D z| * D z ^ 2 ∂P = ∫ z, |D z| ^ 3 ∂P :=
      integral_congr_ae (ae_of_all _ fun z => by dsimp only; rw [← sq_abs (D z)]; ring)
    simp only [sq_abs, ← pow_mul, Nat.reduceMul] at hCS
    rw [h3eq, h2] at hCS
    have hR : (√M ^ k * I ^ ((3 : ℝ) / 2)) ^ 2 = M ^ k * I ^ 3 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_sqrt (by linarith),
        ← Real.rpow_mul_natCast hI0]
      norm_num
    refine (pow_le_pow_iff_left₀ (integral_nonneg fun _ => by positivity) (by positivity)
      two_ne_zero).1 ?_
    rw [hR]
    exact hCS.trans (by calc I * ∫ z, D z ^ 4 ∂P ≤ I * (M ^ k * I ^ 2) :=
        mul_le_mul_of_nonneg_left h4 hI0
      _ = M ^ k * I ^ 3 := by ring)
  -- Sum over all coordinates via the hybrid telescope.
  have hsum_le : |∫ z, ψ (multilinearEval c z) ∂Measure.pi μ -
        ∫ z, ψ (multilinearEval c z) ∂Measure.pi ν| ≤
      ∑ t : ι, C₃ / 3 * √B * √M ^ k * multilinearInfluence c t ^ ((3 : ℝ) / 2) := by
    refine abs_integral_pi_sub_le_sum μ ν _ fun s t ht => ?_
    have := isProbabilityMeasure_piecewise μ ν s
    rw [integral_pi_piecewise_insert_sub μ ν ht hint]
    refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _)
      ((integrable_abs_multilinearEval_pow _
          (fun i => (hpw s i).memLp_four) _ (j := 3) (by norm_num)).const_mul
        (C₃ / 3 * √B))
      (ae_of_all _ fun v => by
        simp only [multilinearEval_update c t]; exact hstep1 t _ _))).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hD3 s t) (by positivity)).trans_eq (by ring)
  refine hsum_le.trans ?_
  rw [← mul_sum]
  have hinf_sum : ∑ t : ι, multilinearInfluence c t ^ ((3 : ℝ) / 2) ≤ k * √τ := by
    have hpt (t : ι) : multilinearInfluence c t ^ ((3 : ℝ) / 2) ≤
        √τ * multilinearInfluence c t := by
      have hI0 := multilinearInfluence_nonneg c t
      have hr : multilinearInfluence c t ^ ((3 : ℝ) / 2) =
          √(multilinearInfluence c t) * multilinearInfluence c t := by
        rw [show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.rpow_add' hI0 (by norm_num),
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hr]
      exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hτ t)) hI0
    have htot : ∑ t : ι, multilinearInfluence c t ≤ (k : ℝ) := by
      rw [sum_multilinearInfluence]
      calc ∑ S, (#S : ℝ) * c S ^ 2
          ≤ ∑ S with S ≠ ∅, (k : ℝ) * c S ^ 2 := by
            rw [sum_filter]
            refine sum_le_sum fun S _ => ?_
            by_cases hS : S = ∅
            · subst hS; simp
            · simp only [ne_eq, hS, not_false_eq_true, ite_true]
              rcases le_or_gt #S k with h | h
              · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
              · rw [hc S h]; simp
        _ = (k : ℝ) * ∑ S with S ≠ ∅, c S ^ 2 := (mul_sum _ _ _).symm
        _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg k)
        _ = k := mul_one _
    calc ∑ t : ι, multilinearInfluence c t ^ ((3 : ℝ) / 2)
        ≤ ∑ t : ι, √τ * multilinearInfluence c t := sum_le_sum fun t _ => hpt t
      _ = √τ * ∑ t : ι, multilinearInfluence c t := (mul_sum _ _ _).symm
      _ ≤ √τ * k := mul_le_mul_of_nonneg_left htot (sqrt_nonneg τ)
      _ = k * √τ := mul_comm _ _
  calc C₃ / 3 * √B * √M ^ k * ∑ t : ι, multilinearInfluence c t ^ ((3 : ℝ) / 2)
      ≤ C₃ / 3 * √B * √M ^ k * (k * √τ) := mul_le_mul_of_nonneg_left hinf_sum (by positivity)
    _ = C₃ / 3 * √B * √M ^ k * k * √τ := by ring

end Cslib.BitString
