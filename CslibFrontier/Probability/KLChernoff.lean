module

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary KL-Divergence Chernoff Bound for Product PMFs

This module defines the binary Kullback–Leibler divergence `binKL` and establishes the sharp
relative-entropy (Chernoff–Hoeffding) upper tail inequality for sums of independent `[0, 1]`-valued
random variables on finite product probability spaces (`PMF.pi`).

## Main definitions

* `CslibFrontier.Probability.binKL`: binary relative entropy
  `D_KL(a ‖ q) = a log(a / q) + (1 - a) log((1 - a) / (1 - q))`.

## Main results

* `CslibFrontier.Probability.binKL_div_ge`: elementary lower bound
  `ε * (log α - 1 + 1 / α) ≤ binKL ε (ε / α)` for `ε ∈ (0, 1/2)` and `α > 1`.
* `CslibFrontier.Probability.chernoff_kl_upper_pi`: exact binary KL-divergence Chernoff upper tail
  bound `Pr[∑ fᵢ ≥ |ι| * a] ≤ exp(-|ι| * binKL a q)` for independent `[0, 1]`-valued variables
  with per-coordinate expectation at most `q < a < 1`.
-/

public section

namespace CslibFrontier.Probability

open Cslib.Probability Finset

/-- Binary Kullback–Leibler divergence
`D_KL(a ‖ q) = a log(a / q) + (1 - a) log((1 - a) / (1 - q))`. -/
@[expose] noncomputable def binKL (a q : ℝ) : ℝ :=
  a * Real.log (a / q) + (1 - a) * Real.log ((1 - a) / (1 - q))

/-- Lower bound on `binKL ε (ε / α)`: for `ε ∈ (0, 1/2)` and `α > 1`,
`ε * (Real.log α - 1 + 1 / α) ≤ binKL ε (ε / α)`. -/
theorem binKL_div_ge {ε α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hα : 1 < α) :
    ε * (Real.log α - 1 + 1 / α) ≤ binKL ε (ε / α) := by
  dsimp only [binKL]
  have h1 : ε / (ε / α) = α := by field_simp
  rw [h1]
  have h1e : 0 < 1 - ε := by linarith
  have h1q : 0 < 1 - ε / α := by
    have : ε / α < ε := div_lt_self hε0 hα
    linarith
  have hlog_ge : 1 - (1 - ε / α) / (1 - ε) ≤ Real.log ((1 - ε) / (1 - ε / α)) := by
    have hinv : ((1 - ε) / (1 - ε / α))⁻¹ = (1 - ε / α) / (1 - ε) := inv_div _ _
    rw [← hinv]
    exact Real.one_sub_inv_le_log_of_pos (div_pos h1e h1q)
  have hmul := mul_le_mul_of_nonneg_left hlog_ge h1e.le
  have hsimp : (1 - ε) * (1 - (1 - ε / α) / (1 - ε)) = -ε + ε / α := by
    field_simp; ring
  rw [hsimp] at hmul
  linarith [show ε * (Real.log α - 1 + 1 / α) = ε * Real.log α + (-ε + ε / α) by ring]

/-- Convexity bound for `[0, 1]`-valued inputs: `exp(t * x) ≤ 1 + (exp t - 1) * x`. -/
private theorem exp_mul_le_linear {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (t * x) ≤ 1 + (Real.exp t - 1) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hrew : x * t = t * x := mul_comm x t
  rw [hrew] at hconv
  linarith

/-- Factorization of the exponential MGF of a sum of coordinate functions under `PMF.pi`. -/
private theorem sum_pi_exp_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ) (t : ℝ) :
    ∑ ω : ∀ i, α i, ((PMF.pi p) ω).toReal * Real.exp (t * ∑ i, f i (ω i)) =
      ∏ i : ι, ∑ a : α i, (p i a).toReal * Real.exp (t * f i a) := by
  have h1 : ∀ ω : ∀ i, α i,
      ((PMF.pi p) ω).toReal * Real.exp (t * ∑ i, f i (ω i)) =
      ∏ i : ι, ((p i (ω i)).toReal * Real.exp (t * f i (ω i))) := by
    intro ω
    rw [PMF.pi_apply, ENNReal.toReal_prod, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  simp_rw [h1]
  exact (Fintype.prod_sum fun i a => (p i a).toReal * Real.exp (t * f i a)).symm

/-- Upper exponential Markov bound on `PMF.pi`: for any `t ≥ 0` and threshold `c`,
`Pr[∑ fᵢ ≥ c] ≤ exp(-t * c) * ∏ E[exp(t * fᵢ)]`. -/
private theorem markov_upper_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) :
    ((PMF.pi p).toOuterMeasure {ω | c ≤ ∑ i, f i (ω i)}).toReal ≤
      Real.exp (-(t * c)) * ∏ i : ι, ∑ a : α i, (p i a).toReal * Real.exp (t * f i a) := by
  classical
  rw [← sum_pi_exp_eq_prod p f t, PMF.toOuterMeasure_apply_toReal]
  have hstep : Real.exp (t * c) *
      (∑ ω : ∀ i, α i, if ω ∈ {ω | c ≤ ∑ i, f i (ω i)} then ((PMF.pi p) ω).toReal else 0) ≤
      ∑ ω : ∀ i, α i, ((PMF.pi p) ω).toReal * Real.exp (t * ∑ i, f i (ω i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hmem : ω ∈ {ω | c ≤ ∑ i, f i (ω i)}
    · simp only [hmem, ↓reduceIte]
      have hle : Real.exp (t * c) ≤ Real.exp (t * ∑ i, f i (ω i)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem ht)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
    · simp only [hmem, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-(t * c))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- Exact binary KL-divergence Chernoff upper tail bound on `PMF.pi`:
if `f i` takes values in `[0, 1]` with expectation at most `q`, and `0 < q < a < 1`, then
`Pr[∑ i, f i ≥ |ι| * a] ≤ exp(-|ι| * binKL a q)`. -/
theorem chernoff_kl_upper_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → ℝ)
    (hf : ∀ i, ∀ a ∈ (p i).support, f i a ∈ Set.Icc (0 : ℝ) 1)
    {q a : ℝ} (hq0 : 0 < q) (hqa : q < a) (ha1 : a < 1)
    (hmean : ∀ i : ι, ∑ x : α i, (p i x).toReal * f i x ≤ q) :
    ((PMF.pi p).toOuterMeasure {ω | (Fintype.card ι : ℝ) * a ≤ ∑ i, f i (ω i)}).toReal ≤
      Real.exp (-((Fintype.card ι : ℝ) * binKL a q)) := by
  set t : ℝ := Real.log (a * (1 - q) / (q * (1 - a)))
  have hratio_gt : 1 < a * (1 - q) / (q * (1 - a)) := by
    rw [one_lt_div (mul_pos hq0 (by linarith))]
    nlinarith
  have ht0 : 0 ≤ t := Real.log_nonneg hratio_gt.le
  have hexpt : Real.exp t = a * (1 - q) / (q * (1 - a)) := Real.exp_log (by positivity)
  have h1q : 1 + (Real.exp t - 1) * q = (1 - q) / (1 - a) := by
    rw [hexpt]; field_simp; ring
  have hmgf_one : ∀ i : ι,
      ∑ x : α i, (p i x).toReal * Real.exp (t * f i x) ≤ (1 - q) / (1 - a) := by
    intro i
    have hsum_p : ∑ x : α i, (p i x).toReal = 1 := by
      have h1 := (p i).tsum_coe
      rw [tsum_fintype] at h1
      have hfin : ∀ x ∈ (Finset.univ : Finset (α i)), p i x ≠ ⊤ := fun x _ => (p i).apply_ne_top x
      have hto := ENNReal.toReal_sum hfin
      rw [h1, ENNReal.toReal_one] at hto
      exact hto.symm
    have hlin : ∑ x : α i, (p i x).toReal * Real.exp (t * f i x) ≤
        1 + (Real.exp t - 1) * ∑ x : α i, (p i x).toReal * f i x := by
      have hpt : ∀ x : α i, (p i x).toReal * Real.exp (t * f i x) ≤
          (p i x).toReal + (Real.exp t - 1) * ((p i x).toReal * f i x) := by
        intro x
        by_cases hx : p i x = 0
        · simp [hx]
        · have hfx := hf i x ((PMF.mem_support_iff _ _).mpr hx)
          have hmul := mul_le_mul_of_nonneg_left (exp_mul_le_linear (t := t) hfx.1 hfx.2)
            ENNReal.toReal_nonneg (a := (p i x).toReal)
          linarith
      calc ∑ x : α i, (p i x).toReal * Real.exp (t * f i x)
          ≤ ∑ x : α i, ((p i x).toReal + (Real.exp t - 1) * ((p i x).toReal * f i x)) :=
            Finset.sum_le_sum fun x _ => hpt x
        _ = (∑ x : α i, (p i x).toReal) +
            (Real.exp t - 1) * ∑ x : α i, (p i x).toReal * f i x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 1 + (Real.exp t - 1) * ∑ x : α i, (p i x).toReal * f i x := by rw [hsum_p]
    have hexpt_ge1 : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht0]
    calc ∑ x : α i, (p i x).toReal * Real.exp (t * f i x)
        ≤ 1 + (Real.exp t - 1) * ∑ x : α i, (p i x).toReal * f i x := hlin
      _ ≤ 1 + (Real.exp t - 1) * q := by linarith [mul_le_mul_of_nonneg_left (hmean i) hexpt_ge1]
      _ = (1 - q) / (1 - a) := h1q
  have hmarkov := markov_upper_pi p f ht0 ((Fintype.card ι : ℝ) * a)
  have hprod : ∏ i : ι, ∑ x : α i, (p i x).toReal * Real.exp (t * f i x) ≤
      ((1 - q) / (1 - a)) ^ Fintype.card ι := by
    calc ∏ i : ι, ∑ x : α i, (p i x).toReal * Real.exp (t * f i x)
        ≤ ∏ _i : ι, ((1 - q) / (1 - a)) :=
          Finset.prod_le_prod₀
            (fun i _ => Finset.sum_nonneg fun x _ =>
              mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
            (fun i _ => hmgf_one i)
      _ = ((1 - q) / (1 - a)) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
  have hpow_eq : ((1 - q) / (1 - a)) ^ Fintype.card ι =
      Real.exp ((Fintype.card ι : ℝ) * Real.log ((1 - q) / (1 - a))) := by
    rw [← Real.exp_log (pow_pos (div_pos (by linarith) (by linarith)) _), Real.log_pow]
  have hlog_id : -(t * a) + Real.log ((1 - q) / (1 - a)) = -binKL a q := by
    have h1 : a * (1 - q) / (q * (1 - a)) = (a / q) * ((1 - q) / (1 - a)) := by field_simp
    have ht_eq : t = Real.log (a / q) + Real.log ((1 - q) / (1 - a)) := by
      dsimp only [t]
      rw [h1, Real.log_mul (div_pos (by linarith) hq0).ne'
        (div_pos (by linarith) (by linarith)).ne']
    have hinv : Real.log ((1 - a) / (1 - q)) = -Real.log ((1 - q) / (1 - a)) := by
      rw [← Real.log_inv, inv_div]
    rw [binKL, ht_eq, hinv]
    ring
  calc ((PMF.pi p).toOuterMeasure {ω | (Fintype.card ι : ℝ) * a ≤ ∑ i, f i (ω i)}).toReal
      ≤ Real.exp (-(t * ((Fintype.card ι : ℝ) * a))) *
          ∏ i : ι, ∑ x : α i, (p i x).toReal * Real.exp (t * f i x) := hmarkov
    _ ≤ Real.exp (-(t * ((Fintype.card ι : ℝ) * a))) *
          Real.exp ((Fintype.card ι : ℝ) * Real.log ((1 - q) / (1 - a))) := by
        rw [← hpow_eq]; exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ = Real.exp (-((Fintype.card ι : ℝ) * binKL a q)) := by
        rw [← Real.exp_add]
        congr 1
        linear_combination (Fintype.card ι : ℝ) * hlog_id

end CslibFrontier.Probability
