module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Entropy.Fano
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Shearer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary entropy concavity, Stirling binomial bounds, and conditional entropy helpers

This module provides information-theoretic and analytic tools for discrete communication and
biased-index lower bounds:

* `binEntropyBits`: base-2 binary entropy `H₂(x) = Real.binEntropy x / Real.log 2`, with symmetry,
  numeric bounds (`H₂(1/3) = H₂(2/3) ≤ 24/25`), Jensen–Shannon concavity gap bounds
  (`binEntropy_concavity_gap_le`), and endpoint estimates (`binEntropyBits_endpoint_gap_le`).
* `choose_stirling_bounds`, `choose_lower_bound_nine`: two-sided Stirling entropy bounds on
  binomial coefficients `C(p, q)` for `1 ≤ q < p`.
* `entropy_bounds`, `conditionalEntropy_le_entropy`, `entropy_chain_rule_fin`,
  `entropy_subadditive_fin`, `fano_binary`, and chain-rule helpers over `PMF`.
-/

public section

namespace CslibFrontier.Probability.Entropy


open Cslib.Probability.PMF Finset Real

/-! ### Binary entropy in bits -/

/-- Base-2 binary entropy `H₂(x) = -x log₂ x - (1 - x) log₂ (1 - x)`. -/
noncomputable def binEntropyBits (x : ℝ) : ℝ :=
  Real.binEntropy x / Real.log 2

theorem binEntropyBits_eq (x : ℝ) : binEntropyBits x = Real.binEntropy x / Real.log 2 := by rfl

theorem binEntropyBits_zero : binEntropyBits 0 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_one : binEntropyBits 1 = 0 := by
  simp [binEntropyBits]

theorem binEntropyBits_half : binEntropyBits (1 / 2) = 1 := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp [binEntropyBits, one_div, Real.binEntropy_two_inv, div_self hlog]

theorem binEntropyBits_symm (x : ℝ) : binEntropyBits (1 - x) = binEntropyBits x := by
  simp [binEntropyBits, Real.binEntropy_one_sub]

theorem binEntropyBits_half_add (θ : ℝ) :
    binEntropyBits (1 / 2 + θ) = binEntropyBits (1 / 2 - θ) := by
  have h : 1 - (1 / 2 + θ) = 1 / 2 - θ := by ring
  rw [← binEntropyBits_symm, h]

theorem binEntropyBits_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binEntropyBits x :=
  div_nonneg (Real.binEntropy_nonneg hx0 hx1) (Real.log_nonneg one_le_two)

theorem binEntropyBits_le_one (x : ℝ) : binEntropyBits x ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).2 Real.binEntropy_le_log_two

/-- `H₂(1/3) = H₂(2/3) ≤ 24/25`, using `3 ^ 5 < 2 ^ 8`. -/
theorem binEntropyBits_one_third_le : binEntropyBits (1 / 3) ≤ 24 / 25 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h35 : (3 : ℝ) ^ 5 < (2 : ℝ) ^ 8 := by norm_num
  have hlog3 : 5 * Real.log 3 < 8 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) h35
    rwa [Real.log_pow, Real.log_pow] at h
  have hbin : Real.binEntropy (1 / 3) = Real.log 3 - (2 / 3 : ℝ) * Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [h1, Real.negMulLog, Real.negMulLog, Real.log_div one_ne_zero (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  rw [binEntropyBits, hbin, div_le_iff₀ hlog2]
  linarith

theorem binEntropyBits_two_thirds_le : binEntropyBits (2 / 3) ≤ 24 / 25 := by
  have h : (2 : ℝ) / 3 = 1 - 1 / 3 := by norm_num
  rw [h, binEntropyBits_symm]
  exact binEntropyBits_one_third_le

/-! ### Concavity-gap and endpoint estimates for `binEntropyBits` -/

/-- Exact Jensen–Shannon decomposition of the concavity gap of `Real.binEntropy` bounded via
`log u ≤ u - 1`: for `x₀, x₁ ∈ (0, 1)` and `x = p x₀ + (1 - p) x₁` with `p ∈ [0, 1]`,
`binEntropy x - (p * binEntropy x₀ + (1 - p) * binEntropy x₁) ≤ (x₀ - x₁)^2 / (4 * x * (1 - x))`. -/
theorem binEntropy_concavity_gap_le {x₀ x₁ p : ℝ}
    (hx₀0 : 0 < x₀) (hx₀1 : x₀ < 1) (hx₁0 : 0 < x₁) (hx₁1 : x₁ < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let x := p * x₀ + (1 - p) * x₁
    Real.binEntropy x - (p * Real.binEntropy x₀ + (1 - p) * Real.binEntropy x₁) ≤
      (x₀ - x₁) ^ 2 / (4 * x * (1 - x)) := by
  intro x
  have hq0 : 0 ≤ 1 - p := by linarith
  have hx0 : 0 < x := by
    rcases hp0.eq_or_lt with rfl | hp'
    · simpa [x] using hx₁0
    · nlinarith
  have hx1 : x < 1 := by
    rcases hp1.eq_or_lt with rfl | hp'
    · simpa [x] using hx₀1
    · nlinarith
  have h1x : 0 < 1 - x := by linarith
  have h1x₀ : 0 < 1 - x₀ := by linarith
  have h1x₁ : 0 < 1 - x₁ := by linarith
  have hkl : ∀ y : ℝ, 0 < y → y < 1 →
      y * Real.log (y / x) + (1 - y) * Real.log ((1 - y) / (1 - x)) ≤
        (y - x) ^ 2 / (x * (1 - x)) := by
    intro y hy0 hy1
    have h1y : 0 < 1 - y := by linarith
    have hl1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    have hl2 := Real.log_le_sub_one_of_pos (div_pos h1y h1x)
    have hmul1 := mul_le_mul_of_nonneg_left hl1 hy0.le
    have hmul2 := mul_le_mul_of_nonneg_left hl2 h1y.le
    have halg : y * (y / x - 1) + (1 - y) * ((1 - y) / (1 - x) - 1) =
        (y - x) ^ 2 / (x * (1 - x)) := by
      field_simp [hx0.ne', h1x.ne']
      ring
    linarith
  have hdecomp :
      Real.binEntropy x - (p * Real.binEntropy x₀ + (1 - p) * Real.binEntropy x₁) =
        p * (x₀ * Real.log (x₀ / x) + (1 - x₀) * Real.log ((1 - x₀) / (1 - x))) +
        (1 - p) * (x₁ * Real.log (x₁ / x) + (1 - x₁) * Real.log ((1 - x₁) / (1 - x))) := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      Real.log_div hx₀0.ne' hx0.ne', Real.log_div h1x₀.ne' h1x.ne',
      Real.log_div hx₁0.ne' hx0.ne', Real.log_div h1x₁.ne' h1x.ne']
    have hxdef : x = p * x₀ + (1 - p) * x₁ := rfl
    rw [hxdef]
    ring
  rw [hdecomp]
  have hstep1 := mul_le_mul_of_nonneg_left (hkl x₀ hx₀0 hx₀1) hp0
  have hstep2 := mul_le_mul_of_nonneg_left (hkl x₁ hx₁0 hx₁1) hq0
  have hcomb :
      p * ((x₀ - x) ^ 2 / (x * (1 - x))) + (1 - p) * ((x₁ - x) ^ 2 / (x * (1 - x))) =
        p * (1 - p) * (x₀ - x₁) ^ 2 / (x * (1 - x)) := by
    have hxdef : x = p * x₀ + (1 - p) * x₁ := rfl
    rw [hxdef]
    field_simp [hx0.ne', h1x.ne']
    ring
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hfinal : p * (1 - p) * (x₀ - x₁) ^ 2 / (x * (1 - x)) ≤
      (x₀ - x₁) ^ 2 / (4 * x * (1 - x)) := by
    have hnum : p * (1 - p) * (x₀ - x₁) ^ 2 ≤ (1 / 4) * (x₀ - x₁) ^ 2 :=
      mul_le_mul_of_nonneg_right hpq (sq_nonneg _)
    have hden : 0 < x * (1 - x) := mul_pos hx0 h1x
    calc p * (1 - p) * (x₀ - x₁) ^ 2 / (x * (1 - x))
        ≤ (1 / 4) * (x₀ - x₁) ^ 2 / (x * (1 - x)) := div_le_div_of_nonneg_right hnum hden.le
      _ = (x₀ - x₁) ^ 2 / (4 * x * (1 - x)) := by field_simp [hx0.ne', h1x.ne']
  linarith

/-- Endpoint bound for `t₀ = m, t₁ = m + 1`: for `m ≥ 1` and `q ∈ [0, 1]`,
`H₂(1 - q / (m + 1)) - q * log₂(m + 1) / (m + 1) ≤ log₂(2m) / m`. -/
theorem binEntropyBits_endpoint_gap_le {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    binEntropyBits (1 - q / ((m : ℝ) + 1)) -
      q * Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) ≤ Real.logb 2 (2 * (m : ℝ)) / m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [binEntropyBits_symm]
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have h1 : binEntropyBits (q / ((1 : ℕ) + 1 : ℝ)) ≤ 1 := binEntropyBits_le_one _
    have h2 : 0 ≤ q * Real.logb 2 ((1 : ℕ) + 1 : ℝ) / ((1 : ℕ) + 1 : ℝ) := by
      have : ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) := by norm_num
      rw [this, Real.logb_self_eq_one one_lt_two]
      positivity
    have h3 : Real.logb 2 (2 * ((1 : ℕ) : ℝ)) / ((1 : ℕ) : ℝ) = 1 := by
      simp
    linarith
  · have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    rcases hq0.eq_or_lt with rfl | hqpos
    · simp only [zero_div, binEntropyBits_zero, zero_mul, sub_zero]
      have hge : (1 : ℝ) ≤ 2 * (m : ℝ) := by linarith
      exact div_nonneg (Real.logb_nonneg one_lt_two hge) hmpos.le
    · have hqlt : q / ((m : ℝ) + 1) < 1 := (div_lt_one hm1pos).2 (by linarith)
      have h1y : 0 < 1 - q / ((m : ℝ) + 1) := by linarith
      -- First term: `q * log (1 / q) ≤ 1 / e`.
      have hterm1 : q * Real.log (1 / q) ≤ (Real.exp 1)⁻¹ := by
        have hpos : 0 < (Real.exp 1 * q)⁻¹ := by positivity
        have hl := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hqpos.ne', Real.log_exp] at hl
        have hl' : Real.log (1 / q) ≤ (Real.exp 1 * q)⁻¹ := by
          rw [one_div, Real.log_inv]; linarith
        calc q * Real.log (1 / q) ≤ q * (Real.exp 1 * q)⁻¹ :=
              mul_le_mul_of_nonneg_left hl' hqpos.le
          _ = (Real.exp 1)⁻¹ := by field_simp [hqpos.ne', (Real.exp_pos 1).ne']
      -- Second term: `(1 - y) * log (1 / (1 - y)) ≤ y`.
      have hterm2 : (1 - q / ((m : ℝ) + 1)) * Real.log (1 / (1 - q / ((m : ℝ) + 1))) ≤
          q / ((m : ℝ) + 1) := by
        have hl := Real.log_le_sub_one_of_pos (one_div_pos.2 h1y)
        have hmul := mul_le_mul_of_nonneg_left hl h1y.le
        have halg : (1 - q / ((m : ℝ) + 1)) * (1 / (1 - q / ((m : ℝ) + 1)) - 1) =
            q / ((m : ℝ) + 1) := by
          rw [mul_sub, mul_one_div_cancel h1y.ne', mul_one]
          ring
        linarith
      -- Rewrite LHS in nats.
      have hlhs :
          binEntropyBits (q / ((m : ℝ) + 1)) -
            q * Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) =
          (q / ((m : ℝ) + 1) * Real.log (1 / q) +
            (1 - q / ((m : ℝ) + 1)) * Real.log (1 / (1 - q / ((m : ℝ) + 1)))) / Real.log 2 := by
        rw [binEntropyBits, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          Real.negMulLog, Real.negMulLog, Real.logb, Real.log_div hqpos.ne' hm1pos.ne',
          one_div, Real.log_inv, one_div, Real.log_inv]
        field_simp [hlog2.ne', hm1pos.ne']
        ring
      -- Combine: `(1/e + 1) / (m + 1) ≤ (37/27) / (m + 1) ≤ 2 * log 2 / (m + 1) ≤ log (2m) / m`.
      have he_gt27 : (27 : ℝ) / 10 < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      have hexp_inv27 : (Real.exp 1)⁻¹ ≤ 10 / 27 := by
        rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith
      have hlog2_gt : (69 : ℝ) / 100 < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hnum_le27 : q / ((m : ℝ) + 1) * Real.log (1 / q) +
          (1 - q / ((m : ℝ) + 1)) * Real.log (1 / (1 - q / ((m : ℝ) + 1))) ≤
          (37 / 27 : ℝ) / ((m : ℝ) + 1) := by
        have h1 : q / ((m : ℝ) + 1) * Real.log (1 / q) ≤ (Real.exp 1)⁻¹ / ((m : ℝ) + 1) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hterm1 hm1pos.le
        have h2 : (Real.exp 1)⁻¹ / ((m : ℝ) + 1) ≤ (10 / 27) / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right hexp_inv27 hm1pos.le
        have h3 : q / ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_right hq1 hm1pos.le
        have hsum : (10 / 27 : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) =
            (37 / 27 : ℝ) / ((m : ℝ) + 1) := by ring
        linarith
      have h37 : (37 / 27 : ℝ) ≤ 2 * Real.log 2 := by linarith
      have hlog2m : 2 * Real.log 2 ≤ Real.log (2 * (m : ℝ)) := by
        have h4 : (4 : ℝ) ≤ 2 * (m : ℝ) := by linarith
        have h := Real.log_le_log (by norm_num) h4
        have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      rw [hlhs, Real.logb, div_div, mul_comm (Real.log 2) (m : ℝ), ← div_div]
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      calc q / ((m : ℝ) + 1) * Real.log (1 / q) +
            (1 - q / ((m : ℝ) + 1)) * Real.log (1 / (1 - q / ((m : ℝ) + 1)))
          ≤ (37 / 27 : ℝ) / ((m : ℝ) + 1) := hnum_le27
        _ ≤ (2 * Real.log 2) / ((m : ℝ) + 1) := div_le_div_of_nonneg_right h37 hm1pos.le
        _ ≤ Real.log (2 * (m : ℝ)) / ((m : ℝ) + 1) := div_le_div_of_nonneg_right hlog2m hm1pos.le
        _ ≤ Real.log (2 * (m : ℝ)) / (m : ℝ) :=
            div_le_div_of_nonneg_left (by linarith) hmpos (by linarith)

/-! ### Stirling binomial bounds (Stirling bounds) -/

/-- Exact rewrite of `Nat.choose p q` in terms of `Stirling.stirlingSeq` and `binEntropyBits`. -/
private theorem choose_eq_stirlingSeq_mul_rpow {p q : ℕ} (hq0 : 1 ≤ q) (hqp : q < p) :
    (p.choose q : ℝ) =
      (Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q))) *
        Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
        (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by omega) hqp.le
  have hpq0 : 0 < p - q := Nat.sub_pos_of_lt hqp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hpqR : (0 : ℝ) < (p - q : ℕ) := by exact_mod_cast hpq0
  have hsub : ((p - q : ℕ) : ℝ) = (p : ℝ) - q := Nat.cast_sub hqp.le
  have hst : ∀ n : ℕ, 0 < n →
      (n.factorial : ℝ) =
        Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    intro n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀ _ hden]
  have hchoose : (p.choose q : ℝ) =
      (p.factorial : ℝ) / ((q.factorial : ℝ) * ((p - q).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial hqp.le
    have hR : (p.choose q : ℝ) * ((q.factorial : ℝ) * ((p - q).factorial : ℝ)) =
        (p.factorial : ℝ) := by
      exact_mod_cast (by rw [← mul_assoc]; exact h)
    have hd : (q.factorial : ℝ) * ((p - q).factorial : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hd hR
  have hpow :
      ((p : ℝ) / Real.exp 1) ^ p /
        (((q : ℝ) / Real.exp 1) ^ q * (((p - q : ℕ) : ℝ) / Real.exp 1) ^ (p - q)) =
      (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) := by
    have hL : 0 < ((p : ℝ) / Real.exp 1) ^ p /
        (((q : ℝ) / Real.exp 1) ^ q * (((p - q : ℕ) : ℝ) / Real.exp 1) ^ (p - q)) := by
      positivity
    have hR : 0 < (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) := by positivity
    rw [← Real.log_injOn_pos.eq_iff hL hR, Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_div hpR.ne' (Real.exp_pos 1).ne', Real.log_div hqR.ne' (Real.exp_pos 1).ne',
      Real.log_div hpqR.ne' (Real.exp_pos 1).ne', Real.log_exp]
    have h1sub : 1 - (q : ℝ) / p = ((p - q : ℕ) : ℝ) / p := by
      rw [hsub]; field_simp [hpR.ne']
    rw [binEntropyBits, mul_div_assoc', div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub,
      Real.negMulLog, Real.negMulLog, Real.log_div hqR.ne' hpR.ne',
      Real.log_div hpqR.ne' hpR.ne', hsub]
    field_simp [hpR.ne']
    ring
  have hsqrt :
      Real.sqrt (2 * (p : ℝ)) /
        (Real.sqrt (2 * (q : ℝ)) * Real.sqrt (2 * ((p - q : ℕ) : ℝ))) =
      Real.sqrt ((p : ℝ) / (2 * q * (p - q))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity), hsub]
    congr 1
    field_simp [hpR.ne', hqR.ne']
  rw [hchoose, hst p hp0, hst q hq0, hst (p - q) hpq0, ← hpow, ← hsqrt]
  ring

/-- **Stirling bounds** (two-sided Stirling entropy bounds on binomial coefficients):
for `1 ≤ q < p`,
`2 ^ (p * H₂(q / p)) * √(p / (8 π q (p - q))) ≤ C(p, q)` and
`C(p, q) ≤ 2 ^ (p * H₂(q / p)) * √(p / (2 π q (p - q)))`. -/
theorem choose_stirling_bounds {p q : ℕ} (hq0 : 1 ≤ q) (hqp : q < p) :
    (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
        Real.sqrt ((p : ℝ) / (8 * Real.pi * q * (p - q))) ≤ (p.choose q : ℝ) ∧
      (p.choose q : ℝ) ≤
        (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
          Real.sqrt ((p : ℝ) / (2 * Real.pi * q * (p - q))) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by omega) hqp.le
  have hpq0 : 0 < p - q := Nat.sub_pos_of_lt hqp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp0
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hsubR : (0 : ℝ) < (p : ℝ) - q := by
    have : (q : ℝ) < p := by exact_mod_cast hqp
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hst_p : Real.sqrt Real.pi ≤ Stirling.stirlingSeq p :=
    Stirling.sqrt_pi_le_stirlingSeq hp0.ne'
  have hst_pq : Real.sqrt Real.pi ≤ Stirling.stirlingSeq (p - q) :=
    Stirling.sqrt_pi_le_stirlingSeq hpq0.ne'
  have hst_q_pos : 0 < Stirling.stirlingSeq q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  have hst_pq_pos : 0 < Stirling.stirlingSeq (p - q) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpq0.ne'
    rw [hm]
    exact Stirling.stirlingSeq'_pos m
  have hst_le_one : ∀ n : ℕ, 1 ≤ n → Stirling.stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa only [Function.comp_apply, Stirling.stirlingSeq_one] using
      Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hst_p_le_q : Stirling.stirlingSeq p ≤ Stirling.stirlingSeq q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp0.ne'
    exact Stirling.stirlingSeq'_antitone (by omega)
  have hpow_nn : 0 ≤ Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
      (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) := by positivity
  rw [choose_eq_stirlingSeq_mul_rpow hq0 hqp]
  constructor
  · -- Lower bound: `stirlingSeq p / (stirlingSeq q * stirlingSeq (p - q)) ≥ 1 / (2 √π)`.
    have hratio : 1 / (2 * Real.sqrt Real.pi) ≤
        Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q)) := by
      have hden_le : Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q) ≤
          (Real.exp 1 / Real.sqrt 2) * (Real.exp 1 / Real.sqrt 2) :=
        mul_le_mul (hst_le_one q hq0) (hst_le_one (p - q) hpq0) hst_pq_pos.le (by positivity)
      have hstep1 : Real.sqrt Real.pi / ((Real.exp 1 / Real.sqrt 2) ^ 2) ≤
          Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q)) := by
        rw [sq]
        exact div_le_div₀ ((Real.sqrt_nonneg _).trans hst_p) hst_p
          (mul_pos hst_q_pos hst_pq_pos) hden_le
      have hstep2 : 1 / (2 * Real.sqrt Real.pi) ≤
          Real.sqrt Real.pi / ((Real.exp 1 / Real.sqrt 2) ^ 2) := by
        have hden2 : 0 < (Real.exp 1 / Real.sqrt 2) ^ 2 :=
          pow_pos (div_pos (Real.exp_pos 1) (Real.sqrt_pos.2 (by norm_num))) 2
        rw [div_le_div_iff₀ (by positivity) hden2, one_mul, div_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have he3 : Real.exp 1 < 2.72 := by
          have := Real.exp_one_lt_d9; linarith
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        have hsq : Real.sqrt Real.pi * (2 * Real.sqrt Real.pi) = 2 * Real.pi := by
          rw [mul_left_comm, Real.mul_self_sqrt hpi.le]
        rw [hsq]
        nlinarith
      exact hstep2.trans hstep1
    have hsqrt_eq : Real.sqrt ((p : ℝ) / (8 * Real.pi * q * (p - q))) =
        (1 / (2 * Real.sqrt Real.pi)) * Real.sqrt ((p : ℝ) / (2 * q * (p - q))) := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : (1 / (2 * Real.sqrt Real.pi)) = Real.sqrt (1 / (4 * Real.pi)) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num), h4]
      rw [h1, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hpi.ne', hqR.ne', hsubR.ne']
      ring
    rw [hsqrt_eq]
    calc (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
          (1 / (2 * Real.sqrt Real.pi) * Real.sqrt ((p : ℝ) / (2 * q * (p - q))))
        = (1 / (2 * Real.sqrt Real.pi)) *
            (Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
              (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p))) := by ring
      _ ≤ (Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q))) *
            (Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
              (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p))) :=
          mul_le_mul_of_nonneg_right hratio hpow_nn
      _ = _ := by ring
  · -- Upper bound: `stirlingSeq p / (stirlingSeq q * stirlingSeq (p - q)) ≤ 1 / √π`.
    have hratio : Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q)) ≤
        1 / Real.sqrt Real.pi := by
      rw [div_le_div_iff₀ (mul_pos hst_q_pos hst_pq_pos) (Real.sqrt_pos.2 hpi), one_mul]
      calc Stirling.stirlingSeq p * Real.sqrt Real.pi
          ≤ Stirling.stirlingSeq q * Real.sqrt Real.pi :=
            mul_le_mul_of_nonneg_right hst_p_le_q (Real.sqrt_nonneg _)
        _ ≤ Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q) :=
            mul_le_mul_of_nonneg_left hst_pq hst_q_pos.le
    have hsqrt_eq : Real.sqrt ((p : ℝ) / (2 * Real.pi * q * (p - q))) =
        (1 / Real.sqrt Real.pi) * Real.sqrt ((p : ℝ) / (2 * q * (p - q))) := by
      have h1 : 1 / Real.sqrt Real.pi = Real.sqrt (1 / Real.pi) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      rw [h1, ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hpi.ne', hqR.ne', hsubR.ne']
    rw [hsqrt_eq]
    calc (Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q))) *
          Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
          (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p))
        = (Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q))) *
            (Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
              (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p))) := by ring
      _ ≤ (1 / Real.sqrt Real.pi) *
            (Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
              (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p))) :=
          mul_le_mul_of_nonneg_right hratio hpow_nn
      _ = _ := by ring

/-- Sharper Stirling lower bound `C(p, q) ≥ 2 ^ (p * H₂(q / p)) * √(p / (9 * q * (p - q)))`
for `1 ≤ q < p` (using `e ^ 4 < 18 π`). -/
theorem choose_lower_bound_nine {p q : ℕ} (hq0 : 1 ≤ q) (hqp : q < p) :
    (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
        Real.sqrt ((p : ℝ) / (9 * q * (p - q))) ≤ (p.choose q : ℝ) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by omega) hqp.le
  have hpq0 : 0 < p - q := Nat.sub_pos_of_lt hqp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hsubR : (0 : ℝ) < (p : ℝ) - q := by
    have : (q : ℝ) < p := by exact_mod_cast hqp
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hst_p : Real.sqrt Real.pi ≤ Stirling.stirlingSeq p :=
    Stirling.sqrt_pi_le_stirlingSeq hp0.ne'
  have hst_q_pos : 0 < Stirling.stirlingSeq q := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  have hst_pq_pos : 0 < Stirling.stirlingSeq (p - q) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpq0.ne'
    rw [hm]
    exact Stirling.stirlingSeq'_pos m
  have hst_le_one : ∀ n : ℕ, 1 ≤ n → Stirling.stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa only [Function.comp_apply, Stirling.stirlingSeq_one] using
      Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hpow_nn : 0 ≤ Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
      (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) := by positivity
  have hratio : Real.sqrt 2 / 3 ≤
      Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q)) := by
    have hden_le : Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q) ≤
        (Real.exp 1 / Real.sqrt 2) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hst_le_one q hq0) (hst_le_one (p - q) hpq0) hst_pq_pos.le (by positivity)
    have hstep1 : Real.sqrt Real.pi / ((Real.exp 1 / Real.sqrt 2) ^ 2) ≤
        Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q)) :=
      div_le_div₀ ((Real.sqrt_nonneg _).trans hst_p) hst_p (mul_pos hst_q_pos hst_pq_pos) hden_le
    have hstep2 : Real.sqrt 2 / 3 ≤ Real.sqrt Real.pi / ((Real.exp 1 / Real.sqrt 2) ^ 2) := by
      have hden2 : 0 < (Real.exp 1 / Real.sqrt 2) ^ 2 :=
        pow_pos (div_pos (Real.exp_pos 1) (Real.sqrt_pos.2 (by norm_num))) 2
      rw [div_le_div_iff₀ (by norm_num) hden2, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have he_lt : Real.exp 1 < 2.7183 := by
        have := Real.exp_one_lt_d9; linarith
      have he4 : Real.exp 1 ^ 4 < 18 * Real.pi := by
        have h1 : Real.exp 1 ^ 4 < (2.7183 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
        nlinarith
      have hsq_le : (Real.sqrt 2 * (Real.exp 1 ^ 2 / 2)) ^ 2 ≤ (Real.sqrt Real.pi * 3) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt hpi.le]
        have : (Real.exp 1 ^ 2) ^ 2 = Real.exp 1 ^ 4 := by ring
        rw [this]
        nlinarith
      nlinarith [sq_nonneg (Real.sqrt Real.pi * 3 - Real.sqrt 2 * (Real.exp 1 ^ 2 / 2)),
        Real.sqrt_nonneg 2, Real.sqrt_nonneg Real.pi, Real.exp_pos 1]
    exact hstep2.trans hstep1
  have hsqrt_eq : Real.sqrt ((p : ℝ) / (9 * q * (p - q))) =
      (Real.sqrt 2 / 3) * Real.sqrt ((p : ℝ) / (2 * q * (p - q))) := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 : Real.sqrt 2 / 3 = Real.sqrt (2 / 9) := by
      rw [Real.sqrt_div (by norm_num), h9]
    rw [h1, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hqR.ne', hsubR.ne']
  rw [choose_eq_stirlingSeq_mul_rpow hq0 hqp, hsqrt_eq]
  calc (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p)) *
        (Real.sqrt 2 / 3 * Real.sqrt ((p : ℝ) / (2 * q * (p - q))))
      = (Real.sqrt 2 / 3) *
          (Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
            (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p))) := by ring
    _ ≤ (Stirling.stirlingSeq p / (Stirling.stirlingSeq q * Stirling.stirlingSeq (p - q))) *
          (Real.sqrt ((p : ℝ) / (2 * q * (p - q))) *
            (2 : ℝ) ^ ((p : ℝ) * binEntropyBits ((q : ℝ) / p))) :=
        mul_le_mul_of_nonneg_right hratio hpow_nn
    _ = _ := by ring

/-! ### Basic entropy identities & Binary Fano inequality (Fano's inequality) -/

/-- **Entropy range**: `0 ≤ H(X) ≤ log₂ |α|`. -/
theorem entropy_bounds {α : Type*} [Fintype α] (p : PMF α) :
    0 ≤ entropy p ∧ entropy p ≤ Real.logb 2 (Fintype.card α) :=
  ⟨entropy_nonneg p, entropy_le_log_card p⟩

/-- **Conditioning reduces entropy**: Conditioning cannot increase entropy: `H(X | Y) ≤ H(X)`. -/
theorem conditionalEntropy_le_entropy {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (β × α)) :
    conditionalEntropy joint ≤ entropy (joint.map Prod.snd) :=
  conditionalEntropy_le_entropy_map_snd joint

/-- **Chain rule** (Chain rule over `Fin m`):
`H(X) = ∑ i : Fin m, H(X_i | X_{<i})`. -/
theorem entropy_chain_rule_fin {m : ℕ} {α : Fin m → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) :
    entropy P =
      ∑ i : Fin m, conditionalEntropy (P.map fun x =>
        (((Finset.univ : Finset (Fin m)).filter (· < i)).restrict x, x i)) := by
  simpa only [entropy_map_restrict_univ] using entropy_map_restrict_eq_sum P Finset.univ

/-- **Subadditivity** (Subadditivity over `Fin m`): `H(X) ≤ ∑ i : Fin m, H(X_i)`. -/
theorem entropy_subadditive_fin {m : ℕ} {α : Fin m → Type*} [∀ i, Finite (α i)]
    (P : PMF (∀ i, α i)) :
    entropy P ≤ ∑ i : Fin m, entropy (P.map fun x => x i) :=
  entropy_le_sum_entropy_map_eval P

/-- **Binary Fano inequality** (Binary Fano's inequality): if `g(Y) = X` with probability at least
`1 - δ` for a binary random variable `X` and `0 ≤ δ ≤ 1/2`, then `H(X | Y) ≤ H₂(δ)`. -/
theorem fano_binary {Ω β : Type*} [Finite β] (ν : PMF Ω) (X : Ω → Bool) (Y : Ω → β)
    (g : β → Bool) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (herr : (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal ≤ δ) :
    conditionalEntropy (ν.map fun ω => (Y ω, X ω)) ≤ binEntropyBits δ := by
  have hfano := conditionalEntropy_map_le_binEntropy_add_mul_logb ν X Y g
  simp only [Fintype.card_bool, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.logb_one, mul_zero, add_zero] at hfano
  have hpe0 : 0 ≤ (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal := ENNReal.toReal_nonneg
  have hpe_half : (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal ≤ 2⁻¹ := by linarith
  have hmono : Real.binEntropy (ν.toOuterMeasure {ω | g (Y ω) ≠ X ω}).toReal ≤
      Real.binEntropy δ :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hpe0, hpe_half⟩ ⟨hpe0.trans herr, by linarith⟩ herr
  exact hfano.trans (div_le_div_of_nonneg_right hmono (Real.log_pos one_lt_two).le)

/-! ### Conditional entropy helpers -/

/-- Re-encoding the conditioning variable injectively preserves conditional entropy. -/
theorem conditionalEntropy_map_fst_injective {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) {f : α → γ} (hf : Function.Injective f) :
    conditionalEntropy (joint.map fun p => (f p.1, p.2)) = conditionalEntropy joint := by
  have hf2 : Function.Injective (fun p : α × β => (f p.1, p.2)) := by
    intro p q hpq
    exact Prod.ext (hf (Prod.mk.inj hpq).1) (Prod.mk.inj hpq).2
  have hfst : (joint.map fun p => (f p.1, p.2)).map Prod.fst = (joint.map Prod.fst).map f := by
    simp only [PMF.map_comp, Function.comp_def]
  rw [conditionalEntropy, conditionalEntropy, hfst, entropy_map_of_injective joint hf2,
    entropy_map_of_injective (joint.map Prod.fst) hf]

/-- Re-encoding the target variable injectively preserves conditional entropy. -/
theorem conditionalEntropy_map_snd_injective {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) {f : β → γ} (hf : Function.Injective f) :
    conditionalEntropy (joint.map fun p => (p.1, f p.2)) = conditionalEntropy joint := by
  have hf2 : Function.Injective (fun p : α × β => (p.1, f p.2)) := by
    intro p q hpq
    exact Prod.ext (Prod.mk.inj hpq).1 (hf (Prod.mk.inj hpq).2)
  have hfst : (joint.map fun p => (p.1, f p.2)).map Prod.fst = joint.map Prod.fst := by
    simp only [PMF.map_comp, Function.comp_def]
  rw [conditionalEntropy, conditionalEntropy, hfst, entropy_map_of_injective joint hf2]

/-- Chain rule for conditional entropy: `H((A, B) | C) = H(A | C) + H(B | (C, A))`. -/
theorem conditionalEntropy_pair {Ω α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p : PMF Ω) (C : Ω → γ) (A : Ω → α) (B : Ω → β) :
    conditionalEntropy (p.map fun ω => (C ω, (A ω, B ω))) =
      conditionalEntropy (p.map fun ω => (C ω, A ω)) +
        conditionalEntropy (p.map fun ω => ((C ω, A ω), B ω)) := by
  have heq : entropy (p.map fun ω => (C ω, (A ω, B ω))) =
      entropy (p.map fun ω => ((C ω, A ω), B ω)) := by
    have hmap : (p.map fun ω => ((C ω, A ω), B ω)) =
        (p.map fun ω => (C ω, (A ω, B ω))).map (Equiv.prodAssoc γ α β).symm := by
      simp only [PMF.map_comp, Function.comp_def, Equiv.prodAssoc_symm_apply]
    rw [hmap, entropy_map_of_injective _ (Equiv.prodAssoc γ α β).symm.injective]
  simp only [conditionalEntropy, PMF.map_comp, Function.comp_def, heq]
  ring

/-- Appending a deterministic function of `A` to `A` does not change `H(A | C)`. -/
theorem conditionalEntropy_pair_deterministic {Ω α β γ : Type*}
    [Finite α] [Finite β] [Finite γ]
    (p : PMF Ω) (C : Ω → γ) (A : Ω → α) (f : α → β) :
    conditionalEntropy (p.map fun ω => (C ω, (A ω, f (A ω)))) =
      conditionalEntropy (p.map fun ω => (C ω, A ω)) := by
  have hmap : (p.map fun ω => (C ω, A ω)).map (fun q => (q.1, (q.2, f q.2))) =
      p.map fun ω => (C ω, (A ω, f (A ω))) := by
    simp only [PMF.map_comp, Function.comp_def]
  rw [← hmap]
  exact conditionalEntropy_map_snd_injective (p.map fun ω => (C ω, A ω))
    (f := fun a => (a, f a)) (fun _ _ h => (Prod.mk.inj h).1)

/-- Conditional entropy of `X` given `T` decomposes along a deterministic function `f(X)` as
`H(X | T) = H(f(X) | T) + H(X | T, f(X))`. -/
theorem conditionalEntropy_eq_add_of_deterministic {Ω α β γ : Type*}
    [Finite α] [Finite β] [Finite γ]
    (p : PMF Ω) (T : Ω → γ) (X : Ω → α) (f : α → β) :
    conditionalEntropy (p.map fun ω => (T ω, X ω)) =
      conditionalEntropy (p.map fun ω => (T ω, f (X ω))) +
        conditionalEntropy (p.map fun ω => ((T ω, f (X ω)), X ω)) := by
  have h1 : conditionalEntropy (p.map fun ω => (T ω, (f (X ω), X ω))) =
      conditionalEntropy (p.map fun ω => (T ω, X ω)) := by
    have hmap : (p.map fun ω => (T ω, X ω)).map (fun q => (q.1, (f q.2, q.2))) =
        p.map fun ω => (T ω, (f (X ω), X ω)) := by
      simp only [PMF.map_comp, Function.comp_def]
    rw [← hmap]
    exact conditionalEntropy_map_snd_injective (p.map fun ω => (T ω, X ω))
      (f := fun x => (f x, x)) (fun _ _ h => (Prod.mk.inj h).2)
  rw [← h1]
  exact conditionalEntropy_pair p T (fun ω => f (X ω)) X

/-- Conditioning on an additional variable `E` cannot increase conditional entropy:
`H(X | Y, E) ≤ H(X | Y)`. -/
theorem conditionalEntropy_pair_fst_le {Ω α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p : PMF Ω) (Y : Ω → β) (E : Ω → γ) (X : Ω → α) :
    conditionalEntropy (p.map fun ω => ((Y ω, E ω), X ω)) ≤
      conditionalEntropy (p.map fun ω => (Y ω, X ω)) := by
  have h := conditionalEntropy_map_fst_ge (p.map fun ω => ((Y ω, E ω), X ω)) Prod.fst
  simpa only [PMF.map_comp, Function.comp_def] using h

/-- Conditioning on a mixture index `B` splits `H(X | Y, B)` into the weighted average of
conditional entropies of the component laws. -/
theorem conditionalEntropy_bind_fst_pair {ι α β : Type*} [Fintype ι] [Finite α] [Finite β]
    (p : PMF ι) (kernel : ι → PMF (α × β)) :
    conditionalEntropy (p.bind fun i => (kernel i).map fun q => ((i, q.1), q.2)) =
      ∑ i, (p i).toReal * conditionalEntropy (kernel i) := by
  have h := conditionalEntropy_bind_sigma (β := fun _ : ι => α) p kernel
  let toPair : (Σ _ : ι, α) → ι × α := fun s => (s.1, s.2)
  have htoPair : Function.Injective toPair := fun a b hab =>
    Sigma.ext (Prod.mk.inj hab).1 (heq_of_eq (Prod.mk.inj hab).2)
  have heq : (p.bind fun i => (kernel i).map fun q => ((i, q.1), q.2)) =
      (p.bind fun i => (kernel i).map fun q => ((⟨i, q.1⟩ : Σ _ : ι, α), q.2)).map
        (fun z => (toPair z.1, z.2)) := by
    rw [PMF.map_bind]
    congr 1; funext i
    simp only [PMF.map_comp, Function.comp_def, toPair]
  rw [heq, conditionalEntropy_map_fst_injective _ htoPair, h]

/-- Conditioning a mixture `p.bind kernel` on its index cannot increase conditional entropy. -/
theorem sum_mul_conditionalEntropy_le_bind {ι α β : Type*} [Fintype ι] [Finite α] [Finite β]
    (p : PMF ι) (kernel : ι → PMF (α × β)) :
    ∑ i, (p i).toReal * conditionalEntropy (kernel i) ≤
      conditionalEntropy (p.bind kernel) := by
  rw [← conditionalEntropy_bind_fst_pair p kernel]
  have h := conditionalEntropy_map_fst_ge
    (p.bind fun i => (kernel i).map fun q => ((i, q.1), q.2)) Prod.snd
  have hmap : (p.bind fun i => (kernel i).map fun q => ((i, q.1), q.2)).map
      (fun z => (z.1.2, z.2)) = p.bind kernel := by
    rw [PMF.map_bind]
    congr 1; funext i
    rw [PMF.map_comp]
    exact PMF.map_id (kernel i)
  simpa only [hmap] using h

end CslibFrontier.Probability.Entropy
