module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PoissonBinomial
public import CslibFrontier.Probability.StochasticDomination.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric and Negative Binomial Distributions, Moment Bounds, and Tail Inequalities

This module defines the discrete geometric distribution (`geomPMF`) supported on `{1, 2, ...}` and
the negative binomial distribution (`negBinPMF`) as the independent sum of `s` geometric trials,
together with their moment generating functions, non-asymptotic moment bounds, exponential upper
tail inequalities, and upper tail bounds for binomial random variables and binomial mixtures
dominated by scaled negative binomial or geometric laws.

## Main definitions

* `CslibFrontier.Probability.NegativeBinomial.geomPMF`: geometric distribution on `{1, 2, ...}`
  with success probability `q ∈ (0, 1]`.
* `CslibFrontier.Probability.NegativeBinomial.negBinPMF`: negative binomial distribution as the
  `s`-fold convolution of `geomPMF q hq`.

## Main results

* `CslibFrontier.Probability.NegativeBinomial.geomPMF_emgf` and `negBinPMF_emgf`: exact `ℝ≥0∞`
  moment generating functions.
* `CslibFrontier.Probability.NegativeBinomial.geomPMF_moment_le`: `E[G^t] ≤ t! / q^t` for
  `G ~ Geo(q)`.
* `CslibFrontier.Probability.NegativeBinomial.negBinPMF_moment_le_factorial`,
  `negBinPMF_moment_le_general`, and `negBinPMF_moment_le`: non-asymptotic `t`-th moment bounds
  for `X ~ NegBin(s, q)`.
* `CslibFrontier.Probability.NegativeBinomial.geo_sum_concentration` and
  `geo_sum_concentration_two_le`: Chernoff-type upper tail inequalities for sums of independent
  geometric random variables.
* `CslibFrontier.Probability.NegativeBinomial.binomial_tail_le_choose_mul_pow`,
  `binomial_tail_le_pow_div_factorial`, `binomial_mixture_tail_le`, and
  `binomial_mixture_tail_le_one`: binomial and stochastically dominated binomial-mixture upper
  tail inequalities.
-/

public section

namespace CslibFrontier.Probability.NegativeBinomial

open Cslib.Probability.PMF
open scoped BigOperators ENNReal unitInterval

/-! ### Geometric and negative binomial distributions -/

private theorem tsum_nat_range_add (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) + (∑' k : ℕ, f (k + n)) = ∑' k : ℕ, f k := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun m => ?_
    have hsum : (∑ i ∈ Finset.range n, f i) + ∑ j ∈ Finset.range m, f (j + n) =
        ∑ i ∈ Finset.range (n + m), f i := by
      rw [Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm]
    rw [hsum]
    exact le_iSup (fun N => ∑ i ∈ Finset.range N, f i) (n + m)
  · refine iSup_le fun N => ?_
    refine le_trans ?_ (le_iSup (fun m => (∑ i ∈ Finset.range n, f i) +
      ∑ j ∈ Finset.range m, f (j + n)) N)
    have hsum : (∑ i ∈ Finset.range n, f i) + ∑ j ∈ Finset.range N, f (j + n) =
        ∑ i ∈ Finset.range (n + N), f i := by
      rw [Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm]
    rw [hsum]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N n))

private theorem tsum_nat_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, f k) = f 0 + ∑' k : ℕ, f (k + 1) := by
  simpa [Finset.sum_range_one] using (tsum_nat_range_add f 1).symm

private theorem hasSum_ofReal_of_nonneg {f : ℕ → ℝ} {a : ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : HasSum f a) : HasSum (fun n => ENNReal.ofReal (f n)) (ENNReal.ofReal a) := by
  have htsum : (∑' n, ENNReal.ofReal (f n)) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq]
  rw [← htsum]
  exact CompleteLattice.summable.hasSum

private theorem hasSum_geomPMF_ennreal (q : I) (hq : 0 < (q : ℝ)) :
    HasSum (fun k : ℕ =>
      match k with
      | 0 => (0 : ℝ≥0∞)
      | n + 1 => ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ n)) 1 := by
  have h1q0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  have h1q1 : 1 - (q : ℝ) < 1 := by linarith
  have hnorm : |1 - (q : ℝ)| < 1 := by rw [abs_of_nonneg h1q0]; exact h1q1
  have hsumR : HasSum (fun n : ℕ => (q : ℝ) * (1 - (q : ℝ)) ^ n) 1 := by
    have hg := hasSum_geometric_of_abs_lt_one hnorm
    have hmul := hg.mul_left (q : ℝ)
    convert hmul using 1
    have hqne : (q : ℝ) ≠ 0 := hq.ne'
    field_simp
    ring
  have hsumE : HasSum (fun n : ℕ => ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ n)) 1 := by
    rw [← ENNReal.ofReal_one]
    exact hasSum_ofReal_of_nonneg (fun n => by positivity) hsumR
  have htsum :
      (∑' k : ℕ, match k with
        | 0 => (0 : ℝ≥0∞)
        | n + 1 => ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ n)) = 1 := by
    rw [tsum_nat_zero_add, zero_add]
    exact hsumE.tsum_eq
  rw [← htsum]
  exact CompleteLattice.summable.hasSum

/-- The geometric distribution on `{1, 2, ...}` counting the number of independent Bernoulli trials
with success probability `q ∈ (0, 1]` up to and including the first success. -/
noncomputable def geomPMF (q : I) (hq : 0 < (q : ℝ)) : PMF ℕ :=
  ⟨fun k => match k with
    | 0 => 0
    | n + 1 => ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ n),
    hasSum_geomPMF_ennreal q hq⟩

/-- `geomPMF q hq` assigns zero mass to `0`. -/
@[simp] theorem geomPMF_zero (q : I) (hq : 0 < (q : ℝ)) : geomPMF q hq 0 = 0 := by
  rfl

/-- Probability mass of `n + 1` under `geomPMF q hq`. -/
@[simp] theorem geomPMF_succ (q : I) (hq : 0 < (q : ℝ)) (n : ℕ) :
    geomPMF q hq (n + 1) = ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ n) := by
  rfl

/-- Real-valued probability mass of `n + 1` under `geomPMF q hq`. -/
theorem geomPMF_succ_toReal (q : I) (hq : 0 < (q : ℝ)) (n : ℕ) :
    (geomPMF q hq (n + 1)).toReal = (q : ℝ) * (1 - (q : ℝ)) ^ n := by
  have h1q : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  rw [geomPMF_succ, ENNReal.toReal_ofReal (by positivity)]

/-- Tail probability of `geomPMF q hq`: `Pr[G ≥ m + 1] = (1 - q)^m`. -/
theorem geomPMF_Ici (q : I) (hq : 0 < (q : ℝ)) (m : ℕ) :
    (geomPMF q hq).toOuterMeasure (Set.Ici (m + 1)) = ENNReal.ofReal ((1 - (q : ℝ)) ^ m) := by
  have h1q0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  have h1q1 : 1 - (q : ℝ) < 1 := by linarith
  have hnorm : |1 - (q : ℝ)| < 1 := by rw [abs_of_nonneg h1q0]; exact h1q1
  rw [PMF.toOuterMeasure_apply]
  have htsum : (∑' k : ℕ, (Set.Ici (m + 1)).indicator (⇑(geomPMF q hq)) k) =
      ∑' j : ℕ, ENNReal.ofReal ((q : ℝ) * (1 - (q : ℝ)) ^ (m + j)) := by
    have hsplit : (∑' k : ℕ, (Set.Ici (m + 1)).indicator (⇑(geomPMF q hq)) k) =
        ∑' j : ℕ, (Set.Ici (m + 1)).indicator (⇑(geomPMF q hq)) (m + 1 + j) := by
      rw [← tsum_nat_range_add _ (m + 1)]
      have hpre : ∑ i ∈ Finset.range (m + 1),
          (Set.Ici (m + 1)).indicator (⇑(geomPMF q hq)) i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        exact Set.indicator_of_notMem (by simp; omega) _
      rw [hpre, zero_add]
      refine tsum_congr fun j => ?_
      congr 1
      omega
    rw [hsplit]
    refine tsum_congr fun j => ?_
    rw [Set.indicator_of_mem (by simp), show m + 1 + j = (m + j) + 1 by omega, geomPMF_succ]
  rw [htsum]
  have hsumR : HasSum (fun j : ℕ => (q : ℝ) * (1 - (q : ℝ)) ^ (m + j)) ((1 - (q : ℝ)) ^ m) := by
    have hg := hasSum_geometric_of_abs_lt_one hnorm
    have hmul := hg.mul_left ((q : ℝ) * (1 - (q : ℝ)) ^ m)
    convert hmul using 1
    · ext j; rw [pow_add]; ring
    · have hqne : (q : ℝ) ≠ 0 := hq.ne'
      field_simp
      ring
  exact (hasSum_ofReal_of_nonneg (fun j => by positivity) hsumR).tsum_eq

/-- Negative binomial distribution: the law of the sum of `s` independent `Geo(q)` trials. -/
noncomputable def negBinPMF : (s : ℕ) → (q : I) → (0 < (q : ℝ)) → PMF ℕ
  | 0, _, _ => PMF.pure 0
  | s + 1, q, hq =>
      (geomPMF q hq).bind fun x => (negBinPMF s q hq).map fun y => x + y

/-- `negBinPMF 0` is the point mass at `0`. -/
@[simp] theorem negBinPMF_zero (q : I) (hq : 0 < (q : ℝ)) : negBinPMF 0 q hq = PMF.pure 0 := by
  rfl

/-- Recursive convolution formula for `negBinPMF (s + 1)`. -/
theorem negBinPMF_succ (s : ℕ) (q : I) (hq : 0 < (q : ℝ)) :
    negBinPMF (s + 1) q hq =
      (geomPMF q hq).bind fun x => (negBinPMF s q hq).map fun y => x + y := by
  rfl

/-- `negBinPMF 1 q hq` equals `geomPMF q hq`. -/
@[simp] theorem negBinPMF_one (q : I) (hq : 0 < (q : ℝ)) :
    negBinPMF 1 q hq = geomPMF q hq := by
  simp [negBinPMF]

/-- Convolution identity: `negBinPMF (a + b)` is the independent sum of `negBinPMF a` and
`negBinPMF b`. -/
theorem negBinPMF_add (a b : ℕ) (q : I) (hq : 0 < (q : ℝ)) :
    negBinPMF (a + b) q hq =
      (negBinPMF a q hq).bind fun x => (negBinPMF b q hq).map fun y => x + y := by
  induction a with
  | zero =>
    simp only [negBinPMF_zero, PMF.pure_bind, zero_add]
    exact (PMF.map_id (negBinPMF b q hq)).symm
  | succ a ih =>
    rw [Nat.succ_add, negBinPMF_succ, ih, negBinPMF_succ, PMF.bind_bind]
    refine congr_arg (PMF.bind (geomPMF q hq)) (funext fun x => ?_)
    rw [PMF.map_bind, PMF.bind_map]
    refine congr_arg (PMF.bind (negBinPMF a q hq)) (funext fun y => ?_)
    simp only [Function.comp_def, PMF.map_comp]
    refine congr_arg (fun f => PMF.map f (negBinPMF b q hq)) (funext fun z => ?_)
    simp [Nat.add_assoc]

/-! ### Moment generating function of `geomPMF` and `negBinPMF` in `ℝ≥0∞` -/

/-- For `θ < 1` and `λ = -log (1 - θ q)`, the `ℝ≥0∞` MGF of `geomPMF q hq` at `λ` equals
`1 / (1 - θ)`. -/
theorem geomPMF_emgf (q : I) (hq : 0 < (q : ℝ)) {θ : ℝ} (hθ1 : θ < 1) :
    (∑' k : ℕ, geomPMF q hq k * ENNReal.ofReal (Real.exp (-Real.log (1 - θ * (q : ℝ)) * k))) =
      ENNReal.ofReal ((1 - θ)⁻¹) := by
  have hq1 : (q : ℝ) ≤ 1 := q.2.2
  have hθq_lt : θ * (q : ℝ) < 1 := by nlinarith
  have h1θq_pos : 0 < 1 - θ * (q : ℝ) := by linarith
  have hexp_eq : Real.exp (-Real.log (1 - θ * (q : ℝ))) = (1 - θ * (q : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log h1θq_pos]
  let r : ℝ := (1 - (q : ℝ)) / (1 - θ * (q : ℝ))
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hq1) h1θq_pos.le
  have hr1 : r < 1 := by
    rw [div_lt_one h1θq_pos]
    nlinarith
  have hrnorm : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr1
  have hshift :
      (∑' k : ℕ, geomPMF q hq k * ENNReal.ofReal (Real.exp (-Real.log (1 - θ * (q : ℝ)) * k))) =
        ∑' n : ℕ, ENNReal.ofReal (((q : ℝ) / (1 - θ * (q : ℝ))) * r ^ n) := by
    rw [tsum_nat_zero_add]
    simp only [geomPMF_zero, zero_mul, zero_add]
    refine tsum_congr fun n => ?_
    rw [geomPMF_succ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show -Real.log (1 - θ * (q : ℝ)) * ((n + 1 : ℕ) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (-Real.log (1 - θ * (q : ℝ))) by ring,
      Real.exp_nat_mul, hexp_eq, pow_succ', div_eq_mul_inv]
    simp only [r, div_eq_mul_inv, mul_pow]
    ring
  rw [hshift]
  have hsumR : HasSum (fun n : ℕ => ((q : ℝ) / (1 - θ * (q : ℝ))) * r ^ n) ((1 - θ)⁻¹) := by
    have hg := hasSum_geometric_of_abs_lt_one hrnorm
    have hmul := hg.mul_left ((q : ℝ) / (1 - θ * (q : ℝ)))
    convert hmul using 1
    have h1θ_ne : (1 - θ) ≠ 0 := by linarith
    have h1θq_ne : (1 - θ * (q : ℝ)) ≠ 0 := h1θq_pos.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hq.ne'
    have h1r : 1 - r = (1 - θ) * (q : ℝ) / (1 - θ * (q : ℝ)) := by
      simp only [r]
      rw [one_sub_div h1θq_ne]
      congr 1
      ring
    rw [h1r]
    field_simp
  exact (hasSum_ofReal_of_nonneg (fun n => by positivity) hsumR).tsum_eq

/-- Multiplicativity of the `ℝ≥0∞` MGF under independent sums of `PMF ℕ`. -/
private theorem bind_add_emgf (μ ν : PMF ℕ) (t : ℝ) :
    (∑' k : ℕ, (μ.bind fun x => ν.map fun y => x + y) k * ENNReal.ofReal (Real.exp (t * k))) =
      (∑' x : ℕ, μ x * ENNReal.ofReal (Real.exp (t * x))) *
        (∑' y : ℕ, ν y * ENNReal.ofReal (Real.exp (t * y))) := by
  have h1 : ∀ k : ℕ, (μ.bind fun x => ν.map fun y => x + y) k * ENNReal.ofReal (Real.exp (t * k)) =
      ∑' x : ℕ, μ x * ((ν.map fun y => x + y) k * ENNReal.ofReal (Real.exp (t * k))) := fun k => by
    rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => by ring
  simp_rw [h1]
  rw [tsum_comm]
  have h2 : ∀ x : ℕ,
      (∑' k : ℕ, μ x * ((ν.map fun y => x + y) k * ENNReal.ofReal (Real.exp (t * k)))) =
        (μ x * ENNReal.ofReal (Real.exp (t * x))) *
          (∑' y : ℕ, ν y * ENNReal.ofReal (Real.exp (t * y))) := fun x => by
    rw [ENNReal.tsum_mul_left]
    have hmap :
        (∑' k : ℕ, (ν.map fun y => x + y) k * ENNReal.ofReal (Real.exp (t * k))) =
          ∑' y : ℕ, ν y * ENNReal.ofReal (Real.exp (t * ((x + y : ℕ) : ℝ))) := by
      have hterm : ∀ k : ℕ,
          (ν.map fun y => x + y) k * ENNReal.ofReal (Real.exp (t * k)) =
            ∑' y : ℕ, (if k = x + y then ν y * ENNReal.ofReal (Real.exp (t * k)) else 0) :=
        fun k => by
          rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun y => by split_ifs <;> simp
      simp_rw [hterm]
      rw [tsum_comm]
      refine tsum_congr fun y => ?_
      rw [tsum_eq_single (x + y)]
      · simp
      · intro k hk
        simp [hk]
    rw [hmap]
    have hexp : ∀ y : ℕ,
        ν y * ENNReal.ofReal (Real.exp (t * ((x + y : ℕ) : ℝ))) =
          ENNReal.ofReal (Real.exp (t * x)) * (ν y * ENNReal.ofReal (Real.exp (t * y))) :=
      fun y => by
        rw [Nat.cast_add, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
    simp_rw [hexp, ENNReal.tsum_mul_left]
    ring
  simp_rw [h2]
  rw [ENNReal.tsum_mul_right]

/-- For `θ < 1` and `λ = -log (1 - θ q)`, the `ℝ≥0∞` MGF of `negBinPMF s q hq` at `λ` equals
`(1 - θ)⁻¹ ^ s`. -/
theorem negBinPMF_emgf (s : ℕ) (q : I) (hq : 0 < (q : ℝ)) {θ : ℝ} (hθ1 : θ < 1) :
    (∑' k : ℕ, negBinPMF s q hq k * ENNReal.ofReal (Real.exp (-Real.log (1 - θ * (q : ℝ)) * k))) =
      ENNReal.ofReal ((1 - θ)⁻¹ ^ s) := by
  induction s with
  | zero =>
    rw [negBinPMF_zero, pow_zero, ENNReal.ofReal_one]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [PMF.pure_apply, hk]
  | succ s ih =>
    rw [negBinPMF_succ, bind_add_emgf, geomPMF_emgf q hq hθ1, ih,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)), pow_succ']

/-! ### Non-asymptotic moment bounds -/

/-- Exact moment bound for a geometric random variable `G ~ Geo(q)`: `E[G^t] ≤ t! / q^t`. -/
theorem geomPMF_moment_le (q : I) (hq : 0 < (q : ℝ)) (t : ℕ) :
    (∑' k : ℕ, (geomPMF q hq k).toReal * (k : ℝ) ^ t) ≤ (t.factorial : ℝ) / (q : ℝ) ^ t := by
  have h1q0 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
  have h1q1 : 1 - (q : ℝ) < 1 := by linarith
  have hnorm : ‖1 - (q : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg h1q0]; exact h1q1
  have hdesc : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ t ≤ ((n + t).descFactorial t : ℝ) := fun n => by
    exact_mod_cast
      (show (n + 1) ^ t ≤ (n + t).descFactorial t by
        clear h1q0 h1q1 hnorm
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', ← Nat.add_assoc, Nat.succ_descFactorial_succ]
          have h1 : (n + 1) ≤ n + t + 1 := by omega
          exact Nat.mul_le_mul h1 ih)
  have hhasSum := hasSum_descFactorial_mul_geometric_of_norm_lt_one t hnorm
  have hshift_desc :
      HasSum (fun n : ℕ => ((n + t).descFactorial t : ℝ) * (1 - (q : ℝ)) ^ n)
        ((t.factorial : ℝ) / (q : ℝ) ^ (t + 1)) := by
    have hsplit := (hasSum_nat_add_iff' t (f := fun m : ℕ =>
      (m.descFactorial t : ℝ) * (1 - (q : ℝ)) ^ m)).mpr hhasSum
    have hpre : ∑ i ∈ Finset.range t, (i.descFactorial t : ℝ) * (1 - (q : ℝ)) ^ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi, Nat.cast_zero, zero_mul]
    rw [hpre, sub_zero] at hsplit
    have h1q_sub : (1 - (1 - (q : ℝ))) = (q : ℝ) := by ring
    rw [h1q_sub] at hsplit
    by_cases h1q_eq : 1 - (q : ℝ) = 0
    · have hq1 : (q : ℝ) = 1 := by linarith
      rw [hq1, one_pow, div_one]
      have hfn : (fun n : ℕ => ((n + t).descFactorial t : ℝ) * (0 : ℝ) ^ n) =
          fun n => if n = 0 then (t.factorial : ℝ) else 0 := by
        ext n
        cases n with
        | zero => simp [Nat.descFactorial_self]
        | succ n => simp
      rw [sub_self, hfn]
      exact hasSum_ite_eq 0 (t.factorial : ℝ)
    · have hpos : (1 - (q : ℝ)) ^ t ≠ 0 := pow_ne_zero t h1q_eq
      have hdiv := hsplit.mul_right (((1 - (q : ℝ)) ^ t)⁻¹)
      convert hdiv using 1
      · ext n
        rw [pow_add]
        field_simp
      · field_simp
  have hdom : HasSum (fun n : ℕ => (q : ℝ) * (((n + t).descFactorial t : ℝ) * (1 - (q : ℝ)) ^ n))
      ((t.factorial : ℝ) / (q : ℝ) ^ t) := by
    have hm := hshift_desc.mul_left (q : ℝ)
    convert hm using 1
    have hqne : (q : ℝ) ≠ 0 := hq.ne'
    rw [pow_succ]
    field_simp
  have hle_n : ∀ n : ℕ, (geomPMF q hq (n + 1)).toReal * ((n + 1 : ℕ) : ℝ) ^ t ≤
      (q : ℝ) * (((n + t).descFactorial t : ℝ) * (1 - (q : ℝ)) ^ n) := fun n => by
    rw [geomPMF_succ_toReal]
    have h1 := hdesc n
    have hnn : 0 ≤ (q : ℝ) * (1 - (q : ℝ)) ^ n := by positivity
    calc (q : ℝ) * (1 - (q : ℝ)) ^ n * ((n + 1 : ℕ) : ℝ) ^ t
        ≤ (q : ℝ) * (1 - (q : ℝ)) ^ n * ((n + t).descFactorial t : ℝ) :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ = (q : ℝ) * (((n + t).descFactorial t : ℝ) * (1 - (q : ℝ)) ^ n) := by ring
  have hsumm : Summable (fun n : ℕ => (geomPMF q hq (n + 1)).toReal * ((n + 1 : ℕ) : ℝ) ^ t) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle_n hdom.summable
  have htsum_eq : (∑' k : ℕ, (geomPMF q hq k).toReal * (k : ℝ) ^ t) =
      ∑' n : ℕ, (geomPMF q hq (n + 1)).toReal * ((n + 1 : ℕ) : ℝ) ^ t := by
    have hsumm0 : Summable (fun k : ℕ => (geomPMF q hq k).toReal * (k : ℝ) ^ t) :=
      (summable_nat_add_iff 1).mp hsumm
    rw [hsumm0.tsum_eq_zero_add]
    simp [geomPMF_zero]
  rw [htsum_eq, ← hdom.tsum_eq]
  exact hsumm.tsum_le_tsum hle_n hdom.summable

private theorem pow_le_factorial_mul_exp_div_pow {x l : ℝ} (hx : 0 ≤ x) (hl : 0 < l) (t : ℕ) :
    x ^ t ≤ (t.factorial : ℝ) * Real.exp (l * x) / l ^ t := by
  have h1 := Real.pow_div_factorial_le_exp (l * x) (by positivity) t
  rw [mul_pow] at h1
  have hfact : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hlp : (0 : ℝ) < l ^ t := pow_pos hl t
  rw [le_div_iff₀ hlp]
  calc x ^ t * l ^ t = (l ^ t * x ^ t / t.factorial) * t.factorial := by field_simp
    _ ≤ Real.exp (l * x) * t.factorial := mul_le_mul_of_nonneg_right h1 hfact.le
    _ = t.factorial * Real.exp (l * x) := mul_comm _ _

private theorem one_add_pow_le_exp_mul {x : ℝ} (hx : 0 ≤ 1 + x) (n : ℕ) :
    (1 + x) ^ n ≤ Real.exp (n * x) := by
  calc (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp x]) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul x n).symm

/-- Factorial-form moment bound for `X ~ NegBin(s, q)`: for all `s ≥ 1`, `t ≥ 1`, `q ∈ (0, 1]`,
`E[X^t] ≤ t! * (e * (1 + t / s))^s / q^t`. -/
theorem negBinPMF_moment_le_factorial {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (q : I)
    (hq : 0 < (q : ℝ)) :
    (∑' k : ℕ, (negBinPMF s q hq k).toReal * (k : ℝ) ^ t) ≤
      (t.factorial : ℝ) * (Real.exp 1 * (1 + (t : ℝ) / s)) ^ s / (q : ℝ) ^ t := by
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let θ : ℝ := (t : ℝ) / ((t : ℝ) + s)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by
    simp only [θ]
    rw [div_lt_one (by positivity)]
    linarith
  let lam : ℝ := -Real.log (1 - θ * (q : ℝ))
  have h1θq : 0 < 1 - θ * (q : ℝ) := by nlinarith [q.2.2]
  have hlam_ge : θ * (q : ℝ) ≤ lam := by
    have hlog := Real.log_le_sub_one_of_pos h1θq
    linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hem := negBinPMF_emgf s q hq hθ1
  have hmoment_le_enn :
      (∑' k : ℕ, negBinPMF s q hq k * ENNReal.ofReal ((k : ℝ) ^ t)) ≤
        ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t * (1 - θ)⁻¹ ^ s) := by
    calc (∑' k : ℕ, negBinPMF s q hq k * ENNReal.ofReal ((k : ℝ) ^ t))
        ≤ ∑' k : ℕ, negBinPMF s q hq k *
            (ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) *
              ENNReal.ofReal (Real.exp (lam * k))) := by
          refine tsum_le_tsum fun k => ?_
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpw := pow_le_factorial_mul_exp_div_pow (Nat.cast_nonneg k) hlam_pos t
          simpa [div_mul_eq_mul_div] using hpw
      _ = ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) *
            (∑' k : ℕ, negBinPMF s q hq k * ENNReal.ofReal (Real.exp (lam * k))) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k => by ring
      _ = ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) * ENNReal.ofReal ((1 - θ)⁻¹ ^ s) := by
          rw [hem]
      _ = ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t * (1 - θ)⁻¹ ^ s) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  have htsum_real : (∑' k : ℕ, (negBinPMF s q hq k).toReal * (k : ℝ) ^ t) ≤
      (t.factorial : ℝ) / lam ^ t * (1 - θ)⁻¹ ^ s := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmoment_le_enn
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    have heq : (∑' k : ℕ, (negBinPMF s q hq k).toReal * (k : ℝ) ^ t) =
        (∑' k : ℕ, negBinPMF s q hq k * ENNReal.ofReal ((k : ℝ) ^ t)).toReal := by
      rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        ENNReal.ofReal_ne_top)]
      refine tsum_congr fun k => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact heq.le.trans hto
  have hts_ne : (t : ℝ) + s ≠ 0 := by positivity
  have hs_ne : (s : ℝ) ≠ 0 := hsR.ne'
  have ht_ne : (t : ℝ) ≠ 0 := htR.ne'
  have h1θ_inv : (1 - θ)⁻¹ = 1 + (t : ℝ) / s := by
    have h1θ : 1 - θ = (s : ℝ) / ((t : ℝ) + s) := by
      simp only [θ]
      rw [one_sub_div hts_ne]
      congr 1; ring
    rw [h1θ, inv_div, add_div, div_self hs_ne, add_comm]
  have hθ_inv_pow : (θ⁻¹) ^ t ≤ Real.exp s := by
    have hθinv : θ⁻¹ = 1 + (s : ℝ) / t := by
      simp only [θ, inv_div, add_div, div_self ht_ne]
    rw [hθinv]
    calc (1 + (s : ℝ) / t) ^ t ≤ Real.exp ((t : ℝ) * ((s : ℝ) / t)) :=
          one_add_pow_le_exp_mul (by positivity) t
      _ = Real.exp s := by congr 1; field_simp
  have hexp_s : Real.exp s = (Real.exp 1) ^ s := by
    rw [← Real.exp_nat_mul, mul_one]
  have halg : (t.factorial : ℝ) / (θ * (q : ℝ)) ^ t * (1 - θ)⁻¹ ^ s =
      (t.factorial : ℝ) * ((θ⁻¹) ^ t * (1 - θ)⁻¹ ^ s) / (q : ℝ) ^ t := by
    have hθ_ne : θ ≠ 0 := hθ0.ne'
    have hq_ne : (q : ℝ) ≠ 0 := hq.ne'
    have hinv : θ ^ t * (θ⁻¹) ^ t = 1 := by rw [← mul_pow, mul_inv_cancel₀ hθ_ne, one_pow]
    rw [mul_pow]
    field_simp
    rw [one_div, hinv]
  calc (∑' k : ℕ, (negBinPMF s q hq k).toReal * (k : ℝ) ^ t)
      ≤ (t.factorial : ℝ) / lam ^ t * (1 - θ)⁻¹ ^ s := htsum_real
    _ ≤ (t.factorial : ℝ) / (θ * (q : ℝ)) ^ t * (1 - θ)⁻¹ ^ s := by
        gcongr
    _ = (t.factorial : ℝ) * ((θ⁻¹) ^ t * (1 - θ)⁻¹ ^ s) / (q : ℝ) ^ t := halg
    _ ≤ (t.factorial : ℝ) * (Real.exp s * (1 + (t : ℝ) / s) ^ s) / (q : ℝ) ^ t := by
        rw [h1θ_inv]
        gcongr
    _ = (t.factorial : ℝ) * (Real.exp 1 * (1 + (t : ℝ) / s)) ^ s / (q : ℝ) ^ t := by
        rw [hexp_s, mul_pow]

/-- General moment bound for `X ~ NegBin(s, q)`: for all `s ≥ 1`, `t ≥ 1`, `q ∈ (0, 1]`,
`E[X^t] ≤ (e * (1 + t / s))^s * (t / q)^t`. -/
theorem negBinPMF_moment_le_general {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (q : I)
    (hq : 0 < (q : ℝ)) :
    (∑' k : ℕ, (negBinPMF s q hq k).toReal * (k : ℝ) ^ t) ≤
      (Real.exp 1 * (1 + (t : ℝ) / s)) ^ s * ((t : ℝ) / q) ^ t := by
  have hfact_le : (t.factorial : ℝ) ≤ (t : ℝ) ^ t := by
    exact_mod_cast Nat.factorial_le_pow t
  refine (negBinPMF_moment_le_factorial hs ht q hq).trans ?_
  calc (t.factorial : ℝ) * (Real.exp 1 * (1 + (t : ℝ) / s)) ^ s / (q : ℝ) ^ t
      ≤ (t : ℝ) ^ t * (Real.exp 1 * (1 + (t : ℝ) / s)) ^ s / (q : ℝ) ^ t := by
        gcongr
    _ = (Real.exp 1 * (1 + (t : ℝ) / s)) ^ s * ((t : ℝ) / q) ^ t := by
        rw [div_pow]; ring

/-- Moment bound for `X ~ NegBin(s, q)` when `1 ≤ s ≤ t` and `0 < q ≤ 1 / 2`:
`E[X^t] ≤ (10 * t / (s * q))^s * (t / q)^t`. -/
theorem negBinPMF_moment_le {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (q : I)
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) ≤ 1 / 2) :
    (∑' k : ℕ, (negBinPMF s q hq k).toReal * (k : ℝ) ^ t) ≤
      (10 * (t : ℝ) / (s * q)) ^ s * ((t : ℝ) / q) ^ t := by
  have ht : 1 ≤ t := hs.trans hst
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hstR : (s : ℝ) ≤ t := Nat.cast_le.mpr hst
  have he : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hbase : Real.exp 1 * (1 + (t : ℝ) / s) ≤ 10 * (t : ℝ) / (s * q) := by
    have h1 : 1 + (t : ℝ) / s ≤ 2 * ((t : ℝ) / s) := by
      have : (1 : ℝ) ≤ (t : ℝ) / s := (one_le_div hsR).mpr hstR
      linarith
    have h2 : (2 : ℝ) ≤ 1 / (q : ℝ) := by
      rw [le_div_iff₀ hq]; linarith
    calc Real.exp 1 * (1 + (t : ℝ) / s)
        ≤ 2.72 * (2 * ((t : ℝ) / s)) := by
          exact mul_le_mul he h1 (by positivity) (by norm_num)
      _ = 5.44 * ((t : ℝ) / s) := by ring
      _ ≤ 5 * (2 * ((t : ℝ) / s)) := by nlinarith [div_nonneg (Nat.cast_nonneg t) hsR.le]
      _ ≤ 5 * ((1 / (q : ℝ)) * ((t : ℝ) / s)) := by gcongr
      _ ≤ 10 * ((1 / (q : ℝ)) * ((t : ℝ) / s)) := by
          have : 0 ≤ (1 / (q : ℝ)) * ((t : ℝ) / s) := by positivity
          linarith
      _ = 10 * (t : ℝ) / (s * q) := by field_simp
  refine (negBinPMF_moment_le_general hs ht q hq).trans ?_
  gcongr

/-! ### Concentration for sums of geometric random variables -/

private theorem log_sub_le_neg_sq {d : ℝ} (hd : 1 ≤ d) :
    Real.log d - (d - 1) ≤ -(d * (1 - 1 / d) ^ 2 / 2) := by
  have hd0 : 0 < d := by linarith
  have hlog : Real.log d ≤ (d - 1) - (d - 1) ^ 2 / (2 * d) := by
    have hdiff : ∀ x ∈ Set.Icc (1 : ℝ) d,
        HasDerivAt (fun t : ℝ => (t - t⁻¹) / 2 - Real.log t)
          ((1 + x⁻¹ ^ 2) / 2 - x⁻¹) x := fun x hx => by
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => t - t⁻¹) (1 - (- (x ^ 2)⁻¹)) x :=
        (hasDerivAt_id x).sub (hasDerivAt_inv hx0)
      have h2 : HasDerivAt (fun t : ℝ => (t - t⁻¹) / 2) ((1 + x⁻¹ ^ 2) / 2) x := by
        convert h1.div_const 2 using 1
        rw [sub_neg_eq_add, inv_pow]
      exact h2.sub (Real.hasDerivAt_log hx0)
    have hmono : MonotoneOn (fun t : ℝ => (t - t⁻¹) / 2 - Real.log t) (Set.Icc 1 d) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 d)
        (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdiff x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hdiff x (interior_subset hx)).deriv]
          have hsq : 0 ≤ (1 - x⁻¹) ^ 2 / 2 := by positivity
          linarith [show (1 + x⁻¹ ^ 2) / 2 - x⁻¹ = (1 - x⁻¹) ^ 2 / 2 by ring])
    have h0 := hmono (Set.left_mem_Icc.mpr hd) (Set.right_mem_Icc.mpr hd) hd
    simp only [inv_one, sub_self, zero_div, Real.log_one] at h0
    have hident : (d - d⁻¹) / 2 = (d - 1) - (d - 1) ^ 2 / (2 * d) := by
      field_simp
      ring
    linarith
  have hident2 : (d - 1) ^ 2 / (2 * d) = d * (1 - 1 / d) ^ 2 / 2 := by
    field_simp
  linarith

/-- Upper tail inequality for sums of independent geometric random variables:
if `X ~ NegBin(n, p)` (`p ∈ (0, 1]`), then for every `d ≥ 1`,
`Pr[X ≥ d * n / p] ≤ exp(-d * n * (1 - 1 / d)^2 / 2)`. -/
theorem geo_sum_concentration (n : ℕ) (p : I) (hp : 0 < (p : ℝ)) {d : ℝ} (hd : 1 ≤ d) :
    ((negBinPMF n p hp).toOuterMeasure {k : ℕ | d * (n : ℝ) / p ≤ (k : ℝ)}).toReal ≤
      Real.exp (-(d * (n : ℝ) * (1 - 1 / d) ^ 2 / 2)) := by
  rcases eq_or_lt_of_le hd with rfl | hd1
  · simp only [div_one, sub_self, zero_pow two_ne_zero, mul_zero, zero_div, neg_zero, Real.exp_zero]
    exact toOuterMeasure_toReal_le_one _ _
  let θ : ℝ := 1 - 1 / d
  have hd0 : 0 < d := by linarith
  have hθ0 : 0 < θ := by simp only [θ]; rw [sub_pos, div_lt_one hd0]; exact hd1
  have hθ1 : θ < 1 := by simp only [θ]; linarith [div_pos one_pos hd0]
  let lam : ℝ := -Real.log (1 - θ * (p : ℝ))
  have h1θp : 0 < 1 - θ * (p : ℝ) := by nlinarith [p.2.2]
  have hlam_ge : θ * (p : ℝ) ≤ lam := by
    linarith [Real.log_le_sub_one_of_pos h1θp]
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
  have hem := negBinPMF_emgf n p hp hθ1
  have hmarkov :
      (negBinPMF n p hp).toOuterMeasure {k : ℕ | d * (n : ℝ) / p ≤ (k : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-lam * (d * (n : ℝ) / p)) * (1 - θ)⁻¹ ^ n) := by
    rw [PMF.toOuterMeasure_apply]
    calc (∑' k : ℕ, {k : ℕ | d * (n : ℝ) / p ≤ (k : ℝ)}.indicator (⇑(negBinPMF n p hp)) k)
        ≤ ∑' k : ℕ, negBinPMF n p hp k *
            (ENNReal.ofReal (Real.exp (-lam * (d * (n : ℝ) / p))) *
              ENNReal.ofReal (Real.exp (lam * k))) := by
          refine tsum_le_tsum fun k => ?_
          by_cases hk : d * (n : ℝ) / p ≤ (k : ℝ)
          · rw [Set.indicator_of_mem hk, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            conv_lhs => rw [← mul_one (negBinPMF n p hp k)]
            gcongr
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.one_le_exp_iff]
            nlinarith
          · rw [Set.indicator_of_notMem hk]
            exact zero_le
      _ = ENNReal.ofReal (Real.exp (-lam * (d * (n : ℝ) / p))) *
            (∑' k : ℕ, negBinPMF n p hp k * ENNReal.ofReal (Real.exp (lam * k))) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k => by ring
      _ = ENNReal.ofReal (Real.exp (-lam * (d * (n : ℝ) / p)) * (1 - θ)⁻¹ ^ n) := by
          rw [hem, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  refine hto.trans ?_
  have h1θ_inv : (1 - θ)⁻¹ = d := by
    simp only [θ]
    rw [sub_sub_cancel, one_div, inv_inv]
  rw [h1θ_inv]
  have hexp_d : (d : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hd0]
  rw [hexp_d, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hlam_bound : -lam * (d * (n : ℝ) / p) ≤ -(n : ℝ) * (d - 1) := by
    have hmul : θ * (p : ℝ) * (d * (n : ℝ) / p) = (n : ℝ) * (d - 1) := by
      simp only [θ]
      have hpne : (p : ℝ) ≠ 0 := hp.ne'
      field_simp
    have hnn : 0 ≤ d * (n : ℝ) / p := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hlam_ge hnn]
  have hlog := log_sub_le_neg_sq hd
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left hlog hn0]

/-- Specialization of `geo_sum_concentration` for `d ≥ 2`:
`Pr[X ≥ d * n / p] ≤ exp(-d * n / 8)`. -/
theorem geo_sum_concentration_two_le (n : ℕ) (p : I) (hp : 0 < (p : ℝ)) {d : ℝ} (hd : 2 ≤ d) :
    ((negBinPMF n p hp).toOuterMeasure {k : ℕ | d * (n : ℝ) / p ≤ (k : ℝ)}).toReal ≤
      Real.exp (-(d * (n : ℝ) / 8)) := by
  refine (geo_sum_concentration n p hp (by linarith)).trans (Real.exp_le_exp.mpr ?_)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / d := by
    have : 1 / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd
    linarith
  have hsq : (1 / 4 : ℝ) ≤ (1 - 1 / d) ^ 2 := by nlinarith
  have hdn : 0 ≤ d * (n : ℝ) := by positivity
  nlinarith

/-! ### Binomial tail bounds and stochastically dominated mixtures -/

/-- Upper tail bound for `Bin(ℓ, p)`: `Pr[Bin(ℓ, p) ≥ t] ≤ (ℓ.choose t) * p^t`. -/
theorem binomial_tail_le_choose_mul_pow (ℓ t : ℕ) (p : I) :
    ((poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t)).toReal ≤
      (ℓ.choose t : ℝ) * (p : ℝ) ^ t := by
  induction ℓ generalizing t with
  | zero =>
    cases t with
    | zero =>
      simp only [List.replicate_zero, poissonBinomial_nil, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, mul_one]
      exact toOuterMeasure_toReal_le_one _ _
    | succ t =>
      simp only [List.replicate_zero, poissonBinomial_nil, Nat.choose_zero_succ, Nat.cast_zero,
        zero_mul]
      have h0 : (PMF.pure 0).toOuterMeasure (Set.Ici (t + 1)) = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro k
        by_cases hk : t + 1 ≤ k
        · rw [Set.indicator_of_mem hk]
          simp [PMF.pure_apply, show k ≠ 0 by omega]
        · rw [Set.indicator_of_notMem hk]
      rw [h0, ENNReal.toReal_zero]
  | succ ℓ ih =>
    cases t with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      exact toOuterMeasure_toReal_le_one _ _
    | succ t =>
      have hstep :
          (poissonBinomial (List.replicate (ℓ + 1) p)).toOuterMeasure (Set.Ici (t + 1)) =
            ENNReal.ofReal (1 - (p : ℝ)) *
              (poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici (t + 1)) +
            ENNReal.ofReal (p : ℝ) *
              (poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) := by
        rw [List.replicate_succ, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
          PMF.toOuterMeasure_apply]
        have hsplit : ∀ k : ℕ,
            (Set.Ici (t + 1)).indicator (⇑(poissonBinomial (p :: List.replicate ℓ p))) k =
              ENNReal.ofReal (1 - (p : ℝ)) *
                (Set.Ici (t + 1)).indicator (⇑(poissonBinomial (List.replicate ℓ p))) k +
              ENNReal.ofReal (p : ℝ) *
                (match k with
                  | 0 => 0
                  | m + 1 => (Set.Ici t).indicator (⇑(poissonBinomial (List.replicate ℓ p))) m) :=
          fun k => by
            cases k with
            | zero => simp
            | succ m =>
              dsimp only
              by_cases hm : t ≤ m
              · rw [Set.indicator_of_mem (show t + 1 ≤ m + 1 by omega),
                  Set.indicator_of_mem (show t + 1 ≤ m + 1 by omega),
                  Set.indicator_of_mem hm, poissonBinomial_cons_succ]
              · rw [Set.indicator_of_notMem (show m + 1 ∉ Set.Ici (t + 1) by simp; omega),
                  Set.indicator_of_notMem (show m + 1 ∉ Set.Ici (t + 1) by simp; omega),
                  Set.indicator_of_notMem (show m ∉ Set.Ici t by simpa using hm)]
                simp
        simp_rw [hsplit]
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        congr 2
        rw [tsum_nat_zero_add, zero_add]
      have hreal :
          ((poissonBinomial (List.replicate (ℓ + 1) p)).toOuterMeasure (Set.Ici (t + 1))).toReal =
            (1 - (p : ℝ)) *
              ((poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici (t + 1))).toReal +
            (p : ℝ) *
              ((poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t)).toReal := by
        rw [hstep,
          ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (toOuterMeasure_ne_top _ _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (toOuterMeasure_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2), ENNReal.toReal_ofReal p.2.1]
      rw [hreal]
      have h1 := ih (t + 1)
      have h2 := ih t
      have h1p1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
      have hp0 : 0 ≤ (p : ℝ) := p.2.1
      have hchoose : ((ℓ + 1).choose (t + 1) : ℝ) = (ℓ.choose (t + 1) : ℝ) + (ℓ.choose t : ℝ) := by
        exact_mod_cast (Nat.choose_succ_succ' ℓ t).trans (Nat.add_comm _ _)
      calc (1 - (p : ℝ)) *
              ((poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici (t + 1))).toReal +
            (p : ℝ) *
              ((poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t)).toReal
          ≤ 1 * ((ℓ.choose (t + 1) : ℝ) * (p : ℝ) ^ (t + 1)) +
              (p : ℝ) * ((ℓ.choose t : ℝ) * (p : ℝ) ^ t) := by
            have hle1 : (1 - (p : ℝ)) *
                ((poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici (t + 1))).toReal ≤
                1 * ((ℓ.choose (t + 1) : ℝ) * (p : ℝ) ^ (t + 1)) :=
              mul_le_mul h1p1 h1 ENNReal.toReal_nonneg zero_le_one
            have hle2 : (p : ℝ) *
                ((poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t)).toReal ≤
                (p : ℝ) * ((ℓ.choose t : ℝ) * (p : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_left h2 hp0
            linarith
        _ = ((ℓ + 1).choose (t + 1) : ℝ) * (p : ℝ) ^ (t + 1) := by
            rw [hchoose, pow_succ']
            ring

/-- Upper tail bound for `Bin(ℓ, p)` in factorial form:
`Pr[Bin(ℓ, p) ≥ t] ≤ (p^t / t!) * ℓ^t`. -/
theorem binomial_tail_le_pow_div_factorial (ℓ t : ℕ) (p : I) :
    ((poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t)).toReal ≤
      (p : ℝ) ^ t / (t.factorial : ℝ) * (ℓ : ℝ) ^ t := by
  refine (binomial_tail_le_choose_mul_pow ℓ t p).trans ?_
  have hfact : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos t)
  have hch : (ℓ.choose t : ℝ) ≤ (ℓ : ℝ) ^ t / (t.factorial : ℝ) := by
    rw [le_div_iff₀ hfact]
    have hnat : ℓ.choose t * t.factorial ≤ ℓ ^ t := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow ℓ t
    exact_mod_cast hnat
  calc (ℓ.choose t : ℝ) * (p : ℝ) ^ t
      ≤ (ℓ : ℝ) ^ t / (t.factorial : ℝ) * (p : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right hch (pow_nonneg p.2.1 t)
    _ = (p : ℝ) ^ t / (t.factorial : ℝ) * (ℓ : ℝ) ^ t := by ring

/-- Tail bound for a binomial mixture `Bin(L, p)` when `L` is stochastically dominated by
`k * NegBin(m, 2^(-k))` (`m ≤ t`). -/
theorem binomial_mixture_tail_le {L : PMF ℕ} {m k t : ℕ} (hm : m ≤ t) (p : I)
    (hdom : Cslib.Probability.PMF.StochasticallyDominates
      ((negBinPMF m ⟨(2 : ℝ)⁻¹ ^ k, by positivity,
        pow_le_one₀ (by norm_num) (by norm_num)⟩ (by positivity)).map (k * ·)) L) :
    ((L.bind fun ℓ => poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t)).toReal ≤
      (30 * (p : ℝ) * k * (2 : ℝ) ^ (2 * k)) ^ t := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [pow_zero]
    exact toOuterMeasure_toReal_le_one _ _
  let q : I := ⟨(2 : ℝ)⁻¹ ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hq : 0 < (q : ℝ) := by positivity
  by_cases hmk : m = 0 ∨ k = 0
  · have hL0 : L.toOuterMeasure (Set.Ici 1) = 0 := by
      have h1 := hdom.Ici_le 1
      have hdom0 : ((negBinPMF m q hq).map (k * ·)).toOuterMeasure (Set.Ici 1) = 0 := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
        intro n
        by_cases hn : 1 ≤ n
        · rw [Set.indicator_of_mem hn, PMF.map_apply, tsum_eq_zero_iff]
          intro x
          rcases hmk with rfl | rfl
          · by_cases hx : x = 0
            · subst hx; simp [show n ≠ 0 by omega]
            · simp [negBinPMF_zero, PMF.pure_apply, hx]
          · simp [show n ≠ 0 by omega]
        · rw [Set.indicator_of_notMem hn]
      exact le_antisymm (h1.trans_eq hdom0) zero_le
    have hbind0 : (L.bind fun ℓ => poissonBinomial (List.replicate ℓ p)).toOuterMeasure
        (Set.Ici t) = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro n
      by_cases hn : t ≤ n
      · rw [Set.indicator_of_mem hn, PMF.bind_apply, tsum_eq_zero_iff]
        intro ℓ
        rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
        · simp [List.replicate_zero, poissonBinomial_nil, PMF.pure_apply, show n ≠ 0 by omega]
        · have hLℓ : L ℓ = 0 := by
            have hle : L ℓ ≤ L.toOuterMeasure (Set.Ici 1) := by
              rw [PMF.toOuterMeasure_apply]
              refine le_trans ?_ (le_tsum (f := (Set.Ici 1).indicator (⇑L)) ℓ)
              rw [Set.indicator_of_mem (show 1 ≤ ℓ by omega)]
            exact le_antisymm (hle.trans_eq hL0) zero_le
          simp [hLℓ]
      · rw [Set.indicator_of_notMem hn]
    rw [hbind0, ENNReal.toReal_zero]
    positivity
  push Not at hmk
  obtain ⟨hm0, hk0⟩ := hmk
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hbind_eq :
      (L.bind fun ℓ => poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) =
        ∑' ℓ : ℕ, L ℓ * (poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) := by
    rw [PMF.toOuterMeasure_apply]
    have hterm : ∀ n : ℕ,
        (Set.Ici t).indicator (⇑(L.bind fun ℓ => poissonBinomial (List.replicate ℓ p))) n =
          ∑' ℓ : ℕ, L ℓ *
            (Set.Ici t).indicator (⇑(poissonBinomial (List.replicate ℓ p))) n := fun n => by
      by_cases hn : t ≤ n
      · rw [Set.indicator_of_mem hn, PMF.bind_apply]
        refine tsum_congr fun ℓ => by rw [Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hn]
        symm
        rw [tsum_eq_zero_iff]
        intro ℓ
        rw [Set.indicator_of_notMem hn, mul_zero]
    simp_rw [hterm]
    rw [tsum_comm]
    refine tsum_congr fun ℓ => ?_
    rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
  have hle_enn :
      (L.bind fun ℓ => poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) ≤
        ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) *
          ∑' ℓ : ℕ, L ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t) := by
    rw [hbind_eq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ℓ => ?_
    have htail := binomial_tail_le_pow_div_factorial ℓ t p
    have htailE : (poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) ≤
        ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) * ENNReal.ofReal ((ℓ : ℝ) ^ t) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal htail
    calc L ℓ * (poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t)
        ≤ L ℓ * (ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) *
            ENNReal.ofReal ((ℓ : ℝ) ^ t)) := by gcongr
      _ = ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) *
            (L ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t)) := by ring
  have hmono_pow : Monotone (fun ℓ : ℕ => ENNReal.ofReal ((ℓ : ℝ) ^ t)) := fun a b hab =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hab) t)
  have hmom_dom :
      (∑' ℓ : ℕ, L ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t)) ≤
        ENNReal.ofReal ((k : ℝ) ^ t) *
          ∑' x : ℕ, negBinPMF m q hq x * ENNReal.ofReal ((x : ℝ) ^ t) := by
    refine (hdom.tsum_mul_le hmono_pow).trans_eq ?_
    have hmap :
        (∑' ℓ : ℕ, ((negBinPMF m q hq).map (k * ·)) ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t)) =
          ∑' x : ℕ, negBinPMF m q hq x * ENNReal.ofReal (((k * x : ℕ) : ℝ) ^ t) := by
      have hterm : ∀ ℓ : ℕ,
          ((negBinPMF m q hq).map (k * ·)) ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t) =
            ∑' x : ℕ, if ℓ = k * x then negBinPMF m q hq x * ENNReal.ofReal ((ℓ : ℝ) ^ t) else 0 :=
        fun ℓ => by
          rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun x => by split_ifs <;> simp
      simp_rw [hterm]
      rw [tsum_comm]
      refine tsum_congr fun x => ?_
      rw [tsum_eq_single (k * x)]
      · simp
      · intro ℓ hℓ; simp [hℓ]
    rw [hmap, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [Nat.cast_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]
    ring
  have hmom_nb :
      (∑' x : ℕ, negBinPMF m q hq x * ENNReal.ofReal ((x : ℝ) ^ t)) ≤
        ENNReal.ofReal
          ((t.factorial : ℝ) * (Real.exp 1 * (1 + (t : ℝ) / m)) ^ m / (q : ℝ) ^ t) := by
    have hgen := negBinPMF_moment_le_factorial hm1 ht q hq
    have hfin : (∑' x : ℕ, negBinPMF m q hq x * ENNReal.ofReal ((x : ℝ) ^ t)) ≠ ⊤ := by
      let θ : ℝ := 1 / 2
      have hθ0 : 0 < θ := by norm_num [θ]
      have hθ1 : θ < 1 := by norm_num [θ]
      let lam : ℝ := -Real.log (1 - θ * (q : ℝ))
      have h1θq : 0 < 1 - θ * (q : ℝ) := by nlinarith [q.2.2]
      have hlam_ge : θ * (q : ℝ) ≤ lam := by linarith [Real.log_le_sub_one_of_pos h1θq]
      have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
      have hbd : (∑' x : ℕ, negBinPMF m q hq x * ENNReal.ofReal ((x : ℝ) ^ t)) ≤
          ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) * ENNReal.ofReal ((1 - θ)⁻¹ ^ m) := by
        rw [← negBinPMF_emgf m q hq hθ1, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun x => ?_
        have hpw := pow_le_factorial_mul_exp_div_pow (Nat.cast_nonneg x) hlam_pos t
        have hpwE : ENNReal.ofReal ((x : ℝ) ^ t) ≤
            ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) *
              ENNReal.ofReal (Real.exp (lam * x)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by simpa [div_mul_eq_mul_div] using hpw)
        calc negBinPMF m q hq x * ENNReal.ofReal ((x : ℝ) ^ t)
            ≤ negBinPMF m q hq x * (ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) *
                ENNReal.ofReal (Real.exp (lam * x))) := by gcongr
          _ = ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) *
                (negBinPMF m q hq x * ENNReal.ofReal (Real.exp (lam * x))) := by ring
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hbd
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ENNReal.ofReal_ne_top)]
    refine le_trans (le_of_eq ?_) hgen
    refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hcomb :
      (L.bind fun ℓ => poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) ≤
        ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ) * (k : ℝ) ^ t *
          ((t.factorial : ℝ) * (Real.exp 1 * (1 + (t : ℝ) / m)) ^ m / (q : ℝ) ^ t)) := by
    calc _ ≤ ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) *
              (ENNReal.ofReal ((k : ℝ) ^ t) *
                ENNReal.ofReal ((t.factorial : ℝ) *
                  (Real.exp 1 * (1 + (t : ℝ) / m)) ^ m / (q : ℝ) ^ t)) := by
            refine hle_enn.trans ?_
            gcongr
            refine hmom_dom.trans ?_
            gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  refine hto.trans ?_
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hmtR : (m : ℝ) ≤ t := Nat.cast_le.mpr hm
  have he : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have htm_pow : (Real.exp 1 * (1 + (t : ℝ) / m)) ^ m ≤ (2 * Real.exp 1) ^ t := by
    have h1 : 1 + (t : ℝ) / m ≤ 2 * ((t : ℝ) / m) := by
      have : (1 : ℝ) ≤ (t : ℝ) / m := (one_le_div hmR).mpr hmtR
      linarith
    have h2 : ((t : ℝ) / m) ^ m ≤ Real.exp ((t : ℝ) - m) := by
      have hsub : (t : ℝ) / m = 1 + ((t : ℝ) - m) / m := by field_simp; ring
      rw [hsub]
      calc (1 + ((t : ℝ) - m) / m) ^ m
          ≤ Real.exp ((m : ℝ) * (((t : ℝ) - m) / m)) :=
            one_add_pow_le_exp_mul (by rw [← hsub]; positivity) m
        _ = Real.exp ((t : ℝ) - m) := by congr 1; field_simp
    have hem : (Real.exp 1) ^ m = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]
    have het : (Real.exp 1) ^ t = Real.exp t := by rw [← Real.exp_nat_mul, mul_one]
    calc (Real.exp 1 * (1 + (t : ℝ) / m)) ^ m
        = (Real.exp 1) ^ m * (1 + (t : ℝ) / m) ^ m := mul_pow _ _ _
      _ ≤ (Real.exp 1) ^ m * (2 * ((t : ℝ) / m)) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 m) (by positivity)
      _ = 2 ^ m * (Real.exp m * ((t : ℝ) / m) ^ m) := by rw [mul_pow, hem]; ring
      _ ≤ 2 ^ t * (Real.exp m * Real.exp ((t : ℝ) - m)) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hm)
            (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = 2 ^ t * Real.exp t := by rw [← Real.exp_add, add_sub_cancel]
      _ = (2 * Real.exp 1) ^ t := by rw [mul_pow, het]
  have hqinv : (q : ℝ)⁻¹ = (2 : ℝ) ^ k := by
    simp only [q, inv_pow, inv_inv]
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * k) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hfact_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  calc (p : ℝ) ^ t / (t.factorial : ℝ) * (k : ℝ) ^ t *
        ((t.factorial : ℝ) * (Real.exp 1 * (1 + (t : ℝ) / m)) ^ m / (q : ℝ) ^ t)
      = (Real.exp 1 * (1 + (t : ℝ) / m)) ^ m * ((p : ℝ) * (k : ℝ) * (q : ℝ)⁻¹) ^ t := by
        rw [mul_pow, mul_pow, inv_pow]
        field_simp
        ring
    _ ≤ (2 * Real.exp 1) ^ t * ((p : ℝ) * (k : ℝ) * (2 : ℝ) ^ (2 * k)) ^ t := by
        rw [hqinv]
        have hright : ((p : ℝ) * (k : ℝ) * (2 : ℝ) ^ k) ^ t ≤
            ((p : ℝ) * (k : ℝ) * (2 : ℝ) ^ (2 * k)) ^ t :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left h2k_le (by positivity)) t
        exact mul_le_mul htm_pow hright (by positivity) (by positivity)
    _ = (2 * Real.exp 1 * ((p : ℝ) * (k : ℝ) * (2 : ℝ) ^ (2 * k))) ^ t := (mul_pow _ _ _).symm
    _ ≤ (30 * (p : ℝ) * (k : ℝ) * (2 : ℝ) ^ (2 * k)) ^ t := by
        have hpk : 0 ≤ (p : ℝ) * (k : ℝ) * (2 : ℝ) ^ (2 * k) := by positivity
        refine pow_le_pow_left₀ (by positivity) ?_ t
        have h2e : 2 * Real.exp 1 ≤ 30 := by linarith
        nlinarith

/-- Single-geometric tail bound: if `L` is stochastically dominated by `k * Geo(2^(-k))`, then
`Pr[Bin(L, p) ≥ t] ≤ (p * k * 2^k)^t`. -/
theorem binomial_mixture_tail_le_one {L : PMF ℕ} {k t : ℕ} (p : I)
    (hdom : Cslib.Probability.PMF.StochasticallyDominates
      ((geomPMF ⟨(2 : ℝ)⁻¹ ^ k, by positivity,
        pow_le_one₀ (by norm_num) (by norm_num)⟩ (by positivity)).map (k * ·)) L) :
    ((L.bind fun ℓ => poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t)).toReal ≤
      ((p : ℝ) * k * (2 : ℝ) ^ k) ^ t := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [pow_zero]
    exact toOuterMeasure_toReal_le_one _ _
  let q : I := ⟨(2 : ℝ)⁻¹ ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hq : 0 < (q : ℝ) := by positivity
  have hbind_eq :
      (L.bind fun ℓ => poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) =
        ∑' ℓ : ℕ, L ℓ * (poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) := by
    rw [PMF.toOuterMeasure_apply]
    have hterm : ∀ n : ℕ,
        (Set.Ici t).indicator (⇑(L.bind fun ℓ => poissonBinomial (List.replicate ℓ p))) n =
          ∑' ℓ : ℕ, L ℓ *
            (Set.Ici t).indicator (⇑(poissonBinomial (List.replicate ℓ p))) n := fun n => by
      by_cases hn : t ≤ n
      · rw [Set.indicator_of_mem hn, PMF.bind_apply]
        refine tsum_congr fun ℓ => by rw [Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hn]
        symm
        rw [tsum_eq_zero_iff]
        intro ℓ
        rw [Set.indicator_of_notMem hn, mul_zero]
    simp_rw [hterm]
    rw [tsum_comm]
    refine tsum_congr fun ℓ => ?_
    rw [ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
  have hle_enn :
      (L.bind fun ℓ => poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) ≤
        ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) *
          ∑' ℓ : ℕ, L ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t) := by
    rw [hbind_eq, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ℓ => ?_
    have htailE : (poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) ≤
        ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) * ENNReal.ofReal ((ℓ : ℝ) ^ t) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (binomial_tail_le_pow_div_factorial ℓ t p)
    calc L ℓ * (poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t)
        ≤ L ℓ * (ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) *
            ENNReal.ofReal ((ℓ : ℝ) ^ t)) := by gcongr
      _ = ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) *
            (L ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t)) := by ring
  have hmono_pow : Monotone (fun ℓ : ℕ => ENNReal.ofReal ((ℓ : ℝ) ^ t)) := fun a b hab =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hab) t)
  have hmom_dom :
      (∑' ℓ : ℕ, L ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t)) ≤
        ENNReal.ofReal ((k : ℝ) ^ t) *
          ∑' x : ℕ, geomPMF q hq x * ENNReal.ofReal ((x : ℝ) ^ t) := by
    refine (hdom.tsum_mul_le hmono_pow).trans_eq ?_
    have hmap :
        (∑' ℓ : ℕ, ((geomPMF q hq).map (k * ·)) ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t)) =
          ∑' x : ℕ, geomPMF q hq x * ENNReal.ofReal (((k * x : ℕ) : ℝ) ^ t) := by
      have hterm : ∀ ℓ : ℕ,
          ((geomPMF q hq).map (k * ·)) ℓ * ENNReal.ofReal ((ℓ : ℝ) ^ t) =
            ∑' x : ℕ, if ℓ = k * x then geomPMF q hq x * ENNReal.ofReal ((ℓ : ℝ) ^ t) else 0 :=
        fun ℓ => by
          rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          refine tsum_congr fun x => by split_ifs <;> simp
      simp_rw [hterm]
      rw [tsum_comm]
      refine tsum_congr fun x => ?_
      rw [tsum_eq_single (k * x)]
      · simp
      · intro ℓ hℓ; simp [hℓ]
    rw [hmap, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [Nat.cast_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]
    ring
  have hmom_g :
      (∑' x : ℕ, geomPMF q hq x * ENNReal.ofReal ((x : ℝ) ^ t)) ≤
        ENNReal.ofReal ((t.factorial : ℝ) / (q : ℝ) ^ t) := by
    have hfin : (∑' x : ℕ, geomPMF q hq x * ENNReal.ofReal ((x : ℝ) ^ t)) ≠ ⊤ := by
      let θ : ℝ := 1 / 2
      have hθ0 : 0 < θ := by norm_num [θ]
      have hθ1 : θ < 1 := by norm_num [θ]
      let lam : ℝ := -Real.log (1 - θ * (q : ℝ))
      have h1θq : 0 < 1 - θ * (q : ℝ) := by nlinarith [q.2.2]
      have hlam_ge : θ * (q : ℝ) ≤ lam := by linarith [Real.log_le_sub_one_of_pos h1θq]
      have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_ge
      have hbd : (∑' x : ℕ, geomPMF q hq x * ENNReal.ofReal ((x : ℝ) ^ t)) ≤
          ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) * ENNReal.ofReal ((1 - θ)⁻¹) := by
        rw [← geomPMF_emgf q hq hθ1, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun x => ?_
        have hpw := pow_le_factorial_mul_exp_div_pow (Nat.cast_nonneg x) hlam_pos t
        have hpwE : ENNReal.ofReal ((x : ℝ) ^ t) ≤
            ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) *
              ENNReal.ofReal (Real.exp (lam * x)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by simpa [div_mul_eq_mul_div] using hpw)
        calc geomPMF q hq x * ENNReal.ofReal ((x : ℝ) ^ t)
            ≤ geomPMF q hq x * (ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) *
                ENNReal.ofReal (Real.exp (lam * x))) := by gcongr
          _ = ENNReal.ofReal ((t.factorial : ℝ) / lam ^ t) *
                (geomPMF q hq x * ENNReal.ofReal (Real.exp (lam * x))) := by ring
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hbd
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ENNReal.ofReal_ne_top)]
    refine le_trans (le_of_eq ?_) (geomPMF_moment_le q hq t)
    refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hcomb :
      (L.bind fun ℓ => poissonBinomial (List.replicate ℓ p)).toOuterMeasure (Set.Ici t) ≤
        ENNReal.ofReal (((p : ℝ) * k * (2 : ℝ) ^ k) ^ t) := by
    calc _ ≤ ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ)) *
              (ENNReal.ofReal ((k : ℝ) ^ t) *
                ENNReal.ofReal ((t.factorial : ℝ) / (q : ℝ) ^ t)) := by
            refine hle_enn.trans ?_
            gcongr
            refine hmom_dom.trans ?_
            gcongr
      _ = ENNReal.ofReal ((p : ℝ) ^ t / (t.factorial : ℝ) * (k : ℝ) ^ t *
            ((t.factorial : ℝ) / (q : ℝ) ^ t)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          ring_nf
      _ = ENNReal.ofReal (((p : ℝ) * k * (2 : ℝ) ^ k) ^ t) := by
          congr 1
          have hfact : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
          have hqeq : (q : ℝ) = ((2 : ℝ) ^ k)⁻¹ := by simp [q, inv_pow]
          rw [hqeq, inv_pow, div_inv_eq_mul, mul_pow, mul_pow]
          field_simp
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Vandermonde upper bound `(s + r).choose r ≤ s^r * 2^r` for `1 ≤ s`. -/
theorem choose_add_le_pow_mul_two_pow {s : ℕ} (hs : 1 ≤ s) (r : ℕ) :
    (s + r).choose r ≤ s ^ r * 2 ^ r := by
  have hvand : (s + r).choose r = ∑ j ∈ Finset.range (r + 1), s.choose j * r.choose (r - j) := by
    rw [Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => s.choose i * r.choose j) r]
  rw [hvand]
  have h1 : ∀ j ∈ Finset.range (r + 1), s.choose j ≤ s ^ r := fun j hj => by
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : s.choose j * j.factorial ≤ s ^ j := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow s j
    exact (Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)).trans
      (hmul.trans (Nat.pow_le_pow_right hs hjr))
  calc ∑ j ∈ Finset.range (r + 1), s.choose j * r.choose (r - j)
      ≤ ∑ j ∈ Finset.range (r + 1), s ^ r * r.choose (r - j) :=
        Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (h1 j hj)
    _ = s ^ r * ∑ j ∈ Finset.range (r + 1), r.choose (r - j) := (Finset.mul_sum _ _ _).symm
    _ = s ^ r * ∑ j ∈ Finset.range (r + 1), r.choose j := by
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        exact Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = s ^ r * 2 ^ r := by rw [Nat.sum_range_choose]

end CslibFrontier.Probability.NegativeBinomial
