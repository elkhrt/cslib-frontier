module

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.StochasticDomination.Adapted
import CslibFrontier.Probability.Azuma
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StochasticDomination.SequentialUpper
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Tail Inequalities for Adapted Bernoulli Counts

This module establishes Chernoff-style upper and lower exponential tail inequalities for the
cumulative number of successes (`Cslib.Probability.PMF.seqCount`) in a finite-horizon sequential
`PMF` process (`Cslib.Probability.PMF.seqProcess`) when the conditional probability of each step's
event given the prior history is uniformly bounded above or below by a parameter `p > 0`.

Unlike additive Azuma–Hoeffding bounds whose exponent scales linearly in `1 / N`, the bounds here
retain the multiplicative variance scale `μ = N p`, yielding `exp(-Δ² / (2 μ + 2 Δ))` for the upper
tail and `exp(-Δ² / (2 μ))` for the lower tail via recursive moment-generating-function induction.

## Main results

* `CslibFrontier.Probability.bernoulli_seqCount_upper_tail`: upper tail bound
  `Pr[X ≥ N p + Δ] ≤ exp(-Δ² / (2 N p + 2 Δ))` under conditional probability upper bound `≤ p`.
* `CslibFrontier.Probability.bernoulli_seqCount_lower_tail`: lower tail bound
  `Pr[X ≤ N p - Δ] ≤ exp(-Δ² / (2 N p))` under conditional probability lower bound `≥ p`.
-/

public section

namespace CslibFrontier.Probability

open Finset
open scoped BigOperators Cslib.Probability.PMF

open Cslib.Probability.PMF

/-- Elementary scalar inequality `x² / (2 + 2 x) ≤ (1 + x) log(1 + x) - x` for `x ≥ 0`. -/
private lemma mul_log_sub_ge_div {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / (2 + 2 * x) ≤ (1 + x) * Real.log (1 + x) - x := by
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t - t ^ 2 / (2 + 2 * t)
  let g' : ℝ → ℝ := fun t => Real.log (1 + t) - (t ^ 2 + 2 * t) / (2 * (1 + t) ^ 2)
  have hg'_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g' (1 / (1 + u) - 1 / (1 + u) ^ 3) u := by
    intro u hu0
    have hpos : (0 : ℝ) < 1 + u := by linarith
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + u)) u := by
      have h0 : HasDerivAt (fun s : ℝ => 1 + s) 1 u := by
        simpa using (hasDerivAt_id' u).const_add (1 : ℝ)
      simpa using h0.log hpos.ne'
    have hd2 : HasDerivAt (fun s => (s ^ 2 + 2 * s) / (2 * (1 + s) ^ 2))
        (1 / (1 + u) ^ 3) u := by
      have hnum : HasDerivAt (fun s : ℝ => s ^ 2 + 2 * s) (2 * u + 2) u := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u) u := by
          convert hasDerivAt_pow 2 u using 1; ring
        have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 u := by
          simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
        exact h1.add h2
      have hden : HasDerivAt (fun s : ℝ => 2 * (1 + s) ^ 2) (4 * (1 + u)) u := by
        have h0 : HasDerivAt (fun s : ℝ => 1 + s) 1 u := by
          simpa using (hasDerivAt_id' u).const_add (1 : ℝ)
        have h1 : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) (2 * (1 + u)) u := by
          convert h0.pow 2 using 1; ring
        convert h1.const_mul (2 : ℝ) using 1; ring
      convert hnum.div hden (by positivity) using 1
      field_simp [hpos.ne']
      ring
    exact hd1.sub hd2
  have hg'_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g' t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hmono : MonotoneOn g' (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_
        · exact (continuousOn_const.add continuousOn_id).log fun u hu => by
            dsimp; linarith [Set.mem_Ici.1 hu]
        · refine ContinuousOn.div ?_ ?_ fun u hu => by
            have : (0 : ℝ) < 1 + u := by linarith [Set.mem_Ici.1 hu]
            dsimp; positivity
          · exact (continuousOn_pow 2).add (continuousOn_const.mul continuousOn_id)
          · exact continuousOn_const.mul ((continuousOn_const.add continuousOn_id).pow 2)
      · intro u hu
        have hu0 : 0 < u := by simpa [interior_Ici] using hu
        exact (hg'_deriv u hu0).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu0 : 0 < u := by simpa [interior_Ici] using hu
        have hpos : (0 : ℝ) < 1 + u := by linarith
        rw [(hg'_deriv u hu0).deriv]
        have hle : (1 : ℝ) ≤ (1 + u) ^ 2 := by nlinarith
        have hsub : 0 ≤ ((1 + u) ^ 2 - 1) / (1 + u) ^ 3 :=
          div_nonneg (by linarith) (by positivity)
        have heq : 1 / (1 + u) - 1 / (1 + u) ^ 3 = ((1 + u) ^ 2 - 1) / (1 + u) ^ 3 := by
          field_simp [hpos.ne']
        linarith
    have h0 := hmono Set.self_mem_Ici ht ht0
    simpa [g'] using h0
  have hg_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g (g' u) u := by
    intro u hu0
    have hpos : (0 : ℝ) < 1 + u := by linarith
    have hd1 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s) - s) (Real.log (1 + u)) u := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 u := by
        simpa using (hasDerivAt_id' u).const_add (1 : ℝ)
      have hb : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + u)) u := by
        simpa using ha.log hpos.ne'
      convert (ha.mul hb).sub (hasDerivAt_id' u) using 1
      field_simp [hpos.ne']
      ring
    have hd2 : HasDerivAt (fun s => s ^ 2 / (2 + 2 * s))
        ((u ^ 2 + 2 * u) / (2 * (1 + u) ^ 2)) u := by
      have hnum : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u) u := by
        convert hasDerivAt_pow 2 u using 1; ring
      have hden : HasDerivAt (fun s : ℝ => 2 + 2 * s) 2 u := by
        simpa using ((hasDerivAt_id' u).const_mul (2 : ℝ)).const_add 2
      convert hnum.div hden (by linarith) using 1
      field_simp [hpos.ne']
      ring
    exact hd1.sub hd2
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_id) ?_
      · exact (continuousOn_const.add continuousOn_id).mul
          ((continuousOn_const.add continuousOn_id).log fun u hu => by
            dsimp; linarith [Set.mem_Ici.1 hu])
      · exact (continuousOn_pow 2).div
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun u hu => by dsimp; linarith [Set.mem_Ici.1 hu]
    · intro u hu
      have hu0 : 0 < u := by simpa [interior_Ici] using hu
      exact (hg_deriv u hu0).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 < u := by simpa [interior_Ici] using hu
      rw [(hg_deriv u hu0).deriv]
      exact hg'_nonneg u hu0.le
  have h0 := hg_mono Set.self_mem_Ici hx hx
  simp only [g, add_zero, Real.log_one, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h0
  linarith

/-- Exponential moment bound for an adapted Bernoulli count process with conditional success
probabilities bounded above by `p`. -/
private lemma seqCount_mgf_upper {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (E : ∀ t : ℕ, (Fin t → α) → Set α)
    {p : ℝ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ n : ℕ,
      (∀ t < n, ∀ h ∈ (seqProcess step t).support,
        ((step t h).toOuterMeasure (E t h)).toReal ≤ p) →
      ∑ h : Fin n → α, ((seqProcess step n) h).toReal * Real.exp (lam * (seqCount E n h : ℝ)) ≤
        Real.exp ((n : ℝ) * p * (Real.exp lam - 1)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero]
    have hsum : ∑ h : Fin 0 → α, ((seqProcess step 0) h).toReal *
        Real.exp (lam * (seqCount E 0 h : ℝ)) =
        ∑ h : Fin 0 → α, ((seqProcess step 0) h).toReal := by
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [seqCount_zero]
    rw [hsum, Cslib.Probability.PMF.sum_toReal]
  | succ n ih =>
    intro hcond
    have hprev := ih fun t ht => hcond t (Nat.lt_succ_of_lt ht)
    have hstep_eq :
        ∑ h : Fin (n + 1) → α,
          ((seqProcess step (n + 1)) h).toReal * Real.exp (lam * (seqCount E (n + 1) h : ℝ)) =
        ∑ h : Fin n → α, ((seqProcess step n) h).toReal *
          ∑ a : α, ((step n h) a).toReal *
            Real.exp (lam * (seqCount E (n + 1) (Fin.snoc h a) : ℝ)) := by
      have hts := tsum_toReal_seqProcess_step step n
        (fun h => Real.exp (lam * (seqCount E (n + 1) h : ℝ)))
        (C := Real.exp (lam * (n + 1 : ℕ)))
        (fun h => by
          rw [abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          have hle : (seqCount E (n + 1) h : ℝ) ≤ (n + 1 : ℕ) := by
            exact_mod_cast Cslib.Probability.PMF.seqCount_le E (n + 1) h
          exact mul_le_mul_of_nonneg_left hle hlam)
      simpa only [tsum_fintype] using hts
    rw [hstep_eq]
    have hfactor : ∀ h ∈ (seqProcess step n).support,
        ∑ a : α, ((step n h) a).toReal *
          Real.exp (lam * (seqCount E (n + 1) (Fin.snoc h a) : ℝ)) ≤
        Real.exp (lam * (seqCount E n h : ℝ)) * Real.exp (p * (Real.exp lam - 1)) := by
      intro h hh
      classical
      have h1 : ∀ a : α, Real.exp (lam * (seqCount E (n + 1) (Fin.snoc h a) : ℝ)) =
          Real.exp (lam * (seqCount E n h : ℝ)) *
            (1 + (Real.exp lam - 1) * (if a ∈ E n h then (1 : ℝ) else 0)) := by
        intro a
        rw [seqCount_snoc]
        by_cases ha : a ∈ E n h
        · simp only [ha, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
          ring
        · simp only [ha, ↓reduceIte, add_zero, mul_zero, mul_one]
      simp_rw [h1]
      have h2 : ∑ a : α, ((step n h) a).toReal *
          (Real.exp (lam * (seqCount E n h : ℝ)) *
            (1 + (Real.exp lam - 1) * (if a ∈ E n h then (1 : ℝ) else 0))) =
          Real.exp (lam * (seqCount E n h : ℝ)) *
            (1 + (Real.exp lam - 1) * ((step n h).toOuterMeasure (E n h)).toReal) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
        simp_rw [← mul_assoc]
        rw [Finset.sum_congr rfl (fun a _ => by ring :
          ∀ a ∈ (Finset.univ : Finset α),
            ((step n h) a).toReal * Real.exp (lam * (seqCount E n h : ℝ)) *
              (1 + (Real.exp lam - 1) * if a ∈ E n h then (1 : ℝ) else 0) =
            Real.exp (lam * (seqCount E n h : ℝ)) *
              (((step n h) a).toReal +
                (Real.exp lam - 1) * (((step n h) a).toReal * if a ∈ E n h then 1 else 0)))]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal,
          ← Finset.mul_sum]
      rw [h2]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hexp : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam)
      have hp' := hcond n (Nat.lt_succ_self n) h hh
      calc 1 + (Real.exp lam - 1) * ((step n h).toOuterMeasure (E n h)).toReal
          ≤ 1 + (Real.exp lam - 1) * p := by gcongr
        _ = 1 + p * (Real.exp lam - 1) := by ring
        _ ≤ Real.exp (p * (Real.exp lam - 1)) := by
            linarith [Real.add_one_le_exp (p * (Real.exp lam - 1))]
    calc ∑ h : Fin n → α, ((seqProcess step n) h).toReal *
          ∑ a : α, ((step n h) a).toReal *
            Real.exp (lam * (seqCount E (n + 1) (Fin.snoc h a) : ℝ))
        ≤ ∑ h : Fin n → α, ((seqProcess step n) h).toReal *
            (Real.exp (lam * (seqCount E n h : ℝ)) * Real.exp (p * (Real.exp lam - 1))) := by
          refine Finset.sum_le_sum fun h _ => ?_
          by_cases hh : h ∈ (seqProcess step n).support
          · exact mul_le_mul_of_nonneg_left (hfactor h hh) ENNReal.toReal_nonneg
          · rw [((seqProcess step n).apply_eq_zero_iff h).mpr hh, ENNReal.toReal_zero,
              zero_mul, zero_mul]
      _ = (∑ h : Fin n → α, ((seqProcess step n) h).toReal *
            Real.exp (lam * (seqCount E n h : ℝ))) * Real.exp (p * (Real.exp lam - 1)) := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
      _ ≤ Real.exp ((n : ℝ) * p * (Real.exp lam - 1)) * Real.exp (p * (Real.exp lam - 1)) := by
          exact mul_le_mul_of_nonneg_right hprev (Real.exp_pos _).le
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * p * (Real.exp lam - 1)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- Multiplicative upper-tail concentration inequality for adapted Bernoulli sums: if `E t h`
occurs with conditional probability at most `p > 0` at every step `t < N` on the support of the
sequential process, then for `μ = N * p` and every `Δ > 0`,
`Pr[seqCount E N ≥ μ + Δ] ≤ exp(-Δ² / (2 μ + 2 Δ))`. -/
theorem bernoulli_seqCount_upper_tail {α : Type*} [Finite α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (E : ∀ t : ℕ, (Fin t → α) → Set α)
    {N : ℕ} (hN : 0 < N) {p Δ : ℝ} (hp0 : 0 < p) (hΔ : 0 < Δ)
    (hcond : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure (E t h)).toReal ≤ p) :
    ((seqProcess step N).toOuterMeasure
      {h | (N : ℝ) * p + Δ ≤ (seqCount E N h : ℝ)}).toReal ≤
      Real.exp (-Δ ^ 2 / (2 * ((N : ℝ) * p) + 2 * Δ)) := by
  classical
  have := Fintype.ofFinite α
  set μ : ℝ := (N : ℝ) * p
  have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hN) hp0
  set x : ℝ := Δ / μ
  have hx : 0 < x := div_pos hΔ hμ
  set lam : ℝ := Real.log (1 + x)
  have hlam : 0 ≤ lam := Real.log_nonneg (by linarith)
  have hmgf := seqCount_mgf_upper step E hlam N hcond
  have hmarkov :
      Real.exp (lam * (μ + Δ)) *
        ((seqProcess step N).toOuterMeasure {h | μ + Δ ≤ (seqCount E N h : ℝ)}).toReal ≤
      ∑ h : Fin N → α, ((seqProcess step N) h).toReal * Real.exp (lam * (seqCount E N h : ℝ)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hh : μ + Δ ≤ (seqCount E N h : ℝ)
    · simp only [Set.mem_ofPred_eq, hh, ↓reduceIte, mul_one]
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hlam)) ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hh, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hbound : ((seqProcess step N).toOuterMeasure {h | μ + Δ ≤ (seqCount E N h : ℝ)}).toReal ≤
      Real.exp (μ * (Real.exp lam - 1) - lam * (μ + Δ)) := by
    have h1 := hmarkov.trans hmgf
    have hpos : 0 < Real.exp (lam * (μ + Δ)) := Real.exp_pos _
    rw [Real.exp_sub]
    exact (le_div_iff₀' hpos).mpr h1
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hexp_lam : Real.exp lam = 1 + x := Real.exp_log (by linarith)
  rw [hexp_lam]
  have hineq := mul_log_sub_ge_div hx.le
  have hkey : μ * (1 + x - 1) - Real.log (1 + x) * (μ + Δ) =
      -μ * ((1 + x) * Real.log (1 + x) - x) := by
    have hΔeq : Δ = μ * x := (mul_div_cancel₀ Δ hμ.ne').symm
    rw [hΔeq]
    ring
  rw [hkey]
  have hrhs : -Δ ^ 2 / (2 * μ + 2 * Δ) = -μ * (x ^ 2 / (2 + 2 * x)) := by
    have hΔeq : Δ = μ * x := (mul_div_cancel₀ Δ hμ.ne').symm
    rw [hΔeq]
    field_simp [hμ.ne', (by linarith : (2 : ℝ) + 2 * x ≠ 0)]
  rw [hrhs]
  nlinarith

/-- Multiplicative lower-tail concentration inequality for adapted Bernoulli sums: if `E t h`
occurs with conditional probability at least `p > 0` at every step `t < N` on the support of the
sequential process, then for `μ = N * p` and `0 < Δ ≤ μ`,
`Pr[seqCount E N ≤ μ - Δ] ≤ exp(-Δ² / (2 μ))`. -/
theorem bernoulli_seqCount_lower_tail {α : Type*} [Finite α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (E : ∀ t : ℕ, (Fin t → α) → Set α)
    {N : ℕ} (hN : 0 < N) {p Δ : ℝ} (hp0 : 0 < p) (hΔ0 : 0 < Δ) (hΔμ : Δ ≤ (N : ℝ) * p)
    (hcond : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      p ≤ ((step t h).toOuterMeasure (E t h)).toReal) :
    ((seqProcess step N).toOuterMeasure
      {h | (seqCount E N h : ℝ) ≤ (N : ℝ) * p - Δ}).toReal ≤
      Real.exp (-Δ ^ 2 / (2 * ((N : ℝ) * p))) := by
  classical
  have := Fintype.ofFinite α
  set μ : ℝ := (N : ℝ) * p
  have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hN) hp0
  set lam : ℝ := Δ / μ
  have hlam0 : 0 < lam := div_pos hΔ0 hμ
  have hmgf : ∀ n : ℕ, n ≤ N →
      ∑ h : Fin n → α, ((seqProcess step n) h).toReal * Real.exp (-lam * (seqCount E n h : ℝ)) ≤
        Real.exp ((n : ℝ) * p * (Real.exp (-lam) - 1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, Real.exp_zero]
      have hsum : ∑ h : Fin 0 → α, ((seqProcess step 0) h).toReal *
          Real.exp (-lam * (seqCount E 0 h : ℝ)) =
          ∑ h : Fin 0 → α, ((seqProcess step 0) h).toReal := by
        refine Finset.sum_congr rfl fun h _ => ?_
        simp [seqCount_zero]
      rw [hsum, Cslib.Probability.PMF.sum_toReal]
    | succ n ih =>
      intro hn
      have hprev := ih (Nat.le_of_succ_le hn)
      have hstep_eq :
          ∑ h : Fin (n + 1) → α,
            ((seqProcess step (n + 1)) h).toReal * Real.exp (-lam * (seqCount E (n + 1) h : ℝ)) =
          ∑ h : Fin n → α, ((seqProcess step n) h).toReal *
            ∑ a : α, ((step n h) a).toReal *
              Real.exp (-lam * (seqCount E (n + 1) (Fin.snoc h a) : ℝ)) := by
        have hts := tsum_toReal_seqProcess_step step n
          (fun h => Real.exp (-lam * (seqCount E (n + 1) h : ℝ)))
          (C := 1)
          (fun h => by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (seqCount E (n + 1) h : ℝ) := Nat.cast_nonneg _
              nlinarith))
        simpa only [tsum_fintype] using hts
      rw [hstep_eq]
      have hfactor : ∀ h ∈ (seqProcess step n).support,
          ∑ a : α, ((step n h) a).toReal *
            Real.exp (-lam * (seqCount E (n + 1) (Fin.snoc h a) : ℝ)) ≤
          Real.exp (-lam * (seqCount E n h : ℝ)) * Real.exp (p * (Real.exp (-lam) - 1)) := by
        intro h hh
        have h1 : ∀ a : α, Real.exp (-lam * (seqCount E (n + 1) (Fin.snoc h a) : ℝ)) =
            Real.exp (-lam * (seqCount E n h : ℝ)) *
              (1 + (Real.exp (-lam) - 1) * (if a ∈ E n h then (1 : ℝ) else 0)) := by
          intro a
          rw [seqCount_snoc]
          by_cases ha : a ∈ E n h
          · simp only [ha, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
            ring
          · simp only [ha, ↓reduceIte, add_zero, mul_zero, mul_one]
        simp_rw [h1]
        have h2 : ∑ a : α, ((step n h) a).toReal *
            (Real.exp (-lam * (seqCount E n h : ℝ)) *
              (1 + (Real.exp (-lam) - 1) * (if a ∈ E n h then (1 : ℝ) else 0))) =
            Real.exp (-lam * (seqCount E n h : ℝ)) *
              (1 + (Real.exp (-lam) - 1) * ((step n h).toOuterMeasure (E n h)).toReal) := by
          rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
          simp_rw [← mul_assoc]
          rw [Finset.sum_congr rfl (fun a _ => by ring :
            ∀ a ∈ (Finset.univ : Finset α),
              ((step n h) a).toReal * Real.exp (-lam * (seqCount E n h : ℝ)) *
                (1 + (Real.exp (-lam) - 1) * if a ∈ E n h then (1 : ℝ) else 0) =
              Real.exp (-lam * (seqCount E n h : ℝ)) *
                (((step n h) a).toReal +
                  (Real.exp (-lam) - 1) * (((step n h) a).toReal * if a ∈ E n h then 1 else 0)))]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal,
            ← Finset.mul_sum]
        rw [h2]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hneg : Real.exp (-lam) - 1 ≤ 0 :=
          sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith))
        have hp' := hcond n (Nat.lt_of_succ_le hn) h hh
        calc 1 + (Real.exp (-lam) - 1) * ((step n h).toOuterMeasure (E n h)).toReal
            ≤ 1 + (Real.exp (-lam) - 1) * p := by nlinarith
          _ = 1 + p * (Real.exp (-lam) - 1) := by ring
          _ ≤ Real.exp (p * (Real.exp (-lam) - 1)) := by
              linarith [Real.add_one_le_exp (p * (Real.exp (-lam) - 1))]
      calc ∑ h : Fin n → α, ((seqProcess step n) h).toReal *
            ∑ a : α, ((step n h) a).toReal *
              Real.exp (-lam * (seqCount E (n + 1) (Fin.snoc h a) : ℝ))
          ≤ ∑ h : Fin n → α, ((seqProcess step n) h).toReal *
              (Real.exp (-lam * (seqCount E n h : ℝ)) * Real.exp (p * (Real.exp (-lam) - 1))) := by
            refine Finset.sum_le_sum fun h _ => ?_
            by_cases hh : h ∈ (seqProcess step n).support
            · exact mul_le_mul_of_nonneg_left (hfactor h hh) ENNReal.toReal_nonneg
            · rw [((seqProcess step n).apply_eq_zero_iff h).mpr hh, ENNReal.toReal_zero,
                zero_mul, zero_mul]
        _ = (∑ h : Fin n → α, ((seqProcess step n) h).toReal *
              Real.exp (-lam * (seqCount E n h : ℝ))) * Real.exp (p * (Real.exp (-lam) - 1)) := by
            simp_rw [← mul_assoc]
            rw [← Finset.sum_mul]
        _ ≤ Real.exp ((n : ℝ) * p * (Real.exp (-lam) - 1)) *
              Real.exp (p * (Real.exp (-lam) - 1)) :=
            mul_le_mul_of_nonneg_right hprev (Real.exp_pos _).le
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * p * (Real.exp (-lam) - 1)) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
  have hmarkov :
      Real.exp (-lam * (μ - Δ)) *
        ((seqProcess step N).toOuterMeasure {h | (seqCount E N h : ℝ) ≤ μ - Δ}).toReal ≤
      ∑ h : Fin N → α, ((seqProcess step N) h).toReal * Real.exp (-lam * (seqCount E N h : ℝ)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    by_cases hh : (seqCount E N h : ℝ) ≤ μ - Δ
    · simp only [Set.mem_ofPred_eq, hh, ↓reduceIte, mul_one]
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) ENNReal.toReal_nonneg
    · simp only [Set.mem_ofPred_eq, hh, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hbound : ((seqProcess step N).toOuterMeasure {h | (seqCount E N h : ℝ) ≤ μ - Δ}).toReal ≤
      Real.exp (μ * (Real.exp (-lam) - 1) - (-lam * (μ - Δ))) := by
    have h1 := hmarkov.trans (hmgf N le_rfl)
    rw [Real.exp_sub]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr h1
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hexp_quad : Real.exp (-lam) ≤ 1 - lam + lam ^ 2 / 2 := by
    let φ : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-1 + t + Real.exp (-t)) t := by
      intro t
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id' t).neg.const_add (1 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
        ring
      have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := ha.add hb
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
        simpa using hneg.exp
      convert h1.sub h2 using 1
      ring
    have hmono : MonotoneOn φ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuousOn_const.sub continuousOn_id).add
          ((continuousOn_pow 2).div_const 2)).sub
          (Real.continuous_exp.comp continuous_neg).continuousOn
      · intro t _
        exact (hφ_deriv t).differentiableAt.differentiableWithinAt
      · intro t _
        rw [(hφ_deriv t).deriv]
        linarith [Real.add_one_le_exp (-t)]
    have h0 := hmono Set.self_mem_Ici hlam0.le hlam0.le
    simp only [φ, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, neg_zero, Real.exp_zero, sub_self] at h0
    linarith
  have hstep : μ * (Real.exp (-lam) - 1) - (-lam * (μ - Δ)) ≤
      μ * (-lam + lam ^ 2 / 2) + lam * (μ - Δ) := by
    nlinarith
  refine hstep.trans_eq ?_
  have hΔeq : Δ = μ * lam := (mul_div_cancel₀ Δ hμ.ne').symm
  rw [hΔeq]
  field_simp [hμ.ne']
  ring

end CslibFrontier.Probability
