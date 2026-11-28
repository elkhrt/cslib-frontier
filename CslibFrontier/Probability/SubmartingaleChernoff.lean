module

public import CslibFrontier.Probability.Azuma
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse Markov and Multiplicative Submartingale Lower-Tail Inequalities

This module provides two elementary discrete concentration inequalities for `PMF`-valued
processes:

* Reverse Markov inequalities (`reverse_markov`, `reverse_markov_ge`) for bounded real-valued
  random variables `X ≤ 1` on a finite probability space.
* A multiplicative lower-tail bound (`submartingale_lower_tail_of_cond_drift`) for sequential
  processes with `[0, 1]`-valued step increments whose conditional expectation at every reachable
  history is at least `μ > 0`:
  `Pr[Z_m < (1 - η) * m * μ] < exp (-η² * μ * m / 2)` for every `η > 0`.

## Main results

* `CslibFrontier.Probability.reverse_markov`: strict reverse Markov lower bound on `Pr[p < X]`.
* `CslibFrontier.Probability.reverse_markov_ge`: non-strict reverse Markov lower bound on
  `Pr[p ≤ X]`.
* `CslibFrontier.Probability.submartingale_lower_tail_of_cond_drift`: multiplicative lower-tail
  Chernoff-style bound for `[0, 1]`-increment submartingales with uniform conditional drift.
-/

public section

namespace CslibFrontier.Probability

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- Reverse Markov inequality for a random variable `X ≤ 1` under a discrete distribution `μ` on a
finite space: whenever `p < E[X]`, `Pr[p < X] ≥ (E[X] - p) / (1 - p)`. -/
theorem reverse_markov {α : Type*} [Fintype α] (μ : PMF α) (X : α → ℝ)
    (hX1 : ∀ a, X a ≤ 1) {p : ℝ} (hp : p < ∑ a, (μ a).toReal * X a) :
    ((∑ a, (μ a).toReal * X a) - p) / (1 - p) ≤
      (μ.toOuterMeasure {a | p < X a}).toReal := by
  classical
  have hEX1 : ∑ a, (μ a).toReal * X a ≤ 1 := sum_mul_le μ X 1 hX1
  have h1p : 0 < 1 - p := by linarith
  rw [div_le_iff₀ h1p, toOuterMeasure_toReal_eq_sum_ite]
  have hpt (a : α) : (μ a).toReal * X a ≤
      (μ a).toReal * (p + (1 - p) * if p < X a then (1 : ℝ) else 0) := by
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases ha : p < X a
    · simp only [ha, ↓reduceIte, mul_one]; linarith [hX1 a]
    · simp only [ha, ↓reduceIte, mul_zero, add_zero]; exact not_lt.mp ha
  have hsum := (sum_le_sum fun a _ => hpt a).trans_eq
    (sum_affine μ p (1 - p) (fun a => if p < X a then (1 : ℝ) else 0))
  simp only [Set.mem_ofPred_eq]
  linarith

/-- Non-strict reverse Markov inequality: for `X ≤ 1` and `p < 1`,
`Pr[p ≤ X] ≥ (E[X] - p) / (1 - p)`. -/
theorem reverse_markov_ge {α : Type*} [Fintype α] (μ : PMF α) (X : α → ℝ)
    (hX1 : ∀ a, X a ≤ 1) {p : ℝ} (hp1 : p < 1) :
    ((∑ a, (μ a).toReal * X a) - p) / (1 - p) ≤
      (μ.toOuterMeasure {a | p ≤ X a}).toReal := by
  classical
  have h1p : 0 < 1 - p := by linarith
  rw [div_le_iff₀ h1p, toOuterMeasure_toReal_eq_sum_ite]
  have hpt (a : α) : (μ a).toReal * X a ≤
      (μ a).toReal * (p + (1 - p) * if p ≤ X a then (1 : ℝ) else 0) := by
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases ha : p ≤ X a
    · simp only [ha, ↓reduceIte, mul_one]; linarith [hX1 a]
    · simp only [ha, ↓reduceIte, mul_zero, add_zero]; exact (not_le.mp ha).le
  have hsum := (sum_le_sum fun a _ => hpt a).trans_eq
    (sum_affine μ p (1 - p) (fun a => if p ≤ X a then (1 : ℝ) else 0))
  simp only [Set.mem_ofPred_eq]
  linarith

private theorem exp_neg_mul_le_one_add {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (-t * s) ≤ 1 + s * (Real.exp (-t) - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-t)) (sub_nonneg.mpr hs.2) hs.1
    (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm s (-t)] at h
  linarith

private theorem exp_neg_lt_one_sub_add_sq_div_two {η : ℝ} (hη : 0 < η) :
    Real.exp (-η) < 1 - η + η ^ 2 / 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hη.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  have hlt : 1 + η + η ^ 2 / 2 < Real.exp η := by nlinarith [pow_pos hη 3]
  have hpos : 0 < 1 - η + η ^ 2 / 2 := by nlinarith [sq_nonneg (η - 1)]
  rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos η)]
  have hprod : 1 < (1 - η + η ^ 2 / 2) * (1 + η + η ^ 2 / 2) := by
    have h4 : 0 < η ^ 4 / 4 := by positivity
    linarith [show (1 - η + η ^ 2 / 2) * (1 + η + η ^ 2 / 2) = 1 + η ^ 4 / 4 by ring]
  nlinarith

private theorem tsum_seqProcess_exp_neg_le {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (Z : ∀ k : ℕ, (Fin k → α) → ℝ)
    {μ t : ℝ} (ht : 0 ≤ t) (m : ℕ) (hZ0 : Z 0 Fin.elim0 = 0)
    (hrange : ∀ k, k < m → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, Z (k + 1) (Fin.snoc h x) - Z k h ∈ Set.Icc (0 : ℝ) 1)
    (hdrift : ∀ k, k < m → ∀ h ∈ (seqProcess step k).support,
      μ ≤ ∑' x : α, ((step k h) x).toReal * (Z (k + 1) (Fin.snoc h x) - Z k h)) :
    ∑' h : Fin m → α, seqProcess step m h * ENNReal.ofReal (Real.exp (-t * Z m h)) ≤
      ENNReal.ofReal (Real.exp (m * μ * (Real.exp (-t) - 1))) := by
  induction m with
  | zero =>
    rw [seqProcess, tsum_eq_single Fin.elim0 fun h hh => absurd (Subsingleton.elim h _) hh]
    simp [hZ0]
  | succ m ih =>
    have ih' := ih (fun k hk => hrange k (Nat.lt_succ_of_lt hk))
      (fun k hk => hdrift k (Nat.lt_succ_of_lt hk))
    rw [seqProcess, tsum_bind_mul]
    have hstep (h : Fin m → α) :
        seqProcess step m h *
          (∑' h' : Fin (m + 1) → α, ((step m h).map fun x => Fin.snoc h x) h' *
            ENNReal.ofReal (Real.exp (-t * Z (m + 1) h'))) ≤
        seqProcess step m h *
          (ENNReal.ofReal (Real.exp (-t * Z m h)) *
            ENNReal.ofReal (Real.exp (μ * (Real.exp (-t) - 1)))) := by
      classical
      by_cases hh : h ∈ (seqProcess step m).support
      · rw [tsum_map_mul]
        refine mul_le_mul_right ?_ _
        let Δ : α → ℝ := fun x => Z (m + 1) (Fin.snoc h x) - Z m h
        have hsplit (x : α) :
            step m h x * ENNReal.ofReal (Real.exp (-t * Z (m + 1) (Fin.snoc h x))) =
              ENNReal.ofReal (Real.exp (-t * Z m h)) *
                (step m h x * ENNReal.ofReal (Real.exp (-t * Δ x))) := by
          rw [show -t * Z (m + 1) (Fin.snoc h x) = -t * Z m h + -t * Δ x by dsimp [Δ]; ring,
            Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm]
        simp_rw [hsplit]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        have hΔ := hrange m (Nat.lt_succ_self m) h hh
        have hμ := hdrift m (Nat.lt_succ_self m) h hh
        have hterm_eq (x : α) :
            step m h x * ENNReal.ofReal (Real.exp (-t * Δ x)) =
              ENNReal.ofReal ((step m h x).toReal * Real.exp (-t * Δ x)) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top _ x)]
        have hs_exp : Summable fun x : α => (step m h x).toReal * Real.exp (-t * Δ x) :=
          summable_toReal_mul_of_abs_le (step m h) (fun x => Real.exp (-t * Δ x)) (C := 1)
            fun x hx => by
              rw [abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht)
                (hΔ x hx).1)
        have hs_Δ : Summable fun x : α => (step m h x).toReal * Δ x :=
          summable_toReal_mul_of_abs_le (step m h) Δ (C := 1) fun x hx => by
            rw [abs_of_nonneg (hΔ x hx).1]; exact (hΔ x hx).2
        have hlin_sum : Summable fun x : α =>
            (step m h x).toReal + (step m h x).toReal * Δ x * (Real.exp (-t) - 1) :=
          (summable_toReal (step m h)).add (hs_Δ.mul_right _)
        have hreal : ∑' x : α, (step m h x).toReal * Real.exp (-t * Δ x) ≤
            Real.exp (μ * (Real.exp (-t) - 1)) := by
          have hpt (x : α) : (step m h x).toReal * Real.exp (-t * Δ x) ≤
              (step m h x).toReal + (step m h x).toReal * Δ x * (Real.exp (-t) - 1) := by
            by_cases hx : x ∈ (step m h).support
            · have hc := exp_neg_mul_le_one_add (hΔ x hx) t
              have hm := mul_le_mul_of_nonneg_left hc (ENNReal.toReal_nonneg (a := step m h x))
              linarith
            · rw [(step m h).apply_eq_zero_iff x |>.mpr hx, ENNReal.toReal_zero]
              simp
          have hle1 := hs_exp.tsum_le_tsum hpt hlin_sum
          rw [(summable_toReal (step m h)).tsum_add (hs_Δ.mul_right (Real.exp (-t) - 1)),
            tsum_toReal, tsum_mul_right] at hle1
          have hexp_np : Real.exp (-t) - 1 ≤ 0 :=
            sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
          have hle2 : (∑' x : α, (step m h x).toReal * Δ x) * (Real.exp (-t) - 1) ≤
              μ * (Real.exp (-t) - 1) :=
            mul_le_mul_of_nonpos_right hμ hexp_np
          linarith [Real.add_one_le_exp (μ * (Real.exp (-t) - 1))]
        simp_rw [hterm_eq]
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun x => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) hs_exp]
        exact ENNReal.ofReal_le_ofReal hreal
      · rw [((seqProcess step m).apply_eq_zero_iff h).mpr hh, zero_mul, zero_mul]
    calc ∑' h : Fin m → α, seqProcess step m h *
            ∑' h' : Fin (m + 1) → α, ((step m h).map fun x => Fin.snoc h x) h' *
              ENNReal.ofReal (Real.exp (-t * Z (m + 1) h'))
        ≤ ∑' h : Fin m → α, seqProcess step m h *
            (ENNReal.ofReal (Real.exp (-t * Z m h)) *
              ENNReal.ofReal (Real.exp (μ * (Real.exp (-t) - 1)))) := tsum_le_tsum hstep
      _ = (∑' h : Fin m → α, seqProcess step m h * ENNReal.ofReal (Real.exp (-t * Z m h))) *
            ENNReal.ofReal (Real.exp (μ * (Real.exp (-t) - 1))) := by
          simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal (Real.exp (m * μ * (Real.exp (-t) - 1))) *
            ENNReal.ofReal (Real.exp (μ * (Real.exp (-t) - 1))) := mul_le_mul_left ih' _
      _ = ENNReal.ofReal (Real.exp (((m + 1 : ℕ) : ℝ) * μ * (Real.exp (-t) - 1))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; push_cast; ring

/-- Multiplicative lower-tail bound for `[0, 1]`-increment sequential processes with uniform
conditional drift: if `Z 0 = 0`, every supported step increment `Z (k + 1) - Z k` lies in `[0, 1]`
and has conditional expectation at least `μ > 0`, then for every `η > 0`,
`Pr[Z m < (1 - η) * m * μ] < exp (-η² * μ * m / 2)`. -/
theorem submartingale_lower_tail_of_cond_drift {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (Z : ∀ k : ℕ, (Fin k → α) → ℝ)
    {μ η : ℝ} (hμ0 : 0 < μ) (hη0 : 0 < η) (m : ℕ) (hZ0 : Z 0 Fin.elim0 = 0)
    (hrange : ∀ k, k < m → ∀ h ∈ (seqProcess step k).support,
      ∀ x ∈ (step k h).support, Z (k + 1) (Fin.snoc h x) - Z k h ∈ Set.Icc (0 : ℝ) 1)
    (hdrift : ∀ k, k < m → ∀ h ∈ (seqProcess step k).support,
      μ ≤ ∑' x : α, ((step k h) x).toReal * (Z (k + 1) (Fin.snoc h x) - Z k h)) :
    ((seqProcess step m).toOuterMeasure
        {h : Fin m → α | Z m h < (1 - η) * m * μ}).toReal <
      Real.exp (-(η ^ 2 * μ * m / 2)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hempty : {h : Fin 0 → α | Z 0 h < (1 - η) * (0 : ℕ) * μ} = ∅ := by
      ext h
      simp [Subsingleton.elim h Fin.elim0, hZ0]
    rw [hempty]
    simp
  · set E : Set (Fin m → α) := {h | Z m h < (1 - η) * m * μ}
    have hmarkov :
        (seqProcess step m).toOuterMeasure E *
          ENNReal.ofReal (Real.exp (-η * ((1 - η) * m * μ))) ≤
        ENNReal.ofReal (Real.exp (m * μ * (Real.exp (-η) - 1))) := by
      rw [toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_right]
      refine (tsum_le_tsum fun h => ?_).trans
        (tsum_seqProcess_exp_neg_le step Z hη0.le m hZ0 hrange hdrift)
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      classical
      by_cases hh : h ∈ E
      · simp only [Set.indicator_of_mem hh, Pi.one_apply, one_mul]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (show Z m h ≤ (1 - η) * m * μ from hh.le)
            (neg_nonpos.mpr hη0.le)))
      · simp only [Set.indicator_of_notMem hh, zero_mul, zero_le]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ← le_div_iff₀ (Real.exp_pos _),
      ← Real.exp_sub] at hreal
    refine hreal.trans_lt (Real.exp_lt_exp.mpr ?_)
    have hlt := exp_neg_lt_one_sub_add_sq_div_two hη0
    have hmμ : 0 < (m : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hm) hμ0
    have hmul : (m : ℝ) * μ * (Real.exp (-η) - 1) < (m : ℝ) * μ * (-η + η ^ 2 / 2) :=
      mul_lt_mul_of_pos_left (by linarith) hmμ
    linarith

end CslibFrontier.Probability
