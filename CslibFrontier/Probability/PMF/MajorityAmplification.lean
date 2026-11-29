module

public import CslibFrontier.Probability.PMF.Bind
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Majority-Vote Amplification and Good/Bad Conditioning Bounds for Discrete Distributions

This module provides two reusable probabilistic inequalities for discrete probability mass
functions (`PMF`):

* Exponential error reduction via odd-size majority voting over i.i.d. Boolean trials with success
  probability at least `2 / 3`, derived from finite-PMF Hoeffding concentration.
* Good/bad event conditioning bounds for monadic `PMF.bind` expressions, bounding error
  probabilities and distinguishing advantages by the probability of the bad event plus the
  uniform bound on the good event.

## Main results

* `CslibFrontier.Probability.majority_fail_le_inv_two_pow`: `18 * K + 1` i.i.d. Boolean trials
  with bias `≥ 2 / 3` fail under majority vote with probability at most `2⁻ᴷ`.
* `CslibFrontier.Probability.bind_err_le_bad_add_good`: if `Pr[K a = true] ≤ M` for `a ∈ G`,
  then `Pr[μ.bind K = true] ≤ Pr_μ[Gᶜ] + M`.
* `CslibFrontier.Probability.abs_bind_sub_le_bad_add_good`: if
  `|Pr[K₁ a = true] - Pr[K₂ a = true]| ≤ M` for `a ∈ G`, then
  `|Pr[μ.bind K₁ = true] - Pr[μ.bind K₂ = true]| ≤ Pr_μ[Gᶜ] + M`.
-/

public section

namespace CslibFrontier.Probability

open Cslib.Probability

private theorem exp_neg_nat_le_inv_two_pow (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ ((2 : ℝ)⁻¹) ^ k := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have h2 : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h1
  have h3 : Real.exp (-(k : ℝ)) = (Real.exp (-1)) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h3]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) h2 k

private theorem summable_pmf_toReal {α : Type*} (p : PMF α) :
    Summable (fun a => (p a).toReal) := by
  have hsum : HasSum (fun a => p a) 1 := p.hasSum_coe_one
  exact ENNReal.summable_toReal (by rw [hsum.tsum_eq]; exact ENNReal.one_ne_top)

private theorem tsum_pmf_toReal {α : Type*} (p : PMF α) :
    ∑' a : α, (p a).toReal = 1 := by
  have h1 := ENNReal.tsum_toReal_eq (f := fun a => p a) (fun a => p.apply_ne_top a)
  rw [← h1, p.tsum_coe, ENNReal.toReal_one]

/-- Majority-vote tail bound: for `M = 18 * K + 1` i.i.d. Boolean trials each equal to `target`
with probability `≥ 2 / 3`, strict majority fails with probability `≤ (2 : ℝ)⁻¹ ^ K`. -/
theorem majority_fail_le_inv_two_pow (K : ℕ) (μ : PMF Bool) (target : Bool)
    (hp : (2 / 3 : ℝ) ≤ (μ target).toReal) :
    ((PMF.pi (fun _ : Fin (18 * K + 1) => μ)).toOuterMeasure
      { v | decide (18 * K + 1 < 2 * (List.ofFn v).count true) ≠ target }).toReal ≤
      ((2 : ℝ)⁻¹) ^ K := by
  classical
  set M := 18 * K + 1
  let score : Fin M → Bool → ℝ := fun _ b => if b = target then 1 else 0
  have hscore : ∀ i a, a ∈ μ.support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _; dsimp only [score]; split_ifs <;> norm_num
  have hmean :
      ∑ i : Fin M, ∑ a : Bool, (μ a).toReal * score i a = (M : ℝ) * (μ target).toReal := by
    dsimp only [score]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [Fintype.sum_bool]
    cases target <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      mul_one, mul_zero, add_zero, zero_add]
  have hsub : { v : Fin M → Bool | decide (M < 2 * (List.ofFn v).count true) ≠ target } ⊆
      { v : Fin M → Bool | ∑ i : Fin M, score i (v i) ≤
        (∑ i : Fin M, ∑ a : Bool, (μ a).toReal * score i a) -
          (Fintype.card (Fin M) : ℝ) * (1 / 6) } := by
    intro v hv
    change decide (M < 2 * (List.ofFn v).count true) ≠ target at hv
    change ∑ i : Fin M, score i (v i) ≤ _
    rw [hmean, Fintype.card_fin]
    have hcount_true : (List.ofFn v).count true =
        (Finset.univ.filter (fun i : Fin M => v i = true)).card := by
      have h1 : ∀ (k : ℕ) (w : Fin k → Bool),
          (List.ofFn w).count true =
            (Finset.univ.filter (fun i : Fin k => w i = true)).card := by
        intro k
        induction k with
        | zero => intro w; simp
        | succ k ih =>
          intro w
          rw [List.ofFn_succ, List.count_cons, ih (fun i => w i.succ)]
          rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
          cases w 0 <;> simp [Nat.add_comm]
      exact h1 M v
    have hsum_eq : ∑ i : Fin M, score i (v i) =
        ((Finset.univ.filter (fun i : Fin M => v i = target)).card : ℝ) := by
      simp only [score, Finset.sum_boole]
    rw [hsum_eq]
    have hcard_le : 2 * (Finset.univ.filter (fun i : Fin M => v i = target)).card ≤ M := by
      cases target
      · simp only [decide_eq_false_iff_not, ne_eq, not_not] at hv
        rw [hcount_true] at hv
        have hcomp : (Finset.univ.filter (fun i : Fin M => v i = false)).card +
            (Finset.univ.filter (fun i : Fin M => v i = true)).card = M := by
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          have hpt : ∀ i : Fin M, (if v i = false then 1 else 0) +
              (if v i = true then 1 else 0) = 1 := fun i => by cases v i <;> simp
          simp_rw [hpt]; simp
        omega
      · simp only [decide_eq_true_eq, ne_eq] at hv
        rw [hcount_true] at hv
        omega
    have hcard_leR :
        (2 : ℝ) * ((Finset.univ.filter (fun i : Fin M => v i = target)).card : ℝ) ≤
          (M : ℝ) := by exact_mod_cast hcard_le
    nlinarith
  have hmono : ((PMF.pi (fun _ : Fin M => μ)).toOuterMeasure
      { v | decide (M < 2 * (List.ofFn v).count true) ≠ target }).toReal ≤
      ((PMF.pi (fun _ : Fin M => μ)).toOuterMeasure
        { v | ∑ i : Fin M, score i (v i) ≤
          (∑ i : Fin M, ∑ a : Bool, (μ a).toReal * score i a) -
            (Fintype.card (Fin M) : ℝ) * (1 / 6) }).toReal :=
    ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin M => μ) score hscore
    (γ := 1 / 6) (by norm_num)
  have hexp : Real.exp (-2 * (Fintype.card (Fin M) : ℝ) * (1 / 6 : ℝ) ^ 2) ≤
      Real.exp (-(K : ℝ)) := by
    apply Real.exp_le_exp.mpr
    simp only [Fintype.card_fin, M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  exact le_trans (le_trans hmono hhoeff) (le_trans hexp (exp_neg_nat_le_inv_two_pow K))

/-- Good/bad event bound for error probabilities: if `Pr[K a = true] ≤ M` on a good event `G`,
then `Pr[μ.bind K = true] ≤ Pr_μ[Gᶜ] + M`. -/
theorem bind_err_le_bad_add_good {α : Type*} (μ : PMF α) (K : α → PMF Bool) (G : Set α)
    {M : ℝ} (hM : 0 ≤ M) (hG : ∀ a ∈ G, (K a true).toReal ≤ M) :
    ((μ.bind K) true).toReal ≤ (μ.toOuterMeasure Gᶜ).toReal + M := by
  classical
  have hGc_ne_top : μ.toOuterMeasure Gᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.toOuterMeasure_le_one μ Gᶜ)
  have hbound : (μ.bind K) true ≤ μ.toOuterMeasure Gᶜ + ENNReal.ofReal M := by
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    have hconst : ENNReal.ofReal M = ∑' a, μ a * ENNReal.ofReal M := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hconst, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ G
    · simp only [Set.indicator, Set.mem_compl_iff, ha, not_true_eq_false, ↓reduceIte, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hM).mpr (hG a ha)
    · simp only [Set.indicator, Set.mem_compl_iff, ha, not_false_eq_true, ↓reduceIte]
      calc μ a * K a true ≤ μ a * 1 := mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
        _ = μ a := mul_one _
        _ ≤ μ a + μ a * ENNReal.ofReal M := le_self_add
  have hne : μ.toOuterMeasure Gᶜ + ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hGc_ne_top, ENNReal.ofReal_ne_top⟩
  calc ((μ.bind K) true).toReal
      ≤ (μ.toOuterMeasure Gᶜ + ENNReal.ofReal M).toReal := ENNReal.toReal_mono hne hbound
    _ = (μ.toOuterMeasure Gᶜ).toReal + M := by
        rw [ENNReal.toReal_add hGc_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hM]

/-- Good/bad event bound for distinguishing advantage: if `|Pr[K₁ a = 1] - Pr[K₂ a = 1]| ≤ M`
on a good event `G`, then
`|Pr[μ.bind K₁ = true] - Pr[μ.bind K₂ = true]| ≤ Pr_μ[Gᶜ] + M`. -/
theorem abs_bind_sub_le_bad_add_good {α : Type*} (μ : PMF α) (K₁ K₂ : α → PMF Bool)
    (G : Set α) {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ a ∈ G, |(K₁ a true).toReal - (K₂ a true).toReal| ≤ M) :
    |((μ.bind K₁) true).toReal - ((μ.bind K₂) true).toReal| ≤
      (μ.toOuterMeasure Gᶜ).toReal + M := by
  classical
  have hrepr (K : α → PMF Bool) :
      ((μ.bind K) true).toReal = ∑' a : α, (μ a).toReal * (K a true).toReal := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a =>
      ENNReal.mul_ne_top (μ.apply_ne_top a) (PMF.apply_ne_top _ _)]
    exact tsum_congr fun a => ENNReal.toReal_mul
  have hsumK (K : α → PMF Bool) : Summable (fun a => (μ a).toReal * (K a true).toReal) :=
    Summable.of_nonneg_of_le (fun a => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun a => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by
          rw [ENNReal.ofReal_one]; exact PMF.coe_le_one (K a) true)))
      (summable_pmf_toReal μ)
  have hsub_sum :
      Summable (fun a => (μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal)) := by
    simpa only [mul_sub] using (hsumK K₁).sub (hsumK K₂)
  have habs_sum :
      Summable (fun a => |(μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal)|) :=
    hsub_sum.abs
  have hind_sum : Summable (fun a => Gᶜ.indicator (fun x => (μ x).toReal) a) :=
    Summable.of_nonneg_of_le
      (fun a => by by_cases ha : a ∈ Gᶜ <;> simp [Set.indicator, ha, ENNReal.toReal_nonneg])
      (fun a => by by_cases ha : a ∈ Gᶜ <;> simp [Set.indicator, ha, ENNReal.toReal_nonneg])
      (summable_pmf_toReal μ)
  have hM_sum : Summable (fun a => (μ a).toReal * M) := (summable_pmf_toReal μ).mul_right M
  have hbad_eq : (μ.toOuterMeasure Gᶜ).toReal =
      ∑' a, Gᶜ.indicator (fun x => (μ x).toReal) a := by
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun a => by
      by_cases ha : a ∈ Gᶜ <;> simp [Set.indicator, ha, μ.apply_ne_top]]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ Gᶜ <;> simp [Set.indicator, ha]
  rw [hrepr K₁, hrepr K₂, ← Summable.tsum_sub (hsumK K₁) (hsumK K₂)]
  have hrew :
      (∑' a, ((μ a).toReal * (K₁ a true).toReal - (μ a).toReal * (K₂ a true).toReal)) =
      ∑' a, (μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal) :=
    tsum_congr fun a => by ring
  rw [hrew]
  calc |∑' a, (μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal)|
      ≤ ∑' a, |(μ a).toReal * ((K₁ a true).toReal - (K₂ a true).toReal)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_sum.norm
    _ ≤ ∑' a, (Gᶜ.indicator (fun x => (μ x).toReal) a + (μ a).toReal * M) := by
        refine Summable.tsum_le_tsum (fun a => ?_) habs_sum (hind_sum.add hM_sum)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        by_cases ha : a ∈ G
        · simp only [Set.indicator, Set.mem_compl_iff, ha, not_true_eq_false, ↓reduceIte,
            zero_add]
          exact mul_le_mul_of_nonneg_left (hG a ha) ENNReal.toReal_nonneg
        · simp only [Set.indicator, Set.mem_compl_iff, ha, not_false_eq_true, ↓reduceIte]
          have h1 : (K₁ a true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
            rw [ENNReal.ofReal_one]; exact PMF.coe_le_one (K₁ a) true)
          have h2 : (K₂ a true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
            rw [ENNReal.ofReal_one]; exact PMF.coe_le_one (K₂ a) true)
          have hdiff : |(K₁ a true).toReal - (K₂ a true).toReal| ≤ 1 :=
            abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := K₁ a true)],
              by linarith [ENNReal.toReal_nonneg (a := K₂ a true)]⟩
          have hmul1 :
              (μ a).toReal * |(K₁ a true).toReal - (K₂ a true).toReal| ≤ (μ a).toReal :=
            mul_le_of_le_one_right ENNReal.toReal_nonneg hdiff
          have hnn : 0 ≤ (μ a).toReal * M := mul_nonneg ENNReal.toReal_nonneg hM
          linarith
    _ = (μ.toOuterMeasure Gᶜ).toReal + M := by
        rw [Summable.tsum_add hind_sum hM_sum, ← hbad_eq, tsum_mul_right,
          tsum_pmf_toReal, one_mul]

end CslibFrontier.Probability
