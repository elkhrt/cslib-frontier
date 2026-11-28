/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.MinEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Average Min-Entropy and Pseudo-Average Min-Entropy

This module defines the average conditional maximum probability (`avgMaxProb`), average
min-entropy (`avgMinEntropy`), prediction probability (`predictProb`), and computational
pseudo-average min-entropy (`HasPseudoAvgMinEntropy`) for finite joint probability distributions.

Average min-entropy measures the residual unpredictability of a secret `B` given correlated
side information `X`:
`H̃_∞(B | X) = -log₂ (∑ x, Pr[X = x] · 2 ^ (-H_∞(B | X = x)))`.
We link this directly to `Cslib.Probability.PMF.minEntropy` and
`Cslib.Probability.PMF.conditionalSnd`, prove its exact equivalence with optimal Bayes
predictability, and prove that computational pseudo-average min-entropy implies unpredictability
against bounded-complexity predictors.

## Main definitions

* `CslibFrontier.Probability.avgMaxProb`: optimal Bayes prediction probability
  `∑ x, max_b J(x, b)`.
* `CslibFrontier.Probability.avgMinEntropy`: average min-entropy `-log₂ (avgMaxProb J)`.
* `CslibFrontier.Probability.predictProb`: success probability `Pr_{(x, b) ~ J}[f x = b]` of a
  predictor `f : X → Y`.
* `CslibFrontier.Probability.HasPseudoAvgMinEntropy`: computational indistinguishability from a
  joint distribution sharing the same `X`-marginal and having average min-entropy at least `k`.

## Main results

* `CslibFrontier.Probability.avgMaxProb_bounds`: `0 < avgMaxProb J ≤ 1`.
* `CslibFrontier.Probability.avgMaxProb_eq_sum_rpow_neg_minEntropy`: bridges `avgMaxProb J` to
  `Cslib.Probability.PMF.minEntropy` and `Cslib.Probability.PMF.conditionalSnd`.
* `CslibFrontier.Probability.le_avgMinEntropy_iff`: `k ≤ avgMinEntropy J ↔ avgMaxProb J ≤ 2^(-k)`.
* `CslibFrontier.Probability.le_avgMinEntropy_iff_predictProb_le`: `k ≤ avgMinEntropy J` holds
  if and only if every predictor `f : X → Y` succeeds with probability at most `2^(-k)`.
* `CslibFrontier.Probability.predictProb_le_of_hasPseudoAvgMinEntropy`: pseudo-average
  min-entropy at least `log₂(1 / (1 - δ))` with error `ε` implies every predictor in the class
  succeeds with probability at most `1 - (δ - ε)`.
-/

public section

namespace CslibFrontier.Probability

open scoped BigOperators

/-- Real expectation of a real-valued function under a finite `PMF`. -/
noncomputable def expectReal {X : Type*} [Fintype X] (D : PMF X) (f : X → ℝ) : ℝ :=
  ∑ x : X, (D x).toReal * f x

/-- Optimal Bayes predictability `∑ x, max_b Pr[X = x ∧ B = b]` of `B` given `X` under `J`. -/
noncomputable def avgMaxProb {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (J : PMF (X × Y)) : ℝ :=
  ∑ x : X, Finset.univ.sup' Finset.univ_nonempty (fun b : Y ↦ (J (x, b)).toReal)

/-- Average min-entropy `H̃_∞(B | X) = -log₂(∑ x, max_b J(x, b))`. -/
noncomputable def avgMinEntropy {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (J : PMF (X × Y)) : ℝ :=
  -Real.logb 2 (avgMaxProb J)

/-- Prediction probability `Pr_{(x, b) ~ J}[f x = b]` of a predictor `f : X → Y`. -/
noncomputable def predictProb {X Y : Type*} [Fintype X]
    (J : PMF (X × Y)) (f : X → Y) : ℝ :=
  ∑ x : X, (J (x, f x)).toReal

/-- Computational `(F, ε)`-pseudo-average min-entropy at least `k`: there exists a joint
distribution `C` with the same first marginal as `J`, average min-entropy at least `k`, and
expectation within `ε` of `J` on every distinguisher in `F`. -/
@[expose] def HasPseudoAvgMinEntropy {X Y ι : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (F : ι → X × Y → ℝ) (J : PMF (X × Y)) (k ε : ℝ) : Prop :=
  ∃ C : PMF (X × Y),
    C.map Prod.fst = J.map Prod.fst ∧
    k ≤ avgMinEntropy C ∧
    ∀ i : ι, |expectReal J (F i) - expectReal C (F i)| ≤ ε

private theorem pmf_sum_toReal {X : Type*} [Fintype X] (D : PMF X) :
    ∑ x : X, (D x).toReal = 1 := by
  have h1 : ∑ x : X, D x = 1 := by simpa [tsum_fintype] using D.tsum_coe
  rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top D x), h1, ENNReal.toReal_one]

/-- Real marginal mass `(J.map Prod.fst x).toReal` equals the fiber sum `∑ b, (J (x, b)).toReal`. -/
theorem map_fst_toReal {X Y : Type*} [Fintype Y] (J : PMF (X × Y)) (x : X) :
    ((J.map Prod.fst) x).toReal = ∑ b : Y, (J (x, b)).toReal := by
  rw [Cslib.Probability.PMF.map_fst_apply, tsum_fintype,
    ENNReal.toReal_sum (fun b _ ↦ PMF.apply_ne_top J (x, b))]

/-- `avgMaxProb J` is strictly positive and at most `1`. -/
theorem avgMaxProb_bounds {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (J : PMF (X × Y)) :
    0 < avgMaxProb J ∧ avgMaxProb J ≤ 1 := by
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · have hlower : 1 / (Fintype.card Y : ℝ) ≤ avgMaxProb J := by
      rw [div_le_iff₀ hYpos]
      unfold avgMaxProb
      rw [Finset.sum_mul]
      calc
        (1 : ℝ) = ∑ p : X × Y, (J p).toReal := (pmf_sum_toReal J).symm
        _ = ∑ x : X, ∑ b : Y, (J (x, b)).toReal := Fintype.sum_prod_type _
        _ ≤ ∑ x : X, (Finset.univ.sup' Finset.univ_nonempty fun b : Y ↦ (J (x, b)).toReal) *
              (Fintype.card Y : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            calc
              ∑ b : Y, (J (x, b)).toReal
                ≤ ∑ _b : Y, Finset.univ.sup' Finset.univ_nonempty
                    (fun b : Y ↦ (J (x, b)).toReal) :=
                  Finset.sum_le_sum fun b hb ↦ Finset.le_sup' (fun b : Y ↦ (J (x, b)).toReal) hb
              _ = _ := by simp [mul_comm]
    linarith [div_pos zero_lt_one hYpos]
  · unfold avgMaxProb
    calc
      ∑ x : X, Finset.univ.sup' Finset.univ_nonempty (fun b : Y ↦ (J (x, b)).toReal)
        ≤ ∑ x : X, ∑ b : Y, (J (x, b)).toReal := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [Finset.sup'_le_iff]
          intro b hb
          exact Finset.single_le_sum (f := fun b : Y ↦ (J (x, b)).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) hb
      _ = ∑ p : X × Y, (J p).toReal := (Fintype.sum_prod_type (fun p : X × Y ↦ (J p).toReal)).symm
      _ = 1 := pmf_sum_toReal J

/-- `avgMaxProb J` equals `∑ x, Pr[X = x] · 2 ^ (-minEntropy (conditionalSnd J x))`. -/
theorem avgMaxProb_eq_sum_rpow_neg_minEntropy {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (J : PMF (X × Y)) :
    avgMaxProb J =
      ∑ x : X, ((J.map Prod.fst) x).toReal *
        (2 : ℝ) ^ (-Cslib.Probability.PMF.minEntropy
          (Cslib.Probability.PMF.conditionalSnd J x)) := by
  unfold avgMaxProb
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ (J.map Prod.fst).support
  · have hx_ne : (J.map Prod.fst) x ≠ 0 := (PMF.mem_support_iff _ _).mp hx
    have hx_pos : 0 < ((J.map Prod.fst) x).toReal :=
      ENNReal.toReal_pos hx_ne (PMF.apply_ne_top _ _)
    have hsup_cond : Finset.univ.sup' Finset.univ_nonempty
          (fun b : Y ↦ (Cslib.Probability.PMF.conditionalSnd J x b).toReal) =
        (2 : ℝ) ^ (-Cslib.Probability.PMF.minEntropy
          (Cslib.Probability.PMF.conditionalSnd J x)) := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro b _
        exact Cslib.Probability.PMF.toReal_apply_le_rpow_neg_minEntropy _ b
      · rcases Cslib.Probability.PMF.exists_surprisal_eq_minEntropy
            (Cslib.Probability.PMF.conditionalSnd J x) with ⟨b0, hb0, hsurp⟩
        have hb0_pos : 0 < (Cslib.Probability.PMF.conditionalSnd J x b0).toReal :=
          ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hb0) (PMF.apply_ne_top _ _)
        have heq : (2 : ℝ) ^ (-Cslib.Probability.PMF.minEntropy
              (Cslib.Probability.PMF.conditionalSnd J x)) =
            (Cslib.Probability.PMF.conditionalSnd J x b0).toReal := by
          rw [← hsurp]
          unfold Cslib.Probability.PMF.surprisal
          rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hb0_pos]
        rw [heq]
        exact Finset.le_sup' (fun b : Y ↦ (Cslib.Probability.PMF.conditionalSnd J x b).toReal)
          (Finset.mem_univ b0)
    rw [← hsup_cond]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro b hb
      have hmul : (J (x, b)).toReal =
          ((J.map Prod.fst) x).toReal * (Cslib.Probability.PMF.conditionalSnd J x b).toReal := by
        rw [← ENNReal.toReal_mul, Cslib.Probability.PMF.marginal_mul_conditionalSnd]
      rw [hmul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun b : Y ↦ (Cslib.Probability.PMF.conditionalSnd J x b).toReal) hb)
        (le_of_lt hx_pos)
    · rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun b : Y ↦ (Cslib.Probability.PMF.conditionalSnd J x b).toReal) with ⟨b0, hb0, hmax⟩
      rw [hmax]
      have hmul : ((J.map Prod.fst) x).toReal *
            (Cslib.Probability.PMF.conditionalSnd J x b0).toReal = (J (x, b0)).toReal := by
        rw [← ENNReal.toReal_mul, Cslib.Probability.PMF.marginal_mul_conditionalSnd]
      rw [hmul]
      exact Finset.le_sup' (fun b : Y ↦ (J (x, b)).toReal) hb0
  · have hx0 : (J.map Prod.fst) x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hx
    have hjb0 : ∀ b : Y, (J (x, b)).toReal = 0 := fun b ↦ by
      have hle : J (x, b) ≤ (J.map Prod.fst) x := Cslib.Probability.PMF.apply_le_map_fst J x b
      rw [hx0] at hle
      rw [le_antisymm hle bot_le, ENNReal.toReal_zero]
    rw [hx0, ENNReal.toReal_zero, zero_mul]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro b _
      rw [hjb0 b]
    · obtain ⟨b0⟩ := ‹Nonempty Y›
      have := Finset.le_sup' (fun b : Y ↦ (J (x, b)).toReal) (Finset.mem_univ b0)
      rwa [hjb0 b0] at this

/-- Lower bounds on `avgMinEntropy J` correspond exactly to upper bounds on `avgMaxProb J`. -/
theorem le_avgMinEntropy_iff {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (J : PMF (X × Y)) (k : ℝ) :
    k ≤ avgMinEntropy J ↔ avgMaxProb J ≤ (2 : ℝ) ^ (-k) := by
  unfold avgMinEntropy
  rw [le_neg, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (avgMaxProb_bounds J).1]

/-- Average min-entropy is at least `k` if and only if every predictor `f : X → Y` has
prediction probability at most `2 ^ (-k)`. Moreover, some optimal predictor attains
`avgMaxProb J`. -/
theorem le_avgMinEntropy_iff_predictProb_le {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (J : PMF (X × Y)) (k : ℝ) :
    (k ≤ avgMinEntropy J ↔ ∀ f : X → Y, predictProb J f ≤ (2 : ℝ) ^ (-k)) ∧
    (∃ fStar : X → Y, predictProb J fStar = avgMaxProb J) := by
  classical
  have hex : ∃ fStar : X → Y, predictProb J fStar = avgMaxProb J := by
    have hpt : ∀ x : X, ∃ b : Y, (J (x, b)).toReal =
        Finset.univ.sup' Finset.univ_nonempty (fun b : Y ↦ (J (x, b)).toReal) := fun x ↦ by
      rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun b : Y ↦ (J (x, b)).toReal) with ⟨b, _, hb⟩
      exact ⟨b, hb.symm⟩
    refine ⟨fun x ↦ Classical.choose (hpt x), ?_⟩
    unfold predictProb avgMaxProb
    exact Finset.sum_congr rfl fun x _ ↦ Classical.choose_spec (hpt x)
  refine ⟨?_, hex⟩
  rw [le_avgMinEntropy_iff]
  constructor
  · intro hle f
    have hf : predictProb J f ≤ avgMaxProb J := by
      unfold predictProb avgMaxProb
      exact Finset.sum_le_sum fun x _ ↦
        Finset.le_sup' (fun b : Y ↦ (J (x, b)).toReal) (Finset.mem_univ (f x))
    exact le_trans hf hle
  · intro hall
    rcases hex with ⟨fStar, hfStar⟩
    rw [← hfStar]
    exact hall fStar

/-- Pseudo-average min-entropy at least `log₂(1 / (1 - δ))` with distinguishing error `ε`
against the agreement testers `1[F i x = b]` implies every `F i` predicts `B` from `X` with
probability at most `1 - (δ - ε)`. -/
theorem predictProb_le_of_hasPseudoAvgMinEntropy {X Y ι : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (F : ι → X → Y) (J : PMF (X × Y)) (δ ε : ℝ)
    (hδ1 : δ < 1)
    (hPAME : HasPseudoAvgMinEntropy (fun i xb ↦ if F i xb.1 = xb.2 then (1 : ℝ) else 0) J
      (Real.logb 2 (1 / (1 - δ))) ε) :
    ∀ i : ι, predictProb J (F i) ≤ 1 - (δ - ε) := by
  rcases hPAME with ⟨C, _, hEnt, hInd⟩
  intro i
  have h1mδ : 0 < 1 - δ := by linarith
  have hpred_eq : ∀ P : PMF (X × Y),
      expectReal P (fun xb ↦ if F i xb.1 = xb.2 then (1 : ℝ) else 0) = predictProb P (F i) := by
    intro P
    unfold expectReal predictProb
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (F i x)]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hdiff := (abs_le.mp (hInd i)).2
  rw [hpred_eq J, hpred_eq C] at hdiff
  have hC_le := (le_avgMinEntropy_iff_predictProb_le C (Real.logb 2 (1 / (1 - δ)))).1.mp hEnt (F i)
  have hrpow : (2 : ℝ) ^ (-Real.logb 2 (1 / (1 - δ))) = 1 - δ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) (by positivity),
      one_div, inv_inv]
  rw [hrpow] at hC_le
  linarith

end CslibFrontier.Probability
