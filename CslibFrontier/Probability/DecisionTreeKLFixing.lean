/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.BinaryKL
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.ProductConditioning
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Coin Problem, Product Conditioning, and KL-Fixing Lemmas

This module proves three KL-divergence and conditioning lemmas for Boolean functions and
adaptive decision trees over binary symmetric channel noise and uniform product spaces:

1. `coinProblem_kl_lower_bound`: KL-divergence sample complexity lower bound for distinguishing
   `BSC_{1/2}` from `BSC_{1/2 - γ}` (`q ≥ log(1/δ) / (60 * γ^2)`).
2. `subset_marginal_agreement_le`: Raz–Holenstein product conditioning applied to a uniform
   subset `M ⊆ {0,1}^k`, bounding the average coordinatewise agreement with any fixed string `y`.
3. `kl_fixing_partialAssign`: deterministic greedy KL-fixing lemma constructing a partial
   assignment `ρ` fixing at most `q * (D / τ)` coordinates such that for every depth-`q` decision
   tree `T_i`, its conditional acceptance probability under `E | ρ` differs from its unconditional
   marginal `μ_ρ` by at most `√(τ / 2)`.
-/

public section

namespace CslibFrontier.Probability

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped unitInterval Cslib.Probability.PMF

private lemma bscNoise_apply_pos {n : ℕ} {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (x : BitString n) : 0 < ((Cslib.BitString.bscNoise (ι := Fin n) p) x).toReal := by
  rw [Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_pos fun i _ => ?_
  rw [Cslib.Probability.PMF.coin_apply_toReal]
  cases x i
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_pos]; exact hp1
  · simp only [↓reduceIte]; exact hp0

private lemma bscNoise_mem_support {n : ℕ} {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (x : BitString n) : x ∈ (Cslib.BitString.bscNoise (ι := Fin n) p).support := by
  rw [PMF.mem_support_iff]
  intro h0
  have hpos := bscNoise_apply_pos hp0 hp1 x
  rw [h0, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **KL-divergence coin-problem lower bound**: any Boolean function `T : BitString q → Bool`
accepting `BSC_{1/2}^q` with probability at least `1/3` and `BSC_{1/2 - γ}^q` (`0 < γ ≤ 3/8`)
with probability at most `11 * δ` (`0 < δ ≤ 1/1000`) must satisfy
`Real.log (1 / δ) / (60 * γ ^ 2) ≤ q`. -/
theorem coinProblem_kl_lower_bound {q : ℕ} (T : BitString q → Bool) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 3 / 8) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 1000)
    (hhalf : (1 / 3 : ℝ) ≤
      ((Cslib.BitString.bscNoise (ι := Fin q) ⟨1 / 2, by norm_num⟩).toOuterMeasure
        {x | T x = true}).toReal)
    (hbias : ((Cslib.BitString.bscNoise (ι := Fin q)
        ⟨1 / 2 - γ, by linarith, by linarith⟩).toOuterMeasure {x | T x = true}).toReal ≤
        11 * δ) :
    Real.log (1 / δ) / (60 * γ ^ 2) ≤ q := by
  let p0I : I := ⟨1 / 2, by norm_num⟩
  let p1I : I := ⟨1 / 2 - γ, by linarith, by linarith⟩
  let μ0 : PMF (BitString q) := Cslib.BitString.bscNoise (ι := Fin q) p0I
  let μ1 : PMF (BitString q) := Cslib.BitString.bscNoise (ι := Fin q) p1I
  have hp1_pos : (0 : ℝ) < (p1I : ℝ) := by dsimp [p1I]; linarith
  have hp1_lt1 : (p1I : ℝ) < 1 := by dsimp [p1I]; linarith
  have hp0_pos : (0 : ℝ) < (p0I : ℝ) := by dsimp [p0I]; norm_num
  have hp0_lt1 : (p0I : ℝ) < 1 := by dsimp [p0I]; norm_num
  have h11δ_lt : 11 * δ < 1 := by linarith
  have hex_true : ∃ x : BitString q, T x = true := by
    by_contra hnone
    push Not at hnone
    have hzero : ((μ0.toOuterMeasure {x | T x = true}).toReal) = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      exact Finset.sum_eq_zero fun x _ => by simp [hnone x]
    linarith
  have hmap1_supp : (μ1.map T).support = Set.univ := by
    ext b
    simp only [Set.mem_univ, iff_true, PMF.support_map, Set.mem_image]
    cases b
    · by_contra hno
      have hall : ∀ x, T x = true := fun x => by
        cases htx : T x
        · exact absurd ⟨x, bscNoise_mem_support hp1_pos hp1_lt1 x, htx⟩ hno
        · rfl
      have h1 : (μ1.toOuterMeasure {x | T x = true}).toReal = 1 := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        calc _ = ∑ x : BitString q, (μ1 x).toReal :=
              Finset.sum_congr rfl fun x _ => by simp [hall x]
          _ = 1 := Cslib.Probability.PMF.sum_toReal _
      linarith
    · obtain ⟨x, hx⟩ := hex_true
      exact ⟨x, bscNoise_mem_support hp1_pos hp1_lt1 x, hx⟩
  have hsupp_map : (μ0.map T).support ⊆ (μ1.map T).support := by
    rw [hmap1_supp]; exact Set.subset_univ _
  have hsupp_base : μ0.support ⊆ μ1.support := fun x _ =>
    bscNoise_mem_support hp1_pos hp1_lt1 x
  have hdp_enn := Cslib.Probability.PMF.klDiv_toMeasure_map_le μ0 μ1 T
  have hdp : (InformationTheory.klDiv (μ0.map T).toMeasure (μ1.map T).toMeasure).toReal ≤
      (InformationTheory.klDiv μ0.toMeasure μ1.toMeasure).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr hsupp_base) hdp_enn
  let α₀ : ℝ := ((μ0.map T) true).toReal
  let α₁ : ℝ := ((μ1.map T) true).toReal
  have hα₀_eq : α₀ = (μ0.toOuterMeasure {x | T x = true}).toReal := by
    dsimp [α₀]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, PMF.map_apply,
      tsum_fintype, ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : T x = true
    · simp [hx]
    · simp [hx]
  have hα₁_eq : α₁ = (μ1.toOuterMeasure {x | T x = true}).toReal := by
    dsimp [α₁]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, PMF.map_apply,
      tsum_fintype, ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : T x = true
    · simp [hx]
    · simp [hx]
  have hα₀_ge : 1 / 3 ≤ α₀ := by rw [hα₀_eq]; exact hhalf
  have hα₀_le : α₀ ≤ 1 := by
    rw [hα₀_eq]; exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one μ0 _
  have hα₁_pos : 0 < α₁ := by
    obtain ⟨x, hx⟩ := hex_true
    rw [hα₁_eq, Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff]
    exact ⟨x, hx, bscNoise_mem_support hp1_pos hp1_lt1 x⟩
  have hα₁_le : α₁ ≤ 11 * δ := by rw [hα₁_eq]; exact hbias
  have hα₁_lt1 : α₁ < 1 := hα₁_le.trans_lt h11δ_lt
  have hfalse0 : ((μ0.map T) false).toReal = 1 - α₀ := by
    have hsum : ((μ0.map T) true).toReal + ((μ0.map T) false).toReal = 1 := by
      simpa [Fintype.sum_bool] using Cslib.Probability.PMF.sum_toReal (μ0.map T)
    linarith
  have hfalse1 : ((μ1.map T) false).toReal = 1 - α₁ := by
    have hsum : ((μ1.map T) true).toReal + ((μ1.map T) false).toReal = 1 := by
      simpa [Fintype.sum_bool] using Cslib.Probability.PMF.sum_toReal (μ1.map T)
    linarith
  have hlhs_eq : (InformationTheory.klDiv (μ0.map T).toMeasure (μ1.map T).toMeasure).toReal =
      binaryKL α₀ α₁ := by
    rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp_map, Fintype.sum_bool,
      binaryKL_eq_mul_log hα₁_pos hα₁_lt1, hfalse0, hfalse1, add_comm]
  have hrhs_eq : (InformationTheory.klDiv μ0.toMeasure μ1.toMeasure).toReal =
      (q : ℝ) * binaryKL (1 / 2 : ℝ) (1 / 2 - γ) := by
    rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp_base]
    have hterm (x : BitString q) :
        (μ0 x).toReal * Real.log ((μ0 x).toReal / (μ1 x).toReal) =
          (μ0 x).toReal * ∑ i : Fin q,
            Real.log (((PMF.coin p0I) (x i)).toReal / ((PMF.coin p1I) (x i)).toReal) := by
      congr 1
      have hp0_ne : ∀ i : Fin q, ((PMF.coin p0I) (x i)).toReal ≠ 0 := fun i => by
        rw [Cslib.Probability.PMF.coin_apply_toReal]
        dsimp [p0I]; cases x i <;> norm_num
      have hp1_ne : ∀ i : Fin q, ((PMF.coin p1I) (x i)).toReal ≠ 0 := fun i => by
        rw [Cslib.Probability.PMF.coin_apply_toReal]
        dsimp [p1I]; cases x i <;> simp <;> linarith
      have hdiv_ne : ∀ i : Fin q,
          ((PMF.coin p0I) (x i)).toReal / ((PMF.coin p1I) (x i)).toReal ≠ 0 := fun i =>
        div_ne_zero (hp0_ne i) (hp1_ne i)
      dsimp [μ0, μ1]
      rw [Cslib.BitString.bscNoise_eq_pi, Cslib.BitString.bscNoise_eq_pi,
        Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_div_distrib,
        Real.log_prod fun i _ => hdiv_ne i]
    rw [Finset.sum_congr rfl fun x _ => hterm x]
    dsimp [μ0]
    rw [Cslib.BitString.bscNoise_eq_pi,
      Cslib.Probability.PMF.sum_pi_mul_sum (fun _ : Fin q => PMF.coin p0I)
        (fun _ b => Real.log (((PMF.coin p0I) b).toReal / ((PMF.coin p1I) b).toReal))]
    have hsingle : (∑ b : Bool, ((PMF.coin p0I) b).toReal *
        Real.log (((PMF.coin p0I) b).toReal / ((PMF.coin p1I) b).toReal)) =
        binaryKL (1 / 2 : ℝ) (1 / 2 - γ) := by
      rw [Fintype.sum_bool, binaryKL_eq_mul_log hp1_pos hp1_lt1]
      simp only [Cslib.Probability.PMF.coin_apply_toReal, Bool.false_eq_true, ↓reduceIte, p0I, p1I]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsingle]
  have hkl_coin : binaryKL (1 / 2 : ℝ) (1 / 2 - γ) ≤ 5 * γ ^ 2 := by
    rw [binaryKL_eq_mul_log hp1_pos hp1_lt1]
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    have h12g : (1 - (1 / 2 - γ)) = 1 / 2 + γ := by ring
    rw [h12, h12g]
    have hcomb : (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 / 2 - γ)) +
        (1 / 2 : ℝ) * Real.log ((1 / 2 : ℝ) / (1 / 2 + γ)) =
        (1 / 2 : ℝ) * Real.log ((1 / 4 : ℝ) / (1 / 4 - γ ^ 2)) := by
      rw [← mul_add, ← Real.log_mul (div_pos (by norm_num) (by linarith)).ne'
        (div_pos (by norm_num) (by linarith)).ne', div_mul_div_comm]
      congr 2; ring
    rw [hcomb]
    have hden : (7 / 64 : ℝ) ≤ 1 / 4 - γ ^ 2 := by
      have : γ ^ 2 ≤ (3 / 8) ^ 2 := sq_le_sq' (by linarith) hγ1
      linarith
    have hlog_le : Real.log ((1 / 4 : ℝ) / (1 / 4 - γ ^ 2)) ≤
        (1 / 4 : ℝ) / (1 / 4 - γ ^ 2) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by linarith))
    have hfrac : (1 / 4 : ℝ) / (1 / 4 - γ ^ 2) - 1 ≤ 64 / 7 * γ ^ 2 := by
      have hpos : 0 < 1 / 4 - γ ^ 2 := by linarith
      rw [div_sub_one hpos.ne', sub_sub_cancel]
      calc γ ^ 2 / (1 / 4 - γ ^ 2)
          ≤ γ ^ 2 / (7 / 64 : ℝ) := by gcongr
        _ = 64 / 7 * γ ^ 2 := by ring
    nlinarith
  have hent_lb : -Real.log 2 ≤
      (if α₀ = 1 then 0 else α₀ * Real.log α₀ + (1 - α₀) * Real.log (1 - α₀)) := by
    split_ifs with h1
    · linarith [Real.log_pos one_lt_two]
    · have hnn : 0 ≤ binaryKL α₀ (1 / 2 : ℝ) :=
        binaryKL_nonneg ⟨by linarith, hα₀_le⟩ ⟨by norm_num, by norm_num⟩
      rw [binaryKL_eq_mul_log (by norm_num) (by norm_num)] at hnn
      have hα₀_pos : 0 < α₀ := by linarith
      have h1α₀_pos : 0 < 1 - α₀ := sub_pos.mpr (lt_of_le_of_ne hα₀_le h1)
      have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
      rw [h12, Real.log_div hα₀_pos.ne' (by norm_num),
        Real.log_div h1α₀_pos.ne' (by norm_num), one_div, Real.log_inv] at hnn
      nlinarith
  have hkl_lb : (1 / 12 : ℝ) * Real.log (1 / δ) ≤ binaryKL α₀ α₁ := by
    rw [binaryKL_eq_mul_log hα₁_pos hα₁_lt1]
    have hterm2 : 0 ≤ (1 - α₀) * -Real.log (1 - α₁) := by
      refine mul_nonneg (sub_nonneg.mpr hα₀_le) ?_
      rw [neg_nonneg]
      exact Real.log_nonpos (sub_pos.mpr hα₁_lt1).le (by linarith)
    have hlogα₁ : α₀ * Real.log (α₀ / α₁) =
        α₀ * Real.log α₀ - α₀ * Real.log α₁ := by
      rw [Real.log_div (by linarith) hα₁_pos.ne']; ring
    have hlog1α₁ : (1 - α₀) * Real.log ((1 - α₀) / (1 - α₁)) =
        (1 - α₀) * Real.log (1 - α₀) - (1 - α₀) * Real.log (1 - α₁) := by
      by_cases h1 : α₀ = 1
      · simp [h1]
      · rw [Real.log_div (sub_pos.mpr (lt_of_le_of_ne hα₀_le h1)).ne'
          (sub_pos.mpr hα₁_lt1).ne']
        ring
    have hneg_α₁ : (1 / 3 : ℝ) * (Real.log (1 / δ) - Real.log 11) ≤ -(α₀ * Real.log α₁) := by
      have h11_pos : 0 < 11 * δ := by positivity
      have hlog_le : Real.log α₁ ≤ Real.log (11 * δ) := Real.log_le_log hα₁_pos hα₁_le
      have hneg_nonneg : 0 ≤ -Real.log (11 * δ) :=
        neg_nonneg.mpr (Real.log_nonpos h11_pos.le h11δ_lt.le)
      have hdiv : Real.log (1 / δ) - Real.log 11 = -Real.log (11 * δ) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hδ0.ne']; ring
      rw [hdiv]
      calc (1 / 3 : ℝ) * -Real.log (11 * δ) ≤ α₀ * -Real.log (11 * δ) := by gcongr
        _ ≤ α₀ * -Real.log α₁ := by gcongr
        _ = -(α₀ * Real.log α₁) := by ring
    have hdelta_gap : Real.log 2 + (1 / 3 : ℝ) * Real.log 11 ≤ (1 / 4 : ℝ) * Real.log (1 / δ) := by
      have hnum : (16 : ℝ) ^ 3 * 11 ^ 4 ≤ (1 / δ) ^ 3 := by
        have hinv : (1000 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
        calc (16 : ℝ) ^ 3 * 11 ^ 4 ≤ 1000 ^ 3 := by norm_num
          _ ≤ (1 / δ) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
      have hlog := Real.log_le_log (by positivity) hnum
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at hlog
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      rw [h16] at hlog
      push_cast at hlog
      linarith
    have hent_split : -Real.log 2 ≤ α₀ * Real.log α₀ + (1 - α₀) * Real.log (1 - α₀) := by
      by_cases h1 : α₀ = 1
      · simp only [h1, Real.log_one, mul_zero, sub_self, zero_mul, add_zero]
        linarith [Real.log_pos one_lt_two]
      · simpa [h1] using hent_lb
    rw [hlogα₁, hlog1α₁]
    linarith
  have hmain : (1 / 12 : ℝ) * Real.log (1 / δ) ≤ (q : ℝ) * (5 * γ ^ 2) := by
    calc (1 / 12 : ℝ) * Real.log (1 / δ) ≤ binaryKL α₀ α₁ := hkl_lb
      _ = (InformationTheory.klDiv (μ0.map T).toMeasure (μ1.map T).toMeasure).toReal :=
          hlhs_eq.symm
      _ ≤ (InformationTheory.klDiv μ0.toMeasure μ1.toMeasure).toReal := hdp
      _ = (q : ℝ) * binaryKL (1 / 2 : ℝ) (1 / 2 - γ) := hrhs_eq
      _ ≤ (q : ℝ) * (5 * γ ^ 2) := mul_le_mul_of_nonneg_left hkl_coin (Nat.cast_nonneg q)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **Raz–Holenstein subset marginal agreement bound**:
for any nonempty set `M : Finset (BitString k)` (`k > 0`) and any fixed `y : BitString k`,
the expected fraction of coordinates `i : Fin k` on which a uniform `m ∈ M` agrees with `y` is
at most `1 / 2 + √((k * Real.log 2 - Real.log M.card) / (2 * k))`. -/
theorem subset_marginal_agreement_le {k : ℕ} (hk : 0 < k) (M : Finset (BitString k))
    (hM : M.Nonempty) (y : BitString k) :
    ((1 : ℝ) / k) * ∑ i : Fin k, ((M.filter fun m => m i = y i).card : ℝ) / M.card ≤
      1 / 2 + Real.sqrt ((k * Real.log 2 - Real.log M.card) / (2 * k)) := by
  let u : ∀ _ : Fin k, PMF Bool := fun _ => PMF.coin ⟨1 / 2, by norm_num⟩
  have hpi_val : ∀ m : BitString k, (Cslib.Probability.PMF.pi u m).toReal = (1 / 2 : ℝ) ^ k := by
    intro m
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    calc ∏ i : Fin k, (u i (m i)).toReal
        = ∏ _i : Fin k, (1 / 2 : ℝ) := Finset.prod_congr rfl fun i _ => by
          dsimp [u]; rw [Cslib.Probability.PMF.coin_apply_toReal]; cases m i <;> norm_num
      _ = (1 / 2 : ℝ) ^ k := by simp
  have hpi_supp : ∀ m : BitString k, m ∈ (Cslib.Probability.PMF.pi u).support := by
    intro m
    rw [PMF.mem_support_iff]
    intro h0
    have h := hpi_val m
    rw [h0, ENNReal.toReal_zero] at h
    linarith [h, show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]
  obtain ⟨m₀, hm₀⟩ := hM
  have hW : ∃ m ∈ (M : Set (BitString k)), m ∈ (Cslib.Probability.PMF.pi u).support :=
    ⟨m₀, hm₀, hpi_supp m₀⟩
  have hprobW : ((Cslib.Probability.PMF.pi u).toOuterMeasure (M : Set (BitString k))).toReal =
      (M.card : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    trans ∑ m : BitString k, if m ∈ M then (1 / 2 : ℝ) ^ k else 0
    · refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m ∈ M
      · have hm' : m ∈ (M : Set (BitString k)) := hm
        simp only [hm', hm, ↓reduceIte, hpi_val]
      · have hm' : m ∉ (M : Set (BitString k)) := hm
        simp only [hm', hm, ↓reduceIte]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
  have hM_pos : (0 : ℝ) < M.card := Nat.cast_pos.mpr (Finset.card_pos.2 ⟨m₀, hm₀⟩)
  have hlogW : Real.log (1 / ((Cslib.Probability.PMF.pi u).toOuterMeasure
      (M : Set (BitString k))).toReal) = k * Real.log 2 - Real.log M.card := by
    rw [hprobW, one_div, Real.log_inv, Real.log_mul hM_pos.ne' (by positivity), Real.log_pow,
      one_div, Real.log_inv]
    ring
  have hdist_eq (i : Fin k) :
      dist (((Cslib.Probability.PMF.pi u).filter (M : Set (BitString k)) hW).map fun m => m i)
        (u i) = |((M.filter fun m => m i = y i).card : ℝ) / M.card - 1 / 2| := by
    let Q := ((Cslib.Probability.PMF.pi u).filter (M : Set (BitString k)) hW).map fun m => m i
    have hQ_apply (b : Bool) : (Q b).toReal = ((M.filter fun m => m i = b).card : ℝ) / M.card := by
      dsimp [Q]
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun m _ => by
        split_ifs
        · exact PMF.apply_ne_top _ m
        · exact ENNReal.zero_ne_top]
      trans ∑ m : BitString k, if m ∈ M ∧ m i = b then (1 / (M.card : ℝ)) else 0
      · refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hb : b = m i
        · simp only [hb, ↓reduceIte]
          by_cases hm : m ∈ M
          · have hmM : m ∈ (M : Set (BitString k)) := hm
            rw [Cslib.Probability.PMF.filter_apply_toReal]
            simp only [hmM, hm, and_self, ↓reduceIte]
            rw [hpi_val, hprobW]
            have hp2 : (1 / 2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp
          · have hmM : m ∉ (M : Set (BitString k)) := hm
            rw [Cslib.Probability.PMF.filter_apply_toReal]
            simp only [hmM, hm, false_and, ↓reduceIte]
        · simp only [hb, ↓reduceIte, ENNReal.toReal_zero]
          have hmb : ¬(m ∈ M ∧ m i = b) := fun h => hb h.2.symm
          simp only [hmb, ↓reduceIte]
      · rw [← Finset.sum_filter]
        have hpart : (univ.filter fun m : BitString k => m ∈ M ∧ m i = b) =
            M.filter fun m => m i = b := by ext m; simp
        rw [hpart, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        ring
    have hQ_sum : (Q (y i)).toReal + (Q (!(y i))).toReal = 1 := by
      have hs := Cslib.Probability.PMF.sum_toReal Q
      rw [Fintype.sum_bool] at hs
      cases y i <;> simp only [Bool.not_true, Bool.not_false] at hs ⊢ <;> linarith
    have hu_val : ∀ b : Bool, (u i b).toReal = 1 / 2 := fun b => by
      dsimp [u]; rw [Cslib.Probability.PMF.coin_apply_toReal]; cases b <;> norm_num
    rw [Cslib.Probability.PMF.dist_eq, show (∑ b : Bool, |(Q b).toReal - (u i b).toReal|) =
        |(Q (y i)).toReal - (u i (y i)).toReal| +
        |(Q (!(y i))).toReal - (u i (!(y i))).toReal| by
      rw [Fintype.sum_bool]
      cases y i <;> simp only [Bool.not_true, Bool.not_false]; ring]
    rw [hu_val, hu_val]
    have hneg : (Q (!(y i))).toReal - 1 / 2 = -((Q (y i)).toReal - 1 / 2) := by linarith
    rw [hneg, abs_neg, hQ_apply (y i)]
    ring
  have hraz := Cslib.Probability.PMF.sq_sum_dist_map_filter_pi_le u (M : Set (BitString k)) hW univ
  rw [Finset.card_univ, Fintype.card_fin, hlogW] at hraz
  have hsum_le : ∑ i : Fin k, ((M.filter fun m => m i = y i).card : ℝ) / M.card -
        (k : ℝ) * (1 / 2) ≤
      ∑ i : Fin k, dist (((Cslib.Probability.PMF.pi u).filter (M : Set (BitString k)) hW).map
        fun m => m i) (u i) := by
    calc _ = ∑ i : Fin k, (((M.filter fun m => m i = y i).card : ℝ) / M.card - 1 / 2) := by
          rw [Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin k, |((M.filter fun m => m i = y i).card : ℝ) / M.card - 1 / 2| :=
          Finset.sum_le_sum fun i _ => le_abs_self _
      _ = _ := Finset.sum_congr rfl fun i _ => (hdist_eq i).symm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsqrt : (∑ i : Fin k, dist (((Cslib.Probability.PMF.pi u).filter
      (M : Set (BitString k)) hW).map fun m => m i) (u i)) / k ≤
      Real.sqrt ((k * Real.log 2 - Real.log M.card) / (2 * k)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (∑ i : Fin k, dist (((Cslib.Probability.PMF.pi u).filter (M : Set (BitString k)) hW).map
            fun m => m i) (u i)) ^ 2 * (2 * (k : ℝ))
        ≤ ((k : ℝ) * (k * Real.log 2 - Real.log M.card) / 2) * (2 * k) := by
          gcongr
      _ = (k * Real.log 2 - Real.log M.card) * (k : ℝ) ^ 2 := by ring
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hdiv_le : (∑ i : Fin k, ((M.filter fun m => m i = y i).card : ℝ) / M.card) / k - 1 / 2 ≤
      (∑ i : Fin k, dist (((Cslib.Probability.PMF.pi u).filter (M : Set (BitString k)) hW).map
        fun m => m i) (u i)) / k := by
    have h1 := div_le_div_of_nonneg_right hsum_le hk_pos.le
    rwa [sub_div, mul_comm (k : ℝ) (1 / 2 : ℝ), mul_div_cancel_right₀ _ hk_ne] at h1
  rw [one_div_mul_eq_div]
  linarith

/-- Conditional probability of an event `A` under `Cslib.BitString.bscNoise (ι := Fin n) p`
conditioned on agreeing with `ρ`. -/
noncomputable def assignCondProb {n : ℕ} (p : I) (ρ : PartialAssignment (Fin n))
    (A : Set (BitString n)) : ℝ :=
  ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ.Agrees x ∧ x ∈ A}).toReal /
    ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ.Agrees x}).toReal

theorem assignCondProb_def {n : ℕ} (p : I) (ρ : PartialAssignment (Fin n))
    (A : Set (BitString n)) :
    assignCondProb p ρ A =
      ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
          {x | ρ.Agrees x ∧ x ∈ A}).toReal /
        ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ.Agrees x}).toReal := by
  rw [assignCondProb]

/-- Conditional probability of `A` under `Cslib.BitString.bscNoise (ι := Fin n) p`
conditioned on `ρ.Agrees x ∧ x ∈ E`. -/
noncomputable def eventCondProb {n : ℕ} (p : I) (ρ : PartialAssignment (Fin n))
    (E A : Set (BitString n)) : ℝ :=
  ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
      {x | ρ.Agrees x ∧ x ∈ E ∧ x ∈ A}).toReal /
    ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ.Agrees x ∧ x ∈ E}).toReal

theorem eventCondProb_def {n : ℕ} (p : I) (ρ : PartialAssignment (Fin n))
    (E A : Set (BitString n)) :
    eventCondProb p ρ E A =
      ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
          {x | ρ.Agrees x ∧ x ∈ E ∧ x ∈ A}).toReal /
        ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
          {x | ρ.Agrees x ∧ x ∈ E}).toReal := by
  rw [eventCondProb]

private lemma agrees_num_pos {n : ℕ} {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ρ : PartialAssignment (Fin n)) :
    0 < ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ.Agrees x}).toReal := by
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff]
  exact ⟨ρ.fill fun _ => false, PartialAssignment.agrees_fill ρ _,
    bscNoise_mem_support hp0 hp1 _⟩

private lemma assignCondProb_nonneg {n : ℕ} (p : I) (ρ : PartialAssignment (Fin n))
    (A : Set (BitString n)) : 0 ≤ assignCondProb p ρ A :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma assignCondProb_le_one {n : ℕ} {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (ρ : PartialAssignment (Fin n)) (A : Set (BitString n)) :
    assignCondProb p ρ A ≤ 1 := by
  rw [assignCondProb, div_le_one (agrees_num_pos hp0 hp1 ρ)]
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun x hx => hx.1)

private lemma leafAssign_eq_iff {n : ℕ} (t : DecisionTree (Fin n) Bool)
    (ρ : PartialAssignment (Fin n)) {x₀ x : BitString n} (hx₀ : ρ.Agrees x₀) :
    ρ.Agrees x ∧ ρ.assign (t.queries x) x = ρ.assign (t.queries x₀) x₀ ↔
      (ρ.assign (t.queries x₀) x₀).Agrees x := by
  let ρ' := ρ.assign (t.queries x₀) x₀
  constructor
  · rintro ⟨hx, heq⟩ i b hi
    have hi' : (ρ.assign (t.queries x) x) i = some b := heq ▸ hi
    by_cases him : i ∈ t.queries x
    · simp only [PartialAssignment.assign_of_mem him, Option.some.injEq] at hi'
      exact hi'
    · simp only [PartialAssignment.assign_of_notMem him] at hi'
      exact hx i b hi'
  · intro hx'
    have hq_eq : ∀ i ∈ t.queries x₀, x i = x₀ i := fun i hi =>
      hx' i (x₀ i) (PartialAssignment.assign_of_mem hi x₀)
    have hqueries : t.queries x = t.queries x₀ :=
      DecisionTree.queries_eq_of_forall_mem_queries t hq_eq
    refine ⟨fun i b hi => ?_, funext fun i => ?_⟩
    · apply hx' i b
      by_cases him : i ∈ t.queries x₀
      · have hx₀_b : x₀ i = b := hx₀ i b hi
        rw [PartialAssignment.assign_of_mem him, hx₀_b]
      · rwa [PartialAssignment.assign_of_notMem him]
    · by_cases him : i ∈ t.queries x₀
      · have him' : i ∈ t.queries x := hqueries ▸ him
        rw [PartialAssignment.assign_of_mem him', PartialAssignment.assign_of_mem him,
          hq_eq i him]
      · have him' : i ∉ t.queries x := hqueries ▸ him
        rw [PartialAssignment.assign_of_notMem him', PartialAssignment.assign_of_notMem him]

private lemma kl_fixing_step {n q : ℕ} {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (E : Set (BitString n)) (t : DecisionTree (Fin n) Bool) (ht : t.depth ≤ q)
    {τ : ℝ} (hτ : 0 < τ) (ρ : PartialAssignment (Fin n)) (hρE : 0 < assignCondProb p ρ E)
    (hkl_gt : τ < binaryKL (eventCondProb p ρ E {x | t.eval x = true})
      (assignCondProb p ρ {x | t.eval x = true})) :
    ∃ ρ' : PartialAssignment (Fin n),
      ρ'.Extends ρ ∧ ρ'.free.card < ρ.free.card ∧
        (ρ'.freeᶜ).card ≤ (ρ.freeᶜ).card + q ∧
        0 < assignCondProb p ρ' E ∧
        τ ≤ Real.log (assignCondProb p ρ' E / assignCondProb p ρ E) := by
  have hden_pos :
      0 < ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ.Agrees x}).toReal :=
    agrees_num_pos hp0 hp1 ρ
  have hE_num_pos :
      0 < ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
        {x | ρ.Agrees x ∧ x ∈ E}).toReal := by
    rw [assignCondProb] at hρE
    exact pos_of_mul_pos_left hρE (inv_nonneg.mpr hden_pos.le)
  obtain ⟨xE, hxE_mem, hxE_supp⟩ :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).1 hE_num_pos
  have hρ_ev : ∃ x ∈ {x : BitString n | ρ.Agrees x},
      x ∈ (Cslib.BitString.bscNoise (ι := Fin n) p).support :=
    ⟨xE, hxE_mem.1, hxE_supp⟩
  have hρE_ev : ∃ x ∈ {x : BitString n | ρ.Agrees x ∧ x ∈ E},
      x ∈ (Cslib.BitString.bscNoise (ι := Fin n) p).support :=
    ⟨xE, hxE_mem, hxE_supp⟩
  let μρ := (Cslib.BitString.bscNoise (ι := Fin n) p).filter {x | ρ.Agrees x} hρ_ev
  let Eρ := (Cslib.BitString.bscNoise (ι := Fin n) p).filter {x | ρ.Agrees x ∧ x ∈ E} hρE_ev
  let leafMap (x : BitString n) : PartialAssignment (Fin n) := ρ.assign (t.queries x) x
  let fOut (ρ' : PartialAssignment (Fin n)) : Bool := t.eval (ρ'.fill fun _ => false)
  have hfOut : ∀ x, ρ.Agrees x → t.eval x = fOut (leafMap x) := by
    intro x hx
    dsimp [fOut, leafMap]
    refine (DecisionTree.eval_eq_of_forall_mem_queries t fun i hi => ?_).symm
    simp [PartialAssignment.fill, PartialAssignment.assign_of_mem hi]
  have hmap_eval_E : Eρ.map t.eval = (Eρ.map leafMap).map fOut := by
    rw [PMF.map_comp]
    ext b
    simp only [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ {x | ρ.Agrees x ∧ x ∈ E}
    · rw [Function.comp_apply, hfOut x hx.1]
    · have hx0 : Eρ x = 0 := by
        dsimp [Eρ]
        rw [PMF.filter_apply]
        simp [hx]
      simp [hx0]
  have hmap_eval_μ : μρ.map t.eval = (μρ.map leafMap).map fOut := by
    rw [PMF.map_comp]
    ext b
    simp only [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ρ.Agrees x
    · rw [Function.comp_apply, hfOut x hx]
    · have hx0 : μρ x = 0 := by
        dsimp [μρ]
        rw [PMF.filter_apply]
        simp [hx]
      simp [hx0]
  have hE_supp_sub : (Eρ.map leafMap).support ⊆ (μρ.map leafMap).support := by
    intro ρ' hρ'
    rw [PMF.support_map] at hρ' ⊢
    obtain ⟨x, hx, rfl⟩ := hρ'
    rw [PMF.support_filter] at hx
    exact ⟨x, by rw [PMF.support_filter]; exact ⟨hx.1.1, hx.2⟩, rfl⟩
  have heval_supp_sub : (Eρ.map t.eval).support ⊆ (μρ.map t.eval).support := by
    intro b hb
    rw [PMF.support_map] at hb ⊢
    obtain ⟨x, hx, rfl⟩ := hb
    rw [PMF.support_filter] at hx
    exact ⟨x, by rw [PMF.support_filter]; exact ⟨hx.1.1, hx.2⟩, rfl⟩
  let : MeasurableSpace (PartialAssignment (Fin n)) := ⊤
  have : MeasurableSingletonClass (PartialAssignment (Fin n)) := ⟨fun _ => trivial⟩
  have hdp := Cslib.Probability.PMF.klDiv_toMeasure_map_le (Eρ.map leafMap) (μρ.map leafMap) fOut
  rw [← hmap_eval_E, ← hmap_eval_μ] at hdp
  have hdp_real : (InformationTheory.klDiv (Eρ.map t.eval).toMeasure
      (μρ.map t.eval).toMeasure).toReal ≤
      (InformationTheory.klDiv (Eρ.map leafMap).toMeasure (μρ.map leafMap).toMeasure).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr hE_supp_sub) hdp
  have hprob_μ_eval : ((μρ.map t.eval) true).toReal =
      assignCondProb p ρ {x | t.eval x = true} := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    rw [assignCondProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases htx : true = t.eval x
    · have htx' : t.eval x = true := htx.symm
      simp only [htx, ↓reduceIte]
      by_cases hax : ρ.Agrees x
      · simp [μρ, hax, htx', div_eq_mul_inv]
      · simp [μρ, hax, htx']
    · have htx' : ¬t.eval x = true := fun h => htx h.symm
      simp [htx']
  have hprob_E_eval : ((Eρ.map t.eval) true).toReal =
      eventCondProb p ρ E {x | t.eval x = true} := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    rw [eventCondProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases htx : true = t.eval x
    · have htx' : t.eval x = true := htx.symm
      simp only [htx, ↓reduceIte]
      by_cases hax : ρ.Agrees x ∧ x ∈ E
      · simp [Eρ, hax.1, hax.2, htx', div_eq_mul_inv]
      · have hax' : ¬(ρ.Agrees x ∧ x ∈ E ∧ t.eval x = true) := fun h => hax ⟨h.1, h.2.1⟩
        simp [Eρ, hax, hax']
    · have htx' : ¬t.eval x = true := fun h => htx h.symm
      simp [htx']
  have hkl_eval_eq : (InformationTheory.klDiv (Eρ.map t.eval).toMeasure
      (μρ.map t.eval).toMeasure).toReal =
      binaryKL (eventCondProb p ρ E {x | t.eval x = true})
        (assignCondProb p ρ {x | t.eval x = true}) := by
    rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure heval_supp_sub, Fintype.sum_bool]
    let q0 := ((Eρ.map t.eval) true).toReal
    let p0 := ((μρ.map t.eval) true).toReal
    have hq_sum : ((Eρ.map t.eval) false).toReal = 1 - q0 := by
      have hs := Cslib.Probability.PMF.sum_toReal (Eρ.map t.eval)
      rw [Fintype.sum_bool] at hs; linarith
    have hp_sum : ((μρ.map t.eval) false).toReal = 1 - p0 := by
      have hs := Cslib.Probability.PMF.sum_toReal (μρ.map t.eval)
      rw [Fintype.sum_bool] at hs; linarith
    rw [hq_sum, hp_sum]
    change q0 * Real.log (q0 / p0) + (1 - q0) * Real.log ((1 - q0) / (1 - p0)) =
      binaryKL (eventCondProb p ρ E {x | t.eval x = true})
        (assignCondProb p ρ {x | t.eval x = true})
    rw [← hprob_E_eval, ← hprob_μ_eval]
    change q0 * Real.log (q0 / p0) + (1 - q0) * Real.log ((1 - q0) / (1 - p0)) = binaryKL q0 p0
    rcases (show p0 ∈ Set.Icc (0 : ℝ) 1 from ⟨ENNReal.toReal_nonneg, by
      dsimp [p0]; rw [hprob_μ_eval]; exact assignCondProb_le_one hp0 hp1 ρ _⟩) with
      ⟨hp0_nn, hp0_le1⟩
    rcases hp0_nn.eq_or_lt with hp0_z | hp0_pos
    · have hq0_z : q0 = 0 := by
        by_contra hnz
        have hmt : (Eρ.map t.eval) true ≠ 0 := by
          intro h0; exact hnz (by simp [q0, h0])
        have hmem := heval_supp_sub ((PMF.mem_support_iff _ _).2 hmt)
        rw [PMF.mem_support_iff] at hmem
        have hp_t0 : ((μρ.map t.eval) true).toReal = 0 := hp0_z.symm
        rcases (ENNReal.toReal_eq_zero_iff _).mp hp_t0 with h0 | htop
        · exact hmem h0
        · exact (PMF.apply_ne_top _ _ htop).elim
      simp [← hp0_z, hq0_z]
    · rcases hp0_le1.eq_or_lt with hp0_o | hp0_lt1
      · have hq0_o : q0 = 1 := by
          by_contra hno
          have hmf : (Eρ.map t.eval) false ≠ 0 := by
            intro h0
            have : (1 - q0) = 0 := by rw [← hq_sum, h0]; simp
            exact hno (by linarith)
          have hmem := heval_supp_sub ((PMF.mem_support_iff _ _).2 hmf)
          rw [PMF.mem_support_iff] at hmem
          have hp_f0 : ((μρ.map t.eval) false).toReal = 0 := by rw [hp_sum, hp0_o, sub_self]
          rcases (ENNReal.toReal_eq_zero_iff _).mp hp_f0 with h0 | htop
          · exact hmem h0
          · exact (PMF.apply_ne_top _ _ htop).elim
        simp [hp0_o, hq0_o]
      · rw [binaryKL_eq_mul_log hp0_pos hp0_lt1, add_comm]
  rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hE_supp_sub] at hdp_real
  have hsum_gt : τ < ∑ ρ' : PartialAssignment (Fin n),
      ((Eρ.map leafMap) ρ').toReal *
        Real.log (((Eρ.map leafMap) ρ').toReal / ((μρ.map leafMap) ρ').toReal) := by
    linarith [hkl_eval_eq]
  have hsum_one : ∑ ρ' : PartialAssignment (Fin n), ((Eρ.map leafMap) ρ').toReal = 1 :=
    Cslib.Probability.PMF.sum_toReal _
  have hex_good : ∃ ρ' ∈ (Eρ.map leafMap).support,
      τ < Real.log (((Eρ.map leafMap) ρ').toReal / ((μρ.map leafMap) ρ').toReal) := by
    by_contra hnone
    push Not at hnone
    have hle : (∑ ρ' : PartialAssignment (Fin n), ((Eρ.map leafMap) ρ').toReal *
        Real.log (((Eρ.map leafMap) ρ').toReal / ((μρ.map leafMap) ρ').toReal)) ≤ τ := by
      calc _ ≤ ∑ ρ' : PartialAssignment (Fin n), ((Eρ.map leafMap) ρ').toReal * τ := by
            refine Finset.sum_le_sum fun ρ' _ => ?_
            by_cases hmem : ρ' ∈ (Eρ.map leafMap).support
            · exact mul_le_mul_of_nonneg_left (hnone ρ' hmem) ENNReal.toReal_nonneg
            · have hz : (Eρ.map leafMap) ρ' = 0 := by
                rwa [PMF.mem_support_iff, not_not] at hmem
              simp [hz]
        _ = τ := by rw [← Finset.sum_mul, hsum_one, one_mul]
    linarith
  obtain ⟨ρ', hρ'_supp, hρ'_log⟩ := hex_good
  have hρ'_supp' := hρ'_supp
  rw [PMF.support_map] at hρ'_supp'
  obtain ⟨x₀, hx₀_supp, hx₀_eq⟩ := hρ'_supp'
  rw [PMF.support_filter] at hx₀_supp
  have hx₀_agrees : ρ.Agrees x₀ := hx₀_supp.1.1
  have hρ'_def : ρ' = ρ.assign (t.queries x₀) x₀ := hx₀_eq.symm
  have hρ'_ext : ρ'.Extends ρ := by
    intro i b hi
    rw [hρ'_def]
    by_cases him : i ∈ t.queries x₀
    · rw [PartialAssignment.assign_of_mem him]
      exact congrArg some (hx₀_agrees i b hi)
    · rwa [PartialAssignment.assign_of_notMem him]
  have hEmap_val : ((Eρ.map leafMap) ρ').toReal =
      ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
        {x | ρ'.Agrees x ∧ x ∈ E}).toReal /
        ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
          {x | ρ.Agrees x ∧ x ∈ E}).toReal := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ρ.Agrees x ∧ x ∈ E
    · have hiff : ρ' = leafMap x ↔ ρ'.Agrees x := by
        rw [eq_comm, hρ'_def]
        exact ⟨fun h => (leafAssign_eq_iff t ρ hx₀_agrees).1 ⟨hx.1, h⟩,
          fun h => ((leafAssign_eq_iff t ρ hx₀_agrees).2 h).2⟩
      by_cases hxa : ρ'.Agrees x
      · have hl : ρ' = leafMap x := hiff.2 hxa
        simp [← hl, Eρ, hx.1, hx.2, hxa, div_eq_mul_inv]
      · have hl : ρ' ≠ leafMap x := fun h => hxa (hiff.1 h)
        have hna : ¬(ρ'.Agrees x ∧ x ∈ E) := fun h => hxa h.1
        simp [hl, hna]
    · have hx0 : Eρ x = 0 := by dsimp [Eρ]; rw [PMF.filter_apply]; simp [hx]
      have hna : ¬(ρ'.Agrees x ∧ x ∈ E) := fun h => hx ⟨hρ'_ext.agrees h.1, h.2⟩
      simp [hx0, hna]
  have hμmap_val : ((μρ.map leafMap) ρ').toReal =
      ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ'.Agrees x}).toReal /
        ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ.Agrees x}).toReal := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ρ.Agrees x
    · have hiff : ρ' = leafMap x ↔ ρ'.Agrees x := by
        rw [eq_comm, hρ'_def]
        exact ⟨fun h => (leafAssign_eq_iff t ρ hx₀_agrees).1 ⟨hx, h⟩,
          fun h => ((leafAssign_eq_iff t ρ hx₀_agrees).2 h).2⟩
      by_cases hxa : ρ'.Agrees x
      · have hl : ρ' = leafMap x := hiff.2 hxa
        simp [← hl, μρ, hx, hxa, div_eq_mul_inv]
      · have hl : ρ' ≠ leafMap x := fun h => hxa (hiff.1 h)
        simp [hl, hxa]
    · have hx0 : μρ x = 0 := by dsimp [μρ]; rw [PMF.filter_apply]; simp [hx]
      have hna : ¬ρ'.Agrees x := fun h => hx (hρ'_ext.agrees h)
      simp [hx0, hna]
  have hEmap_pos : 0 < ((Eρ.map leafMap) ρ').toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hρ'_supp) (PMF.apply_ne_top _ _)
  have hE'_num_pos :
      0 < ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
        {x | ρ'.Agrees x ∧ x ∈ E}).toReal := by
    rw [hEmap_val] at hEmap_pos
    exact pos_of_mul_pos_left hEmap_pos (inv_nonneg.mpr hE_num_pos.le)
  have hden'_pos :
      0 < ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ'.Agrees x}).toReal :=
    agrees_num_pos hp0 hp1 ρ'
  have hρ'E_pos : 0 < assignCondProb p ρ' E := div_pos hE'_num_pos hden'_pos
  have hratio_eq : ((Eρ.map leafMap) ρ').toReal / ((μρ.map leafMap) ρ').toReal =
      assignCondProb p ρ' E / assignCondProb p ρ E := by
    rw [hEmap_val, hμmap_val, assignCondProb, assignCondProb]
    have h1 : ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
        {x | ρ.Agrees x ∧ x ∈ E}).toReal ≠ 0 := hE_num_pos.ne'
    have h2 : ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
        {x | ρ.Agrees x}).toReal ≠ 0 := hden_pos.ne'
    have h3 : ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
        {x | ρ'.Agrees x}).toReal ≠ 0 := hden'_pos.ne'
    field_simp
  rw [hratio_eq] at hρ'_log
  have hcard_lt : ρ'.free.card < ρ.free.card := by
    have hle : ρ'.free.card ≤ ρ.free.card := Finset.card_le_card hρ'_ext.free_subset
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hfree_eq : ρ'.free = ρ.free :=
      Finset.eq_of_subset_of_card_le hρ'_ext.free_subset heq.ge
    have hρ_eq : ρ' = ρ := by
      funext i
      cases hρi : ρ i with
      | none => exact PartialAssignment.mem_free.1 (hfree_eq ▸ PartialAssignment.mem_free.2 hρi)
      | some b => exact hρ'_ext i b hρi
    rw [hρ_eq, div_self hρE.ne', Real.log_one] at hρ'_log
    linarith
  have hsupp_le : (ρ'.freeᶜ).card ≤ (ρ.freeᶜ).card + q := by
    have hsub : ρ'.freeᶜ ⊆ ρ.freeᶜ ∪ t.queries x₀ := by
      intro i hi
      rw [Finset.mem_compl, PartialAssignment.mem_free] at hi
      rw [Finset.mem_union, Finset.mem_compl, PartialAssignment.mem_free]
      by_cases him : i ∈ t.queries x₀
      · exact Or.inr him
      · left
        rw [hρ'_def, PartialAssignment.assign_of_notMem him] at hi
        exact hi
    calc (ρ'.freeᶜ).card ≤ (ρ.freeᶜ ∪ t.queries x₀).card := Finset.card_le_card hsub
      _ ≤ (ρ.freeᶜ).card + (t.queries x₀).card := Finset.card_union_le _ _
      _ ≤ (ρ.freeᶜ).card + t.depth := Nat.add_le_add_left (t.card_queries_le_depth x₀) _
      _ ≤ (ρ.freeᶜ).card + q := Nat.add_le_add_left ht _
  exact ⟨ρ', hρ'_ext, hcard_lt, hsupp_le, hρ'E_pos, hρ'_log.le⟩

private lemma kl_fixing_aux {n q : ℕ} {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (E : Set (BitString n)) {ι : Type*} (trees : ι → DecisionTree (Fin n) Bool)
    (ht : ∀ i, (trees i).depth ≤ q) {τ : ℝ} (hτ : 0 < τ)
    (ρ : PartialAssignment (Fin n)) (hρE : 0 < assignCondProb p ρ E) :
    ∃ ρ' : PartialAssignment (Fin n),
      ρ'.Extends ρ ∧ 0 < assignCondProb p ρ' E ∧
        ((ρ'.freeᶜ).card : ℝ) - (ρ.freeᶜ).card ≤
          q * (Real.log (assignCondProb p ρ' E / assignCondProb p ρ E) / τ) ∧
        ∀ i : ι, binaryKL (eventCondProb p ρ' E {x | (trees i).eval x = true})
          (assignCondProb p ρ' {x | (trees i).eval x = true}) ≤ τ := by
  classical
  induction hcard : ρ.free.card using Nat.strong_induction_on generalizing ρ with
  | _ m ih =>
    by_cases hgood : ∀ i : ι,
        binaryKL (eventCondProb p ρ E {x | (trees i).eval x = true})
          (assignCondProb p ρ {x | (trees i).eval x = true}) ≤ τ
    · refine ⟨ρ, PartialAssignment.Extends.refl ρ, hρE, ?_, hgood⟩
      rw [div_self hρE.ne', Real.log_one]
      simp
    · push Not at hgood
      obtain ⟨i, hi⟩ := hgood
      obtain ⟨ρ₁, hρ₁_ext, hρ₁_lt, hρ₁_supp, hρ₁E, hρ₁_log⟩ :=
        kl_fixing_step hp0 hp1 E (trees i) (ht i) hτ ρ hρE hi
      obtain ⟨ρ', hρ'_ext, hρ'E, hρ'_card, hρ'_good⟩ :=
        ih ρ₁.free.card (hcard ▸ hρ₁_lt) ρ₁ hρ₁E rfl
      refine ⟨ρ', hρ'_ext.trans hρ₁_ext, hρ'E, ?_, hρ'_good⟩
      have hstep : ((ρ₁.freeᶜ).card : ℝ) - (ρ.freeᶜ).card ≤
          q * (Real.log (assignCondProb p ρ₁ E / assignCondProb p ρ E) / τ) := by
        have h1 : (1 : ℝ) ≤ Real.log (assignCondProb p ρ₁ E / assignCondProb p ρ E) / τ :=
          (one_le_div hτ).2 hρ₁_log
        have hsub : ((ρ₁.freeᶜ).card : ℝ) - (ρ.freeᶜ).card ≤ q := by
          have : (ρ₁.freeᶜ).card ≤ (ρ.freeᶜ).card + q := hρ₁_supp
          have hR : ((ρ₁.freeᶜ).card : ℝ) ≤ (ρ.freeᶜ).card + q := by exact_mod_cast this
          linarith
        nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
      have hlog_add : Real.log (assignCondProb p ρ' E / assignCondProb p ρ E) =
          Real.log (assignCondProb p ρ' E / assignCondProb p ρ₁ E) +
            Real.log (assignCondProb p ρ₁ E / assignCondProb p ρ E) := by
        rw [← Real.log_mul (div_pos hρ'E hρ₁E).ne' (div_pos hρ₁E hρE).ne']
        congr 1
        field_simp [hρ₁E.ne']
      rw [hlog_add]
      linarith [show q * ((Real.log (assignCondProb p ρ' E / assignCondProb p ρ₁ E) +
          Real.log (assignCondProb p ρ₁ E / assignCondProb p ρ E)) / τ) =
          q * (Real.log (assignCondProb p ρ' E / assignCondProb p ρ₁ E) / τ) +
          q * (Real.log (assignCondProb p ρ₁ E / assignCondProb p ρ E) / τ) by ring]

private lemma toOuterMeasure_inter_compl {n : ℕ} (μ : PMF (BitString n))
    (S T : Set (BitString n)) :
    (μ.toOuterMeasure (S ∩ T)).toReal + (μ.toOuterMeasure (S \ T)).toReal =
      (μ.toOuterMeasure S).toReal := by
  classical
  simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]

/-- **Deterministic greedy KL-fixing lemma**: given an event `E` with
`P_{BSC_p}(E) ≥ exp(-D)` (`0 < p < 1`), any family of depth-`q` decision trees `trees`,
and any threshold `τ > 0`, there is a partial assignment `ρ` fixing at most `q * (D / τ)`
coordinates such that `0 < P(E | ρ)` and for every tree `trees i`,
`|P(trees i = true | ρ, E) - P(trees i = true | ρ)| ≤ √(τ / 2)`. -/
theorem kl_fixing_partialAssign {n q : ℕ} {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (E : Set (BitString n)) {ι : Type*} (trees : ι → DecisionTree (Fin n) Bool)
    (ht : ∀ i, (trees i).depth ≤ q) {D τ : ℝ} (hτ : 0 < τ)
    (hE_pos : 0 < ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure E).toReal)
    (hE_lb : -Real.log ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure E).toReal ≤ D) :
    ∃ ρ : PartialAssignment (Fin n),
      0 < assignCondProb p ρ E ∧
        ((ρ.freeᶜ).card : ℝ) ≤ q * (D / τ) ∧
        ∀ i : ι,
          |eventCondProb p ρ E {x | (trees i).eval x = true} -
            assignCondProb p ρ {x | (trees i).eval x = true}| ≤ Real.sqrt (τ / 2) := by
  classical
  let ρ0 : PartialAssignment (Fin n) := PartialAssignment.empty
  have hρ0_den :
      ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ0.Agrees x}).toReal = 1 := by
    have hset : {x : BitString n | ρ0.Agrees x} = Set.univ := by
      ext x; simp [ρ0, PartialAssignment.agrees_empty]
    rw [hset, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simpa using Cslib.Probability.PMF.sum_toReal (Cslib.BitString.bscNoise (ι := Fin n) p)
  have hρ0_E : assignCondProb p ρ0 E =
      ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure E).toReal := by
    have hset : {x : BitString n | ρ0.Agrees x ∧ x ∈ E} = E := by
      ext x; simp [ρ0, PartialAssignment.agrees_empty]
    rw [assignCondProb, hset, hρ0_den, div_one]
  have hρ0_E_pos : 0 < assignCondProb p ρ0 E := hρ0_E ▸ hE_pos
  obtain ⟨ρ, _, hρE, hcard_le, hkl_le⟩ :=
    kl_fixing_aux hp0 hp1 E trees ht hτ ρ0 hρ0_E_pos
  have hρ0_supp : (ρ0.freeᶜ).card = 0 := by
    rw [PartialAssignment.compl_free]
    simp [ρ0, PartialAssignment.support]
  have hlog_le : Real.log (assignCondProb p ρ E / assignCondProb p ρ0 E) ≤ D := by
    have hle1 : assignCondProb p ρ E ≤ 1 := assignCondProb_le_one hp0 hp1 ρ E
    have hdiv : assignCondProb p ρ E / assignCondProb p ρ0 E ≤
        1 / ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure E).toReal := by
      rw [hρ0_E]
      exact div_le_div_of_nonneg_right hle1 hE_pos.le
    calc Real.log (assignCondProb p ρ E / assignCondProb p ρ0 E)
        ≤ Real.log (1 / ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure E).toReal) :=
          Real.log_le_log (div_pos hρE hρ0_E_pos) hdiv
      _ = -Real.log ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure E).toReal := by
          rw [one_div, Real.log_inv]
      _ ≤ D := hE_lb
  refine ⟨ρ, hρE, ?_, fun i => ?_⟩
  · rw [hρ0_supp, Nat.cast_zero, sub_zero] at hcard_le
    refine hcard_le.trans ?_
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hτ.le) (Nat.cast_nonneg q)
  · let q0 := eventCondProb p ρ E {x | (trees i).eval x = true}
    let p0 := assignCondProb p ρ {x | (trees i).eval x = true}
    have hden_pos :
        0 < ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ.Agrees x}).toReal :=
      agrees_num_pos hp0 hp1 ρ
    have hE_num_pos :
        0 < ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
          {x | ρ.Agrees x ∧ x ∈ E}).toReal := by
      rw [assignCondProb] at hρE
      exact pos_of_mul_pos_left hρE (inv_nonneg.mpr hden_pos.le)
    have hq0_nn : 0 ≤ q0 := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hq0_le1 : q0 ≤ 1 := by
      dsimp [q0]
      rw [eventCondProb, div_le_one hE_num_pos]
      exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun x hx => ⟨hx.1, hx.2.1⟩)
    have hp0_nn : 0 ≤ p0 := assignCondProb_nonneg p ρ _
    have hp0_le1 : p0 ≤ 1 := assignCondProb_le_one hp0 hp1 ρ _
    change |q0 - p0| ≤ Real.sqrt (τ / 2)
    rcases hp0_nn.eq_or_lt with hp0_z | hp0_pos
    · have hnum0 : ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
          {x | ρ.Agrees x ∧ (trees i).eval x = true}).toReal = 0 := by
        have h : ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
            {x | ρ.Agrees x ∧ (trees i).eval x = true}).toReal =
            p0 * ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
              {x | ρ.Agrees x}).toReal := by
          dsimp [p0]
          have hset : {x : BitString n | ρ.Agrees x ∧ x ∈ {x | (trees i).eval x = true}} =
              {x | ρ.Agrees x ∧ (trees i).eval x = true} := rfl
          rw [assignCondProb, hset, div_mul_cancel₀ _ hden_pos.ne']
        rw [← hp0_z, zero_mul] at h
        exact h
      have hq0_num0 : ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
          {x | ρ.Agrees x ∧ x ∈ E ∧ (trees i).eval x = true}).toReal = 0 := by
        have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono
            (μ := (Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure)
            (show {x : BitString n | ρ.Agrees x ∧ x ∈ E ∧ (trees i).eval x = true} ⊆
                {x | ρ.Agrees x ∧ (trees i).eval x = true} from fun x hx => ⟨hx.1, hx.2.2⟩))
        linarith [ENNReal.toReal_nonneg
          (a := (Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
            {x | ρ.Agrees x ∧ x ∈ E ∧ (trees i).eval x = true})]
      have hq0_z : q0 = 0 := by
        dsimp [q0]
        have hset : {x : BitString n | ρ.Agrees x ∧ x ∈ E ∧ x ∈ {x | (trees i).eval x = true}} =
            {x | ρ.Agrees x ∧ x ∈ E ∧ (trees i).eval x = true} := rfl
        rw [eventCondProb, hset, hq0_num0, zero_div]
      rw [hq0_z, ← hp0_z, sub_zero, abs_zero]
      exact Real.sqrt_nonneg _
    · rcases hp0_le1.eq_or_lt with hp0_o | hp0_lt1
      · have hzero : ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
            {x | ρ.Agrees x ∧ (trees i).eval x = true}).toReal =
            ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure {x | ρ.Agrees x}).toReal :=
          (div_eq_one_iff_eq hden_pos.ne').1 (by simpa [p0, assignCondProb] using hp0_o)
        have hsplit := toOuterMeasure_inter_compl (Cslib.BitString.bscNoise (ι := Fin n) p)
          {x | ρ.Agrees x} {x | (trees i).eval x = true}
        have hinter : ({x : BitString n | ρ.Agrees x} ∩ {x | (trees i).eval x = true}) =
            {x | ρ.Agrees x ∧ (trees i).eval x = true} := rfl
        rw [hinter, hzero] at hsplit
        have hcomp0 : ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
            ({x : BitString n | ρ.Agrees x} \ {x | (trees i).eval x = true})).toReal = 0 := by
          linarith
        have hEcomp0 : ((Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
            ({x : BitString n | ρ.Agrees x ∧ x ∈ E} \
              {x | (trees i).eval x = true})).toReal = 0 := by
          have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono
              (μ := (Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure)
              (show ({x : BitString n | ρ.Agrees x ∧ x ∈ E} \ {x | (trees i).eval x = true}) ⊆
                  ({x | ρ.Agrees x} \ {x | (trees i).eval x = true}) from
                fun x hx => ⟨hx.1.1, hx.2⟩))
          linarith [ENNReal.toReal_nonneg
            (a := (Cslib.BitString.bscNoise (ι := Fin n) p).toOuterMeasure
              ({x : BitString n | ρ.Agrees x ∧ x ∈ E} \ {x | (trees i).eval x = true}))]
        have hEsplit := toOuterMeasure_inter_compl (Cslib.BitString.bscNoise (ι := Fin n) p)
          {x | ρ.Agrees x ∧ x ∈ E} {x | (trees i).eval x = true}
        have hEinter : ({x : BitString n | ρ.Agrees x ∧ x ∈ E} ∩ {x | (trees i).eval x = true}) =
            {x | ρ.Agrees x ∧ x ∈ E ∧ (trees i).eval x = true} := by
          ext x; simp [and_assoc]
        rw [hEinter, hEcomp0, add_zero] at hEsplit
        have hq0_o : q0 = 1 := by
          dsimp [q0]
          have hset : {x : BitString n | ρ.Agrees x ∧ x ∈ E ∧ x ∈ {x | (trees i).eval x = true}} =
              {x | ρ.Agrees x ∧ x ∈ E ∧ (trees i).eval x = true} := rfl
          rw [eventCondProb, hset, hEsplit, div_self hE_num_pos.ne']
        rw [hq0_o, hp0_o, sub_self, abs_zero]
        exact Real.sqrt_nonneg _
      · rw [abs_sub_comm]
        exact Cslib.Probability.abs_sub_le_sqrt_of_binaryKL_le ⟨hq0_nn, hq0_le1⟩ hp0_pos hp0_lt1
          (hkl_le i)

end CslibFrontier.Probability
