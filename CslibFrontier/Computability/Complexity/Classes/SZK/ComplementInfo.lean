module

public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.UniversalHash
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Bounds for Complementing Statistical Difference

This module establishes the finite-probability and information-theoretic bounds underlying the
polynomial-time reduction from the complement of Statistical Difference to Statistical Difference:

* Jensen–Shannon bounds relating statistical distance `dist p₀ p₁` to the conditional entropy
  of the mixture bit given a mixture sample (`one_sub_dist_le_conditionalEntropy_mixObs`,
  `conditionalEntropy_mixObs_le`).
* Single-shot entropy-difference-to-statistical-difference pairwise-independent hash extraction
  bounds (`dist_edHash_far` and `dist_edHash_close`).
-/

open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF
open Cslib Cslib.Probability Cslib.BitString

public section

namespace CslibFrontier.Computability.Complexity.SZK

/-- Concavity lower bound on binary entropy (in nats): `(1 - |2u - 1|) log 2 ≤ h(u)` on `[0, 1]`. -/
private theorem negMulLog_add_ge_of_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - |2 * u - 1|) * Real.log 2 ≤ Real.negMulLog u + Real.negMulLog (1 - u) := by
  have hhalf : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 →
      2 * v * Real.log 2 ≤ Real.negMulLog v + Real.negMulLog (1 - v) := by
    intro v hv0 hv1
    have h1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by linarith : 0 ≤ 1 - 2 * v)
      (by linarith : 0 ≤ 2 * v) (by ring : (1 - 2 * v) + 2 * v = 1)
    have h2 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) (by linarith : 0 ≤ 1 - 2 * v)
      (by linarith : 0 ≤ 2 * v) (by ring : (1 - 2 * v) + 2 * v = 1)
    have harg1 : (1 - 2 * v) • (0 : ℝ) + (2 * v) • (1 / 2 : ℝ) = v := by simp; ring
    have harg2 : (1 - 2 * v) • (1 : ℝ) + (2 * v) • (1 / 2 : ℝ) = 1 - v := by simp; ring
    rw [harg1] at h1; rw [harg2] at h2
    have h0 : Real.negMulLog 0 = 0 := Real.negMulLog_zero
    have h1' : Real.negMulLog 1 = 0 := Real.negMulLog_one
    have hh : Real.negMulLog (1 / 2 : ℝ) = Real.log 2 / 2 := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    simp only [smul_eq_mul, h0, h1', hh, mul_zero, zero_add] at h1 h2
    linarith
  by_cases hle : u ≤ 1 / 2
  · have habs : |2 * u - 1| = 1 - 2 * u := by rw [abs_of_nonpos (by linarith)]; ring
    rw [habs, show 1 - (1 - 2 * u) = 2 * u by ring]
    exact hhalf u hu0 hle
  · have hge : 1 / 2 ≤ u := le_of_not_ge hle
    have habs : |2 * u - 1| = 2 * u - 1 := abs_of_nonneg (by linarith)
    rw [habs, show 1 - (2 * u - 1) = 2 * (1 - u) by ring, add_comm]
    simpa [sub_sub_cancel] using hhalf (1 - u) (by linarith) (by linarith)

/-- Elementary upper bound on binary entropy (in nats): `h(p) ≤ 2 √p + p` on `[0, 1/2]`. -/
private theorem negMulLog_add_le_two_sqrt_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.negMulLog p + Real.negMulLog (1 - p) ≤ 2 * Real.sqrt p + p := by
  have hterm1 : Real.negMulLog p ≤ 2 * Real.sqrt p := by
    rcases eq_or_lt_of_le hp0 with rfl | hpos
    · simp
    · have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
      have hlog : Real.log (1 / p) ≤ 2 / Real.sqrt p := by
        have hsq : 1 / p = (1 / Real.sqrt p) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt hp0]
        rw [hsq, Real.log_pow]
        have hle := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsp)
        have h2eq : 2 * (1 / Real.sqrt p) = 2 / Real.sqrt p := by ring
        push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_left hlog hp0
      have hneg : Real.negMulLog p = p * Real.log (1 / p) := by
        rw [Real.negMulLog, one_div, Real.log_inv]; ring
      have hrhs : p * (2 / Real.sqrt p) = 2 * Real.sqrt p := by
        have hsq := Real.mul_self_sqrt hp0
        field_simp [hsp.ne']; linarith
      linarith
  have hterm2 : Real.negMulLog (1 - p) ≤ p := by
    have h1p : 0 < 1 - p := by linarith
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1p)
    have hneg : Real.negMulLog (1 - p) = (1 - p) * Real.log (1 / (1 - p)) := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    have hrhs : (1 - p) * (1 / (1 - p) - 1) = p := by field_simp [h1p.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hlog h1p.le
    linarith
  linarith

/-- Uniform mixture joint law `(B, X_B)` for two finite distributions `p₀, p₁`. -/
@[expose] noncomputable def mixJoint {Ω : Type*} (p₀ p₁ : PMF Ω) : PMF (Bool × Ω) :=
  (PMF.uniformOfFintype Bool).bind fun b => (if b then p₁ else p₀).map (b, ·)

/-- Swapped mixture joint law `(X_B, B)` so `conditionalEntropy` measures `H(B | X_B)`. -/
@[expose] noncomputable def mixObs {Ω : Type*} (p₀ p₁ : PMF Ω) : PMF (Ω × Bool) :=
  (mixJoint p₀ p₁).map Prod.swap

private theorem mixObs_apply_toReal {Ω : Type*} (p₀ p₁ : PMF Ω) (x : Ω) (b : Bool) :
    (mixObs p₀ p₁ (x, b)).toReal = (if b then (p₁ x).toReal else (p₀ x).toReal) / 2 := by
  classical
  have hswap : mixObs p₀ p₁ (x, b) = mixJoint p₀ p₁ (b, x) := by
    rw [mixObs, PMF.map_apply, tsum_eq_single (b, x)]
    · simp
    · rintro ⟨b', x'⟩ hne
      simp only [Prod.swap, Prod.mk.injEq]
      split_ifs with heq
      · rcases heq with ⟨rfl, rfl⟩; exact False.elim (hne rfl)
      · rfl
  rw [hswap, mixJoint, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases b
  · simp [PMF.uniformOfFintype_apply, PMF.map_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_mul_inv, mul_comm]
  · simp [PMF.uniformOfFintype_apply, PMF.map_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_mul_inv, mul_comm]

private theorem mixObs_fst_apply_toReal {Ω : Type*} (p₀ p₁ : PMF Ω) (x : Ω) :
    (((mixObs p₀ p₁).map Prod.fst) x).toReal = ((p₀ x).toReal + (p₁ x).toReal) / 2 := by
  classical
  rw [PMF.map_fst_apply, tsum_fintype, Fintype.sum_bool,
    ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    mixObs_apply_toReal, mixObs_apply_toReal]
  simp; ring

private theorem conditionalEntropy_mixObs_eq_sum {Ω : Type*} [Fintype Ω] (p₀ p₁ : PMF Ω) :
    PMF.conditionalEntropy (mixObs p₀ p₁) =
      (∑ x : Ω,
        let m := ((p₀ x).toReal + (p₁ x).toReal) / 2
        if m = 0 then 0 else
          m * (Real.negMulLog ((p₀ x).toReal / (2 * m)) +
            Real.negMulLog ((p₁ x).toReal / (2 * m)))) / Real.log 2 := by
  rw [PMF.conditionalEntropy_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mixObs_fst_apply_toReal]
  set m := ((p₀ x).toReal + (p₁ x).toReal) / 2
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    rw [PMF.entropy_eq_sum, Fintype.sum_bool, mul_div_assoc]
    have hfst_supp : x ∈ ((mixObs p₀ p₁).map Prod.fst).support := by
      rw [PMF.mem_support_iff]
      intro h0
      have := mixObs_fst_apply_toReal p₀ p₁ x
      rw [h0, ENNReal.toReal_zero] at this
      exact hm this.symm
    have hcond : ∀ b : Bool,
        (PMF.conditionalSnd (mixObs p₀ p₁) x b).toReal =
          (if b then (p₁ x).toReal else (p₀ x).toReal) / (2 * m) := fun b => by
      have hdef := PMF.conditionalSnd_apply (mixObs p₀ p₁) x hfst_supp b
      rw [hdef, ENNReal.toReal_div, mixObs_apply_toReal, mixObs_fst_apply_toReal]
      change ((if b then (p₁ x).toReal else (p₀ x).toReal) / 2) / m = _
      rw [div_div, mul_comm 2 m]
    rw [hcond true, hcond false]
    simp only [↓reduceIte, Bool.false_eq_true, add_comm]

/-- **Jensen–Shannon lower bound**: `1 - Δ(p₀, p₁) ≤ H(B | X_B)`. -/
theorem one_sub_dist_le_conditionalEntropy_mixObs {Ω : Type*} [Fintype Ω]
    (p₀ p₁ : PMF Ω) :
    1 - dist p₀ p₁ ≤ PMF.conditionalEntropy (mixObs p₀ p₁) := by
  rw [conditionalEntropy_mixObs_eq_sum]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hterm : ∀ x : Ω,
      (((p₀ x).toReal + (p₁ x).toReal) / 2 - |(p₀ x).toReal - (p₁ x).toReal| / 2) * Real.log 2 ≤
        (let m := ((p₀ x).toReal + (p₁ x).toReal) / 2
         if m = 0 then 0 else
           m * (Real.negMulLog ((p₀ x).toReal / (2 * m)) +
             Real.negMulLog ((p₁ x).toReal / (2 * m)))) := by
    intro x
    set a := (p₀ x).toReal
    set b := (p₁ x).toReal
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hb : 0 ≤ b := ENNReal.toReal_nonneg
    set m := (a + b) / 2 with hm_def
    by_cases hm : m = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      simp [hm, ha0, hb0]
    · simp only [hm, ↓reduceIte]
      have hm_pos : 0 < m := lt_of_le_of_ne (by linarith) (Ne.symm hm)
      have hab_ne : a + b ≠ 0 := by linarith
      set u := a / (2 * m) with hu_def
      have hu0 : 0 ≤ u := div_nonneg ha (by linarith)
      have hu1 : u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h1u : 1 - u = b / (2 * m) := by
        rw [hu_def, hm_def]; field_simp [hab_ne]; ring
      have hge := negMulLog_add_ge_of_Icc hu0 hu1
      rw [h1u] at hge
      have hmul := mul_le_mul_of_nonneg_left hge hm_pos.le
      have h2u : m * (1 - |2 * u - 1|) = (a + b) / 2 - |a - b| / 2 := by
        have hsub : 2 * u - 1 = (a - b) / (2 * m) := by
          rw [hu_def, hm_def]; field_simp [hab_ne]; ring
        rw [hsub, abs_div, abs_of_pos (by linarith : 0 < 2 * m)]
        field_simp [hm_pos.ne']; ring
      have hmul' : (m - |a - b| / 2) * Real.log 2 = m * ((1 - |2 * u - 1|) * Real.log 2) := by
        rw [← mul_assoc, h2u, hm_def]
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hterm x
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    PMF.sum_toReal p₀, PMF.sum_toReal p₁, ← Finset.sum_div] at hsum
  have hdist : (∑ x : Ω, |(p₀ x).toReal - (p₁ x).toReal|) / 2 = dist p₀ p₁ := by
    rw [PMF.dist_eq]
  rw [hdist] at hsum
  have h11 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h11] at hsum
  exact hsum

/-- **Jensen–Shannon upper bound**: `H(B | X_B) ≤ (2 √((1 - Δ)/2) + (1 - Δ)/2) / log 2`. -/
theorem conditionalEntropy_mixObs_le {Ω : Type*} [Fintype Ω] (p₀ p₁ : PMF Ω) :
    PMF.conditionalEntropy (mixObs p₀ p₁) ≤
      (2 * Real.sqrt ((1 - dist p₀ p₁) / 2) + (1 - dist p₀ p₁) / 2) / Real.log 2 := by
  rw [conditionalEntropy_mixObs_eq_sum]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  let w (x : Ω) : ℝ := ((p₀ x).toReal + (p₁ x).toReal) / 2
  let v (x : Ω) : ℝ := if w x = 0 then 0 else min (p₀ x).toReal (p₁ x).toReal / (2 * w x)
  have hw0 : ∀ x : Ω, 0 ≤ w x := fun x => by
    dsimp only [w]; linarith [ENNReal.toReal_nonneg (a := p₀ x), ENNReal.toReal_nonneg (a := p₁ x)]
  have hw_sum : ∑ x : Ω, w x = 1 := by
    simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, PMF.sum_toReal p₀, PMF.sum_toReal p₁]
    norm_num
  have hv_mem : ∀ x : Ω, 0 ≤ v x ∧ v x ≤ 1 / 2 := fun x => by
    dsimp only [v]
    by_cases hwx : w x = 0
    · simp [hwx]
    · simp only [hwx, ↓reduceIte]
      have hwp : 0 < w x := lt_of_le_of_ne (hw0 x) (Ne.symm hwx)
      refine ⟨div_nonneg (le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (by linarith), ?_⟩
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have hmin : 2 * min (p₀ x).toReal (p₁ x).toReal ≤ (p₀ x).toReal + (p₁ x).toReal := by
        linarith [min_le_left (p₀ x).toReal (p₁ x).toReal,
          min_le_right (p₀ x).toReal (p₁ x).toReal]
      dsimp only [w]; linarith
  have hterm_eq : ∀ x : Ω,
      (if w x = 0 then 0 else
        w x * (Real.negMulLog ((p₀ x).toReal / (2 * w x)) +
          Real.negMulLog ((p₁ x).toReal / (2 * w x)))) =
      w x * Real.negMulLog (v x) + w x * Real.negMulLog (1 - v x) := fun x => by
    by_cases hwx : w x = 0
    · simp [hwx]
    · simp only [hwx, ↓reduceIte, ← mul_add]
      congr 1
      dsimp only [v]; simp only [hwx, ↓reduceIte]
      have hwp : 0 < w x := lt_of_le_of_ne (hw0 x) (Ne.symm hwx)
      have hab_ne : (p₀ x).toReal + (p₁ x).toReal ≠ 0 := by
        dsimp only [w] at hwp; linarith
      by_cases hle : (p₀ x).toReal ≤ (p₁ x).toReal
      · rw [min_eq_left hle]
        have h1 : 1 - (p₀ x).toReal / (2 * w x) = (p₁ x).toReal / (2 * w x) := by
          dsimp only [w]; field_simp [hab_ne]; ring
        rw [h1]
      · rw [min_eq_right (le_of_not_ge hle), add_comm]
        have h1 : 1 - (p₁ x).toReal / (2 * w x) = (p₀ x).toReal / (2 * w x) := by
          dsimp only [w]; field_simp [hab_ne]; ring
        rw [h1]
  have hsum_v : ∑ x : Ω, w x * v x = (1 - dist p₀ p₁) / 2 := by
    have hpt : ∀ x : Ω, w x * v x =
        ((p₀ x).toReal + (p₁ x).toReal - |(p₀ x).toReal - (p₁ x).toReal|) / 4 := fun x => by
      dsimp only [v]
      by_cases hwx : w x = 0
      · have h0 : (p₀ x).toReal = 0 := by
          dsimp only [w] at hwx
          linarith [ENNReal.toReal_nonneg (a := p₀ x), ENNReal.toReal_nonneg (a := p₁ x)]
        have h1 : (p₁ x).toReal = 0 := by
          dsimp only [w] at hwx
          linarith [ENNReal.toReal_nonneg (a := p₀ x), ENNReal.toReal_nonneg (a := p₁ x)]
        simp [hwx, h0, h1]
      · simp only [hwx, ↓reduceIte]
        have hwp : 0 < w x := lt_of_le_of_ne (hw0 x) (Ne.symm hwx)
        have hmin : min (p₀ x).toReal (p₁ x).toReal =
            ((p₀ x).toReal + (p₁ x).toReal - |(p₀ x).toReal - (p₁ x).toReal|) / 2 := by
          rw [min_def]; split_ifs with h
          · rw [abs_of_nonpos (by linarith)]; ring
          · rw [abs_of_nonneg (by linarith)]; ring
        rw [hmin]; field_simp [hwp.ne']; ring
    simp_rw [hpt]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      PMF.sum_toReal p₀, PMF.sum_toReal p₁]
    have hdist : ∑ x : Ω, |(p₀ x).toReal - (p₁ x).toReal| = 2 * dist p₀ p₁ := by
      rw [PMF.dist_eq]; ring
    rw [hdist]; ring
  have hsum_1v : ∑ x : Ω, w x * (1 - v x) = 1 - (1 - dist p₀ p₁) / 2 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hw_sum, hsum_v]
  have hj1 := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := w) (p := v)
    (fun x _ => hw0 x) hw_sum (fun x _ => Set.mem_Ici.mpr (hv_mem x).1)
  have hj2 := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := w)
    (p := fun x => 1 - v x) (fun x _ => hw0 x) hw_sum
    (fun x _ => Set.mem_Ici.mpr (by linarith [(hv_mem x).2]))
  simp only [smul_eq_mul, hsum_v, hsum_1v] at hj1 hj2
  have hsum_eq :
      ∑ x : Ω, (if w x = 0 then 0 else
        w x * (Real.negMulLog ((p₀ x).toReal / (2 * w x)) +
          Real.negMulLog ((p₁ x).toReal / (2 * w x)))) =
      (∑ x : Ω, w x * Real.negMulLog (v x)) + (∑ x : Ω, w x * Real.negMulLog (1 - v x)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hterm_eq x
  rw [hsum_eq]
  have hbounds := negMulLog_add_le_two_sqrt_add
    (by linarith [PMF.dist_le_one p₀ p₁] : 0 ≤ (1 - dist p₀ p₁) / 2)
    (by linarith [dist_nonneg (x := p₀) (y := p₁)] : (1 - dist p₀ p₁) / 2 ≤ 1 / 2)
  linarith

private theorem uniformOfFintype_finset_toReal {α : Type*} [Fintype α] [Nonempty α]
    (s : Finset α) :
    ((PMF.uniformOfFintype α).toOuterMeasure (s : Set α)).toReal =
      (s.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply_toReal]
  trans ∑ u : α, if u ∈ s then (Fintype.card α : ℝ)⁻¹ else 0
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ s <;>
      simp [hu, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Single-coordinate joint law `(f₁(x₁), (f₀(x₀), x₁))` for uniform independent `x₀, x₁`. -/
@[expose] noncomputable def edJoint {r m : ℕ} (f₀ f₁ : BitString r → BitString m) :
    PMF (BitString m × (BitString m × BitString r)) :=
  (PMF.uniformOfFintype (BitString r × BitString r)).map fun p => (f₁ p.2, (f₀ p.1, p.2))

private theorem conditionalEntropy_edJoint {r m : ℕ} (f₀ f₁ : BitString r → BitString m) :
    PMF.conditionalEntropy (edJoint f₀ f₁) =
      (r : ℝ) - (PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₁) -
        PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₀)) := by
  rw [PMF.conditionalEntropy]
  have h1 : PMF.entropy (edJoint f₀ f₁) =
      PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₀) + (r : ℝ) := by
    have hinj : Function.Injective (fun p : BitString m × BitString r => (f₁ p.2, p)) :=
      fun a b h => (Prod.mk.inj h).2
    have hmap : edJoint f₀ f₁ =
        (((PMF.uniformOfFintype (BitString r)).map f₀).bind fun y₀ =>
          (PMF.uniformOfFintype (BitString r)).map fun x₁ => (y₀, x₁)).map
            (fun p : BitString m × BitString r => (f₁ p.2, p)) := by
      simp only [edJoint, ← PMF.uniformOfFintype_prod, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
    rw [hmap, PMF.entropy_map_of_injective _ hinj, PMF.entropy_prod, PMF.entropy_uniform]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp [Real.logb_pow]
  have h2 : (edJoint f₀ f₁).map Prod.fst = (PMF.uniformOfFintype (BitString r)).map f₁ := by
    simp only [edJoint, ← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.bind_const]
  rw [h1, h2]; ring

private theorem edJoint_mass_ge {r m : ℕ} (f₀ f₁ : BitString r → BitString m)
    (p : BitString m × (BitString m × BitString r)) (hp : p ∈ (edJoint f₀ f₁).support) :
    (2 : ℝ) ^ (-((2 * r : ℕ) : ℝ)) ≤ (edJoint f₀ f₁ p).toReal := by
  obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  have hunif : (PMF.uniformOfFintype (BitString r × BitString r) z).toReal =
      (2 : ℝ) ^ (-((2 * r : ℕ) : ℝ)) := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    push_cast
    rw [show (2 : ℝ) ^ (2 * r) = (2 : ℝ) ^ r * (2 : ℝ) ^ r by rw [two_mul, pow_add]]
  rw [← hunif]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.le_map_apply _ _ z)

/-- Number of copies used in the single-shot entropy-difference-to-SD reduction. -/
@[expose] def edCopyCount (r : ℕ) : ℕ := 1024 * (r + 1) ^ 2

/-- Hash output length `L = t * r - t / 2` in the single-shot reduction. -/
@[expose] def edHashLen (r : ℕ) : ℕ := edCopyCount r * r - edCopyCount r / 2

/-- Flatten `t` secret pairs `(y₀, x₁)` into a single `BitString (t * m + t * r)`. -/
@[expose] def packSecret {t m r : ℕ} (ss : Fin t → BitString m × BitString r) :
    BitString (t * m + t * r) :=
  Fin.append (BitString.blocksEquiv.symm fun j => (ss j).1)
    (BitString.blocksEquiv.symm fun j => (ss j).2)

private theorem packSecret_injective {t m r : ℕ} :
    Function.Injective (packSecret (t := t) (m := m) (r := r)) := by
  intro a b hab
  have h1 : BitString.blocksEquiv.symm (fun j => (a j).1) =
      BitString.blocksEquiv.symm (fun j => (b j).1) := by
    funext k
    have := congrFun hab (Fin.castAdd (t * r) k)
    simpa [packSecret] using this
  have h2 : BitString.blocksEquiv.symm (fun j => (a j).2) =
      BitString.blocksEquiv.symm (fun j => (b j).2) := by
    funext k
    have := congrFun hab (Fin.natAdd (t * m) k)
    simpa [packSecret] using this
  have ha1 := BitString.blocksEquiv.symm.injective h1
  have ha2 := BitString.blocksEquiv.symm.injective h2
  funext j
  exact Prod.ext (congrFun ha1 j) (congrFun ha2 j)

private theorem exp_neg_eight_le : Real.exp (-(8 : ℝ)) ≤ 1 / 100 := by
  have h1 : (100 : ℝ) ≤ Real.exp 8 := by
    have h85 : (13 / 5 : ℝ) ≤ Real.exp (8 / 5 : ℝ) := by
      linarith [Real.add_one_le_exp (8 / 5 : ℝ)]
    have hpow : ((13 / 5 : ℝ) ^ 5) ≤ (Real.exp (8 / 5 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) h85 5
    have hexp : (Real.exp (8 / 5 : ℝ)) ^ 5 = Real.exp 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hnum : (100 : ℝ) ≤ (13 / 5 : ℝ) ^ 5 := by norm_num
    linarith
  rw [Real.exp_neg, ← one_div, one_div_le_one_div (Real.exp_pos _) (by norm_num)]
  exact h1

private theorem edParams_spec {r : ℕ} (hr : 1 ≤ r) :
    4096 ≤ edCopyCount r ∧
    1024 * r ^ 2 ≤ edCopyCount r ∧
    (edHashLen r : ℝ) = (edCopyCount r : ℝ) * (r : ℝ) - (edCopyCount r : ℝ) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : 2 ≤ r + 1 := by omega
    have h4 : 4 ≤ (r + 1) ^ 2 := by nlinarith
    dsimp only [edCopyCount]; nlinarith
  · dsimp only [edCopyCount]; nlinarith
  · have heven : 2 ∣ edCopyCount r := ⟨512 * (r + 1) ^ 2, by dsimp only [edCopyCount]; ring⟩
    have hsub : edCopyCount r / 2 ≤ edCopyCount r * r := by
      have : edCopyCount r ≤ edCopyCount r * r := Nat.le_mul_of_pos_right _ hr
      omega
    have hdiv : ((edCopyCount r / 2 : ℕ) : ℝ) = (edCopyCount r : ℝ) / 2 := by
      rcases heven with ⟨q, hq⟩
      rw [hq, Nat.mul_div_right q (by norm_num)]; push_cast; ring
    dsimp only [edHashLen]
    rw [Nat.cast_sub hsub, Nat.cast_mul, hdiv]

private theorem dist_edHash_far_aux {r m t L : ℕ} (hr : 1 ≤ r)
    (ht_ge : 4096 ≤ t) (ht_ge_r : 1024 * r ^ 2 ≤ t)
    (hL_eq : (L : ℝ) = (t : ℝ) * (r : ℝ) - (t : ℝ) / 2)
    (f₀ f₁ : BitString r → BitString m)
    (hgap : 9 / 10 ≤ PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₁) -
      PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₀)) :
    let W := t * m + t * r
    let μReal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).map fun H =>
        (fun j => (ps j).1, H, LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2))
    let μIdeal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
        (PMF.uniformOfFintype (BitString L)).map fun u => (fun j => (ps j).1, H, u)
    2 / 3 < dist μReal μIdeal := by
  classical
  dsimp only
  set W := t * m + t * r
  set joint := edJoint f₀ f₁
  set h := PMF.conditionalEntropy joint
  have hh_le : h ≤ (r : ℝ) - 9 / 10 := by
    dsimp only [h, joint]; rw [conditionalEntropy_edJoint]; linarith
  let ε : ℝ := (t : ℝ) / 8
  let T : Set (Fin t → BitString m × (BitString m × BitString r)) :=
    { ps | (∀ j, ps j ∈ joint.support) ∧
      ∑ j : Fin t, PMF.surprisal (PMF.conditionalSnd joint (ps j).1) (ps j).2 ≤ (t : ℝ) * h + ε }
  let S : Set ((Fin t → BitString m) × BitString (L * W) × BitString L) :=
    { z | ∃ ss : Fin t → BitString m × BitString r,
      (fun j => (z.1 j, ss j)) ∈ T ∧ LinearHash.hash (blocksEquiv z.2.1) (packSecret ss) = z.2.2 }
  have hT_bad : ((PMF.pi fun _ : Fin t => joint).toOuterMeasure Tᶜ).toReal ≤ 1 / 100 := by
    let Ebig : Set (Fin t → BitString m × (BitString m × BitString r)) :=
      { ps | (t : ℝ) * h + ε ≤
        ∑ j : Fin t, PMF.surprisal (PMF.conditionalSnd joint (ps j).1) (ps j).2 }
    have hconc := PMF.pi_sum_ge_mean_add (p := fun _ : Fin t => joint)
      (score := fun _ pair => PMF.surprisal (PMF.conditionalSnd joint pair.1) pair.2)
      (bound := ((2 * r : ℕ) : ℝ)) (ε := ε) (by positivity)
      (fun _ pair hpair => ⟨PMF.surprisal_nonneg _ _, PMF.surprisal_le_of_mass_ge _ _
        ((edJoint_mass_ge f₀ f₁ pair hpair).trans
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.apply_le_conditionalSnd joint _ _)))⟩)
      (by positivity)
    have hmean : ∑ _j : Fin t, ∑ pair : BitString m × (BitString m × BitString r),
        (joint pair).toReal * PMF.surprisal (PMF.conditionalSnd joint pair.1) pair.2 =
        (t : ℝ) * h := by
      simp_rw [← PMF.conditionalEntropy_eq_sum_surprisal]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hmean, Fintype.card_fin] at hconc
    have hmeas_le : (PMF.pi fun _ : Fin t => joint).toOuterMeasure Tᶜ ≤
        (PMF.pi fun _ : Fin t => joint).toOuterMeasure Ebig := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_le_sum fun ps _ => ?_
      by_cases hsupp : ∀ j, ps j ∈ joint.support
      · by_cases hps : ps ∈ Tᶜ
        · have hbig : ps ∈ Ebig := by
            have hnot : ¬ ((∀ j, ps j ∈ joint.support) ∧
                ∑ j : Fin t,
                  PMF.surprisal (PMF.conditionalSnd joint (ps j).1) (ps j).2 ≤ (t : ℝ) * h + ε) :=
              hps
            push Not at hnot
            exact (hnot hsupp).le
          simp [Set.indicator, hps, hbig]
        · simp [Set.indicator, hps]
      · push Not at hsupp
        obtain ⟨j, hj⟩ := hsupp
        have hzero : (PMF.pi fun _ : Fin t => joint) ps = 0 := by
          rw [PMF.pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [PMF.mem_support_iff] using hj)
        simp [Set.indicator, hzero]
    have hexp : Real.exp (-2 * ε ^ 2 / ((t : ℝ) * ((2 * r : ℕ) : ℝ) ^ 2)) ≤ 1 / 100 := by
      refine (Real.exp_le_exp.mpr ?_).trans exp_neg_eight_le
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hden_pos : (0 : ℝ) < (t : ℝ) * ((2 * r : ℕ) : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hden_pos]
      have htR : 1024 * (r : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast ht_ge_r
      dsimp only [ε]; push_cast
      nlinarith only [htR, sq_nonneg (r : ℝ), ht_pos]
    exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmeas_le).trans (hconc.trans hexp)
  let μReal := (PMF.pi fun _ : Fin t => joint).bind fun ps =>
    (PMF.uniformOfFintype (BitString (L * W))).map fun H =>
      (fun j => (ps j).1, H, LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2))
  let μIdeal := (PMF.pi fun _ : Fin t => joint).bind fun ps =>
    (PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
      (PMF.uniformOfFintype (BitString L)).map fun u => (fun j => (ps j).1, H, u)
  have hReal_S : 1 - 1 / 100 ≤ (μReal.toOuterMeasure S).toReal := by
    have hge : ((PMF.pi fun _ : Fin t => joint).toOuterMeasure T).toReal ≤
        (μReal.toOuterMeasure S).toReal := by
      dsimp only [μReal]
      rw [PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_le_sum fun ps _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hps : ps ∈ T
      · simp only [hps, ↓reduceIte]
        have hall : ∀ H : BitString (L * W),
            (fun j => (ps j).1, H,
              LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2)) ∈ S :=
          fun H => ⟨fun j => (ps j).2, hps, rfl⟩
        have h1 : (PMF.map (fun H : BitString (L * W) =>
            (fun j => (ps j).1, H,
              LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2)))
            (PMF.uniformOfFintype (BitString (L * W)))).toOuterMeasure S = 1 := by
          rw [PMF.toOuterMeasure_map_apply,
            show (fun H : BitString (L * W) => (fun j => (ps j).1, H,
              LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2))) ⁻¹' S = Set.univ
                from Set.eq_univ_of_forall hall,
            PMF.toOuterMeasure_apply]
          simpa only [Set.indicator_univ] using (PMF.uniformOfFintype (BitString (L * W))).tsum_coe
        rw [h1, ENNReal.toReal_one]
      · simp only [hps, ↓reduceIte]
        exact ENNReal.toReal_nonneg
    have hcomp := PMF.toOuterMeasure_toReal_add_compl (PMF.pi fun _ : Fin t => joint) T
    linarith
  have hIdeal_S : (μIdeal.toOuterMeasure S).toReal ≤ 1 / 100 := by
    dsimp only [μIdeal]
    rw [PMF.toOuterMeasure_bind_toReal]
    have hpoint : ∀ ps : Fin t → BitString m × (BitString m × BitString r),
        (((PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
          (PMF.uniformOfFintype (BitString L)).map fun u =>
            (fun j => (ps j).1, H, u)).toOuterMeasure S).toReal ≤ 1 / 100 := by
      intro ps
      let os : Fin t → BitString m := fun j => (ps j).1
      let Tos : Finset (Fin t → BitString m × BitString r) :=
        Finset.univ.filter fun ss => (fun j => (os j, ss j)) ∈ T
      have hcard_Tos : (Tos.card : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) * h + ε) := by
        have hsum_le : (Tos.card : ℝ) * (2 : ℝ) ^ (-((t : ℝ) * h + ε)) ≤ 1 := by
          have hterm : ∀ ss ∈ Tos,
              (2 : ℝ) ^ (-((t : ℝ) * h + ε)) ≤
                ∏ j : Fin t, (PMF.conditionalSnd joint (os j) (ss j)).toReal := by
            intro ss hss
            have hssT : (fun j => (os j, ss j)) ∈ T := (Finset.mem_filter.mp hss).2
            have hprod_eq :
                ∏ j : Fin t, (PMF.conditionalSnd joint (os j) (ss j)).toReal =
                  (2 : ℝ) ^ (-∑ j : Fin t,
                    PMF.surprisal (PMF.conditionalSnd joint (os j)) (ss j)) := by
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.prod_inv_distrib]
              refine Finset.prod_congr rfl fun j _ => ?_
              have hj_supp : (os j, ss j) ∈ joint.support := hssT.1 j
              have hcond_pos : 0 < (PMF.conditionalSnd joint (os j) (ss j)).toReal := by
                have hjp : 0 < (joint (os j, ss j)).toReal :=
                  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hj_supp) (PMF.apply_ne_top _ _)
                exact hjp.trans_le (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                  (PMF.apply_le_conditionalSnd joint (os j) (ss j)))
              rw [PMF.surprisal, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
                Real.rpow_logb (by norm_num) (by norm_num) hcond_pos]
            rw [hprod_eq]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hssT.2)
          calc (Tos.card : ℝ) * (2 : ℝ) ^ (-((t : ℝ) * h + ε))
              = ∑ _ss ∈ Tos, (2 : ℝ) ^ (-((t : ℝ) * h + ε)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ ss ∈ Tos, ∏ j : Fin t, (PMF.conditionalSnd joint (os j) (ss j)).toReal :=
                  Finset.sum_le_sum hterm
            _ ≤ ∑ ss : Fin t → BitString m × BitString r,
                  ∏ j : Fin t, (PMF.conditionalSnd joint (os j) (ss j)).toReal :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ =>
                    Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
            _ = ∏ j : Fin t, ∑ s : BitString m × BitString r,
                  (PMF.conditionalSnd joint (os j) s).toReal :=
                  (Fintype.prod_sum fun j s => (PMF.conditionalSnd joint (os j) s).toReal).symm
            _ = 1 := Finset.prod_eq_one fun j _ => PMF.sum_toReal (PMF.conditionalSnd joint (os j))
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((t : ℝ) * h + ε) := by positivity
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv, div_le_one hpos] at hsum_le
        exact hsum_le
      rw [PMF.toOuterMeasure_bind_toReal]
      have hH_le : ∀ H : BitString (L * W),
          (((PMF.uniformOfFintype (BitString L)).map fun u =>
            (os, H, u)).toOuterMeasure S).toReal ≤ 1 / 100 := by
        intro H
        let imgH : Finset (BitString L) :=
          Tos.image fun ss => LinearHash.hash (blocksEquiv H) (packSecret ss)
        have hsub : (fun u : BitString L => (os, H, u)) ⁻¹' S ⊆ (imgH : Set _) := by
          intro u hu
          obtain ⟨ss, hssT, hHu⟩ := hu
          rw [Finset.mem_coe]
          exact Finset.mem_image.mpr ⟨ss, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hssT⟩, hHu⟩
        rw [PMF.toOuterMeasure_map_apply]
        have hmeas : ((PMF.uniformOfFintype (BitString L)).toOuterMeasure (imgH : Set _)).toReal =
            (imgH.card : ℝ) / (2 : ℝ) ^ L := by
          rw [uniformOfFintype_finset_toReal imgH]
          congr 1; rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
        have hpow_le : (2 : ℝ) ^ ((t : ℝ) * h + ε - (L : ℝ)) ≤ 1 / 100 := by
          have hexp_le : (t : ℝ) * h + ε - (L : ℝ) ≤ -(8 : ℝ) := by
            have htR : (4096 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
            dsimp only [ε]; nlinarith only [hh_le, hL_eq, htR]
          calc (2 : ℝ) ^ ((t : ℝ) * h + ε - (L : ℝ))
              ≤ (2 : ℝ) ^ (-(8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
            _ ≤ 1 / 100 := by norm_num
        calc ((PMF.uniformOfFintype (BitString L)).toOuterMeasure
                ((fun u => (os, H, u)) ⁻¹' S)).toReal
            ≤ ((PMF.uniformOfFintype (BitString L)).toOuterMeasure (imgH : Set _)).toReal :=
              PMF.toOuterMeasure_toReal_mono (PMF.uniformOfFintype _) hsub
          _ = (imgH.card : ℝ) / (2 : ℝ) ^ L := hmeas
          _ ≤ (Tos.card : ℝ) / (2 : ℝ) ^ L := by gcongr; exact_mod_cast Finset.card_image_le
          _ ≤ (2 : ℝ) ^ ((t : ℝ) * h + ε) / (2 : ℝ) ^ (L : ℝ) := by
              rw [Real.rpow_natCast]; gcongr
          _ = (2 : ℝ) ^ ((t : ℝ) * h + ε - (L : ℝ)) :=
              (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ ≤ 1 / 100 := hpow_le
      calc ∑ H : BitString (L * W),
            (PMF.uniformOfFintype (BitString (L * W)) H).toReal *
              (((PMF.uniformOfFintype (BitString L)).map fun u =>
                (os, H, u)).toOuterMeasure S).toReal
          ≤ ∑ H : BitString (L * W),
              (PMF.uniformOfFintype (BitString (L * W)) H).toReal * (1 / 100) :=
            Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hH_le H) ENNReal.toReal_nonneg
        _ = 1 / 100 := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    calc ∑ ps : Fin t → BitString m × (BitString m × BitString r),
          ((PMF.pi fun _ : Fin t => joint) ps).toReal *
            (((PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
              (PMF.uniformOfFintype (BitString L)).map fun u =>
                (fun j => (ps j).1, H, u)).toOuterMeasure S).toReal
        ≤ ∑ ps : Fin t → BitString m × (BitString m × BitString r),
            ((PMF.pi fun _ : Fin t => joint) ps).toReal * (1 / 100) :=
          Finset.sum_le_sum fun ps _ => mul_le_mul_of_nonneg_left (hpoint ps) ENNReal.toReal_nonneg
      _ = 1 / 100 := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have hdiff : |(μReal.toOuterMeasure S).toReal - (μIdeal.toOuterMeasure S).toReal| ≤
      dist μReal μIdeal := PMF.abs_toOuterMeasure_toReal_sub_le_dist μReal μIdeal S
  linarith [(abs_le.mp hdiff).2]

/-- **YES case of the single-shot reduction**: if `H(f₁) - H(f₀) ≥ 9/10`, then the real hashed
distribution and ideal uniform distribution have statistical distance strictly exceeding `2/3`. -/
theorem dist_edHash_far {r m : ℕ} (hr : 1 ≤ r) (f₀ f₁ : BitString r → BitString m)
    (hgap : 9 / 10 ≤ PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₁) -
      PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₀)) :
    let t := edCopyCount r
    let L := edHashLen r
    let W := t * m + t * r
    let μReal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).map fun H =>
        (fun j => (ps j).1, H, LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2))
    let μIdeal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
        (PMF.uniformOfFintype (BitString L)).map fun u => (fun j => (ps j).1, H, u)
    2 / 3 < dist μReal μIdeal := by
  obtain ⟨ht_ge, ht_ge_r, hL_eq⟩ := edParams_spec hr
  exact dist_edHash_far_aux hr ht_ge ht_ge_r hL_eq f₀ f₁ hgap

private theorem dist_edHash_close_aux {r m t L : ℕ} (hr : 1 ≤ r)
    (ht_ge : 4096 ≤ t) (ht_ge_r : 1024 * r ^ 2 ≤ t)
    (hL_eq : (L : ℝ) = (t : ℝ) * (r : ℝ) - (t : ℝ) / 2)
    (f₀ f₁ : BitString r → BitString m)
    (hgap : PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₁) -
      PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₀) ≤ 1 / 10) :
    let W := t * m + t * r
    let μReal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).map fun H =>
        (fun j => (ps j).1, H, LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2))
    let μIdeal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
        (PMF.uniformOfFintype (BitString L)).map fun u => (fun j => (ps j).1, H, u)
    dist μReal μIdeal < 1 / 3 := by
  classical
  dsimp only
  set W := t * m + t * r
  set joint := edJoint f₀ f₁
  set h := PMF.conditionalEntropy joint
  have hh_ge : (r : ℝ) - 1 / 10 ≤ h := by
    dsimp only [h, joint]; rw [conditionalEntropy_edJoint]; linarith
  let ε : ℝ := (t : ℝ) / 8
  let marg : PMF (Fin t → BitString m) := PMF.pi fun _ : Fin t => joint.map Prod.fst
  let cond (y₁ : Fin t → BitString m) : PMF (Fin t → BitString m × BitString r) :=
    PMF.pi fun j : Fin t => PMF.conditionalSnd joint (y₁ j)
  have hpi_factor : (PMF.pi fun _ : Fin t => joint) =
      marg.bind fun y₁ => (cond y₁).map fun ss => fun j => (y₁ j, ss j) := by
    ext ps
    rw [PMF.bind_apply, tsum_eq_single (fun j => (ps j).1)]
    · rw [PMF.map_apply, tsum_eq_single (fun j => (ps j).2)]
      · simp only [↓reduceIte, marg, cond, PMF.pi_apply, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact (PMF.marginal_mul_conditionalSnd joint (ps j).1 (ps j).2).symm
      · intro ss hss
        split_ifs with heq
        · exact False.elim (hss (funext fun j =>
            by have := congrFun heq j; exact (Prod.mk.inj this).2.symm))
        · rfl
    · intro y₁ hy₁
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right (marg y₁) (tsum_eq_zero_iff.mpr fun a => ?_)
      split_ifs with heq
      · exact False.elim (hy₁ (funext fun j =>
          by have := congrFun heq j; exact (Prod.mk.inj this).1.symm))
      · rfl
  let seedDist : PMF (BitString (L * W)) := PMF.uniformOfFintype (BitString (L * W))
  let hashFn (H : BitString (L * W)) (ss : Fin t → BitString m × BitString r) : BitString L :=
    LinearHash.hash (blocksEquiv H) (packSecret ss)
  have h2u : IsTwoUniversal seedDist hashFn := by
    have hflat := LinearHash.isTwoUniversal_flat W L
    intro x y hxy
    exact hflat (packSecret x) (packSecret y) (fun heq => hxy (packSecret_injective heq))
  let realAt (y₁ : Fin t → BitString m) : PMF (BitString (L * W) × BitString L) :=
    seededHash seedDist (cond y₁) hashFn
  let idealAt : PMF (BitString (L * W) × BitString L) :=
    seedDist.bind fun H => (PMF.uniformOfFintype (BitString L)).map (H, ·)
  have hReal_eq :
      ((PMF.pi fun _ : Fin t => joint).bind fun ps =>
        (PMF.uniformOfFintype (BitString (L * W))).map fun H =>
          (fun j => (ps j).1, H, LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2))) =
      marg.bind fun y₁ => (realAt y₁).map (y₁, ·) := by
    rw [hpi_factor]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      realAt, seededHash, seedDist, hashFn]
    refine congrArg (PMF.bind marg) (funext fun y₁ => ?_)
    simp_rw [PMF.map]
    rw [PMF.bind_comm]
    rfl
  have hIdeal_eq :
      ((PMF.pi fun _ : Fin t => joint).bind fun ps =>
        (PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
          (PMF.uniformOfFintype (BitString L)).map fun u => (fun j => (ps j).1, H, u)) =
      marg.bind fun y₁ => idealAt.map (y₁, ·) := by
    rw [hpi_factor]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      idealAt, seedDist, PMF.bind_const]
  rw [hReal_eq, hIdeal_eq]
  let E_lo (y₁ : Fin t → BitString m) : Set (Fin t → BitString m × BitString r) :=
    { ss | (∀ j, (y₁ j, ss j) ∈ joint.support) ∧
      (t : ℝ) * h - ε ≤ ∑ j : Fin t, PMF.surprisal (PMF.conditionalSnd joint (y₁ j)) (ss j) }
  let δ (y₁ : Fin t → BitString m) : ℝ := ((cond y₁).toOuterMeasure (E_lo y₁)ᶜ).toReal
  have hE_avg : ∑ y₁ : Fin t → BitString m, (marg y₁).toReal * δ y₁ ≤ 1 / 100 := by
    let Eglob : Set (Fin t → BitString m × (BitString m × BitString r)) :=
      { ps | (∀ j, ps j ∈ joint.support) ∧
        (t : ℝ) * h - ε ≤ ∑ j : Fin t, PMF.surprisal (PMF.conditionalSnd joint (ps j).1) (ps j).2 }
    have havg_eq : ∑ y₁ : Fin t → BitString m, (marg y₁).toReal * δ y₁ =
        ((PMF.pi fun _ : Fin t => joint).toOuterMeasure Eglobᶜ).toReal := by
      rw [hpi_factor, PMF.toOuterMeasure_bind_toReal]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      congr 1
      rw [PMF.toOuterMeasure_map_apply]
      rfl
    rw [havg_eq]
    let Esm : Set (Fin t → BitString m × (BitString m × BitString r)) :=
      { ps | ∑ j : Fin t, PMF.surprisal (PMF.conditionalSnd joint (ps j).1) (ps j).2 ≤
        (t : ℝ) * h - ε }
    have hconc := PMF.pi_sum_le_mean_sub (p := fun _ : Fin t => joint)
      (score := fun _ pair => PMF.surprisal (PMF.conditionalSnd joint pair.1) pair.2)
      (bound := ((2 * r : ℕ) : ℝ)) (ε := ε) (by positivity)
      (fun _ pair hpair => ⟨PMF.surprisal_nonneg _ _, PMF.surprisal_le_of_mass_ge _ _
        ((edJoint_mass_ge f₀ f₁ pair hpair).trans
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.apply_le_conditionalSnd joint _ _)))⟩)
      (by positivity)
    have hmean : ∑ _j : Fin t, ∑ pair : BitString m × (BitString m × BitString r),
        (joint pair).toReal * PMF.surprisal (PMF.conditionalSnd joint pair.1) pair.2 =
        (t : ℝ) * h := by
      simp_rw [← PMF.conditionalEntropy_eq_sum_surprisal]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hmean, Fintype.card_fin] at hconc
    have hmeas_le : (PMF.pi fun _ : Fin t => joint).toOuterMeasure Eglobᶜ ≤
        (PMF.pi fun _ : Fin t => joint).toOuterMeasure Esm := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_le_sum fun ps _ => ?_
      by_cases hsupp : ∀ j, ps j ∈ joint.support
      · by_cases hps : ps ∈ Eglobᶜ
        · have hsm : ps ∈ Esm := by
            have hnot : ¬ ((∀ j, ps j ∈ joint.support) ∧
                (t : ℝ) * h - ε ≤ ∑ j : Fin t,
                  PMF.surprisal (PMF.conditionalSnd joint (ps j).1) (ps j).2) := hps
            push Not at hnot
            exact (hnot hsupp).le
          simp [Set.indicator, hps, hsm]
        · simp [Set.indicator, hps]
      · push Not at hsupp
        obtain ⟨j, hj⟩ := hsupp
        have hzero : (PMF.pi fun _ : Fin t => joint) ps = 0 := by
          rw [PMF.pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [PMF.mem_support_iff] using hj)
        simp [Set.indicator, hzero]
    have hexp : Real.exp (-2 * ε ^ 2 / ((t : ℝ) * ((2 * r : ℕ) : ℝ) ^ 2)) ≤ 1 / 100 := by
      refine (Real.exp_le_exp.mpr ?_).trans exp_neg_eight_le
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hden_pos : (0 : ℝ) < (t : ℝ) * ((2 * r : ℕ) : ℝ) ^ 2 := by positivity
      rw [div_le_iff₀ hden_pos]
      have htR : 1024 * (r : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast ht_ge_r
      dsimp only [ε]; push_cast
      nlinarith only [htR, sq_nonneg (r : ℝ), ht_pos]
    exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmeas_le).trans (hconc.trans hexp)
  have hpt : ∀ y₁ : Fin t → BitString m, dist (realAt y₁) idealAt ≤ 2 * δ y₁ + 1 / 100 := by
    intro y₁
    by_cases hδ : 1 / 2 ≤ δ y₁
    · linarith [PMF.dist_le_one (realAt y₁) idealAt]
    · have hδ_lt : δ y₁ < 1 / 2 := lt_of_not_ge hδ
      have hcomp := PMF.toOuterMeasure_toReal_add_compl (cond y₁) (E_lo y₁)
      have hE_gt : (1 / 2 : ℝ) < ((cond y₁).toOuterMeasure (E_lo y₁)).toReal := by
        dsimp only [δ] at hδ_lt; linarith
      have hE_pos : ∃ ss ∈ E_lo y₁, ss ∈ (cond y₁).support :=
        (PMF.toOuterMeasure_toReal_pos_iff (cond y₁) (E_lo y₁)).mp (by linarith)
      let cFilt := (cond y₁).filter (E_lo y₁) hE_pos
      have hmass_le : ∀ ss, (cFilt ss).toReal ≤ 2 * (2 : ℝ) ^ (-((t : ℝ) * h - ε)) := by
        intro ss
        rw [PMF.filter_apply_toReal]
        by_cases hss : ss ∈ E_lo y₁
        · simp only [hss, ↓reduceIte]
          have hcond_le : (cond y₁ ss).toReal ≤ (2 : ℝ) ^ (-((t : ℝ) * h - ε)) := by
            have hprod_eq : (cond y₁ ss).toReal =
                ∏ j : Fin t, (PMF.conditionalSnd joint (y₁ j) (ss j)).toReal := by
              dsimp only [cond]; rw [PMF.pi_apply, ENNReal.toReal_prod]
            rw [hprod_eq]
            have hpow : ∏ j : Fin t, (PMF.conditionalSnd joint (y₁ j) (ss j)).toReal =
                (2 : ℝ) ^ (-∑ j : Fin t,
                  PMF.surprisal (PMF.conditionalSnd joint (y₁ j)) (ss j)) := by
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.prod_inv_distrib]
              refine Finset.prod_congr rfl fun j _ => ?_
              have hj_supp : (y₁ j, ss j) ∈ joint.support := hss.1 j
              have hpos : 0 < (PMF.conditionalSnd joint (y₁ j) (ss j)).toReal :=
                (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hj_supp)
                  (PMF.apply_ne_top _ _)).trans_le
                  (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                    (PMF.apply_le_conditionalSnd joint _ _))
              rw [PMF.surprisal, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
                Real.rpow_logb (by norm_num) (by norm_num) hpos]
            rw [hpow]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hss.2)
          rw [div_le_iff₀ (by linarith)]
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-((t : ℝ) * h - ε)) by positivity]
        · simp only [hss, ↓reduceIte]; positivity
      have hlhl := h2u.leftover_hash_of_mass_le cFilt hmass_le
      have hlhl_le : Real.sqrt ((Fintype.card (BitString L) : ℝ) *
          (2 * (2 : ℝ) ^ (-((t : ℝ) * h - ε)))) / 2 ≤ 1 / 100 := by
        have hcard : (Fintype.card (BitString L) : ℝ) = (2 : ℝ) ^ (L : ℝ) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Real.rpow_natCast]
          push_cast; rfl
        rw [hcard]
        have hprod_le : (2 : ℝ) ^ (L : ℝ) * (2 * (2 : ℝ) ^ (-((t : ℝ) * h - ε))) ≤ 1 / 2500 := by
          have hexp : (L : ℝ) + 1 - ((t : ℝ) * h - ε) ≤ -(16 : ℝ) := by
            have htR : (4096 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
            dsimp only [ε]; nlinarith only [hh_ge, hL_eq, htR]
          have heq : (2 : ℝ) ^ (L : ℝ) * (2 * (2 : ℝ) ^ (-((t : ℝ) * h - ε))) =
              (2 : ℝ) ^ ((L : ℝ) + 1 - ((t : ℝ) * h - ε)) := by
            calc (2 : ℝ) ^ (L : ℝ) * (2 * (2 : ℝ) ^ (-((t : ℝ) * h - ε)))
                = (2 : ℝ) ^ (L : ℝ) * ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((t : ℝ) * h - ε))) := by
                    rw [Real.rpow_one]
              _ = (2 : ℝ) ^ ((L : ℝ) + 1 - ((t : ℝ) * h - ε)) := by
                    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
                      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                    congr 1
          rw [heq]
          calc (2 : ℝ) ^ ((L : ℝ) + 1 - ((t : ℝ) * h - ε))
              ≤ (2 : ℝ) ^ (-(16 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            _ ≤ 1 / 2500 := by norm_num
        have hsq : Real.sqrt ((2 : ℝ) ^ (L : ℝ) * (2 * (2 : ℝ) ^ (-((t : ℝ) * h - ε)))) ≤
            1 / 50 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 50)]
          exact Real.sqrt_le_sqrt (by linarith)
        linarith
      have hdp : dist (realAt y₁) (seededHash seedDist cFilt hashFn) ≤ δ y₁ := by
        have h1 : dist (seededHash seedDist (cond y₁) hashFn) (seededHash seedDist cFilt hashFn) ≤
            dist (cond y₁) cFilt := by
          dsimp only [seededHash]
          simp_rw [PMF.map]
          rw [PMF.bind_comm seedDist (cond y₁), PMF.bind_comm seedDist cFilt]
          exact PMF.dist_bind_le (cond y₁) cFilt _
        rw [PMF.dist_filter] at h1
        exact h1
      have htri := dist_triangle (realAt y₁) (seededHash seedDist cFilt hashFn) idealAt
      have hδ_nn : 0 ≤ δ y₁ := ENNReal.toReal_nonneg
      linarith
  have havg : dist (marg.bind fun y₁ => (realAt y₁).map (y₁, ·))
      (marg.bind fun y₁ => idealAt.map (y₁, ·)) =
      ∑ y₁ : Fin t → BitString m, (marg y₁).toReal * dist (realAt y₁) idealAt :=
    PMF.dist_bind_pair marg realAt (fun _ => idealAt)
  have hsum_le : ∑ y₁ : Fin t → BitString m, (marg y₁).toReal * dist (realAt y₁) idealAt ≤
      2 * (∑ y₁ : Fin t → BitString m, (marg y₁).toReal * δ y₁) + 1 / 100 := by
    calc ∑ y₁ : Fin t → BitString m, (marg y₁).toReal * dist (realAt y₁) idealAt
        ≤ ∑ y₁ : Fin t → BitString m, (marg y₁).toReal * (2 * δ y₁ + 1 / 100) :=
          Finset.sum_le_sum fun y₁ _ => mul_le_mul_of_nonneg_left (hpt y₁) ENNReal.toReal_nonneg
      _ = 2 * (∑ y₁ : Fin t → BitString m, (marg y₁).toReal * δ y₁) +
          (∑ y₁ : Fin t → BitString m, (marg y₁).toReal) * (1 / 100) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 2 * (∑ y₁ : Fin t → BitString m, (marg y₁).toReal * δ y₁) + 1 / 100 := by
          rw [PMF.sum_toReal, one_mul]
  linarith

/-- **NO case of the single-shot reduction**: if `H(f₁) - H(f₀) ≤ 1/10`, then per-observation
filtering + Leftover Hash Lemma bounds the statistical distance strictly below `1/3`. -/
theorem dist_edHash_close {r m : ℕ} (hr : 1 ≤ r) (f₀ f₁ : BitString r → BitString m)
    (hgap : PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₁) -
      PMF.entropy ((PMF.uniformOfFintype (BitString r)).map f₀) ≤ 1 / 10) :
    let t := edCopyCount r
    let L := edHashLen r
    let W := t * m + t * r
    let μReal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).map fun H =>
        (fun j => (ps j).1, H, LinearHash.hash (blocksEquiv H) (packSecret fun j => (ps j).2))
    let μIdeal := (PMF.pi fun _ : Fin t => edJoint f₀ f₁).bind fun ps =>
      (PMF.uniformOfFintype (BitString (L * W))).bind fun H =>
        (PMF.uniformOfFintype (BitString L)).map fun u => (fun j => (ps j).1, H, u)
    dist μReal μIdeal < 1 / 3 := by
  obtain ⟨ht_ge, ht_ge_r, hL_eq⟩ := edParams_spec hr
  exact dist_edHash_close_aux hr ht_ge ht_ge_r hL_eq f₀ f₁ hgap

end CslibFrontier.Computability.Complexity.SZK
