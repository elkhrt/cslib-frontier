module

public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Smooth Min-Entropy, Heavy-Set Characterizations, and Seedless Condensers

This module defines smooth min-entropy for finite probability mass functions via excess probability
mass above a threshold, proves exact attainment on finite domains, establishes convexity under
mixtures and equivalence with statistical closeness to high-min-entropy sources, and proves the
bidirectional heavy-set characterizations relating smooth min-entropy to small sets of large
probability mass. It also defines seedless extractors and seedless condensers for families of
distributions.

## Main definitions

* `CslibFrontier.Probability.excessMass`: excess probability mass above a threshold `t`.
* `CslibFrontier.Probability.smoothMinEntropy`: `ε`-smooth min-entropy of a finite `PMF`.
* `CslibFrontier.Probability.IsSeedlessExtractor`: seedless extractor predicate for a source family.
* `CslibFrontier.Probability.IsSeedlessCondenser`: seedless condenser predicate for a source family.

## Main results

* `CslibFrontier.Probability.exists_dist_le_and_minEntropy_eq_smoothMinEntropy`: exact attainment
  of smooth min-entropy on finite types.
* `CslibFrontier.Probability.le_smoothMinEntropy_iff`: exact lower-bound characterization.
* `CslibFrontier.Probability.le_smoothMinEntropy_bind`: convexity of smooth min-entropy under
  mixtures.
* `CslibFrontier.Probability.smoothMinEntropy_le_of_heavy_set`: upper bound on smooth min-entropy
  from a heavy set.
* `CslibFrontier.Probability.exists_heavy_set_of_smoothMinEntropy_lt`: existence of a small heavy
  set whenever smooth min-entropy is strictly below a threshold.
-/

public section

namespace CslibFrontier.Probability

open Cslib Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal NNReal

section SmoothMinEntropy

variable {α β : Type*}

/-- Excess probability mass of `p` above threshold `t`: `∑ a, max ((p a).toReal - t) 0`. -/
noncomputable def excessMass [Fintype α] (p : PMF α) (t : ℝ) : ℝ :=
  ∑ a : α, max ((p a).toReal - t) 0

/-- Excess mass is nonnegative. -/
theorem excessMass_nonneg [Fintype α] (p : PMF α) (t : ℝ) : 0 ≤ excessMass p t :=
  sum_nonneg fun _ _ => le_max_right _ _

/-- Excess mass is antitone in the threshold `t`. -/
theorem excessMass_antitone [Fintype α] (p : PMF α) : Antitone (excessMass p) := by
  intro t₁ t₂ ht
  exact sum_le_sum fun a _ => max_le_max_right 0 (by linarith)

/-- Excess mass is continuous in the threshold `t`. -/
@[fun_prop]
theorem continuous_excessMass [Fintype α] (p : PMF α) : Continuous (excessMass p) := by
  classical
  change Continuous fun t => ∑ a ∈ (univ : Finset α), max ((p a).toReal - t) 0
  induction (univ : Finset α) using Finset.induction_on with
  | empty => simp only [sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact ((continuous_const.sub continuous_id).max continuous_const).add ih

/-- Any distribution bounded pointwise by `t` is at statistical distance at least `excessMass p t`
from `p`. -/
theorem excessMass_le_dist_of_forall_le [Fintype α] (p q : PMF α) {t : ℝ}
    (hq : ∀ a, (q a).toReal ≤ t) : excessMass p t ≤ dist p q := by
  classical
  rw [excessMass, dist_eq_sum_filter_lt, sum_filter]
  refine sum_le_sum fun a _ => ?_
  by_cases hlt : (q a).toReal < (p a).toReal
  · simp only [hlt, ↓reduceIte]
    exact max_le (by linarith [hq a]) (by linarith)
  · simp only [hlt, ↓reduceIte]
    have hpt : (p a).toReal ≤ t := (not_lt.mp hlt).trans (hq a)
    exact max_le (by linarith) le_rfl

/-- Whenever `0 < t` and `1 ≤ |α| * t`, there exists a distribution `q` bounded pointwise by `t`
within statistical distance `excessMass p t` of `p`. -/
theorem exists_pmf_le_and_dist_le_excessMass [Fintype α] (p : PMF α) {t : ℝ}
    (ht : 0 < t) (hcard : 1 ≤ (Fintype.card α : ℝ) * t) :
    ∃ q : PMF α, (∀ a, (q a).toReal ≤ t) ∧ dist p q ≤ excessMass p t := by
  classical
  let w : α → ℝ := fun a => min (p a).toReal t
  let s : α → ℝ := fun a => t - w a
  have hw_nonneg (a : α) : 0 ≤ w a := le_min ENNReal.toReal_nonneg ht.le
  have hw_le (a : α) : w a ≤ t := min_le_right _ _
  have hs_nonneg (a : α) : 0 ≤ s a := sub_nonneg.mpr (hw_le a)
  have hsplit (a : α) : w a + max ((p a).toReal - t) 0 = (p a).toReal := by
    dsimp only [w]
    rcases le_total (p a).toReal t with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [min_eq_right h, max_eq_left (by linarith), add_sub_cancel]
  have hw_sum : ∑ a, w a + excessMass p t = 1 := by
    rw [excessMass, ← sum_add_distrib]
    simpa only [hsplit] using sum_toReal p
  have hs_sum : ∑ a, s a = (Fintype.card α : ℝ) * t - 1 + excessMass p t := by
    have : ∑ a, s a = (Fintype.card α : ℝ) * t - ∑ a, w a := by
      simp only [s, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    linarith
  rcases (excessMass_nonneg p t).eq_or_lt with hzero | hpos
  · refine ⟨p, fun a => ?_, by rw [dist_self, ← hzero]⟩
    have hterm : max ((p a).toReal - t) 0 = 0 := by
      have hle := Finset.single_le_sum (f := fun b => max ((p b).toReal - t) 0)
        (fun _ _ => le_max_right _ _) (mem_univ a)
      rw [excessMass] at hzero
      linarith [le_max_right ((p a).toReal - t) 0]
    linarith [le_max_left ((p a).toReal - t) 0]
  · have hs_pos : 0 < ∑ a, s a := by linarith
    set r : ℝ := excessMass p t / ∑ a, s a
    have hr0 : 0 ≤ r := div_nonneg hpos.le hs_pos.le
    have hr1 : r ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
    let qval : α → ℝ := fun a => w a + r * s a
    have hqval_nonneg (a : α) : 0 ≤ qval a := by
      have := hw_nonneg a; have := hs_nonneg a; positivity
    have hqval_le (a : α) : qval a ≤ t := by
      dsimp only [qval, s]
      nlinarith [hs_nonneg a]
    have hqval_sum : ∑ a, qval a = 1 := by
      simp only [qval, sum_add_distrib, ← mul_sum, r]
      rw [div_mul_cancel₀ _ hs_pos.ne']
      linarith
    let q : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (qval a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hqval_nonneg a, hqval_sum, ENNReal.ofReal_one])
    have hq_toReal (a : α) : (q a).toReal = qval a := by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hqval_nonneg a)]
    refine ⟨q, fun a => (hq_toReal a).le.trans (hqval_le a), ?_⟩
    rw [dist_eq_sum_filter_lt, excessMass, sum_filter]
    refine sum_le_sum fun a _ => ?_
    by_cases hlt : (q a).toReal < (p a).toReal
    · simp only [hlt, ↓reduceIte]
      rw [hq_toReal] at hlt ⊢
      have hwt : t < (p a).toReal := by
        by_contra hle
        push Not at hle
        have hwa : w a = (p a).toReal := min_eq_left hle
        have : (p a).toReal ≤ qval a := by
          dsimp only [qval]; rw [hwa]; nlinarith [hs_nonneg a]
        linarith
      have hwa : w a = t := min_eq_right hwt.le
      have hsa : s a = 0 := by simp [s, hwa]
      have hqa : qval a = t := by simp [qval, hwa, hsa]
      rw [hqa, max_eq_left (by linarith)]
    · simp only [hlt, ↓reduceIte]
      exact le_max_right _ _

/-- **Smooth min-entropy** `H_∞^ε(p)`: the supremum (attained as a maximum for `ε ≥ 0` on finite
types) of `minEntropy q` over all distributions `q` within statistical distance `ε` of `p`. -/
noncomputable def smoothMinEntropy [Fintype α] (p : PMF α) (ε : ℝ) : ℝ :=
  sSup {k : ℝ | ∃ q : PMF α, dist p q ≤ ε ∧ k ≤ minEntropy q}

private theorem smoothMinEntropy_set_bddAbove [Fintype α] (p : PMF α) (ε : ℝ) :
    BddAbove {k : ℝ | ∃ q : PMF α, dist p q ≤ ε ∧ k ≤ minEntropy q} :=
  ⟨Real.logb 2 (Fintype.card α), by
    rintro k ⟨q, -, hq⟩
    exact hq.trans (minEntropy_le_logb_card q)⟩

private theorem smoothMinEntropy_set_nonempty [Fintype α] (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) :
    ({k : ℝ | ∃ q : PMF α, dist p q ≤ ε ∧ k ≤ minEntropy q}).Nonempty :=
  ⟨0, p, by simpa using hε, minEntropy_nonneg p⟩

/-- Smooth min-entropy is nonnegative when `0 ≤ ε`. -/
theorem smoothMinEntropy_nonneg [Fintype α] (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ smoothMinEntropy p ε :=
  le_csSup (smoothMinEntropy_set_bddAbove p ε) ⟨p, by simpa using hε, minEntropy_nonneg p⟩

/-- Smooth min-entropy is at most `log₂ |α|` when `0 ≤ ε`. -/
theorem smoothMinEntropy_le_logb_card [Fintype α] (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) :
    smoothMinEntropy p ε ≤ Real.logb 2 (Fintype.card α) :=
  csSup_le (smoothMinEntropy_set_nonempty p hε) fun _ ⟨q, _, hq⟩ =>
    hq.trans (minEntropy_le_logb_card q)

/-- Smooth min-entropy is at least exact min-entropy when `0 ≤ ε`. -/
theorem minEntropy_le_smoothMinEntropy [Fintype α] (p : PMF α) {ε : ℝ} (hε : 0 ≤ ε) :
    minEntropy p ≤ smoothMinEntropy p ε :=
  le_csSup (smoothMinEntropy_set_bddAbove p ε) ⟨p, by simpa using hε, le_rfl⟩

/-- Smooth min-entropy is attained on a finite type: for every `ε ≥ 0`, there is a distribution `q`
within statistical distance `ε` of `p` achieving `minEntropy q = smoothMinEntropy p ε`. -/
theorem exists_dist_le_and_minEntropy_eq_smoothMinEntropy [Fintype α] (p : PMF α)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ q : PMF α, dist p q ≤ ε ∧ smoothMinEntropy p ε = minEntropy q := by
  have hne : Nonempty α := ⟨p.support_nonempty.choose⟩
  set kStar := smoothMinEntropy p ε
  have hkStar_le : kStar ≤ Real.logb 2 (Fintype.card α) := smoothMinEntropy_le_logb_card p hε
  have hcard_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hexcess : excessMass p (2 ^ (-kStar)) ≤ ε := by
    have hcont : Continuous (fun k : ℝ => excessMass p ((2 : ℝ) ^ (-k))) :=
      (continuous_excessMass p).comp
        (continuous_const.rpow continuous_neg (fun _ => Or.inl two_ne_zero))
    have hseq : ∀ n : ℕ, ∃ k : ℝ, kStar - 1 / ((n : ℝ) + 1) < k ∧ k ≤ kStar ∧
        excessMass p ((2 : ℝ) ^ (-k)) ≤ ε := by
      intro n
      have hlt : kStar - 1 / ((n : ℝ) + 1) < kStar := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨k, ⟨q, hdist, hq⟩, hkl⟩ :=
        exists_lt_of_lt_csSup (smoothMinEntropy_set_nonempty p hε) hlt
      refine ⟨k, hkl, le_csSup (smoothMinEntropy_set_bddAbove p ε) ⟨q, hdist, hq⟩, ?_⟩
      exact (excessMass_le_dist_of_forall_le p q ((le_minEntropy_iff q).mp hq)).trans hdist
    choose u hu_gt hu_le hu_ex using hseq
    have htend_low : Filter.Tendsto (fun n : ℕ => kStar - 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds kStar) := by
      have hsub : Filter.Tendsto (fun n : ℕ => kStar - 1 / ((n : ℝ) + 1))
          Filter.atTop (nhds (kStar - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using hsub
    have htend_u : Filter.Tendsto u Filter.atTop (nhds kStar) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds
        (Filter.Eventually.of_forall fun n => (hu_gt n).le)
        (Filter.Eventually.of_forall hu_le)
    exact le_of_tendsto ((hcont.tendsto kStar).comp htend_u) (Filter.Eventually.of_forall hu_ex)
  have hcard_mul : 1 ≤ (Fintype.card α : ℝ) * (2 : ℝ) ^ (-kStar) := by
    have h1 : (2 : ℝ) ^ (-Real.logb 2 (Fintype.card α)) ≤ (2 : ℝ) ^ (-kStar) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hkStar_le)
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hcard_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hcard_pos.le
    rwa [mul_inv_cancel₀ hcard_pos.ne'] at h2
  obtain ⟨q, hq_le, hq_dist⟩ :=
    exists_pmf_le_and_dist_le_excessMass p (by positivity) hcard_mul
  have hk_le_q : kStar ≤ minEntropy q := (le_minEntropy_iff q).mpr hq_le
  have hq_le_k : minEntropy q ≤ kStar :=
    le_csSup (smoothMinEntropy_set_bddAbove p ε) ⟨q, hq_dist.trans hexcess, le_rfl⟩
  exact ⟨q, hq_dist.trans hexcess, le_antisymm hk_le_q hq_le_k⟩

/-- Exact characterization of smooth min-entropy lower bounds for `0 ≤ ε`. -/
theorem le_smoothMinEntropy_iff [Fintype α] (p : PMF α) {ε k : ℝ} (hε : 0 ≤ ε) :
    k ≤ smoothMinEntropy p ε ↔ ∃ q : PMF α, dist p q ≤ ε ∧ k ≤ minEntropy q := by
  constructor
  · intro hk
    obtain ⟨q, hdist, hq⟩ := exists_dist_le_and_minEntropy_eq_smoothMinEntropy p hε
    exact ⟨q, hdist, hq ▸ hk⟩
  · rintro ⟨q, hdist, hq⟩
    exact le_csSup (smoothMinEntropy_set_bddAbove p ε) ⟨q, hdist, hq⟩

/-- Smooth min-entropy at `ε = 0` coincides with exact min-entropy. -/
@[simp]
theorem smoothMinEntropy_zero [Fintype α] (p : PMF α) :
    smoothMinEntropy p 0 = minEntropy p := by
  apply le_antisymm
  · obtain ⟨q, hdist, hq⟩ := exists_dist_le_and_minEntropy_eq_smoothMinEntropy p le_rfl
    have hpq : p = q := dist_le_zero.mp hdist
    rw [hq, hpq]
  · exact minEntropy_le_smoothMinEntropy p le_rfl

/-- Smooth min-entropy is monotone in the smoothing parameter `ε`. -/
theorem smoothMinEntropy_mono [Fintype α] (p : PMF α) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (h : ε₁ ≤ ε₂) : smoothMinEntropy p ε₁ ≤ smoothMinEntropy p ε₂ := by
  rw [le_smoothMinEntropy_iff p (hε₁.trans h)]
  obtain ⟨q, hdist, hq⟩ := exists_dist_le_and_minEntropy_eq_smoothMinEntropy p hε₁
  exact ⟨q, hdist.trans h, hq.le⟩

/-- For `ε ≥ 1`, every distribution on a finite nonempty type has smooth min-entropy `log₂ |α|`. -/
theorem smoothMinEntropy_eq_logb_card_of_one_le [Fintype α] [Nonempty α] (p : PMF α)
    {ε : ℝ} (hε : 1 ≤ ε) : smoothMinEntropy p ε = Real.logb 2 (Fintype.card α) := by
  apply le_antisymm (smoothMinEntropy_le_logb_card p (by linarith))
  rw [le_smoothMinEntropy_iff p (by linarith)]
  exact ⟨PMF.uniformOfFintype α, (dist_le_one p _).trans hε, minEntropy_uniformOfFintype.ge⟩

/-- **Convexity of smooth min-entropy**: if every component `f b` of a mixture `μ.bind f` has
`ε`-smooth min-entropy at least `k`, so does the mixture `μ.bind f`. -/
theorem le_smoothMinEntropy_bind [Fintype α] [Finite β] (μ : PMF β) (f : β → PMF α)
    {ε k : ℝ} (hε : 0 ≤ ε) (h : ∀ b ∈ μ.support, k ≤ smoothMinEntropy (f b) ε) :
    k ≤ smoothMinEntropy (μ.bind f) ε := by
  classical
  let _ := Fintype.ofFinite β
  have hchoice : ∀ b : β, ∃ q : PMF α, (b ∈ μ.support → dist (f b) q ≤ ε ∧ k ≤ minEntropy q) := by
    intro b
    by_cases hb : b ∈ μ.support
    · obtain ⟨q, hd, hk⟩ := (le_smoothMinEntropy_iff (f b) hε).mp (h b hb)
      exact ⟨q, fun _ => ⟨hd, hk⟩⟩
    · exact ⟨f b, fun habs => absurd habs hb⟩
  choose g hg using hchoice
  rw [le_smoothMinEntropy_iff (μ.bind f) hε]
  refine ⟨μ.bind g, ?_, le_minEntropy_bind μ g fun b hb => (hg b hb).2⟩
  rw [dist_eq]
  have hbound : ∑ a : α, |((μ.bind f) a).toReal - ((μ.bind g) a).toReal| ≤
      ∑ b : β, (μ b).toReal * ∑ a : α, |((f b) a).toReal - ((g b) a).toReal| := by
    calc ∑ a : α, |((μ.bind f) a).toReal - ((μ.bind g) a).toReal|
        = ∑ a : α, |∑ b : β, (μ b).toReal * (((f b) a).toReal - ((g b) a).toReal)| := by
          refine sum_congr rfl fun a _ => ?_
          rw [bind_apply_toReal, bind_apply_toReal, ← sum_sub_distrib]
          exact congrArg abs (sum_congr rfl fun b _ => by ring)
      _ ≤ ∑ a : α, ∑ b : β, |(μ b).toReal * (((f b) a).toReal - ((g b) a).toReal)| :=
          sum_le_sum fun a _ => abs_sum_le_sum_abs _ _
      _ = ∑ b : β, (μ b).toReal * ∑ a : α, |((f b) a).toReal - ((g b) a).toReal| := by
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have hdiv : (∑ a : α, |((μ.bind f) a).toReal - ((μ.bind g) a).toReal|) / 2 ≤
      ∑ b : β, (μ b).toReal * dist (f b) (g b) := by
    calc _ ≤ (∑ b : β, (μ b).toReal * ∑ a : α, |((f b) a).toReal - ((g b) a).toReal|) / 2 :=
            div_le_div_of_nonneg_right hbound zero_le_two
      _ = ∑ b : β, (μ b).toReal * dist (f b) (g b) := by
            rw [sum_div]
            refine sum_congr rfl fun b _ => by rw [dist_eq]; ring
  refine hdiv.trans ?_
  calc ∑ b : β, (μ b).toReal * dist (f b) (g b)
      ≤ ∑ b : β, (μ b).toReal * ε := by
        refine sum_le_sum fun b _ => ?_
        by_cases hb : b ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (hg b hb).1 ENNReal.toReal_nonneg
        · simp [(μ.apply_eq_zero_iff b).mpr hb]
    _ = ε := by rw [← sum_mul, sum_toReal, one_mul]

/-- Relabeling by an injective map preserves smooth min-entropy. -/
theorem smoothMinEntropy_map_le_of_injOn_eq [Fintype α] [Fintype β] (p : PMF α) (f : α → β)
    (hf : Function.Injective f) {ε : ℝ} (hε : 0 ≤ ε) :
    smoothMinEntropy p ε ≤ smoothMinEntropy (p.map f) ε := by
  rw [le_smoothMinEntropy_iff (p.map f) hε]
  obtain ⟨q, hdist, hq⟩ := exists_dist_le_and_minEntropy_eq_smoothMinEntropy p hε
  refine ⟨q.map f, (dist_map_le p q f).trans hdist, ?_⟩
  exact le_minEntropy_map_of_injOn q (hf.injOn) hq.le

/-- Equivalence between `IsSource` and smooth min-entropy lower bounds. -/
theorem isSource_iff_le_smoothMinEntropy [Fintype α] (p : PMF α) {k : ℝ} {ε : ℝ≥0} :
    IsSource p k ε ↔ k ≤ smoothMinEntropy p (ε : ℝ) := by
  rw [le_smoothMinEntropy_iff p ε.coe_nonneg]
  exact ⟨fun ⟨q, hq, hd⟩ => ⟨q, hd, hq⟩, fun ⟨q, hd, hq⟩ => ⟨q, hq, hd⟩⟩

/-- **Heavy-set upper bound on smooth min-entropy**: if `X` lands in a finite set `S` with
probability at least `p` and `0 ≤ ε < p`, then `smoothMinEntropy X ε ≤ log₂ (|S| / (p - ε))`. -/
theorem smoothMinEntropy_le_of_heavy_set [Fintype α] (X : PMF α) (S : Finset α)
    {p ε : ℝ} (hε0 : 0 ≤ ε) (hεp : ε < p)
    (hS : p ≤ (X.toOuterMeasure (S : Set α)).toReal) :
    smoothMinEntropy X ε ≤ Real.logb 2 ((S.card : ℝ) / (p - ε)) := by
  classical
  have hpe : 0 < p - ε := sub_pos.mpr hεp
  have hS_pos : (0 : ℝ) < S.card := by
    by_contra hle
    push Not at hle
    have hcard0 : S.card = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard0
    have hemp : X.toOuterMeasure (S : Set α) = 0 := by simp [hSe]
    rw [hemp, ENNReal.toReal_zero] at hS
    linarith
  obtain ⟨Y, hdist, hY⟩ := exists_dist_le_and_minEntropy_eq_smoothMinEntropy X hε0
  rw [hY]
  by_contra hgt
  push Not at hgt
  have hmass : ∀ a ∈ S, (Y a).toReal ≤ 2 ^ (-minEntropy Y) := fun a _ =>
    toReal_apply_le_rpow_neg_minEntropy Y a
  have hYS : (Y.toOuterMeasure (S : Set α)).toReal ≤ (S.card : ℝ) * 2 ^ (-minEntropy Y) := by
    calc (Y.toOuterMeasure (S : Set α)).toReal
        = ∑ a ∈ S, (Y a).toReal := by
          rw [toOuterMeasure_apply_toReal]
          symm
          refine Eq.trans ?_ (Finset.sum_subset (subset_univ S) fun a _ ha => by
            have ha' : a ∉ (S : Set α) := ha
            simp only [ha', ↓reduceIte])
          exact Finset.sum_congr rfl fun a ha => by
            have ha' : a ∈ (S : Set α) := ha
            simp only [ha', ↓reduceIte]
      _ ≤ ∑ _a ∈ S, (2 : ℝ) ^ (-minEntropy Y) := sum_le_sum fun a ha => hmass a ha
      _ = (S.card : ℝ) * (2 : ℝ) ^ (-minEntropy Y) := by simp
  have hpow : (2 : ℝ) ^ (-minEntropy Y) < (p - ε) / (S.card : ℝ) := by
    have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_neg hgt)
    refine hlt.trans_eq ?_
    rw [Real.rpow_neg zero_le_two,
      Real.rpow_logb two_pos (by norm_num) (div_pos hS_pos hpe), inv_div]
  have hYS_lt : (Y.toOuterMeasure (S : Set α)).toReal < p - ε := by
    calc (Y.toOuterMeasure (S : Set α)).toReal
        ≤ (S.card : ℝ) * (2 : ℝ) ^ (-minEntropy Y) := hYS
      _ < (S.card : ℝ) * ((p - ε) / (S.card : ℝ)) :=
          mul_lt_mul_of_pos_left hpow hS_pos
      _ = p - ε := mul_div_cancel₀ _ hS_pos.ne'
  have htv := abs_toOuterMeasure_toReal_sub_le_dist X Y (S : Set α)
  linarith [(le_abs_self _).trans htv]

/-- **Heavy-set converse for smooth min-entropy**: if `smoothMinEntropy X ε < k` (for `0 ≤ ε ≤ 1`),
then there exists `D ⊆ supp(X)` with `(D.card : ℝ) < 2 ^ k` and `ε ≤ Pr[X ∈ D]`. -/
theorem exists_heavy_set_of_smoothMinEntropy_lt [Fintype α] (X : PMF α) {ε k : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hlt : smoothMinEntropy X ε < k) :
    ∃ D : Finset α, (∀ x ∈ D, x ∈ X.support) ∧
      (D.card : ℝ) < (2 : ℝ) ^ k ∧ ε ≤ (X.toOuterMeasure (D : Set α)).toReal := by
  classical
  have hne : Nonempty α := ⟨X.support_nonempty.choose⟩
  have hcard_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  by_cases hk_big : Real.logb 2 (Fintype.card α) < k
  · let D : Finset α := univ.filter fun x => x ∈ X.support
    refine ⟨D, fun x hx => (mem_filter.mp hx).2, ?_, ?_⟩
    · have hDle : (D.card : ℝ) ≤ (Fintype.card α : ℝ) := by
        exact_mod_cast (Finset.card_le_univ D)
      have hpow : (Fintype.card α : ℝ) < (2 : ℝ) ^ k := by
        calc (Fintype.card α : ℝ)
            = (2 : ℝ) ^ Real.logb 2 (Fintype.card α) :=
              (Real.rpow_logb two_pos (by norm_num) hcard_pos).symm
          _ < (2 : ℝ) ^ k := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk_big
      exact hDle.trans_lt hpow
    · have hsum : (X.toOuterMeasure (D : Set α)).toReal = 1 := by
        rw [toOuterMeasure_apply_toReal, ← sum_toReal X]
        refine sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ X.support
        · have hmem : a ∈ (D : Set α) := mem_filter.mpr ⟨mem_univ a, ha⟩
          simp only [hmem, ↓reduceIte]
        · have hmem : a ∉ (D : Set α) := fun h => ha (mem_filter.mp h).2
          simp only [hmem, ↓reduceIte, (X.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero]
      linarith
  · push Not at hk_big
    let D : Finset α := univ.filter fun x => (2 : ℝ) ^ (-k) < (X x).toReal
    have hD_supp : ∀ x ∈ D, x ∈ X.support := fun x hx => by
      have hpos : (0 : ℝ) < (X x).toReal := lt_trans (by positivity) (mem_filter.mp hx).2
      exact (ENNReal.toReal_pos_iff.mp hpos).1.ne'
    have hcard_mul : 1 ≤ (Fintype.card α : ℝ) * (2 : ℝ) ^ (-k) := by
      have h1 : (2 : ℝ) ^ (-Real.logb 2 (Fintype.card α)) ≤ (2 : ℝ) ^ (-k) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hk_big)
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hcard_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hcard_pos.le
      rwa [mul_inv_cancel₀ hcard_pos.ne'] at h2
    have hexcess_gt : ε < excessMass X ((2 : ℝ) ^ (-k)) := by
      by_contra hle
      push Not at hle
      obtain ⟨q, hq_le, hq_dist⟩ :=
        exists_pmf_le_and_dist_le_excessMass X (by positivity) hcard_mul
      have hk_le : k ≤ smoothMinEntropy X ε :=
        (le_smoothMinEntropy_iff X hε0).mpr ⟨q, hq_dist.trans hle, (le_minEntropy_iff q).mpr hq_le⟩
      linarith
    have hD_card : (D.card : ℝ) < (2 : ℝ) ^ k := by
      rcases D.eq_empty_or_nonempty with hDe | hDne
      · rw [hDe, card_empty, Nat.cast_zero]; positivity
      · have hsum_gt : (D.card : ℝ) * (2 : ℝ) ^ (-k) < ∑ x ∈ D, (X x).toReal := by
          calc (D.card : ℝ) * (2 : ℝ) ^ (-k)
              = ∑ _x ∈ D, (2 : ℝ) ^ (-k) := by simp
            _ < ∑ x ∈ D, (X x).toReal :=
                Finset.sum_lt_sum_of_nonempty hDne fun x hx => (mem_filter.mp hx).2
        have hsum_le : ∑ x ∈ D, (X x).toReal ≤ 1 := by
          rw [← sum_toReal X]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        have hlt1 : (D.card : ℝ) * (2 : ℝ) ^ (-k) < 1 := hsum_gt.trans_le hsum_le
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        calc (D.card : ℝ)
            = (D.card : ℝ) * (2 : ℝ) ^ (-k) * (2 : ℝ) ^ k := by
              rw [mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one]
          _ < 1 * (2 : ℝ) ^ k := mul_lt_mul_of_pos_right hlt1 hpos2
          _ = (2 : ℝ) ^ k := one_mul _
    have hD_prob : ε ≤ (X.toOuterMeasure (D : Set α)).toReal := by
      have hle : excessMass X ((2 : ℝ) ^ (-k)) ≤ (X.toOuterMeasure (D : Set α)).toReal := by
        rw [excessMass, toOuterMeasure_apply_toReal]
        refine sum_le_sum fun x _ => ?_
        by_cases hx : x ∈ D
        · have hx' : x ∈ (D : Set α) := hx
          simp only [hx', ↓reduceIte]
          have hgt := (mem_filter.mp hx).2
          rw [max_eq_left (by linarith)]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (-k) := by positivity
          linarith
        · have hx' : x ∉ (D : Set α) := hx
          simp only [hx', ↓reduceIte]
          have hle' : (X x).toReal ≤ (2 : ℝ) ^ (-k) := by
            simpa [D] using hx
          rw [max_eq_right (by linarith)]
      exact hexcess_gt.le.trans hle
    exact ⟨D, hD_supp, hD_card, hD_prob⟩

/-- A deterministic function `ext : α → β` is a **seedless extractor** for a family `ℱ` of
distributions with error `ε` if `dist (X.map ext) U_β ≤ ε` for every `X ∈ ℱ`. -/
@[expose] def IsSeedlessExtractor [Fintype β] [Nonempty β] (ℱ : Set (PMF α))
    (ext : α → β) (ε : ℝ) : Prop :=
  ∀ X ∈ ℱ, dist (X.map ext) (PMF.uniformOfFintype β) ≤ ε

/-- A deterministic function `cond : α → β` is a **seedless condenser** for a family `ℱ` of
distributions with output min-entropy `k'` and error `ε` if
`k' ≤ smoothMinEntropy (X.map cond) ε` for every `X ∈ ℱ`. -/
@[expose] def IsSeedlessCondenser [Fintype β] (ℱ : Set (PMF α))
    (cond : α → β) (k' ε : ℝ) : Prop :=
  ∀ X ∈ ℱ, k' ≤ smoothMinEntropy (X.map cond) ε

end SmoothMinEntropy

end CslibFrontier.Probability
