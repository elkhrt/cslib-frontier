module

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Data.Set.Card
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Min-Entropy, Condensers, and Few-Bit Stability

This module provides foundational definitions and structural theorems for smooth min-entropy,
deterministic and seeded randomness condensers, averaging samplers, and the support-based
min-entropy chain rule on finite probability mass functions.

## Main definitions

* `CslibFrontier.Probability.Condenser.HasSmoothMinEntropy`: smooth min-entropy lower bound
  `H_∞^ε(p) ≥ k` via statistical closeness to a `k`-source.
* `CslibFrontier.Probability.Condenser.IsCondenser`: deterministic `(kIn, kOut, ε)`-condenser for
  a family of input distributions.
* `CslibFrontier.Probability.Condenser.IsSeededCondenser`: seeded `(kIn, kOut, ε)`-condenser.
* `CslibFrontier.Probability.Condenser.IsAveragingSampler`: `(k, δ, ε)`-averaging sampler.

## Main results

* `CslibFrontier.Probability.Condenser.hasSmoothMinEntropy_iff_sum_excess_le`: exact excess-mass
  characterization `H_∞^ε(p) ≥ k ↔ ∑ a, max 0 (p a - 2⁻ᵏ) ≤ ε` whenever `2^k ≤ |α|`.
* `CslibFrontier.Probability.Condenser.hasSmoothMinEntropy_bind`,
  `CslibFrontier.Probability.Condenser.hasSmoothMinEntropy_bind_of_le`: convexity of smooth
  min-entropy under mixtures.
* `CslibFrontier.Probability.Condenser.hasSmoothMinEntropy_of_pointwise_mul_le`: smooth
  min-entropy transfer under pointwise density domination.
* `CslibFrontier.Probability.Condenser.hasSmoothMinEntropy_fix_few_bits`: replacing an independent
  uniform `b`-bit input by an arbitrary function degrades smooth min-entropy by at most `b` bits
  and multiplies the error by at most `2^b`.
* `CslibFrontier.Probability.Condenser.minEntropy_chain_rule`: support-based min-entropy chain
  rule for joint finite distributions.
-/

public section

namespace CslibFrontier.Probability.Condenser

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators NNReal ENNReal

/-- Smooth min-entropy lower bound `H_∞^ε(p) ≥ k`: there exists a distribution `q` with
min-entropy at least `k` within statistical distance `ε` of `p`. -/
@[expose] def HasSmoothMinEntropy {α : Type*} [Fintype α] (p : PMF α) (ε k : ℝ) : Prop :=
  ∃ q : PMF α, k ≤ minEntropy q ∧ dist p q ≤ ε

/-- Smooth min-entropy is monotone in larger error and smaller entropy threshold. -/
theorem HasSmoothMinEntropy.mono {α : Type*} [Fintype α] {p : PMF α} {ε ε' k k' : ℝ}
    (h : HasSmoothMinEntropy p ε k) (hε : ε ≤ ε') (hk : k' ≤ k) :
    HasSmoothMinEntropy p ε' k' :=
  let ⟨q, hq, hd⟩ := h
  ⟨q, hk.trans hq, hd.trans hε⟩

/-- Statistical closeness shifts the smoothing parameter additively. -/
theorem HasSmoothMinEntropy.of_dist_le {α : Type*} [Fintype α] {p q : PMF α} {δ ε k : ℝ}
    (hq : HasSmoothMinEntropy q ε k) (hd : dist p q ≤ δ) :
    HasSmoothMinEntropy p (δ + ε) k :=
  let ⟨r, hr, hqr⟩ := hq
  ⟨r, hr, (dist_triangle p q r).trans (add_le_add hd hqr)⟩

/-- At `ε = 0`, `HasSmoothMinEntropy p 0 k` coincides with `k ≤ minEntropy p`. -/
@[simp] theorem hasSmoothMinEntropy_zero_iff {α : Type*} [Fintype α] (p : PMF α) (k : ℝ) :
    HasSmoothMinEntropy p 0 k ↔ k ≤ minEntropy p := by
  constructor
  · rintro ⟨q, hq, hd⟩
    have hpeq : p = q := dist_eq_zero.mp (le_antisymm hd dist_nonneg)
    exact hpeq ▸ hq
  · intro hk; exact ⟨p, hk, by simp⟩

/-- A deterministic `(kIn, kOut, ε)`-condenser for a family `F` of distributions. -/
@[expose] def IsCondenser {α β : Type*} [Fintype β] (F : Set (PMF α)) (cond : α → β)
    (kIn kOut ε : ℝ) : Prop :=
  ∀ X ∈ F, kIn ≤ minEntropy X → HasSmoothMinEntropy (X.map cond) ε kOut

/-- A `(kIn, kOut, ε)`-seeded condenser. -/
@[expose] def IsSeededCondenser {X Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] (sCond : X → Seed → Output) (kIn kOut ε : ℝ) : Prop :=
  ∀ p : PMF X, kIn ≤ minEntropy p →
    HasSmoothMinEntropy
      (p.bind fun x => (PMF.uniformOfFintype Seed).map fun s => sCond x s) ε kOut

/-- A `(k, δ, ε)`-averaging sampler `samp : Input → Fin D → Output`. -/
@[expose] def IsAveragingSampler {Input Output : Type*} [Fintype Output] [Nonempty Output]
    {D : ℕ} (samp : Input → Fin D → Output) (k δ ε : ℝ) : Prop :=
  ∀ (f : Output → ℝ), (∀ y, f y ∈ Set.Icc 0 1) →
    ∀ X : PMF Input, k ≤ minEntropy X →
      (X.toOuterMeasure
        {x | ε ≤ |(∑ i : Fin D, f (samp x i)) / (D : ℝ) -
          ∑ y : Output, ((PMF.uniformOfFintype Output) y).toReal * f y|}).toReal ≤ δ

/-- Statistical distance as total positive excess mass `∑ a, max 0 (p a - q a)`. -/
theorem dist_eq_sum_max_zero_sub {α : Type*} [Fintype α] (p q : PMF α) :
    dist p q = ∑ a, max 0 ((p a).toReal - (q a).toReal) := by
  classical
  rw [dist_eq_sum_filter_lt, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : (q a).toReal < (p a).toReal
  · rw [ite_eq_left h, max_eq_right (sub_nonneg.mpr h.le)]
  · rw [ite_eq_right h, max_eq_left (sub_nonpos.mpr (not_lt.mp h))]

/-- Statistical distance between two `PMF.bind` mixtures sharing the same mixing measure. -/
theorem dist_bind_right_le {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α)
    (f g : α → PMF β) :
    dist (μ.bind f) (μ.bind g) ≤ ∑ a, (μ a).toReal * dist (f a) (g a) := by
  have hmap (k : α → PMF β) : (μ.bind fun a => (k a).map (a, ·)).map Prod.snd = μ.bind k := by
    simp [PMF.map_bind, PMF.map_comp, PMF.map_id]
  rw [← hmap f, ← hmap g, ← dist_bind_pair μ f g]
  exact dist_map_le _ _ Prod.snd

/-- Necessary excess-mass bound for `HasSmoothMinEntropy`. -/
theorem sum_excess_le_of_hasSmoothMinEntropy {α : Type*} [Fintype α] {p : PMF α} {ε k : ℝ}
    (h : HasSmoothMinEntropy p ε k) :
    ∑ a, max 0 ((p a).toReal - (2 : ℝ) ^ (-k)) ≤ ε := by
  obtain ⟨q, hq, hd⟩ := h
  have hq' := (le_minEntropy_iff q).mp hq
  calc ∑ a, max 0 ((p a).toReal - (2 : ℝ) ^ (-k))
      ≤ ∑ a, max 0 ((p a).toReal - (q a).toReal) := by
        refine sum_le_sum fun a _ => max_le_max_left 0 ?_
        linarith [hq' a]
    _ = dist p q := (dist_eq_sum_max_zero_sub p q).symm
    _ ≤ ε := hd

/-- Sufficient excess-mass bound for `HasSmoothMinEntropy` whenever `2 ^ k ≤ |α|`. -/
theorem hasSmoothMinEntropy_of_sum_excess_le {α : Type*} [Fintype α] {p : PMF α} {ε k : ℝ}
    (hcard : (2 : ℝ) ^ k ≤ (Fintype.card α : ℝ))
    (hexcess : ∑ a, max 0 ((p a).toReal - (2 : ℝ) ^ (-k)) ≤ ε) :
    HasSmoothMinEntropy p ε k := by
  set c : ℝ := (2 : ℝ) ^ (-k)
  have hc_pos : 0 < c := by positivity
  set E : ℝ := ∑ a, max 0 ((p a).toReal - c)
  have hE_nonneg : 0 ≤ E := sum_nonneg fun _ _ => le_max_left _ _
  by_cases hE0 : E = 0
  · refine ⟨p, (le_minEntropy_iff p).mpr fun a => ?_,
      by simpa [dist_self] using hE_nonneg.trans hexcess⟩
    have hterm : max 0 ((p a).toReal - c) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun x _ => le_max_left 0 ((p x).toReal - c)).mp hE0 a (mem_univ a)
    linarith [le_max_right (0 : ℝ) ((p a).toReal - c)]
  · have hE_pos : 0 < E := lt_of_le_of_ne hE_nonneg (Ne.symm hE0)
    let r : α → ℝ := fun a => min (p a).toReal c
    have hr_nonneg (a : α) : 0 ≤ r a := le_min ENNReal.toReal_nonneg hc_pos.le
    have hr_le_c (a : α) : r a ≤ c := min_le_right _ _
    have hr_add (a : α) : r a + max 0 ((p a).toReal - c) = (p a).toReal := by
      dsimp only [r]
      rcases le_total (p a).toReal c with hle | hle
      · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), add_zero]
      · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hle), add_sub_cancel]
    have hsum_r : ∑ a, r a = 1 - E := by
      have htot : (∑ a, r a) + E = 1 := by
        rw [← sum_add_distrib]
        simpa [hr_add] using sum_toReal p
      linarith
    set S : ℝ := ∑ a, (c - r a)
    have hcard_c : 1 ≤ (Fintype.card α : ℝ) * c := by
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc (1 : ℝ) = (2 : ℝ) ^ k * c := by
            simp only [c, Real.rpow_neg zero_le_two, mul_inv_cancel₀ h2k.ne']
        _ ≤ (Fintype.card α : ℝ) * c := mul_le_mul_of_nonneg_right hcard hc_pos.le
    have hS_eq : S = (Fintype.card α : ℝ) * c - (1 - E) := by
      simp only [S, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hsum_r]
    have hE_le_S : E ≤ S := by linarith
    have hS_pos : 0 < S := lt_of_lt_of_le hE_pos hE_le_S
    let w : α → ℝ := fun a => r a + (E / S) * (c - r a)
    have hw_nonneg (a : α) : 0 ≤ w a := by
      dsimp only [w]
      have h1 : 0 ≤ E / S := div_nonneg hE_pos.le hS_pos.le
      have h2 : 0 ≤ c - r a := sub_nonneg.mpr (hr_le_c a)
      linarith [hr_nonneg a, mul_nonneg h1 h2]
    have hw_le_c (a : α) : w a ≤ c := by
      dsimp only [w]
      have hES : E / S ≤ 1 := (div_le_one hS_pos).mpr hE_le_S
      have h2 : 0 ≤ c - r a := sub_nonneg.mpr (hr_le_c a)
      nlinarith
    have hw_sum : ∑ a, w a = 1 := by
      simp only [w, sum_add_distrib, ← mul_sum, hsum_r]
      change (1 - E) + (E / S) * S = 1
      rw [div_mul_cancel₀ _ hS_pos.ne']
      ring
    let q : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hw_nonneg a, hw_sum, ENNReal.ofReal_one])
    have hq_toReal (a : α) : (q a).toReal = w a := by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nonneg a)]
    refine ⟨q, (le_minEntropy_iff q).mpr fun a => by rw [hq_toReal]; exact hw_le_c a, ?_⟩
    rw [dist_eq_sum_max_zero_sub]
    calc ∑ a, max 0 ((p a).toReal - (q a).toReal)
        ≤ ∑ a, max 0 ((p a).toReal - c) := by
          refine sum_le_sum fun a _ => ?_
          rw [hq_toReal]
          have hr_le_w : r a ≤ w a := by
            dsimp only [w]
            have h1 : 0 ≤ E / S := div_nonneg hE_pos.le hS_pos.le
            have h2 : 0 ≤ c - r a := sub_nonneg.mpr (hr_le_c a)
            linarith [mul_nonneg h1 h2]
          have hsub : (p a).toReal - w a ≤ max 0 ((p a).toReal - c) := by
            linarith [hr_add a]
          exact max_le (le_max_left _ _) hsub
      _ = E := rfl
      _ ≤ ε := hexcess

/-- Exact excess-mass characterization of `HasSmoothMinEntropy` when `2 ^ k ≤ |α|`. -/
theorem hasSmoothMinEntropy_iff_sum_excess_le {α : Type*} [Fintype α] {p : PMF α} {ε k : ℝ}
    (hcard : (2 : ℝ) ^ k ≤ (Fintype.card α : ℝ)) :
    HasSmoothMinEntropy p ε k ↔ ∑ a, max 0 ((p a).toReal - (2 : ℝ) ^ (-k)) ≤ ε :=
  ⟨sum_excess_le_of_hasSmoothMinEntropy, hasSmoothMinEntropy_of_sum_excess_le hcard⟩

/-- Mixtures preserve smooth min-entropy with averaged error. -/
theorem hasSmoothMinEntropy_bind {α β : Type*} [Fintype α] [Fintype β] (μ : PMF α)
    (f : α → PMF β) (ε : α → ℝ) {k : ℝ}
    (h : ∀ a ∈ μ.support, HasSmoothMinEntropy (f a) (ε a) k) :
    HasSmoothMinEntropy (μ.bind f) (∑ a, (μ a).toReal * ε a) k := by
  classical
  have ⟨a₀, ha₀⟩ := μ.support_nonempty
  obtain ⟨q₀, hq₀, _⟩ := h a₀ ha₀
  choose q hq_ent hq_dist using fun a (ha : a ∈ μ.support) => h a ha
  let q' : α → PMF β := fun a => if ha : a ∈ μ.support then q a ha else q₀
  refine ⟨μ.bind q', le_minEntropy_bind μ q' fun a ha => ?_, ?_⟩
  · simp only [q', dite_eq_left ha]; exact hq_ent a ha
  refine (dist_bind_right_le μ f q').trans ?_
  refine sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ μ.support
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simp only [q', dite_eq_left ha]; exact hq_dist a ha
  · rw [(μ.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Uniform-error specialization of `hasSmoothMinEntropy_bind`. -/
theorem hasSmoothMinEntropy_bind_of_le {α β : Type*} [Finite α] [Fintype β] (μ : PMF α)
    (f : α → PMF β) {ε k : ℝ}
    (h : ∀ a ∈ μ.support, HasSmoothMinEntropy (f a) ε k) :
    HasSmoothMinEntropy (μ.bind f) ε k := by
  let _ := Fintype.ofFinite α
  simpa [← sum_mul, sum_toReal] using hasSmoothMinEntropy_bind μ f (fun _ => ε) h

/-- Pointwise density domination `p ≤ C • q` (with `C ≥ 1`) transfers smooth min-entropy with
error multiplied by `C` and min-entropy reduced by `log₂ C`. -/
theorem hasSmoothMinEntropy_of_pointwise_mul_le {α : Type*} [Fintype α] {p q : PMF α}
    {C ε k : ℝ} (hC : 1 ≤ C) (hdom : ∀ a, (p a).toReal ≤ C * (q a).toReal)
    (hq : HasSmoothMinEntropy q ε k) :
    HasSmoothMinEntropy p (C * ε) (k - Real.logb 2 C) := by
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have ⟨r, hr, _⟩ := hq
  have hk_le_card : (2 : ℝ) ^ (k - Real.logb 2 C) ≤ (Fintype.card α : ℝ) := by
    have hlogC : 0 ≤ Real.logb 2 C := Real.logb_nonneg one_lt_two hC
    have hk_le : k ≤ Real.logb 2 (Fintype.card α) := hr.trans (minEntropy_le_logb_card r)
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
      obtain ⟨a₀, _⟩ := r.support_nonempty
      have : Nonempty α := ⟨a₀⟩
      exact_mod_cast Fintype.card_pos
    calc (2 : ℝ) ^ (k - Real.logb 2 C)
        ≤ (2 : ℝ) ^ k := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (Fintype.card α)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hk_le
      _ = (Fintype.card α : ℝ) := Real.rpow_logb two_pos (by norm_num) hcard_pos
  apply hasSmoothMinEntropy_of_sum_excess_le hk_le_card
  have hexp : (2 : ℝ) ^ (-(k - Real.logb 2 C)) = C * (2 : ℝ) ^ (-k) := by
    rw [show -(k - Real.logb 2 C) = Real.logb 2 C + (-k) by ring,
      Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hC_pos]
  calc ∑ a, max 0 ((p a).toReal - (2 : ℝ) ^ (-(k - Real.logb 2 C)))
      ≤ ∑ a, C * max 0 ((q a).toReal - (2 : ℝ) ^ (-k)) := by
        refine sum_le_sum fun a _ => ?_
        rw [hexp]
        refine max_le (mul_nonneg hC_pos.le (le_max_left _ _)) ?_
        calc (p a).toReal - C * (2 : ℝ) ^ (-k)
            ≤ C * (q a).toReal - C * (2 : ℝ) ^ (-k) := by linarith [hdom a]
          _ = C * ((q a).toReal - (2 : ℝ) ^ (-k)) := by ring
          _ ≤ C * max 0 ((q a).toReal - (2 : ℝ) ^ (-k)) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le
    _ = C * ∑ a, max 0 ((q a).toReal - (2 : ℝ) ^ (-k)) := by rw [← mul_sum]
    _ ≤ C * ε := mul_le_mul_of_nonneg_left (sum_excess_le_of_hasSmoothMinEntropy hq) hC_pos.le

/-- Replacing an independent uniform `b`-bit input by an arbitrary deterministic function `f(A)`
degrades smooth min-entropy by at most `b` bits and multiplies the error by at most `2^b`. -/
theorem hasSmoothMinEntropy_fix_few_bits {α β : Type*} [Finite α] [Fintype β] {b : ℕ}
    (A : PMF α) (f : α → BitString b) (cond : α × BitString b → β) {ε k : ℝ}
    (h : HasSmoothMinEntropy
      (A.bind fun a => (PMF.uniformOfFintype (BitString b)).map fun u => cond (a, u)) ε k) :
    HasSmoothMinEntropy (A.map fun a => cond (a, f a)) ((2 : ℝ) ^ b * ε) (k - (b : ℝ)) := by
  classical
  let _ := Fintype.ofFinite α
  have hC : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ one_le_two
  have hlog : Real.logb 2 ((2 : ℝ) ^ b) = (b : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [← hlog]
  refine hasSmoothMinEntropy_of_pointwise_mul_le hC (fun y => ?_) h
  rw [map_apply_toReal, bind_apply_toReal, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [map_apply_toReal]
  by_cases hy : y = cond (a, f a)
  · rw [ite_eq_left hy]
    have hsingle : ((PMF.uniformOfFintype (BitString b)) (f a)).toReal ≤
        ∑ u : BitString b, if y = cond (a, u) then
          ((PMF.uniformOfFintype (BitString b)) u).toReal else 0 := by
      have hnonneg : ∀ u : BitString b, u ∈ (Finset.univ : Finset (BitString b)) →
          0 ≤ (if y = cond (a, u) then ((PMF.uniformOfFintype (BitString b)) u).toReal else 0) :=
        fun u _ => by split_ifs <;> positivity
      have hle := Finset.single_le_sum hnonneg (mem_univ (f a))
      rwa [ite_eq_left hy] at hle
    have hunif : ((PMF.uniformOfFintype (BitString b)) (f a)).toReal = ((2 : ℝ) ^ b)⁻¹ := by
      simp [PMF.uniformOfFintype_apply]
    rw [hunif] at hsingle
    have hpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    calc (A a).toReal
        = (2 : ℝ) ^ b * ((A a).toReal * ((2 : ℝ) ^ b)⁻¹) := by field_simp
      _ ≤ (2 : ℝ) ^ b * ((A a).toReal *
            ∑ u : BitString b, if y = cond (a, u) then
              ((PMF.uniformOfFintype (BitString b)) u).toReal else 0) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsingle ENNReal.toReal_nonneg) hpos.le
  · rw [ite_eq_right hy]
    exact mul_nonneg (by positivity)
      (mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun _ _ => by split_ifs <;> positivity))

/-- Support-based min-entropy chain rule: for any joint distribution `(X, Y)` and `ε > 0`, with
probability at least `1 - ε` over `y ~ Y`, `H_∞(X | Y = y) ≥ H_∞(X) - log₂ |supp(Y)| - log₂(1/ε)`.
-/
theorem minEntropy_chain_rule {α β : Type*} [Finite β] (J : PMF (α × β)) {ε : ℝ} (hε : 0 < ε) :
    ((J.map Prod.snd).toOuterMeasure
      {y | minEntropy (conditionalSnd (J.map Prod.swap) y) <
        minEntropy (J.map Prod.fst) -
          Real.logb 2 (((J.map Prod.snd).support).ncard : ℝ) -
          Real.logb 2 (1 / ε)}).toReal ≤ ε := by
  classical
  let _ := Fintype.ofFinite β
  set S : Finset β := (J.map Prod.snd).support.toFinset
  have hncard : ((J.map Prod.snd).support).ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 1; ext y; simp [S]
  rw [hncard]
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := (J.map Prod.snd).support_nonempty
    exact ⟨y, Set.mem_toFinset.mpr hy⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
  set bad : Set β := {y | ((J.map Prod.snd) y).toReal < ε / (S.card : ℝ)}
  have hsub : {y | minEntropy (conditionalSnd (J.map Prod.swap) y) <
        minEntropy (J.map Prod.fst) - Real.logb 2 (S.card : ℝ) - Real.logb 2 (1 / ε)} ⊆ bad := by
    intro y hy
    change ((J.map Prod.snd) y).toReal < ε / (S.card : ℝ)
    by_contra hge
    push Not at hge
    have hy_pos : 0 < ((J.map Prod.snd) y).toReal := lt_of_lt_of_le (div_pos hε hS_pos) hge
    have hcond : minEntropy (J.map Prod.fst) - Real.logb 2 (S.card : ℝ) - Real.logb 2 (1 / ε) ≤
        minEntropy (conditionalSnd (J.map Prod.swap) y) := by
      rw [le_minEntropy_iff]
      intro x
      have hjoint : ((J.map Prod.swap) (y, x)).toReal = (J (x, y)).toReal := by
        have h : (J.map Prod.swap) (y, x) = J (x, y) := by
          rw [PMF.map_apply, tsum_eq_single (x, y)]
          · simp
          · rintro ⟨x', y'⟩ hne
            have : (y, x) ≠ (y', x') := fun heq =>
              hne (Prod.ext (congrArg Prod.snd heq).symm (congrArg Prod.fst heq).symm)
            simp [this]
        rw [h]
      have hswap_fst : (J.map Prod.swap).map Prod.fst = J.map Prod.snd := by
        rw [PMF.map_comp]; rfl
      have hmul : ((J.map Prod.snd) y).toReal *
          (conditionalSnd (J.map Prod.swap) y x).toReal = (J (x, y)).toReal := by
        have hm := marginal_mul_conditionalSnd (J.map Prod.swap) y x
        rw [hswap_fst] at hm
        have := congrArg ENNReal.toReal hm
        rw [ENNReal.toReal_mul, hjoint] at this
        exact this
      have hle_fst : (J (x, y)).toReal ≤ ((J.map Prod.fst) x).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) (apply_le_map_fst J x y)
      have hfst_le : ((J.map Prod.fst) x).toReal ≤ (2 : ℝ) ^ (-minEntropy (J.map Prod.fst)) :=
        toReal_apply_le_rpow_neg_minEntropy (J.map Prod.fst) x
      have hdiv : (conditionalSnd (J.map Prod.swap) y x).toReal ≤
          (2 : ℝ) ^ (-minEntropy (J.map Prod.fst)) / (ε / (S.card : ℝ)) := by
        calc (conditionalSnd (J.map Prod.swap) y x).toReal
            = (J (x, y)).toReal / ((J.map Prod.snd) y).toReal := by
              rw [← hmul, mul_div_cancel_left₀ _ hy_pos.ne']
          _ ≤ (2 : ℝ) ^ (-minEntropy (J.map Prod.fst)) / ((J.map Prod.snd) y).toReal :=
              div_le_div_of_nonneg_right (hle_fst.trans hfst_le) hy_pos.le
          _ ≤ (2 : ℝ) ^ (-minEntropy (J.map Prod.fst)) / (ε / (S.card : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (div_pos hε hS_pos) hge
      refine hdiv.trans_eq ?_
      rw [show -(minEntropy (J.map Prod.fst) - Real.logb 2 (S.card : ℝ) - Real.logb 2 (1 / ε)) =
          (-minEntropy (J.map Prod.fst)) + Real.logb 2 (S.card : ℝ) + Real.logb 2 (1 / ε) by ring,
        Real.rpow_add two_pos, Real.rpow_add two_pos,
        Real.rpow_logb two_pos (by norm_num) hS_pos,
        Real.rpow_logb two_pos (by norm_num) (div_pos one_pos hε)]
      field_simp
    exact not_lt_of_ge hcond hy
  calc ((J.map Prod.snd).toOuterMeasure
        {y | minEntropy (conditionalSnd (J.map Prod.swap) y) <
          minEntropy (J.map Prod.fst) - Real.logb 2 (S.card : ℝ) - Real.logb 2 (1 / ε)}).toReal
      ≤ ((J.map Prod.snd).toOuterMeasure bad).toReal :=
        ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _))
          ((J.map Prod.snd).toOuterMeasure.mono hsub)
    _ = ∑ y, if y ∈ bad then ((J.map Prod.snd) y).toReal else 0 := toOuterMeasure_apply_toReal _ _
    _ ≤ ∑ y ∈ S, ε / (S.card : ℝ) := by
        rw [← sum_subset (subset_univ S)]
        · refine sum_le_sum fun y _ => ?_
          split_ifs with h
          · exact h.le
          · exact div_nonneg hε.le hS_pos.le
        · intro y _ hyS
          have hzero : (J.map Prod.snd) y = 0 :=
            ((J.map Prod.snd).apply_eq_zero_iff y).mpr (fun h => hyS (Set.mem_toFinset.mpr h))
          simp [hzero]
    _ = ε := by
        rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS_pos.ne']

end CslibFrontier.Probability.Condenser
