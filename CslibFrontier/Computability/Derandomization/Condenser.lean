/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.MinEntropy.Flat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Seeded Condensers and Unbalanced Lossless Bipartite Expanders

This module develops the general theory of seeded randomness condensers and their exact
equivalence with unbalanced lossless bipartite vertex expanders. It builds on
`Cslib.Probability.PMF.minEntropy`, `Cslib.Probability.PMF.IsSource`,
`Cslib.Probability.PMF.StatisticallyClose`, `Cslib.Probability.IsExtractor`,
`Cslib.Probability.IsStrongExtractor`, and `Cslib.Bipartite.IsVertexExpander`.

## Main definitions

* `Cslib.Computability.Derandomization.excessMass`: excess probability mass of a finite
  distribution above the min-entropy threshold `2⁻ᵏ`.
* `Cslib.Computability.Derandomization.IsCondenser`: seeded `(k, k', ε)`-condensers.
* `Cslib.Computability.Derandomization.IsStrongCondenser`: strong seeded `(k, k', ε)`-condensers
  retaining a uniform seed marginal and per-seed min-entropy `k'`.
* `Cslib.Computability.Derandomization.composeSeeded`: sequential composition of seeded maps with
  independent seeds.
* `Cslib.Computability.Derandomization.seededGraph`,
  `Cslib.Computability.Derandomization.imageGraph`: seeded and unseeded bipartite graphs associated
  with a seeded map.

## Main results

* `Cslib.Computability.Derandomization.exists_le_minEntropy_dist_eq_excessMass`,
  `Cslib.Computability.Derandomization.isSource_iff_excessMass_le`: exact statistical distance to
  the polytope of `k`-sources whenever `2^k ≤ |α|`.
* `Cslib.Computability.Derandomization.isSource_bind`: mixtures of `(k, ε)`-sources are
  `(k, ε)`-sources.
* `Cslib.Computability.Derandomization.IsStrongCondenser.isCondenser`,
  `Cslib.Computability.Derandomization.IsStrongCondenser.isSource_joint`: strong condensers are
  condensers and preserve joint min-entropy `log₂ |Seed| + k'`.
* `Cslib.Computability.Derandomization.IsCondenser.of_flat`,
  `Cslib.Computability.Derandomization.IsStrongCondenser.of_flat`: flat-source reductions for
  condensers and strong condensers.
* `Cslib.Computability.Derandomization.IsCondenser.comp_isCondenser`,
  `Cslib.Computability.Derandomization.IsCondenser.comp_isExtractor`,
  `Cslib.Computability.Derandomization.IsStrongCondenser.comp_isStrongCondenser`,
  `Cslib.Computability.Derandomization.IsStrongCondenser.comp_isStrongExtractor`: composition laws
  for condensers and extractors.
* `Cslib.Computability.Derandomization.isStrongCondenser_iff_vertexExpansion`,
  `Cslib.Computability.Derandomization.isCondenser_iff_imageExpansion`: exact equivalences between
  lossless condensers and unbalanced lossless bipartite vertex expanders.
-/

public section

namespace Cslib.Computability.Derandomization

open Cslib.Bipartite Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal NNReal

/-! ### Exact statistical distance to the min-entropy polytope and source mixtures -/

section MinEntropyPolytope

variable {α β : Type*}

/-- The excess probability mass of a finite distribution `p` above the min-entropy threshold
`2⁻ᵏ`. When `2^k ≤ |α|`, this equals the exact statistical distance from `p` to the set of
`k`-sources (`exists_le_minEntropy_dist_eq_excessMass`). -/
@[expose] noncomputable def excessMass [Fintype α] (p : PMF α) (k : ℝ) : ℝ :=
  ∑ a, max ((p a).toReal - 2 ^ (-k)) 0

/-- Excess probability mass is always nonnegative. -/
theorem excessMass_nonneg [Fintype α] (p : PMF α) (k : ℝ) : 0 ≤ excessMass p k :=
  sum_nonneg fun _ _ => le_max_right _ _

/-- Excess probability mass lower-bounds the statistical distance to every `k`-source. -/
theorem excessMass_le_dist_of_le_minEntropy [Fintype α] (p q : PMF α) {k : ℝ}
    (hq : k ≤ minEntropy q) : excessMass p k ≤ dist p q := by
  classical
  rw [excessMass, dist_eq_sum_filter_lt, sum_filter]
  refine sum_le_sum fun a _ => ?_
  have hqa : (q a).toReal ≤ 2 ^ (-k) := (le_minEntropy_iff q).mp hq a
  split_ifs with hlt
  · exact max_le (by linarith) (by linarith)
  · have hple : (p a).toReal ≤ (q a).toReal := not_lt.mp hlt
    exact max_le (by linarith) le_rfl

/-- **Exact projection onto the min-entropy polytope.** Whenever `2^k ≤ |α|`, every distribution
`p` on `α` admits a `k`-source `q` whose statistical distance from `p` equals `excessMass p k`. -/
theorem exists_le_minEntropy_dist_eq_excessMass [Fintype α] (p : PMF α) {k : ℝ}
    (hk : (2 : ℝ) ^ k ≤ Fintype.card α) :
    ∃ q : PMF α, k ≤ minEntropy q ∧ dist p q = excessMass p k := by
  classical
  set τ : ℝ := 2 ^ (-k)
  have hτpos : 0 < τ := by positivity
  have hcardτ : (1 : ℝ) ≤ (Fintype.card α : ℝ) * τ := by
    have hpow : (2 : ℝ) ^ k * τ = 1 := by
      dsimp [τ]
      rw [Real.rpow_neg zero_le_two, mul_inv_cancel₀ (by positivity)]
    calc (1 : ℝ) = (2 : ℝ) ^ k * τ := hpow.symm
      _ ≤ (Fintype.card α : ℝ) * τ := mul_le_mul_of_nonneg_right hk hτpos.le
  let r : α → ℝ := fun a => min (p a).toReal τ
  have hr_nonneg (a : α) : 0 ≤ r a := le_min ENNReal.toReal_nonneg hτpos.le
  have hr_le_τ (a : α) : r a ≤ τ := min_le_right _ _
  have hsub_eq (a : α) : (p a).toReal - r a = max ((p a).toReal - τ) 0 := by
    dsimp [r]
    rcases le_total (p a).toReal τ with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  set Δ : ℝ := excessMass p k
  have hΔ_eq : Δ = ∑ a, ((p a).toReal - r a) :=
    sum_congr rfl fun a _ => (hsub_eq a).symm
  have hsum_r : ∑ a, r a = 1 - Δ := by
    rw [hΔ_eq, sum_sub_distrib, sum_toReal]
    ring
  rcases eq_or_lt_of_le (excessMass_nonneg p k) with hΔ0 | hΔpos
  · refine ⟨p, (le_minEntropy_iff p).mpr fun a => ?_, by rw [dist_self]; exact hΔ0⟩
    have hterm : max ((p a).toReal - τ) 0 = 0 := by
      have h0 : ∑ b, max ((p b).toReal - τ) 0 = 0 := hΔ0.symm
      exact (sum_eq_zero_iff_of_nonneg fun _ _ => le_max_right _ _).mp h0 a (mem_univ a)
    have hle : (p a).toReal - τ ≤ 0 := hterm ▸ le_max_left _ _
    linarith
  · set R : ℝ := ∑ a, (τ - r a)
    have hR_eq : R = (Fintype.card α : ℝ) * τ - (1 - Δ) := by
      simp only [R, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hsum_r]
    have hΔ_le_R : Δ ≤ R := by linarith
    have hR_pos : 0 < R := hΔpos.trans_le hΔ_le_R
    have hratio_le : Δ / R ≤ 1 := (div_le_one hR_pos).mpr hΔ_le_R
    have hratio_pos : 0 < Δ / R := div_pos hΔpos hR_pos
    let w : α → ℝ := fun a => r a + (Δ / R) * (τ - r a)
    have hw_nonneg (a : α) : 0 ≤ w a := by
      have h1 : 0 ≤ τ - r a := sub_nonneg.mpr (hr_le_τ a)
      exact add_nonneg (hr_nonneg a) (mul_nonneg hratio_pos.le h1)
    have hw_le_τ (a : α) : w a ≤ τ := by
      have h1 : 0 ≤ τ - r a := sub_nonneg.mpr (hr_le_τ a)
      dsimp [w]
      nlinarith
    have hw_sum : ∑ a, w a = 1 := by
      simp only [w, sum_add_distrib, ← mul_sum, hsum_r]
      change 1 - Δ + Δ / R * R = 1
      rw [div_mul_cancel₀ _ hR_pos.ne']
      ring
    let q : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (w a))
      (by rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hw_nonneg a, hw_sum, ENNReal.ofReal_one])
    have hq_toReal (a : α) : (q a).toReal = w a := by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nonneg a)]
    refine ⟨q, (le_minEntropy_iff q).mpr fun a => ?_, ?_⟩
    · rw [hq_toReal]; exact hw_le_τ a
    · rw [dist_eq_sum_filter_lt, sum_filter]
      change _ = ∑ a, max ((p a).toReal - τ) 0
      refine sum_congr rfl fun a _ => ?_
      rw [hq_toReal]
      by_cases hgt : τ < (p a).toReal
      · have hra : r a = τ := min_eq_right hgt.le
        have hwa : w a = τ := by simp [w, hra]
        rw [hwa, ite_eq_left hgt, max_eq_left (sub_nonneg.mpr hgt.le)]
      · have hle : (p a).toReal ≤ τ := not_lt.mp hgt
        have hra : r a = (p a).toReal := min_eq_left hle
        have hplew : (p a).toReal ≤ w a := by
          dsimp [w]
          rw [hra]
          have : 0 ≤ (Δ / R) * (τ - (p a).toReal) :=
            mul_nonneg hratio_pos.le (sub_nonneg.mpr hle)
          linarith
        rw [ite_eq_right (not_lt.mpr hplew), max_eq_right (sub_nonpos.mpr hle)]

/-- **Characterization of `(k, ε)`-sources by excess mass.** When `2^k ≤ |α|`, a distribution `p`
is a `(k, ε)`-source if and only if its excess mass above `2⁻ᵏ` is at most `ε`. -/
theorem isSource_iff_excessMass_le [Fintype α] (p : PMF α) {k : ℝ}
    (hk : (2 : ℝ) ^ k ≤ Fintype.card α) (ε : ℝ≥0) :
    IsSource p k ε ↔ excessMass p k ≤ ε := by
  constructor
  · rintro ⟨q, hq, hclose⟩
    exact (excessMass_le_dist_of_le_minEntropy p q hq).trans hclose
  · intro h
    obtain ⟨q, hq, hdist⟩ := exists_le_minEntropy_dist_eq_excessMass p hk
    exact ⟨q, hq, by rw [StatisticallyClose, hdist]; exact h⟩

/-- The statistical distance between two mixtures with the same mixing law is at most the
average pointwise distance of their components. -/
theorem dist_bind_right_le [Fintype α] [Fintype β] (μ : PMF α) (f g : α → PMF β) :
    dist (μ.bind f) (μ.bind g) ≤ ∑ a, (μ a).toReal * dist (f a) (g a) := by
  have h1 : (μ.bind fun a => (f a).map (a, ·)).map Prod.snd = μ.bind f := by
    rw [PMF.map_bind]
    refine congrArg (μ.bind ·) (funext fun a => ?_)
    exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
  have h2 : (μ.bind fun a => (g a).map (a, ·)).map Prod.snd = μ.bind g := by
    rw [PMF.map_bind]
    refine congrArg (μ.bind ·) (funext fun a => ?_)
    exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
  calc
    dist (μ.bind f) (μ.bind g)
      = dist ((μ.bind fun a => (f a).map (a, ·)).map Prod.snd)
          ((μ.bind fun a => (g a).map (a, ·)).map Prod.snd) := by rw [h1, h2]
    _ ≤ dist (μ.bind fun a => (f a).map (a, ·)) (μ.bind fun a => (g a).map (a, ·)) :=
      dist_map_le _ _ Prod.snd
    _ = ∑ a, (μ a).toReal * dist (f a) (g a) := dist_bind_pair μ f g

/-- **Mixture closure of `(k, ε)`-sources.** If every component in the support of a mixture `μ`
is a `(k, ε)`-source, then the mixture `μ.bind f` is a `(k, ε)`-source. -/
theorem isSource_bind [Finite α] [Fintype β] (μ : PMF α) (f : α → PMF β) {k : ℝ} {ε : ℝ≥0}
    (h : ∀ a ∈ μ.support, IsSource (f a) k ε) : IsSource (μ.bind f) k ε := by
  classical
  let := Fintype.ofFinite α
  choose q hq using fun a : μ.support => h a.1 a.2
  let q' : α → PMF β := fun a => if ha : a ∈ μ.support then q ⟨a, ha⟩ else f a
  refine ⟨μ.bind q', le_minEntropy_bind μ q' fun a ha => ?_, ?_⟩
  · simpa only [q', dite_eq_left ha] using (hq ⟨a, ha⟩).1
  · rw [StatisticallyClose]
    calc
      dist (μ.bind f) (μ.bind q') ≤ ∑ a, (μ a).toReal * dist (f a) (q' a) :=
        dist_bind_right_le μ f q'
      _ ≤ ∑ a, (μ a).toReal * (ε : ℝ) := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : a ∈ μ.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          dsimp only [q']
          rw [dite_eq_left ha]
          exact (hq ⟨a, ha⟩).2
        · rw [(μ.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]
      _ = ε := by rw [← sum_mul, sum_toReal, one_mul]

end MinEntropyPolytope

/-! ### Seeded condensers, strong condensers, and composition -/

section Condensers

variable {Input Seed Seed₁ Seed₂ Mid Output : Type*}

/-- A **seeded `(k, k', ε)`-condenser**: applied to any `k`-source and an independent uniform
seed, the output is a `(k', ε)`-source. -/
@[expose] def IsCondenser [Fintype Seed] [Nonempty Seed] [Fintype Output]
    (cond : Input → Seed → Output) (k k' : ℝ) (ε : ℝ≥0) : Prop :=
  ∀ source : PMF Input, k ≤ minEntropy source →
    IsSource (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => cond x s) k' ε

/-- A **strong seeded `(k, k', ε)`-condenser**: applied to any `k`-source and an independent
uniform seed, the joint pair `(seed, cond x seed)` is within statistical distance `ε` of a
distribution with uniform seed marginal whose conditional output given every seed has min-entropy
at least `k'`. -/
@[expose] def IsStrongCondenser [Fintype Seed] [Nonempty Seed] [Fintype Output]
    (cond : Input → Seed → Output) (k k' : ℝ) (ε : ℝ≥0) : Prop :=
  ∀ source : PMF Input, k ≤ minEntropy source →
    ∃ q : Seed → PMF Output, (∀ s, k' ≤ minEntropy (q s)) ∧
      StatisticallyClose
        (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, cond x s))
        ((PMF.uniformOfFintype Seed).bind fun s => (q s).map (s, ·)) ε

/-- Composing two seeded functions by pairing their independent seeds. -/
@[expose] def composeSeeded (f : Input → Seed₁ → Mid) (g : Mid → Seed₂ → Output) :
    Input → Seed₁ × Seed₂ → Output :=
  fun x s => g (f x s.1) s.2

/-- Condensers are monotone: larger input min-entropy, smaller output min-entropy, and larger
error preserve the condenser property. -/
theorem IsCondenser.mono [Fintype Seed] [Nonempty Seed] [Fintype Output]
    {cond : Input → Seed → Output} {k k₁ k' k'₁ : ℝ} {ε ε' : ℝ≥0}
    (h : IsCondenser cond k k' ε) (hk : k ≤ k₁) (hk' : k'₁ ≤ k') (hε : ε ≤ ε') :
    IsCondenser cond k₁ k'₁ ε' :=
  fun source hsource => (h source (hk.trans hsource)).mono hk' hε

/-- Strong condensers are monotone in input min-entropy, output min-entropy, and error. -/
theorem IsStrongCondenser.mono [Fintype Seed] [Nonempty Seed] [Fintype Output]
    {cond : Input → Seed → Output} {k k₁ k' k'₁ : ℝ} {ε ε' : ℝ≥0}
    (h : IsStrongCondenser cond k k' ε) (hk : k ≤ k₁) (hk' : k'₁ ≤ k') (hε : ε ≤ ε') :
    IsStrongCondenser cond k₁ k'₁ ε' := by
  intro source hsource
  obtain ⟨q, hq, hclose⟩ := h source (hk.trans hsource)
  exact ⟨q, fun s => hk'.trans (hq s), StatisticallyClose.mono hε hclose⟩

/-- **Every strong condenser is a condenser**: discarding the revealed seed preserves the output
min-entropy lower bound and cannot increase statistical distance. -/
theorem IsStrongCondenser.isCondenser [Fintype Seed] [Nonempty Seed] [Fintype Output]
    {cond : Input → Seed → Output} {k k' : ℝ} {ε : ℝ≥0}
    (h : IsStrongCondenser cond k k' ε) : IsCondenser cond k k' ε := by
  intro source hsource
  obtain ⟨q, hq, hclose⟩ := h source hsource
  refine ⟨(PMF.uniformOfFintype Seed).bind q, le_minEntropy_bind _ _ fun s _ => hq s, ?_⟩
  have h1 : (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, cond x s)).map
      Prod.snd = source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => cond x s := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have h2 : ((PMF.uniformOfFintype Seed).bind fun s => (q s).map (s, ·)).map Prod.snd =
      (PMF.uniformOfFintype Seed).bind q := by
    rw [PMF.map_bind]
    refine congrArg ((PMF.uniformOfFintype Seed).bind ·) (funext fun s => ?_)
    exact (PMF.map_comp _ _ _).trans (PMF.map_id _)
  rw [← h1, ← h2]
  exact hclose.map Prod.snd

/-- The joint distribution `(seed, cond x seed)` of a strong `(k, k', ε)`-condenser is a
`(log₂ |Seed| + k', ε)`-source. -/
theorem IsStrongCondenser.isSource_joint [Fintype Seed] [Nonempty Seed] [Fintype Output]
    {cond : Input → Seed → Output} {k k' : ℝ} {ε : ℝ≥0}
    (h : IsStrongCondenser cond k k' ε) {source : PMF Input} (hsource : k ≤ minEntropy source) :
    IsSource (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, cond x s))
      (Real.logb 2 (Fintype.card Seed) + k') ε := by
  obtain ⟨q, hq, hclose⟩ := h source hsource
  refine ⟨(PMF.uniformOfFintype Seed).bind fun s => (q s).map (s, ·), ?_, hclose⟩
  rw [le_minEntropy_iff]
  rintro ⟨s, y⟩
  rw [bind_map_prodMk_apply, ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, neg_add, Real.rpow_add two_pos, Real.rpow_neg zero_le_two,
    Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast Fintype.card_pos (α := Seed))]
  exact mul_le_mul_of_nonneg_left ((le_minEntropy_iff (q s)).mp (hq s) y) (by positivity)

/-- Every seeded `(k, ε)`-extractor is a `(k, log₂ |Output|, ε)`-condenser. -/
theorem IsCondenser.of_isExtractor [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [Nonempty Output] {ext : Input → Seed → Output} {k : ℝ} {ε : ℝ≥0}
    (h : IsExtractor ext k ε) : IsCondenser ext k (Real.logb 2 (Fintype.card Output)) ε :=
  fun source hsource => ⟨PMF.uniformOfFintype Output, by simp, h source hsource⟩

/-- Every strong seeded `(k, ε)`-extractor is a strong `(k, log₂ |Output|, ε)`-condenser. -/
theorem IsStrongCondenser.of_isStrongExtractor [Fintype Seed] [Nonempty Seed] [Fintype Output]
    [Nonempty Output] {ext : Input → Seed → Output} {k : ℝ} {ε : ℝ≥0}
    (h : IsStrongExtractor ext k ε) :
    IsStrongCondenser ext k (Real.logb 2 (Fintype.card Output)) ε := by
  intro source hsource
  refine ⟨fun _ => PMF.uniformOfFintype Output, fun _ => by simp, ?_⟩
  rw [StatisticallyClose]
  dsimp only
  rw [uniformOfFintype_prod]
  exact h source hsource

/-- **Flat-source reduction for condensers.** To prove that `cond` is a `(log₂ K, k', ε)`-condenser
on a finite input domain, it suffices to verify the condition on every flat distribution supported
on `K` inputs. -/
theorem IsCondenser.of_flat [Finite Input] [Fintype Seed] [Nonempty Seed] [Fintype Output]
    {cond : Input → Seed → Output} {K : ℕ} (hK : K ≠ 0) {k' : ℝ} {ε : ℝ≥0}
    (hflat : ∀ S : Finset Input, ∀ hS : #S = K,
      IsSource ((uniformOfFinset S (card_ne_zero.mp (hS.trans_ne hK))).bind
        fun x => (PMF.uniformOfFintype Seed).map fun s => cond x s) k' ε) :
    IsCondenser cond (Real.logb 2 K) k' ε := by
  let := Fintype.ofFinite Input
  intro source hsource
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hmass : ∀ x, (source x).toReal ≤ (K : ℝ)⁻¹ := fun x => by
    have h := (le_minEntropy_iff source).mp hsource x
    rwa [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hKpos] at h
  obtain ⟨mix, hmix⟩ := exists_eq_bind_uniformOfFinset source hK hmass
  rw [hmix, PMF.bind_bind]
  exact isSource_bind mix _ fun S _ => hflat S.1 S.2

/-- **Flat-source reduction for strong condensers.** To prove that `cond` is a strong
`(log₂ K, k', ε)`-condenser on a finite input domain, it suffices to verify the strong condenser
property on every flat distribution supported on `K` inputs. -/
theorem IsStrongCondenser.of_flat [Finite Input] [Fintype Seed] [Nonempty Seed] [Fintype Output]
    {cond : Input → Seed → Output} {K : ℕ} (hK : K ≠ 0) {k' : ℝ} {ε : ℝ≥0}
    (hflat : ∀ S : Finset Input, ∀ hS : #S = K,
      ∃ q : Seed → PMF Output, (∀ s, k' ≤ minEntropy (q s)) ∧
        StatisticallyClose
          ((uniformOfFinset S (card_ne_zero.mp (hS.trans_ne hK))).bind
            fun x => (PMF.uniformOfFintype Seed).map fun s => (s, cond x s))
          ((PMF.uniformOfFintype Seed).bind fun s => (q s).map (s, ·)) ε) :
    IsStrongCondenser cond (Real.logb 2 K) k' ε := by
  let := Fintype.ofFinite Input
  intro source hsource
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hmass : ∀ x, (source x).toReal ≤ (K : ℝ)⁻¹ := fun x => by
    have h := (le_minEntropy_iff source).mp hsource x
    rwa [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hKpos] at h
  obtain ⟨mix, hmix⟩ := exists_eq_bind_uniformOfFinset source hK hmass
  choose q hq using fun S : {S : Finset Input // #S = K} => hflat S.1 S.2
  refine ⟨fun s => mix.bind fun S => q S s, fun s => le_minEntropy_bind _ _ fun S _ => (hq S).1 s,
    ?_⟩
  have hL : (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, cond x s)) =
      mix.bind fun S => (uniformOfFinset S.1 (card_ne_zero.mp (S.2.trans_ne hK))).bind
        fun x => (PMF.uniformOfFintype Seed).map fun s => (s, cond x s) := by
    rw [hmix, PMF.bind_bind]
  have hR : ((PMF.uniformOfFintype Seed).bind fun s => (mix.bind fun S => q S s).map (s, ·)) =
      mix.bind fun S => (PMF.uniformOfFintype Seed).bind fun s => (q S s).map (s, ·) := by
    simp only [PMF.map_bind]
    exact PMF.bind_comm _ _ _
  rw [StatisticallyClose, hL, hR]
  calc
    dist _ _ ≤ ∑ S, (mix S).toReal *
        dist ((uniformOfFinset S.1 (card_ne_zero.mp (S.2.trans_ne hK))).bind
            fun x => (PMF.uniformOfFintype Seed).map fun s => (s, cond x s))
          ((PMF.uniformOfFintype Seed).bind fun s => (q S s).map (s, ·)) :=
      dist_bind_right_le mix _ _
    _ ≤ ∑ S, (mix S).toReal * (ε : ℝ) :=
      sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hq S).2 ENNReal.toReal_nonneg
    _ = ε := by rw [← sum_mul, sum_toReal, one_mul]

/-- **Sequential composition of condensers.** Applying a `(k, k₁, ε₁)`-condenser followed by a
`(k₁, k₂, ε₂)`-condenser with independent seeds yields a `(k, k₂, ε₁ + ε₂)`-condenser. -/
theorem IsCondenser.comp_isCondenser [Fintype Seed₁] [Nonempty Seed₁] [Fintype Seed₂]
    [Nonempty Seed₂] [Fintype Mid] [Fintype Output]
    {c₁ : Input → Seed₁ → Mid} {c₂ : Mid → Seed₂ → Output}
    {k k₁ k₂ : ℝ} {ε₁ ε₂ : ℝ≥0}
    (hc₁ : IsCondenser c₁ k k₁ ε₁) (hc₂ : IsCondenser c₂ k₁ k₂ ε₂) :
    IsCondenser (composeSeeded c₁ c₂) k k₂ (ε₁ + ε₂) := by
  intro source hsource
  obtain ⟨q₁, hq₁, hclose₁⟩ := hc₁ source hsource
  obtain ⟨q₂, hq₂, hclose₂⟩ := hc₂ q₁ hq₁
  have hstep : (source.bind fun x => (PMF.uniformOfFintype (Seed₁ × Seed₂)).map
      fun s => composeSeeded c₁ c₂ x s) =
      (source.bind fun x => (PMF.uniformOfFintype Seed₁).map fun s₁ => c₁ x s₁).bind
        fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ => c₂ y s₂ := by
    rw [PMF.bind_bind]
    refine congrArg (source.bind ·) (funext fun x => ?_)
    rw [← uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype Seed₁).bind ·) (funext fun s₁ => ?_)
    simp only [PMF.map_comp, Function.comp_def, composeSeeded]
  refine ⟨q₂, hq₂, ?_⟩
  rw [StatisticallyClose, hstep]
  calc
    dist _ q₂ ≤ dist ((source.bind fun x => (PMF.uniformOfFintype Seed₁).map fun s₁ => c₁ x s₁).bind
          fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ => c₂ y s₂)
        (q₁.bind fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ => c₂ y s₂) +
      dist (q₁.bind fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ => c₂ y s₂) q₂ :=
      dist_triangle _ _ _
    _ ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := add_le_add ((dist_bind_le _ _ _).trans hclose₁) hclose₂
    _ = ((ε₁ + ε₂ : ℝ≥0) : ℝ) := by push_cast; rfl

/-- **Composing a condenser with an extractor.** Applying a `(k, k', ε₁)`-condenser followed by a
`(k', ε₂)`-extractor with an independent seed yields a `(k, ε₁ + ε₂)`-extractor. -/
theorem IsCondenser.comp_isExtractor [Fintype Seed₁] [Nonempty Seed₁] [Fintype Seed₂]
    [Nonempty Seed₂] [Fintype Mid] [Fintype Output] [Nonempty Output]
    {cond : Input → Seed₁ → Mid} {ext : Mid → Seed₂ → Output}
    {k k' ε₂ : ℝ} {ε₁ : ℝ≥0}
    (hcond : IsCondenser cond k k' ε₁) (hext : IsExtractor ext k' ε₂) :
    IsExtractor (composeSeeded cond ext) k (ε₁ + ε₂) := by
  intro source hsource
  have hstep : (source.bind fun x => (PMF.uniformOfFintype (Seed₁ × Seed₂)).map
      fun s => composeSeeded cond ext x s) =
      (source.bind fun x => (PMF.uniformOfFintype Seed₁).map fun s₁ => cond x s₁).bind
        fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ => ext y s₂ := by
    rw [PMF.bind_bind]
    refine congrArg (source.bind ·) (funext fun x => ?_)
    rw [← uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype Seed₁).bind ·) (funext fun s₁ => ?_)
    simp only [PMF.map_comp, Function.comp_def, composeSeeded]
  rw [hstep]
  exact hext.dist_le_of_isSource (hcond source hsource)

/-- **Sequential composition of strong condensers.** Composing a strong `(k, k₁, ε₁)`-condenser
with a strong `(k₁, k₂, ε₂)`-condenser using independent seeds produces a strong
`(k, k₂, ε₁ + ε₂)`-condenser. -/
theorem IsStrongCondenser.comp_isStrongCondenser [Fintype Seed₁] [Nonempty Seed₁] [Fintype Seed₂]
    [Nonempty Seed₂] [Fintype Mid] [Fintype Output]
    {c₁ : Input → Seed₁ → Mid} {c₂ : Mid → Seed₂ → Output}
    {k k₁ k₂ : ℝ} {ε₁ ε₂ : ℝ≥0}
    (hc₁ : IsStrongCondenser c₁ k k₁ ε₁) (hc₂ : IsStrongCondenser c₂ k₁ k₂ ε₂) :
    IsStrongCondenser (composeSeeded c₁ c₂) k k₂ (ε₁ + ε₂) := by
  intro source hsource
  obtain ⟨q₁, hq₁, hclose₁⟩ := hc₁ source hsource
  choose q₂ hq₂ using fun s₁ => hc₂ (q₁ s₁) (hq₁ s₁)
  let kernel : Seed₁ × Mid → PMF ((Seed₁ × Seed₂) × Output) :=
    fun p => (PMF.uniformOfFintype Seed₂).map fun s₂ => ((p.1, s₂), c₂ p.2 s₂)
  have hL : (source.bind fun x => (PMF.uniformOfFintype (Seed₁ × Seed₂)).map
      fun s => (s, composeSeeded c₁ c₂ x s)) =
      (source.bind fun x => (PMF.uniformOfFintype Seed₁).map fun s₁ => (s₁, c₁ x s₁)).bind
        kernel := by
    rw [PMF.bind_bind]
    refine congrArg (source.bind ·) (funext fun x => ?_)
    rw [← uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype Seed₁).bind ·) (funext fun s₁ => ?_)
    simp only [PMF.map_comp, Function.comp_def, kernel, composeSeeded]
  have hmid : ((PMF.uniformOfFintype Seed₁).bind fun s₁ => (q₁ s₁).map (s₁, ·)).bind kernel =
      (PMF.uniformOfFintype Seed₁).bind fun s₁ =>
        ((q₁ s₁).bind fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ => (s₂, c₂ y s₂)).map
          fun p => ((s₁, p.1), p.2) := by
    rw [PMF.bind_bind]
    refine congrArg ((PMF.uniformOfFintype Seed₁).bind ·) (funext fun s₁ => ?_)
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg ((q₁ s₁).bind ·) (funext fun y => ?_)
    simp only [PMF.map_comp, Function.comp_def, kernel]
  have hR : ((PMF.uniformOfFintype (Seed₁ × Seed₂)).bind fun s => (q₂ s.1 s.2).map (s, ·)) =
      (PMF.uniformOfFintype Seed₁).bind fun s₁ =>
        ((PMF.uniformOfFintype Seed₂).bind fun s₂ => (q₂ s₁ s₂).map (s₂, ·)).map
          fun p => ((s₁, p.1), p.2) := by
    rw [← uniformOfFintype_prod, PMF.bind_bind]
    refine congrArg ((PMF.uniformOfFintype Seed₁).bind ·) (funext fun s₁ => ?_)
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg ((PMF.uniformOfFintype Seed₂).bind ·) (funext fun s₂ => ?_)
    simp only [PMF.map_comp, Function.comp_def]
  refine ⟨fun s => q₂ s.1 s.2, fun s => (hq₂ s.1).1 s.2, ?_⟩
  rw [StatisticallyClose, hL]
  calc
    dist _ _ ≤ dist ((source.bind fun x => (PMF.uniformOfFintype Seed₁).map fun s₁ =>
            (s₁, c₁ x s₁)).bind kernel)
          (((PMF.uniformOfFintype Seed₁).bind fun s₁ => (q₁ s₁).map (s₁, ·)).bind kernel) +
        dist (((PMF.uniformOfFintype Seed₁).bind fun s₁ => (q₁ s₁).map (s₁, ·)).bind kernel)
          ((PMF.uniformOfFintype (Seed₁ × Seed₂)).bind fun s => (q₂ s.1 s.2).map (s, ·)) :=
      dist_triangle _ _ _
    _ ≤ (ε₁ : ℝ) + (ε₂ : ℝ) := by
      refine add_le_add ((dist_bind_le _ _ kernel).trans hclose₁) ?_
      rw [hmid, hR]
      calc
        dist _ _ ≤ ∑ s₁, ((PMF.uniformOfFintype Seed₁) s₁).toReal *
            dist (((q₁ s₁).bind fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ =>
                (s₂, c₂ y s₂)).map fun p => ((s₁, p.1), p.2))
              (((PMF.uniformOfFintype Seed₂).bind fun s₂ => (q₂ s₁ s₂).map (s₂, ·)).map
                fun p => ((s₁, p.1), p.2)) :=
          dist_bind_right_le _ _ _
        _ ≤ ∑ s₁, ((PMF.uniformOfFintype Seed₁) s₁).toReal * (ε₂ : ℝ) := by
          refine sum_le_sum fun s₁ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact (dist_map_le _ _ _).trans (hq₂ s₁).2
        _ = ε₂ := by rw [← sum_mul, sum_toReal, one_mul]
    _ = ((ε₁ + ε₂ : ℝ≥0) : ℝ) := by push_cast; rfl

/-- **Composing a strong condenser with a strong extractor.** Applying a strong
`(k, k', ε₁)`-condenser followed by a strong `(k', ε₂)`-extractor with independent seeds yields
a strong `(k, ε₁ + ε₂)`-extractor. -/
theorem IsStrongCondenser.comp_isStrongExtractor [Fintype Seed₁] [Nonempty Seed₁] [Fintype Seed₂]
    [Nonempty Seed₂] [Fintype Mid] [Fintype Output] [Nonempty Output]
    {cond : Input → Seed₁ → Mid} {ext : Mid → Seed₂ → Output}
    {k k' ε₂ : ℝ} {ε₁ : ℝ≥0}
    (hcond : IsStrongCondenser cond k k' ε₁) (hext : IsStrongExtractor ext k' ε₂) :
    IsStrongExtractor (composeSeeded cond ext) k (ε₁ + ε₂) := by
  intro source hsource
  obtain ⟨q₁, hq₁, hclose₁⟩ := hcond source hsource
  let kernel : Seed₁ × Mid → PMF ((Seed₁ × Seed₂) × Output) :=
    fun p => (PMF.uniformOfFintype Seed₂).map fun s₂ => ((p.1, s₂), ext p.2 s₂)
  have hL : (source.bind fun x => (PMF.uniformOfFintype (Seed₁ × Seed₂)).map
      fun s => (s, composeSeeded cond ext x s)) =
      (source.bind fun x => (PMF.uniformOfFintype Seed₁).map fun s₁ => (s₁, cond x s₁)).bind
        kernel := by
    rw [PMF.bind_bind]
    refine congrArg (source.bind ·) (funext fun x => ?_)
    rw [← uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype Seed₁).bind ·) (funext fun s₁ => ?_)
    simp only [PMF.map_comp, Function.comp_def, kernel, composeSeeded]
  have hmid : ((PMF.uniformOfFintype Seed₁).bind fun s₁ => (q₁ s₁).map (s₁, ·)).bind kernel =
      (PMF.uniformOfFintype Seed₁).bind fun s₁ =>
        ((q₁ s₁).bind fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ => (s₂, ext y s₂)).map
          fun p => ((s₁, p.1), p.2) := by
    rw [PMF.bind_bind]
    refine congrArg ((PMF.uniformOfFintype Seed₁).bind ·) (funext fun s₁ => ?_)
    rw [PMF.bind_map, PMF.map_bind]
    refine congrArg ((q₁ s₁).bind ·) (funext fun y => ?_)
    simp only [PMF.map_comp, Function.comp_def, kernel]
  have hU : PMF.uniformOfFintype ((Seed₁ × Seed₂) × Output) =
      (PMF.uniformOfFintype Seed₁).bind fun s₁ =>
        (PMF.uniformOfFintype (Seed₂ × Output)).map fun p => ((s₁, p.1), p.2) := by
    let e : Seed₁ × (Seed₂ × Output) ≃ (Seed₁ × Seed₂) × Output :=
      (Equiv.prodAssoc Seed₁ Seed₂ Output).symm
    rw [← uniformOfFintype_map_equiv e, ← uniformOfFintype_prod, PMF.map_bind]
    refine congrArg ((PMF.uniformOfFintype Seed₁).bind ·) (funext fun s₁ => ?_)
    simp only [PMF.map_comp, Function.comp_def, e, Equiv.prodAssoc_symm_apply]
  rw [hL]
  calc
    dist _ _ ≤ dist ((source.bind fun x => (PMF.uniformOfFintype Seed₁).map fun s₁ =>
            (s₁, cond x s₁)).bind kernel)
          (((PMF.uniformOfFintype Seed₁).bind fun s₁ => (q₁ s₁).map (s₁, ·)).bind kernel) +
        dist (((PMF.uniformOfFintype Seed₁).bind fun s₁ => (q₁ s₁).map (s₁, ·)).bind kernel)
          (PMF.uniformOfFintype ((Seed₁ × Seed₂) × Output)) :=
      dist_triangle _ _ _
    _ ≤ (ε₁ : ℝ) + ε₂ := by
      refine add_le_add ((dist_bind_le _ _ kernel).trans hclose₁) ?_
      rw [hmid, hU]
      calc
        dist _ _ ≤ ∑ s₁, ((PMF.uniformOfFintype Seed₁) s₁).toReal *
            dist (((q₁ s₁).bind fun y => (PMF.uniformOfFintype Seed₂).map fun s₂ =>
                (s₂, ext y s₂)).map fun p => ((s₁, p.1), p.2))
              ((PMF.uniformOfFintype (Seed₂ × Output)).map fun p => ((s₁, p.1), p.2)) :=
          dist_bind_right_le _ _ _
        _ ≤ ∑ s₁, ((PMF.uniformOfFintype Seed₁) s₁).toReal * ε₂ := by
          refine sum_le_sum fun s₁ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact (dist_map_le _ _ _).trans (hext (q₁ s₁) (hq₁ s₁))
        _ = ε₂ := by rw [← sum_mul, sum_toReal, one_mul]

end Condensers

/-! ### Unbalanced lossless bipartite expanders and lossless condensers -/

section ExpanderCondenserEquivalence

variable {Input Seed Output : Type*}

/-- The seeded bipartite graph of `Γ : Input → Seed → Output`: left vertex `x` is adjacent to
`(s, y)` precisely when `Γ x s = y`. Every left vertex has degree exactly `|Seed|`. -/
@[expose] def seededGraph (Γ : Input → Seed → Output) : Input → Seed × Output → Prop :=
  fun x p => Γ x p.1 = p.2

/-- The unseeded bipartite graph of `Γ : Input → Seed → Output`: left vertex `x` is adjacent to
`y` when `Γ x s = y` for some seed `s`. -/
@[expose] def imageGraph (Γ : Input → Seed → Output) : Input → Output → Prop :=
  fun x y => ∃ s, Γ x s = y

instance instDecidableSeededGraph [DecidableEq Output] (Γ : Input → Seed → Output)
    (x : Input) (p : Seed × Output) : Decidable (seededGraph Γ x p) :=
  inferInstanceAs (Decidable (Γ x p.1 = p.2))

instance instDecidableImageGraph [Fintype Seed] [DecidableEq Output] (Γ : Input → Seed → Output)
    (x : Input) (y : Output) : Decidable (imageGraph Γ x y) :=
  Fintype.decidableExistsFintype

/-- Every left vertex of `seededGraph Γ` has exactly `|Seed|` neighbors. -/
theorem card_bipartiteAbove_seededGraph [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (Γ : Input → Seed → Output) (x : Input) :
    #(univ.bipartiteAbove (seededGraph Γ) x) = Fintype.card Seed := by
  classical
  have h : univ.bipartiteAbove (seededGraph Γ) x = univ.image (fun s => (s, Γ x s)) := by
    ext ⟨s, y⟩
    simp [seededGraph, mem_bipartiteAbove, eq_comm]
  rw [h, card_image_of_injective _ fun s₁ s₂ hs => (Prod.mk.inj hs).1, card_univ]

/-- `seededGraph Γ` has left degrees bounded by `|Seed|`. -/
theorem isLeftBounded_seededGraph [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (Γ : Input → Seed → Output) :
    IsLeftBounded (seededGraph Γ) (Fintype.card Seed) :=
  fun x => (card_bipartiteAbove_seededGraph Γ x).le

/-- The neighbors of `S` in `seededGraph Γ` decompose seed-by-seed into the images
`S.image (Γ · s)`. -/
theorem card_neighbors_seededGraph [Fintype Seed] [Fintype Output] [DecidableEq Output]
    (Γ : Input → Seed → Output) (S : Finset Input) :
    #(neighbors (seededGraph Γ) S) = ∑ s : Seed, #(S.image fun x => Γ x s) := by
  classical
  have hEq : neighbors (seededGraph Γ) S =
      univ.biUnion fun s : Seed => (S.image fun x => Γ x s).map
        ⟨fun y => (s, y), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨s, y⟩
    simp only [mem_neighbors, seededGraph, mem_biUnion, mem_univ, mem_map, mem_image, true_and]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨s, y, ⟨x, hx, hxy⟩, rfl⟩
    · rintro ⟨s', y', ⟨x, hx, hxy⟩, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨x, hx, hxy⟩
  rw [hEq, card_biUnion]
  · refine sum_congr rfl fun s _ => card_map _
  · intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro p hp₁ hp₂
    simp only [mem_map, mem_image] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, h2⟩ := hp₂
    exact hne (Prod.mk.inj h2).1.symm

/-- Exact excess mass of the deterministic image of a flat distribution: it equals the fraction
of colliding inputs `1 - |S.image f| / |S|`. -/
private theorem excessMass_map_uniformOfFinset {α β : Type*} [Finite α] [Fintype β]
    [DecidableEq β] (S : Finset α) (hS : S.Nonempty) (f : α → β) :
    excessMass ((uniformOfFinset S hS).map f) (Real.logb 2 #S) =
      1 - (#(S.image f) : ℝ) / (#S : ℝ) := by
  classical
  let := Fintype.ofFinite α
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have hτ : (2 : ℝ) ^ (-Real.logb 2 (#S : ℝ)) = (#S : ℝ)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hSpos]
  have hmass (b : β) : (((uniformOfFinset S hS).map f) b).toReal =
      (#(S.filter fun a => f a = b) : ℝ) / (#S : ℝ) := by
    rw [map_apply_toReal]
    have hsum : (∑ a : α, if b = f a then ((uniformOfFinset S hS) a).toReal else 0) =
        ∑ a ∈ S.filter fun a => f a = b, (#S : ℝ)⁻¹ := by
      rw [← sum_filter]
      have hsub : (univ.filter fun a => b = f a) ∩ S = S.filter fun a => f a = b := by
        ext a
        simp [eq_comm, and_comm]
      rw [← sum_subset (inter_subset_left (s₁ := univ.filter fun a => b = f a) (s₂ := S))]
      · rw [hsub]
        refine sum_congr rfl fun a ha => ?_
        rw [uniformOfFinset_apply, ite_eq_left (mem_filter.mp ha).1, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      · intro a ha hnot
        have haS : a ∉ S := fun h => hnot (mem_inter.mpr ⟨ha, h⟩)
        rw [uniformOfFinset_apply, ite_eq_right haS, ENNReal.toReal_zero]
    rw [hsum, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [excessMass]
  have hterm (b : β) :
      max ((((uniformOfFinset S hS).map f) b).toReal - 2 ^ (-Real.logb 2 (#S : ℝ))) 0 =
        if b ∈ S.image f then ((#(S.filter fun a => f a = b) : ℝ) - 1) / (#S : ℝ) else 0 := by
    rw [hmass, hτ]
    by_cases hb : b ∈ S.image f
    · rw [ite_eq_left hb]
      obtain ⟨a, haS, rfl⟩ := mem_image.mp hb
      have h1_nat : 1 ≤ #(S.filter fun x => f x = f a) :=
        Nat.succ_le_of_lt (card_pos.mpr ⟨a, mem_filter.mpr ⟨haS, rfl⟩⟩)
      have h1 : (1 : ℝ) ≤ #(S.filter fun x => f x = f a) := by exact_mod_cast h1_nat
      rw [← one_div, ← sub_div, max_eq_left (div_nonneg (by linarith) hSpos.le)]
    · rw [ite_eq_right hb]
      have h0 : #(S.filter fun a => f a = b) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro a haS hfab
        exact hb (mem_image.mpr ⟨a, haS, hfab⟩)
      rw [h0, Nat.cast_zero, zero_div, zero_sub, max_eq_right (neg_nonpos.mpr (by positivity))]
  simp_rw [hterm, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div, sum_sub_distrib,
    sum_const, nsmul_eq_mul, mul_one]
  have hfib : (∑ b ∈ S.image f, (#(S.filter fun a => f a = b) : ℝ)) = (#S : ℝ) := by
    exact_mod_cast (card_eq_sum_card_image f S).symm
  rw [hfib, sub_div, div_self hSpos.ne']

/-- **Lossless expander implies strong lossless condenser.** If `K ≤ |Output|` and every
`K`-subset of inputs has at least `(1 - ε) * |Seed| * K` neighbors in `seededGraph Γ`, then `Γ`
is a strong lossless `(log₂ K, log₂ K, ε)`-condenser. -/
theorem isStrongCondenser_of_vertexExpansion [Finite Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [DecidableEq Output]
    {Γ : Input → Seed → Output} {K : ℕ} (hK : K ≠ 0) (hKout : K ≤ Fintype.card Output) {ε : ℝ≥0}
    (hexp : ∀ S : Finset Input, #S = K →
      ((1 - (ε : ℝ)) * Fintype.card Seed) * K ≤ #(neighbors (seededGraph Γ) S)) :
    IsStrongCondenser Γ (Real.logb 2 K) (Real.logb 2 K) ε := by
  let := Fintype.ofFinite Input
  refine IsStrongCondenser.of_flat hK fun S hS => ?_
  have hS_ne : S.Nonempty := card_ne_zero.mp (hS.trans_ne hK)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hDpos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos (α := Seed)
  have h2K : (2 : ℝ) ^ Real.logb 2 (K : ℝ) ≤ Fintype.card Output := by
    rw [Real.rpow_logb two_pos (by norm_num) hKpos]
    exact_mod_cast hKout
  have hproj (s : Seed) : ∃ q : PMF Output, Real.logb 2 K ≤ minEntropy q ∧
      dist ((uniformOfFinset S hS_ne).map fun x => Γ x s) q =
        1 - (#(S.image fun x => Γ x s) : ℝ) / K := by
    obtain ⟨q, hq, hdist⟩ := exists_le_minEntropy_dist_eq_excessMass
      ((uniformOfFinset S hS_ne).map fun x => Γ x s) h2K
    refine ⟨q, hq, hdist.trans ?_⟩
    simpa only [hS] using excessMass_map_uniformOfFinset S hS_ne (fun x => Γ x s)
  choose q hq hdist using hproj
  refine ⟨q, hq, ?_⟩
  have hcomm : ((uniformOfFinset S hS_ne).bind fun x =>
      (PMF.uniformOfFintype Seed).map fun s => (s, Γ x s)) =
      (PMF.uniformOfFintype Seed).bind fun s =>
        ((uniformOfFinset S hS_ne).map fun x => Γ x s).map (s, ·) := by
    simp only [PMF.map]
    rw [PMF.bind_comm]
    refine congrArg ((PMF.uniformOfFintype Seed).bind ·) (funext fun s => ?_)
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [StatisticallyClose, hcomm, dist_bind_pair]
  have hexpS : ((1 - (ε : ℝ)) * Fintype.card Seed) * K ≤
      ∑ s : Seed, (#(S.image fun x => Γ x s) : ℝ) := by
    simpa only [card_neighbors_seededGraph, Nat.cast_sum] using hexp S hS
  calc
    ∑ s : Seed, ((PMF.uniformOfFintype Seed) s).toReal *
        dist ((uniformOfFinset S hS_ne).map fun x => Γ x s) (q s)
      = (Fintype.card Seed : ℝ)⁻¹ *
          ∑ s : Seed, (1 - (#(S.image fun x => Γ x s) : ℝ) / K) := by
        simp_rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hdist,
          ← mul_sum]
    _ = 1 - (∑ s : Seed, (#(S.image fun x => Γ x s) : ℝ)) / ((Fintype.card Seed : ℝ) * K) := by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_div]
        field_simp
    _ ≤ ε := by
        have hdiv : 1 - (ε : ℝ) ≤
            (∑ s : Seed, (#(S.image fun x => Γ x s) : ℝ)) / ((Fintype.card Seed : ℝ) * K) := by
          rw [le_div_iff₀ (mul_pos hDpos hKpos)]
          linarith
        linarith

/-- **Strong lossless condenser implies lossless vertex expansion.** -/
theorem vertexExpansion_of_isStrongCondenser [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [DecidableEq Output]
    {Γ : Input → Seed → Output} {K : ℕ} (hK : K ≠ 0) {ε : ℝ≥0}
    (hcond : IsStrongCondenser Γ (Real.logb 2 K) (Real.logb 2 K) ε) :
    ∀ S : Finset Input, #S = K →
      ((1 - (ε : ℝ)) * Fintype.card Seed) * K ≤ #(neighbors (seededGraph Γ) S) := by
  classical
  intro S hS
  have hS_ne : S.Nonempty := card_ne_zero.mp (hS.trans_ne hK)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hDpos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos (α := Seed)
  have hflat : Real.logb 2 K ≤ minEntropy (uniformOfFinset S hS_ne) := by
    rw [minEntropy_uniformOfFinset, hS]
  obtain ⟨q, hq, hclose⟩ := hcond.isSource_joint hflat
  set J := (uniformOfFinset S hS_ne).bind fun x =>
    (PMF.uniformOfFintype Seed).map fun s => (s, Γ x s)
  set N : Finset (Seed × Output) := neighbors (seededGraph Γ) S
  have hJN : (J.toOuterMeasure (N : Set (Seed × Output))).toReal = 1 := by
    have hsupp : J.support ⊆ (N : Set (Seed × Output)) := by
      intro p hp
      simp only [J, PMF.support_bind, Set.mem_iUnion, PMF.support_map, Set.mem_image] at hp
      obtain ⟨x, hx, s, -, rfl⟩ := hp
      rw [mem_support_uniformOfFinset_iff] at hx
      exact mem_coe.mpr (mem_neighbors.mpr ⟨x, hx, rfl⟩)
    have h1 : J.toOuterMeasure (N : Set (Seed × Output)) = 1 :=
      (J.toOuterMeasure_apply_eq_one_iff _).mpr fun p hp => hsupp hp
    rw [h1, ENNReal.toReal_one]
  have hqN : (q.toOuterMeasure (N : Set (Seed × Output))).toReal ≤
      (#N : ℝ) / ((Fintype.card Seed : ℝ) * K) := by
    rw [toOuterMeasure_apply_toReal]
    simp_rw [Finset.mem_coe]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have hbound (p : Seed × Output) : (q p).toReal ≤ ((Fintype.card Seed : ℝ) * K)⁻¹ := by
      have h := (le_minEntropy_iff q).mp hq p
      rwa [neg_add, Real.rpow_add two_pos, Real.rpow_neg zero_le_two, Real.rpow_neg zero_le_two,
        Real.rpow_logb two_pos (by norm_num) hDpos, Real.rpow_logb two_pos (by norm_num) hKpos,
        ← mul_inv] at h
    calc
      ∑ p ∈ N, (q p).toReal ≤ ∑ _p ∈ N, ((Fintype.card Seed : ℝ) * K)⁻¹ :=
        sum_le_sum fun p _ => hbound p
      _ = (#N : ℝ) / ((Fintype.card Seed : ℝ) * K) := by
        rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hgap : 1 - (#N : ℝ) / ((Fintype.card Seed : ℝ) * K) ≤ ε := by
    have habs := abs_toOuterMeasure_toReal_sub_le_dist J q (N : Set (Seed × Output))
    have hle : (J.toOuterMeasure (N : Set (Seed × Output))).toReal -
        (q.toOuterMeasure (N : Set (Seed × Output))).toReal ≤ dist J q :=
      (le_abs_self _).trans habs
    have hdist : dist J q ≤ ε := hclose
    linarith
  have hdiv : 1 - (ε : ℝ) ≤ (#N : ℝ) / ((Fintype.card Seed : ℝ) * K) := by linarith
  rw [le_div_iff₀ (mul_pos hDpos hKpos)] at hdiv
  linarith

/-- **Exact equivalence between strong lossless condensers and unbalanced lossless bipartite
expanders.** Whenever `1 ≤ K ≤ |Output|`, `Γ` is a strong lossless `(log₂ K, log₂ K, ε)`-condenser
if and only if every `K`-subset of inputs has at least `(1 - ε) |Seed| K` neighbors in
`seededGraph Γ`. -/
theorem isStrongCondenser_iff_vertexExpansion [Finite Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [DecidableEq Output]
    {Γ : Input → Seed → Output} {K : ℕ} (hK : K ≠ 0) (hKout : K ≤ Fintype.card Output) (ε : ℝ≥0) :
    IsStrongCondenser Γ (Real.logb 2 K) (Real.logb 2 K) ε ↔
      ∀ S : Finset Input, #S = K →
        ((1 - (ε : ℝ)) * Fintype.card Seed) * K ≤ #(neighbors (seededGraph Γ) S) :=
  ⟨vertexExpansion_of_isStrongCondenser hK, isStrongCondenser_of_vertexExpansion hK hKout⟩

/-- **Exact equivalence between unseeded lossless condensers and unseeded lossless bipartite
expanders.** Whenever `K * |Seed| ≤ |Output|` and `K ≠ 0`, `Γ` is a lossless
`(log₂ K, log₂ K + log₂ |Seed|, ε)`-condenser if and only if every `K`-subset of inputs has at
least `(1 - ε) |Seed| K` neighbors in `imageGraph Γ`. -/
theorem isCondenser_iff_imageExpansion [Finite Input] [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [DecidableEq Output]
    {Γ : Input → Seed → Output} {K : ℕ} (hK : K ≠ 0)
    (hKout : K * Fintype.card Seed ≤ Fintype.card Output) (ε : ℝ≥0) :
    IsCondenser Γ (Real.logb 2 K) (Real.logb 2 K + Real.logb 2 (Fintype.card Seed)) ε ↔
      ∀ S : Finset Input, #S = K →
        ((1 - (ε : ℝ)) * Fintype.card Seed) * K ≤ #(neighbors (imageGraph Γ) S) := by
  classical
  let := Fintype.ofFinite Input
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have hDpos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos (α := Seed)
  have hKDpos : (0 : ℝ) < ((K * Fintype.card Seed : ℕ) : ℝ) := by
    exact_mod_cast mul_pos (Nat.pos_of_ne_zero hK) (Fintype.card_pos (α := Seed))
  have h2KD : (2 : ℝ) ^ Real.logb 2 ((K * Fintype.card Seed : ℕ) : ℝ) ≤ Fintype.card Output := by
    rw [Real.rpow_logb two_pos (by norm_num) hKDpos]
    exact_mod_cast hKout
  have hlog : Real.logb 2 K + Real.logb 2 (Fintype.card Seed) =
      Real.logb 2 ((K * Fintype.card Seed : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.logb_mul hKpos.ne' hDpos.ne']
  have hflat_eq (S : Finset Input) (hS : #S = K) :
      ((uniformOfFinset S (card_ne_zero.mp (hS.trans_ne hK))).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => Γ x s) =
      (uniformOfFinset (S ×ˢ (univ : Finset Seed))
        ((card_ne_zero.mp (hS.trans_ne hK)).product univ_nonempty)).map fun p => Γ p.1 p.2 := by
    ext y
    rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [uniformOfFinset_apply, PMF.uniformOfFintype_apply, mem_product, mem_univ, and_true,
      card_product, card_univ, Nat.cast_mul]
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, ite_eq_left hx]
      split_ifs with hy
      · have hS0 : (#S : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (card_ne_zero.mp (hS.trans_ne hK)).card_pos.ne'
        rw [ENNReal.mul_inv (Or.inl hS0) (Or.inl (ENNReal.natCast_ne_top _))]
      · simp
    · simp [hx]
  have himage_eq (S : Finset Input) :
      (S ×ˢ (univ : Finset Seed)).image (fun p => Γ p.1 p.2) = neighbors (imageGraph Γ) S := by
    ext y
    simp [imageGraph]
  constructor
  · intro hcond S hS
    have hS_ne : S.Nonempty := card_ne_zero.mp (hS.trans_ne hK)
    have hflat : Real.logb 2 K ≤ minEntropy (uniformOfFinset S hS_ne) := by
      rw [minEntropy_uniformOfFinset, hS]
    have hsrc := hcond (uniformOfFinset S hS_ne) hflat
    rw [hlog, isSource_iff_excessMass_le _ h2KD, hflat_eq S hS] at hsrc
    have hcard : #(S ×ˢ (univ : Finset Seed)) = K * Fintype.card Seed := by
      rw [card_product, card_univ, hS]
    have hex := excessMass_map_uniformOfFinset (S ×ˢ (univ : Finset Seed))
      (hS_ne.product univ_nonempty) (fun p => Γ p.1 p.2)
    rw [hcard, himage_eq] at hex
    rw [hex] at hsrc
    have hdiv : 1 - (ε : ℝ) ≤
        (#(neighbors (imageGraph Γ) S) : ℝ) / ((K * Fintype.card Seed : ℕ) : ℝ) := by linarith
    rw [le_div_iff₀ hKDpos] at hdiv
    push_cast at hdiv
    linarith
  · intro hexp
    refine IsCondenser.of_flat hK fun S hS => ?_
    have hS_ne : S.Nonempty := card_ne_zero.mp (hS.trans_ne hK)
    rw [hlog, isSource_iff_excessMass_le _ h2KD, hflat_eq S hS]
    have hcard : #(S ×ˢ (univ : Finset Seed)) = K * Fintype.card Seed := by
      rw [card_product, card_univ, hS]
    have hex := excessMass_map_uniformOfFinset (S ×ˢ (univ : Finset Seed))
      (hS_ne.product univ_nonempty) (fun p => Γ p.1 p.2)
    rw [hcard, himage_eq] at hex
    rw [hex]
    have hdiv : 1 - (ε : ℝ) ≤
        (#(neighbors (imageGraph Γ) S) : ℝ) / ((K * Fintype.card Seed : ℕ) : ℝ) := by
      rw [le_div_iff₀ hKDpos]
      push_cast
      linarith [hexp S hS]
    linarith

end ExpanderCondenserEquivalence

end Cslib.Computability.Derandomization
