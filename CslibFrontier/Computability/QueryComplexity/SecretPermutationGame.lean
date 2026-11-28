module

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Secret-Permutation Probing Game Bound

This module formalizes an adaptive `m`-round probing game against an oracle holding a uniformly
random secret permutation `π` of `Fin n`. In each round, the player adaptively submits either a
random coin query (returning `true` with independent probability `1 / (n + 1)`) or a point probe
`(i, s)` (returning `true` iff `π i = s`).

## Main definitions

* `CslibFrontier.Computability.QueryComplexity.PermProbeRequest`: single-round oracle requests
  (`random` or `probe i s`).
* `CslibFrontier.Computability.QueryComplexity.PermProbeStrategy`: adaptive randomized `m`-round
  query strategy over a measurable randomness space `Ω`.
* `CslibFrontier.Computability.QueryComplexity.permProbeAnswer`, `permProbePrefix`,
  `permProbeTranscript`, `permProbeEverYes`: oracle semantics and hitting event.

## Main results

* `CslibFrontier.Computability.QueryComplexity.secret_permutation_hitting_game_bound`: for any
  `δ ∈ (0, 1)` and round count `m ≤ 2^{-9 / δ} · n`, no adaptive randomized strategy causes the
  oracle to ever answer `true` with probability exceeding `2 δ / 5`.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal

/-- Request sent to the secret-permutation oracle in each round. -/
inductive PermProbeRequest (n : ℕ) : Type
  /-- Random hit test succeeding independently with probability `1 / (n + 1)`. -/
  | random : PermProbeRequest n
  /-- Point probe testing whether `π i = s`. -/
  | probe (i s : Fin n) : PermProbeRequest n
  deriving DecidableEq

instance {n : ℕ} : MeasurableSpace (PermProbeRequest n) := ⊤
instance {n : ℕ} : MeasurableSingletonClass (PermProbeRequest n) := ⟨fun _ ↦ trivial⟩

/-- Adaptive randomized `m`-round query strategy over randomness space `Ω`. -/
structure PermProbeStrategy (Ω : Type*) [MeasurableSpace Ω] (n m : ℕ) where
  /-- Round-`t` request given internal randomness `ω` and the `t` previous boolean answers. -/
  chooseReq : (t : Fin m) → Ω → (Fin t → Bool) → PermProbeRequest n
  /-- Measurability in `ω` for every history `h : Fin t → Bool`. -/
  measurable_chooseReq : ∀ t h, Measurable fun ω ↦ chooseReq t ω h

/-- Single-round oracle response given secret permutation `π` and uniform coin `c : Fin (n + 1)`
(`c.1 = 0` occurs with probability `1 / (n + 1)`). -/
def permProbeAnswer {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Fin (n + 1)) :
    PermProbeRequest n → Bool
  | .random => decide (c.1 = 0)
  | .probe i s => decide (π i = s)

/-- Prefix transcript of boolean oracle answers over the first `k` rounds (`k ≤ m`). -/
def permProbePrefix {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) : (k : ℕ) → k ≤ m → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
      let prev := permProbePrefix strat ω π coins k (Nat.le_of_succ_le hk)
      let t : Fin m := ⟨k, hk⟩
      let ans := permProbeAnswer π (coins t) (strat.chooseReq t ω prev)
      Fin.snoc prev ans

/-- Full `m`-round answer transcript of the secret-permutation probing game. -/
def permProbeTranscript {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) : Fin m → Bool :=
  permProbePrefix strat ω π coins m le_rfl

/-- Boolean indicator that the oracle ever answers `true` during the `m` rounds. -/
def permProbeEverYes {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) : Bool :=
  decide (∃ t : Fin m, permProbeTranscript strat ω π coins t = true)

private theorem permProbePrefix_apply_castAdd {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) {k : ℕ} (hk : k + 1 ≤ m) (j : Fin k) :
    permProbePrefix strat ω π coins (k + 1) hk (Fin.castSucc j) =
      permProbePrefix strat ω π coins k (Nat.le_of_succ_le hk) j := by
  simp [permProbePrefix, Fin.snoc_castSucc]

private theorem permProbePrefix_last {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) {k : ℕ} (hk : k + 1 ≤ m) :
    permProbePrefix strat ω π coins (k + 1) hk (Fin.last k) =
      permProbeAnswer π (coins ⟨k, hk⟩)
        (strat.chooseReq ⟨k, hk⟩ ω (permProbePrefix strat ω π coins k (Nat.le_of_succ_le hk))) := by
  simp [permProbePrefix, Fin.snoc_last]

private theorem permProbeTranscript_eq_prefix_last {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) :
    ∀ {r : ℕ} (hr : r ≤ m) (j : Fin r),
      permProbePrefix strat ω π coins r hr j =
        permProbeTranscript strat ω π coins ⟨j.1, j.2.trans_le hr⟩
  | r, hr, j => by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
      induction d generalizing r hr with
      | zero =>
          have hrm : r = m := by omega
          subst hrm
          rfl
      | succ d ih =>
          have hr1 : r + 1 ≤ m := by omega
          have hstep := permProbePrefix_apply_castAdd strat ω π coins hr1 j
          rw [← hstep]
          exact ih (r + 1) hr1 (Fin.castSucc j) (by omega)

private theorem exists_noPath_hit_of_permProbeEverYes {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (ω : Ω) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1))
    (hyes : permProbeEverYes strat ω π coins = true) :
    ∃ t₀ : Fin m,
      permProbeAnswer π (coins t₀) (strat.chooseReq t₀ ω (fun _ ↦ false)) = true := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < m, permProbeTranscript strat ω π coins ⟨k, hk⟩ = true := by
    rcases of_decide_eq_true hyes with ⟨⟨k, hk⟩, htr⟩
    exact ⟨k, hk, htr⟩
  let k₀ := Nat.find hex
  obtain ⟨hk₀, htr₀⟩ := Nat.find_spec hex
  have hprev_false : permProbePrefix strat ω π coins k₀ hk₀.le = fun _ ↦ false := by
    ext j
    rw [permProbeTranscript_eq_prefix_last strat ω π coins hk₀.le j]
    by_contra hne
    have htrue : permProbeTranscript strat ω π coins ⟨j.1, j.2.trans_le hk₀.le⟩ = true := by
      cases h : permProbeTranscript strat ω π coins ⟨j.1, j.2.trans_le hk₀.le⟩
      · exact (hne h).elim
      · rfl
    exact Nat.find_min hex j.2 ⟨j.2.trans hk₀, htrue⟩
  have hlast := permProbePrefix_last strat ω π coins hk₀
  have htr_eq := permProbeTranscript_eq_prefix_last strat ω π coins (Nat.succ_le_of_lt hk₀)
    (Fin.last k₀)
  refine ⟨⟨k₀, hk₀⟩, ?_⟩
  rw [← hprev_false, ← hlast, htr_eq]
  exact htr₀

private theorem mul_card_perm_apply_eq {n : ℕ} (i s : Fin n) :
    n * (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = s).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  classical
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ target : Fin n, (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = target).card :=
    Finset.card_eq_sum_card_fiberwise (fun π _ ↦ Finset.mem_univ (π i))
  have hbij (target : Fin n) :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = target).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = s).card := by
    refine Finset.card_bij (fun π _ ↦ Equiv.swap target s * π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hπ.2]⟩
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine ⟨Equiv.swap target s * π, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply, hπ.2]⟩
      · simp [← mul_assoc]
  rw [← Finset.card_univ, hpart]
  simp [hbij]

private theorem two_rpow_neg_nine_div_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (2 : ℝ) ^ (-9 / δ) ≤ 2 * δ / 5 := by
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_half : Real.exp (1 / 2) ≤ 2 := by
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ (2 : ℝ) * 2 := by
        have hsq' : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        simpa only [sq] using hsq'
      exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) hsq
    calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
      _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_half
  set y : ℝ := (9 / δ) * Real.log 2
  have hy_ge : 9 / (2 * δ) ≤ y := by
    dsimp [y]
    have h9 : 0 ≤ 9 / δ := by positivity
    calc 9 / (2 * δ) = (9 / δ) * (1 / 2) := by ring
      _ ≤ (9 / δ) * Real.log 2 := mul_le_mul_of_nonneg_left hlog2_ge_half h9
  have hy_gt_4 : 9 / 2 ≤ y := by
    have : 9 / 2 ≤ 9 / (2 * δ) := by
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]
      linarith
    linarith
  have hcubic : y ^ 3 / 6 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ y by linarith) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hsum
    have h1 : 0 ≤ 1 + y + y ^ 2 / (2 : ℕ) := by positivity
    have hfact : ((6 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  have h2pow_pos : (2 : ℝ) ^ (9 / δ) = Real.exp y := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    dsimp [y]
    ring_nf
  have h2pow_gt : 5 / (2 * δ) ≤ (2 : ℝ) ^ (9 / δ) := by
    rw [h2pow_pos]
    refine le_trans ?_ hcubic
    have hy2 : (9 / 2 : ℝ) ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hy_gt_4
    calc 5 / (2 * δ) ≤ (81 / 4) * (9 / (2 * δ)) / 6 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (81 / 4 : ℝ) * (9 / (2 * δ)) * (2 * δ) = 729 / 4 := by
              field_simp; ring
            linarith
      _ ≤ y ^ 2 * y / 6 := by
            gcongr
            nlinarith
      _ = y ^ 3 / 6 := by ring
  have hinv : (2 : ℝ) ^ (-9 / δ) = ((2 : ℝ) ^ (9 / δ))⁻¹ := by
    rw [neg_div, Real.rpow_neg zero_le_two]
  rw [hinv]
  have h1 : ((2 : ℝ) ^ (9 / δ))⁻¹ ≤ (5 / (2 * δ))⁻¹ :=
    inv_anti₀ (by positivity) h2pow_gt
  exact h1.trans_eq (by field_simp)

private theorem measurableSet_permProbePrefix_eq {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) :
    ∀ (k : ℕ) (hk : k ≤ m) (h : Fin k → Bool),
      MeasurableSet {ω | permProbePrefix strat ω π coins k hk = h}
  | 0, _, h => by
      have heq : {ω | permProbePrefix strat ω π coins 0 (Nat.zero_le m) = h} = Set.univ := by
        ext ω
        simp only [Set.mem_univ, iff_true]
        ext j
        exact j.elim0
      rw [heq]
      exact MeasurableSet.univ
  | k + 1, hk, h => by
      let h₀ : Fin k → Bool := fun j ↦ h j.castSucc
      let t : Fin m := ⟨k, hk⟩
      have hset_eq : {ω | permProbePrefix strat ω π coins (k + 1) hk = h} =
          {ω | permProbePrefix strat ω π coins k (Nat.le_of_succ_le hk) = h₀} ∩
            ((fun ω ↦ permProbeAnswer π (coins t) (strat.chooseReq t ω h₀)) ⁻¹'
              {h (Fin.last k)}) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hpre
          have hprev : permProbePrefix strat ω π coins k (Nat.le_of_succ_le hk) = h₀ := by
            ext j
            rw [← permProbePrefix_apply_castAdd strat ω π coins hk j, hpre]
          refine ⟨hprev, ?_⟩
          have hlast := permProbePrefix_last strat ω π coins hk
          rw [hpre, hprev] at hlast
          exact hlast.symm
        · rintro ⟨hprev, hlast⟩
          ext j
          refine Fin.lastCases ?_ ?_ j
          · rw [permProbePrefix_last strat ω π coins hk, hprev, hlast]
          · intro i
            rw [permProbePrefix_apply_castAdd strat ω π coins hk i, hprev]
      rw [hset_eq]
      refine (measurableSet_permProbePrefix_eq strat π coins k (Nat.le_of_succ_le hk) h₀).inter ?_
      exact ((Measurable.of_discrete (f := permProbeAnswer π (coins t))).comp
        (strat.measurable_chooseReq t h₀)) (MeasurableSet.singleton _)

private theorem measurableSet_permProbeEverYes {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (π : Equiv.Perm (Fin n))
    (coins : Fin m → Fin (n + 1)) :
    MeasurableSet {ω | permProbeEverYes strat ω π coins = true} := by
  classical
  let goodTr : Finset (Fin m → Bool) :=
    Finset.univ.filter fun tr : Fin m → Bool ↦ ∃ t : Fin m, tr t = true
  have heq : {ω | permProbeEverYes strat ω π coins = true} =
      ⋃ tr ∈ goodTr, {ω | permProbeTranscript strat ω π coins = tr} := by
    ext ω
    simp [permProbeEverYes, goodTr]
  rw [heq]
  exact MeasurableSet.biUnion goodTr.countable_toSet fun tr _ ↦
    measurableSet_permProbePrefix_eq strat π coins m le_rfl tr

private theorem toOuterMeasure_uniformOfFintype_eq_card_div {α : Type*} [Fintype α] [Nonempty α]
    (p : α → Bool) :
    ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure {a | p a = true}).toReal =
      ((Finset.univ.filter fun a ↦ p a = true).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.card_filter, Nat.cast_sum,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  by_cases hp : p a = true <;> simp [hp]

private theorem integrable_uniformOfFintype_bool {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [Nonempty α] (P : Measure Ω) [IsFiniteMeasure P]
    (p : Ω → α → Bool) (hp : ∀ a, MeasurableSet {ω | p ω a = true}) :
    Integrable (fun ω ↦
      ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure
        {a | p ω a = true}).toReal) P := by
  let c : ℝ := ((Fintype.card α : ℝ))⁻¹
  have hsum : (fun ω ↦
      ((Cslib.Probability.PMF.uniformOfFintype α).toOuterMeasure
        {a | p ω a = true}).toReal) =
      fun ω ↦ ∑ a : α, c * (if p ω a = true then (1 : ℝ) else 0) := by
    ext ω
    rw [toOuterMeasure_uniformOfFintype_eq_card_div, div_eq_mul_inv, mul_comm _ c,
      Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hpa : p ω a = true <;> simp [hpa]
  rw [hsum]
  refine integrable_finsetSum _ fun a _ ↦ Integrable.const_mul ?_ c
  have hmeas : Measurable fun ω ↦ if p ω a = true then (1 : ℝ) else 0 :=
    measurable_const.ite (hp a) measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  split_ifs <;> norm_num

private theorem mul_card_coin_apply_zero (n m : ℕ) (t : Fin m) :
    (n + 1) * (Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦
        c t = (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))).card =
      Fintype.card (Fin m → Fin (n + 1)) := by
  let z0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let coinHit : Finset (Fin m → Fin (n + 1)) :=
    Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦ c t = z0
  have hpart : (Finset.univ : Finset (Fin m → Fin (n + 1))).card =
      ∑ v : Fin (n + 1),
        (Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦ c t = v).card :=
    Finset.card_eq_sum_card_fiberwise (fun c _ ↦ Finset.mem_univ (c t))
  have hbij (v : Fin (n + 1)) :
      (Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦ c t = v).card = coinHit.card := by
    let φ : (Fin m → Fin (n + 1)) → (Fin m → Fin (n + 1)) :=
      fun c ↦ Function.update c t (Equiv.swap v z0 (c t))
    have hinv (c : Fin m → Fin (n + 1)) : φ (φ c) = c := by
      ext s
      by_cases hs : s = t <;> simp [φ, hs]
    refine Finset.card_bij (fun c _ ↦ φ c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [φ, hc.2]⟩
    · intro c₁ _ c₂ _ heq
      calc c₁ = φ (φ c₁) := (hinv c₁).symm
        _ = φ (φ c₂) := by rw [heq]
        _ = c₂ := hinv c₂
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨φ c, ?_, hinv c⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [φ, hc.2]⟩
  rw [← Finset.card_univ, hpart]
  simp [hbij, coinHit, z0]

private theorem permProbe_card_hit_le {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    (strat : PermProbeStrategy Ω n m) (ω : Ω) :
    n * (Finset.univ.filter fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
        permProbeEverYes strat ω mr.1 mr.2 = true).card ≤
      m * Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) := by
  let U := Finset.univ.filter fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
    permProbeEverYes strat ω mr.1 mr.2 = true
  let roundHit (t : Fin m) : Finset (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) :=
    Finset.univ.filter fun mr ↦
      permProbeAnswer mr.1 (mr.2 t) (strat.chooseReq t ω (fun _ ↦ false)) = true
  have hU_sub : U ⊆ Finset.univ.biUnion roundHit := by
    intro mr hmr
    rcases exists_noPath_hit_of_permProbeEverYes strat ω mr.1 mr.2 (Finset.mem_filter.mp hmr).2
      with ⟨t₀, ht₀⟩
    exact Finset.mem_biUnion.mpr ⟨t₀, Finset.mem_univ t₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht₀⟩⟩
  have hround (t : Fin m) :
      n * (roundHit t).card ≤ Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) := by
    rw [Fintype.card_prod]
    cases hreq : strat.chooseReq t ω (fun _ ↦ false) with
    | random =>
        let z0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
        let coinHit : Finset (Fin m → Fin (n + 1)) :=
          Finset.univ.filter fun c : Fin m → Fin (n + 1) ↦ c t = z0
        have hprod_eq : roundHit t =
            (Finset.univ : Finset (Equiv.Perm (Fin n))) ×ˢ coinHit := by
          ext ⟨π, c⟩
          simp only [roundHit, hreq, permProbeAnswer, coinHit, Finset.mem_filter,
            Finset.mem_product, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact ⟨fun h ↦ Fin.ext h, fun h ↦ congr_arg Fin.val h⟩
        rw [hprod_eq, Finset.card_product, Finset.card_univ]
        calc n * (Fintype.card (Equiv.Perm (Fin n)) * coinHit.card)
            ≤ (n + 1) * (Fintype.card (Equiv.Perm (Fin n)) * coinHit.card) :=
              Nat.mul_le_mul_right _ (Nat.le_succ n)
          _ = Fintype.card (Equiv.Perm (Fin n)) * ((n + 1) * coinHit.card) := by ring
          _ = Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Fin m → Fin (n + 1)) := by
              rw [mul_card_coin_apply_zero n m t]
    | probe i s =>
        let permHit : Finset (Equiv.Perm (Fin n)) :=
          Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π i = s
        have hprod_eq : roundHit t =
            permHit ×ˢ (Finset.univ : Finset (Fin m → Fin (n + 1))) := by
          ext ⟨π, c⟩
          simp [roundHit, hreq, permProbeAnswer, permHit]
        rw [hprod_eq, Finset.card_product, Finset.card_univ]
        exact (calc n * (permHit.card * Fintype.card (Fin m → Fin (n + 1)))
            = (n * permHit.card) * Fintype.card (Fin m → Fin (n + 1)) := by ring
          _ = Fintype.card (Equiv.Perm (Fin n)) * Fintype.card (Fin m → Fin (n + 1)) := by
              rw [mul_card_perm_apply_eq i s]).le
  calc n * U.card
      ≤ n * (Finset.univ.biUnion roundHit).card :=
        Nat.mul_le_mul_left n (Finset.card_le_card hU_sub)
    _ ≤ n * ∑ t : Fin m, (roundHit t).card :=
        Nat.mul_le_mul_left n Finset.card_biUnion_le
    _ = ∑ t : Fin m, n * (roundHit t).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _t : Fin m, Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) :=
        Finset.sum_le_sum fun t _ ↦ hround t
    _ = m * Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) := by simp

/-- Adaptive secret-permutation hitting-game upper bound: over `m ≤ 2^{-9 / δ} · n` rounds
(`δ ∈ (0, 1)`), no adaptive randomized strategy causes the uniform secret-permutation oracle to
answer `true` with probability exceeding `2 δ / 5`. -/
theorem secret_permutation_hitting_game_bound {n m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ (-9 / δ) * (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (strat : PermProbeStrategy Ω n m) :
    (∫ ω, ((Cslib.Probability.PMF.uniformOfFintype
        (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)))).toOuterMeasure
        {mr | permProbeEverYes strat ω mr.1 mr.2 = true}).toReal ∂P) ≤
      2 * δ / 5 := by
  have hpoint (ω : Ω) :
      ((Cslib.Probability.PMF.uniformOfFintype
          (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)))).toOuterMeasure
        {mr | permProbeEverYes strat ω mr.1 mr.2 = true}).toReal ≤ 2 * δ / 5 := by
    rw [toOuterMeasure_uniformOfFintype_eq_card_div
      (fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
        permProbeEverYes strat ω mr.1 mr.2)]
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hcard0 : (Finset.univ.filter fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
          permProbeEverYes strat ω mr.1 mr.2 = true).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro mr _ hyes
        rcases of_decide_eq_true hyes with ⟨t, _⟩
        have ht := t.2
        omega
      rw [hcard0, Nat.cast_zero, zero_div]
      positivity
    have hn_pos : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      have hm_le0 : (m : ℝ) ≤ 0 := by simpa [h0] using hm
      have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      linarith
    have hU_real : (n : ℝ) * ((Finset.univ.filter
        fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
          permProbeEverYes strat ω mr.1 mr.2 = true).card : ℝ) ≤
        (m : ℝ) * (Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) : ℝ) := by
      exact_mod_cast permProbe_card_hit_le strat ω
    have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have htot_pos_r : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hprob_le_mn : ((Finset.univ.filter
        fun mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)) ↦
          permProbeEverYes strat ω mr.1 mr.2 = true).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) : ℝ) ≤
        (m : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ htot_pos_r hn_pos_r]
      linarith
    have hmn_le : (m : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ (-9 / δ) := (div_le_iff₀ hn_pos_r).mpr hm
    exact hprob_le_mn.trans (hmn_le.trans (two_rpow_neg_nine_div_le hδ0 hδ1))
  have hprob_int := integrable_uniformOfFintype_bool P
    (fun ω (mr : Equiv.Perm (Fin n) × (Fin m → Fin (n + 1))) ↦ permProbeEverYes strat ω mr.1 mr.2)
    (fun mr ↦ measurableSet_permProbeEverYes strat mr.1 mr.2)
  calc ∫ ω, ((Cslib.Probability.PMF.uniformOfFintype
          (Equiv.Perm (Fin n) × (Fin m → Fin (n + 1)))).toOuterMeasure
        {mr | permProbeEverYes strat ω mr.1 mr.2 = true}).toReal ∂P
      ≤ ∫ _ω, (2 * δ / 5) ∂P := integral_mono hprob_int (integrable_const _) hpoint
    _ = 2 * δ / 5 := by simp [integral_const]

end CslibFrontier.Computability.QueryComplexity
