module

public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rectangle
public import CslibFrontier.Computability.PCP.TwoProverGame
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.PCP.ParallelRepetition
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal

/-!
# Parallel repetition for two-prover games with bounded classical communication

This module develops deterministic and public-coin randomized two-way communication strategies for
two-prover one-round games (`DetCommStrategy`, `PubCommStrategy`), the `ℓ`-bit leakage value
`leakageValue G ℓ`, and the quantitative parallel-repetition decay bound under linear bounded
communication:

* Any deterministic or public-coin `d`-bit two-way communication protocol increases the winning
  probability of a two-prover game `G` by at most `2 ^ d`
  (`detCommStrategy_winProb_le_two_pow_mul_value`, `pubCommStrategy_winProb_le_two_pow_mul_value`,
  `leakageValue_le_two_pow_mul_value`).
* Combining the `2 ^ d` communication factor with parallel repetition yields exponential decay
  `2 ^ (-(c' - c) * N)` for `G ^ N` whenever `d ≤ c * N` with `c < c'`
  (`parallelRepetition_comm_bound`).

## Main definitions

* `CslibFrontier.Computability.PCP.ParallelRepetition.DetCommStrategy`
* `CslibFrontier.Computability.PCP.ParallelRepetition.PubCommStrategy`
* `CslibFrontier.Computability.PCP.ParallelRepetition.leakageValue`

## Main results

* `detCommStrategy_winProb_le_two_pow_mul_value`
* `pubCommStrategy_winProb_le_two_pow_mul_value`
* `leakageValue_le_two_pow_mul_value`
* `leakageValue_zero`
* `value_pow_le_exp_of_value_le`
* `parallelRepetition_comm_bound`
-/

public section

namespace CslibFrontier.Computability.PCP.ParallelRepetition

open Cslib Cslib.Communication Cslib.PCP Cslib.Probability
open scoped BigOperators

/-- A deterministic two-way communication strategy for a two-prover one-round game over questions
`X × Y` and answers `A × B`. -/
structure DetCommStrategy (X Y A B : Type*) where
  /-- The classical two-way communication protocol tree. -/
  comm : Protocol X Y Unit
  /-- Alice's local answer function given her question and the reached leaf. -/
  ansA : X → Fin comm.leafCount → A
  /-- Bob's local answer function given his question and the reached leaf. -/
  ansB : Y → Fin comm.leafCount → B

namespace DetCommStrategy

variable {X Y A B : Type*} (S : DetCommStrategy X Y A B)

/-- The worst-case communication bit budget of a deterministic strategy. -/
@[expose] def depth : ℕ := S.comm.depth

/-- The winning probability of a deterministic communication strategy on game `G`. -/
@[expose] noncomputable def winProb (G : TwoProverGame X Y A B) : ℝ :=
  (G.questions.toOuterMeasure
    {q | G.accepts q.1 q.2 (S.ansA q.1 (S.comm.leaf q.1 q.2))
      (S.ansB q.2 (S.comm.leaf q.1 q.2))}).toReal

theorem winProb_nonneg (G : TwoProverGame X Y A B) : 0 ≤ S.winProb G :=
  ENNReal.toReal_nonneg

theorem winProb_le_one (G : TwoProverGame X Y A B) : S.winProb G ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

/-- Embedding a zero-communication deterministic strategy `(ha, hb)` as a depth-0 protocol. -/
@[expose] def ofDeterministic (ha : X → A) (hb : Y → B) : DetCommStrategy X Y A B where
  comm := Protocol.output ()
  ansA x _ := ha x
  ansB y _ := hb y

@[simp]
theorem depth_ofDeterministic (ha : X → A) (hb : Y → B) :
    (ofDeterministic ha hb).depth = 0 := rfl

@[simp]
theorem winProb_ofDeterministic (G : TwoProverGame X Y A B) (ha : X → A) (hb : Y → B) :
    (ofDeterministic ha hb).winProb G = G.winProb ha hb := by
  simp [winProb, ofDeterministic, TwoProverGame.winProb]

end DetCommStrategy

/-- A public-coin randomized two-way communication strategy for a two-prover game, represented as
a probability distribution over deterministic strategies with a uniform depth bound. -/
@[ext]
structure PubCommStrategy (X Y A B : Type*) where
  /-- Distribution over deterministic communication strategies. -/
  dist : PMF (DetCommStrategy X Y A B)
  /-- Upper bound on the communication depth of every strategy in the support. -/
  depthBound : ℕ
  /-- Every strategy in the support has depth at most `depthBound`. -/
  depth_le : ∀ S ∈ dist.support, S.depth ≤ depthBound

namespace PubCommStrategy

variable {X Y A B : Type*} (S : PubCommStrategy X Y A B)

/-- The winning probability of a public-coin communication strategy on game `G`. -/
@[expose] noncomputable def winProb (G : TwoProverGame X Y A B) : ℝ :=
  ((S.dist.bind fun p => G.questions.map fun q =>
    (q, p.ansA q.1 (p.comm.leaf q.1 q.2), p.ansB q.2 (p.comm.leaf q.1 q.2))).toOuterMeasure
    {z : (X × Y) × A × B | G.accepts z.1.1 z.1.2 z.2.1 z.2.2}).toReal

theorem winProb_nonneg (G : TwoProverGame X Y A B) : 0 ≤ S.winProb G :=
  ENNReal.toReal_nonneg

theorem winProb_le_one (G : TwoProverGame X Y A B) : S.winProb G ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

/-- Viewing a deterministic strategy as a point-mass public-coin strategy. -/
@[expose] noncomputable def ofDet (p : DetCommStrategy X Y A B) : PubCommStrategy X Y A B where
  dist := PMF.pure p
  depthBound := p.depth
  depth_le q hq := by
    rw [PMF.mem_support_pure_iff] at hq
    exact hq ▸ le_rfl

theorem winProb_ofDet (G : TwoProverGame X Y A B) (p : DetCommStrategy X Y A B) :
    (ofDet p).winProb G = p.winProb G := by
  simp [winProb, ofDet, PMF.pure_bind, PMF.toOuterMeasure_map_apply, DetCommStrategy.winProb]

/-- The winning probability of a public-coin strategy is bounded by any uniform upper bound
on the winning probabilities of its supported deterministic strategies. -/
theorem winProb_le_of_forall (G : TwoProverGame X Y A B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ S.dist.support, p.winProb G ≤ c) : S.winProb G ≤ c := by
  refine ENNReal.toReal_le_of_le_ofReal hc ?_
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' p, S.dist p * (G.questions.map fun q =>
        (q, p.ansA q.1 (p.comm.leaf q.1 q.2), p.ansB q.2 (p.comm.leaf q.1 q.2))).toOuterMeasure
        {z : (X × Y) × A × B | G.accepts z.1.1 z.1.2 z.2.1 z.2.2}
      ≤ ∑' p, S.dist p * ENNReal.ofReal c := by
        refine tsum_le_tsum fun p => ?_
        by_cases hp : p ∈ S.dist.support
        · refine mul_le_mul_right ?_ (S.dist p)
          rw [PMF.toOuterMeasure_map_apply,
            ← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (h p hp)
        · have h0 : S.dist p = 0 := not_not.mp fun hne => hp ((PMF.mem_support_iff _ _).mpr hne)
          simp [h0]
    _ = ENNReal.ofReal c := by rw [ENNReal.tsum_mul_right, S.dist.tsum_coe, one_mul]

end PubCommStrategy

/-- The classical value of a two-prover game assisted by at most `ℓ` bits of communication. -/
@[expose] noncomputable def leakageValue {X Y A B : Type*}
    (G : TwoProverGame X Y A B) (ℓ : ℕ) : ℝ :=
  ⨆ (S : {S : DetCommStrategy X Y A B // S.depth ≤ ℓ}), S.1.winProb G

section LeakageFactor

variable {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
  [Nonempty A] [Nonempty B]

/-- Union bound over the leaf rectangles of a deterministic communication strategy:
`S.winProb G ≤ S.comm.leafCount * G.value`. -/
theorem detCommStrategy_winProb_le_leafCount_mul_value (G : TwoProverGame X Y A B)
    (S : DetCommStrategy X Y A B) :
    S.winProb G ≤ (S.comm.leafCount : ℝ) * G.value := by
  classical
  let a₀ : A := Classical.arbitrary A
  let b₀ : B := Classical.arbitrary B
  let ha : Fin S.comm.leafCount → X → A := fun i x =>
    if x ∈ S.comm.leafAlice i then S.ansA x i else a₀
  let hb : Fin S.comm.leafCount → Y → B := fun i y =>
    if y ∈ S.comm.leafBob i then S.ansB y i else b₀
  let W : Set (X × Y) := {q | G.accepts q.1 q.2 (S.ansA q.1 (S.comm.leaf q.1 q.2))
    (S.ansB q.2 (S.comm.leaf q.1 q.2))}
  let Wi : Fin S.comm.leafCount → Set (X × Y) := fun i =>
    {q | G.accepts q.1 q.2 (ha i q.1) (hb i q.2)}
  have hcover : ∀ q : X × Y,
      W.indicator (fun x => G.questions x) q ≤
        ∑ i : Fin S.comm.leafCount, (Wi i).indicator (fun x => G.questions x) q := by
    intro q
    by_cases hq : q ∈ W
    · let i := S.comm.leaf q.1 q.2
      have hrect := (Protocol.leaf_eq_iff (p := S.comm) (x := q.1) (y := q.2) (i := i)).mp rfl
      have hqi : q ∈ Wi i := by
        simpa [W, Wi, ha, hb, hrect.1, hrect.2] using hq
      calc W.indicator (fun x => G.questions x) q
          = G.questions q := Set.indicator_of_mem hq _
        _ = (Wi i).indicator (fun x => G.questions x) q := (Set.indicator_of_mem hqi _).symm
        _ ≤ ∑ j : Fin S.comm.leafCount, (Wi j).indicator (fun x => G.questions x) q :=
            Finset.single_le_sum (f := fun j => (Wi j).indicator (fun x => G.questions x) q)
              (fun _ _ => bot_le) (Finset.mem_univ i)
    · simp [Set.indicator_of_notMem hq]
  have henn : G.questions.toOuterMeasure W ≤
      ∑ i : Fin S.comm.leafCount, G.questions.toOuterMeasure (Wi i) := by
    rw [PMF.toOuterMeasure_apply]
    calc ∑' q, W.indicator (fun x => G.questions x) q
        ≤ ∑' q, ∑ i : Fin S.comm.leafCount, (Wi i).indicator (fun x => G.questions x) q :=
          tsum_le_tsum hcover
      _ = ∑ i : Fin S.comm.leafCount, ∑' q, (Wi i).indicator (fun x => G.questions x) q :=
          Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
      _ = ∑ i : Fin S.comm.leafCount, G.questions.toOuterMeasure (Wi i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [PMF.toOuterMeasure_apply]
  have hsum_ne_top : ∀ i ∈ (Finset.univ : Finset (Fin S.comm.leafCount)),
      G.questions.toOuterMeasure (Wi i) ≠ ⊤ :=
    fun i _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hreal : S.winProb G ≤ ∑ i : Fin S.comm.leafCount, G.winProb (ha i) (hb i) := by
    have htoReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hsum_ne_top) henn
    rwa [ENNReal.toReal_sum hsum_ne_top] at htoReal
  calc S.winProb G
      ≤ ∑ i : Fin S.comm.leafCount, G.winProb (ha i) (hb i) := hreal
    _ ≤ ∑ _i : Fin S.comm.leafCount, G.value :=
        Finset.sum_le_sum fun i _ => G.winProb_le_value (ha i) (hb i)
    _ = (S.comm.leafCount : ℝ) * G.value := by simp

/-- Any deterministic two-way communication strategy of depth `d` wins `G` with probability at most
`2 ^ d * G.value`. -/
theorem detCommStrategy_winProb_le_two_pow_mul_value (G : TwoProverGame X Y A B)
    (S : DetCommStrategy X Y A B) :
    S.winProb G ≤ (2 : ℝ) ^ S.depth * G.value := by
  have hleaves : (S.comm.leafCount : ℝ) ≤ (2 : ℝ) ^ S.depth := by
    exact_mod_cast Protocol.leafCount_le_two_pow_depth S.comm
  calc S.winProb G
      ≤ (S.comm.leafCount : ℝ) * G.value := detCommStrategy_winProb_le_leafCount_mul_value G S
    _ ≤ (2 : ℝ) ^ S.depth * G.value :=
        mul_le_mul_of_nonneg_right hleaves G.value_nonneg

/-- Any public-coin randomized two-way communication strategy of depth at most `d` wins `G` with
probability at most `2 ^ d * G.value`. -/
theorem pubCommStrategy_winProb_le_two_pow_mul_value (G : TwoProverGame X Y A B)
    (S : PubCommStrategy X Y A B) :
    S.winProb G ≤ (2 : ℝ) ^ S.depthBound * G.value := by
  refine S.winProb_le_of_forall G (mul_nonneg (by positivity) G.value_nonneg) fun p hp => ?_
  have hpow : (2 : ℝ) ^ p.depth ≤ (2 : ℝ) ^ S.depthBound :=
    pow_le_pow_right₀ (by norm_num) (S.depth_le p hp)
  calc p.winProb G
      ≤ (2 : ℝ) ^ p.depth * G.value := detCommStrategy_winProb_le_two_pow_mul_value G p
    _ ≤ (2 : ℝ) ^ S.depthBound * G.value := mul_le_mul_of_nonneg_right hpow G.value_nonneg

/-- Every game value without communication is at most the `ℓ`-bit leakage value. -/
theorem value_le_leakageValue (G : TwoProverGame X Y A B) (ℓ : ℕ) :
    G.value ≤ leakageValue G ℓ := by
  obtain ⟨ha, hb, h⟩ := G.exists_winProb_eq_value
  rw [← h, ← DetCommStrategy.winProb_ofDeterministic G ha hb]
  let S : {S : DetCommStrategy X Y A B // S.depth ≤ ℓ} :=
    ⟨DetCommStrategy.ofDeterministic ha hb, by simp⟩
  have hbdd : BddAbove (Set.range fun S : {S : DetCommStrategy X Y A B // S.depth ≤ ℓ} =>
      S.1.winProb G) :=
    ⟨1, by rintro _ ⟨S', rfl⟩; exact S'.1.winProb_le_one G⟩
  exact le_ciSup hbdd S

/-- The `ℓ`-bit leakage value of `G` is at most `2 ^ ℓ * G.value`. -/
theorem leakageValue_le_two_pow_mul_value (G : TwoProverGame X Y A B) (ℓ : ℕ) :
    leakageValue G ℓ ≤ (2 : ℝ) ^ ℓ * G.value := by
  have : Nonempty {S : DetCommStrategy X Y A B // S.depth ≤ ℓ} :=
    ⟨⟨DetCommStrategy.ofDeterministic (fun _ => Classical.arbitrary A)
      (fun _ => Classical.arbitrary B), by simp⟩⟩
  refine ciSup_le fun S => ?_
  calc S.1.winProb G
      ≤ (2 : ℝ) ^ S.1.depth * G.value := detCommStrategy_winProb_le_two_pow_mul_value G S.1
    _ ≤ (2 : ℝ) ^ ℓ * G.value :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) S.2) G.value_nonneg

/-- With zero communication (`ℓ = 0`), the leakage value coincides with `G.value`. -/
theorem leakageValue_zero (G : TwoProverGame X Y A B) : leakageValue G 0 = G.value := by
  refine le_antisymm ?_ (value_le_leakageValue G 0)
  calc leakageValue G 0
      ≤ (2 : ℝ) ^ 0 * G.value := leakageValue_le_two_pow_mul_value G 0
    _ = G.value := by simp

end LeakageFactor

section ParallelRepetition

private theorem pow_value_le_of_singleton_answers {X Y A B : Type*} [Finite X] [Finite Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B)
    (hcard : Fintype.card A * Fintype.card B < 2) {ε : ℝ} (hv : G.value ≤ 1 - ε) (N : ℕ) :
    (G.pow N).value ≤ (1 - ε ^ 3 / 6000) ^ (N : ℝ) := by
  have hposA : 0 < Fintype.card A := Fintype.card_pos
  have hposB : 0 < Fintype.card B := Fintype.card_pos
  have hA1 : Fintype.card A = 1 := by nlinarith
  have hB1 : Fintype.card B = 1 := by nlinarith
  have hsubA0 : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hA1.le
  have hsubB0 : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp hB1.le
  have h1 : G.value ^ N ≤ (1 - ε ^ 3 / 6000) ^ N := by
    have hε0 : 0 ≤ G.value := G.value_nonneg
    have hε1 : ε ≤ 1 := by linarith
    by_cases hεpos : 0 ≤ ε
    · have hbase : G.value ≤ 1 - ε ^ 3 / 6000 := by
        have hcube : ε ^ 3 / 6000 ≤ ε := by
          have : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
          linarith
        linarith
      exact pow_le_pow_left₀ hε0 hbase N
    · have hlt : ε < 0 := not_le.mp hεpos
      have hcube_neg : ε ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hlt
      have hone : 1 ≤ 1 - ε ^ 3 / 6000 := by linarith
      exact le_trans (pow_le_one₀ hε0 G.value_le_one) (one_le_pow₀ hone)
  obtain ⟨ha, hb, hval⟩ := (G.pow N).exists_winProb_eq_value
  let a₀ : A := Classical.arbitrary A
  let b₀ : B := Classical.arbitrary B
  have hha : ha = fun _ _ => a₀ := funext fun _ => funext fun _ => hsubA0.elim _ _
  have hhb : hb = fun _ _ => b₀ := funext fun _ => funext fun _ => hsubB0.elim _ _
  have hwin : (G.pow N).value = G.winProb (fun _ => a₀) (fun _ => b₀) ^ N := by
    rw [← hval, hha, hhb]
    simpa using G.winProb_pow N (fun _ => a₀) (fun _ => b₀)
  have hle_pow : (G.pow N).value ≤ G.value ^ N := by
    rw [hwin]
    exact pow_le_pow_left₀ (G.winProb_nonneg _ _) (G.winProb_le_value _ _) N
  calc (G.pow N).value
      ≤ G.value ^ N := hle_pow
    _ ≤ (1 - ε ^ 3 / 6000) ^ N := h1
    _ = (1 - ε ^ 3 / 6000) ^ (N : ℝ) := (Real.rpow_natCast _ N).symm

/-- Unified parallel-repetition decay bound in base `2` for every two-prover game with
nonempty finite answer sets and value at most `1 - ε` (`0 < ε`). -/
theorem value_pow_le_exp_of_value_le {X Y A B : Type*} [Finite X] [Finite Y]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B)
    {ε : ℝ} (hε : 0 < ε) (hv : G.value ≤ 1 - ε) (N : ℕ) :
    let c₀ := -Real.logb 2 (1 - ε ^ 3 / 6000) /
      Real.logb 2 (max 2 (Fintype.card A * Fintype.card B : ℝ))
    0 < c₀ ∧ (G.pow N).value ≤ (2 : ℝ) ^ (-(c₀ * N)) := by
  have hε1 : ε ≤ 1 := by linarith [G.value_nonneg]
  have hpow3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
  have hbase_pos : 0 < 1 - ε ^ 3 / 6000 := by linarith
  have hbase_lt : 1 - ε ^ 3 / 6000 < 1 := by linarith [pow_pos hε 3]
  have hlog_num_neg : Real.logb 2 (1 - ε ^ 3 / 6000) < 0 :=
    Real.logb_neg one_lt_two hbase_pos hbase_lt
  set L : ℝ := Real.logb 2 (max 2 (Fintype.card A * Fintype.card B : ℝ))
  have hmax2 : (2 : ℝ) ≤ max 2 (Fintype.card A * Fintype.card B : ℝ) := le_max_left _ _
  have hL_ge : 1 ≤ L := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
    exact hmax2
  have hL_pos : 0 < L := by linarith
  set c₀ : ℝ := -Real.logb 2 (1 - ε ^ 3 / 6000) / L
  have hc₀_pos : 0 < c₀ := div_pos (neg_pos.mpr hlog_num_neg) hL_pos
  refine ⟨hc₀_pos, ?_⟩
  have hbase_eq : (1 - ε ^ 3 / 6000 : ℝ) = (2 : ℝ) ^ (-(c₀ * L)) := by
    have hneg : -(c₀ * L) = Real.logb 2 (1 - ε ^ 3 / 6000) := by
      dsimp only [c₀]
      field_simp [hL_pos.ne']
    rw [hneg]
    exact (Real.rpow_logb two_pos one_lt_two.ne' hbase_pos).symm
  by_cases hAB : 2 ≤ Fintype.card A * Fintype.card B
  · have hAB_real : (2 : ℝ) ≤ (Fintype.card A * Fintype.card B : ℝ) := by exact_mod_cast hAB
    have hL_eq : L = Real.logb 2 ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) := by
      dsimp only [L]
      rw [max_eq_right hAB_real]
    have hhol := G.value_pow_le_of_value_le hAB hv N
    refine hhol.trans (le_of_eq ?_)
    rw [← hL_eq, hbase_eq, ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp [hL_pos.ne']
  · have hlt : Fintype.card A * Fintype.card B < 2 := Nat.lt_of_not_le hAB
    have hsing := pow_value_le_of_singleton_answers G hlt hv N
    have hAB_le : (Fintype.card A * Fintype.card B : ℝ) ≤ 2 := by
      exact_mod_cast (by omega : Fintype.card A * Fintype.card B ≤ 2)
    have hL_one : L = 1 := by
      dsimp only [L]
      rw [max_eq_left hAB_le, Real.logb_self_eq_one one_lt_two]
    refine hsing.trans (le_of_eq ?_)
    rw [hbase_eq, hL_one, mul_one, ← Real.rpow_mul (by positivity)]
    ring_nf

/-- Parallel repetition under linear two-way communication: if a two-prover game `G` has value
at most `1 - ε < 1`, there exists `c' > 0` depending only on `ε` and `|A| |B|` such that for all
`c < c'`, the `N`-fold repeated game `G ^ N` has winning probability at most `2 ^ (-(c' - c) * N)`
against any public-coin strategy communicating at most `d ≤ c * N` bits. -/
theorem parallelRepetition_comm_bound {X Y A B : Type*} [Finite X] [Finite Y]
    [Finite A] [Finite B] [Nonempty A] [Nonempty B] (G : TwoProverGame X Y A B)
    {ε : ℝ} (hε : 0 < ε) (hv : G.value ≤ 1 - ε) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ c : ℝ, c < c' → ∀ (N d : ℕ), (d : ℝ) ≤ c * N →
      ∀ S : PubCommStrategy (Fin N → X) (Fin N → Y) (Fin N → A) (Fin N → B),
        S.depthBound ≤ d →
        S.winProb (G.pow N) ≤ (2 : ℝ) ^ (-((c' - c) * N)) := by
  let _instA : Fintype A := Fintype.ofFinite A
  let _instB : Fintype B := Fintype.ofFinite B
  let c' := -Real.logb 2 (1 - ε ^ 3 / 6000) /
    Real.logb 2 (max 2 (Fintype.card A * Fintype.card B : ℝ))
  have hc'pos : 0 < c' := (value_pow_le_exp_of_value_le G hε hv 0).1
  refine ⟨c', hc'pos, fun c hc N d hdc S hd => ?_⟩
  have hval := (value_pow_le_exp_of_value_le G hε hv N).2
  have hS := pubCommStrategy_winProb_le_two_pow_mul_value (G.pow N) S
  have hpow_le : (2 : ℝ) ^ S.depthBound ≤ (2 : ℝ) ^ d :=
    pow_le_pow_right₀ (by norm_num) hd
  have hexp : S.winProb (G.pow N) ≤ (2 : ℝ) ^ ((d : ℝ) - c' * N) := by
    calc S.winProb (G.pow N)
        ≤ (2 : ℝ) ^ S.depthBound * (G.pow N).value := hS
      _ ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ (-(c' * N)) :=
          mul_le_mul hpow_le hval (G.pow N).value_nonneg (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) - c' * N) := by
          rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add two_pos]
          ring_nf
  refine hexp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  linarith

end ParallelRepetition

end CslibFrontier.Computability.PCP.ParallelRepetition
