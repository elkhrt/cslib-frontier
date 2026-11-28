/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.Frequency
public import CslibFrontier.Computability.Streaming.GraphStream
public import CslibFrontier.Computability.Streaming.MultiPass
public import CslibFrontier.Foundations.Data.BitString.Positions
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.Streaming.Distinctness
import CslibFrontier.Computability.Streaming.MomentLowerBound
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming space lower bounds via one-way and multi-pass communication reductions

This module develops one-way and `p`-round communication reductions for deterministic and randomized
streaming algorithms with `S`-bit state spaces, together with lower bounds for the Index and
Set-Disjointness problems and resulting `Ω(n)` and `Ω(n / p)` space lower bounds for the maximum
frequency `F_∞` and distinct elements `F_0` (as well as general frequency moments `F_k` for
`k ≠ 1`).

## Main definitions

* `Cslib.Streaming.OneWayProtocol`: deterministic one-way communication protocols in which Alice
  sends `cost` bits and Bob locally computes the output, instantiating `Cslib.RandomizedCost` for
  public-coin randomized one-way protocols and Yao averaging.
* `Cslib.Streaming.MultiRoundProtocol`: alternating `p`-pass communication protocols with `S`-bit
  messages (`2 p - 1` messages and `(2 p - 1) S` total bits for `p ≥ 1`).
* `Cslib.Streaming.MultiPass.toMultiRoundProtocol`,
  `Cslib.Streaming.MultiPass.Randomized.toMultiRoundPublicCoin`: exact simulation of deterministic
  and randomized `p`-pass streaming algorithms by `p`-round protocols of cost `(2 p - 1) S`.
* `Cslib.Streaming.indexFn`: the Index communication function `(x, j) ↦ x j`.
* `Cslib.Streaming.bitVectorDistinctAlg`, `Cslib.Streaming.blockScanDistinctAlg`,
  `Cslib.Streaming.exactMaxFreqAlg`: concrete streaming algorithms establishing non-vacuity and
  matching `O(n)` one-pass and `O(n / p + log(p n))` multi-pass upper bounds.

## Main results

* `Cslib.Streaming.Algorithm.oneWay_ecomplexityFun_le_of_spaceLE`,
  `Cslib.Streaming.Randomized.oneWay_publicCoinComplexityFun_le_of_spaceLE`: one-pass `S`-bit
  streaming algorithms yield exact `S`-bit one-way protocols (deterministic and public-coin).
* `Cslib.Streaming.MultiPass.run_toMultiRoundProtocol`,
  `Cslib.Streaming.MultiRoundProtocol.depth_toProtocol_le`: `p`-pass `S`-bit streaming algorithms
  are simulated exactly by `p`-round protocols of bit cost `(2 p - 1) S` (embedding into general
  binary protocols of depth `(2 p - 1) S + 1`).
* `Cslib.Streaming.OneWayProtocol.ecomplexityFun_indexFn`,
  `Cslib.Streaming.twoWay_ecomplexityFun_indexFn_le`: exact deterministic one-way complexity `n`
  for Index (by counting), contrasting with two-way complexity at most `⌈log₂ n⌉ + 1`.
* `Cslib.Streaming.one_sub_binEntropy_mul_le_of_oneWay_publicCoin_indexFn`,
  `Cslib.Streaming.le_fifteen_mul_of_oneWay_publicCoin_indexFn_one_third`: randomized one-way
  lower bound `(1 - H₂(ε)) n ≤ c` for Index via Fano's inequality and Yao averaging (`n ≤ 15 c`
  at error `1 / 3`).
* `Cslib.Streaming.MultiRoundProtocol.le_bitCost_of_run_eq_disjointness`,
  `Cslib.Streaming.MultiRoundProtocol.PublicCoin.le_of_solves_disjointness`: `p`-round
  deterministic (via fooling sets) and randomized lower bounds for Set-Disjointness.
* `Cslib.Streaming.onePass_det_maxFreq_approx_space_lower_bound`,
  `Cslib.Streaming.onePass_rand_maxFreq_approx_space_lower_bound`,
  `Cslib.Streaming.onePass_det_distinctElements_space_lower_bound`,
  `Cslib.Streaming.onePass_rand_distinctElements_space_lower_bound`: sharp `Ω(n)` one-pass space
  lower bounds for approximating `F_∞` and computing `F_0` via Index.
* `Cslib.Streaming.multiPass_det_maxFreq_approx_space_lower_bound`,
  `Cslib.Streaming.multiPass_rand_maxFreq_approx_space_lower_bound`,
  `Cslib.Streaming.multiPass_det_distinctElements_space_lower_bound`,
  `Cslib.Streaming.multiPass_rand_freqMoment_space_lower_bound`: `Ω(n / p)` multi-pass space
  lower bounds for `F_∞`, distinctness, `F_0`, and `F_k` (`k ≠ 1`) via Set-Disjointness.
-/

public section

namespace Cslib.Streaming

open Finset Communication Probability

/-! ### : One-way communication protocols and 1-pass streaming simulation -/

/-- A deterministic **one-way communication protocol** from Alice (`X`) to Bob (`Y`) with outputs in
`Z`: Alice sends a `cost`-bit message computed from her input, and Bob locally computes the output
from the message and his input. -/
structure OneWayProtocol (X Y Z : Type*) where
  /-- Number of bits sent by Alice. -/
  cost : ℕ
  /-- Alice's message function. -/
  send : X → BitString cost
  /-- Bob's local output function given Alice's message and Bob's input. -/
  bobOutput : BitString cost → Y → Z

namespace OneWayProtocol

variable {X Y Z : Type*}

/-- The output of a one-way protocol on Alice's input `x` and Bob's input `y`. -/
@[expose] def run (P : OneWayProtocol X Y Z) (x : X) (y : Y) : Z :=
  P.bobOutput (P.send x) y

/-- Deterministic one-way protocols as a `RandomizedCost` model on `X × Y` with bit cost `cost`. -/
@[expose] def randomizedCost (X Y Z : Type*) :
    RandomizedCost (OneWayProtocol X Y Z) (X × Y) Z where
  eval P q := P.run q.1 q.2
  cost := OneWayProtocol.cost

/-- The deterministic one-way communication complexity of computing `f : X → Y → Z`: the least
message length in bits of a one-way protocol computing `f`, or `⊤` if none exists. -/
@[expose] noncomputable def ecomplexityFun (f : X → Y → Z) : ℕ∞ :=
  (randomizedCost X Y Z).detComplexity (fun q z => f q.1 q.2 = z) Set.univ

/-- The public-coin randomized one-way communication complexity of computing `f : X → Y → Z` with
worst-case error at most `ε`. -/
@[expose] noncomputable def publicCoinComplexityFun (ε : ℝ) (f : X → Y → Z) : ℕ∞ :=
  (randomizedCost X Y Z).ecomplexityFun ε (fun q => f q.1 q.2)

/-- Embedding a Boolean one-way protocol into a general two-party binary protocol by having Alice
send her message and Bob announce the output bit. -/
def toProtocol (P : OneWayProtocol X Y Bool) : Protocol X Y Bool :=
  Protocol.aliceSend P.cost P.send fun m =>
    Protocol.bob (P.bobOutput m) (Protocol.output false) (Protocol.output true)

@[simp] theorem run_toProtocol (P : OneWayProtocol X Y Bool) (x : X) (y : Y) :
    P.toProtocol.run x y = P.run x y := by
  simp only [toProtocol, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output, run]
  cases P.bobOutput (P.send x) y <;> rfl

/-- The embedded binary protocol sends at most `P.cost + 1` bits. -/
theorem depth_toProtocol_le (P : OneWayProtocol X Y Bool) :
    P.toProtocol.depth ≤ P.cost + 1 :=
  Protocol.depth_aliceSend_le fun _ => by simp [Protocol.depth]

theorem ecomplexityFun_le_cost {f : X → Y → Z} {P : OneWayProtocol X Y Z}
    (hP : ∀ x y, P.run x y = f x y) : ecomplexityFun f ≤ P.cost :=
  ENat.iInf_subtype_natCast_le (d := OneWayProtocol.cost) fun q _ => (hP q.1 q.2).symm

theorem le_ecomplexityFun_iff {f : X → Y → Z} {k : ℕ∞} :
    k ≤ ecomplexityFun f ↔ ∀ P : OneWayProtocol X Y Z, (∀ x y, P.run x y = f x y) → k ≤ P.cost := by
  constructor
  · intro hk P hP
    exact hk.trans (ecomplexityFun_le_cost hP)
  · intro h
    refine ENat.le_iInf_subtype_natCast_iff.mpr fun P hP => ?_
    exact h P fun x y => (hP (x, y) trivial).symm

theorem publicCoinComplexityFun_le_of_solves {f : X → Y → Z} {ε : ℝ} {c : ℕ}
    {μ : PMF (OneWayProtocol X Y Z)}
    (hsol : (randomizedCost X Y Z).Solves μ ε (fun q z => f q.1 q.2 = z) Set.univ)
    (hcost : ∀ P ∈ μ.support, P.cost ≤ c) :
    publicCoinComplexityFun ε f ≤ c :=
  (RandomizedCost.ecomplexity_le_maxCost hsol).trans
    (PMF.maxCost_le_iff.mpr fun P hP => Nat.cast_le.mpr (hcost P hP))

end OneWayProtocol

namespace Algorithm

variable {σ α β X Y Z : Type*}

/-- Exact one-way protocol simulating a deterministic one-pass streaming algorithm `A` on split
streams `u x ++ v y`: Alice runs `A` on `u x` and sends the `S`-bit state encoding; Bob decodes the
state, finishes on `v y`, and applies `d` locally. -/
noncomputable def toOneWayProtocol (A : Algorithm σ α β) (m S : ℕ) (enc : σ → BitString S)
    (u : X → List α) (v : Y → List α) (d : β → Z) : OneWayProtocol X Y Z where
  cost := S
  send x := enc (A.state (u x))
  bobOutput msg y :=
    haveI : Nonempty σ := ⟨A.init⟩
    d (A.output (A.stateFrom (Function.invFunOn enc (A.reachable m) msg) (v y)))

@[simp] theorem cost_toOneWayProtocol (A : Algorithm σ α β) (m S : ℕ) (enc : σ → BitString S)
    (u : X → List α) (v : Y → List α) (d : β → Z) :
    (A.toOneWayProtocol m S enc u v d).cost = S := by
  rfl

/-- When `enc` is injective on states reachable in at most `m` steps and `(u x).length ≤ m`, the
one-way simulation computes `d (A.run (u x ++ v y))` exactly. -/
theorem run_toOneWayProtocol (A : Algorithm σ α β) {m S : ℕ} {enc : σ → BitString S}
    (henc : Set.InjOn enc (A.reachable m)) (u : X → List α) (v : Y → List α) (d : β → Z)
    {x : X} (hx : (u x).length ≤ m) (y : Y) :
    (A.toOneWayProtocol m S enc u v d).run x y = d (A.run (u x ++ v y)) := by
  have : Nonempty σ := ⟨A.init⟩
  have hdec : Function.invFunOn enc (A.reachable m) (enc (A.state (u x))) = A.state (u x) :=
    henc.leftInvOn_invFunOn (A.state_mem_reachable hx)
  simp only [OneWayProtocol.run, toOneWayProtocol, hdec, run, state_append]

/-- **One-pass deterministic streaming space bounds one-way communication** without extra bits: an
`S`-bit streaming algorithm solving `f x y` via `u x ++ v y` yields a deterministic one-way
protocol of cost at most `S`. -/
theorem oneWay_ecomplexityFun_le_of_spaceLE (A : Algorithm σ α β) {m S : ℕ} (hA : A.SpaceLE m S)
    (u : X → List α) (v : Y → List α) (hu : ∀ x, (u x).length ≤ m) (d : β → Z)
    (f : X → Y → Z) (hf : ∀ x y, d (A.run (u x ++ v y)) = f x y) :
    OneWayProtocol.ecomplexityFun f ≤ S := by
  obtain ⟨enc, henc⟩ := hA
  exact OneWayProtocol.ecomplexityFun_le_cost (P := A.toOneWayProtocol m S enc u v d) fun x y =>
    (A.run_toOneWayProtocol henc u v d (hu x) y).trans (hf x y)

end Algorithm

namespace Randomized

variable {σ α β X Y Z : Type*}

/-- **One-pass randomized streaming space bounds public-coin one-way communication**: an `S`-bit
randomized one-pass streaming algorithm deciding `f x y` with error `ε` via `u x ++ v y` yields a
public-coin one-way protocol of cost at most `S` and error at most `ε`. -/
theorem oneWay_publicCoinComplexityFun_le_of_spaceLE (μ : Randomized σ α β) {m S : ℕ}
    (hμ : μ.SpaceLE m S) (u : X → List α) (v : Y → List α) (hu : ∀ x, (u x).length ≤ m)
    (d : β → Z) (f : X → Y → Z) {ε : ℝ}
    (hf : ∀ x y, (μ.toOuterMeasure {A | d (A.run (u x ++ v y)) ≠ f x y}).toReal ≤ ε) :
    OneWayProtocol.publicCoinComplexityFun ε f ≤ S := by
  classical
  let fallback : OneWayProtocol X Y Z :=
    ⟨S, fun _ => fun _ => false, fun _ y => d (μ.support_nonempty.choose.run (v y))⟩
  let toOW : Algorithm σ α β → OneWayProtocol X Y Z := fun A =>
    if h : A.SpaceLE m S then A.toOneWayProtocol m S h.choose u v d else fallback
  refine OneWayProtocol.publicCoinComplexityFun_le_of_solves (μ := μ.map toOW) ?_ ?_
  · rintro ⟨x, y⟩ _
    refine le_trans ?_ (hf x y)
    unfold RandomizedCost.errorProb Probability.PMF.errorProb
    rw [PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
      (PMF.toOuterMeasure_mono _ ?_)
    rintro A ⟨hA, hsupp⟩
    have hs := hμ A hsupp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, OneWayProtocol.randomizedCost, toOW,
      dite_eq_left hs] at hA ⊢
    rwa [A.run_toOneWayProtocol hs.choose_spec u v d (hu x) y, eq_comm] at hA
  · intro P hP
    obtain ⟨A, hA, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hP
    simp only [toOW, dite_eq_left (hμ A hA), Algorithm.cost_toOneWayProtocol, le_refl]

end Randomized

/-! ### : Multi-round (`p`-pass) protocols and exact `p`-pass streaming simulation -/

/-- An alternating **`p`-pass communication protocol** with `S`-bit messages between Alice (`X`) and
Bob (`Y`) outputting in `Z`.
* `p = 0`: no messages are sent and the output is constant.
* `p = 1`: Alice sends a single `S`-bit message and Bob computes the output locally.
* `p + 2`: Alice sends `S` bits, Bob replies with `S` bits, and the remaining `p + 1` passes
  continue from the exchanged messages. -/
inductive MultiRoundProtocol (X Y Z : Type*) (S : ℕ) : ℕ → Type _ where
  /-- Zero-pass constant protocol with no communication. -/
  | const (z : Z) : MultiRoundProtocol X Y Z S 0
  /-- Final (or sole) pass: Alice sends `S` bits and Bob outputs locally. -/
  | final (aliceSend : X → BitString S) (bobOutput : BitString S → Y → Z) :
      MultiRoundProtocol X Y Z S 1
  /-- One full round-trip: Alice sends `S` bits, Bob replies with `S` bits, and the protocol
  continues for `p + 1` further passes. -/
  | round {p : ℕ} (aliceSend : X → BitString S)
      (bobReply : BitString S → Y → BitString S)
      (cont : BitString S → BitString S → MultiRoundProtocol X Y Z S (p + 1)) :
      MultiRoundProtocol X Y Z S (p + 2)

namespace MultiRoundProtocol

variable {X Y Z : Type*} {S : ℕ}

/-- Number of `S`-bit messages exchanged in a `p`-pass alternating protocol (`2 p - 1` for `p ≥ 1`,
and `0` for `p = 0`). -/
@[expose] def messageCount (p : ℕ) : ℕ := 2 * p - 1

/-- Total bit cost of a `p`-pass alternating protocol with `S`-bit messages: `(2 p - 1) S`. -/
@[expose] def bitCost (p S : ℕ) : ℕ := messageCount p * S

/-- Execution of a `p`-pass alternating protocol on Alice's input `x` and Bob's input `y`. -/
@[expose] def run : {p : ℕ} → MultiRoundProtocol X Y Z S p → X → Y → Z
  | _, .const z, _, _ => z
  | _, .final a b, x, y => b (a x) y
  | _, .round a b cont, x, y =>
      let mA := a x
      let mB := b mA y
      (cont mA mB).run x y

/-- A `1`-pass alternating protocol is a one-way protocol of cost `S`. -/
def toOneWay : MultiRoundProtocol X Y Z S 1 → OneWayProtocol X Y Z
  | .final a b => ⟨S, a, b⟩

@[simp] theorem cost_toOneWay (P : MultiRoundProtocol X Y Z S 1) : P.toOneWay.cost = S := by
  cases P
  rfl

@[simp] theorem run_toOneWay (P : MultiRoundProtocol X Y Z S 1) (x : X) (y : Y) :
    P.toOneWay.run x y = P.run x y := by
  cases P
  rfl

/-- Embedding a Boolean `p`-pass alternating protocol into `Cslib.Communication.Protocol`: each
Alice/Bob message is transmitted bit by bit, and Bob announces the final Boolean output. -/
def toProtocol : {p : ℕ} → MultiRoundProtocol X Y Bool S p → Protocol X Y Bool
  | _, .const z => Protocol.output z
  | _, .final a b =>
      Protocol.aliceSend S a fun mA =>
        Protocol.bob (b mA) (Protocol.output false) (Protocol.output true)
  | _, .round a b cont =>
      Protocol.aliceSend S a fun mA =>
        Protocol.bobSend S (b mA) fun mB =>
          (cont mA mB).toProtocol

@[simp] theorem run_toProtocol : ∀ {p : ℕ} (P : MultiRoundProtocol X Y Bool S p) (x : X) (y : Y),
    P.toProtocol.run x y = P.run x y
  | _, .const _, _, _ => rfl
  | _, .final a b, x, y => by
      simp only [toProtocol, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output, run]
      cases b (a x) y <;> rfl
  | _, .round a b cont, x, y => by
      simp only [toProtocol, Protocol.run_aliceSend, Protocol.run_bobSend, run]
      exact run_toProtocol (cont (a x) (b (a x) y)) x y

/-- The embedded binary protocol of a `p`-pass protocol with `S`-bit messages has depth at most
`(2 p - 1) S + 1` for `p ≥ 1` (and `0` for `p = 0`). -/
theorem depth_toProtocol_le : ∀ {p : ℕ} (_hp : 0 < p) (P : MultiRoundProtocol X Y Bool S p),
    P.toProtocol.depth ≤ bitCost p S + 1
  | 0, hp, _ => absurd hp (lt_irrefl 0)
  | 1, _, .final a b => by
      refine (Protocol.depth_aliceSend_le (d := 1) fun _ => by simp).trans ?_
      simp [bitCost, messageCount]
  | p + 2, _, .round a b cont => by
      have ih := fun mA mB => depth_toProtocol_le (Nat.succ_pos p) (cont mA mB)
      refine (Protocol.depth_aliceSend_le fun mA =>
        Protocol.depth_bobSend_le fun mB => ih mA mB).trans ?_
      simp only [bitCost, messageCount, Nat.succ_eq_add_one]
      have hsub : 2 * (p + 2) - 1 = (2 * (p + 1) - 1) + 2 := by omega
      rw [hsub, add_mul]
      omega

/-- A public-coin randomized `p`-pass alternating protocol with `S`-bit messages. -/
abbrev PublicCoin (X Y Z : Type*) (S p : ℕ) : Type _ :=
  PMF (MultiRoundProtocol X Y Z S p)

namespace PublicCoin

/-- Error probability of a public-coin `p`-pass protocol on inputs `(x, y)` for `f`. -/
@[expose] noncomputable def errorProb {p : ℕ} (μ : PublicCoin X Y Z S p) (f : X → Y → Z)
    (x : X) (y : Y) : ℝ :=
  (μ.toOuterMeasure {P | P.run x y ≠ f x y}).toReal

/-- `μ` computes `f` with worst-case error at most `ε`. -/
@[expose] def Solves {p : ℕ} (μ : PublicCoin X Y Z S p) (ε : ℝ) (f : X → Y → Z) : Prop :=
  ∀ x y, μ.errorProb f x y ≤ ε

/-- Converting a Boolean public-coin `p`-pass protocol to `Cslib.Communication.PublicCoin` with
depth at most `(2 p - 1) S + 1`. -/
noncomputable def toCommunicationPublicCoin {p : ℕ} (μ : PublicCoin X Y Bool S p) :
    Communication.PublicCoin X Y Bool :=
  μ.map MultiRoundProtocol.toProtocol

theorem solves_toCommunicationPublicCoin {p : ℕ} {μ : PublicCoin X Y Bool S p} {ε : ℝ}
    {f : X → Y → Bool} (hμ : μ.Solves ε f) :
    μ.toCommunicationPublicCoin.Solves ε (fun x y z => f x y = z) Set.univ Set.univ := by
  intro x _ y _
  refine le_trans ?_ (hμ x y)
  unfold Communication.PublicCoin.errorProb Probability.PMF.errorProb
    toCommunicationPublicCoin errorProb
  rw [PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ ?_)
  rintro P ⟨hP, _⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, run_toProtocol] at hP ⊢
  exact Ne.symm hP

theorem depth_toCommunicationPublicCoin_le {p : ℕ} (hp : 0 < p) (μ : PublicCoin X Y Bool S p) :
    μ.toCommunicationPublicCoin.depth ≤ bitCost p S + 1 :=
  PMF.maxCost_map_le_of_le Protocol.depth MultiRoundProtocol.toProtocol μ fun P _ =>
    depth_toProtocol_le hp P

/-- Any Boolean function solved with error `ε` by a public-coin `p`-pass protocol with `S`-bit
messages has public-coin communication complexity at most `(2 p - 1) S + 1`. -/
theorem ecomplexityFun_le_of_solves {p : ℕ} (hp : 0 < p) {μ : PublicCoin X Y Bool S p} {ε : ℝ}
    {f : X → Y → Bool} (hμ : μ.Solves ε f) :
    Communication.PublicCoin.ecomplexityFun ε f ≤ bitCost p S + 1 :=
  (Communication.PublicCoin.ecomplexity_le_depth (solves_toCommunicationPublicCoin hμ)).trans
    (depth_toCommunicationPublicCoin_le hp μ)

end PublicCoin

end MultiRoundProtocol

/-! ### Multi-pass streaming API helpers and exact `p`-round simulation -/

namespace MultiPass

variable {σ α β X Y Z : Type*} (A : MultiPass σ α β)

/-- A multi-pass algorithm whose states reachable during `p` passes lie inside a finite set of
cardinality at most `2 ^ S` uses at most `S` bits of memory. -/
theorem spaceLE_of_subset_finset {p m S : ℕ} {T : Finset σ} (hT : A.reachable p m ⊆ T)
    (hcard : T.card ≤ 2 ^ S) : A.SpaceLE p m S :=
  Algorithm.exists_injOn_of_subset_finset hT hcard

/-- A multi-pass algorithm over a finite state space of size at most `2 ^ S` uses at most `S` bits
of memory for every pass count and stream length. -/
theorem spaceLE_of_card_le [Fintype σ] {p m S : ℕ} (h : Fintype.card σ ≤ 2 ^ S) :
    A.SpaceLE p m S :=
  A.spaceLE_of_subset_finset (T := Finset.univ) (fun _ _ => mem_coe.2 (mem_univ _)) h

/-- Translating items by `g` and outputs by `d` preserves multi-pass execution and memory. -/
def mapItems {α' β' : Type*} (g : α' → α) (d : β → β') : MultiPass σ α' β' where
  init := A.init
  update q a := A.update q (g a)
  output q := d (A.output q)
  endPass := A.endPass

theorem stateFrom_mapItems {α' β' : Type*} (g : α' → α) (d : β → β') (q : σ) (s : List α') :
    (A.mapItems g d).stateFrom q s = A.stateFrom q (s.map g) := by
  simp only [Algorithm.stateFrom, mapItems, List.foldl_map]

theorem passes_mapItems {α' β' : Type*} (g : α' → α) (d : β → β') (s : List α') (k : ℕ) :
    (A.mapItems g d).passes s k = A.passes (s.map g) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [passes_succ, passes_succ, ih]
      simp only [pass, mapItems, Algorithm.stateFrom, List.foldl_map]

theorem run_mapItems {α' β' : Type*} (g : α' → α) (d : β → β') (p : ℕ) (s : List α') :
    (A.mapItems g d).run p s = d (A.run p (s.map g)) := by
  rw [run, passes_mapItems]
  rfl

theorem SpaceLE.mapItems {A : MultiPass σ α β} {α' β' : Type*} {p m S : ℕ} (h : A.SpaceLE p m S)
    (g : α' → α) (d : β → β') : (A.mapItems g d).SpaceLE p m S := by
  obtain ⟨enc, henc⟩ := h
  refine ⟨enc, henc.mono ?_⟩
  rintro _ ⟨s, hs, k, hk, t, ht, rfl⟩
  refine ⟨s.map g, by simpa using hs, k, hk, t.map g, ht.map g, ?_⟩
  rw [A.stateFrom_mapItems, A.passes_mapItems]

/-- Helper constructing the alternating `(r + 1)`-pass communication protocol simulating the
remaining `r + 1` passes of `A` from shared state `q`. -/
noncomputable def toMultiRoundProtocolFrom (p m S : ℕ) (enc : σ → BitString S)
    (u : X → List α) (v : Y → List α) (d : β → Z) :
    (r : ℕ) → σ → MultiRoundProtocol X Y Z S (r + 1)
  | 0, q =>
      .final (fun x => enc (A.stateFrom q (u x)))
        (fun w y => d (A.output (A.endPass (A.stateFrom (A.decode p m S enc w) (v y)))))
  | r + 1, q =>
      .round (fun x => enc (A.stateFrom q (u x)))
        (fun w y => enc (A.endPass (A.stateFrom (A.decode p m S enc w) (v y))))
        (fun _ w' => toMultiRoundProtocolFrom p m S enc u v d r (A.decode p m S enc w'))

/-- Exact `p`-round communication protocol (`p ≥ 1`) with `S`-bit messages simulating `p` passes of
`A` on the split stream `u x ++ v y`, with total bit cost `(2 p - 1) S`. -/
noncomputable def toMultiRoundProtocol {p : ℕ} (hp : 0 < p) (m S : ℕ) (enc : σ → BitString S)
    (u : X → List α) (v : Y → List α) (d : β → Z) : MultiRoundProtocol X Y Z S p :=
  (Nat.sub_add_cancel hp) ▸ A.toMultiRoundProtocolFrom p m S enc u v d (p - 1) A.init

private theorem run_toMultiRoundProtocolFrom {p m S : ℕ} {enc : σ → BitString S}
    (henc : Set.InjOn enc (A.reachable p m)) (u : X → List α) (v : Y → List α) (d : β → Z)
    {x : X} {y : Y} (hm : (u x ++ v y).length ≤ m) (r k : ℕ) (hrk : k + r + 1 ≤ p) :
    (A.toMultiRoundProtocolFrom p m S enc u v d r (A.passes (u x ++ v y) k)).run x y =
      d (A.output (A.passes (u x ++ v y) (k + r + 1))) := by
  induction r generalizing k with
  | zero =>
      have hk : k < p := by omega
      simp only [toMultiRoundProtocolFrom, MultiRoundProtocol.run]
      rw [A.decode_enc henc (A.stateFrom_mem_reachable hm hk (List.prefix_append _ _)),
        ← A.pass_append, ← A.passes_succ]
  | succ r ih =>
      have hk : k < p := by omega
      have hk1 : k + 1 < p := by omega
      simp only [toMultiRoundProtocolFrom, MultiRoundProtocol.run]
      rw [A.decode_enc henc (A.stateFrom_mem_reachable hm hk (List.prefix_append _ _)),
        ← A.pass_append, ← A.passes_succ,
        A.decode_enc henc (A.passes_mem_reachable hm hk1), ih (k + 1) (by omega)]
      congr 3
      omega

/-- **Exact simulation of deterministic `p`-pass streaming by `p`-round communication**: when `enc`
is injective on the states reachable during `p` passes on streams of length at most `m`, the
`p`-round protocol with `S`-bit messages computes `d (A.run p (u x ++ v y))` on every pair with
`(u x ++ v y).length ≤ m`. -/
theorem run_toMultiRoundProtocol {p m S : ℕ} (hp : 0 < p) {enc : σ → BitString S}
    (henc : Set.InjOn enc (A.reachable p m)) (u : X → List α) (v : Y → List α) (d : β → Z)
    {x : X} {y : Y} (hm : (u x ++ v y).length ≤ m) :
    (A.toMultiRoundProtocol hp m S enc u v d).run x y = d (A.run p (u x ++ v y)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have h := A.run_toMultiRoundProtocolFrom henc u v d hm r 0 (by omega)
  simpa only [toMultiRoundProtocol, Nat.succ_sub_one, passes_zero, Nat.zero_add, run] using h

namespace Randomized

/-- Error probability of a randomized `p`-pass streaming algorithm `μ` against relation `R` on `s`.
-/
@[expose] noncomputable def errorProb (μ : Randomized σ α β) (p : ℕ)
    (R : List α → β → Prop) (s : List α) : ℝ :=
  (μ.toOuterMeasure {A | ¬R s (A.run p s)}).toReal

/-- `μ` solves `R` in `p` passes with error at most `ε` on streams of length at most `m`. -/
@[expose] def Solves (μ : Randomized σ α β) (p : ℕ) (ε : ℝ)
    (R : List α → β → Prop) (m : ℕ) : Prop :=
  ∀ s : List α, s.length ≤ m → μ.errorProb p R s ≤ ε

theorem Solves.mono {μ : Randomized σ α β} {p m m' : ℕ} {ε ε' : ℝ} {R : List α → β → Prop}
    (h : μ.Solves p ε R m) (hε : ε ≤ ε') (hm : m' ≤ m) : μ.Solves p ε' R m' :=
  fun s hs => (h s (hs.trans hm)).trans hε

theorem SpaceLE.mono {μ : Randomized σ α β} {p p' m m' S : ℕ}
    (h : μ.SpaceLE p' m' S) (hp : p ≤ p') (hm : m ≤ m') : μ.SpaceLE p m S :=
  fun A hA => (h A hA).mono hp hm

/-- A deterministic `p`-pass algorithm that always satisfies `R` solves `R` with error zero. -/
theorem solves_pure (A : MultiPass σ α β) {p m : ℕ} {R : List α → β → Prop}
    (hA : ∀ s : List α, s.length ≤ m → R s (A.run p s)) :
    Solves (PMF.pure A) p 0 R m := by
  classical
  intro s hs
  simp [errorProb, PMF.toOuterMeasure_pure_apply, hA s hs]

/-- A deterministic `p`-pass algorithm preserves its space bound as a point-mass randomized one. -/
theorem spaceLE_pure {A : MultiPass σ α β} {p m S : ℕ} (hA : A.SpaceLE p m S) :
    SpaceLE (PMF.pure A) p m S := by
  intro A' hA'
  exact (PMF.mem_support_pure_iff _ _).1 hA' ▸ hA

/-- Mapping items and outputs preserves randomized `p`-pass error bounds. -/
theorem errorProb_map_mapItems_le {α' β' : Type*} (μ : Randomized σ α β) (p : ℕ)
    (g : α' → α) (d : β → β') {R : List α → β → Prop} {R' : List α' → β' → Prop} (s : List α')
    (hR : ∀ c, R (s.map g) c → R' s (d c)) :
    errorProb (μ.map fun A => A.mapItems g d) p R' s ≤ μ.errorProb p R (s.map g) := by
  unfold errorProb
  rw [PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (μ.toOuterMeasure.mono fun A hA => ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, MultiPass.run_mapItems] at hA ⊢
  exact fun h => hA (hR _ h)

/-- Mapping items and outputs preserves randomized `p`-pass space bounds. -/
theorem SpaceLE.map_mapItems {α' β' : Type*} {μ : Randomized σ α β} {p m S : ℕ}
    (h : μ.SpaceLE p m S) (g : α' → α) (d : β → β') :
    SpaceLE (μ.map fun A => A.mapItems g d) p m S := by
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hA'
  exact (h A hA).mapItems g d

open Classical in
/-- Exact public-coin `p`-round protocol with `S`-bit messages simulating a randomized `p`-pass
streaming algorithm `μ`. -/
noncomputable def toMultiRoundPublicCoin (μ : Randomized σ α β) {p : ℕ} (hp : 0 < p) (m S : ℕ)
    (u : X → List α) (v : Y → List α) (d : β → Z) : MultiRoundProtocol.PublicCoin X Y Z S p :=
  let fallback : MultiRoundProtocol X Y Z S p :=
    μ.support_nonempty.choose.toMultiRoundProtocol hp m S (fun _ _ => false) u v d
  μ.map fun A =>
    if h : A.SpaceLE p m S then A.toMultiRoundProtocol hp m S h.choose u v d else fallback

/-- **Exact simulation of randomized `p`-pass streaming by public-coin `p`-round communication**:
the simulated `p`-round protocol achieves error at most `ε` whenever `μ` achieves error at most `ε`
on `u x ++ v y`. -/
theorem solves_toMultiRoundPublicCoin (μ : Randomized σ α β) {p m S : ℕ} (hp : 0 < p)
    (hμ : μ.SpaceLE p m S) (u : X → List α) (v : Y → List α)
    (hm : ∀ x y, (u x ++ v y).length ≤ m) (d : β → Z) (f : X → Y → Z) {ε : ℝ}
    (hf : ∀ x y, (μ.toOuterMeasure {A | d (A.run p (u x ++ v y)) ≠ f x y}).toReal ≤ ε) :
    (μ.toMultiRoundPublicCoin hp m S u v d).Solves ε f := by
  classical
  intro x y
  refine le_trans ?_ (hf x y)
  unfold MultiRoundProtocol.PublicCoin.errorProb toMultiRoundPublicCoin
  rw [PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
    (PMF.toOuterMeasure_mono _ ?_)
  rintro A ⟨hA, hsupp⟩
  have hs := hμ A hsupp
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, dite_eq_left hs] at hA ⊢
  rwa [A.run_toMultiRoundProtocol hp hs.choose_spec u v d (hm x y)] at hA

end Randomized

end MultiPass

/-! ### : Index and Set-Disjointness communication lower bounds -/

/-- The **Index** communication function: Alice holds an `n`-bit string `x : BitString n`, Bob
holds an index `j : Fin n`, and the goal is to output `x j`. -/
@[expose] def indexFn {n : ℕ} (x : BitString n) (j : Fin n) : Bool :=
  x j

/-- In any deterministic one-way protocol computing `indexFn`, Alice's message map must be
injective: two strings differing at coordinate `j` cannot share a message. -/
theorem OneWayProtocol.send_injective_of_run_eq_indexFn {n : ℕ}
    {P : OneWayProtocol (BitString n) (Fin n) Bool}
    (hP : ∀ x j, P.run x j = indexFn x j) : Function.Injective P.send := by
  intro x x' hxx
  funext j
  calc x j = P.run x j := (hP x j).symm
    _ = P.bobOutput (P.send x) j := rfl
    _ = P.bobOutput (P.send x') j := by rw [hxx]
    _ = x' j := hP x' j

/-- **Deterministic one-way lower bound for Index (counting)**: any deterministic one-way protocol
computing `indexFn` on `n` bits sends at least `n` bits. -/
theorem OneWayProtocol.le_cost_of_run_eq_indexFn {n : ℕ}
    {P : OneWayProtocol (BitString n) (Fin n) Bool}
    (hP : ∀ x j, P.run x j = indexFn x j) : n ≤ P.cost := by
  have hcard : Fintype.card (BitString n) ≤ Fintype.card (BitString P.cost) :=
    Fintype.card_le_of_injective P.send (send_injective_of_run_eq_indexFn hP)
  rw [BitString.card, BitString.card] at hcard
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hcard

/-- **Exact deterministic one-way communication complexity of Index**: `n` bits are both necessary
and sufficient. -/
theorem OneWayProtocol.ecomplexityFun_indexFn (n : ℕ) :
    OneWayProtocol.ecomplexityFun (@indexFn n) = n := by
  refine le_antisymm ?_ ?_
  · exact ecomplexityFun_le_cost (P := ⟨n, id, fun x j => x j⟩) fun _ _ => rfl
  · exact le_ecomplexityFun_iff.mpr fun P hP =>
      Nat.cast_le.mpr (le_cost_of_run_eq_indexFn hP)

/-- **Two-way upper bound for Index**: with interaction, Bob sends `j` in `⌈log₂ n⌉` bits and Alice
announces `x j` in `1` bit, yielding an exponential separation from one-way communication. -/
theorem twoWay_ecomplexityFun_indexFn_le (n : ℕ) :
    Protocol.ecomplexityFun (@indexFn n) ≤ Nat.clog 2 n + 1 := by
  simpa only [Fintype.card_fin] using Protocol.ecomplexityFun_le_clog_card_succ_right (@indexFn n)

/-! #### Information-theoretic lower bound for randomized one-way Index -/

/-- Binary entropy is nondecreasing on `[0, 1 / 2]`, from concavity and symmetry about `1 / 2`. -/
theorem binEntropy_mono_on_Icc_half {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    Real.binEntropy a ≤ Real.binEntropy b := by
  rcases eq_or_lt_of_le (hab.trans hb) with ha_half | ha_lt
  · have : a = b := le_antisymm hab (by linarith)
    rw [this]
  · set d : ℝ := 1 - 2 * a
    have hd : 0 < d := by linarith
    set t : ℝ := (1 - a - b) / d
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : t * a + (1 - t) * (1 - a) = b := by
      have hne : d ≠ 0 := hd.ne'
      simp only [t]
      field_simp [hne]
      simp only [d]
      ring
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha0, by linarith⟩
    have h1a_mem : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hconc :=
      Real.strictConcave_binEntropy.concaveOn.2 ha_mem h1a_mem ht0 h1t (add_sub_cancel t 1)
    simp only [smul_eq_mul, Real.binEntropy_one_sub, hcomb] at hconc
    linarith

/-- For `ε < 1 / 2`, the factor `1 - H₂(ε)` is strictly positive. -/
theorem one_sub_binEntropy_div_log_two_pos {ε : ℝ} (hε : ε < 1 / 2) :
    0 < 1 - Real.binEntropy ε / Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : Real.binEntropy ε < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by norm_num; linarith)
  rw [sub_pos, div_lt_one hlog]
  exact hlt

/-- Explicit rational lower bound at `ε = 1 / 3`: `1 / 15 ≤ 1 - H₂(1 / 3)` (from `3 ^ 5 ≤ 2 ^ 8`).
-/
theorem one_fifteenth_le_one_sub_binEntropy_one_third :
    (1 : ℝ) / 15 ≤ 1 - Real.binEntropy (1 / 3) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : (3 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 8 := by norm_num
  have hlog_ineq : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at h
  have hbe : Real.binEntropy (1 / 3) = Real.log 3 - 2 / 3 * Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  rw [hbe, sub_div, mul_div_assoc, div_self hlog2.ne', mul_one]
  have hratio : Real.log 3 / Real.log 2 ≤ 8 / 5 :=
    (div_le_iff₀ hlog2).mpr (by linarith)
  linarith

/-- Subadditivity of conditional entropy across the coordinates of an `n`-bit string:
`H(X | M) ≤ ∑ j, H(X_j | M)`. -/
private theorem conditionalEntropy_bitString_le_sum {M : Type*} [Finite M] :
    ∀ {n : ℕ} (p : PMF (M × BitString n)),
      PMF.conditionalEntropy p ≤
        ∑ j : Fin n, PMF.conditionalEntropy (p.map fun q => (q.1, q.2 j))
  | 0, p => by
      have h0 : PMF.conditionalEntropy p = 0 := by
        have h1 : PMF.conditionalEntropy p ≤ Real.logb 2 (Fintype.card (BitString 0)) :=
          PMF.conditionalEntropy_le_log_card p
        rw [BitString.card, pow_zero, Nat.cast_one, Real.logb_one] at h1
        exact le_antisymm h1 (PMF.conditionalEntropy_nonneg p)
      simp [h0]
  | n + 1, p => by
      have hsplit := PMF.conditionalEntropy_le_add_conditionalEntropy p
        (fun q => q.1) (fun q => q.2 0) (fun q => q.2)
      have hmap_id : (p.map fun q => (q.1, q.2)) = p := PMF.map_id p
      rw [hmap_id] at hsplit
      have htail_eq :
          PMF.conditionalEntropy (p.map fun q => ((q.1, q.2 0), q.2)) =
            PMF.conditionalEntropy (p.map fun q => ((q.1, q.2 0), Fin.tail q.2)) := by
        unfold PMF.conditionalEntropy
        have heq_joint :
            PMF.entropy (p.map fun q => ((q.1, q.2 0), q.2)) =
              PMF.entropy (p.map fun q => ((q.1, q.2 0), Fin.tail q.2)) := by
          let f : (M × Bool) × BitString n → (M × Bool) × BitString (n + 1) :=
            fun r => (r.1, Fin.cons r.1.2 r.2)
          have hf : Function.Injective f := by
            rintro ⟨⟨m₁, b₁⟩, t₁⟩ ⟨⟨m₂, b₂⟩, t₂⟩ h
            simp only [f, Prod.mk.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, ht⟩ := h
            have ht' : t₁ = t₂ := by
              funext i
              have := congrFun ht i.succ
              simpa only [Fin.cons_succ] using this
            rw [ht']
          have hcomp :
              (p.map fun q => ((q.1, q.2 0), q.2)) =
                (p.map fun q => ((q.1, q.2 0), Fin.tail q.2)).map f := by
            rw [PMF.map_comp]
            congr 1
            funext q
            simp only [Function.comp_apply, f, Fin.cons_self_tail]
          rw [hcomp, PMF.entropy_map_of_injective _ hf]
        have hfst :
            (p.map fun q => ((q.1, q.2 0), q.2)).map Prod.fst =
              (p.map fun q => ((q.1, q.2 0), Fin.tail q.2)).map Prod.fst := by
          simp only [PMF.map_comp, Function.comp_def]
        rw [heq_joint, hfst]
      have hdrop :
          PMF.conditionalEntropy (p.map fun q => ((q.1, q.2 0), Fin.tail q.2)) ≤
            PMF.conditionalEntropy (p.map fun q => (q.1, Fin.tail q.2)) := by
        have h := PMF.conditionalEntropy_map_fst_ge
          (p.map fun q => ((q.1, q.2 0), Fin.tail q.2)) Prod.fst
        simpa only [PMF.map_comp, Function.comp_def] using h
      have ih := conditionalEntropy_bitString_le_sum (p.map fun q => (q.1, Fin.tail q.2))
      simp only [PMF.map_comp, Function.comp_def, Fin.tail] at ih
      rw [Fin.sum_univ_succ]
      linarith

/-- Uniform distributional error on `BitString n × Fin n` equals the average over coordinates `j`
of the uniform error on `BitString n`. -/
private theorem uniform_distributionalError_indexFn_eq_avg {n : ℕ} (hn : 0 < n)
    (P : OneWayProtocol (BitString n) (Fin n) Bool) :
    (OneWayProtocol.randomizedCost (BitString n) (Fin n) Bool).distributionalError P
        (haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
         PMF.uniformOfFintype (BitString n × Fin n))
        (fun q z => indexFn q.1 q.2 = z) =
      (∑ j : Fin n,
        ((PMF.uniformOfFintype (BitString n)).toOuterMeasure
          {x | P.bobOutput (P.send x) j ≠ x j}).toReal) / n := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold RandomizedCost.distributionalError Probability.PMF.errorProb
  rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type, Finset.sum_comm]
  have hcard : (Fintype.card (BitString n × Fin n) : ℝ) = (2 ^ n : ℝ) * (n : ℝ) := by
    rw [Fintype.card_prod, BitString.card, Fintype.card_fin]
    push_cast
    rfl
  have hrhs : ∀ j : Fin n,
      ((PMF.uniformOfFintype (BitString n)).toOuterMeasure
        {x | P.bobOutput (P.send x) j ≠ x j}).toReal =
      ∑ x : BitString n, (if P.bobOutput (P.send x) j ≠ x j then ((2 ^ n : ℝ))⁻¹ else 0) := by
    intro j
    rw [PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcard_x : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by
      rw [BitString.card]
      push_cast
      rfl
    simp only [Set.mem_ofPred_eq, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hcard_x]
  simp_rw [hrhs, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P.bobOutput (P.send x) j = x j
  · have hmem : (x, j) ∉ {a : BitString n × Fin n |
        ¬(fun q z => indexFn q.1 q.2 = z) a
          ((OneWayProtocol.randomizedCost (BitString n) (Fin n) Bool).eval P a)} := by
      simp only [Set.mem_ofPred_eq, OneWayProtocol.randomizedCost, OneWayProtocol.run, indexFn,
        not_not]
      exact h.symm
    simp only [hmem, ↓reduceIte, ne_eq, h, not_true_eq_false, zero_mul]
  · have hmem : (x, j) ∈ {a : BitString n × Fin n |
        ¬(fun q z => indexFn q.1 q.2 = z) a
          ((OneWayProtocol.randomizedCost (BitString n) (Fin n) Bool).eval P a)} := by
      simp only [Set.mem_ofPred_eq, OneWayProtocol.randomizedCost, OneWayProtocol.run, indexFn]
      exact Ne.symm h
    simp only [hmem, ↓reduceIte, ne_eq, h, not_false_eq_true, PMF.uniformOfFintype_apply,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, mul_inv]

/-- **Distributional one-way lower bound for Index (Fano's inequality)**: any deterministic one-way
protocol erring with probability at most `ε ≤ 1 / 2` under the uniform distribution on
`BitString n × Fin n` sends at least `(1 - H₂(ε)) n` bits. -/
theorem one_sub_binEntropy_mul_le_cost_of_distributionalError_indexFn {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε : ε ≤ 1 / 2) (P : OneWayProtocol (BitString n) (Fin n) Bool)
    (herr :
      (OneWayProtocol.randomizedCost (BitString n) (Fin n) Bool).distributionalError P
        (haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
         PMF.uniformOfFintype (BitString n × Fin n))
        (fun q z => indexFn q.1 q.2 = z) ≤ ε) :
    (1 - Real.binEntropy ε / Real.log 2) * n ≤ P.cost := by
  let U := PMF.uniformOfFintype (BitString n)
  let joint : PMF (BitString P.cost × BitString n) := U.map fun x => (P.send x, x)
  -- `H(X | M) = H(X) - H(M) ≥ n - P.cost`
  have hjoint_ent : PMF.entropy joint = (n : ℝ) := by
    have hinj : Function.Injective (fun x : BitString n => (P.send x, x)) :=
      fun _ _ h => (Prod.mk.inj h).2
    rw [PMF.entropy_map_of_injective U hinj, PMF.entropy_uniform, BitString.card,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hmsg_ent : PMF.entropy (joint.map Prod.fst) ≤ (P.cost : ℝ) := by
    have h := PMF.entropy_le_log_card (joint.map Prod.fst)
    rwa [BitString.card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one] at h
  have hcond_lb : (n : ℝ) - P.cost ≤ PMF.conditionalEntropy joint := by
    unfold PMF.conditionalEntropy
    linarith
  -- Subadditivity + Fano on each coordinate `j : Fin n`
  let e : Fin n → ℝ := fun j =>
    (U.toOuterMeasure {x | P.bobOutput (P.send x) j ≠ x j}).toReal
  have he_mem : ∀ j : Fin n, e j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using Probability.PMF.toOuterMeasure_le_one U _)⟩
  have hfano : ∀ j : Fin n,
      PMF.conditionalEntropy (joint.map fun q => (q.1, q.2 j)) ≤
        Real.binEntropy (e j) / Real.log 2 := by
    intro j
    have hmap : (joint.map fun q => (q.1, q.2 j)) = U.map (fun x => (P.send x, x j)) := by
      simp only [joint, PMF.map_comp, Function.comp_def]
    rw [hmap]
    have hF := PMF.conditionalEntropy_map_le_binEntropy_add_mul_logb U
      (fun x => x j) P.send (fun m => P.bobOutput m j)
    have hcard : (Fintype.card Bool : ℝ) - 1 = 1 := by norm_num
    rw [hcard, Real.logb_one, mul_zero, add_zero] at hF
    exact hF
  have hsum_le : PMF.conditionalEntropy joint ≤
      (∑ j : Fin n, Real.binEntropy (e j)) / Real.log 2 := by
    rw [Finset.sum_div]
    exact (conditionalEntropy_bitString_le_sum joint).trans
      (Finset.sum_le_sum fun j _ => hfano j)
  -- Jensen's inequality for `binEntropy` + monotonicity on `[0, 1 / 2]`
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set ebar : ℝ := (∑ j : Fin n, e j) / n
  have hebar_nonneg : 0 ≤ ebar :=
    div_nonneg (Finset.sum_nonneg fun j _ => (he_mem j).1) hn_pos.le
  have hebar_le : ebar ≤ ε := by
    rwa [uniform_distributionalError_indexFn_eq_avg hn P] at herr
  have hjensen : (∑ j : Fin n, Real.binEntropy (e j)) / (n : ℝ) ≤ Real.binEntropy ebar := by
    have hJ := Real.strictConcave_binEntropy.concaveOn.le_map_sum
      (t := (Finset.univ : Finset (Fin n))) (w := fun _ => (n : ℝ)⁻¹) (p := e)
      (fun _ _ => inv_nonneg.mpr hn_pos.le)
      (by simp [hn_pos.ne'])
      (fun j _ => he_mem j)
    simp only [smul_eq_mul] at hJ
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at hJ
    exact hJ
  have hsum_be : (∑ j : Fin n, Real.binEntropy (e j)) ≤ (n : ℝ) * Real.binEntropy ε := by
    have h2 : Real.binEntropy ebar ≤ Real.binEntropy ε :=
      binEntropy_mono_on_Icc_half hebar_nonneg hebar_le hε
    exact (div_le_iff₀ hn_pos).mp (hjensen.trans h2) |>.trans_eq (mul_comm _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcond_ub : PMF.conditionalEntropy joint ≤ (n : ℝ) * (Real.binEntropy ε / Real.log 2) := by
    calc PMF.conditionalEntropy joint
        ≤ (∑ j : Fin n, Real.binEntropy (e j)) / Real.log 2 := hsum_le
      _ ≤ ((n : ℝ) * Real.binEntropy ε) / Real.log 2 :=
          div_le_div_of_nonneg_right hsum_be hlog2.le
      _ = (n : ℝ) * (Real.binEntropy ε / Real.log 2) := mul_div_assoc _ _ _
  linarith

/-- **Randomized one-way lower bound for Index**: any public-coin one-way protocol computing
`indexFn` on `n` bits with worst-case error `ε ≤ 1 / 2` and bit cost at most `c` satisfies
`(1 - H₂(ε)) n ≤ c`. -/
theorem one_sub_binEntropy_mul_le_of_oneWay_publicCoin_indexFn {n c : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 2)
    (hcc : OneWayProtocol.publicCoinComplexityFun ε (@indexFn n) ≤ c) :
    (1 - Real.binEntropy ε / Real.log 2) * n ≤ c := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ, hmax⟩ := RandomizedCost.ecomplexity_le_iff.mp hcc
  obtain ⟨P, hPsupp, hPerr⟩ :=
    hμ.exists_distributionalError_le (PMF.uniformOfFintype (BitString n × Fin n))
      (fun _ _ => trivial)
  have hPcost : P.cost ≤ c := Nat.cast_le.mp ((PMF.le_maxCost hPsupp).trans hmax)
  have hlb := one_sub_binEntropy_mul_le_cost_of_distributionalError_indexFn hn hε P hPerr
  exact hlb.trans (Nat.cast_le.mpr hPcost)

/-- Concrete randomized one-way lower bound for Index at error `1 / 3`: `n ≤ 15 c`. -/
theorem le_fifteen_mul_of_oneWay_publicCoin_indexFn_one_third {n c : ℕ}
    (hcc : OneWayProtocol.publicCoinComplexityFun (1 / 3) (@indexFn n) ≤ c) :
    n ≤ 15 * c := by
  have h1 := one_sub_binEntropy_mul_le_of_oneWay_publicCoin_indexFn (by norm_num) hcc
  have h2 := one_fifteenth_le_one_sub_binEntropy_one_third
  have h3 : (n : ℝ) / 15 ≤ (c : ℝ) := by
    calc (n : ℝ) / 15 = (1 / 15 : ℝ) * n := by ring
      _ ≤ (1 - Real.binEntropy (1 / 3) / Real.log 2) * n :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
      _ ≤ c := h1
  have h4 : (n : ℝ) ≤ 15 * (c : ℝ) := by linarith
  exact_mod_cast h4

/-! #### One-way and multi-round Set-Disjointness lower bounds -/

/-- **Deterministic one-way lower bound for Set-Disjointness (counting / distinct rows)**:
Alice's message map must distinguish all `2 ^ n` inputs, so `n ≤ P.cost`. -/
theorem OneWayProtocol.le_cost_of_run_eq_disjointness {n : ℕ}
    {P : OneWayProtocol (BitString n) (BitString n) Bool}
    (hP : ∀ x y, P.run x y = disjointness x y) : n ≤ P.cost := by
  have hinj : Function.Injective P.send := by
    intro x x' hxx
    funext i
    let ei : BitString n := fun j => decide (j = i)
    have hdisj : disjointness x ei = disjointness x' ei := by
      rw [← hP x ei, ← hP x' ei, run, run, hxx]
    have hval (z : BitString n) : disjointness z ei = !z i := by
      rw [Bool.eq_iff_iff]
      simp only [disjointness, decide_eq_true_eq]
      constructor
      · intro h
        have hi := h i
        simp only [ei, decide_true, Bool.and_true] at hi
        simp [hi]
      · intro h j
        by_cases hj : j = i
        · subst hj
          simp only [Bool.not_eq_true'] at h
          simp [ei, h]
        · simp [ei, hj]
    rw [hval x, hval x'] at hdisj
    exact Bool.not_inj hdisj
  have hcard : Fintype.card (BitString n) ≤ Fintype.card (BitString P.cost) :=
    Fintype.card_le_of_injective P.send hinj
  rw [BitString.card, BitString.card] at hcard
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hcard

/-- **Fooling-set bound for `p`-round alternating protocols**: a fooling set `S` for a non-constant
Boolean function `f` satisfies `|S| < 2 ^ ((2 p - 1) S_bits + 1)`. -/
theorem MultiRoundProtocol.foolingSet_card_lt_two_pow {X Y : Type*} {S_bits p : ℕ} (hp : 0 < p)
    {f : X → Y → Bool} {z : Bool} {F : Finset (X × Y)}
    (hF : IsFoolingSet f z F) (hz : ∃ x y, f x y ≠ z)
    (P : MultiRoundProtocol X Y Bool S_bits p) (hP : ∀ x y, P.run x y = f x y) :
    #F < 2 ^ (bitCost p S_bits + 1) := by
  have hrun : P.toProtocol.run = f := funext₂ fun x y => (run_toProtocol P x y).trans (hP x y)
  have hlt := hF.card_lt_two_pow hrun hz
  exact hlt.trans_le (Nat.pow_le_pow_right two_pos (depth_toProtocol_le hp P))

/-- **Deterministic `p`-round lower bound for Set-Disjointness (fooling set)**: any `p`-pass
alternating protocol (`p ≥ 1`) with `S`-bit messages computing `disjointness` on `n` bits satisfies
`n ≤ (2 p - 1) S`. -/
theorem MultiRoundProtocol.le_bitCost_of_run_eq_disjointness {n S_bits p : ℕ} (hp : 0 < p)
    (P : MultiRoundProtocol (BitString n) (BitString n) Bool S_bits p)
    (hP : ∀ x y, P.run x y = disjointness x y) :
    n ≤ bitCost p S_bits := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have hF := isFoolingSet_disjointness (univ : Finset (BitString n))
  have hz : ∃ x y : BitString n, disjointness x y ≠ true :=
    ⟨fun _ => true, fun _ => true, fun h => by
      simp only [disjointness, decide_eq_true_eq] at h
      exact absurd (h ⟨0, hn⟩) (by decide)⟩
  have hlt := P.foolingSet_card_lt_two_pow hp hF hz hP
  rw [card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, card_univ, BitString.card] at hlt
  have : n < bitCost p S_bits + 1 := (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
  omega

/-- **Randomized `p`-round lower bound for Set-Disjointness**: any public-coin `p`-pass alternating
protocol (`p ≥ 1`) with `S`-bit messages solving `disjointness` on `n` bits with error `ε ≤ 1 / 2`
satisfies `n ≤ 2 ^ 10 r ((2 p - 1) S + 1) + 2 ^ 12` whenever `(4 ε (1 - ε)) ^ r ≤ 1 / 64`. -/
theorem MultiRoundProtocol.PublicCoin.le_of_solves_disjointness {n S_bits p r : ℕ} {ε : ℝ}
    (hp : 0 < p) (hε : ε ≤ 1 / 2) (hr : (4 * ε * (1 - ε)) ^ r ≤ 1 / 64)
    (μ : MultiRoundProtocol.PublicCoin (BitString n) (BitString n) Bool S_bits p)
    (hμ : μ.Solves ε disjointness) :
    n ≤ 2 ^ 10 * r * (bitCost p S_bits + 1) + 2 ^ 12 := by
  have hcc : Communication.PublicCoin.ecomplexityFun ε
      (disjointness : BitString n → BitString n → Bool) ≤
        ((bitCost p S_bits + 1 : ℕ) : ℕ∞) := by
    simpa only [Nat.cast_add, Nat.cast_one] using ecomplexityFun_le_of_solves hp hμ
  exact Communication.PublicCoin.le_of_ecomplexityFun_disjointness_le hε hr hcc

/-! ### : `Ω(n)` one-pass streaming space lower bounds via one-way Index -/

/-- Appending a single query item `j` to `BitString.positions x` gives maximum frequency `2` when
`x j = true` and `1` when `x j = false`. -/
theorem maxFreq_positions_append_singleton {n : ℕ} (x : BitString n) (j : Fin n) :
    maxFreq (BitString.positions x ++ [j]) = if x j then 2 else 1 := by
  have hne : BitString.positions x ++ [j] ≠ [] := by simp
  by_cases hx : x j = true
  · simp only [hx, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun a _ => ?_
      rw [List.count_append]
      have h1 : (BitString.positions x).count a ≤ 1 :=
        List.nodup_iff_count_le_one.mp (BitString.nodup_positions x) a
      have h2 : ([j] : List (Fin n)).count a ≤ 1 :=
        List.nodup_iff_count_le_one.mp (List.nodup_singleton j) a
      omega
    · have hc : (BitString.positions x ++ [j]).count j = 2 := by
        simp [List.count_append, List.Nodup.count (BitString.nodup_positions x), hx]
      have hmem : j ∈ (BitString.positions x ++ [j]).toFinset := by simp
      exact hc ▸ Finset.le_sup (f := fun a => (BitString.positions x ++ [j]).count a) hmem
  · have hxf : x j = false := Bool.eq_false_iff.mpr hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    have hnd : (BitString.positions x ++ [j]).Nodup := by
      rw [List.nodup_append]
      refine ⟨BitString.nodup_positions x, List.nodup_singleton j, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb
      subst hab
      rw [BitString.mem_positions] at ha
      exact absurd ha hx
    exact le_antisymm (maxFreq_le_one_of_nodup hnd) (one_le_maxFreq hne)

/-- Appending `(j, true)` to the graph stream of `x : BitString n` produces `n` distinct items when
`x j = true` and `n + 1` distinct items when `x j = false`. -/
theorem freqMoment_zero_graphStream_append_singleton {n : ℕ} (x : BitString n) (j : Fin n) :
    freqMoment 0 (graphStream x ++ [(j, true)]) = if x j then n else n + 1 := by
  rw [freqMoment_zero]
  have hset : (graphStream x ++ [(j, true)]).toFinset =
      insert (j, true) (graphStream x).toFinset := by
    ext p
    simp [or_comm]
  have hcard_base : (graphStream x).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup (nodup_graphStream x), length_graphStream]
  rw [hset]
  by_cases hx : x j = true
  · have hmem : (j, true) ∈ (graphStream x).toFinset := by
      rw [List.mem_toFinset, mem_graphStream]
      exact hx
    rw [Finset.insert_eq_of_mem hmem, hcard_base]
    simp [hx]
  · have hnot : (j, true) ∉ (graphStream x).toFinset := by
      rw [List.mem_toFinset, mem_graphStream]
      exact hx
    rw [Finset.card_insert_of_notMem hnot, hcard_base]
    simp [hx]

/-- **Deterministic one-pass space lower bound for approximating `F_∞` (via Index)**: any
deterministic one-pass streaming algorithm approximating `maxFreq` within `< 1 / 3` relative error
on nonempty streams of at most `n + 1` items of `Fin n` requires at least `n` bits of memory. -/
theorem onePass_det_maxFreq_approx_space_lower_bound {σ : Type*} {n S : ℕ}
    (A : Algorithm σ (Fin n) ℝ)
    (hA : ∀ s : List (Fin n), s.length ≤ n + 1 → s ≠ [] →
      |A.run s - maxFreq s| < (maxFreq s : ℝ) / 3)
    (hspace : A.SpaceLE n S) : n ≤ S := by
  classical
  let d : ℝ → Bool := fun Y => decide (4 / 3 ≤ Y)
  have hcc := A.oneWay_ecomplexityFun_le_of_spaceLE hspace BitString.positions (fun j => [j])
    BitString.length_positions_le d (@indexFn n) fun x j => by
      have hlen : (BitString.positions x ++ [j]).length ≤ n + 1 := by
        rw [List.length_append, List.length_singleton]
        have := BitString.length_positions_le x
        omega
      have hne : BitString.positions x ++ [j] ≠ [] := by simp
      have happrox := hA _ hlen hne
      have hdec := decide_lt_four_thirds_eq hne happrox
      have hnd : (BitString.positions x ++ [j]).Nodup ↔ x j = false := by
        rw [← maxFreq_le_one_iff, maxFreq_positions_append_singleton]
        cases x j <;> decide
      have hlt : decide (A.run (BitString.positions x ++ [j]) < 4 / 3) = !x j := by
        rw [hdec, Bool.eq_iff_iff, decide_eq_true_iff, hnd]
        cases x j <;> decide
      simp only [d, indexFn]
      have hnot : decide (4 / 3 ≤ A.run (BitString.positions x ++ [j])) =
          !decide (A.run (BitString.positions x ++ [j]) < 4 / 3) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      rw [hnot, hlt, Bool.not_not]
  rw [OneWayProtocol.ecomplexityFun_indexFn] at hcc
  exact Nat.cast_le.mp hcc

/-- **Randomized one-pass space lower bound for approximating `F_∞` (via Index)**: any randomized
one-pass streaming algorithm approximating `maxFreq` within `< 1 / 3` relative error with error
`ε ≤ 1 / 2` on nonempty streams of at most `n + 1` items of `Fin n` satisfies
`(1 - H₂(ε)) n ≤ S`. -/
theorem onePass_rand_maxFreq_approx_space_lower_bound {σ : Type*} {n S : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 2) (μ : Randomized σ (Fin n) ℝ)
    (hμ : μ.Solves ε (fun s Y => s ≠ [] → |Y - maxFreq s| < (maxFreq s : ℝ) / 3) (n + 1))
    (hspace : μ.SpaceLE n S) :
    (1 - Real.binEntropy ε / Real.log 2) * n ≤ S := by
  classical
  let d : ℝ → Bool := fun Y => decide (4 / 3 ≤ Y)
  have hcc := μ.oneWay_publicCoinComplexityFun_le_of_spaceLE hspace BitString.positions
    (fun j => [j]) BitString.length_positions_le d (@indexFn n) (ε := ε) fun x j => by
      have hlen : (BitString.positions x ++ [j]).length ≤ n + 1 := by
        rw [List.length_append, List.length_singleton]
        have := BitString.length_positions_le x
        omega
      refine le_trans ?_ (hμ _ hlen)
      unfold Randomized.errorProb
      refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
        (μ.toOuterMeasure.mono fun A hA => ?_)
      rw [Set.mem_ofPred_eq] at hA ⊢
      intro hok
      have hne : BitString.positions x ++ [j] ≠ [] := by simp
      have hdec := decide_lt_four_thirds_eq hne (hok hne)
      have hnd : (BitString.positions x ++ [j]).Nodup ↔ x j = false := by
        rw [← maxFreq_le_one_iff, maxFreq_positions_append_singleton]
        cases x j <;> decide
      have hlt : decide (A.run (BitString.positions x ++ [j]) < 4 / 3) = !x j := by
        rw [hdec, Bool.eq_iff_iff, decide_eq_true_iff, hnd]
        cases x j <;> decide
      have hnot : decide (4 / 3 ≤ A.run (BitString.positions x ++ [j])) =
          !decide (A.run (BitString.positions x ++ [j]) < 4 / 3) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      exact hA (by simp only [d, indexFn]; rw [hnot, hlt, Bool.not_not])
  exact one_sub_binEntropy_mul_le_of_oneWay_publicCoin_indexFn hε hcc

/-- Concrete randomized one-pass lower bound for approximating `F_∞` at error `1 / 3`:
`n ≤ 15 S`. -/
theorem onePass_rand_maxFreq_approx_one_third_space_lower_bound {σ : Type*} {n S : ℕ}
    (μ : Randomized σ (Fin n) ℝ)
    (hμ : μ.Solves (1 / 3) (fun s Y => s ≠ [] → |Y - maxFreq s| < (maxFreq s : ℝ) / 3) (n + 1))
    (hspace : μ.SpaceLE n S) : n ≤ 15 * S := by
  have h1 := onePass_rand_maxFreq_approx_space_lower_bound (by norm_num) μ hμ hspace
  have h2 := one_fifteenth_le_one_sub_binEntropy_one_third
  have h3 : (n : ℝ) / 15 ≤ (S : ℝ) := by
    calc (n : ℝ) / 15 = (1 / 15 : ℝ) * n := by ring
      _ ≤ (1 - Real.binEntropy (1 / 3) / Real.log 2) * n :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
      _ ≤ S := h1
  have h4 : (n : ℝ) ≤ 15 * (S : ℝ) := by linarith
  exact_mod_cast h4

/-- **Deterministic one-pass space lower bound for exact distinct elements `F_0` (via Index)**:
computing `freqMoment 0` on streams of at most `n + 1` items of `Fin n × Bool` requires `n` bits. -/
theorem onePass_det_distinctElements_space_lower_bound {σ : Type*} {n S : ℕ}
    (A : Algorithm σ (Fin n × Bool) ℕ)
    (hA : ∀ s : List (Fin n × Bool), s.length ≤ n + 1 → A.run s = freqMoment 0 s)
    (hspace : A.SpaceLE n S) : n ≤ S := by
  have hcc := A.oneWay_ecomplexityFun_le_of_spaceLE hspace graphStream (fun j => [(j, true)])
    (fun x => (length_graphStream x).le) (fun c => decide (c = n)) (@indexFn n) fun x j => by
      have hlen : (graphStream x ++ [(j, true)]).length ≤ n + 1 := by
        rw [List.length_append, length_graphStream, List.length_singleton]
      rw [hA _ hlen, freqMoment_zero_graphStream_append_singleton]
      cases hx : x j <;> simp [indexFn, hx]
  rw [OneWayProtocol.ecomplexityFun_indexFn] at hcc
  exact Nat.cast_le.mp hcc

/-- **Randomized one-pass space lower bound for exact distinct elements `F_0` (via Index)**:
computing `freqMoment 0` with error `ε ≤ 1 / 2` on streams of at most `n + 1` items of
`Fin n × Bool` satisfies `(1 - H₂(ε)) n ≤ S`. -/
theorem onePass_rand_distinctElements_space_lower_bound {σ : Type*} {n S : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 2) (μ : Randomized σ (Fin n × Bool) ℕ)
    (hμ : μ.Solves ε (fun s c => c = freqMoment 0 s) (n + 1)) (hspace : μ.SpaceLE n S) :
    (1 - Real.binEntropy ε / Real.log 2) * n ≤ S := by
  have hcc := μ.oneWay_publicCoinComplexityFun_le_of_spaceLE hspace graphStream
    (fun j => [(j, true)]) (fun x => (length_graphStream x).le) (fun c => decide (c = n))
    (@indexFn n) (ε := ε) fun x j => by
      have hlen : (graphStream x ++ [(j, true)]).length ≤ n + 1 := by
        rw [List.length_append, length_graphStream, List.length_singleton]
      refine le_trans ?_ (hμ _ hlen)
      unfold Randomized.errorProb
      refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
        (μ.toOuterMeasure.mono fun A hA => ?_)
      rw [Set.mem_ofPred_eq] at hA ⊢
      intro hok
      rw [hok, freqMoment_zero_graphStream_append_singleton] at hA
      cases hx : x j <;> simp [indexFn, hx] at hA
  exact one_sub_binEntropy_mul_le_of_oneWay_publicCoin_indexFn hε hcc

/-- Equivalence between `Bool` and `Fin 2`. -/
private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i.val = 1)
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Embedding `Fin (N / 2) × Bool` into `Fin N` by pairing consecutive indices. -/
private def pairEmbedding (N : ℕ) : Fin (N / 2) × Bool ↪ Fin N :=
  (Equiv.prodCongrRight fun _ => boolEquivFin2).toEmbedding.trans
    (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self N 2)))

/-- **Deterministic one-pass space lower bound for `F_0` over `Fin N`**: `N / 2 ≤ S`. -/
theorem onePass_det_distinctElements_fin_space_lower_bound {σ : Type*} {N S : ℕ}
    (A : Algorithm σ (Fin N) ℕ)
    (hA : ∀ s : List (Fin N), s.length ≤ N / 2 + 1 → A.run s = freqMoment 0 s)
    (hspace : A.SpaceLE (N / 2) S) : N / 2 ≤ S := by
  let e := pairEmbedding N
  refine onePass_det_distinctElements_space_lower_bound (A.reduce [] e id) (fun s hs => ?_)
    (Algorithm.SpaceLE.reduce [] (by rwa [List.length_nil, Nat.zero_add]) e id)
  rw [Algorithm.run_reduce, List.nil_append, id, ← freqMoment_map e.injective]
  exact hA _ (by rwa [List.length_map])

/-- **Randomized one-pass space lower bound for `F_0` over `Fin N`**:
`(1 - H₂(ε)) ⌊N / 2⌋ ≤ S`. -/
theorem onePass_rand_distinctElements_fin_space_lower_bound {σ : Type*} {N S : ℕ} {ε : ℝ}
    (hε : ε ≤ 1 / 2) (μ : Randomized σ (Fin N) ℕ)
    (hμ : μ.Solves ε (fun s c => c = freqMoment 0 s) (N / 2 + 1))
    (hspace : μ.SpaceLE (N / 2) S) :
    (1 - Real.binEntropy ε / Real.log 2) * (N / 2 : ℕ) ≤ S := by
  let e := pairEmbedding N
  refine onePass_rand_distinctElements_space_lower_bound hε (μ.map fun A => A.reduce [] e id)
    (fun s hs => ?_)
    (Randomized.SpaceLE.map_reduce [] (by rwa [List.length_nil, Nat.zero_add]) e id)
  refine (μ.errorProb_map_reduce_le [] e id s fun c hc => ?_).trans
    (hμ _ (by rwa [List.nil_append, List.length_map]))
  rw [hc, List.nil_append, freqMoment_map e.injective]
  rfl

/-- Concrete randomized one-pass lower bound for `F_0` over `Fin N` at error `1 / 3`:
`N / 2 ≤ 15 S`. -/
theorem onePass_rand_distinctElements_fin_one_third_space_lower_bound {σ : Type*} {N S : ℕ}
    (μ : Randomized σ (Fin N) ℕ)
    (hμ : μ.Solves (1 / 3) (fun s c => c = freqMoment 0 s) (N / 2 + 1))
    (hspace : μ.SpaceLE (N / 2) S) : N / 2 ≤ 15 * S := by
  have h1 := onePass_rand_distinctElements_fin_space_lower_bound (by norm_num) μ hμ hspace
  have h2 := one_fifteenth_le_one_sub_binEntropy_one_third
  have h3 : ((N / 2 : ℕ) : ℝ) / 15 ≤ (S : ℝ) := by
    calc ((N / 2 : ℕ) : ℝ) / 15 = (1 / 15 : ℝ) * (N / 2 : ℕ) := by ring
      _ ≤ (1 - Real.binEntropy (1 / 3) / Real.log 2) * (N / 2 : ℕ) :=
          mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ S := h1
  have h4 : ((N / 2 : ℕ) : ℝ) ≤ 15 * (S : ℝ) := by linarith
  exact_mod_cast h4

/-! ### : `Ω(n / p)` multi-pass streaming space lower bounds via Set-Disjointness -/

/-- Embedding `Fin (N / 3) × Fin 3` into `Fin N` by consecutive triples. -/
private def tripleEmbedding (N : ℕ) : Fin (N / 3) × Fin 3 ↪ Fin N :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self N 3))

/-- Prefixing `Fin.last n` to `(BitString.positions x ++ BitString.positions y).map Fin.castSucc`
yields a nonempty stream whose items are distinct if and only if `disjointness x y = true`. -/
private theorem nodup_last_cons_positions_append {n : ℕ} (x y : BitString n) :
    ([Fin.last n] ++ (BitString.positions x).map Fin.castSucc ++
      (BitString.positions y).map Fin.castSucc).Nodup ↔ disjointness x y = true := by
  rw [List.append_assoc, ← List.map_append, List.singleton_append, List.nodup_cons,
    List.nodup_map_iff (Fin.castSucc_injective n)]
  simp only [List.mem_map, Fin.castSucc_ne_last, and_false, exists_false, not_false_eq_true,
    true_and, nodup_positions_append]

/-- **Deterministic `p`-pass space lower bound for distinctness**: deciding `s.Nodup` in `p ≥ 1`
passes on streams of at most `2 n` items of `Fin n` with `S` bits of memory satisfies
`n ≤ (2 p - 1) S`. -/
theorem multiPass_det_nodup_space_lower_bound {σ : Type*} {n p S : ℕ} (hp : 0 < p)
    (A : MultiPass σ (Fin n) Bool)
    (hA : ∀ s : List (Fin n), s.length ≤ 2 * n → A.run p s = decide s.Nodup)
    (hspace : A.SpaceLE p (2 * n) S) : n ≤ (2 * p - 1) * S := by
  obtain ⟨enc, henc⟩ := hspace
  have hlen : ∀ x y : BitString n,
      (BitString.positions x ++ BitString.positions y).length ≤ 2 * n := fun x y => by
    rw [List.length_append]
    have := BitString.length_positions_le x
    have := BitString.length_positions_le y
    omega
  let P := A.toMultiRoundProtocol hp (2 * n) S enc BitString.positions BitString.positions id
  have hP : ∀ x y, P.run x y = disjointness x y := fun x y => by
    rw [A.run_toMultiRoundProtocol hp henc _ _ _ (hlen x y), id, hA _ (hlen x y),
      Bool.eq_iff_iff, decide_eq_true_iff, nodup_positions_append]
  exact P.le_bitCost_of_run_eq_disjointness hp hP

/-- **Randomized `p`-pass space lower bound for distinctness**: deciding `s.Nodup` in `p ≥ 1`
passes with error `ε ≤ 1 / 2` and `S` bits of memory satisfies
`n ≤ 2 ^ 10 r ((2 p - 1) S + 1) + 2 ^ 12` whenever `(4 ε (1 - ε)) ^ r ≤ 1 / 64`. -/
theorem multiPass_rand_nodup_space_lower_bound {σ : Type*} {n p S r : ℕ} {ε : ℝ}
    (hp : 0 < p) (hε : ε ≤ 1 / 2) (hr : (4 * ε * (1 - ε)) ^ r ≤ 1 / 64)
    (μ : MultiPass.Randomized σ (Fin n) Bool)
    (hμ : μ.Solves p ε (fun s c => c = decide s.Nodup) (2 * n))
    (hspace : μ.SpaceLE p (2 * n) S) :
    n ≤ 2 ^ 10 * r * ((2 * p - 1) * S + 1) + 2 ^ 12 := by
  have hlen : ∀ x y : BitString n,
      (BitString.positions x ++ BitString.positions y).length ≤ 2 * n := fun x y => by
    rw [List.length_append]
    have := BitString.length_positions_le x
    have := BitString.length_positions_le y
    omega
  have hsol := μ.solves_toMultiRoundPublicCoin hp hspace BitString.positions BitString.positions
    hlen id disjointness (ε := ε) fun x y => by
      refine le_of_eq_of_le ?_ (hμ _ (hlen x y))
      unfold MultiPass.Randomized.errorProb
      congr 2
      ext A
      have hd : disjointness x y =
          decide (BitString.positions x ++ BitString.positions y).Nodup := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, nodup_positions_append]
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, id, hd]
  exact MultiRoundProtocol.PublicCoin.le_of_solves_disjointness hp hε hr _ hsol

/-- **Deterministic `p`-pass space lower bound for approximating `F_∞`**: approximating `maxFreq`
within `< 1 / 3` relative error in `p ≥ 1` passes on nonempty streams of at most `2 n + 1` items
of `Fin (n + 1)` with `S` bits of memory satisfies `n ≤ (2 p - 1) S`. -/
theorem multiPass_det_maxFreq_approx_space_lower_bound {σ : Type*} {n p S : ℕ} (hp : 0 < p)
    (A : MultiPass σ (Fin (n + 1)) ℝ)
    (hA : ∀ s : List (Fin (n + 1)), s.length ≤ 2 * n + 1 → s ≠ [] →
      |A.run p s - maxFreq s| < (maxFreq s : ℝ) / 3)
    (hspace : A.SpaceLE p (2 * n + 1) S) : n ≤ (2 * p - 1) * S := by
  classical
  obtain ⟨enc, henc⟩ := hspace
  let u : BitString n → List (Fin (n + 1)) := fun x =>
    [Fin.last n] ++ (BitString.positions x).map Fin.castSucc
  let v : BitString n → List (Fin (n + 1)) := fun y =>
    (BitString.positions y).map Fin.castSucc
  have hlen : ∀ x y : BitString n, (u x ++ v y).length ≤ 2 * n + 1 := fun x y => by
    simp only [u, v, List.length_append, List.length_singleton, List.length_map]
    have := BitString.length_positions_le x
    have := BitString.length_positions_le y
    omega
  let d : ℝ → Bool := fun Y => decide (Y < 4 / 3)
  let P := A.toMultiRoundProtocol hp (2 * n + 1) S enc u v d
  have hP : ∀ x y, P.run x y = disjointness x y := fun x y => by
    have hne : u x ++ v y ≠ [] := by simp [u]
    rw [A.run_toMultiRoundProtocol hp henc u v d (hlen x y)]
    refine (decide_lt_four_thirds_eq hne (hA _ (hlen x y) hne)).trans ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact nodup_last_cons_positions_append x y
  exact P.le_bitCost_of_run_eq_disjointness hp hP

/-- **Deterministic `p`-pass space lower bound for exact `F_∞`**: computing `maxFreq` in `p ≥ 1`
passes on streams of at most `2 n` items of `Fin n` with `S` bits of memory satisfies
`n ≤ (2 p - 1) S`. -/
theorem multiPass_det_maxFreq_exact_space_lower_bound {σ : Type*} {n p S : ℕ} (hp : 0 < p)
    (A : MultiPass σ (Fin n) ℕ)
    (hA : ∀ s : List (Fin n), s.length ≤ 2 * n → A.run p s = maxFreq s)
    (hspace : A.SpaceLE p (2 * n) S) : n ≤ (2 * p - 1) * S := by
  refine multiPass_det_nodup_space_lower_bound hp (A.mapItems id fun c => decide (c ≤ 1))
    (fun s hs => ?_) (hspace.mapItems id _)
  rw [MultiPass.run_mapItems, List.map_id, hA s hs]
  exact decide_eq_decide.2 maxFreq_le_one_iff

/-- **Randomized `p`-pass space lower bound for approximating `F_∞`**: approximating `maxFreq`
within `< 1 / 3` relative error with error `ε ≤ 1 / 2` in `p ≥ 1` passes on nonempty streams of at
most `2 n + 1` items of `Fin (n + 1)` with `S` bits of memory satisfies
`n ≤ 2 ^ 10 r ((2 p - 1) S + 1) + 2 ^ 12` whenever `(4 ε (1 - ε)) ^ r ≤ 1 / 64`. -/
theorem multiPass_rand_maxFreq_approx_space_lower_bound {σ : Type*} {n p S r : ℕ} {ε : ℝ}
    (hp : 0 < p) (hε : ε ≤ 1 / 2) (hr : (4 * ε * (1 - ε)) ^ r ≤ 1 / 64)
    (μ : MultiPass.Randomized σ (Fin (n + 1)) ℝ)
    (hμ : μ.Solves p ε (fun s Y => s ≠ [] → |Y - maxFreq s| < (maxFreq s : ℝ) / 3) (2 * n + 1))
    (hspace : μ.SpaceLE p (2 * n + 1) S) :
    n ≤ 2 ^ 10 * r * ((2 * p - 1) * S + 1) + 2 ^ 12 := by
  classical
  let u : BitString n → List (Fin (n + 1)) := fun x =>
    [Fin.last n] ++ (BitString.positions x).map Fin.castSucc
  let v : BitString n → List (Fin (n + 1)) := fun y =>
    (BitString.positions y).map Fin.castSucc
  have hlen : ∀ x y : BitString n, (u x ++ v y).length ≤ 2 * n + 1 := fun x y => by
    simp only [u, v, List.length_append, List.length_singleton, List.length_map]
    have := BitString.length_positions_le x
    have := BitString.length_positions_le y
    omega
  let d : ℝ → Bool := fun Y => decide (Y < 4 / 3)
  have hsol := μ.solves_toMultiRoundPublicCoin hp hspace u v hlen d disjointness (ε := ε)
    fun x y => by
      refine le_trans ?_ (hμ _ (hlen x y))
      unfold MultiPass.Randomized.errorProb
      refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
        (μ.toOuterMeasure.mono fun A hA => ?_)
      rw [Set.mem_ofPred_eq] at hA ⊢
      intro hok
      have hne : u x ++ v y ≠ [] := by simp [u]
      have hdec := decide_lt_four_thirds_eq hne (hok hne)
      have hdisj : decide (u x ++ v y).Nodup = disjointness x y := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        exact nodup_last_cons_positions_append x y
      exact hA (hdec.trans hdisj)
  exact MultiRoundProtocol.PublicCoin.le_of_solves_disjointness hp hε hr _ hsol

/-- Concrete randomized `p`-pass lower bound for approximating `F_∞` at error `1 / 3`:
`n ≤ 36864 ((2 p - 1) S + 1) + 2 ^ 12`. -/
theorem multiPass_rand_maxFreq_approx_one_third_space_lower_bound {σ : Type*} {n p S : ℕ}
    (hp : 0 < p) (μ : MultiPass.Randomized σ (Fin (n + 1)) ℝ)
    (hμ : μ.Solves p (1 / 3) (fun s Y => s ≠ [] → |Y - maxFreq s| < (maxFreq s : ℝ) / 3)
      (2 * n + 1))
    (hspace : μ.SpaceLE p (2 * n + 1) S) :
    n ≤ 36864 * ((2 * p - 1) * S + 1) + 2 ^ 12 :=
  multiPass_rand_maxFreq_approx_space_lower_bound (r := 36) hp (by norm_num) (by norm_num)
    μ hμ hspace

/-- **Deterministic `p`-pass space lower bound for exact `F_k` (`k ≠ 1`, including `F_0`)**:
computing `freqMoment k` in `p ≥ 1` passes on streams of at most `2 n` items of `Fin n × Fin 3`
with `S` bits of memory satisfies `n ≤ (2 p - 1) S`. -/
theorem multiPass_det_freqMoment_space_lower_bound {σ : Type*} {n p S k : ℕ} (hp : 0 < p)
    (hk : k ≠ 1) (A : MultiPass σ (Fin n × Fin 3) ℕ)
    (hA : ∀ s : List (Fin n × Fin 3), s.length ≤ 2 * n → A.run p s = freqMoment k s)
    (hspace : A.SpaceLE p (2 * n) S) : n ≤ (2 * p - 1) * S := by
  obtain ⟨enc, henc⟩ := hspace
  let u : BitString n → List (Fin n × Fin 3) := fun x =>
    graphStream fun i => if x i then (1 : Fin 3) else 0
  let v : BitString n → List (Fin n × Fin 3) := fun y =>
    graphStream fun i => if y i then (1 : Fin 3) else 2
  have hlen : ∀ x y : BitString n, (u x ++ v y).length ≤ 2 * n := fun x y => by
    simp only [u, v, List.length_append, length_graphStream]
    omega
  let P := A.toMultiRoundProtocol hp (2 * n) S enc u v (fun c => decide (c = 2 * n))
  have hP : ∀ x y, P.run x y = disjointness x y := fun x y => by
    rw [A.run_toMultiRoundProtocol hp henc u v _ (hlen x y), hA _ (hlen x y),
      disjointness_eq_decide_freqMoment_eq hk]
  exact P.le_bitCost_of_run_eq_disjointness hp hP

/-- **Deterministic `p`-pass space lower bound for exact `F_k` (`k ≠ 1`) over `Fin N`**:
`N / 3 ≤ (2 p - 1) S`. -/
theorem multiPass_det_freqMoment_fin_space_lower_bound {σ : Type*} {N p S k : ℕ} (hp : 0 < p)
    (hk : k ≠ 1) (A : MultiPass σ (Fin N) ℕ)
    (hA : ∀ s : List (Fin N), s.length ≤ 2 * (N / 3) → A.run p s = freqMoment k s)
    (hspace : A.SpaceLE p (2 * (N / 3)) S) : N / 3 ≤ (2 * p - 1) * S := by
  let e := tripleEmbedding N
  refine multiPass_det_freqMoment_space_lower_bound hp hk (A.mapItems e id) (fun s hs => ?_)
    (hspace.mapItems e id)
  rw [MultiPass.run_mapItems, id, ← freqMoment_map e.injective]
  exact hA _ (by rwa [List.length_map])

/-- **Deterministic `p`-pass space lower bound for exact distinct elements `F_0` over `Fin N`**:
`N / 3 ≤ (2 p - 1) S`. -/
theorem multiPass_det_distinctElements_space_lower_bound {σ : Type*} {N p S : ℕ} (hp : 0 < p)
    (A : MultiPass σ (Fin N) ℕ)
    (hA : ∀ s : List (Fin N), s.length ≤ 2 * (N / 3) → A.run p s = freqMoment 0 s)
    (hspace : A.SpaceLE p (2 * (N / 3)) S) : N / 3 ≤ (2 * p - 1) * S :=
  multiPass_det_freqMoment_fin_space_lower_bound hp zero_ne_one A hA hspace

/-- **Randomized `p`-pass space lower bound for exact `F_k` (`k ≠ 1`, including `F_0`)**:
computing `freqMoment k` with error `ε ≤ 1 / 2` in `p ≥ 1` passes on streams of at most `2 n` items
of `Fin n × Fin 3` with `S` bits of memory satisfies
`n ≤ 2 ^ 10 r ((2 p - 1) S + 1) + 2 ^ 12` whenever `(4 ε (1 - ε)) ^ r ≤ 1 / 64`. -/
theorem multiPass_rand_freqMoment_space_lower_bound {σ : Type*} {n p S r k : ℕ} {ε : ℝ}
    (hp : 0 < p) (hk : k ≠ 1) (hε : ε ≤ 1 / 2) (hr : (4 * ε * (1 - ε)) ^ r ≤ 1 / 64)
    (μ : MultiPass.Randomized σ (Fin n × Fin 3) ℕ)
    (hμ : μ.Solves p ε (fun s c => c = freqMoment k s) (2 * n))
    (hspace : μ.SpaceLE p (2 * n) S) :
    n ≤ 2 ^ 10 * r * ((2 * p - 1) * S + 1) + 2 ^ 12 := by
  let u : BitString n → List (Fin n × Fin 3) := fun x =>
    graphStream fun i => if x i then (1 : Fin 3) else 0
  let v : BitString n → List (Fin n × Fin 3) := fun y =>
    graphStream fun i => if y i then (1 : Fin 3) else 2
  have hlen : ∀ x y : BitString n, (u x ++ v y).length ≤ 2 * n := fun x y => by
    simp only [u, v, List.length_append, length_graphStream]
    omega
  have hsol := μ.solves_toMultiRoundPublicCoin hp hspace u v hlen (fun c => decide (c = 2 * n))
    disjointness (ε := ε) fun x y => by
      refine le_trans ?_ (hμ _ (hlen x y))
      unfold MultiPass.Randomized.errorProb
      refine ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
        (μ.toOuterMeasure.mono fun A hA => ?_)
      rw [Set.mem_ofPred_eq] at hA ⊢
      exact fun h => hA (by rw [h, disjointness_eq_decide_freqMoment_eq hk])
  exact MultiRoundProtocol.PublicCoin.le_of_solves_disjointness hp hε hr _ hsol

/-- **Randomized `p`-pass space lower bound for exact `F_k` (`k ≠ 1`) over `Fin N`**:
`N / 3 ≤ 2 ^ 10 r ((2 p - 1) S + 1) + 2 ^ 12`. -/
theorem multiPass_rand_freqMoment_fin_space_lower_bound {σ : Type*} {N p S r k : ℕ} {ε : ℝ}
    (hp : 0 < p) (hk : k ≠ 1) (hε : ε ≤ 1 / 2) (hr : (4 * ε * (1 - ε)) ^ r ≤ 1 / 64)
    (μ : MultiPass.Randomized σ (Fin N) ℕ)
    (hμ : μ.Solves p ε (fun s c => c = freqMoment k s) (2 * (N / 3)))
    (hspace : μ.SpaceLE p (2 * (N / 3)) S) :
    N / 3 ≤ 2 ^ 10 * r * ((2 * p - 1) * S + 1) + 2 ^ 12 := by
  let e := tripleEmbedding N
  refine multiPass_rand_freqMoment_space_lower_bound hp hk hε hr
    (μ.map fun A => A.mapItems e id) (fun s hs => ?_) (hspace.map_mapItems e id)
  refine (μ.errorProb_map_mapItems_le p e id s fun c hc => ?_).trans
    (hμ _ (by rwa [List.length_map]))
  rw [hc, freqMoment_map e.injective]
  rfl

/-- Concrete randomized `p`-pass space lower bound for exact distinct elements `F_0` over `Fin N`
at error `1 / 3`: `N / 3 ≤ 36864 ((2 p - 1) S + 1) + 2 ^ 12`. -/
theorem multiPass_rand_distinctElements_one_third_space_lower_bound {σ : Type*} {N p S : ℕ}
    (hp : 0 < p) (μ : MultiPass.Randomized σ (Fin N) ℕ)
    (hμ : μ.Solves p (1 / 3) (fun s c => c = freqMoment 0 s) (2 * (N / 3)))
    (hspace : μ.SpaceLE p (2 * (N / 3)) S) :
    N / 3 ≤ 36864 * ((2 * p - 1) * S + 1) + 2 ^ 12 :=
  multiPass_rand_freqMoment_fin_space_lower_bound (r := 36) hp zero_ne_one (by norm_num)
    (by norm_num) μ hμ hspace

/-! ### : Concrete streaming algorithms, tightness, and non-vacuity witnesses -/

/-- Exact one-pass streaming algorithm for distinct elements `F_0` over `Fin n` using an `n`-bit
state vector (`BitString n`). -/
def bitVectorDistinctAlg (n : ℕ) : Algorithm (BitString n) (Fin n) ℕ where
  init := fun _ => false
  update q a := Function.update q a true
  output := BitString.weight

private theorem stateFrom_bitVectorDistinctAlg (n : ℕ) (q : BitString n) (s : List (Fin n)) :
    (bitVectorDistinctAlg n).stateFrom q s = fun i => q i || decide (i ∈ s) := by
  induction s generalizing q with
  | nil =>
      funext i
      simp [Algorithm.stateFrom]
  | cons a s ih =>
      rw [Algorithm.stateFrom_cons, ih]
      funext i
      simp only [bitVectorDistinctAlg, List.mem_cons]
      by_cases hi : i = a
      · subst hi
        simp
      · simp [hi]

/-- `bitVectorDistinctAlg n` computes `F_0` exactly on every stream. -/
theorem run_bitVectorDistinctAlg (n : ℕ) (s : List (Fin n)) :
    (bitVectorDistinctAlg n).run s = freqMoment 0 s := by
  rw [Algorithm.run, Algorithm.state, stateFrom_bitVectorDistinctAlg]
  simp only [bitVectorDistinctAlg, Bool.false_or, freqMoment_zero, BitString.weight]
  congr 1
  ext i
  simp

/-- `bitVectorDistinctAlg n` uses exactly `n` bits of memory on streams of any length. -/
theorem spaceLE_bitVectorDistinctAlg (n m : ℕ) : (bitVectorDistinctAlg n).SpaceLE m n :=
  Algorithm.spaceLE_of_card_le (by rw [BitString.card])

/-- State of the multi-pass block-scanning distinct-elements algorithm: current pass index,
accumulated count from completed blocks, and `B`-bit bitmap for the active block. -/
@[ext] structure BlockScanState (B : ℕ) where
  /-- Index of the current pass (block being scanned). -/
  pass : ℕ
  /-- Number of distinct elements counted in all preceding blocks. -/
  acc : ℕ
  /-- Bitmap of items seen in the current block of width `B`. -/
  seen : BitString B
  deriving DecidableEq

/-- Exact `p`-pass block-scanning streaming algorithm for distinct elements `F_0` over `Fin n`
using block width `B` (achieving `B + ⌈log₂(p (n + 1))⌉` bits, matching `Ω(n / p)` when
`B = ⌈n / p⌉`). Each pass `k` tracks items in `[k B, (k + 1) B)` via a `B`-bit bitmap and adds
its weight to the accumulator. -/
def blockScanDistinctAlg (n B : ℕ) : MultiPass (BlockScanState B) (Fin n) ℕ where
  init := ⟨0, 0, fun _ => false⟩
  update q a :=
    if h : q.pass * B ≤ a.val ∧ a.val < (q.pass + 1) * B then
      ⟨q.pass, q.acc,
        Function.update q.seen ⟨a.val - q.pass * B, by
          have := Nat.add_one_mul q.pass B
          omega⟩ true⟩
    else
      q
  endPass q := ⟨q.pass + 1, q.acc + BitString.weight q.seen, fun _ => false⟩
  output q := q.acc

private theorem stateFrom_blockScanDistinctAlg (n B k acc : ℕ) (seen : BitString B)
    (s : List (Fin n)) :
    (blockScanDistinctAlg n B).stateFrom ⟨k, acc, seen⟩ s =
      ⟨k, acc, fun j : Fin B =>
        seen j || decide (∃ a ∈ s, a.val = k * B + j.val)⟩ := by
  induction s generalizing seen with
  | nil =>
      ext : 1
      · rfl
      · rfl
      · funext j
        simp [Algorithm.stateFrom]
  | cons a s ih =>
      rw [Algorithm.stateFrom_cons]
      have hmul := Nat.add_one_mul k B
      by_cases h : k * B ≤ a.val ∧ a.val < (k + 1) * B
      · have hupd : (blockScanDistinctAlg n B).update ⟨k, acc, seen⟩ a =
            ⟨k, acc, Function.update seen ⟨a.val - k * B, by omega⟩ true⟩ := dite_eq_left h
        rw [hupd, ih]
        ext : 1
        · rfl
        · rfl
        · funext j
          by_cases hj : j = ⟨a.val - k * B, by omega⟩
          · subst hj
            have hex : ∃ a' ∈ a :: s, a'.val = k * B + (a.val - k * B) :=
              ⟨a, List.mem_cons_self, by omega⟩
            simp only [Function.update_self, Bool.true_or, decide_eq_true hex, Bool.or_true]
          · have hne : a.val ≠ k * B + j.val := by
              intro heq
              apply hj
              ext
              dsimp only
              omega
            simp [Function.update_of_ne hj, hne]
      · have hupd : (blockScanDistinctAlg n B).update ⟨k, acc, seen⟩ a = ⟨k, acc, seen⟩ :=
          dite_eq_right h
        rw [hupd, ih]
        ext : 1
        · rfl
        · rfl
        · funext j
          have hne : a.val ≠ k * B + j.val := by
            intro heq
            apply h
            have := j.isLt
            omega
          simp [hne]

private theorem passes_blockScanDistinctAlg (n B : ℕ) (s : List (Fin n)) (k : ℕ) :
    (blockScanDistinctAlg n B).passes s k =
      ⟨k, #{a ∈ s.toFinset | a.val < k * B}, fun _ => false⟩ := by
  induction k with
  | zero =>
      simp [MultiPass.passes, blockScanDistinctAlg]
  | succ k ih =>
      rw [MultiPass.passes_succ, ih]
      simp only [MultiPass.pass, stateFrom_blockScanDistinctAlg]
      dsimp only [blockScanDistinctAlg]
      have hmul := Nat.add_one_mul k B
      have hweight :
          BitString.weight (fun j : Fin B =>
              false || decide (∃ a ∈ s, a.val = k * B + j.val)) =
            #{a ∈ s.toFinset | k * B ≤ a.val ∧ a.val < (k + 1) * B} := by
        symm
        simp only [Bool.false_or, BitString.weight, decide_eq_true_eq]
        refine Finset.card_bij
          (fun a ha =>
            (⟨a.val - k * B, by
              have h := (Finset.mem_filter.mp ha).2
              omega⟩ : Fin B))
          ?_ ?_ ?_
        · intro a ha
          obtain ⟨has, hlo, hhi⟩ := Finset.mem_filter.mp ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, List.mem_toFinset.mp has, by omega⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          have h1 := (Finset.mem_filter.mp ha₁).2
          have h2 := (Finset.mem_filter.mp ha₂).2
          have hval : a₁.val - k * B = a₂.val - k * B := congrArg Fin.val heq
          ext
          omega
        · intro j hj
          obtain ⟨a, has, hav⟩ := (Finset.mem_filter.mp hj).2
          refine ⟨a, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr has, ?_, ?_⟩, ?_⟩
          · omega
          · have := j.isLt
            omega
          · ext
            dsimp
            omega
      have hunion :
          #{a ∈ s.toFinset | a.val < k * B} +
              #{a ∈ s.toFinset | k * B ≤ a.val ∧ a.val < (k + 1) * B} =
            #{a ∈ s.toFinset | a.val < (k + 1) * B} := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext a
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, _, h3⟩)
            · exact ⟨h1, lt_of_lt_of_le h2 (Nat.mul_le_mul_right B (Nat.le_succ k))⟩
            · exact ⟨h1, h3⟩
          · rintro ⟨h1, h2⟩
            by_cases hlt : a.val < k * B
            · exact Or.inl ⟨h1, hlt⟩
            · exact Or.inr ⟨h1, Nat.le_of_not_lt hlt, h2⟩
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          have h1 := (Finset.mem_filter.mp ha1).2
          have h2 := (Finset.mem_filter.mp ha2).2.1
          omega
      ext : 1
      · rfl
      · dsimp
        rw [hweight, hunion]
      · rfl

/-- When `n ≤ p * B`, `blockScanDistinctAlg n B` computes `F_0` exactly in `p` passes. -/
theorem run_blockScanDistinctAlg {n p B : ℕ} (hcov : n ≤ p * B) (s : List (Fin n)) :
    (blockScanDistinctAlg n B).run p s = freqMoment 0 s := by
  rw [MultiPass.run, passes_blockScanDistinctAlg, freqMoment_zero]
  dsimp [blockScanDistinctAlg]
  congr 1
  ext a
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro _
  exact lt_of_lt_of_le a.isLt hcov

/-- `blockScanDistinctAlg n B` uses at most `B + ⌈log₂(p (n + 1))⌉` bits of memory over `p` passes
on streams of any length, matching the `Ω(n / p)` lower bound when `B = ⌈n / p⌉`. -/
theorem spaceLE_blockScanDistinctAlg (n p B m : ℕ) :
    (blockScanDistinctAlg n B).SpaceLE p m (B + Nat.clog 2 (p * (n + 1))) := by
  let T : Finset (BlockScanState B) :=
    ((Finset.range p ×ˢ Finset.range (n + 1)) ×ˢ (Finset.univ : Finset (BitString B))).image
      fun ((k, acc), seen) => ⟨k, acc, seen⟩
  refine MultiPass.spaceLE_of_subset_finset _ (T := T) ?_ ?_
  · rintro _ ⟨s, _, k, hk, t, _, rfl⟩
    rw [passes_blockScanDistinctAlg, stateFrom_blockScanDistinctAlg, Finset.mem_coe]
    refine Finset.mem_image.mpr ⟨((k, #{a ∈ s.toFinset | a.val < k * B}), _), ?_, rfl⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, ?_⟩,
      Finset.mem_univ _⟩
    rw [Finset.mem_range]
    have hle : #{a ∈ s.toFinset | a.val < k * B} ≤ n :=
      ((Finset.card_filter_le _ _).trans (Finset.card_le_univ _)).trans_eq (by simp)
    exact Nat.lt_succ_of_le hle
  · calc #T ≤ #((Finset.range p ×ˢ Finset.range (n + 1)) ×ˢ (Finset.univ : Finset (BitString B))) :=
          Finset.card_image_le
      _ = p * (n + 1) * 2 ^ B := by
          simp only [Finset.card_product, Finset.card_range, Finset.card_univ, BitString.card]
      _ ≤ 2 ^ Nat.clog 2 (p * (n + 1)) * 2 ^ B :=
          Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two _)
      _ = 2 ^ (B + Nat.clog 2 (p * (n + 1))) := by
          rw [pow_add, mul_comm]

/-- Exact one-pass streaming algorithm computing `F_∞` (`maxFreq`) by tracking all item counts. -/
def exactMaxFreqAlg (n : ℕ) : Algorithm (Fin n → ℕ) (Fin n) ℕ where
  init := fun _ => 0
  update q a := Function.update q a (q a + 1)
  output q := Finset.univ.sup q

private theorem stateFrom_exactMaxFreqAlg (n : ℕ) (q : Fin n → ℕ) (s : List (Fin n)) :
    (exactMaxFreqAlg n).stateFrom q s = fun a => q a + s.count a := by
  induction s generalizing q with
  | nil => rfl
  | cons x s ih =>
      rw [Algorithm.stateFrom_cons, ih]
      funext a
      simp only [exactMaxFreqAlg, List.count_cons, beq_iff_eq]
      by_cases h : a = x
      · subst h
        simp only [Function.update_self, ↓reduceIte]
        omega
      · simp only [Function.update_of_ne h, Ne.symm h, ↓reduceIte]
        omega

/-- `exactMaxFreqAlg n` computes `maxFreq` exactly on every stream. -/
theorem run_exactMaxFreqAlg (n : ℕ) (s : List (Fin n)) :
    (exactMaxFreqAlg n).run s = maxFreq s := by
  rw [Algorithm.run, Algorithm.state, stateFrom_exactMaxFreqAlg]
  simp only [exactMaxFreqAlg, zero_add, maxFreq]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun a _ => ?_
    by_cases ha : a ∈ s
    · exact Finset.le_sup (f := s.count) (List.mem_toFinset.mpr ha)
    · rw [List.count_eq_zero.mpr ha]
      exact Nat.zero_le _
  · refine Finset.sup_le fun a _ => Finset.le_sup (f := s.count) (Finset.mem_univ a)

/-- `exactMaxFreqAlg n` uses at most `b` bits on streams of length at most `m` whenever
`(m + 1) ^ n ≤ 2 ^ b`. -/
theorem spaceLE_exactMaxFreqAlg (n m b : ℕ) (h : (m + 1) ^ n ≤ 2 ^ b) :
    (exactMaxFreqAlg n).SpaceLE m b := by
  refine Algorithm.spaceLE_of_subset_finset (T := Fintype.piFinset fun _ => range (m + 1)) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    rw [Algorithm.state, stateFrom_exactMaxFreqAlg, mem_coe, Fintype.mem_piFinset]
    intro a
    have := List.count_le_length (a := a) (l := s)
    simp only [exactMaxFreqAlg, zero_add, mem_range]
    omega
  · simpa only [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin] using h

/-! #### Non-vacuity instantiations of the streaming lower bounds -/

/-- Non-vacuity check: `bitVectorDistinctAlg` satisfies all hypotheses of the one-pass
deterministic and randomized `F_0` lower bounds. -/
theorem nonvacuity_onePass_distinctElements (N : ℕ) :
    N / 2 ≤ N ∧ N / 2 ≤ 15 * N :=
  ⟨onePass_det_distinctElements_fin_space_lower_bound (bitVectorDistinctAlg N)
      (fun s _ => run_bitVectorDistinctAlg N s) (spaceLE_bitVectorDistinctAlg N _),
    onePass_rand_distinctElements_fin_one_third_space_lower_bound
      (PMF.pure (bitVectorDistinctAlg N))
      ((Randomized.solves_pure _ fun s _ => run_bitVectorDistinctAlg N s).mono (by norm_num)
        le_rfl)
      (Randomized.spaceLE_pure (spaceLE_bitVectorDistinctAlg N _))⟩

/-- Non-vacuity check: `blockScanDistinctAlg` satisfies all hypotheses of the `p`-pass
deterministic and randomized `F_0` lower bounds. -/
theorem nonvacuity_multiPass_distinctElements {N p B : ℕ} (hp : 0 < p) (hcov : N ≤ p * B) :
    N / 3 ≤ (2 * p - 1) * (B + Nat.clog 2 (p * (N + 1))) ∧
      N / 3 ≤ 36864 * ((2 * p - 1) * (B + Nat.clog 2 (p * (N + 1))) + 1) + 2 ^ 12 :=
  ⟨multiPass_det_distinctElements_space_lower_bound hp (blockScanDistinctAlg N B)
      (fun s _ => run_blockScanDistinctAlg hcov s) (spaceLE_blockScanDistinctAlg N p B _),
    multiPass_rand_distinctElements_one_third_space_lower_bound hp
      (PMF.pure (blockScanDistinctAlg N B))
      ((MultiPass.Randomized.solves_pure _ fun s _ => run_blockScanDistinctAlg hcov s).mono
        (by norm_num) le_rfl)
      (MultiPass.Randomized.spaceLE_pure (spaceLE_blockScanDistinctAlg N p B _))⟩

/-- Non-vacuity check: `exactMaxFreqAlg` satisfies all hypotheses of the one-pass and multi-pass
`F_∞` lower bounds (deterministic and randomized). -/
theorem nonvacuity_maxFreq (n : ℕ) :
    n ≤ n * n ∧ n ≤ 15 * (n * n) ∧ n ≤ (2 * 1 - 1) * ((2 * n + 1) * n) := by
  have hpow₁ : (n + 1) ^ n ≤ 2 ^ (n * n) :=
    calc (n + 1) ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  have hpow₂ : (2 * n + 1) ^ n ≤ 2 ^ ((2 * n + 1) * n) :=
    calc (2 * n + 1) ^ n ≤ (2 ^ (2 * n + 1)) ^ n :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((2 * n + 1) * n) := by rw [← pow_mul]
  let A_real : Algorithm (Fin n → ℕ) (Fin n) ℝ :=
    (exactMaxFreqAlg n).reduce [] id fun c => (c : ℝ)
  have hA_run : ∀ s : List (Fin n), A_real.run s = (maxFreq s : ℝ) := fun s => by
    simp only [A_real, Algorithm.run_reduce, List.nil_append, List.map_id, run_exactMaxFreqAlg]
  have hA_approx : ∀ s : List (Fin n), s.length ≤ n + 1 → s ≠ [] →
      |A_real.run s - maxFreq s| < (maxFreq s : ℝ) / 3 := fun s _ hne => by
    rw [hA_run s, sub_self, abs_zero]
    have hpos : (0 : ℝ) < maxFreq s := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_maxFreq hne)
    linarith
  have hA_sp : A_real.SpaceLE n (n * n) :=
    Algorithm.SpaceLE.reduce [] (by simpa using spaceLE_exactMaxFreqAlg n n (n * n) hpow₁) id _
  have hdet₁ : n ≤ n * n := onePass_det_maxFreq_approx_space_lower_bound A_real hA_approx hA_sp
  have hrand₁ : n ≤ 15 * (n * n) :=
    onePass_rand_maxFreq_approx_one_third_space_lower_bound (PMF.pure A_real)
      ((Randomized.solves_pure A_real fun s hs hne => hA_approx s hs hne).mono (by norm_num) le_rfl)
      (Randomized.spaceLE_pure hA_sp)
  have hmp : n ≤ (2 * 1 - 1) * ((2 * n + 1) * n) :=
    multiPass_det_maxFreq_exact_space_lower_bound one_pos (exactMaxFreqAlg n).toMultiPass
      (fun s _ => by rw [Algorithm.run_toMultiPass, run_exactMaxFreqAlg])
      ((exactMaxFreqAlg n).spaceLE_toMultiPass_iff.mpr (spaceLE_exactMaxFreqAlg n (2 * n) _ hpow₂))
  exact ⟨hdet₁, hrand₁, hmp⟩

end Cslib.Streaming
