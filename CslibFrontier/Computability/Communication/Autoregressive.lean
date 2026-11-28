/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multi-Party Autoregressive Communication Protocols

This module formalizes the multi-party forgetful autoregressive communication model, where `N`
players ordered `0 < 1 < ... < N - 1` interact over `L` epochs subject to one-way causal
visibility: during each epoch, player `i` may query every player `j > i` and receive a message of
at most `2 * B * tokenCount i` bits computed from player `i`'s and player `j`'s states after the
previous epoch, while player `j` retains no memory of messages received from players `i < j`.

## Main definitions

* `AutoregressiveProtocol`: `N`-party, `L`-epoch, `B`-bit-per-token autoregressive communication
  protocol.
* `AutoregressiveProtocol.state`, `AutoregressiveProtocol.transcript`,
  `AutoregressiveProtocol.eval`, `AutoregressiveProtocol.Solves`: protocol execution semantics.
* `AutoregressiveProtocol.padBits`: monotone embedding into a larger bit budget `B₁ ≤ B₂`.
* `AutoregressiveProtocol.comap`: pulling back a protocol along per-player input maps.
* `SeqCompParams`, `SeqCompParams.partialComp`, `SeqCompParams.seqComp`: iterated pointer-chasing
  / sequential function composition problem on `L + 2` parties.
* `IsIndistinguishableDecomp`: product-set indistinguishable decomposition `(R, Z)` at level `ℓ`.

## Main results

* `AutoregressiveProtocol.state_eq_of_eq_ge`,
  `AutoregressiveProtocol.transcript_eq_of_eq_ge`: forgetfulness / suffix locality.
* `AutoregressiveProtocol.state_eq_of_transcript_eq`: indistinguishability propagation across
  cuts.
* `AutoregressiveProtocol.solves_padBits`: bit-budget monotonicity for solving a function.
* `exists_fiber_card_ge`: finite-codomain pigeonhole fiber averaging.
* `not_solves_seqComp_one`: unconditional 1-epoch autoregressive communication lower bound for
  single-step function composition when `2 ^ (2 * B) < P.m ^ P.m`.
* `not_solves_of_indistinguishableDecomp`: general entropy-vs-cover barrier showing that an
  indistinguishable decomposition at level `L` with `Δ < 2 ^ (nStep_{L-1} * |I|)` rules out
  solving `L`-step sequential function composition.
-/

public section

namespace CslibFrontier.Computability.Communication.Autoregressive

/-! ## Autoregressive Communication Model -/

/-- State type of player `i` after `t` epochs of an `N`-party, `B`-bit-per-token autoregressive
communication protocol. -/
@[expose] def StateType (N B : ℕ) (tokenCount : Fin N → ℕ) (Input : Fin N → Type*) :
    ℕ → Fin N → Type _
  | 0, i => Input i
  | t + 1, i => StateType N B tokenCount Input t i ×
      ((j : {j : Fin N // i < j}) → (Fin (2 * B * tokenCount i) → Bool))

/-- An `N`-party, `L`-epoch, `B`-bit-per-token deterministic autoregressive communication protocol.
Players are ordered `0 < 1 < ... < N - 1`; in epoch `ℓ`, player `j > i` sends player `i` a
`2 * B * tokenCount i`-bit message depending on both players' states after epoch `ℓ`, without
retaining memory of queries from players `i < j`. Player `0` outputs after epoch `L`. -/
structure AutoregressiveProtocol (N L B : ℕ) (tokenCount : Fin N → ℕ)
    (Input : Fin N → Type*) (Out : Type*) where
  /-- Message sent by player `j` to player `i < j` during epoch `ℓ`. -/
  msg : (ℓ : Fin L) → (i j : Fin N) → (i < j) →
    StateType N B tokenCount Input ℓ.val i →
    StateType N B tokenCount Input ℓ.val j →
    (Fin (2 * B * tokenCount i) → Bool)
  /-- Output function applied by player `0` to its state after epoch `L`. -/
  output : (hN : 0 < N) → StateType N B tokenCount Input L ⟨0, hN⟩ → Out

/-- Information state of player `i` after `t` epochs (`t ≤ L`) on full input `x`. -/
def AutoregressiveProtocol.state {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (x : (i : Fin N) → Input i) :
    (t : ℕ) → (t ≤ L) → (i : Fin N) → StateType N B tokenCount Input t i
  | 0, _, i => x i
  | t + 1, ht, i =>
    (P.state x t (Nat.le_of_succ_le ht) i,
      fun ⟨j, hij⟩ ↦ P.msg ⟨t, ht⟩ i j hij
        (P.state x t (Nat.le_of_succ_le ht) i)
        (P.state x t (Nat.le_of_succ_le ht) j))

/-- Transcript sent from player `j` to player `i < j` in epoch `ℓ`. -/
def AutoregressiveProtocol.transcript {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (x : (i : Fin N) → Input i) (ℓ : Fin L) (i j : Fin N) (hij : i < j) :
    Fin (2 * B * tokenCount i) → Bool :=
  P.msg ℓ i j hij (P.state x ℓ.val (le_of_lt ℓ.isLt) i)
    (P.state x ℓ.val (le_of_lt ℓ.isLt) j)

/-- Output of protocol `P` (computed by player `0` after epoch `L`) on input `x`. -/
def AutoregressiveProtocol.eval {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*} [NeZero N]
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (x : (i : Fin N) → Input i) : Out :=
  P.output (Nat.pos_of_ne_zero (NeZero.ne N))
    (P.state x L le_rfl ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)

/-- A protocol `P` solves a multi-party function `f` if `P.eval x = f x` on all inputs `x`. -/
def AutoregressiveProtocol.Solves {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*} [NeZero N]
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (f : ((i : Fin N) → Input i) → Out) : Prop :=
  ∀ x, P.eval x = f x

/-- Initial state at epoch `0` is the player's own input. -/
@[simp]
theorem AutoregressiveProtocol.state_zero {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (x : (i : Fin N) → Input i) (i : Fin N) :
    P.state x 0 (Nat.zero_le L) i = x i := by rfl

/-- State update equation from epoch `t` to `t + 1`. -/
theorem AutoregressiveProtocol.state_succ {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (x : (i : Fin N) → Input i) (t : ℕ) (ht : t + 1 ≤ L) (i : Fin N) :
    P.state x (t + 1) ht i =
      (P.state x t (Nat.le_of_succ_le ht) i,
        fun ⟨j, hij⟩ ↦ P.transcript x ⟨t, ht⟩ i j hij) := by rfl

/-- Transcript definition equation. -/
theorem AutoregressiveProtocol.transcript_eq {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (x : (i : Fin N) → Input i) (ℓ : Fin L) (i j : Fin N) (hij : i < j) :
    P.transcript x ℓ i j hij =
      P.msg ℓ i j hij (P.state x ℓ.val (le_of_lt ℓ.isLt) i)
        (P.state x ℓ.val (le_of_lt ℓ.isLt) j) := by rfl

/-- Protocol output equation. -/
theorem AutoregressiveProtocol.eval_eq {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*} [NeZero N]
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (x : (i : Fin N) → Input i) :
    P.eval x = P.output (Nat.pos_of_ne_zero (NeZero.ne N))
      (P.state x L le_rfl ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩) := by rfl

/-- Unfolding `AutoregressiveProtocol.Solves`. -/
theorem AutoregressiveProtocol.solves_iff {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*} [NeZero N]
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (f : ((i : Fin N) → Input i) → Out) :
    P.Solves f ↔ ∀ x, P.eval x = f x := by rfl

/-- **Forgetfulness / Suffix Locality**: player `i`'s state at any epoch `t` depends only on the
inputs of players `k ≥ i`. -/
theorem AutoregressiveProtocol.state_eq_of_eq_ge {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    {x y : (i : Fin N) → Input i} (t : ℕ) (ht : t ≤ L) :
    ∀ i : Fin N, (∀ k : Fin N, i ≤ k → x k = y k) → P.state x t ht i = P.state y t ht i := by
  induction t with
  | zero => intro i h; exact h i le_rfl
  | succ t ih =>
    intro i h
    rw [P.state_succ, P.state_succ]
    refine Prod.ext (ih (Nat.le_of_succ_le ht) i h) ?_
    funext ⟨j, hij⟩
    dsimp only
    rw [P.transcript_eq, P.transcript_eq,
      ih (Nat.le_of_succ_le ht) i h,
      ih (Nat.le_of_succ_le ht) j (fun k hjk ↦ h k (le_trans (le_of_lt hij) hjk))]

/-- **Transcript Suffix Locality**: the transcript from `j` to `i < j` at any epoch depends only on
the inputs of players `k ≥ i`. -/
theorem AutoregressiveProtocol.transcript_eq_of_eq_ge {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    {x y : (i : Fin N) → Input i} (ℓ : Fin L) (i j : Fin N) (hij : i < j)
    (h : ∀ k : Fin N, i ≤ k → x k = y k) :
    P.transcript x ℓ i j hij = P.transcript y ℓ i j hij := by
  rw [P.transcript_eq, P.transcript_eq,
    P.state_eq_of_eq_ge ℓ.val (le_of_lt ℓ.isLt) i h,
    P.state_eq_of_eq_ge ℓ.val (le_of_lt ℓ.isLt) j (fun k hjk ↦ h k (le_trans (le_of_lt hij) hjk))]

/-- **Indistinguishability Propagation**: if two inputs agree on all players `r` with `i ≤ r < c`
and produce identical transcripts from players `j ≥ c` to players `r` (`i ≤ r < c`) during epochs
`< t`, then every player `r` with `i ≤ r < c` has identical state after epoch `t`. -/
theorem AutoregressiveProtocol.state_eq_of_transcript_eq {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    {x y : (i : Fin N) → Input i} (c : ℕ) (t : ℕ) (ht : t ≤ L) (i : Fin N)
    (hin : ∀ r : Fin N, i ≤ r → r.val < c → x r = y r)
    (htr : ∀ (ℓ : Fin L), ℓ.val < t → ∀ (r j : Fin N) (hrj : r < j),
      i ≤ r → r.val < c → c ≤ j.val → P.transcript x ℓ r j hrj = P.transcript y ℓ r j hrj) :
    ∀ r : Fin N, i ≤ r → r.val < c → P.state x t ht r = P.state y t ht r := by
  induction t with
  | zero => intro r hir hrc; exact hin r hir hrc
  | succ t ih =>
    intro r hir hrc
    have hprev : ∀ u : Fin N, i ≤ u → u.val < c →
        P.state x t (Nat.le_of_succ_le ht) u = P.state y t (Nat.le_of_succ_le ht) u :=
      ih (Nat.le_of_succ_le ht) fun ℓ hℓ ↦ htr ℓ (Nat.lt_succ_of_lt hℓ)
    rw [P.state_succ, P.state_succ]
    refine Prod.ext (hprev r hir hrc) ?_
    funext ⟨j, hrj⟩
    dsimp only
    by_cases hjc : j.val < c
    · rw [P.transcript_eq, P.transcript_eq,
        hprev r hir hrc, hprev j (le_trans hir (le_of_lt hrj)) hjc]
    · exact htr ⟨t, ht⟩ (Nat.lt_succ_self t) r j hrj hir hrc (Nat.le_of_not_lt hjc)

/-! ## Monotone Bit-Budget Padding & Input Pullback -/

/-- Drop padding bits from a `B₂`-bit state to obtain a `B₁`-bit state (`B₁ ≤ B₂`). -/
def StateType.restrictBits {N B₁ B₂ : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} (hB : B₁ ≤ B₂) :
    (t : ℕ) → (i : Fin N) →
      StateType N B₂ tokenCount Input t i → StateType N B₁ tokenCount Input t i
  | 0, _, s => s
  | t + 1, i, (s, msgs) =>
    (StateType.restrictBits hB t i s, fun j bit ↦
      msgs j ⟨bit.val, lt_of_lt_of_le bit.isLt
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hB))⟩)

/-- Pad a `B₁`-bit autoregressive protocol with zero bits to a `B₂`-bit protocol (`B₁ ≤ B₂`). -/
def AutoregressiveProtocol.padBits {N L B₁ B₂ : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B₁ tokenCount Input Out) (hB : B₁ ≤ B₂) :
    AutoregressiveProtocol N L B₂ tokenCount Input Out where
  msg ℓ i j hij si sj bit :=
    if hbit : bit.val < 2 * B₁ * tokenCount i then
      P.msg ℓ i j hij (StateType.restrictBits hB ℓ.val i si)
        (StateType.restrictBits hB ℓ.val j sj) ⟨bit.val, hbit⟩
    else false
  output hN s := P.output hN (StateType.restrictBits hB L ⟨0, hN⟩ s)

/-- Restricting the padded protocol's state recovers the original protocol's state. -/
theorem AutoregressiveProtocol.restrictBits_state_padBits {N L B₁ B₂ : ℕ}
    {tokenCount : Fin N → ℕ} {Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B₁ tokenCount Input Out) (hB : B₁ ≤ B₂)
    (x : (i : Fin N) → Input i) (t : ℕ) (ht : t ≤ L) (i : Fin N) :
    StateType.restrictBits hB t i ((P.padBits hB).state x t ht i) = P.state x t ht i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [AutoregressiveProtocol.state_succ, AutoregressiveProtocol.state_succ]
    dsimp only [StateType.restrictBits]
    refine Prod.ext (ih (Nat.le_of_succ_le ht) i) ?_
    funext ⟨j, hij⟩ bit
    dsimp only
    rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
    change (if hbit : bit.val < 2 * B₁ * tokenCount i then
      P.msg ⟨t, ht⟩ i j hij (StateType.restrictBits hB t i ((P.padBits hB).state x t _ i))
        (StateType.restrictBits hB t j ((P.padBits hB).state x t _ j)) ⟨bit.val, hbit⟩
      else false) = _
    simp only [bit.isLt, ↓reduceDIte]
    rw [ih (Nat.le_of_succ_le ht) i, ih (Nat.le_of_succ_le ht) j]

/-- Padding a protocol preserves its output on every input. -/
theorem AutoregressiveProtocol.eval_padBits {N L B₁ B₂ : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*} [NeZero N]
    (P : AutoregressiveProtocol N L B₁ tokenCount Input Out) (hB : B₁ ≤ B₂)
    (x : (i : Fin N) → Input i) :
    (P.padBits hB).eval x = P.eval x := by
  rw [AutoregressiveProtocol.eval_eq, AutoregressiveProtocol.eval_eq]
  exact congrArg (P.output (Nat.pos_of_ne_zero (NeZero.ne N)))
    (P.restrictBits_state_padBits hB x L le_rfl ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)

/-- If a `B₁`-bit protocol solves `f`, then its `B₂`-bit padding also solves `f`. -/
theorem AutoregressiveProtocol.solves_padBits {N L B₁ B₂ : ℕ} {tokenCount : Fin N → ℕ}
    {Input : Fin N → Type*} {Out : Type*} [NeZero N]
    (P : AutoregressiveProtocol N L B₁ tokenCount Input Out) (hB : B₁ ≤ B₂)
    {f : ((i : Fin N) → Input i) → Out} (h : P.Solves f) :
    (P.padBits hB).Solves f :=
  fun x ↦ (P.eval_padBits hB x).trans (h x)

/-- Push a state along per-player input maps `g : ∀ i, Input' i → Input i`. -/
def StateType.mapInput {N B : ℕ} {tokenCount : Fin N → ℕ}
    {Input' Input : Fin N → Type*} (g : (i : Fin N) → Input' i → Input i) :
    (t : ℕ) → (i : Fin N) →
      StateType N B tokenCount Input' t i → StateType N B tokenCount Input t i
  | 0, i, s => g i s
  | t + 1, i, (s, msgs) => (StateType.mapInput g t i s, msgs)

/-- Pull back an autoregressive protocol along per-player input maps `g`. -/
def AutoregressiveProtocol.comap {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input' Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (g : (i : Fin N) → Input' i → Input i) :
    AutoregressiveProtocol N L B tokenCount Input' Out where
  msg ℓ i j hij si sj := P.msg ℓ i j hij
    (StateType.mapInput g ℓ.val i si) (StateType.mapInput g ℓ.val j sj)
  output hN s := P.output hN (StateType.mapInput g L ⟨0, hN⟩ s)

/-- Pushing forward the state of `P.comap g` recovers the state of `P` on `fun i ↦ g i (x i)`. -/
theorem AutoregressiveProtocol.mapInput_state_comap {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input' Input : Fin N → Type*} {Out : Type*}
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (g : (i : Fin N) → Input' i → Input i) (x : (i : Fin N) → Input' i)
    (t : ℕ) (ht : t ≤ L) (i : Fin N) :
    StateType.mapInput g t i ((P.comap g).state x t ht i) =
      P.state (fun k ↦ g k (x k)) t ht i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [AutoregressiveProtocol.state_succ, AutoregressiveProtocol.state_succ]
    dsimp only [StateType.mapInput]
    refine Prod.ext (ih (Nat.le_of_succ_le ht) i) ?_
    funext ⟨j, hij⟩
    dsimp only
    rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
    change P.msg ⟨t, ht⟩ i j hij
      (StateType.mapInput g t i ((P.comap g).state x t _ i))
      (StateType.mapInput g t j ((P.comap g).state x t _ j)) = _
    rw [ih (Nat.le_of_succ_le ht) i, ih (Nat.le_of_succ_le ht) j]

/-- Pulling back a protocol along `g` evaluates `P` on `fun i ↦ g i (x i)`. -/
theorem AutoregressiveProtocol.eval_comap {N L B : ℕ} {tokenCount : Fin N → ℕ}
    {Input' Input : Fin N → Type*} {Out : Type*} [NeZero N]
    (P : AutoregressiveProtocol N L B tokenCount Input Out)
    (g : (i : Fin N) → Input' i → Input i) (x : (i : Fin N) → Input' i) :
    (P.comap g).eval x = P.eval (fun k ↦ g k (x k)) := by
  rw [AutoregressiveProtocol.eval_eq, AutoregressiveProtocol.eval_eq]
  exact congrArg (P.output (Nat.pos_of_ne_zero (NeZero.ne N)))
    (P.mapInput_state_comap g x L le_rfl ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩)

/-! ## General Pigeonhole Fiber Averaging -/

/-- Pigeonhole averaging: for any map `f : α → β` into a nonempty finite type `β`, some fiber
`{a ∈ S | f a = b}` satisfies `S.card ≤ fiber.card * Fintype.card β`. -/
theorem exists_fiber_card_ge {α β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset α) (f : α → β) (hβ : 0 < Fintype.card β) :
    ∃ b : β, S.card ≤ (S.filter fun a ↦ f a = b).card * Fintype.card β := by
  classical
  have hne : (Finset.univ : Finset β).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hβ)
  have hsum : ∑ b : β, (S.filter fun a ↦ f a = b).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext a; simp
    · intro b₁ _ b₂ _ hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro a ha₁ ha₂
      exact hne' ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  by_contra hno
  push Not at hno
  have hlt : ∑ b : β, (S.filter fun a ↦ f a = b).card * Fintype.card β <
      ∑ _b : β, S.card := Finset.sum_lt_sum_of_nonempty hne fun b _ ↦ hno b
  rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hlt
  exact lt_irrefl _ hlt

/-! ## Sequential Function Composition & Indistinguishable Decompositions -/

/-- Parameter tuple for `L`-step sequential function composition: initial domain size `m > 0` and
step multipliers `nStep r > 0` (`r : Fin (L - 1)`). -/
@[ext]
structure SeqCompParams (L : ℕ) where
  /-- Initial domain size `m`. -/
  m : ℕ
  /-- Step multipliers `n_1, ..., n_{L-1}`. -/
  nStep : Fin (L - 1) → ℕ
  /-- Positivity of `m`. -/
  hm : 0 < m
  /-- Positivity of each step multiplier. -/
  hnStep : ∀ r : Fin (L - 1), 0 < nStep r

/-- Cumulative domain sizes `N_0 = m`, `N_{k+1} = N_k * nStep k`. -/
@[expose] def SeqCompParams.N {L : ℕ} (P : SeqCompParams L) : ℕ → ℕ
  | 0 => P.m
  | k + 1 => if h : k < L - 1 then P.N k * P.nStep ⟨k, h⟩ else P.N k

/-- Positivity of cumulative domain sizes `P.N k`. -/
theorem SeqCompParams.N_pos {L : ℕ} (P : SeqCompParams L) : ∀ k : ℕ, 0 < P.N k
  | 0 => P.hm
  | k + 1 => by
    unfold SeqCompParams.N
    split_ifs with h
    · exact Nat.mul_pos (P.N_pos k) (P.hnStep ⟨k, h⟩)
    · exact P.N_pos k

/-- Product-indexing equivalence `Fin (P.N k) × Fin (P.nStep ⟨k, hk⟩) ≃ Fin (P.N (k + 1))`. -/
def SeqCompParams.pairIdx {L : ℕ} (P : SeqCompParams L) (k : ℕ) (hk : k < L - 1) :
    Fin (P.N k) × Fin (P.nStep ⟨k, hk⟩) ≃ Fin (P.N (k + 1)) :=
  finProdFinEquiv.trans (finCongr (by simp [SeqCompParams.N, hk]))

/-- Query space `∏ r : Fin (L - 1), Fin (P.nStep r)` held by player `0`. -/
abbrev SeqCompParams.Query {L : ℕ} (P : SeqCompParams L) : Type :=
  (r : Fin (L - 1)) → Fin (P.nStep r)

/-- Token count of each of the `L + 2` players: player `0` (query) and player `1` (starting value)
each have `1` token, while player `k + 2` (`0 ≤ k < L`) holds `N_k` tokens. -/
@[expose] def SeqCompParams.tokenCount {L : ℕ} (P : SeqCompParams L) (i : Fin (L + 2)) : ℕ :=
  match i.val with
  | 0 => 1
  | 1 => 1
  | k + 2 => P.N k

/-- Input domain of player `i : Fin (L + 2)` in `L`-step sequential function composition. -/
@[expose] def SeqCompParams.PlayerInput {L : ℕ} (P : SeqCompParams L) (i : Fin (L + 2)) : Type :=
  match i.val with
  | 0 => P.Query
  | 1 => Fin P.m
  | k + 2 => Fin (P.N k) → Fin (P.N k)

/-- Finiteness of each player's input domain in `SeqCompParams`. -/
noncomputable instance SeqCompParams.instFintypePlayerInput {L : ℕ} (P : SeqCompParams L)
    (i : Fin (L + 2)) : Fintype (P.PlayerInput i) := by
  unfold SeqCompParams.PlayerInput
  cases hi : i.val with
  | zero => infer_instance
  | succ j =>
    cases j with
    | zero => infer_instance
    | succ k => infer_instance

/-- Nonemptiness of each player's input domain in `SeqCompParams`. -/
instance SeqCompParams.instNonemptyPlayerInput {L : ℕ} (P : SeqCompParams L)
    (i : Fin (L + 2)) : Nonempty (P.PlayerInput i) := by
  unfold SeqCompParams.PlayerInput
  cases hi : i.val with
  | zero => exact ⟨fun r ↦ ⟨0, P.hnStep r⟩⟩
  | succ j =>
    cases j with
    | zero => exact ⟨⟨0, P.hm⟩⟩
    | succ k => exact ⟨fun _ ↦ ⟨0, P.N_pos _⟩⟩

/-- Full input tuple to all `L + 2` players. -/
abbrev SeqCompParams.FullInput {L : ℕ} (P : SeqCompParams L) : Type :=
  (i : Fin (L + 2)) → P.PlayerInput i

/-- Extract the query `w` (player `0`'s input). -/
def SeqCompParams.getQuery {L : ℕ} {P : SeqCompParams L} (x : P.FullInput) : P.Query :=
  x ⟨0, Nat.zero_lt_succ _⟩

/-- Extract the starting element `z_0 ∈ Fin m` (player `1`'s input). -/
def SeqCompParams.getZ0 {L : ℕ} {P : SeqCompParams L} (x : P.FullInput) : Fin P.m :=
  x ⟨1, by omega⟩

/-- Extract function `z_{k+1} : Fin (N_k) → Fin (N_k)` (player `k + 2`'s input, `k < L`). -/
def SeqCompParams.getFn {L : ℕ} {P : SeqCompParams L} (x : P.FullInput) (k : ℕ) (hk : k < L) :
    Fin (P.N k) → Fin (P.N k) :=
  x ⟨k + 2, by omega⟩

/-- Partial composition value `i_s ∈ Fin (P.N (s - 1))` for `1 ≤ s ≤ L` (with `i_0 = z_0`). -/
def SeqCompParams.partialComp {L : ℕ} (P : SeqCompParams L) (x : P.FullInput) :
    (s : ℕ) → (s ≤ L) → Fin (P.N (s - 1))
  | 0, _ => P.getZ0 x
  | 1, hs => P.getFn x 0 (by omega) (P.getZ0 x)
  | s + 2, hs =>
    P.getFn x (s + 1) (by omega)
      (P.pairIdx s (by omega)
        (P.partialComp x (s + 1) (by omega), P.getQuery x ⟨s, by omega⟩))

/-- Output of `L`-step sequential function composition: `i_L ∈ Fin (P.N (L - 1))`. -/
def SeqCompParams.seqComp {L : ℕ} (P : SeqCompParams L) (x : P.FullInput) :
    Fin (P.N (L - 1)) :=
  P.partialComp x L le_rfl

/-- `partialComp` at step `s` depends only on players `1 .. s + 1` and query coordinates
`r < s - 1`. -/
theorem SeqCompParams.partialComp_eq_of_agree {L : ℕ} (P : SeqCompParams L)
    (x y : P.FullInput) :
    ∀ (s : ℕ) (hs : s ≤ L),
      (∀ j : Fin (L + 2), 1 ≤ j.val → j.val ≤ s + 1 → x j = y j) →
      (∀ r : Fin (L - 1), r.val + 1 < s → P.getQuery x r = P.getQuery y r) →
      P.partialComp x s hs = P.partialComp y s hs
  | 0, _, hfn, _ => hfn ⟨1, by omega⟩ (by simp) (by simp)
  | 1, hs, hfn, _ => by
    unfold SeqCompParams.partialComp
    have hz0 : P.getZ0 x = P.getZ0 y := hfn ⟨1, by omega⟩ (by simp) (by simp)
    have hf0 : P.getFn x 0 (by omega) = P.getFn y 0 (by omega) :=
      hfn ⟨2, by omega⟩ (by simp) (by simp)
    rw [hz0, hf0]
  | s + 2, hs, hfn, hq => by
    unfold SeqCompParams.partialComp
    have hprev := P.partialComp_eq_of_agree x y (s + 1) (by omega)
      (fun j hj1 hj2 ↦ hfn j hj1 (by omega))
      (fun r hr ↦ hq r (by omega))
    have hfk : P.getFn x (s + 1) (by omega) = P.getFn y (s + 1) (by omega) :=
      hfn ⟨s + 3, by omega⟩ (by simp) (by simp)
    have hqr : P.getQuery x ⟨s, by omega⟩ = P.getQuery y ⟨s, by omega⟩ :=
      hq ⟨s, by omega⟩ (by dsimp only; omega)
    rw [hprev, hfk, hqr]

/-- Low player assignment on players `i ≤ ℓ`. -/
abbrev LowAssign {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ) : Type :=
  (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → P.PlayerInput i.1

/-- High player assignment on players `i > ℓ`. -/
abbrev HighAssign {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ) : Type :=
  (i : {i : Fin (L + 2) // ℓ < i.val}) → P.PlayerInput i.1

/-- Combine a low assignment (`i ≤ ℓ`) and high assignment (`i > ℓ`) into a full input. -/
def glueAssign {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ)
    (lo : LowAssign P ℓ) (hi : HighAssign P ℓ) : P.FullInput :=
  fun i ↦ if h : i.val ≤ ℓ then lo ⟨i, h⟩ else hi ⟨i, Nat.lt_of_not_le h⟩

/-- Equivalence identifying `HighAssign P L` with player `L + 1`'s function space
`Fin (P.N (L - 1)) → Fin (P.N (L - 1))` when `1 ≤ L`. -/
def highAssignLEquiv {L : ℕ} (P : SeqCompParams L) (hL : 1 ≤ L) :
    HighAssign P L ≃ (Fin (P.N (L - 1)) → Fin (P.N (L - 1))) where
  toFun hi := hi ⟨⟨(L - 1) + 2, by omega⟩, by dsimp only; omega⟩
  invFun f := fun ⟨j, hj⟩ ↦
    have hjeq : (⟨(L - 1) + 2, by omega⟩ : Fin (L + 2)) = j := Fin.ext (by dsimp only; omega)
    cast (congrArg P.PlayerInput hjeq) f
  left_inv hi := by
    funext ⟨j, hj⟩
    have hjeq : j = ⟨(L - 1) + 2, by clear * - hL; omega⟩ := Fin.ext (by dsimp only; omega)
    subst hjeq; rfl
  right_inv f := rfl

/-- Product-set indistinguishable decomposition `(R, Z)` at level `ℓ`: `Z_0 = univ`, and for every
`lo ∈ ∏ Z` and `α, β ∈ R`, all transcripts from players `j > ℓ` to players `i ≤ ℓ` during the
first `ℓ` epochs agree on `(lo, α)` and `(lo, β)`. -/
def IsIndistinguishableDecomp {L B : ℕ} {P : SeqCompParams L}
    (proto : AutoregressiveProtocol (L + 2) L B P.tokenCount P.PlayerInput (Fin (P.N (L - 1))))
    (ℓ : ℕ) (R : Finset (HighAssign P ℓ))
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1)) : Prop :=
  Z ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le ℓ⟩ = Finset.univ ∧
  ∀ lo ∈ Fintype.piFinset Z, ∀ α ∈ R, ∀ β ∈ R,
    ∀ (j : Fin (L + 2)), ℓ < j.val → ∀ (i : Fin (L + 2)), i.val ≤ ℓ → ∀ (hij : i < j),
      ∀ (ℓ' : Fin L), ℓ'.val < ℓ →
        proto.transcript (glueAssign P ℓ lo α) ℓ' i j hij =
          proto.transcript (glueAssign P ℓ lo β) ℓ' i j hij

private noncomputable def defaultHigh {L : ℕ} (P : SeqCompParams L) (ℓ : ℕ) : HighAssign P ℓ :=
  fun j ↦ Classical.arbitrary (P.PlayerInput j.1)

/-- The set of partial composition values `i_{ℓ-1}(lo)` attained over `lo ∈ ∏ Z`. -/
noncomputable def partialCompImage {L : ℕ} (P : SeqCompParams L) {ℓ : ℕ} (hℓ2 : 2 ≤ ℓ)
    (hℓL : ℓ ≤ L)
    (Z : (i : {i : Fin (L + 2) // i.val ≤ ℓ}) → Finset (P.PlayerInput i.1)) :
    Finset (Fin (P.N (ℓ - 2))) :=
  (Fintype.piFinset Z).image fun lo ↦
    P.partialComp (glueAssign P ℓ lo (defaultHigh P ℓ)) (ℓ - 1) (by omega)

/-! ## Unconditional Autoregressive Communication Lower Bounds -/

/-- **One-Epoch Lower Bound**: No 1-epoch, `B`-bit autoregressive protocol solves `1`-step
sequential function composition when `2 ^ (2 * B) < P.m ^ P.m`. -/
theorem not_solves_seqComp_one {B : ℕ} (P : SeqCompParams 1) (hpow : 2 ^ (2 * B) < P.m ^ P.m)
    (proto : AutoregressiveProtocol 3 1 B P.tokenCount P.PlayerInput (Fin (P.N 0))) :
    ¬ proto.Solves P.seqComp := by
  classical
  intro hsolves
  rw [AutoregressiveProtocol.solves_iff] at hsolves
  let q0 : P.PlayerInput ⟨0, by decide⟩ := fun r ↦ Fin.elim0 r
  let mkX (z₀ : Fin P.m) (z₁ : Fin P.m → Fin P.m) : P.FullInput := fun k ↦
    if h0 : k.val = 0 then
      cast (congrArg P.PlayerInput (Fin.ext h0.symm : (⟨0, by decide⟩ : Fin 3) = k)) q0
    else if h1 : k.val = 1 then
      cast (congrArg P.PlayerInput (Fin.ext h1.symm : (⟨1, by decide⟩ : Fin 3) = k)) z₀
    else
      cast (congrArg P.PlayerInput
        (Fin.ext (by dsimp only; omega) : (⟨2, by decide⟩ : Fin 3) = k)) z₁
  let msg1 (z₁ : Fin P.m → Fin P.m) : Fin (2 * B * P.tokenCount ⟨0, by decide⟩) → Bool :=
    proto.transcript (mkX ⟨0, P.hm⟩ z₁) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩
      (Fin.lt_def.mpr (by decide))
  have hcod : Fintype.card (Fin (2 * B * P.tokenCount ⟨0, by decide⟩) → Bool) <
      Fintype.card (Fin P.m → Fin P.m) := by
    have htc0 : P.tokenCount ⟨0, by decide⟩ = 1 := rfl
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, htc0, mul_one,
      Fintype.card_fun, Fintype.card_fin]
    exact hpow
  obtain ⟨z₁, z₁', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt msg1 hcod
  have hex : ∃ z₀ : Fin P.m, z₁ z₀ ≠ z₁' z₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨z₀, hz₀⟩ := hex
  have hst : proto.state (mkX z₀ z₁) 1 le_rfl 0 = proto.state (mkX z₀ z₁') 1 le_rfl 0 := by
    rw [AutoregressiveProtocol.state_succ, AutoregressiveProtocol.state_succ]
    refine Prod.ext (by simp only [AutoregressiveProtocol.state_zero, mkX]; rfl) ?_
    funext ⟨j, hj⟩
    dsimp only
    by_cases hj1 : j.val = 1
    · have hj_eq : j = ⟨1, by decide⟩ := Fin.ext hj1; subst hj_eq
      rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
      simp only [AutoregressiveProtocol.state_zero, mkX, Fin.val_zero, one_ne_zero, ↓reduceDIte]
    · have hj_eq : j = ⟨2, by decide⟩ := by
        have h0 := Fin.lt_def.mp hj; have hlt := j.isLt
        simp only [Fin.val_zero] at h0; exact Fin.ext (by dsimp only; omega)
      subst hj_eq
      have htr : ∀ f : Fin P.m → Fin P.m,
          proto.transcript (mkX z₀ f) ⟨0, by decide⟩ 0 ⟨2, by decide⟩ hj = msg1 f := by
        intro f
        dsimp only [msg1]
        rw [AutoregressiveProtocol.transcript_eq, AutoregressiveProtocol.transcript_eq]
        simp only [AutoregressiveProtocol.state_zero, mkX, Fin.val_zero, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one, ↓reduceDIte]
        rfl
      rw [htr z₁, htr z₁', heq]
  have heval : P.seqComp (mkX z₀ z₁) = P.seqComp (mkX z₀ z₁') := by
    rw [← hsolves, ← hsolves, AutoregressiveProtocol.eval_eq, AutoregressiveProtocol.eval_eq]
    exact congrArg (proto.output _) hst
  have hval : ∀ f : Fin P.m → Fin P.m, P.seqComp (mkX z₀ f) = f z₀ := by
    intro f
    change P.getFn (mkX z₀ f) 0 (by omega) (P.getZ0 (mkX z₀ f)) = f z₀
    unfold SeqCompParams.getFn SeqCompParams.getZ0
    have h02 : (0 + 2 : ℕ) ≠ 0 := by omega
    have h12 : (0 + 2 : ℕ) ≠ 1 := by omega
    simp only [mkX, one_ne_zero, h02, h12, ↓reduceDIte]; rfl
  rw [hval z₁, hval z₁'] at heval
  exact hz₀ heval

/-- **Entropy-vs-Cover Indistinguishable Decomposition Barrier**:
If an `L`-epoch, `B`-bit autoregressive protocol (`L ≥ 2`) admits an indistinguishable
decomposition `(R, Z)` at level `L` with `|HighAssign P L| ≤ |R| * Δ`, `2 ≤ P.N (L - 1)`, and
`Δ < 2 ^ (P.nStep ⟨L - 2, _⟩ * |partialCompImage P Z|)`, then `proto` cannot solve `P.seqComp`. -/
theorem not_solves_of_indistinguishableDecomp {L B Δ : ℕ} (hL : 2 ≤ L) (P : SeqCompParams L)
    (proto : AutoregressiveProtocol (L + 2) L B P.tokenCount P.PlayerInput (Fin (P.N (L - 1))))
    (R : Finset (HighAssign P L))
    (Z : (i : {i : Fin (L + 2) // i.val ≤ L}) → Finset (P.PlayerInput i.1))
    (hid : IsIndistinguishableDecomp proto L R Z)
    (hR : Fintype.card (HighAssign P L) ≤ R.card * Δ)
    (hN2 : 2 ≤ P.N (L - 1))
    (hΔ : Δ < 2 ^ (P.nStep ⟨L - 2, by omega⟩ *
      (partialCompImage P hL le_rfl Z).card)) :
    ¬ proto.Solves P.seqComp := by
  classical
  intro hsolves
  rw [AutoregressiveProtocol.solves_iff] at hsolves
  let N := P.N (L - 1)
  let I := partialCompImage P hL le_rfl Z
  let pairToN : Fin (P.N (L - 2)) × Fin (P.nStep ⟨L - 2, by omega⟩) → Fin N :=
    fun p ↦ Fin.cast (congrArg P.N (by omega)) (P.pairIdx (L - 2) (by omega) p)
  have hpair_inj : Function.Injective pairToN := by
    intro p₁ p₂ h
    exact (P.pairIdx (L - 2) (by omega)).injective
      (Fin.ext (by simpa [pairToN, Fin.ext_iff] using h))
  set Ipair : Finset (Fin N) :=
    (I ×ˢ (Finset.univ : Finset (Fin (P.nStep ⟨L - 2, by omega⟩)))).image pairToN
  have hIpair_card : Ipair.card = P.nStep ⟨L - 2, by omega⟩ * I.card := by
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, mul_comm]
  have hagree : ∀ α ∈ R, ∀ β ∈ R, ∀ u ∈ Ipair,
      highAssignLEquiv P (by omega) α u = highAssignLEquiv P (by omega) β u := by
    intro α hα β hβ u hu
    rw [Finset.mem_image] at hu
    obtain ⟨⟨ip, wLast⟩, hpair, rfl⟩ := hu
    obtain ⟨hip, _⟩ := Finset.mem_product.mp hpair
    simp only [I, partialCompImage, Finset.mem_image] at hip
    obtain ⟨lo, hlo, rfl⟩ := hip
    let w₀ : (r : Fin (L - 1)) → Fin (P.nStep r) :=
      lo ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le L⟩
    let w' : (r : Fin (L - 1)) → Fin (P.nStep r) :=
      Function.update w₀ ⟨L - 2, by omega⟩ wLast
    let loMod : LowAssign P L := fun i ↦
      if hi0 : i.1.val = 0 then
        cast (congrArg P.PlayerInput
          (Fin.ext hi0.symm : (⟨0, Nat.zero_lt_succ _⟩ : Fin (L + 2)) = i.1))
          (w' : P.PlayerInput ⟨0, Nat.zero_lt_succ _⟩)
      else lo i
    have hloMod_mem : loMod ∈ Fintype.piFinset Z := by
      rw [Fintype.mem_piFinset] at hlo ⊢
      intro ⟨i, hi⟩
      dsimp only [loMod]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte]
        have h0eq : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0; subst h0eq
        rw [hid.1]; exact Finset.mem_univ _
      · simp only [hi0, ↓reduceDIte]; exact hlo ⟨i, hi⟩
    have hst : proto.state (glueAssign P L loMod α) L le_rfl 0 =
        proto.state (glueAssign P L loMod β) L le_rfl 0 := by
      refine proto.state_eq_of_transcript_eq (L + 1) L le_rfl 0
        (fun r _ hrc ↦ ?_) (fun ℓ' _ r j hrj _ hrc hjc ↦ ?_) 0 le_rfl (by simp)
      · simp only [glueAssign, show r.val ≤ L by omega, ↓reduceDIte]
      · exact hid.2 loMod hloMod_mem α hα β hβ j (by omega) r (by omega) hrj ℓ' ℓ'.isLt
    have heval : P.seqComp (glueAssign P L loMod α) = P.seqComp (glueAssign P L loMod β) := by
      rw [← hsolves, ← hsolves, AutoregressiveProtocol.eval_eq, AutoregressiveProtocol.eval_eq]
      exact congrArg (proto.output _) hst
    have hcomp : ∀ hi : HighAssign P L,
        P.seqComp (glueAssign P L loMod hi) =
          highAssignLEquiv P (by omega) hi
            (pairToN (P.partialComp (glueAssign P L lo (defaultHigh P L)) (L - 1) (by omega),
              wLast)) := by
      intro hi
      have hprev : P.partialComp (glueAssign P L loMod hi) (L - 1) (by omega) =
          P.partialComp (glueAssign P L lo (defaultHigh P L)) (L - 1) (by omega) := by
        refine P.partialComp_eq_of_agree _ _ (L - 1) (by omega)
          (fun j hj1 hj2 ↦ ?_) (fun r hr ↦ ?_)
        · simp only [glueAssign, show j.val ≤ L by omega, ↓reduceDIte, loMod,
            show j.val ≠ 0 by omega]
        · have hne : r ≠ ⟨L - 2, by clear * - hL; omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          change w' r = w₀ r
          dsimp only [w']
          exact Function.update_of_ne hne wLast w₀
      have hw : P.getQuery (glueAssign P L loMod hi) ⟨L - 2, by omega⟩ = wLast := by
        change w' ⟨L - 2, by clear * - hL; omega⟩ = wLast
        dsimp only [w']
        exact Function.update_self ⟨L - 2, by clear * - hL; omega⟩ wLast w₀
      have hstep : P.seqComp (glueAssign P L loMod hi) =
          P.getFn (glueAssign P L loMod hi) (L - 1) (by omega)
            (pairToN (P.partialComp (glueAssign P L loMod hi) (L - 1) (by omega),
              P.getQuery (glueAssign P L loMod hi) ⟨L - 2, by omega⟩)) := by
        have haux : ∀ (s : ℕ) (hs2 : 2 ≤ s) (hsL : s ≤ L),
            P.partialComp (glueAssign P L loMod hi) s hsL =
              P.getFn (glueAssign P L loMod hi) (s - 1) (by omega)
                (Fin.cast (congrArg P.N (by omega))
                  (P.pairIdx (s - 2) (by omega)
                    (P.partialComp (glueAssign P L loMod hi) (s - 1) (by omega),
                      P.getQuery (glueAssign P L loMod hi) ⟨s - 2, by omega⟩))) := by
          intro s hs2 hsL
          cases s with
          | zero => omega
          | succ s' =>
            cases s' with
            | zero => omega
            | succ k => rfl
        exact haux L hL le_rfl
      have hfn : P.getFn (glueAssign P L loMod hi) (L - 1) (by omega) =
          highAssignLEquiv P (by omega) hi := by
        unfold SeqCompParams.getFn glueAssign highAssignLEquiv
        have hnot : ¬ (L - 1) + 2 ≤ L := by omega
        simp only [hnot, ↓reduceDIte]; rfl
      rw [hstep, hfn, hprev, hw]
    rw [hcomp α, hcomp β] at heval
    exact heval
  have hR_le : R.card ≤ N ^ (N - Ipair.card) := by
    let proj : HighAssign P L → ({u : Fin N // u ∉ Ipair} → Fin N) :=
      fun α u ↦ highAssignLEquiv P (by omega) α u.1
    have hinj : Set.InjOn proj (R : Set (HighAssign P L)) := by
      intro α hα β hβ hpeq
      apply (highAssignLEquiv P (by omega)).injective
      funext u
      by_cases hu : u ∈ Ipair
      · exact hagree α hα β hβ u hu
      · exact congrFun hpeq ⟨u, hu⟩
    have hle := Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  have hcard_eq : Fintype.card (HighAssign P L) = N ^ N := by
    rw [Fintype.card_congr (highAssignLEquiv P (by omega)), Fintype.card_fun, Fintype.card_fin]
  have hIpair_le_N : Ipair.card ≤ N :=
    le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
  have hNpos : 0 < N ^ (N - Ipair.card) := pow_pos (by omega) _
  have hΔ' : Δ < 2 ^ Ipair.card := by rwa [hIpair_card]
  have hcontra : R.card * Δ < N ^ N := by
    calc R.card * Δ
        ≤ N ^ (N - Ipair.card) * Δ := Nat.mul_le_mul_right _ hR_le
      _ < N ^ (N - Ipair.card) * 2 ^ Ipair.card := Nat.mul_lt_mul_of_pos_left hΔ' hNpos
      _ ≤ N ^ (N - Ipair.card) * N ^ Ipair.card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN2 _)
      _ = N ^ N := by rw [← pow_add, Nat.sub_add_cancel hIpair_le_N]
  rw [hcard_eq] at hR
  omega

end CslibFrontier.Computability.Communication.Autoregressive
end
