module

public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Party One-Way Blackboard Communication Protocols

This module defines deterministic and randomized multi-party one-way blackboard communication
protocols with variable-length prefix-free binary message trees and optional per-round public
revelations, instantiates `Cslib.RandomizedCost`, proves the Kraft–Gibbs bound relating the sum
of conditional message entropies to expected and worst-case communication cost, and shows that
private-plus-public coin protocols reduce to public-coin protocols with identical error and cost.

## Main definitions

* `CslibFrontier.Computability.Communication.Blackboard.BoundedBits`: bitstrings of bounded length
  represented as a finite sigma type.
* `CslibFrontier.Computability.Communication.Blackboard.MsgTree`: binary decision tree modeling a
  player's variable-length prefix-free message written to the blackboard.
* `CslibFrontier.Computability.Communication.Blackboard.BlackboardProtocol`: deterministic `k`-round
  one-way blackboard communication protocol with per-player inputs `X i` and post-round blackboard
  revelations `Rev i`.
* `CslibFrontier.Computability.Communication.Blackboard.blackboardRandomizedCost` and
  `CslibFrontier.Computability.Communication.Blackboard.randCommComplexity`: public-coin randomized
  blackboard communication complexity via `Cslib.RandomizedCost`.
* `CslibFrontier.Computability.Communication.Blackboard.PrivatePublicProtocol`: randomized
  blackboard protocols with both public and per-player private coins.

## Main results

* `MsgTree.kraft_sum_eq_one`: exact Kraft equality over all root-to-leaf paths of a finite binary
  message tree.
* `MsgTree.entropy_boundedTranscriptWith_le_expect_len`: Kraft–Gibbs entropy bound for a single
  message tree.
* `BlackboardProtocol.sum_condEntropy_msg_le_expect_commAt` and `sum_condEntropy_msg_le_cost`: for
  any deterministic (possibly non-oblivious) blackboard protocol, the sum of conditional message
  entropies is bounded by expected and worst-case cost.
* `PrivatePublicProtocol.errorProb_toPublicCoin` and `maxCost_toPublicCoin_le`: private-plus-public
  coin reduction to public coins.
-/

public section

namespace CslibFrontier.Computability.Communication.Blackboard

open Cslib Cslib.Probability.PMF
open scoped ENNReal

universe u u' v v' w

/-- Prefix projection `(X₀, ..., X_{i-1})` of a tuple `x : ∀ j : Fin m, α j`. -/
def tuplePrefix {m : ℕ} {α : Fin m → Type*} (x : ∀ j, α j) (i : Fin m) :
    ∀ j : Fin i.1, α ⟨j.1, j.2.trans i.2⟩ :=
  fun j => x ⟨j.1, j.2.trans i.2⟩

@[simp] theorem tuplePrefix_apply {m : ℕ} {α : Fin m → Type*} (x : ∀ j, α j) (i : Fin m)
    (j : Fin i.1) : tuplePrefix x i j = x ⟨j.1, j.2.trans i.2⟩ := by
  simp [tuplePrefix]

/-- A bitstring of length at most `d`, represented as a dependent pair `(len, bits)`. -/
abbrev BoundedBits (d : ℕ) : Type :=
  Σ m : Fin (d + 1), Fin m.1 → Bool

/-- Convert a `List Bool` of length `≤ d` into `BoundedBits d`. -/
def listToBoundedBits {d : ℕ} (l : List Bool) (hl : l.length ≤ d) : BoundedBits d :=
  ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, fun i => l[i.1]⟩

/-- Recover the underlying `List Bool` from `BoundedBits d`. -/
def boundedBitsToList {d : ℕ} (b : BoundedBits d) : List Bool :=
  List.ofFn b.2

theorem boundedBitsToList_listToBoundedBits {d : ℕ} (l : List Bool) (hl : l.length ≤ d) :
    boundedBitsToList (listToBoundedBits l hl) = l := by
  apply List.ext_getElem
  · simp [boundedBitsToList, listToBoundedBits]
  · intro i h1 h2
    simp [boundedBitsToList, listToBoundedBits]

theorem listToBoundedBits_injective {d : ℕ} {l₁ l₂ : List Bool}
    (h₁ : l₁.length ≤ d) (h₂ : l₂.length ≤ d)
    (heq : listToBoundedBits l₁ h₁ = listToBoundedBits l₂ h₂) : l₁ = l₂ := by
  have h := congrArg boundedBitsToList heq
  rwa [boundedBitsToList_listToBoundedBits, boundedBitsToList_listToBoundedBits] at h

private theorem entropy_le_expect_len_of_kraft {α : Type*} [Fintype α] (p : PMF α) (len : α → ℕ)
    (hkraft : ∑ a : α, (2 : ℝ) ^ (-(len a : ℝ)) ≤ 1) :
    entropy p ≤ ∑ a : α, (p a).toReal * (len a : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [entropy_eq_sum, div_le_iff₀ hlog2]
  have hterm : ∀ a : α, Real.negMulLog (p a).toReal - (p a).toReal * (len a : ℝ) * Real.log 2 ≤
      (2 : ℝ) ^ (-(len a : ℝ)) - (p a).toReal := by
    intro a
    by_cases h0 : (p a).toReal = 0
    · simp only [h0, Real.negMulLog_zero, zero_mul, sub_zero]
      positivity
    · have hp_pos : 0 < (p a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      have hq_pos : 0 < (2 : ℝ) ^ (-(len a : ℝ)) := Real.rpow_pos_of_pos two_pos _
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_rpow two_pos] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at hmul
      rw [Real.negMulLog]
      linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_toReal, ← Finset.sum_mul] at hsum
  linarith

private theorem condEntropy_map_fst_of_injective {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) {f : α → γ} (hf : Function.Injective f) :
    conditionalEntropy (joint.map fun x => (f x.1, x.2)) = conditionalEntropy joint := by
  have h1 : Function.Injective (fun x : α × β => (f x.1, x.2)) := fun _ _ h =>
    Prod.ext (hf (Prod.mk.inj h).1) (Prod.mk.inj h).2
  simp only [conditionalEntropy, entropy_map_of_injective _ h1, PMF.map_comp, Function.comp_def]
  have h2 : (joint.map fun x => f x.1) = (joint.map Prod.fst).map f := by
    simp [PMF.map_comp, Function.comp_def]
  rw [h2, entropy_map_of_injective _ hf]

/-- A finite binary decision tree representing one player's bit-by-bit prefix-free message to a
shared blackboard. -/
inductive MsgTree (X : Type u) (α : Type v) : Type (max u v) where
  | leaf (val : α) : MsgTree X α
  | branch (bit : X → Bool) (ifFalse ifTrue : MsgTree X α) : MsgTree X α

namespace MsgTree

variable {X : Type u} {X' : Type u'} {α : Type v} {β : Type w}

/-- Follow the decision tree on input `x` to obtain the continuation at the reached leaf. -/
def run : MsgTree X α → X → α
  | leaf val, _ => val
  | branch bit t₀ t₁, x => if bit x then t₁.run x else t₀.run x

/-- The bitstring written to the blackboard on input `x`. -/
def transcript : MsgTree X α → X → List Bool
  | leaf _, _ => []
  | branch bit t₀ t₁, x =>
      if bit x then true :: t₁.transcript x else false :: t₀.transcript x

/-- Worst-case tree depth (maximum number of bits written on any branch). -/
def depth : MsgTree X α → ℕ
  | leaf _ => 0
  | branch _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- Follow the tree by a list of bits (returning `some val` iff the path reaches a leaf). -/
def follow : MsgTree X α → List Bool → Option α
  | leaf val, [] => some val
  | leaf _, _ :: _ => none
  | branch _ _ _, [] => none
  | branch _ t₀ t₁, b :: bs => if b then t₁.follow bs else t₀.follow bs

/-- The finite set of all root-to-leaf bitstring paths of `t`. -/
def leafPaths : MsgTree X α → Finset (List Bool)
  | leaf _ => {[]}
  | branch _ t₀ t₁ =>
      t₀.leafPaths.image (false :: ·) ∪ t₁.leafPaths.image (true :: ·)

/-- Precompose inputs and postcompose leaf continuations of a `MsgTree`. -/
def map (f : X' → X) (φ : α → β) : MsgTree X α → MsgTree X' β
  | leaf val => leaf (φ val)
  | branch bit t₀ t₁ => branch (fun x' => bit (f x')) (t₀.map f φ) (t₁.map f φ)

theorem run_map (f : X' → X) (φ : α → β) (t : MsgTree X α) (x' : X') :
    (t.map f φ).run x' = φ (t.run (f x')) := by
  induction t with
  | leaf _ => rfl
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [map, run]
    split_ifs <;> assumption

theorem transcript_map (f : X' → X) (φ : α → β) (t : MsgTree X α) (x' : X') :
    (t.map f φ).transcript x' = t.transcript (f x') := by
  induction t with
  | leaf _ => rfl
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [map, transcript]
    split_ifs <;> simp [*]

theorem transcript_mem_leafPaths (t : MsgTree X α) (x : X) :
    t.transcript x ∈ t.leafPaths := by
  induction t with
  | leaf _ => simp [transcript, leafPaths]
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [transcript, leafPaths, Finset.mem_union, Finset.mem_image]
    split_ifs
    · exact Or.inr ⟨t₁.transcript x, ih₁, rfl⟩
    · exact Or.inl ⟨t₀.transcript x, ih₀, rfl⟩

theorem follow_transcript (t : MsgTree X α) (x : X) :
    t.follow (t.transcript x) = some (t.run x) := by
  induction t with
  | leaf _ => rfl
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [transcript, run]
    split_ifs with hb
    · simpa [follow] using ih₁
    · simpa [follow] using ih₀

theorem run_eq_of_transcript_eq (t : MsgTree X α) {x₁ x₂ : X}
    (h : t.transcript x₁ = t.transcript x₂) : t.run x₁ = t.run x₂ := by
  have h1 := t.follow_transcript x₁
  have h2 := t.follow_transcript x₂
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Exact Kraft equality for any finite binary tree: `∑ l ∈ t.leafPaths, 2^(-|l|) = 1`. -/
theorem kraft_sum_eq_one (t : MsgTree X α) :
    ∑ l ∈ t.leafPaths, (2 : ℝ) ^ (-(l.length : ℝ)) = 1 := by
  induction t with
  | leaf _ => simp [leafPaths]
  | branch bit t₀ t₁ ih₀ ih₁ =>
    simp only [leafPaths]
    have hdisj : Disjoint (t₀.leafPaths.image (false :: ·)) (t₁.leafPaths.image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro l h0 h1
      rcases Finset.mem_image.mp h0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h1 with ⟨_, _, h⟩
      simp at h
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
      Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    have hstep (b : Bool) (s : Finset (List Bool)) :
        ∑ l ∈ s, (2 : ℝ) ^ (-((b :: l).length : ℝ)) =
          (1 / 2 : ℝ) * ∑ l ∈ s, (2 : ℝ) ^ (-(l.length : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add two_pos]
      norm_num
      ring
    rw [hstep false, hstep true, ih₀, ih₁]
    ring

/-- Transcript encoded in `BoundedBits bound` when every path has length `≤ bound`. -/
def boundedTranscriptWith (t : MsgTree X α) (bound : ℕ)
    (hbound : ∀ x, (t.transcript x).length ≤ bound) (x : X) : BoundedBits bound :=
  listToBoundedBits (t.transcript x) (hbound x)

/-- Build a fixed-length `MsgTree` that writes all `m` bits of `msg x : Fin m → Bool`. -/
def sendBits : (m : ℕ) → (X → Fin m → Bool) → ((Fin m → Bool) → α) → MsgTree X α
  | 0, _, cont => leaf (cont Fin.elim0)
  | m + 1, msg, cont =>
      branch (fun x => msg x 0)
        (sendBits m (fun x => Fin.tail (msg x)) fun v => cont (Fin.cons false v))
        (sendBits m (fun x => Fin.tail (msg x)) fun v => cont (Fin.cons true v))

theorem run_sendBits (m : ℕ) (msg : X → Fin m → Bool) (cont : (Fin m → Bool) → α) (x : X) :
    (sendBits m msg cont).run x = cont (msg x) := by
  induction m with
  | zero =>
    simp only [sendBits, run]
    congr 1
    exact funext fun i => i.elim0
  | succ m ih =>
    simp only [sendBits, run, ih]
    conv_rhs => rw [← Fin.cons_self_tail (msg x)]
    cases msg x 0 <;> rfl

theorem transcript_length_sendBits (m : ℕ) (msg : X → Fin m → Bool)
    (cont : (Fin m → Bool) → α) (x : X) :
    ((sendBits m msg cont).transcript x).length = m := by
  induction m with
  | zero => simp [sendBits, transcript]
  | succ m ih =>
    simp only [sendBits, transcript]
    split_ifs <;> simp [ih]

/-- Kraft–Gibbs entropy bound for a binary message tree: the Shannon entropy of the emitted
transcript is at most the expected transcript length. -/
theorem entropy_boundedTranscriptWith_le_expect_len [Fintype X] (t : MsgTree X α)
    (bound : ℕ) (hbound : ∀ x, (t.transcript x).length ≤ bound) (p : PMF X) :
    entropy (p.map (t.boundedTranscriptWith bound hbound)) ≤
      ∑ x : X, (p x).toReal * ((t.transcript x).length : ℝ) := by
  classical
  let Leaf := { l : List Bool // l ∈ t.leafPaths }
  let toLeaf (x : X) : Leaf := ⟨t.transcript x, t.transcript_mem_leafPaths x⟩
  let toBounded (l : Leaf) : BoundedBits bound :=
    if h : l.1.length ≤ bound then listToBoundedBits l.1 h
    else ⟨⟨0, Nat.zero_lt_succ bound⟩, Fin.elim0⟩
  have hinj : Set.InjOn toBounded (p.map toLeaf).support := by
    intro l₁ hl₁ l₂ hl₂ heq
    obtain ⟨x₁, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hl₁
    obtain ⟨x₂, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hl₂
    simp only [toBounded, toLeaf, hbound x₁, hbound x₂, ↓reduceDIte] at heq
    exact Subtype.ext (listToBoundedBits_injective _ _ heq)
  have hmap_eq : p.map (t.boundedTranscriptWith bound hbound) = (p.map toLeaf).map toBounded := by
    rw [PMF.map_comp]
    congr 1
    funext x
    simp only [Function.comp_apply, boundedTranscriptWith, toBounded, toLeaf, hbound x, ↓reduceDIte]
  rw [hmap_eq, entropy_map_of_injOn _ hinj]
  have hkraft : ∑ l : Leaf, (2 : ℝ) ^ (-(l.1.length : ℝ)) ≤ 1 := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach t.leafPaths (fun l => (2 : ℝ) ^ (-(l.length : ℝ)))]
    exact (t.kraft_sum_eq_one).le
  have hbound' := entropy_le_expect_len_of_kraft (p.map toLeaf) (fun l : Leaf => l.1.length) hkraft
  refine hbound'.trans_eq ?_
  rw [sum_map_mul]

end MsgTree

/-- A deterministic `k`-round one-way blackboard communication protocol with per-player private
inputs `X i` and free post-round blackboard revelations `Rev i`. -/
@[expose] def BlackboardProtocol :
    (k : ℕ) → (Fin k → Type u) → (Fin k → Type v) → Type (max u v)
  | 0, _, _ => ULift.{max u v} Bool
  | k + 1, X, Rev =>
      MsgTree (X 0) (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ))

namespace BlackboardProtocol

/-- Construct a `0`-round blackboard protocol outputting `out : Bool`. -/
@[expose] def finish {X : Fin 0 → Type u} {Rev : Fin 0 → Type v} (out : Bool) :
    BlackboardProtocol 0 X Rev :=
  ⟨out⟩

/-- Construct a `(k + 1)`-round blackboard protocol from player `0`'s message tree. -/
@[expose] def round {k : ℕ} {X : Fin (k + 1) → Type u} {Rev : Fin (k + 1) → Type v}
    (tree : MsgTree (X 0)
      (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ))) :
    BlackboardProtocol (k + 1) X Rev :=
  tree

/-- Output bit of the blackboard protocol on private inputs `x` and revelations `r`. -/
def eval : {k : ℕ} → {X : Fin k → Type u} → {Rev : Fin k → Type v} →
    BlackboardProtocol k X Rev → (∀ i, X i) → (∀ i, Rev i) → Bool
  | 0, _, _, b, _, _ => b.down
  | _ + 1, _, _, t, x, r =>
      eval ((t.run (x 0)) (r 0)) (fun i => x i.succ) (fun i => r i.succ)

/-- Total number of bits written by all `k` players on inputs `(x, r)`. -/
def commAt : {k : ℕ} → {X : Fin k → Type u} → {Rev : Fin k → Type v} →
    BlackboardProtocol k X Rev → (∀ i, X i) → (∀ i, Rev i) → ℕ
  | 0, _, _, _, _, _ => 0
  | _ + 1, _, _, t, x, r =>
      (t.transcript (x 0)).length +
        commAt ((t.run (x 0)) (r 0)) (fun i => x i.succ) (fun i => r i.succ)

/-- The list of messages `(M₀, ..., M_{k-1})` written to the blackboard on inputs `(x, r)`. -/
def messagesAt : {k : ℕ} → {X : Fin k → Type u} → {Rev : Fin k → Type v} →
    BlackboardProtocol k X Rev → (∀ i, X i) → (∀ i, Rev i) → Fin k → List Bool
  | 0, _, _, _, _, _, i => i.elim0
  | _ + 1, _, _, t, x, r, i =>
      Fin.cases (t.transcript (x 0))
        (fun j => messagesAt ((t.run (x 0)) (r 0)) (fun u => x u.succ) (fun u => r u.succ) j) i

/-- Worst-case total communication cost over all inputs `(x, r)`. -/
noncomputable def worstCaseCost {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) : ℕ :=
  Finset.univ.sup fun p : (∀ i, X i) × (∀ i, Rev i) => π.commAt p.1 p.2

theorem commAt_le_worstCaseCost {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    π.commAt x r ≤ π.worstCaseCost :=
  Finset.le_sup (f := fun p : (∀ i, X i) × (∀ i, Rev i) => π.commAt p.1 p.2)
    (Finset.mem_univ (x, r))

theorem worstCaseCost_le_iff {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (s : ℕ) :
    π.worstCaseCost ≤ s ↔ ∀ x r, π.commAt x r ≤ s := by
  simp only [worstCaseCost, Finset.sup_le_iff, Finset.mem_univ, forall_const, Prod.forall]

theorem messagesAt_length_le_commAt :
    ∀ {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
      (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) (i : Fin k),
      (π.messagesAt x r i).length ≤ π.commAt x r
  | 0, _, _, _, _, _, i => i.elim0
  | _ + 1, _, _, t, x, r, i => by
    induction i using Fin.cases with
    | zero => simp only [messagesAt, commAt, Fin.cases_zero]; omega
    | succ j =>
      simp only [messagesAt, commAt, Fin.cases_succ]
      have h := messagesAt_length_le_commAt ((t.run (x 0)) (r 0))
        (fun u => x u.succ) (fun u => r u.succ) j
      omega

/-- Bounded-length message tuple for any upper bound `bound ≥ π.worstCaseCost`. -/
def boundedMessagesWith {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (bound : ℕ) (hbound : π.worstCaseCost ≤ bound)
    (x : ∀ i, X i) (r : ∀ i, Rev i) : Fin k → BoundedBits bound :=
  fun i => listToBoundedBits (π.messagesAt x r i)
    (((π.messagesAt_length_le_commAt x r i).trans (π.commAt_le_worstCaseCost x r)).trans hbound)

/-- Bounded-length full transcript `Γ` in `∀ i : Fin k, BoundedBits bound × Rev i`. -/
def boundedTranscriptWith {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (bound : ℕ) (hbound : π.worstCaseCost ≤ bound)
    (x : ∀ i, X i) (r : ∀ i, Rev i) : ∀ i : Fin k, BoundedBits bound × Rev i :=
  fun i => (π.boundedMessagesWith bound hbound x r i, r i)

/-- Bounded-length message tuple in `BoundedBits π.worstCaseCost`. -/
noncomputable def boundedMessages {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    Fin k → BoundedBits π.worstCaseCost :=
  π.boundedMessagesWith π.worstCaseCost le_rfl x r

/-- Bounded-length full transcript in `BoundedBits π.worstCaseCost`. -/
noncomputable def boundedTranscript {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (x : ∀ i, X i) (r : ∀ i, Rev i) :
    ∀ i : Fin k, BoundedBits π.worstCaseCost × Rev i :=
  π.boundedTranscriptWith π.worstCaseCost le_rfl x r

/-- Constant zero-cost protocol always outputting `b`. -/
def const : {k : ℕ} → {X : Fin k → Type u} → {Rev : Fin k → Type v} →
    Bool → BlackboardProtocol k X Rev
  | 0, _, _, b => finish b
  | _ + 1, _, _, b => round (MsgTree.leaf fun _ => const b)

theorem commAt_const :
    ∀ {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
      (b : Bool) (x : ∀ i, X i) (r : ∀ i, Rev i),
      (const (X := X) (Rev := Rev) b).commAt x r = 0
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, b, x, r => by
    simp [const, round, commAt, MsgTree.transcript, MsgTree.run, commAt_const]

theorem worstCaseCost_const {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)] (b : Bool) :
    (const (X := X) (Rev := Rev) b).worstCaseCost = 0 := by
  have h : (const (X := X) (Rev := Rev) b).worstCaseCost ≤ 0 := by
    rw [worstCaseCost_le_iff]
    intro x r
    simp [commAt_const]
  omega

/-- Precompose player inputs and public revelations without changing communication cost. -/
def comap : {k : ℕ} → {X : Fin k → Type u} → {X' : Fin k → Type u'} →
    {Rev : Fin k → Type v} → {Rev' : Fin k → Type v'} →
    (∀ i, X' i → X i) → (∀ i, Rev' i → Rev i) →
    BlackboardProtocol k X Rev → BlackboardProtocol k X' Rev'
  | 0, _, _, _, _, _, _, b => finish b.down
  | _ + 1, _, _, _, _, f, g, t =>
      t.map (f 0) fun next r' =>
        comap (fun i => f i.succ) (fun i => g i.succ) (next (g 0 r'))

theorem eval_comap :
    ∀ {k : ℕ} {X : Fin k → Type u} {X' : Fin k → Type u'}
      {Rev : Fin k → Type v} {Rev' : Fin k → Type v'}
      (f : ∀ i, X' i → X i) (g : ∀ i, Rev' i → Rev i)
      (π : BlackboardProtocol k X Rev) (x' : ∀ i, X' i) (r' : ∀ i, Rev' i),
      (π.comap f g).eval x' r' = π.eval (fun i => f i (x' i)) (fun i => g i (r' i))
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, f, g, t, x', r' => by
    let tr : MsgTree _ _ := t
    change (tr.map (f 0) (fun next r' =>
      comap (fun i => f i.succ) (fun i => g i.succ) (next (g 0 r')))).run (x' 0) (r' 0) |>
      fun next => next.eval (fun i => x' i.succ) (fun i => r' i.succ) = _
    rw [MsgTree.run_map]
    exact eval_comap (fun i => f i.succ) (fun i => g i.succ) _ _ _

theorem commAt_comap :
    ∀ {k : ℕ} {X : Fin k → Type u} {X' : Fin k → Type u'}
      {Rev : Fin k → Type v} {Rev' : Fin k → Type v'}
      (f : ∀ i, X' i → X i) (g : ∀ i, Rev' i → Rev i)
      (π : BlackboardProtocol k X Rev) (x' : ∀ i, X' i) (r' : ∀ i, Rev' i),
      (π.comap f g).commAt x' r' = π.commAt (fun i => f i (x' i)) (fun i => g i (r' i))
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, f, g, t, x', r' => by
    let tr : MsgTree _ _ := t
    change ((tr.map (f 0) (fun next r' =>
        comap (fun i => f i.succ) (fun i => g i.succ) (next (g 0 r')))).transcript (x' 0)).length +
      ((tr.map (f 0) (fun next r' =>
        comap (fun i => f i.succ) (fun i => g i.succ) (next (g 0 r')))).run (x' 0) (r' 0)).commAt
        (fun i => x' i.succ) (fun i => r' i.succ) =
      (tr.transcript (f 0 (x' 0))).length +
        (tr.run (f 0 (x' 0)) (g 0 (r' 0))).commAt (fun i => f i.succ (x' i.succ))
          (fun i => g i.succ (r' i.succ))
    rw [MsgTree.transcript_map, MsgTree.run_map,
      commAt_comap (fun i => f i.succ) (fun i => g i.succ)]

private theorem pmf_bind_congr_on_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

private theorem pmf_map_congr_on_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

private theorem sum_condEntropy_msg_le_expect_commAt_aux :
    ∀ {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
      [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
      (bound : ℕ) (π : BlackboardProtocol k X Rev) (hbound : π.worstCaseCost ≤ bound)
      (ν : PMF ((∀ i, X i) × (∀ i, Rev i))),
      ∑ i : Fin k, conditionalEntropy
        (ν.map fun p => (tuplePrefix (π.boundedTranscriptWith bound hbound p.1 p.2) i,
          π.boundedMessagesWith bound hbound p.1 p.2 i)) ≤
        ∑ p : (∀ i, X i) × (∀ i, Rev i), (ν p).toReal * (π.commAt p.1 p.2 : ℝ)
  | 0, _, _, _, _, _, _, _, _ => by simp [commAt]
  | k + 1, X, Rev, _, _, bound, t, hbound, ν => by
    classical
    let tr : MsgTree (X 0)
        (Rev 0 → BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ)) := t
    rw [Fin.sum_univ_succ]
    have h0_len : ∀ x0 : X 0, (tr.transcript x0).length ≤ bound := by
      intro x0
      by_cases hne : Nonempty ((∀ i : Fin k, X i.succ) × (∀ i : Fin (k + 1), Rev i))
      · obtain ⟨xTail, r⟩ := hne
        let x : ∀ i : Fin (k + 1), X i := Fin.cases x0 xTail
        have h1 := t.messagesAt_length_le_commAt x r 0
        have h2 := t.commAt_le_worstCaseCost x r
        simpa [messagesAt, tr, x] using (h1.trans h2).trans hbound
      · by_contra _
        exact hne ⟨fun i => (ν.support_nonempty.some.1 i.succ), ν.support_nonempty.some.2⟩
    have h0 : conditionalEntropy
        (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) 0,
          t.boundedMessagesWith bound hbound p.1 p.2 0)) ≤
        ∑ p, (ν p).toReal * ((tr.transcript (p.1 0)).length : ℝ) := by
      let emptyPre : ∀ j : Fin ((0 : Fin (k + 1)).1),
          BoundedBits bound × Rev ⟨j.1, j.2.trans (0 : Fin (k + 1)).2⟩ :=
        fun j => absurd j.2 (Nat.not_lt_zero _)
      have htriv :
          (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) 0,
            t.boundedMessagesWith bound hbound p.1 p.2 0)) =
          (ν.map fun p => t.boundedMessagesWith bound hbound p.1 p.2 0).map
            (fun b => (emptyPre, b)) := by
        rw [PMF.map_comp]
        congr 1; funext p
        exact Prod.ext (funext fun j => absurd j.2 (Nat.not_lt_zero _)) rfl
      rw [htriv, conditionalEntropy_map_const]
      have hmarg :
          (ν.map fun p => t.boundedMessagesWith bound hbound p.1 p.2 0) =
          (ν.map fun p => p.1 0).map (tr.boundedTranscriptWith bound h0_len) := by
        rw [PMF.map_comp]
        rfl
      rw [hmarg]
      have hle := MsgTree.entropy_boundedTranscriptWith_le_expect_len tr bound h0_len
        (ν.map fun p => p.1 0)
      exact hle.trans_eq
        (sum_map_mul ν (fun p => p.1 0) (fun x0 => ((tr.transcript x0).length : ℝ)))
    let γ0 (p : (∀ i, X i) × (∀ i, Rev i)) : BoundedBits bound × Rev 0 :=
      (t.boundedMessagesWith bound hbound p.1 p.2 0, p.2 0)
    let tailIn (p : (∀ i, X i) × (∀ i, Rev i)) :
        (∀ i : Fin k, X i.succ) × (∀ i : Fin k, Rev i.succ) :=
      (fun i => p.1 i.succ, fun i => p.2 i.succ)
    let joint0 : PMF ((BoundedBits bound × Rev 0) × ((∀ i, X i) × (∀ i, Rev i))) :=
      ν.map fun p => (γ0 p, p)
    let p0 : PMF (BoundedBits bound × Rev 0) := joint0.map Prod.fst
    let nextOf (g : BoundedBits bound × Rev 0) :
        BlackboardProtocol k (fun i => X i.succ) (fun i => Rev i.succ) :=
      if h : ∃ x0 : X 0, listToBoundedBits (tr.transcript x0) (h0_len x0) = g.1 then
        (tr.run h.choose) g.2
      else const false
    have hnextOf_bound (g : BoundedBits bound × Rev 0) : (nextOf g).worstCaseCost ≤ bound := by
      dsimp only [nextOf]
      split_ifs with h
      · rw [worstCaseCost_le_iff]
        intro xTail rTail
        let x : ∀ i : Fin (k + 1), X i := Fin.cases h.choose xTail
        let r : ∀ i : Fin (k + 1), Rev i := Fin.cases g.2 rTail
        have hc := t.commAt_le_worstCaseCost x r
        have hstep : ((tr.run h.choose) g.2).commAt xTail rTail ≤ t.commAt x r := by
          change ((tr.run h.choose) g.2).commAt xTail rTail ≤
            (tr.transcript (x 0)).length +
              ((tr.run (x 0)) (r 0)).commAt (fun i => x i.succ) (fun i => r i.succ)
          simp only [x, r, Fin.cases_zero, Fin.cases_succ]
          exact Nat.le_add_left _ _
        exact (hstep.trans hc).trans hbound
      · rw [worstCaseCost_const]; exact Nat.zero_le _
    have hnextOf_eq (p : (∀ i, X i) × (∀ i, Rev i)) :
        nextOf (γ0 p) = (tr.run (p.1 0)) (p.2 0) := by
      have hex : ∃ x0 : X 0, listToBoundedBits (tr.transcript x0) (h0_len x0) = (γ0 p).1 :=
        ⟨p.1 0, rfl⟩
      simp only [nextOf, hex, ↓reduceDIte]
      have htr : tr.transcript hex.choose = tr.transcript (p.1 0) :=
        listToBoundedBits_injective (h0_len hex.choose) (h0_len (p.1 0)) hex.choose_spec
      rw [tr.run_eq_of_transcript_eq htr]
    have hreplay : ν = p0.bind (conditionalSnd joint0) := by
      have hp0 : p0 = ν.map γ0 := by
        simp only [p0, joint0, PMF.map_comp, Function.comp_def]
      have h := congrArg (PMF.map Prod.snd) (bind_conditionalSnd joint0)
      simp only [joint0, PMF.map_bind, PMF.map_comp, Function.comp_def,
        show (fun p : (∀ i, X i) × (∀ i, Rev i) => p) = id from rfl, PMF.map_id] at h
      rw [hp0]
      exact h.symm
    have hterm (j : Fin k) :
        conditionalEntropy
          (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
            t.boundedMessagesWith bound hbound p.1 p.2 j.succ)) =
        ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
          conditionalEntropy (((conditionalSnd joint0 g).map tailIn).map fun q =>
            (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.1 q.2) j,
              (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.1 q.2 j)) := by
      let PreJ := ∀ u : Fin j.1, BoundedBits bound × Rev ⟨u.1 + 1, by omega⟩
      let PreJSucc := ∀ u : Fin j.succ.1, BoundedBits bound × Rev ⟨u.1, u.2.trans j.succ.2⟩
      let combine (x : (BoundedBits bound × Rev 0) × PreJ) : PreJSucc :=
        fun u =>
          if h0u : u.1 = 0 then
            (x.1.1, (show Rev 0 = Rev ⟨u.1, u.2.trans j.succ.2⟩ from by
              congr 1; ext; simp [h0u]) ▸ x.1.2)
          else
            let v : Fin j.1 := ⟨u.1 - 1, by have := u.2; simp only [Fin.val_succ] at this; omega⟩
            ((x.2 v).1,
              (show Rev ⟨v.1 + 1, by omega⟩ = Rev ⟨u.1, u.2.trans j.succ.2⟩ from by
                congr 1; ext; dsimp only [v]; omega) ▸ (x.2 v).2)
      have hcombine_inj : Function.Injective combine := by
        rintro ⟨g₁, pre₁⟩ ⟨g₂, pre₂⟩ heq
        have h0' := congrFun heq ⟨0, Nat.zero_lt_succ j.1⟩
        simp only [combine, ↓reduceDIte] at h0'
        have hg : g₁ = g₂ := Prod.ext (Prod.mk.inj h0').1 (by simpa using (Prod.mk.inj h0').2)
        refine Prod.ext hg (funext fun v => ?_)
        have hv := congrFun heq ⟨v.1 + 1, Nat.succ_lt_succ v.2⟩
        simp only [combine, Nat.succ_ne_zero, ↓reduceDIte] at hv
        refine Prod.ext (Prod.mk.inj hv).1 ?_
        have h2 := (Prod.mk.inj hv).2
        simpa using h2
      let ker (g : BoundedBits bound × Rev 0) : PMF (PreJ × BoundedBits bound) :=
        ((conditionalSnd joint0 g).map tailIn).map fun q =>
          (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.1 q.2) j,
            (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.1 q.2 j)
      have hsig := conditionalEntropy_bind_sigma p0 (fun g => ker g)
      let bigDist := p0.bind fun g =>
        (ker g).map fun pair => ((g, pair.1), pair.2)
      have hbig_eq : bigDist.map (fun pair => (combine pair.1, pair.2)) =
          ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
            t.boundedMessagesWith bound hbound p.1 p.2 j.succ) := by
        conv_rhs => rw [hreplay, PMF.map_bind]
        simp only [bigDist, ker, PMF.map_bind, PMF.map_comp, Function.comp_def]
        refine pmf_bind_congr_on_support p0 _ _ fun g hg => ?_
        refine pmf_map_congr_on_support (conditionalSnd joint0 g) _ _ fun p hp => ?_
        have hpg := (mem_support_conditionalSnd_iff joint0 g hg p).mp hp
        obtain ⟨p', _, hgp⟩ := (PMF.mem_support_map_iff _ _ _).mp hpg
        have hg_eq : γ0 p = g := (Prod.mk.inj hgp).2 ▸ (Prod.mk.inj hgp).1
        refine Prod.ext (funext fun u => ?_) ?_
        · dsimp only [combine]
          split_ifs with h0u
          · have hu0 : (0 : Fin (k + 1)) = ⟨u.1, u.2.trans j.succ.2⟩ := by ext; simp [h0u]
            simp only [tuplePrefix_apply, boundedTranscriptWith, ← hg_eq, γ0]
            have hcast : ∀ (i : Fin (k + 1)) (hRev : Rev 0 = Rev i), (0 : Fin (k + 1)) = i →
                (t.boundedMessagesWith bound hbound p.1 p.2 0, hRev ▸ p.2 0) =
                  (t.boundedMessagesWith bound hbound p.1 p.2 i, p.2 i) := by
              rintro _ _ rfl; rfl
            exact hcast _ _ hu0
          · let v : Fin k := ⟨u.1 - 1, by
              have := u.2; simp only [Fin.val_succ] at this; omega⟩
            have hsu : v.succ = ⟨u.1, u.2.trans j.succ.2⟩ := by
              ext; simp only [Fin.val_succ, v]; omega
            simp only [tuplePrefix_apply, boundedTranscriptWith, boundedMessagesWith, tailIn,
              ← hg_eq, hnextOf_eq]
            have hcast : ∀ (i : Fin (k + 1)) (hRev : Rev v.succ = Rev i)
                (hl : (t.messagesAt p.1 p.2 i).length ≤ bound), v.succ = i →
                (listToBoundedBits
                    ((tr.run (p.1 0) (p.2 0)).messagesAt
                      (fun r => p.1 r.succ) (fun r => p.2 r.succ) v)
                    (((tr.run (p.1 0) (p.2 0)).messagesAt_length_le_commAt
                        (fun r => p.1 r.succ) (fun r => p.2 r.succ) v |>.trans
                      ((tr.run (p.1 0) (p.2 0)).commAt_le_worstCaseCost _ _)).trans
                      (hnextOf_eq p ▸ hnextOf_bound (γ0 p))),
                  hRev ▸ p.2 v.succ) =
                (listToBoundedBits (t.messagesAt p.1 p.2 i) hl, p.2 i) := by
              rintro _ _ _ rfl
              rfl
            exact hcast _ _ _ hsu
        · simp only [boundedMessagesWith, tailIn, ← hg_eq, hnextOf_eq, messagesAt, Fin.cases_succ]
          rfl
      rw [← hbig_eq, condEntropy_map_fst_of_injective _ hcombine_inj]
      let toSig : (BoundedBits bound × Rev 0) × PreJ → Σ _ : BoundedBits bound × Rev 0, PreJ :=
        fun x => ⟨x.1, x.2⟩
      have htoSig_inj : Function.Injective toSig := fun a b h => by
        cases a; cases b
        simp only [toSig, Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      rw [← condEntropy_map_fst_of_injective bigDist htoSig_inj]
      have hsig_lhs :
          bigDist.map (fun x => (toSig x.1, x.2)) =
          p0.bind fun a => (ker a).map fun pair => (⟨a, pair.1⟩, pair.2) := by
        simp only [bigDist, PMF.map_bind, PMF.map_comp, Function.comp_def, toSig]
      rw [hsig_lhs, hsig]
    have hrest : ∑ j : Fin k, conditionalEntropy
        (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
          t.boundedMessagesWith bound hbound p.1 p.2 j.succ)) ≤
        ∑ p, (ν p).toReal * (((tr.run (p.1 0)) (p.2 0)).commAt (tailIn p).1 (tailIn p).2 : ℝ) := by
      calc
        ∑ j : Fin k, conditionalEntropy
            (ν.map fun p =>
              (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
                t.boundedMessagesWith bound hbound p.1 p.2 j.succ))
          = ∑ j : Fin k, ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
              conditionalEntropy (((conditionalSnd joint0 g).map tailIn).map fun q =>
                (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.1 q.2) j,
                  (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.1 q.2 j)) :=
            Finset.sum_congr rfl fun j _ => hterm j
        _ = ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
              ∑ j : Fin k, conditionalEntropy (((conditionalSnd joint0 g).map tailIn).map fun q =>
                (tuplePrefix ((nextOf g).boundedTranscriptWith bound (hnextOf_bound g) q.1 q.2) j,
                  (nextOf g).boundedMessagesWith bound (hnextOf_bound g) q.1 q.2 j)) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
              ∑ q, (((conditionalSnd joint0 g).map tailIn) q).toReal *
                ((nextOf g).commAt q.1 q.2 : ℝ) := by
            refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            exact sum_condEntropy_msg_le_expect_commAt_aux bound (nextOf g) (hnextOf_bound g)
              ((conditionalSnd joint0 g).map tailIn)
        _ = ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
              ∑ p, (conditionalSnd joint0 g p).toReal *
                ((nextOf g).commAt (tailIn p).1 (tailIn p).2 : ℝ) := by
            refine Finset.sum_congr rfl fun g _ => congrArg _ (sum_map_mul _ _ _)
        _ = ∑ p, (ν p).toReal *
              (((tr.run (p.1 0)) (p.2 0)).commAt (tailIn p).1 (tailIn p).2 : ℝ) := by
            have h1 := sum_conditionalSnd_map ν γ0
              (fun g p => ((nextOf g).commAt (tailIn p).1 (tailIn p).2 : ℝ))
            have h2 : ∑ p, (ν p).toReal *
                ∑ y, (conditionalSnd joint0 (γ0 p) y).toReal *
                  ((nextOf (γ0 p)).commAt (tailIn y).1 (tailIn y).2 : ℝ) =
                ∑ g : BoundedBits bound × Rev 0, (p0 g).toReal *
                  ∑ y, (conditionalSnd joint0 g y).toReal *
                    ((nextOf g).commAt (tailIn y).1 (tailIn y).2 : ℝ) := by
              have hp0_eq : p0 = ν.map γ0 := by
                simp only [p0, joint0, PMF.map_comp, Function.comp_def]
              rw [hp0_eq, sum_map_mul]
            rw [← h2]
            refine h1.trans (Finset.sum_congr rfl fun p _ => ?_)
            rw [hnextOf_eq]
    calc
      conditionalEntropy
          (ν.map fun p => (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) 0,
            t.boundedMessagesWith bound hbound p.1 p.2 0)) +
          ∑ j : Fin k, conditionalEntropy
            (ν.map fun p =>
              (tuplePrefix (t.boundedTranscriptWith bound hbound p.1 p.2) j.succ,
                t.boundedMessagesWith bound hbound p.1 p.2 j.succ))
        ≤ ∑ p, (ν p).toReal * ((tr.transcript (p.1 0)).length : ℝ) +
            ∑ p, (ν p).toReal *
              (((tr.run (p.1 0)) (p.2 0)).commAt (tailIn p).1 (tailIn p).2 : ℝ) :=
          add_le_add h0 hrest
      _ = ∑ p, (ν p).toReal * (t.commAt p.1 p.2 : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [commAt, Nat.cast_add, mul_add]
          rfl

/-- Kraft–Gibbs protocol entropy bound: for any deterministic (possibly non-oblivious) blackboard
protocol `π` and any input distribution `ν`, the sum of conditional message entropies is at most
the expected total communication cost. -/
theorem sum_condEntropy_msg_le_expect_commAt {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (ν : PMF ((∀ i, X i) × (∀ i, Rev i))) :
    ∑ i : Fin k, conditionalEntropy
      (ν.map fun p => (tuplePrefix (π.boundedTranscript p.1 p.2) i,
        π.boundedMessages p.1 p.2 i)) ≤
      ∑ p : (∀ i, X i) × (∀ i, Rev i), (ν p).toReal * (π.commAt p.1 p.2 : ℝ) :=
  sum_condEntropy_msg_le_expect_commAt_aux π.worstCaseCost π le_rfl ν

/-- For any deterministic blackboard protocol `π`, the sum of conditional message entropies is at
most `π.worstCaseCost`. -/
theorem sum_condEntropy_msg_le_cost {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (π : BlackboardProtocol k X Rev) (ν : PMF ((∀ i, X i) × (∀ i, Rev i))) :
    ∑ i : Fin k, conditionalEntropy
      (ν.map fun p => (tuplePrefix (π.boundedTranscript p.1 p.2) i,
        π.boundedMessages p.1 p.2 i)) ≤ (π.worstCaseCost : ℝ) := by
  refine (π.sum_condEntropy_msg_le_expect_commAt ν).trans ?_
  exact sum_mul_le ν (fun p => (π.commAt p.1 p.2 : ℝ)) (π.worstCaseCost : ℝ)
    fun p => Nat.cast_le.mpr (π.commAt_le_worstCaseCost p.1 p.2)

end BlackboardProtocol

/-- `BlackboardProtocol` as a `Cslib.RandomizedCost` model. -/
noncomputable def blackboardRandomizedCost (k : ℕ) (X : Fin k → Type u) (Rev : Fin k → Type v)
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)] :
    RandomizedCost (BlackboardProtocol k X Rev) ((∀ i, X i) × (∀ i, Rev i)) Bool where
  eval π p := π.eval p.1 p.2
  cost π := π.worstCaseCost

/-- Public-coin randomized blackboard communication complexity of a partial relation `R` on promise
set `A` with error probability at most `δ`. -/
noncomputable def randCommComplexity {k : ℕ} {X : Fin k → Type u} {Rev : Fin k → Type v}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    (δ : ℝ) (R : ((∀ i, X i) × (∀ i, Rev i)) → Bool → Prop)
    (A : Set ((∀ i, X i) × (∀ i, Rev i))) : ℕ∞ :=
  (blackboardRandomizedCost k X Rev).ecomplexity δ R A

/-- A randomized blackboard protocol equipped with both public coins and per-player private
coins. -/
structure PrivatePublicProtocol (k : ℕ) (X : Fin k → Type u) (Rev : Fin k → Type v)
    (Coins : Fin k → Type w) [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)] where
  /-- Public-coin distribution over deterministic protocols reading private coins. -/
  pub : PMF (BlackboardProtocol k (fun i => X i × Coins i) Rev)

/-- Convert a private-plus-public coin protocol into an equivalent public-coin protocol. -/
noncomputable def PrivatePublicProtocol.toPublicCoin {k : ℕ} {X : Fin k → Type u}
    {Rev : Fin k → Type v} {Coins : Fin k → Type w}
    [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)]
    (P : PrivatePublicProtocol k X Rev Coins) :
    PMF (BlackboardProtocol k X Rev) :=
  P.pub.bind fun π =>
    (uniformOfFintype (∀ i, Coins i)).map fun c =>
      π.comap (fun i x => (x, c i)) (fun _ r => r)

/-- Error probability of a private-plus-public coin protocol on input `(x, r)`. -/
noncomputable def PrivatePublicProtocol.errorProb {k : ℕ} {X : Fin k → Type u}
    {Rev : Fin k → Type v} {Coins : Fin k → Type w}
    [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)]
    (P : PrivatePublicProtocol k X Rev Coins)
    (R : ((∀ i, X i) × (∀ i, Rev i)) → Bool → Prop)
    (p : (∀ i, X i) × (∀ i, Rev i)) : ℝ :=
  ((P.pub.bind fun π => (uniformOfFintype (∀ i, Coins i)).map fun c =>
    π.eval (fun i => (p.1 i, c i)) p.2).toOuterMeasure { b | ¬R p b }).toReal

theorem PrivatePublicProtocol.errorProb_toPublicCoin {k : ℕ} {X : Fin k → Type u}
    {Rev : Fin k → Type v} {Coins : Fin k → Type w}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)]
    (P : PrivatePublicProtocol k X Rev Coins)
    (R : ((∀ i, X i) × (∀ i, Rev i)) → Bool → Prop)
    (p : (∀ i, X i) × (∀ i, Rev i)) :
    (blackboardRandomizedCost k X Rev).errorProb P.toPublicCoin R p = P.errorProb R p := by
  simp only [RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb,
    PrivatePublicProtocol.errorProb, blackboardRandomizedCost, PrivatePublicProtocol.toPublicCoin]
  have hmap :
      (P.pub.bind fun π => (uniformOfFintype (∀ i, Coins i)).map fun c =>
        π.comap (fun i x => (x, c i)) (fun _ r => r)).map (fun π => π.eval p.1 p.2) =
      P.pub.bind fun π => (uniformOfFintype (∀ i, Coins i)).map fun c =>
        π.eval (fun i => (p.1 i, c i)) p.2 := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, BlackboardProtocol.eval_comap]
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  rfl

theorem PrivatePublicProtocol.maxCost_toPublicCoin_le {k : ℕ} {X : Fin k → Type u}
    {Rev : Fin k → Type v} {Coins : Fin k → Type w}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Rev i)]
    [∀ i, Fintype (Coins i)] [∀ i, Nonempty (Coins i)]
    (P : PrivatePublicProtocol k X Rev Coins) :
    maxCost (blackboardRandomizedCost k X Rev).cost P.toPublicCoin ≤
      maxCost (blackboardRandomizedCost k (fun i => X i × Coins i) Rev).cost P.pub := by
  refine maxCost_le_iff.mpr fun π' hπ' => ?_
  obtain ⟨π, hπ, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hπ'
  obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  have hle : (π.comap (fun i x => (x, c i)) (fun _ r => r)).worstCaseCost ≤ π.worstCaseCost := by
    rw [BlackboardProtocol.worstCaseCost_le_iff]
    intro x r
    rw [BlackboardProtocol.commAt_comap]
    exact π.commAt_le_worstCaseCost (fun i => (x i, c i)) r
  exact (Nat.cast_le.mpr hle).trans (le_maxCost hπ)

end CslibFrontier.Computability.Communication.Blackboard
