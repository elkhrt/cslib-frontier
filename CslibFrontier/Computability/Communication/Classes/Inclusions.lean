/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Classes.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural inclusions across communication complexity classes

This module establishes constructive inclusions and protocol compilers across the communication
complexity hierarchy defined in `CslibFrontier.Computability.Communication.Classes.Defs`:

* Deterministic and nondeterministic chain:
  `P^cc ⊆ UP^cc ⊆ FewP_a^cc ⊆ NP^cc`, `UP^cc ⊆ US^cc ∩ ⊕P^cc`, `NP^cc ∪ coNP^cc ⊆ DP^cc`,
  `US^cc ⊆ DP^cc`, `NP^cc ∪ coNP^cc ⊆ P^{NP[1],cc} ⊆ ZPP^{NP[1],cc}`.
* Total-function collapse: `(NP^cc ∩ coNP^cc) = P^cc` on total Boolean functions with explicit
  depth bound `(k₀ + 1) * (k₁ + 2)`.
* Randomized, interactive proof, and small-probability chain:
  `P^cc ⊆ ZPP^cc ⊆ RP^cc ∩ coRP^cc`, amplified `RP^cc ⊆ BPP^cc ∩ MA^cc`, `NP^cc ⊆ MA^cc`,
  `NP^cc ∪ BPP^cc ⊆ AM^cc`, amplified `MA^cc ⊆ AM^cc`, `NP^cc ∪ RP^cc ∪ BPP^cc ⊆ SBP^cc`,
  amplified `MA^cc ⊆ SBP^cc`, gap amplification for `SBP^cc`, `SBP^cc ⊆ PostBPP^cc`, and
  `PP^cc ⊆ UPP_□^cc`.
* Postselection, single-oracle, and symmetric-alternation inclusions:
  `ZPP^{NP[1],cc} ⊆ PostBPP^cc ⊆ UPostBPP_□^cc`, `DP^cc ⊆ UPostBPP_□^cc`,
  `P^{NP[1],cc} ⊆ S_2^cc`, `MA^cc ⊆ S_2^cc` (and `BPP^cc ⊆ S_2^cc`), and
  `BPP^cc ⊆ ZPP^{NP[1],cc}`.
* Total functional search (`TFNP^cc`) and pullback closure:
  `P^cc ⊆ TFNP^cc`, `(NP^cc ∩ coNP^cc) ↔ TFNP^cc` for total Boolean functions, and closure of
  core classes under local input preprocessing (`comap`).

## Main definitions

* `Cslib.Communication.Classes.detToRectFamily`: leaf-partition compiler `P^cc → UP^cc`.
* `Cslib.Communication.Classes.usToDPProtocol`: pairwise-intersection compiler `US^cc → DP^cc`.
* `Cslib.Communication.Classes.totalNPInterCoNPProto`: iterative rectangle-elimination protocol
  for total functions in `NP^cc ∩ coNP^cc`.
* `Cslib.Communication.Classes.postBPPToLabeledRects`,
  `Cslib.Communication.Classes.dpToUPostBPPRects`: normal-form compilers into `UPostBPP_□^cc`.
* `Cslib.Communication.Classes.pNP1ToS2P`, `Cslib.Communication.Classes.maToS2P`: compilers into
  symmetric alternation `S_2^cc`.
* `Cslib.Communication.Classes.bppToZPPNP1`: shift-based zero-error oracle compiler
  `BPP^cc → ZPP^{NP[1],cc}`.

## Main results

* `Cslib.Communication.Classes.det_to_up`, `Cslib.Communication.Classes.us_to_dp`,
  `Cslib.Communication.Classes.total_np_inter_conp_to_det`.
* `Cslib.Communication.Classes.np_to_am`, `Cslib.Communication.Classes.bpp_to_am`,
  `Cslib.Communication.Classes.ma_to_am_of_small_error`.
* `Cslib.Communication.Classes.np_to_sbp`, `Cslib.Communication.Classes.rp_to_sbp`,
  `Cslib.Communication.Classes.bpp_to_sbp`, `Cslib.Communication.Classes.sbp_and_amplify`,
  `Cslib.Communication.Classes.sbp_to_postBPP`.
* `Cslib.Communication.Classes.zppNP1_to_postBPP`,
  `Cslib.Communication.Classes.postBPP_to_upostBPPRect`,
  `Cslib.Communication.Classes.dp_to_upostBPPRect`,
  `Cslib.Communication.Classes.pNP1_to_s2p`, `Cslib.Communication.Classes.ma_to_s2p`,
  `Cslib.Communication.Classes.bpp_to_zppNP1`.
* `Cslib.Communication.Classes.det_to_tfnp`, `Cslib.Communication.Classes.np_inter_conp_to_tfnp`,
  `Cslib.Communication.Classes.tfnp_to_np_and_conp`.
-/

@[expose] public section

namespace Cslib.Communication.Classes

open scoped BigOperators
open Cslib.Communication

/-! ## Protocol combinators and leaf rectangles -/

/-- Protocol letting Alice transmit a `k`-bit index `choose x : Fin (2 ^ k)` in `k` bits. -/
def sendFinAlice {X Y α : Type} : (k : ℕ) → (X → Fin (2 ^ k)) →
    (Fin (2 ^ k) → Protocol X Y α) → Protocol X Y α
  | 0, _, cont => cont ⟨0, by decide⟩
  | k + 1, choose, cont =>
      .alice (fun x => decide (2 ^ k ≤ (choose x).val))
        (sendFinAlice k (fun x =>
          if h : (choose x).val < 2 ^ k then ⟨(choose x).val, h⟩ else ⟨0, Nat.two_pow_pos k⟩)
          (fun w => cont ⟨w.val,
            lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩))
        (sendFinAlice k (fun x =>
          if h : 2 ^ k ≤ (choose x).val then
            ⟨(choose x).val - 2 ^ k, by
              have hc := (choose x).isLt
              have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
              omega⟩
          else ⟨0, Nat.two_pow_pos k⟩)
          (fun w => cont ⟨w.val + 2 ^ k, by
            have hw := w.isLt
            have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
            omega⟩))

theorem run_sendFinAlice {X Y α : Type} (k : ℕ) (choose : X → Fin (2 ^ k))
    (cont : Fin (2 ^ k) → Protocol X Y α) (x : X) (y : Y) :
    (sendFinAlice k choose cont).run x y = (cont (choose x)).run x y := by
  induction k with
  | zero =>
    have h0 : choose x = ⟨0, by decide⟩ := Fin.ext (by have := (choose x).isLt; omega)
    rw [h0]
    rfl
  | succ k ih =>
    rw [sendFinAlice, Protocol.run_alice]
    by_cases hge : 2 ^ k ≤ (choose x).val
    · rw [decide_eq_true hge, Bool.cond_true, ih]
      refine congrArg (fun z => (cont z).run x y) ?_
      ext
      simp [hge, Nat.sub_add_cancel hge]
    · have hlt : (choose x).val < 2 ^ k := by omega
      rw [decide_eq_false hge, Bool.cond_false, ih]
      refine congrArg (fun z => (cont z).run x y) ?_
      ext
      simp [hlt]

theorem depth_sendFinAlice_le {X Y α : Type} (k : ℕ) (choose : X → Fin (2 ^ k))
    (cont : Fin (2 ^ k) → Protocol X Y α) {d : ℕ} (hd : ∀ w, (cont w).depth ≤ d) :
    (sendFinAlice k choose cont).depth ≤ k + d := by
  induction k with
  | zero => simpa [sendFinAlice] using hd ⟨0, by decide⟩
  | succ k ih =>
    rw [sendFinAlice, Protocol.depth_alice]
    have h0 := ih
      (fun x => if h : (choose x).val < 2 ^ k then ⟨(choose x).val, h⟩ else ⟨0, Nat.two_pow_pos k⟩)
      (fun w => cont ⟨w.val, lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩)
      (fun _ => hd _)
    have h1 := ih
      (fun x => if h : 2 ^ k ≤ (choose x).val then
        ⟨(choose x).val - 2 ^ k, by
          have hc := (choose x).isLt
          have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          omega⟩
      else ⟨0, Nat.two_pow_pos k⟩)
      (fun w => cont ⟨w.val + 2 ^ k, by
        have hw := w.isLt
        have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        omega⟩)
      (fun _ => hd _)
    omega

/-- Protocol letting Bob transmit a `k`-bit index `choose y : Fin (2 ^ k)` in `k` bits. -/
def sendFinBob {X Y α : Type} : (k : ℕ) → (Y → Fin (2 ^ k)) →
    (Fin (2 ^ k) → Protocol X Y α) → Protocol X Y α
  | 0, _, cont => cont ⟨0, by decide⟩
  | k + 1, choose, cont =>
      .bob (fun y => decide (2 ^ k ≤ (choose y).val))
        (sendFinBob k (fun y =>
          if h : (choose y).val < 2 ^ k then ⟨(choose y).val, h⟩ else ⟨0, Nat.two_pow_pos k⟩)
          (fun w => cont ⟨w.val,
            lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩))
        (sendFinBob k (fun y =>
          if h : 2 ^ k ≤ (choose y).val then
            ⟨(choose y).val - 2 ^ k, by
              have hc := (choose y).isLt
              have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
              omega⟩
          else ⟨0, Nat.two_pow_pos k⟩)
          (fun w => cont ⟨w.val + 2 ^ k, by
            have hw := w.isLt
            have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
            omega⟩))

theorem run_sendFinBob {X Y α : Type} (k : ℕ) (choose : Y → Fin (2 ^ k))
    (cont : Fin (2 ^ k) → Protocol X Y α) (x : X) (y : Y) :
    (sendFinBob k choose cont).run x y = (cont (choose y)).run x y := by
  induction k with
  | zero =>
    have h0 : choose y = ⟨0, by decide⟩ := Fin.ext (by have := (choose y).isLt; omega)
    rw [h0]
    rfl
  | succ k ih =>
    rw [sendFinBob, Protocol.run_bob]
    by_cases hge : 2 ^ k ≤ (choose y).val
    · rw [decide_eq_true hge, Bool.cond_true, ih]
      refine congrArg (fun z => (cont z).run x y) ?_
      ext
      simp [hge, Nat.sub_add_cancel hge]
    · have hlt : (choose y).val < 2 ^ k := by omega
      rw [decide_eq_false hge, Bool.cond_false, ih]
      refine congrArg (fun z => (cont z).run x y) ?_
      ext
      simp [hlt]

theorem depth_sendFinBob_le {X Y α : Type} (k : ℕ) (choose : Y → Fin (2 ^ k))
    (cont : Fin (2 ^ k) → Protocol X Y α) {d : ℕ} (hd : ∀ w, (cont w).depth ≤ d) :
    (sendFinBob k choose cont).depth ≤ k + d := by
  induction k with
  | zero => simpa [sendFinBob] using hd ⟨0, by decide⟩
  | succ k ih =>
    rw [sendFinBob, Protocol.depth_bob]
    have h0 := ih
      (fun y => if h : (choose y).val < 2 ^ k then ⟨(choose y).val, h⟩ else ⟨0, Nat.two_pow_pos k⟩)
      (fun w => cont ⟨w.val, lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩)
      (fun _ => hd _)
    have h1 := ih
      (fun y => if h : 2 ^ k ≤ (choose y).val then
        ⟨(choose y).val - 2 ^ k, by
          have hc := (choose y).isLt
          have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
          omega⟩
      else ⟨0, Nat.two_pow_pos k⟩)
      (fun w => cont ⟨w.val + 2 ^ k, by
        have hw := w.isLt
        have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
        omega⟩)
      (fun _ => hd _)
    omega

/-- Sequential OR of `t` deterministic Boolean protocols (`depth ≤ t * c`). -/
def detSeqOr {X Y : Type} : (t : ℕ) → (Fin t → Protocol X Y Bool) → Protocol X Y Bool
  | 0, _ => .output false
  | t + 1, f => (f ⟨0, Nat.succ_pos t⟩).bind fun b =>
      if b then .output true else detSeqOr t (fun j => f j.succ)

theorem run_detSeqOr {X Y : Type} (t : ℕ) (f : Fin t → Protocol X Y Bool) (x : X) (y : Y) :
    (detSeqOr t f).run x y = decide (∃ i : Fin t, (f i).run x y = true) := by
  induction t with
  | zero => simp [detSeqOr]
  | succ t ih =>
    unfold detSeqOr
    rw [Protocol.run_bind]
    cases h0 : (f ⟨0, Nat.succ_pos t⟩).run x y
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hex : ∃ j : Fin t, (f j.succ).run x y = true
      · have hex' : ∃ i : Fin (t + 1), (f i).run x y = true := by
          rcases hex with ⟨j, hj⟩; exact ⟨j.succ, hj⟩
        simp [hex, hex']
      · have hno : ¬∃ i : Fin (t + 1), (f i).run x y = true := by
          rintro ⟨i, hi⟩
          refine Fin.cases ?_ ?_ i hi
          · change (f ⟨0, Nat.succ_pos t⟩).run x y = true → False
            rw [h0]; exact Bool.noConfusion
          · intro j hj; exact hex ⟨j, hj⟩
        simp [hex, hno]
    · have hex : ∃ i : Fin (t + 1), (f i).run x y = true := ⟨⟨0, Nat.succ_pos t⟩, h0⟩
      simp [hex]

theorem depth_detSeqOr_le {X Y : Type} (t : ℕ) (f : Fin t → Protocol X Y Bool) {c : ℕ}
    (hc : ∀ i, (f i).depth ≤ c) :
    (detSeqOr t f).depth ≤ t * c := by
  induction t with
  | zero => simp [detSeqOr]
  | succ t ih =>
    unfold detSeqOr
    refine le_trans (Protocol.depth_bind_le (d := t * c) fun b => ?_) ?_
    · split_ifs
      · simp
      · exact ih (fun j => f j.succ) (fun j => hc j.succ)
    · have h0 := hc ⟨0, Nat.succ_pos t⟩
      have hm : (t + 1) * c = c + t * c := by ring
      rw [hm]; omega

/-- Sequential AND of `t` deterministic Boolean protocols (`depth ≤ t * c`). -/
def detSeqAnd {X Y : Type} : (t : ℕ) → (Fin t → Protocol X Y Bool) → Protocol X Y Bool
  | 0, _ => .output true
  | t + 1, f => (f ⟨0, Nat.succ_pos t⟩).bind fun b =>
      if b then detSeqAnd t (fun j => f j.succ) else .output false

theorem run_detSeqAnd {X Y : Type} (t : ℕ) (f : Fin t → Protocol X Y Bool) (x : X) (y : Y) :
    (detSeqAnd t f).run x y = decide (∀ i : Fin t, (f i).run x y = true) := by
  induction t with
  | zero => simp [detSeqAnd]
  | succ t ih =>
    unfold detSeqAnd
    rw [Protocol.run_bind]
    cases h0 : (f ⟨0, Nat.succ_pos t⟩).run x y
    · have hnot : ¬∀ i : Fin (t + 1), (f i).run x y = true := fun hall => by
        have := hall ⟨0, Nat.succ_pos t⟩; rw [h0] at this; cases this
      simp [hnot]
    · simp only [↓reduceIte, ih]
      by_cases hall : ∀ j : Fin t, (f j.succ).run x y = true
      · have hall' : ∀ i : Fin (t + 1), (f i).run x y = true := fun i => Fin.cases h0 hall i
        simp [hall, hall']
      · have hnot : ¬∀ i : Fin (t + 1), (f i).run x y = true := fun h => hall fun j => h j.succ
        simp [hall, hnot]

theorem depth_detSeqAnd_le {X Y : Type} (t : ℕ) (f : Fin t → Protocol X Y Bool) {c : ℕ}
    (hc : ∀ i, (f i).depth ≤ c) :
    (detSeqAnd t f).depth ≤ t * c := by
  induction t with
  | zero => simp [detSeqAnd]
  | succ t ih =>
    unfold detSeqAnd
    refine le_trans (Protocol.depth_bind_le (d := t * c) fun b => ?_) ?_
    · split_ifs
      · exact ih (fun j => f j.succ) (fun j => hc j.succ)
      · simp
    · have h0 := hc ⟨0, Nat.succ_pos t⟩
      have hm : (t + 1) * c = c + t * c := by ring
      rw [hm]; omega

/-- Finite intersection of `t` combinatorial rectangles over `X × Y`. -/
def interRectFin {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    {t : ℕ} → (Fin t → CommRect X Y) → CommRect X Y
  | 0, _ => CommRect.univ X Y
  | _ + 1, f => (f ⟨0, Nat.succ_pos _⟩).inter (interRectFin (fun j => f j.succ))

theorem mem_interRectFin_iff {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {t : ℕ} (f : Fin t → CommRect X Y) (x : X) (y : Y) :
    (interRectFin f).mem x y = true ↔ ∀ i : Fin t, (f i).mem x y = true := by
  induction t with
  | zero => simp [interRectFin, CommRect.univ, CommRect.mem]
  | succ t ih =>
    simp only [interRectFin, CommRect.mem_inter, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h0, hs⟩ i => Fin.cases h0 hs i,
      fun h => ⟨h ⟨0, Nat.succ_pos t⟩, fun j => h j.succ⟩⟩

/-- Leaf witness rectangle: returns `protocolLeafRect P ℓ` when `idx` names a leaf `ℓ` of `P`
with `P.leafOutput ℓ = target`, and `CommRect.empty X Y` otherwise. -/
noncomputable def leafWitnessRect {X Y : Type} [Fintype X] [Fintype Y]
    (P : Protocol X Y Bool) (idx : ℕ) (target : Bool) : CommRect X Y :=
  if h : idx < P.leafCount then
    let ℓ : Fin P.leafCount := ⟨idx, h⟩
    if P.leafOutput ℓ = target then protocolLeafRect P ℓ else CommRect.empty X Y
  else
    CommRect.empty X Y

theorem mem_leafWitnessRect_iff {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (P : Protocol X Y Bool) (idx : ℕ) (target : Bool) (x : X) (y : Y) :
    (leafWitnessRect P idx target).mem x y = true ↔
      idx = (P.leaf x y).val ∧ P.run x y = target := by
  unfold leafWitnessRect
  by_cases h : idx < P.leafCount
  · simp only [h, ↓reduceDIte]
    by_cases hv : P.leafOutput ⟨idx, h⟩ = target
    · simp only [hv, ↓reduceIte, mem_protocolLeafRect_iff]
      constructor
      · intro heq
        have h1 : idx = (P.leaf x y).val := (congrArg Fin.val heq).symm
        have h2 : P.run x y = target := by
          rw [Protocol.run_eq_leafOutput_leaf, heq]
          exact hv
        exact ⟨h1, h2⟩
      · rintro ⟨rfl, _⟩
        exact Fin.eta _ _
    · simp only [hv, ↓reduceIte, CommRect.empty, CommRect.mem, Finset.notMem_empty, decide_false,
        Bool.and_self, Bool.false_eq_true, false_iff, not_and]
      rintro rfl hev
      rw [Protocol.run_eq_leafOutput_leaf] at hev
      exact hv hev
  · simp only [h, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty, decide_false,
      Bool.and_self, Bool.false_eq_true, false_iff, not_and]
    rintro rfl
    exact absurd (P.leaf x y).isLt h

/-! ## Deterministic, unambiguous, parity, and difference inclusions -/

/-- Leaf-partition compiler `P^cc → UP^cc`: retains the `true`-output leaf rectangles of a
deterministic protocol `P` of depth `P.depth`. -/
noncomputable def detToRectFamily {X Y : Type} [Fintype X] [Fintype Y]
    (P : Protocol X Y Bool) : RectFamily X Y P.depth where
  rects := fun w =>
    if h : w.val < P.leafCount then
      let ℓ : Fin P.leafCount := ⟨w.val, h⟩
      if P.leafOutput ℓ then protocolLeafRect P ℓ else CommRect.empty X Y
    else
      CommRect.empty X Y

/-- **`P^cc ⊆ UP^cc`**: any deterministic protocol `P` compiles into an unambiguous rectangle
cover of cost `P.depth`. -/
theorem det_to_up {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {P : Protocol X Y Bool} {F : CommProb X Y} (hP : ComputesDet P F) :
    ComputesUP (detToRectFamily P) F := by
  intro x y hdom
  have heval := hP x y hdom
  let ℓ₀ := P.leaf x y
  have hlt : ℓ₀.val < 2 ^ P.depth :=
    lt_of_lt_of_le ℓ₀.isLt (Protocol.leafCount_le_two_pow_depth P)
  let w₀ : Fin (2 ^ P.depth) := ⟨ℓ₀.val, hlt⟩
  have hmem_iff : ∀ w : Fin (2 ^ P.depth),
      ((detToRectFamily P).rects w).mem x y = true ↔ (w = w₀ ∧ P.run x y = true) := by
    intro w
    dsimp only [detToRectFamily]
    by_cases hw : w.val < P.leafCount
    · simp only [hw, ↓reduceDIte]
      by_cases hval : P.leafOutput ⟨w.val, hw⟩ = true
      · simp only [hval, ↓reduceIte, mem_protocolLeafRect_iff]
        constructor
        · intro heq
          have hw_eq : w = w₀ := Fin.ext (congrArg Fin.val heq).symm
          have hp : P.run x y = true := by
            rw [Protocol.run_eq_leafOutput_leaf, heq]; exact hval
          exact ⟨hw_eq, hp⟩
        · rintro ⟨rfl, _⟩
          exact Fin.eta _ _
      · simp only [hval, ↓reduceIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
          decide_false, Bool.and_self, Bool.false_eq_true, false_iff, not_and]
        rintro rfl hev
        rw [Protocol.run_eq_leafOutput_leaf] at hev
        exact hval hev
    · simp only [hw, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
        decide_false, Bool.and_self, Bool.false_eq_true, false_iff, not_and]
      rintro rfl
      exact absurd ℓ₀.isLt hw
  rw [← heval]
  cases hp : P.run x y
  · simp only [Bool.false_eq_true, ↓reduceIte, RectFamily.hitCount, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
    intro w hm
    have := (hmem_iff w).mp hm
    simp [hp] at this
  · simp only [↓reduceIte, RectFamily.hitCount]
    have hsingleton : (Finset.univ.filter fun w => ((detToRectFamily P).rects w).mem x y = true) =
        {w₀} := by
      ext w
      simp [hmem_iff, hp]
    rw [hsingleton, Finset.card_singleton]

/-- **`UP^cc ⊆ FewP_a^cc`** for every ambiguity bound `1 ≤ a`. -/
theorem up_to_fewP {X Y : Type} [DecidableEq X] [DecidableEq Y] {a k : ℕ} (ha : 1 ≤ a)
    {PiFam : RectFamily X Y k} {F : CommProb X Y} (hPiFam : ComputesUP PiFam F) :
    ComputesFewP a PiFam F := by
  intro x y hdom
  have h := hPiFam x y hdom
  cases hF : F.val x y <;> simp [hF] at h ⊢ <;> omega

/-- Monotonicity of `FewP_a^cc` in the ambiguity bound `a ≤ b`. -/
theorem fewP_mono {X Y : Type} [DecidableEq X] [DecidableEq Y] {a b k : ℕ} (hab : a ≤ b)
    {PiFam : RectFamily X Y k} {F : CommProb X Y} (hPiFam : ComputesFewP a PiFam F) :
    ComputesFewP b PiFam F := by
  intro x y hdom
  have h := hPiFam x y hdom
  cases hF : F.val x y <;> simp [hF] at h ⊢ <;> omega

/-- **`FewP_a^cc ⊆ NP^cc`** with exact sharpness `FewP_{2^k}^cc ↔ NP^cc` and vacuity boundary at
`a = 0`. -/
theorem fewP_to_np_and_sharpness {X Y : Type} [DecidableEq X] [DecidableEq Y] {a k : ℕ}
    (PiFam : RectFamily X Y k) (F : CommProb X Y) :
    (ComputesFewP a PiFam F → ComputesNP PiFam F) ∧
    (ComputesFewP (2 ^ k) PiFam F ↔ ComputesNP PiFam F) ∧
    ((∃ x y, F.dom x y = true ∧ F.val x y = true) → ¬ComputesFewP 0 PiFam F) := by
  have hto : ∀ b, ComputesFewP b PiFam F → ComputesNP PiFam F := by
    intro b hPiFam x y hdom
    have h := hPiFam x y hdom
    cases hF : F.val x y <;> simp [hF] at h ⊢ <;> omega
  refine ⟨hto a, ⟨hto (2 ^ k), fun hNP x y hdom => ?_⟩, ?_⟩
  · have h := hNP x y hdom
    have hle : PiFam.hitCount x y ≤ 2 ^ k := by
      calc
        PiFam.hitCount x y ≤ (Finset.univ : Finset (Fin (2 ^ k))).card := Finset.card_filter_le _ _
        _ = 2 ^ k := by simp
    cases hF : F.val x y <;> simp [hF] at h ⊢ <;> omega
  · rintro ⟨x, y, hdom, hval⟩ h0
    have h := h0 x y hdom
    simp [hval] at h
    omega

/-- **`UP^cc ⊆ US^cc ∩ ⊕P^cc`**. -/
theorem up_to_us_and_parityP {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    {PiFam : RectFamily X Y k} {F : CommProb X Y} (hPiFam : ComputesUP PiFam F) :
    ComputesUS PiFam F ∧ ComputesParityP PiFam F := by
  refine ⟨fun x y hdom => ?_, fun x y hdom => ?_⟩
  · have h := hPiFam x y hdom
    cases hF : F.val x y <;> simp [hF] at h ⊢ <;> omega
  · have h := hPiFam x y hdom
    cases hF : F.val x y <;> simp [hF] at h ⊢ <;> omega

/-- **`NP^cc ∪ coNP^cc ⊆ DP^cc`**. -/
theorem np_and_conp_to_dp {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {k : ℕ} (PiFam : RectFamily X Y k) (F : CommProb X Y) :
    (ComputesNP PiFam F →
      ComputesDP ⟨PiFam, ⟨fun _ => CommRect.empty X Y⟩⟩ F) ∧
    (ComputesCoNP PiFam F →
      ComputesDP ⟨⟨fun _ => CommRect.univ X Y⟩, PiFam⟩ F) := by
  have hempty : ∀ x y, (⟨fun _ => CommRect.empty X Y⟩ : RectFamily X Y k).hitCount x y = 0 := by
    intro x y
    simp [RectFamily.hitCount, CommRect.empty, CommRect.mem]
  have huniv : ∀ x y, 1 ≤ (⟨fun _ => CommRect.univ X Y⟩ : RectFamily X Y k).hitCount x y := by
    intro x y
    have hmem : (⟨0, Nat.two_pow_pos k⟩ : Fin (2 ^ k)) ∈ Finset.univ.filter
        (fun _ : Fin (2 ^ k) => (CommRect.univ X Y).mem x y = true) := by
      simp [CommRect.univ, CommRect.mem]
    exact Finset.card_pos.mpr ⟨⟨0, Nat.two_pow_pos k⟩, hmem⟩
  refine ⟨fun hNP x y hdom => ?_, fun hCo x y hdom => ?_⟩
  · simp [DPProtocol.eval, hempty, hNP x y hdom]
  · have h := hCo x y hdom
    simp only [CommProb.neg] at h
    have hu := huniv x y
    cases hF : F.val x y <;> simp [DPProtocol.eval, hu, hF] at h ⊢ <;> omega

/-- Pairwise-intersection compiler `US^cc → DP^cc` at cost `2 * k`: checks `hitCount ≥ 1` while
excluding all pairwise intersections `R_{w₁} ∩ R_{w₂}` with `w₁ < w₂`. -/
def usToDPProtocol {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) : DPProtocol X Y (2 * k) where
  pos := ⟨fun u =>
    if h : u.val < 2 ^ k then PiFam.rects ⟨u.val, h⟩ else CommRect.empty X Y⟩
  neg := ⟨fun u =>
    let w₁ : Fin (2 ^ k) := ⟨u.val / 2 ^ k, by
      have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [Nat.mul_comm 2 k, pow_mul, sq]
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt hpow)⟩
    let w₂ : Fin (2 ^ k) := ⟨u.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    if w₁.val < w₂.val then (PiFam.rects w₁).inter (PiFam.rects w₂) else CommRect.empty X Y⟩

/-- **`US^cc ⊆ DP^cc`** at cost `2 * k`. -/
theorem us_to_dp {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    {PiFam : RectFamily X Y k} {F : CommProb X Y} (hPiFam : ComputesUS PiFam F) :
    ComputesDP (usToDPProtocol PiFam) F := by
  intro x y hdom
  have hUS := hPiFam x y hdom
  have hpow : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos_iff : 1 ≤ (usToDPProtocol PiFam).pos.hitCount x y ↔ 1 ≤ PiFam.hitCount x y := by
    simp only [RectFamily.hitCount, Finset.one_le_card]
    constructor
    · rintro ⟨u, hu⟩
      have hm := (Finset.mem_filter.mp hu).2
      dsimp only [usToDPProtocol] at hm
      by_cases hlt : u.val < 2 ^ k
      · simp only [hlt, ↓reduceDIte] at hm
        exact ⟨⟨u.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
          decide_false, Bool.and_self, Bool.false_eq_true] at hm
    · rintro ⟨w, hw⟩
      have hm := (Finset.mem_filter.mp hw).2
      refine ⟨⟨w.val, lt_of_lt_of_le w.isLt hpow⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      dsimp only [usToDPProtocol]
      simp only [w.isLt, ↓reduceDIte]
      exact hm
  have hneg_iff : (usToDPProtocol PiFam).neg.hitCount x y = 0 ↔ PiFam.hitCount x y ≤ 1 := by
    simp only [RectFamily.hitCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
      Finset.mem_univ, forall_true_left, Finset.card_le_one_iff]
    constructor
    · intro hno a b ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_contra hne
      have hlt_or : a.val < b.val ∨ b.val < a.val := by
        have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
        omega
      have hmul : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [Nat.mul_comm 2 k, pow_mul, sq]
      rcases hlt_or with hab | hba
      · let idx := a.val * 2 ^ k + b.val
        have hidx : idx < 2 ^ (2 * k) := by
          rw [hmul]
          have ha1 : a.val + 1 ≤ 2 ^ k := a.isLt
          calc
            a.val * 2 ^ k + b.val < a.val * 2 ^ k + 2 ^ k := by omega
            _ = (a.val + 1) * 2 ^ k := by ring
            _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ ha1
        have hdiv : idx / 2 ^ k = a.val := by
          dsimp only [idx]
          have hb_lt := b.isLt
          have hpos_k : 0 < 2 ^ k := Nat.two_pow_pos k
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_k, Nat.div_eq_of_lt hb_lt, zero_add]
        have hmod : idx % 2 ^ k = b.val := by
          dsimp only [idx]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
        have hmem : ((usToDPProtocol PiFam).neg.rects ⟨idx, hidx⟩).mem x y = true := by
          simp only [usToDPProtocol, hdiv, hmod, hab, ↓reduceIte, CommRect.mem_inter, ha, hb,
            Bool.and_self]
        exact hno hmem
      · let idx := b.val * 2 ^ k + a.val
        have hidx : idx < 2 ^ (2 * k) := by
          rw [hmul]
          have hb1 : b.val + 1 ≤ 2 ^ k := b.isLt
          calc
            b.val * 2 ^ k + a.val < b.val * 2 ^ k + 2 ^ k := by omega
            _ = (b.val + 1) * 2 ^ k := by ring
            _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hb1
        have hdiv : idx / 2 ^ k = b.val := by
          dsimp only [idx]
          have ha_lt := a.isLt
          have hpos_k : 0 < 2 ^ k := Nat.two_pow_pos k
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_k, Nat.div_eq_of_lt ha_lt, zero_add]
        have hmod : idx % 2 ^ k = a.val := by
          dsimp only [idx]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
        have hmem : ((usToDPProtocol PiFam).neg.rects ⟨idx, hidx⟩).mem x y = true := by
          simp only [usToDPProtocol, hdiv, hmod, hba, ↓reduceIte, CommRect.mem_inter, hb, ha,
            Bool.and_self]
        exact hno hmem
    · intro hle1 u hm
      dsimp only [usToDPProtocol] at hm
      split_ifs at hm with hlt
      · rw [CommRect.mem_inter, Bool.and_eq_true] at hm
        have heq := hle1
          (a := ⟨u.val / 2 ^ k, Nat.div_lt_of_lt_mul
            (lt_of_lt_of_eq u.isLt (by rw [Nat.mul_comm 2 k, pow_mul, sq]))⟩)
          (b := ⟨u.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.2⟩)
        have hval := congrArg Fin.val heq
        dsimp only at hval
        omega
      · simp [CommRect.empty, CommRect.mem] at hm
  unfold DPProtocol.eval
  rw [← hUS]
  by_cases h1 : 1 ≤ PiFam.hitCount x y <;> by_cases h2 : PiFam.hitCount x y ≤ 1
  · have heq1 : PiFam.hitCount x y = 1 := by omega
    have hp : 1 ≤ (usToDPProtocol PiFam).pos.hitCount x y := hpos_iff.mpr h1
    have hn : (usToDPProtocol PiFam).neg.hitCount x y = 0 := hneg_iff.mpr h2
    simp [heq1, hp, hn]
  · have hne1 : PiFam.hitCount x y ≠ 1 := by omega
    have hn : (usToDPProtocol PiFam).neg.hitCount x y ≠ 0 := mt hneg_iff.mp h2
    simp [hne1, hn]
  · have hne1 : PiFam.hitCount x y ≠ 1 := by omega
    have hp : ¬(1 ≤ (usToDPProtocol PiFam).pos.hitCount x y) := mt hpos_iff.mp h1
    simp [hne1, hp]
  · omega

/-- **`NP^cc ∪ coNP^cc ⊆ P^{NP[1],cc} ⊆ ZPP^{NP[1],cc}`**. -/
theorem np_conp_to_pNP1_to_zppNP1 {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : RectFamily X Y k) (F : CommProb X Y) :
    (ComputesNP PiFam F → ComputesPNP1 ⟨.output (PiFam, id)⟩ F) ∧
    (ComputesCoNP PiFam F → ComputesPNP1 ⟨.output (PiFam, Bool.not)⟩ F) ∧
    (∀ P : PNP1Protocol X Y Bool k, ComputesPNP1 P F →
      ComputesZPPNP1 (unifCoinWeight 0)
        (fun _ => ⟨P.base.bind fun p => .output (p.1, fun b => TernaryOut.ofBool (p.2 b))⟩)
        F 0) := by
  refine ⟨fun hNP x y hdom => hNP x y hdom, fun hCo x y hdom => ?_, fun P hP => ?_⟩
  · have h := hCo x y hdom
    dsimp only [PNP1Protocol.eval, Protocol.run, CommProb.neg] at h ⊢
    exact (congrArg Bool.not h).trans (Bool.not_not (F.val x y))
  · refine ⟨isProbWeight_unifCoinWeight 0, fun x y hdom => ⟨fun _ => ?_, ?_⟩⟩
    · left
      have hp := hP x y hdom
      unfold PNP1Protocol.eval at hp ⊢
      simp only [Protocol.run_bind, Protocol.run_output]
      exact congrArg TernaryOut.ofBool hp
    · have hemp : (Finset.univ.filter fun _ : Fin (2 ^ 0) =>
          (⟨P.base.bind fun p => .output (p.1, fun b => TernaryOut.ofBool (p.2 b))⟩ :
            PNP1Protocol X Y TernaryOut k).eval x y = .bot) = ∅ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          PNP1Protocol.eval, Protocol.run_bind, Protocol.run_output]
        cases (P.base.run x y).2 (decide (1 ≤ (P.base.run x y).1.hitCount x y)) <;>
          simp [TernaryOut.ofBool]
      simp [hemp]

/-! ## Randomized, interactive proof (`MA^cc`, `AM^cc`), and `SBP^cc` inclusions -/

/-- Randomized and Merlin–Arthur inclusion chain:
`P^cc ⊆ ZPP^cc ⊆ RP^cc ∩ coRP^cc`, 2-round amplified `RP^cc ⊆ BPP^cc ∩ MA^cc`,
`NP^cc ⊆ MA^cc`, and `PP^cc ⊆ UPP_□^cc`. -/
theorem randomized_and_ma_inclusion_chain {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (F : CommProb X Y) :
    (∀ P : Protocol X Y Bool, ComputesDet P F →
      ComputesZPP (unifCoinWeight 0)
        (fun _ => P.bind fun b => .output (TernaryOut.ofBool b)) F) ∧
    (∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (PiFam : Ω → Protocol X Y TernaryOut),
      ComputesZPP w PiFam F →
      ComputesRP w (fun ω => (PiFam ω).bind fun t => .output (decide (t = .one))) F ∧
      ComputesCoRP w (fun ω => (PiFam ω).bind fun t => .output (!(decide (t = .zero)))) F) ∧
    (∀ {Ω : Type} [Fintype Ω] {k : ℕ} (w : Ω → ℝ) (PiFam : Ω → Protocol X Y Bool),
      ComputesRP w PiFam F →
      let PiFam2 : Ω × Ω → Protocol X Y Bool := fun p =>
        (PiFam p.1).bind fun b₁ => if b₁ then .output true else PiFam p.2
      ComputesBPP (prodWeight w w) PiFam2 F ∧
        ComputesMA (k := k) (prodWeight w w) (fun _ => PiFam2) F) ∧
    (∀ {k : ℕ} (PiFam : RectFamily X Y k), ComputesNP PiFam F →
      ComputesMA (unifCoinWeight 0) (fun m _ => (PiFam.rects m).testProto true false) F) ∧
    (∀ {r : ℕ} (PiFam : Fin (2 ^ r) → Protocol X Y Bool),
      ComputesPP PiFam F → ComputesUPPRect (unifCoinWeight r) PiFam F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P hP
    refine ⟨isProbWeight_unifCoinWeight 0, fun x y hdom => ⟨fun _ => ?_, ?_⟩⟩
    · left; simp [Protocol.run_bind, hP x y hdom]
    · have huniv : (Finset.univ.filter fun _ : Fin (2 ^ 0) =>
          (P.bind fun b => .output (TernaryOut.ofBool b)).run x y =
            TernaryOut.ofBool (F.val x y)) = Finset.univ := by
        ext _; simp [Protocol.run_bind, hP x y hdom]
      rw [huniv, (isProbWeight_unifCoinWeight 0).2]
      norm_num
  · intro Ω _ w PiFam ⟨hw, hZ⟩
    refine ⟨⟨hw, fun x y hdom => ?_⟩, ⟨hw, fun x y hdom => ?_⟩⟩
    · rcases hZ x y hdom with ⟨hzero, hsucc⟩
      cases hF : F.val x y
      · simp only [Bool.false_eq_true, ↓reduceIte, Protocol.run_bind, Protocol.run_output]
        intro ω
        rcases hzero ω with h1 | h1 <;> rw [h1] <;> simp [hF, TernaryOut.ofBool]
      · simp only [↓reduceIte]
        have hsub : (Finset.univ.filter fun ω => (PiFam ω).run x y = TernaryOut.ofBool true) ⊆
            (Finset.univ.filter fun ω =>
              ((PiFam ω).bind fun t => Protocol.output (decide (t = .one))).run x y = true) := by
          intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Protocol.run_bind,
            Protocol.run_output] at hω ⊢
          simp [hω, TernaryOut.ofBool]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hw.1 ω)
        rw [hF] at hsucc
        linarith
    · rcases hZ x y hdom with ⟨hzero, hsucc⟩
      cases hF : F.val x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub : (Finset.univ.filter fun ω => (PiFam ω).run x y = TernaryOut.ofBool false) ⊆
            (Finset.univ.filter fun ω =>
              ((PiFam ω).bind fun t => Protocol.output (!(decide (t = .zero)))).run x y =
                false) := by
          intro ω hω
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Protocol.run_bind,
            Protocol.run_output] at hω ⊢
          simp [hω, TernaryOut.ofBool]
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hw.1 ω)
        rw [hF] at hsucc
        linarith
      · simp only [↓reduceIte, Protocol.run_bind, Protocol.run_output]
        intro ω
        rcases hzero ω with h1 | h1 <;> rw [h1] <;> simp [hF, TernaryOut.ofBool]
  · intro Ω _ k w PiFam ⟨hw, hRP⟩
    classical
    let PiFam2 : Ω × Ω → Protocol X Y Bool := fun p =>
      (PiFam p.1).bind fun b₁ => if b₁ then .output true else PiFam p.2
    have hpw2 : IsProbWeight (prodWeight w w) := isProbWeight_prodWeight hw hw
    have hcore : ∀ x y, F.dom x y = true →
        (3 / 4 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => (PiFam2 p).run x y = F.val x y),
          prodWeight w w p := by
      intro x y hdom
      have hr := hRP x y hdom
      cases hF : F.val x y
      · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hr
        have huniv : (Finset.univ.filter fun p : Ω × Ω => (PiFam2 p).run x y = false) =
            Finset.univ := by
          ext ⟨ω₁, ω₂⟩
          simp [PiFam2, Protocol.run_bind, hr ω₁, hr ω₂]
        rw [huniv, hpw2.2]
        norm_num
      · simp only [hF, ↓reduceIte] at hr
        let G : Finset Ω := Finset.univ.filter fun ω => (PiFam ω).run x y = true
        let B : Finset Ω := Finset.univ.filter fun ω => (PiFam ω).run x y = false
        have hdisj_GB : Disjoint G B := by
          rw [Finset.disjoint_filter]
          intro ω _ h1 h2; rw [h1] at h2; cases h2
        have hunion_GB : G ∪ B = Finset.univ := by
          ext ω; simp [G, B]
        have hsum_GB : (∑ ω ∈ G, w ω) + (∑ ω ∈ B, w ω) = 1 := by
          rw [← Finset.sum_union hdisj_GB, hunion_GB, hw.2]
        have hB_le : ∑ ω ∈ B, w ω ≤ 1 / 2 := by linarith
        have hB_nn : 0 ≤ ∑ ω ∈ B, w ω := Finset.sum_nonneg fun ω _ => hw.1 ω
        let Acc : Finset (Ω × Ω) := Finset.univ.filter fun p => (PiFam2 p).run x y = true
        let Rej : Finset (Ω × Ω) := B ×ˢ B
        have hdisj_AR : Disjoint Acc Rej := by
          rw [Finset.disjoint_left]
          rintro ⟨ω₁, ω₂⟩ hA hR
          simp only [Acc, Rej, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            B, PiFam2, Protocol.run_bind] at hA hR
          rw [hR.1] at hA
          simp [hR.2] at hA
        have hunion_AR : Acc ∪ Rej = Finset.univ := by
          ext ⟨ω₁, ω₂⟩
          simp only [Acc, Rej, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product, B, PiFam2, Protocol.run_bind]
          cases (PiFam ω₁).run x y
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases (PiFam ω₂).run x y <;> simp
          · simp
        have hsum_AR : (∑ p ∈ Acc, prodWeight w w p) + (∑ p ∈ Rej, prodWeight w w p) = 1 := by
          rw [← Finset.sum_union hdisj_AR, hunion_AR, hpw2.2]
        have hRej_eq : (∑ p ∈ Rej, prodWeight w w p) = (∑ ω ∈ B, w ω) * (∑ ω ∈ B, w ω) := by
          unfold Rej prodWeight
          rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
        have hRej_le : (∑ p ∈ Rej, prodWeight w w p) ≤ 1 / 4 := by
          rw [hRej_eq]
          nlinarith
        linarith
    refine ⟨⟨hpw2, hcore⟩, ⟨hpw2, fun x y hdom => ?_⟩⟩
    have hc := hcore x y hdom
    cases hF : F.val x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro _
      rw [hF] at hc
      exact hc
    · simp only [↓reduceIte]
      rw [hF] at hc
      exact ⟨⟨0, Nat.two_pow_pos k⟩, hc⟩
  · intro k PiFam hNP
    refine ⟨isProbWeight_unifCoinWeight 0, fun x y hdom => ?_⟩
    have h := hNP x y hdom
    cases hF : F.val x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      intro m
      rw [hF, decide_eq_false_iff_not, not_le, Nat.lt_one_iff, RectFamily.hitCount,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
      have hnot : (PiFam.rects m).mem x y = false := by
        cases hm : (PiFam.rects m).mem x y
        · rfl
        · exact absurd hm (h (Finset.mem_univ m))
      have huniv : (Finset.univ.filter fun _ : Fin (2 ^ 0) =>
          ((PiFam.rects m).testProto true false).run x y = false) = Finset.univ := by
        ext _; simp [hnot]
      rw [huniv, (isProbWeight_unifCoinWeight 0).2]
      norm_num
    · simp only [↓reduceIte]
      rw [hF, decide_eq_true_eq, RectFamily.hitCount, Finset.one_le_card] at h
      rcases h with ⟨m, hm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨m, ?_⟩
      have huniv : (Finset.univ.filter fun _ : Fin (2 ^ 0) =>
          ((PiFam.rects m).testProto true false).run x y = true) = Finset.univ := by
        ext _; simp [hm]
      rw [huniv, (isProbWeight_unifCoinWeight 0).2]
      norm_num
  · intro r PiFam hPP
    refine ⟨isProbWeight_unifCoinWeight r, fun x y hdom => ?_⟩
    have h := hPP x y hdom
    let G := Finset.univ.filter (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = F.val x y)
    change (1 / 2 : ℝ) < ∑ ω ∈ G, unifCoinWeight r ω
    unfold unifCoinWeight
    rw [Finset.sum_const, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    have hreal : (2 ^ r : ℝ) < 2 * (G.card : ℝ) := by exact_mod_cast h
    have hdiv := div_lt_div_of_pos_right hreal (by positivity : (0 : ℝ) < 2 * (2 ^ r : ℝ))
    have h1 : (2 ^ r : ℝ) / (2 * (2 ^ r : ℝ)) = 1 / 2 := by field_simp [hpos.ne']
    have h2 : (2 * (G.card : ℝ)) / (2 * (2 ^ r : ℝ)) =
        (G.card : ℝ) * ((1 : ℝ) / (2 ^ r : ℝ)) := by
      field_simp [hpos.ne']
    linarith

/-- **`NP^cc ⊆ AM^cc`**: deterministic rectangle verification gives a zero-coin `AM^cc` protocol
of verifier depth `≤ 2`. -/
theorem np_to_am {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    {PiFam : RectFamily X Y k} {F : CommProb X Y} (hNP : ComputesNP PiFam F) :
    ComputesAM (unifCoinWeight 0) (fun _ m => (PiFam.rects m).testProto true false) F := by
  refine ⟨isProbWeight_unifCoinWeight 0, fun x y hdom => ?_⟩
  have h := hNP x y hdom
  cases hF : F.val x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hF, decide_eq_false_iff_not, not_le, Nat.lt_one_iff, RectFamily.hitCount,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    have huniv : (Finset.univ.filter fun _ : Fin (2 ^ 0) =>
        ∀ m : Fin (2 ^ k), ((PiFam.rects m).testProto true false).run x y = false) =
        Finset.univ := by
      ext _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro m
      have hnot : (PiFam.rects m).mem x y = false := by
        cases hm : (PiFam.rects m).mem x y
        · rfl
        · exact absurd hm (h (Finset.mem_univ m))
      simp [hnot]
    rw [huniv, (isProbWeight_unifCoinWeight 0).2]
    norm_num
  · simp only [↓reduceIte]
    rw [hF, decide_eq_true_eq, RectFamily.hitCount, Finset.one_le_card] at h
    rcases h with ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have huniv : (Finset.univ.filter fun _ : Fin (2 ^ 0) =>
        ∃ m : Fin (2 ^ k), ((PiFam.rects m).testProto true false).run x y = true) =
        Finset.univ := by
      ext _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨m, by simp [hm]⟩
    rw [huniv, (isProbWeight_unifCoinWeight 0).2]
    norm_num

/-- **`BPP^cc ⊆ AM^cc`**: ignoring a `0`-bit Merlin message embeds `BPP^cc` into `AM^cc` with
identical randomness and protocol depth. -/
theorem bpp_to_am {X Y Ω : Type} [Fintype Ω]
    {w : Ω → ℝ} {PiFam : Ω → Protocol X Y Bool} {F : CommProb X Y}
    (hBPP : ComputesBPP w PiFam F) :
    ComputesAM (k := 0) w (fun ω _ => PiFam ω) F := by
  refine ⟨hBPP.1, fun x y hdom => ?_⟩
  have h := hBPP.2 x y hdom
  cases hF : F.val x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hF] at h
    refine le_trans h (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl))
    ext ω
    simp
  · simp only [↓reduceIte]
    rw [hF] at h
    refine le_trans h (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl))
    ext ω
    simp

/-- **Round-reduction `MA^cc ⊆ AM^cc`**: any Merlin–Arthur protocol with soundness error at most
`1 / (4 * 2^k)` per `k`-bit witness converts into an Arthur–Merlin protocol simply by letting
Arthur publish the public coins before Merlin sends the witness. -/
theorem ma_to_am_of_small_error {X Y Ω : Type} [Fintype Ω] {k : ℕ}
    {w : Ω → ℝ} {PiFam : Fin (2 ^ k) → Ω → Protocol X Y Bool} {F : CommProb X Y}
    (hw : IsProbWeight w)
    (hComp : ∀ x y, F.dom x y = true → F.val x y = true →
      ∃ m : Fin (2 ^ k),
        (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (PiFam m ω).run x y = true), w ω)
    (hSound : ∀ x y, F.dom x y = true → F.val x y = false →
      ∀ m : Fin (2 ^ k),
        (∑ ω ∈ Finset.univ.filter (fun ω => (PiFam m ω).run x y = true), w ω) ≤
          (1 : ℝ) / (4 * (2 ^ k : ℝ))) :
    ComputesAM w (fun ω m => PiFam m ω) F := by
  classical
  refine ⟨hw, fun x y hdom => ?_⟩
  cases hF : F.val x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    let Bad := Finset.univ.filter fun ω : Ω => ∃ m : Fin (2 ^ k), (PiFam m ω).run x y = true
    let Good := Finset.univ.filter fun ω : Ω => ∀ m : Fin (2 ^ k), (PiFam m ω).run x y = false
    have hd : Disjoint Good Bad := by
      rw [Finset.disjoint_filter]
      intro ω _ hG ⟨m, hm⟩
      rw [hG m] at hm
      cases hm
    have hu : Good ∪ Bad = Finset.univ := by
      ext ω
      simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases hex : ∃ m : Fin (2 ^ k), (PiFam m ω).run x y = true
      · exact Or.inr hex
      · left
        intro m
        cases h : (PiFam m ω).run x y
        · rfl
        · exact absurd ⟨m, h⟩ hex
    have htot : (∑ ω ∈ Good, w ω) + (∑ ω ∈ Bad, w ω) = 1 := by
      rw [← Finset.sum_union hd, hu, hw.2]
    have hBad_le : ∑ ω ∈ Bad, w ω ≤ 1 / 4 := by
      have hbiu_le : ∑ ω ∈ Bad, w ω ≤ ∑ m : Fin (2 ^ k),
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam m ω).run x y = true), w ω := by
        calc
          ∑ ω ∈ Bad, w ω
            ≤ ∑ ω ∈ Bad, ∑ m : Fin (2 ^ k),
                if (PiFam m ω).run x y = true then w ω else 0 := by
              refine Finset.sum_le_sum fun ω hω => ?_
              rcases (Finset.mem_filter.mp hω).2 with ⟨m₀, hm₀⟩
              have hle := Finset.single_le_sum
                (f := fun m : Fin (2 ^ k) => if (PiFam m ω).run x y = true then w ω else 0)
                (fun m _ => by split_ifs <;> [exact hw.1 ω; exact le_rfl]) (Finset.mem_univ m₀)
              simpa [hm₀] using hle
          _ ≤ ∑ ω : Ω, ∑ m : Fin (2 ^ k),
                if (PiFam m ω).run x y = true then w ω else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun ω =>
                Finset.sum_nonneg fun m _ => by split_ifs <;> [exact hw.1 ω; exact le_rfl]
          _ = ∑ m : Fin (2 ^ k), ∑ ω : Ω,
                if (PiFam m ω).run x y = true then w ω else 0 := Finset.sum_comm
          _ = ∑ m : Fin (2 ^ k),
                ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam m ω).run x y = true), w ω := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_filter]
      calc
        ∑ ω ∈ Bad, w ω
          ≤ ∑ m : Fin (2 ^ k),
              ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam m ω).run x y = true), w ω := hbiu_le
        _ ≤ ∑ _m : Fin (2 ^ k), (1 : ℝ) / (4 * (2 ^ k : ℝ)) :=
            Finset.sum_le_sum fun m _ => hSound x y hdom hF m
        _ = (2 ^ k : ℝ) * ((1 : ℝ) / (4 * (2 ^ k : ℝ))) := by simp
        _ = 1 / 4 := by
            have hpos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
            field_simp [hpos.ne']
    change (3 / 4 : ℝ) ≤ ∑ ω ∈ Good, w ω
    linarith
  · simp only [↓reduceIte]
    rcases hComp x y hdom hF with ⟨m₀, hm₀⟩
    have hsub : (Finset.univ.filter fun ω : Ω => (PiFam m₀ ω).run x y = true) ⊆
        (Finset.univ.filter fun ω : Ω => ∃ m : Fin (2 ^ k), (PiFam m ω).run x y = true) := by
      intro ω hω
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ ω, ⟨m₀, (Finset.mem_filter.mp hω).2⟩⟩
    exact le_trans hm₀ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hw.1 ω)

/-- **`NP^cc ⊆ SBP^cc`**: choosing a uniform `k`-bit witness rectangle gives an `SBP^cc` protocol
of threshold `1 / 2^k` and depth `≤ 2`. -/
theorem np_to_sbp {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    {PiFam : RectFamily X Y k} {F : CommProb X Y} (hNP : ComputesNP PiFam F) :
    ComputesSBP (unifCoinWeight k) (fun m => (PiFam.rects m).testProto true false) F
      ((1 : ℝ) / (2 ^ k : ℝ)) := by
  refine ⟨isProbWeight_unifCoinWeight k, by positivity, fun x y hdom => ?_⟩
  have h := hNP x y hdom
  cases hF : F.val x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hF, decide_eq_false_iff_not, not_le, Nat.lt_one_iff, RectFamily.hitCount,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    have hemp : (Finset.univ.filter fun m : Fin (2 ^ k) =>
        ((PiFam.rects m).testProto true false).run x y = true) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hnot : (PiFam.rects m).mem x y = false := by
        cases hm : (PiFam.rects m).mem x y
        · rfl
        · exact absurd hm (h (Finset.mem_univ m))
      simp [hnot]
    rw [hemp, Finset.sum_empty]
    positivity
  · simp only [↓reduceIte]
    rw [hF, decide_eq_true_eq, RectFamily.hitCount, Finset.one_le_card] at h
    rcases h with ⟨m₀, hm₀⟩
    have hm₀' : ((PiFam.rects m₀).testProto true false).run x y = true := by
      simp [(Finset.mem_filter.mp hm₀).2]
    have hmem : m₀ ∈ Finset.univ.filter (fun m : Fin (2 ^ k) =>
        ((PiFam.rects m).testProto true false).run x y = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀'⟩
    have hle := Finset.single_le_sum
      (f := unifCoinWeight k)
      (fun m _ => (isProbWeight_unifCoinWeight k).1 m) hmem
    simpa [unifCoinWeight] using hle

/-- **`RP^cc ⊆ SBP^cc`** at threshold `1 / 2`. -/
theorem rp_to_sbp {X Y Ω : Type} [Fintype Ω]
    {w : Ω → ℝ} {PiFam : Ω → Protocol X Y Bool} {F : CommProb X Y}
    (hRP : ComputesRP w PiFam F) :
    ComputesSBP w PiFam F (1 / 2 : ℝ) := by
  refine ⟨hRP.1, by norm_num, fun x y hdom => ?_⟩
  have h := hRP.2 x y hdom
  cases hF : F.val x y
  · simp only [hF, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have hemp : (Finset.univ.filter fun ω : Ω => (PiFam ω).run x y = true) = ∅ := by
      ext ω
      simp [h ω]
    rw [hemp, Finset.sum_empty]
    norm_num
  · simp only [hF, ↓reduceIte] at h ⊢
    exact h

/-- **`BPP^cc ⊆ SBP^cc`** at threshold `3 / 4`. -/
theorem bpp_to_sbp {X Y Ω : Type} [Fintype Ω]
    {w : Ω → ℝ} {PiFam : Ω → Protocol X Y Bool} {F : CommProb X Y}
    (hBPP : ComputesBPP w PiFam F) :
    ComputesSBP w PiFam F (3 / 4 : ℝ) := by
  classical
  refine ⟨hBPP.1, by norm_num, fun x y hdom => ?_⟩
  have h := hBPP.2 x y hdom
  cases hF : F.val x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hF] at h
    let T := Finset.univ.filter fun ω : Ω => (PiFam ω).run x y = true
    let G := Finset.univ.filter fun ω : Ω => (PiFam ω).run x y = false
    have hd : Disjoint T G := by
      rw [Finset.disjoint_filter]
      intro ω _ h1 h2; rw [h1] at h2; cases h2
    have hu : T ∪ G = Finset.univ := by
      ext ω; simp [T, G]
    have htot : (∑ ω ∈ T, w ω) + (∑ ω ∈ G, w ω) = 1 := by
      rw [← Finset.sum_union hd, hu, hBPP.1.2]
    change (3 / 4 : ℝ) ≤ ∑ ω ∈ G, w ω at h
    change ∑ ω ∈ T, w ω ≤ (3 / 4 : ℝ) / 2
    linarith
  · simp only [↓reduceIte]
    rwa [hF] at h

/-- **Small-error `MA^cc ⊆ SBP^cc`**: guessing Merlin's `k`-bit witness uniformly at random turns
a soundness-`≤ 3 / (8 * 2^k)` Merlin–Arthur protocol into an `SBP^cc` protocol at threshold
`3 / (4 * 2^k)`. -/
theorem ma_to_sbp_of_small_error {X Y Ω : Type} [Fintype Ω] {k : ℕ}
    {w : Ω → ℝ} {PiFam : Fin (2 ^ k) → Ω → Protocol X Y Bool} {F : CommProb X Y}
    (hw : IsProbWeight w)
    (hComp : ∀ x y, F.dom x y = true → F.val x y = true →
      ∃ m : Fin (2 ^ k),
        (3 / 4 : ℝ) ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (PiFam m ω).run x y = true), w ω)
    (hSound : ∀ x y, F.dom x y = true → F.val x y = false →
      ∀ m : Fin (2 ^ k),
        (∑ ω ∈ Finset.univ.filter (fun ω => (PiFam m ω).run x y = true), w ω) ≤
          (3 : ℝ) / (8 * (2 ^ k : ℝ))) :
    ComputesSBP (prodWeight (unifCoinWeight k) w) (fun p => PiFam p.1 p.2) F
      ((3 : ℝ) / (4 * (2 ^ k : ℝ))) := by
  have hpw := isProbWeight_prodWeight (isProbWeight_unifCoinWeight k) hw
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  refine ⟨hpw, by positivity, fun x y hdom => ?_⟩
  have hsum_split : (∑ p ∈ Finset.univ.filter (fun p : Fin (2 ^ k) × Ω =>
      (PiFam p.1 p.2).run x y = true), prodWeight (unifCoinWeight k) w p) =
      ((1 : ℝ) / (2 ^ k : ℝ)) * ∑ m : Fin (2 ^ k),
        ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam m ω).run x y = true), w ω := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    have hrow : ∀ m : Fin (2 ^ k),
        (∑ ω : Ω, if (PiFam m ω).run x y = true then
            prodWeight (unifCoinWeight k) w (m, ω) else 0) =
        ((1 : ℝ) / (2 ^ k : ℝ)) *
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam m ω).run x y = true), w ω := by
      intro m
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp only [prodWeight, unifCoinWeight]
      split_ifs <;> ring
    simp_rw [hrow, ← Finset.mul_sum]
  cases hF : F.val x y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hsum_split]
    calc
      ((1 : ℝ) / (2 ^ k : ℝ)) * ∑ m : Fin (2 ^ k),
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam m ω).run x y = true), w ω
        ≤ ((1 : ℝ) / (2 ^ k : ℝ)) * ∑ _m : Fin (2 ^ k), (3 : ℝ) / (8 * (2 ^ k : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hSound x y hdom hF m)
            (by positivity)
      _ = ((1 : ℝ) / (2 ^ k : ℝ)) * ((2 ^ k : ℝ) * ((3 : ℝ) / (8 * (2 ^ k : ℝ)))) := by simp
      _ = ((3 : ℝ) / (4 * (2 ^ k : ℝ))) / 2 := by field_simp [h2k_pos.ne']; ring
  · simp only [↓reduceIte]
    rw [hsum_split]
    rcases hComp x y hdom hF with ⟨m₀, hm₀⟩
    have hsingle : (3 / 4 : ℝ) ≤ ∑ m : Fin (2 ^ k),
        ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam m ω).run x y = true), w ω := by
      refine le_trans hm₀ (Finset.single_le_sum
        (f := fun m : Fin (2 ^ k) =>
          ∑ ω ∈ Finset.univ.filter (fun ω : Ω => (PiFam m ω).run x y = true), w ω)
        (fun _ _ => Finset.sum_nonneg fun ω _ => hw.1 ω) (Finset.mem_univ m₀))
    have hmul := mul_le_mul_of_nonneg_left hsingle (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ k : ℝ))
    have heq : ((1 : ℝ) / (2 ^ k : ℝ)) * (3 / 4 : ℝ) = (3 : ℝ) / (4 * (2 ^ k : ℝ)) := by ring
    linarith

/-- Product weight on `t`-tuples `(Fin t → Ω)` induced by `w : Ω → ℝ`. -/
def tupleWeight {Ω : Type} (t : ℕ) (w : Ω → ℝ) : (Fin t → Ω) → ℝ :=
  fun f => ∏ i : Fin t, w (f i)

theorem isProbWeight_tupleWeight {Ω : Type} [Fintype Ω] (t : ℕ) {w : Ω → ℝ}
    (hw : IsProbWeight w) : IsProbWeight (tupleWeight t w) := by
  refine ⟨fun f => Finset.prod_nonneg fun i _ => hw.1 (f i), ?_⟩
  unfold tupleWeight
  rw [← Fintype.prod_sum (fun (_ : Fin t) (ω : Ω) => w ω)]
  simp [hw.2]

/-- **`SBP^cc` gap amplification**: taking the sequential AND of `t` independent runs amplifies
the acceptance-probability gap from `2` to `2^t` (`≥ θ^t` on `1`-inputs vs `≤ (θ / 2)^t` on
`0`-inputs) at depth `≤ t * c`. -/
theorem sbp_and_amplify {X Y Ω : Type} [Fintype Ω] (t : ℕ)
    {w : Ω → ℝ} {PiFam : Ω → Protocol X Y Bool} {F : CommProb X Y} {θ : ℝ}
    (hSBP : ComputesSBP w PiFam F θ) :
    IsProbWeight (tupleWeight t w) ∧
    ∀ (x : X) (y : Y), F.dom x y = true →
      if F.val x y then
        θ ^ t ≤ ∑ f ∈ Finset.univ.filter
          (fun f : Fin t → Ω => (detSeqAnd t (fun i => PiFam (f i))).run x y = true),
            tupleWeight t w f
      else
        (∑ f ∈ Finset.univ.filter
          (fun f : Fin t → Ω => (detSeqAnd t (fun i => PiFam (f i))).run x y = true),
            tupleWeight t w f) ≤ (θ / 2) ^ t := by
  classical
  refine ⟨isProbWeight_tupleWeight t hSBP.1, fun x y hdom => ?_⟩
  let A : Finset Ω := Finset.univ.filter fun ω => (PiFam ω).run x y = true
  have hprod_eq : (∑ f ∈ Finset.univ.filter
      (fun f : Fin t → Ω => (detSeqAnd t (fun i => PiFam (f i))).run x y = true),
        tupleWeight t w f) = (∑ ω ∈ A, w ω) ^ t := by
    have hfilt : (Finset.univ.filter
        (fun f : Fin t → Ω => (detSeqAnd t (fun i => PiFam (f i))).run x y = true)) =
        Fintype.piFinset (fun _ : Fin t => A) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, run_detSeqAnd, decide_eq_true_eq,
        Fintype.mem_piFinset, A]
    rw [hfilt]
    unfold tupleWeight
    rw [← Finset.prod_univ_sum (fun (_ : Fin t) => A) (fun _ ω => w ω)]
    simp
  rw [hprod_eq]
  have h := hSBP.2.2 x y hdom
  have hA_nn : 0 ≤ ∑ ω ∈ A, w ω := Finset.sum_nonneg fun ω _ => hSBP.1.1 ω
  cases hF : F.val x y
  · simp only [hF, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact pow_le_pow_left₀ hA_nn h t
  · simp only [hF, ↓reduceIte] at h ⊢
    exact pow_le_pow_left₀ hSBP.2.1.le h t

/-- **`SBP^cc ⊆ PostBPP^cc`** for dyadic threshold `θ = 1 / 2^s`: 3-fold AND amplification
creates a factor-`8` gap, and pairing one coin flip with a `3 / 2^(3s + 3)` calibration branch
achieves strict `> 2 / 3` postselected accuracy over `3 * r + 3 * s + 4` uniform coins at depth
`≤ 3 * c`. -/
theorem sbp_to_postBPP {X Y : Type} {r s c : ℕ}
    {PiFam : Fin (2 ^ r) → Protocol X Y Bool} {F : CommProb X Y}
    (hdepth : ∀ ω, (PiFam ω).depth ≤ c)
    (hSBP : ComputesSBP (unifCoinWeight r) PiFam F ((1 : ℝ) / (2 ^ s : ℝ))) :
    ∃ PiFamPost : Fin (2 ^ (3 * r + 3 * s + 4)) → Protocol X Y TernaryOut,
      (∀ ω, (PiFamPost ω).depth ≤ 3 * c) ∧ ComputesPostBPP PiFamPost F := by
  let Coin := Bool × (Fin 3 → Fin (2 ^ r)) × Fin (2 ^ (3 * s + 3))
  have hcard : Fintype.card Coin = 2 ^ (3 * r + 3 * s + 4) := by
    simp only [Coin, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    have h3 : (2 ^ r) ^ 3 = 2 ^ (3 * r) := by rw [← pow_mul, mul_comm]
    rw [h3, ← pow_add, ← pow_succ']
    congr 1
  let eqv : Coin ≃ Fin (2 ^ (3 * r + 3 * s + 4)) := Fintype.equivFinOfCardEq hcard
  let stepProto : Coin → Protocol X Y TernaryOut := fun ⟨b, f, u⟩ =>
    if b then
      (detSeqAnd 3 fun i => PiFam (f i)).map fun ok => if ok then .one else .bot
    else if u.val < 3 then
      .output .zero
    else
      .output .bot
  let PiFamPost : Fin (2 ^ (3 * r + 3 * s + 4)) → Protocol X Y TernaryOut :=
    fun ω => stepProto (eqv.symm ω)
  refine ⟨PiFamPost, fun ω => ?_, fun x y hdom => ?_⟩
  · dsimp only [PiFamPost]
    rcases eqv.symm ω with ⟨b, f, u⟩
    dsimp only [stepProto]
    split_ifs
    · rw [Protocol.depth_map]
      exact depth_detSeqAnd_le 3 _ fun i => hdepth (f i)
    · simp
    · simp
  · have hcount_eq : ∀ out : TernaryOut,
        (Finset.univ.filter fun ω => (PiFamPost ω).run x y = out).card =
        (Finset.univ.filter fun q : Coin => (stepProto q).run x y = out).card := by
      intro out
      refine Finset.card_bij (fun ω _ => eqv.symm ω)
        (fun ω hω => by simpa [PiFamPost] using hω)
        (fun _ _ _ _ h => eqv.symm.injective h)
        (fun q hq => ⟨eqv q, by simpa [PiFamPost] using hq, eqv.symm_apply_apply q⟩)
    rw [hcount_eq, hcount_eq]
    let A := Finset.univ.filter fun ω : Fin (2 ^ r) => (PiFam ω).run x y = true
    have hcard_one : (Finset.univ.filter fun q : Coin => (stepProto q).run x y = .one).card =
        A.card ^ 3 * 2 ^ (3 * s + 3) := by
      trans (Fintype.piFinset (fun _ : Fin 3 => A) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ (3 * s + 3))))).card
      · refine Finset.card_bij (fun q _ => (q.2.1, q.2.2)) ?_ ?_ ?_
        · rintro ⟨b, f, u⟩ hq
          have hm := (Finset.mem_filter.mp hq).2
          dsimp only [stepProto] at hm
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm
            split_ifs at hm <;> simp at hm
          · simp only [↓reduceIte, Protocol.run_map, run_detSeqAnd] at hm
            have hall : ∀ i : Fin 3, (PiFam (f i)).run x y = true := by
              by_contra hnot
              simp [hnot] at hm
            exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall i⟩, Finset.mem_univ u⟩
        · rintro ⟨b₁, f₁, u₁⟩ h₁ ⟨b₂, f₂, u₂⟩ h₂ heq
          have hm₁ := (Finset.mem_filter.mp h₁).2
          have hm₂ := (Finset.mem_filter.mp h₂).2
          dsimp only [stepProto] at hm₁ hm₂
          have hb₁ : b₁ = true := by
            cases b₁
            · simp only [Bool.false_eq_true, ↓reduceIte] at hm₁
              split_ifs at hm₁ <;> simp at hm₁
            · rfl
          have hb₂ : b₂ = true := by
            cases b₂
            · simp only [Bool.false_eq_true, ↓reduceIte] at hm₂
              split_ifs at hm₂ <;> simp at hm₂
            · rfl
          subst hb₁; subst hb₂
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rfl
        · rintro ⟨f, u⟩ hfu
          have hf := Fintype.mem_piFinset.mp (Finset.mem_product.mp hfu).1
          refine ⟨(true, f, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          dsimp only [stepProto]
          simp only [↓reduceIte, Protocol.run_map, run_detSeqAnd]
          have hall : ∀ i : Fin 3, (PiFam (f i)).run x y = true := fun i =>
            (Finset.mem_filter.mp (hf i)).2
          simp [hall]
      · simp [Finset.card_product, Fintype.card_piFinset]
    have hcard_zero : (Finset.univ.filter fun q : Coin => (stepProto q).run x y = .zero).card =
        3 * (2 ^ r) ^ 3 := by
      let U3 : Finset (Fin (2 ^ (3 * s + 3))) := Finset.univ.filter fun u => u.val < 3
      have hU3_card : U3.card = 3 := by
        have hlt8 : 3 ≤ 2 ^ (3 * s + 3) := by
          have : 8 ≤ 2 ^ (3 * s + 3) := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (3 * s + 3) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        trans (Finset.univ : Finset (Fin 3)).card
        · refine Finset.card_bij
            (fun u hu => (⟨u.val, (Finset.mem_filter.mp hu).2⟩ : Fin 3))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := 3)) h))
            (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hlt8⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        · simp
      trans ((Finset.univ : Finset (Fin 3 → Fin (2 ^ r))) ×ˢ U3).card
      · refine Finset.card_bij (fun q _ => (q.2.1, q.2.2)) ?_ ?_ ?_
        · rintro ⟨b, f, u⟩ hq
          have hm := (Finset.mem_filter.mp hq).2
          dsimp only [stepProto] at hm
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm
            split_ifs at hm with hu
            · exact Finset.mem_product.mpr
                ⟨Finset.mem_univ f, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
            · simp at hm
          · simp only [↓reduceIte, Protocol.run_map] at hm
            split_ifs at hm
        · rintro ⟨b₁, f₁, u₁⟩ h₁ ⟨b₂, f₂, u₂⟩ h₂ heq
          have hm₁ := (Finset.mem_filter.mp h₁).2
          have hm₂ := (Finset.mem_filter.mp h₂).2
          dsimp only [stepProto] at hm₁ hm₂
          have hb₁ : b₁ = false := by
            cases b₁
            · rfl
            · simp only [↓reduceIte, Protocol.run_map] at hm₁
              split_ifs at hm₁
          have hb₂ : b₂ = false := by
            cases b₂
            · rfl
            · simp only [↓reduceIte, Protocol.run_map] at hm₂
              split_ifs at hm₂
          subst hb₁; subst hb₂
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rfl
        · rintro ⟨f, u⟩ hfu
          have hu : u.val < 3 := (Finset.mem_filter.mp (Finset.mem_product.mp hfu).2).2
          refine ⟨(false, f, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          dsimp only [stepProto]
          simp [hu]
      · simp [Finset.card_product, hU3_card, mul_comm]
    have hsum_A : (∑ ω ∈ A, unifCoinWeight r ω) = (A.card : ℝ) / (2 ^ r : ℝ) := by
      unfold unifCoinWeight
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    have hA_sbp := hSBP.2.2 x y hdom
    have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
    have h2s_pos : (0 : ℝ) < (2 ^ s : ℝ) := by positivity
    cases hF : F.val x y
    · change 2 * (Finset.univ.filter fun q : Coin => (stepProto q).run x y = .one).card <
          (Finset.univ.filter fun q : Coin => (stepProto q).run x y = .zero).card
      rw [hcard_one, hcard_zero]
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hA_sbp
      change (∑ ω ∈ A, unifCoinWeight r ω) ≤ ((1 : ℝ) / (2 ^ s : ℝ)) / 2 at hA_sbp
      rw [hsum_A] at hA_sbp
      have hlin : (A.card : ℝ) * (2 * (2 ^ s : ℝ)) ≤ (2 ^ r : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hA_sbp
          (mul_nonneg h2r_pos.le (by positivity : (0 : ℝ) ≤ 2 * (2 ^ s : ℝ)))
        field_simp [h2r_pos.ne', h2s_pos.ne'] at hmul
        linarith
      have hnat : 2 * A.card * 2 ^ s ≤ 2 ^ r := by
        have : ((2 * A.card * 2 ^ s : ℕ) : ℝ) ≤ (2 ^ r : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hcube : (2 * A.card * 2 ^ s) ^ 3 ≤ (2 ^ r) ^ 3 := Nat.pow_le_pow_left hnat 3
      have hpow_eq : (2 * A.card * 2 ^ s) ^ 3 = A.card ^ 3 * 2 ^ (3 * s + 3) := by
        have h3s : (2 ^ s) ^ 3 = 2 ^ (3 * s) := by rw [← pow_mul, mul_comm]
        rw [mul_pow, mul_pow, h3s, pow_add]
        ring
      rw [hpow_eq] at hcube
      have hpos_r : 0 < (2 ^ r) ^ 3 := pow_pos (Nat.two_pow_pos r) 3
      omega
    · change 2 * (Finset.univ.filter fun q : Coin => (stepProto q).run x y = .zero).card <
          (Finset.univ.filter fun q : Coin => (stepProto q).run x y = .one).card
      rw [hcard_one, hcard_zero]
      simp only [hF, ↓reduceIte] at hA_sbp
      change (1 : ℝ) / (2 ^ s : ℝ) ≤ ∑ ω ∈ A, unifCoinWeight r ω at hA_sbp
      rw [hsum_A] at hA_sbp
      have hlin : (2 ^ r : ℝ) ≤ (A.card : ℝ) * (2 ^ s : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hA_sbp (mul_nonneg h2r_pos.le h2s_pos.le)
        field_simp [h2r_pos.ne', h2s_pos.ne'] at hmul
        linarith
      have hnat : 2 ^ r ≤ A.card * 2 ^ s := by
        have : (2 ^ r : ℝ) ≤ ((A.card * 2 ^ s : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hcube : (2 ^ r) ^ 3 ≤ (A.card * 2 ^ s) ^ 3 := Nat.pow_le_pow_left hnat 3
      have hpow_eq : 8 * (A.card * 2 ^ s) ^ 3 = A.card ^ 3 * 2 ^ (3 * s + 3) := by
        have h3s : (2 ^ s) ^ 3 = 2 ^ (3 * s) := by rw [← pow_mul, mul_comm]
        rw [mul_pow, h3s, pow_add]
        ring
      have hpos_r : 0 < (2 ^ r) ^ 3 := pow_pos (Nat.two_pow_pos r) 3
      omega

/-! ## Total-function `(NP^cc ∩ coNP^cc) ⊆ P^cc` -/

open Classical in
/-- Recursive rectangle-elimination protocol halving the surviving `0`-cover set `S₀` in at most
`k₁ + 2` bits per round. -/
noncomputable def totalNPInterCoNPProto {X Y : Type} [DecidableEq X] [DecidableEq Y] {k₁ k₀ : ℕ}
    (PiFam1 : RectFamily X Y k₁) (PiFam0 : RectFamily X Y k₀) :
    ℕ → Finset (Fin (2 ^ k₀)) → Protocol X Y Bool
  | 0, _ => .output true
  | m + 1, S₀ =>
      let rowDisj : Fin (2 ^ k₁) → Finset (Fin (2 ^ k₀)) := fun w =>
        S₀.filter fun u => Disjoint (PiFam1.rects w).leftSet (PiFam0.rects u).leftSet
      let colDisj : Fin (2 ^ k₁) → Finset (Fin (2 ^ k₀)) := fun w =>
        S₀.filter fun u => Disjoint (PiFam1.rects w).rightSet (PiFam0.rects u).rightSet
      let aliceHas : X → Prop := fun x =>
        ∃ w : Fin (2 ^ k₁), x ∈ (PiFam1.rects w).leftSet ∧ S₀.card ≤ 2 * (rowDisj w).card
      let bobHas : Y → Prop := fun y =>
        ∃ w : Fin (2 ^ k₁), y ∈ (PiFam1.rects w).rightSet ∧ S₀.card ≤ 2 * (colDisj w).card
      .alice (fun x => decide (aliceHas x))
        (.bob (fun y => decide (bobHas y))
          (.output false)
          (sendFinBob k₁
            (fun y => if hy : bobHas y then Classical.choose hy else ⟨0, Nat.two_pow_pos k₁⟩)
            (fun w => totalNPInterCoNPProto PiFam1 PiFam0 m (S₀ \ colDisj w))))
        (sendFinAlice k₁
          (fun x => if hx : aliceHas x then Classical.choose hx else ⟨0, Nat.two_pow_pos k₁⟩)
          (fun w => totalNPInterCoNPProto PiFam1 PiFam0 m (S₀ \ rowDisj w)))

/-- **Total-function `(NP^cc ∩ coNP^cc) ⊆ P^cc`**: every total Boolean function `F : X → Y → Bool`
with `NP^cc` cost `k₁` and `coNP^cc` cost `k₀` has a deterministic protocol of depth at most
`(k₀ + 1) * (k₁ + 2)`. -/
theorem total_np_inter_conp_to_det {X Y : Type} [DecidableEq X] [DecidableEq Y] {k₁ k₀ : ℕ}
    {F : X → Y → Bool} {PiFam1 : RectFamily X Y k₁} {PiFam0 : RectFamily X Y k₀}
    (hNP : ComputesNP PiFam1 (CommProb.ofTotal F))
    (hCo : ComputesCoNP PiFam0 (CommProb.ofTotal F)) :
    ∃ P : Protocol X Y Bool,
      P.depth ≤ (k₀ + 1) * (k₁ + 2) ∧ ComputesDet P (CommProb.ofTotal F) := by
  classical
  have hdepth : ∀ (m : ℕ) (S₀ : Finset (Fin (2 ^ k₀))),
      (totalNPInterCoNPProto PiFam1 PiFam0 m S₀).depth ≤ m * (k₁ + 2) := by
    intro m
    induction m with
    | zero => intro _; simp [totalNPInterCoNPProto]
    | succ m ih =>
      intro S₀
      rw [totalNPInterCoNPProto]
      simp only [Protocol.depth_alice, Protocol.depth_bob, Protocol.depth_output]
      have hb := depth_sendFinBob_le (X := X) k₁
        (fun y => if hy : ∃ w : Fin (2 ^ k₁), y ∈ (PiFam1.rects w).rightSet ∧
            S₀.card ≤ 2 * (S₀.filter fun u =>
              Disjoint (PiFam1.rects w).rightSet (PiFam0.rects u).rightSet).card
          then Classical.choose hy else ⟨0, Nat.two_pow_pos k₁⟩)
        (fun w => totalNPInterCoNPProto PiFam1 PiFam0 m
          (S₀ \ S₀.filter fun u =>
            Disjoint (PiFam1.rects w).rightSet (PiFam0.rects u).rightSet))
        (fun _ => ih _)
      have ha := depth_sendFinAlice_le (Y := Y) k₁
        (fun x => if hx : ∃ w : Fin (2 ^ k₁), x ∈ (PiFam1.rects w).leftSet ∧
            S₀.card ≤ 2 * (S₀.filter fun u =>
              Disjoint (PiFam1.rects w).leftSet (PiFam0.rects u).leftSet).card
          then Classical.choose hx else ⟨0, Nat.two_pow_pos k₁⟩)
        (fun w => totalNPInterCoNPProto PiFam1 PiFam0 m
          (S₀ \ S₀.filter fun u =>
            Disjoint (PiFam1.rects w).leftSet (PiFam0.rects u).leftSet))
        (fun _ => ih _)
      have hmul : (m + 1) * (k₁ + 2) = m * (k₁ + 2) + k₁ + 2 := by ring
      rw [hmul]
      omega
  have hdisj_rect : ∀ (w : Fin (2 ^ k₁)) (u : Fin (2 ^ k₀)),
      Disjoint (PiFam1.rects w).leftSet (PiFam0.rects u).leftSet ∨
      Disjoint (PiFam1.rects w).rightSet (PiFam0.rects u).rightSet := by
    intro w u
    by_contra hnot
    push Not at hnot
    rcases Finset.not_disjoint_iff.mp hnot.1 with ⟨x, hx1, hx0⟩
    rcases Finset.not_disjoint_iff.mp hnot.2 with ⟨y, hy1, hy0⟩
    have hm1 : (PiFam1.rects w).mem x y = true := by simp [CommRect.mem, hx1, hy1]
    have hm0 : (PiFam0.rects u).mem x y = true := by simp [CommRect.mem, hx0, hy0]
    have hc1 : 1 ≤ PiFam1.hitCount x y := Finset.one_le_card.mpr ⟨w, by simp [hm1]⟩
    have hc0 : 1 ≤ PiFam0.hitCount x y := Finset.one_le_card.mpr ⟨u, by simp [hm0]⟩
    have hv1 := hNP x y rfl
    have hv0 := hCo x y rfl
    simp only [CommProb.ofTotal, CommProb.neg, hc1, hc0, decide_true] at hv1 hv0
    cases hF : F x y <;> simp [hF] at hv1 hv0
  have hrun : ∀ (m : ℕ) (S₀ : Finset (Fin (2 ^ k₀))) (x : X) (y : Y),
      S₀.card < 2 ^ m →
      (F x y = false → ∃ u ∈ S₀, (PiFam0.rects u).mem x y = true) →
      (totalNPInterCoNPProto PiFam1 PiFam0 m S₀).run x y = F x y := by
    intro m
    induction m with
    | zero =>
      intro S₀ x y hcard hinv
      have hemp : S₀ = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hemp
      simp only [totalNPInterCoNPProto, Protocol.run_output]
      cases hF : F x y
      · rcases hinv hF with ⟨u, hu, _⟩
        exact absurd hu (Finset.notMem_empty u)
      · rfl
    | succ m ih =>
      intro S₀ x y hcard hinv
      let rowDisj : Fin (2 ^ k₁) → Finset (Fin (2 ^ k₀)) := fun w =>
        S₀.filter fun u => Disjoint (PiFam1.rects w).leftSet (PiFam0.rects u).leftSet
      let colDisj : Fin (2 ^ k₁) → Finset (Fin (2 ^ k₀)) := fun w =>
        S₀.filter fun u => Disjoint (PiFam1.rects w).rightSet (PiFam0.rects u).rightSet
      rw [totalNPInterCoNPProto, Protocol.run_alice]
      by_cases ha : ∃ w : Fin (2 ^ k₁),
          x ∈ (PiFam1.rects w).leftSet ∧ S₀.card ≤ 2 * (rowDisj w).card
      · rw [decide_eq_true ha, Bool.cond_true, run_sendFinAlice]
        split_ifs with ha'
        · let w := Classical.choose ha'
          have hw : x ∈ (PiFam1.rects w).leftSet ∧ S₀.card ≤ 2 * (rowDisj w).card :=
            Classical.choose_spec ha'
          have hsub : rowDisj w ⊆ S₀ := Finset.filter_subset _ _
          have hcard_sdiff : (S₀ \ rowDisj w).card < 2 ^ m := by
            have hadd := Finset.card_sdiff_add_card_eq_card hsub
            have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
            omega
          refine ih (S₀ \ rowDisj w) x y hcard_sdiff (fun hF0 => ?_)
          rcases hinv hF0 with ⟨u, huS, hmem0⟩
          refine ⟨u, Finset.mem_sdiff.mpr ⟨huS, ?_⟩, hmem0⟩
          intro huR
          have hdisj := (Finset.mem_filter.mp huR).2
          have hx0 : x ∈ (PiFam0.rects u).leftSet := by
            simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hmem0
            exact hmem0.1
          exact Finset.disjoint_left.mp hdisj hw.1 hx0
        · exact absurd ha ha'
      · rw [decide_eq_false ha, Bool.cond_false, Protocol.run_bob]
        by_cases hb : ∃ w : Fin (2 ^ k₁),
            y ∈ (PiFam1.rects w).rightSet ∧ S₀.card ≤ 2 * (colDisj w).card
        · rw [decide_eq_true hb, Bool.cond_true, run_sendFinBob]
          split_ifs with hb'
          · let w := Classical.choose hb'
            have hw : y ∈ (PiFam1.rects w).rightSet ∧ S₀.card ≤ 2 * (colDisj w).card :=
              Classical.choose_spec hb'
            have hsub : colDisj w ⊆ S₀ := Finset.filter_subset _ _
            have hcard_sdiff : (S₀ \ colDisj w).card < 2 ^ m := by
              have hadd := Finset.card_sdiff_add_card_eq_card hsub
              have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
              omega
            refine ih (S₀ \ colDisj w) x y hcard_sdiff (fun hF0 => ?_)
            rcases hinv hF0 with ⟨u, huS, hmem0⟩
            refine ⟨u, Finset.mem_sdiff.mpr ⟨huS, ?_⟩, hmem0⟩
            intro huC
            have hdisj := (Finset.mem_filter.mp huC).2
            have hy0 : y ∈ (PiFam0.rects u).rightSet := by
              simp only [CommRect.mem, Bool.and_eq_true, decide_eq_true_eq] at hmem0
              exact hmem0.2
            exact Finset.disjoint_left.mp hdisj hw.1 hy0
          · exact absurd hb hb'
        · rw [decide_eq_false hb, Bool.cond_false, Protocol.run_output]
          cases hF : F x y
          · rfl
          · have hv1 := hNP x y rfl
            simp only [CommProb.ofTotal, hF, decide_eq_true_eq, RectFamily.hitCount,
              Finset.one_le_card] at hv1
            rcases hv1 with ⟨w, hw_mem⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, CommRect.mem,
              Bool.and_eq_true, decide_eq_true_eq] at hw_mem
            have hunion : S₀ ⊆ rowDisj w ∪ colDisj w := by
              intro u huS
              rcases hdisj_rect w u with hL | hR
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huS, hL⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huS, hR⟩)
            have hsum : S₀.card ≤ (rowDisj w).card + (colDisj w).card :=
              le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
            by_cases hrow : S₀.card ≤ 2 * (rowDisj w).card
            · exact absurd ⟨w, hw_mem.1, hrow⟩ ha
            · have hcol : S₀.card ≤ 2 * (colDisj w).card := by omega
              exact absurd ⟨w, hw_mem.2, hcol⟩ hb
  refine ⟨totalNPInterCoNPProto PiFam1 PiFam0 (k₀ + 1) Finset.univ,
    hdepth (k₀ + 1) Finset.univ, fun x y _ => ?_⟩
  refine hrun (k₀ + 1) Finset.univ x y ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    have hp : 2 ^ (k₀ + 1) = 2 * 2 ^ k₀ := by rw [pow_succ]; ring
    have hpos : 0 < 2 ^ k₀ := Nat.two_pow_pos k₀
    omega
  · intro hF0
    have hv0 := hCo x y rfl
    simp only [CommProb.ofTotal, CommProb.neg, hF0, Bool.not_false, decide_eq_true_eq,
      RectFamily.hitCount, Finset.one_le_card] at hv0
    rcases hv0 with ⟨u, hu⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨u, Finset.mem_univ u, hu⟩

/-! ## Postselection, `UPostBPP_□^cc`, `S_2^cc`, and `ZPP^{NP[1],cc}` inclusions -/

/-- **`ZPP^{NP[1],cc} ⊆ PostBPP^cc`**: every uniform-coin `ZPP^{NP[1],cc}` protocol over
`Fin (2 ^ R)` with witness length `k`, deterministic depth `≤ c`, and abort probability `≤ 1 / 4`
compiles into a `PostBPP^cc` protocol over `Fin (2 ^ (R + k + 3))` of depth `≤ c + 2`. -/
theorem zppNP1_to_postBPP {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {R k c : ℕ} (PiFam : Fin (2 ^ R) → PNP1Protocol X Y TernaryOut k) (F : CommProb X Y)
    (hdepth : ∀ r : Fin (2 ^ R), (PiFam r).base.depth ≤ c)
    (hZ : ComputesZPPNP1 (unifCoinWeight R) PiFam F (1 / 4 : ℝ)) :
    ∃ PiFamPost : Fin (2 ^ (R + k + 3)) → Protocol X Y TernaryOut,
      (∀ ω, (PiFamPost ω).depth ≤ c + 2) ∧ ComputesPostBPP PiFamPost F := by
  let SubCoin := Fin (2 ^ R) × Bool × Fin (2 ^ k) × Fin 4
  have hcard : Fintype.card SubCoin = 2 ^ (R + k + 3) := by
    simp only [SubCoin, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_add]
    ring
  let eqv : SubCoin ≃ Fin (2 ^ (R + k + 3)) := Fintype.equivFinOfCardEq hcard
  let stepProto : SubCoin → Protocol X Y TernaryOut := fun ⟨r, a, w, u4⟩ =>
    (PiFam r).base.bind fun leafData =>
      if a then
        (leafData.1.rects w).testProto (leafData.2 true) .bot
      else if w.val = 0 ∧ u4.val = 0 then
        .output (leafData.2 false)
      else
        .output .bot
  let PiFamPost : Fin (2 ^ (R + k + 3)) → Protocol X Y TernaryOut :=
    fun ω => stepProto (eqv.symm ω)
  refine ⟨PiFamPost, fun ω => ?_, fun x y hdom => ?_⟩
  · dsimp only [PiFamPost, stepProto]
    rcases eqv.symm ω with ⟨r, a, w, u4⟩
    refine le_trans (Protocol.depth_bind_le (d := 2) fun leafData => ?_) ?_
    · split_ifs
      · exact CommRect.depth_testProto_le _ _ _
      · simp
      · simp
    · have hd := hdepth r; omega
  · rcases hZ.2 x y hdom with ⟨hzero, habort⟩
    have hcount_eq : ∀ out : TernaryOut,
        (Finset.univ.filter fun ω => (PiFamPost ω).run x y = out).card =
        (Finset.univ.filter fun sc : SubCoin => (stepProto sc).run x y = out).card := by
      intro out
      refine Finset.card_bij (fun ω _ => eqv.symm ω)
        (fun ω hω => by simpa [PiFamPost] using hω)
        (fun _ _ _ _ h => eqv.symm.injective h)
        (fun sc hsc => ⟨eqv sc, by simpa [PiFamPost] using hsc, eqv.symm_apply_apply sc⟩)
    rw [hcount_eq, hcount_eq]
    let rightOut := TernaryOut.ofBool (F.val x y)
    let wrongOut := TernaryOut.ofBool (!(F.val x y))
    have hright_ne_wrong : rightOut ≠ wrongOut := by
      intro heq
      cases hFv : F.val x y <;> simp [rightOut, wrongOut, hFv, TernaryOut.ofBool] at heq
    have hbot_ne_right : TernaryOut.bot ≠ rightOut := by
      cases hFv : F.val x y <;> simp [rightOut, hFv, TernaryOut.ofBool]
    have hbot_ne_wrong : TernaryOut.bot ≠ wrongOut := by
      cases hFv : F.val x y <;> simp [wrongOut, hFv, TernaryOut.ofBool]
    let AbortR := Finset.univ.filter fun r : Fin (2 ^ R) => (PiFam r).eval x y = .bot
    let SuccR := Finset.univ.filter fun r : Fin (2 ^ R) => (PiFam r).eval x y = rightOut
    have habort_card : 4 * AbortR.card ≤ 2 ^ R := by
      have hsum : (∑ r ∈ AbortR, unifCoinWeight R r) = (AbortR.card : ℝ) / (2 ^ R : ℝ) := by
        unfold unifCoinWeight
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum] at habort
      have hpos : (0 : ℝ) < (2 ^ R : ℝ) := by positivity
      have hmul : 4 * (AbortR.card : ℝ) ≤ (2 ^ R : ℝ) := by
        have := mul_le_mul_of_nonneg_right habort hpos.le
        field_simp [hpos.ne'] at this
        linarith
      exact_mod_cast hmul
    have hpart_R : SuccR.card + AbortR.card = 2 ^ R := by
      have hdisj : Disjoint SuccR AbortR := by
        rw [Finset.disjoint_filter]
        intro r _ h1 h2; rw [h2] at h1; exact hbot_ne_right h1
      have hun : SuccR ∪ AbortR = Finset.univ := by
        ext r
        simp only [SuccR, AbortR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact hzero r
      have hc : (SuccR ∪ AbortR).card = 2 ^ R := by rw [hun, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj] at hc
      exact hc
    let Rest := Bool × Fin (2 ^ k) × Fin 4
    have hfiber : ∀ out : TernaryOut,
        (Finset.univ.filter fun sc : SubCoin => (stepProto sc).run x y = out).card =
        ∑ r : Fin (2 ^ R),
          (Finset.univ.filter fun rest : Rest => (stepProto (r, rest)).run x y = out).card := by
      intro out
      dsimp only [SubCoin, Rest]
      simp_rw [Finset.card_filter]
      exact Fintype.sum_prod_type _
    rw [hfiber, hfiber]
    let WitR := Finset.univ.filter fun r : Fin (2 ^ R) =>
      1 ≤ ((PiFam r).base.run x y).1.hitCount x y
    have hwrong_r : ∀ r : Fin (2 ^ R),
        (Finset.univ.filter fun rest : Rest => (stepProto (r, rest)).run x y = wrongOut).card ≤
          if r ∈ WitR then 1 else 0 := by
      intro r
      let ld := (PiFam r).base.run x y
      by_cases hwit : r ∈ WitR
      · simp only [hwit, ↓reduceIte]
        have hwit' : 1 ≤ ld.1.hitCount x y := (Finset.mem_filter.mp hwit).2
        have hotrue : ld.2 true ≠ wrongOut := by
          have hp := hzero r
          unfold PNP1Protocol.eval at hp
          change ld.2 (decide (1 ≤ ld.1.hitCount x y)) = rightOut ∨
            ld.2 (decide (1 ≤ ld.1.hitCount x y)) = .bot at hp
          rw [decide_eq_true hwit'] at hp
          rcases hp with h1 | h2
          · rw [h1]; exact hright_ne_wrong
          · rw [h2]; exact hbot_ne_wrong
        have hsub : (Finset.univ.filter fun rest : Rest =>
            (stepProto (r, rest)).run x y = wrongOut) ⊆
            {(false, ⟨0, Nat.two_pow_pos k⟩, ⟨0, by decide⟩)} := by
          rintro ⟨a, w, u4⟩ hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, stepProto,
            Protocol.run_bind] at hm
          cases a
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm
            split_ifs at hm with h00
            · exact Finset.mem_singleton.mpr
                (Prod.ext rfl (Prod.ext (Fin.ext h00.1) (Fin.ext h00.2)))
            · simp only [Protocol.run_output] at hm
              exact absurd hm hbot_ne_wrong
          · simp only [↓reduceIte, CommRect.run_testProto] at hm
            split_ifs at hm
            · exact absurd hm hotrue
            · exact absurd hm hbot_ne_wrong
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · simp only [hwit, ↓reduceIte]
        have hnd : ¬(1 ≤ ld.1.hitCount x y) := by
          intro hc1; exact hwit (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hc1⟩)
        have hofalse : ld.2 false ≠ wrongOut := by
          have hp := hzero r
          unfold PNP1Protocol.eval at hp
          change ld.2 (decide (1 ≤ ld.1.hitCount x y)) = rightOut ∨
            ld.2 (decide (1 ≤ ld.1.hitCount x y)) = .bot at hp
          rw [decide_eq_false hnd] at hp
          rcases hp with h1 | h2
          · rw [h1]; exact hright_ne_wrong
          · rw [h2]; exact hbot_ne_wrong
        have hemp : (Finset.univ.filter fun rest : Rest =>
            (stepProto (r, rest)).run x y = wrongOut) = ∅ := by
          ext ⟨a, w, u4⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            stepProto, Protocol.run_bind]
          cases a
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · simp only [Protocol.run_output]; exact hofalse
            · simp only [Protocol.run_output]; exact hbot_ne_wrong
          · simp only [↓reduceIte, CommRect.run_testProto]
            have hnomem : (((PiFam r).base.run x y).1.rects w).mem x y = false := by
              cases hmw : (ld.1.rects w).mem x y
              · rfl
              · exfalso
                exact hnd (Finset.one_le_card.mpr
                  ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmw⟩⟩)
            simp only [hnomem, Bool.false_eq_true, ↓reduceIte]
            exact hbot_ne_wrong
        rw [hemp, Finset.card_empty]
    have hright_r : ∀ r : Fin (2 ^ R),
        (if r ∈ SuccR then (if r ∈ WitR then 4 else 1) else 0) ≤
        (Finset.univ.filter fun rest : Rest => (stepProto (r, rest)).run x y = rightOut).card := by
      intro r
      let ld := (PiFam r).base.run x y
      by_cases hs : r ∈ SuccR
      · simp only [hs, ↓reduceIte]
        have hsr : (PiFam r).eval x y = rightOut := (Finset.mem_filter.mp hs).2
        unfold PNP1Protocol.eval at hsr
        change ld.2 (decide (1 ≤ ld.1.hitCount x y)) = rightOut at hsr
        by_cases hwit : r ∈ WitR
        · simp only [hwit, ↓reduceIte]
          have hwc : 1 ≤ ld.1.hitCount x y := (Finset.mem_filter.mp hwit).2
          have hotrue : ld.2 true = rightOut := by rwa [decide_eq_true hwc] at hsr
          rcases Finset.one_le_card.mp hwc with ⟨w₀, hw₀⟩
          have hmw0 : (((PiFam r).base.run x y).1.rects w₀).mem x y = true :=
            (Finset.mem_filter.mp hw₀).2
          let S4 : Finset Rest := Finset.univ.image (fun u4 : Fin 4 => ((true, w₀, u4) : Rest))
          have hinj4 : Function.Injective (fun u4 : Fin 4 => ((true, w₀, u4) : Rest)) := by
            intro _ _ h
            exact (Prod.mk.inj (Prod.mk.inj h).2).2
          have hsub : S4 ⊆ Finset.univ.filter
              (fun rest : Rest => (stepProto (r, rest)).run x y = rightOut) := by
            intro rest hrest
            rcases Finset.mem_image.mp hrest with ⟨u4, _, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only [stepProto]
            rw [Protocol.run_bind]
            simp only [↓reduceIte, CommRect.run_testProto, hmw0]
            exact hotrue
          calc 4 = S4.card := by
                dsimp only [S4]
                rw [Finset.card_image_of_injective _ hinj4, Finset.card_univ, Fintype.card_fin]
            _ ≤ _ := Finset.card_le_card hsub
        · simp only [hwit, ↓reduceIte]
          have hnd : ¬(1 ≤ ld.1.hitCount x y) := fun hc1 =>
            hwit (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hc1⟩)
          have hofalse : ld.2 false = rightOut := by rwa [decide_eq_false hnd] at hsr
          let r0 : Rest := (false, ⟨0, Nat.two_pow_pos k⟩, ⟨0, by decide⟩)
          have hmem0 : r0 ∈ Finset.univ.filter
              (fun rest : Rest => (stepProto (r, rest)).run x y = rightOut) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [r0, stepProto, Protocol.run_bind, Bool.false_eq_true, ↓reduceIte,
              and_self, Protocol.run_output]
            exact hofalse
          exact Finset.one_le_card.mpr ⟨r0, hmem0⟩
      · simp only [hs, ↓reduceIte]
        exact Nat.zero_le _
    let wrongSum := ∑ r : Fin (2 ^ R),
      (Finset.univ.filter fun rest : Rest => (stepProto (r, rest)).run x y = wrongOut).card
    let rightSum := ∑ r : Fin (2 ^ R),
      (Finset.univ.filter fun rest : Rest => (stepProto (r, rest)).run x y = rightOut).card
    change 2 * wrongSum < rightSum
    have hsum_wrong : wrongSum ≤ WitR.card := by
      calc
        wrongSum ≤ ∑ r : Fin (2 ^ R), (if r ∈ WitR then 1 else 0) :=
            Finset.sum_le_sum fun r _ => hwrong_r r
        _ = WitR.card := by simp
    let a1 := (SuccR ∩ WitR).card
    let a0 := (AbortR ∩ WitR).card
    let b1 := (SuccR \ WitR).card
    have hwit_split : WitR.card = a1 + a0 := by
      have hw : WitR = (SuccR ∩ WitR) ∪ (AbortR ∩ WitR) := by
        ext r
        simp only [SuccR, AbortR, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨fun hw => by
          rcases hzero r with h1 | h2
          · exact Or.inl ⟨h1, hw⟩
          · exact Or.inr ⟨h2, hw⟩,
               fun h => h.elim And.right And.right⟩
      have hd : Disjoint (SuccR ∩ WitR) (AbortR ∩ WitR) := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        have hs1 := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
        have ha2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
        rw [ha2] at hs1
        exact hbot_ne_right hs1
      conv_lhs => rw [hw]
      exact Finset.card_union_of_disjoint hd
    have hsucc_split : SuccR.card = a1 + b1 := (Finset.card_inter_add_card_sdiff SuccR WitR).symm
    have ha0_le : a0 ≤ AbortR.card := Finset.card_le_card Finset.inter_subset_left
    have hsum_right : 4 * a1 + b1 ≤ rightSum := by
      have hpoint : ∀ r : Fin (2 ^ R),
          (if r ∈ SuccR ∩ WitR then 4 else 0) + (if r ∈ SuccR \ WitR then 1 else 0) ≤
          (if r ∈ SuccR then (if r ∈ WitR then 4 else 1) else 0) := by
        intro r
        by_cases hs : r ∈ SuccR <;> by_cases hw : r ∈ WitR <;> simp [hs, hw]
      have hs1 : (∑ r : Fin (2 ^ R), if r ∈ SuccR ∩ WitR then 4 else 0) = 4 * a1 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hs2 : (∑ r : Fin (2 ^ R), if r ∈ SuccR \ WitR then 1 else 0) = b1 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_one]
      calc
        4 * a1 + b1
          = (∑ r : Fin (2 ^ R), if r ∈ SuccR ∩ WitR then 4 else 0) +
            (∑ r : Fin (2 ^ R), if r ∈ SuccR \ WitR then 1 else 0) := by
              rw [hs1, hs2]
        _ = ∑ r : Fin (2 ^ R),
              ((if r ∈ SuccR ∩ WitR then 4 else 0) + (if r ∈ SuccR \ WitR then 1 else 0)) :=
              (Finset.sum_add_distrib).symm
        _ ≤ ∑ r : Fin (2 ^ R), (if r ∈ SuccR then (if r ∈ WitR then 4 else 1) else 0) :=
              Finset.sum_le_sum fun r _ => hpoint r
        _ ≤ rightSum := Finset.sum_le_sum fun r _ => hright_r r
    have hpos_R : 1 ≤ 2 ^ R := Nat.two_pow_pos R
    omega

/-- Normal-form compiler `PostBPP^cc → UPostBPP_□^cc` expanding each non-aborting protocol leaf
into a labeled rectangle (`2^(r + c)` slots). -/
noncomputable def postBPPToLabeledRects {X Y : Type} [Fintype X] [Fintype Y] {r c : ℕ}
    (PiFam : Fin (2 ^ r) → Protocol X Y TernaryOut) : LabeledRectFamily X Y (r + c) where
  rects := fun idx =>
    let ω : Fin (2 ^ r) := ⟨idx.val / 2 ^ c,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (by rw [pow_add]; ring))⟩
    let rem := idx.val % 2 ^ c
    if h : rem < (PiFam ω).leafCount then
      let ℓ : Fin (PiFam ω).leafCount := ⟨rem, h⟩
      match (PiFam ω).leafOutput ℓ with
      | .zero => protocolLeafRect (PiFam ω) ℓ
      | .one => protocolLeafRect (PiFam ω) ℓ
      | .bot => CommRect.empty X Y
    else
      CommRect.empty X Y
  labels := fun idx =>
    let ω : Fin (2 ^ r) := ⟨idx.val / 2 ^ c,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (by rw [pow_add]; ring))⟩
    let rem := idx.val % 2 ^ c
    if h : rem < (PiFam ω).leafCount then
      decide ((PiFam ω).leafOutput ⟨rem, h⟩ = .one)
    else
      false

/-- **`PostBPP^cc ⊆ UPostBPP_□^cc`** at cost `r + c`. -/
theorem postBPP_to_upostBPPRect {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {r c : ℕ}
    (PiFam : Fin (2 ^ r) → Protocol X Y TernaryOut) (F : CommProb X Y)
    (hdepth : ∀ ω, (PiFam ω).depth ≤ c)
    (hPost : ComputesPostBPP PiFam F) :
    ComputesUPostBPPRect (unifCoinWeight (r + c)) (postBPPToLabeledRects (c := c) PiFam) F := by
  refine ⟨isProbWeight_unifCoinWeight (r + c), fun x y hdom => ?_⟩
  let LR := postBPPToLabeledRects (c := c) PiFam
  have hbij : ∀ b : Bool,
      (Finset.univ.filter fun idx : Fin (2 ^ (r + c)) =>
        (LR.rects idx).mem x y = true ∧ LR.labels idx = b).card =
      (Finset.univ.filter fun ω : Fin (2 ^ r) =>
        (PiFam ω).run x y = TernaryOut.ofBool b).card := by
    intro b
    refine Finset.card_bij
      (fun idx _ => ⟨idx.val / 2 ^ c,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (by rw [pow_add]; ring))⟩)
      (fun idx hidx => ?_)
      (fun idx₁ h₁ idx₂ h₂ heq => ?_)
      (fun ω hω => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, LR, postBPPToLabeledRects] at hidx ⊢
      rcases hidx with ⟨hmem, hlab⟩
      let ω : Fin (2 ^ r) := ⟨idx.val / 2 ^ c,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (by rw [pow_add]; ring))⟩
      let rem := idx.val % 2 ^ c
      by_cases hlt : idx.val % 2 ^ c < (PiFam ω).leafCount
      · dsimp only [ω] at hlt
        simp only [hlt, ↓reduceDIte] at hmem hlab
        cases hlv : (PiFam ω).leafOutput ⟨rem, hlt⟩
        · dsimp only [ω, rem] at hlv
          rw [hlv, mem_protocolLeafRect_iff] at hmem
          have hb : b = false := by simpa [hlv] using hlab.symm
          subst hb
          change (PiFam ω).run x y = TernaryOut.ofBool false
          rw [Protocol.run_eq_leafOutput_leaf, hmem]
          exact hlv
        · dsimp only [ω, rem] at hlv
          rw [hlv, mem_protocolLeafRect_iff] at hmem
          have hb : b = true := by simpa [hlv] using hlab.symm
          subst hb
          change (PiFam ω).run x y = TernaryOut.ofBool true
          rw [Protocol.run_eq_leafOutput_leaf, hmem]
          exact hlv
        · dsimp only [ω, rem] at hlv
          rw [hlv] at hmem
          simp [CommRect.empty, CommRect.mem] at hmem
      · dsimp only [ω] at hlt
        simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
          decide_false, Bool.and_self, Bool.false_eq_true] at hmem
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      have hdiv : idx₁.val / 2 ^ c = idx₂.val / 2 ^ c := congrArg Fin.val heq
      let ω : Fin (2 ^ r) := ⟨idx₁.val / 2 ^ c,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx₁.isLt (by rw [pow_add]; ring))⟩
      have hrem_eq : ∀ idx : Fin (2 ^ (r + c)),
          idx.val / 2 ^ c = ω.val →
          (LR.rects idx).mem x y = true →
          idx.val % 2 ^ c = ((PiFam ω).leaf x y).val := by
        intro idx hq hm
        have hω' : (⟨idx.val / 2 ^ c,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (by rw [pow_add]; ring))⟩ :
            Fin (2 ^ r)) = ω :=
          Fin.ext hq
        dsimp only [LR, postBPPToLabeledRects] at hm
        rw [hω'] at hm
        by_cases hlt : idx.val % 2 ^ c < (PiFam ω).leafCount
        · simp only [hlt, ↓reduceDIte] at hm
          cases hlv : (PiFam ω).leafOutput ⟨idx.val % 2 ^ c, hlt⟩
          · simp only [hlv, mem_protocolLeafRect_iff] at hm
            exact (congrArg Fin.val hm).symm
          · simp only [hlv, mem_protocolLeafRect_iff] at hm
            exact (congrArg Fin.val hm).symm
          · simp [hlv, CommRect.empty, CommRect.mem] at hm
        · simp only [hlt, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
            decide_false, Bool.and_self, Bool.false_eq_true] at hm
      have hr1 := hrem_eq idx₁ rfl h₁.1
      have hr2 := hrem_eq idx₂ hdiv.symm h₂.1
      ext
      rw [← Nat.div_add_mod idx₁.val (2 ^ c), ← Nat.div_add_mod idx₂.val (2 ^ c), hdiv, hr1, hr2]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      let ℓ := (PiFam ω).leaf x y
      let rem := ℓ.val
      have hrem_card : rem < (PiFam ω).leafCount := ℓ.isLt
      have hcard_le : (PiFam ω).leafCount ≤ 2 ^ c :=
        le_trans (Protocol.leafCount_le_two_pow_depth (PiFam ω))
          (Nat.pow_le_pow_right (by omega) (hdepth ω))
      have hrem_lt : rem < 2 ^ c := lt_of_lt_of_le hrem_card hcard_le
      let idxVal := ω.val * 2 ^ c + rem
      have hidx_lt : idxVal < 2 ^ (r + c) := by
        rw [pow_add]
        have hω1 : ω.val + 1 ≤ 2 ^ r := ω.isLt
        calc
          ω.val * 2 ^ c + rem < ω.val * 2 ^ c + 2 ^ c := by omega
          _ = (ω.val + 1) * 2 ^ c := by ring
          _ ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right _ hω1
      have hdiv : idxVal / 2 ^ c = ω.val := by
        dsimp only [idxVal]
        have hpos_c : 0 < 2 ^ c := Nat.two_pow_pos c
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_c, Nat.div_eq_of_lt hrem_lt, zero_add]
      have hmod : idxVal % 2 ^ c = rem := by
        dsimp only [idxVal]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
      refine ⟨⟨idxVal, hidx_lt⟩, ?_, Fin.ext hdiv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LR, postBPPToLabeledRects]
      have hω_eq : (⟨idxVal / 2 ^ c,
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx_lt (by rw [pow_add]; ring))⟩ : Fin (2 ^ r)) =
          ω := Fin.ext hdiv
      rw [hω_eq]
      simp only [hmod, hrem_card, ↓reduceDIte]
      have heta : (⟨rem, hrem_card⟩ : Fin (PiFam ω).leafCount) = ℓ := Fin.eta _ _
      rw [heta]
      have hlv : (PiFam ω).leafOutput ℓ = TernaryOut.ofBool b := by
        rw [← Protocol.run_eq_leafOutput_leaf]; exact hω
      cases b <;> simp [hlv, TernaryOut.ofBool, mem_protocolLeafRect_iff, ℓ]
  have hhp := hPost x y hdom
  unfold unifCoinWeight
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hbij (!(F.val x y)), hbij (F.val x y)]
  have hpos : (0 : ℝ) < (2 ^ (r + c) : ℝ) := by positivity
  have hnat : (2 * (Finset.univ.filter
      (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = TernaryOut.ofBool (!(F.val x y)))).card : ℝ) <
      ((Finset.univ.filter
      (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = TernaryOut.ofBool (F.val x y))).card : ℝ) := by
    exact_mod_cast hhp
  have hdiv := div_lt_div_of_pos_right hnat hpos
  have h1 : (2 * ((Finset.univ.filter
      (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = TernaryOut.ofBool (!(F.val x y)))).card : ℝ)) /
      (2 ^ (r + c) : ℝ) =
      2 * (((Finset.univ.filter
      (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = TernaryOut.ofBool (!(F.val x y)))).card : ℝ) *
      ((1 : ℝ) / (2 ^ (r + c) : ℝ))) := by ring
  have h2 : (((Finset.univ.filter
      (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = TernaryOut.ofBool (F.val x y))).card : ℝ)) /
      (2 ^ (r + c) : ℝ) =
      ((Finset.univ.filter
      (fun ω : Fin (2 ^ r) => (PiFam ω).run x y = TernaryOut.ofBool (F.val x y))).card : ℝ) *
      ((1 : ℝ) / (2 ^ (r + c) : ℝ)) := by ring
  linarith

/-- Labeled-rectangle family compiling a `DP^cc` protocol into `UPostBPP_□^cc` (`4 * 2^k` slots). -/
def dpToUPostBPPRects {X Y : Type} [Fintype X] [Fintype Y] {k : ℕ}
    (PiFam : DPProtocol X Y k) : LabeledRectFamily X Y (k + 2) where
  rects := fun i =>
    if h0 : i.val < 2 ^ k then
      PiFam.neg.rects ⟨i.val, h0⟩
    else if h1 : i.val < 2 * 2 ^ k then
      PiFam.pos.rects ⟨i.val - 2 ^ k, by omega⟩
    else if i.val = 2 * 2 ^ k then
      CommRect.univ X Y
    else
      CommRect.empty X Y
  labels := fun i =>
    decide (2 ^ k ≤ i.val ∧ i.val < 2 * 2 ^ k)

/-- Geometric reverse-lexicographic weights (`1`, `1 / (3 · 2^k)`, `1 / (9 · 4^k)`) normalized over
`Fin (2 ^ (k + 2))`. -/
noncomputable def dpSuperWitnessWeight (k : ℕ) : Fin (2 ^ (k + 2)) → ℝ :=
  let Z : ℝ := (2 ^ k : ℝ) + (1 / 3 : ℝ) + (1 / (9 * (4 ^ k : ℝ)))
  fun i =>
    (if i.val < 2 ^ k then (1 : ℝ)
     else if i.val < 2 * 2 ^ k then (1 : ℝ) / (3 * (2 ^ k : ℝ))
     else if i.val = 2 * 2 ^ k then (1 : ℝ) / (9 * (4 ^ k : ℝ))
     else 0) / Z

/-- **`DP^cc ⊆ UPostBPP_□^cc`** via geometric super-witness weighting at cost `k + 2`. -/
theorem dp_to_upostBPPRect {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {k : ℕ}
    {PiFam : DPProtocol X Y k} {F : CommProb X Y} (hDP : ComputesDP PiFam F) :
    ComputesUPostBPPRect (dpSuperWitnessWeight k) (dpToUPostBPPRects PiFam) F := by
  let Z : ℝ := (2 ^ k : ℝ) + (1 / 3 : ℝ) + (1 / (9 * (4 ^ k : ℝ)))
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hZ_pos : 0 < Z := by unfold Z; positivity
  let rawW : Fin (2 ^ (k + 2)) → ℝ := fun i =>
    if i.val < 2 ^ k then (1 : ℝ)
    else if i.val < 2 * 2 ^ k then (1 : ℝ) / (3 * (2 ^ k : ℝ))
    else if i.val = 2 * 2 ^ k then (1 : ℝ) / (9 * (4 ^ k : ℝ))
    else 0
  have hpow4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  let S_neg : Finset (Fin (2 ^ (k + 2))) := Finset.univ.filter fun i => i.val < 2 ^ k
  let S_pos : Finset (Fin (2 ^ (k + 2))) :=
    Finset.univ.filter fun i => 2 ^ k ≤ i.val ∧ i.val < 2 * 2 ^ k
  let i_def : Fin (2 ^ (k + 2)) := ⟨2 * 2 ^ k, by rw [hpow4]; have := Nat.two_pow_pos k; omega⟩
  have hcard_neg : S_neg.card = 2 ^ k := by
    trans (Finset.univ : Finset (Fin (2 ^ k))).card
    · refine Finset.card_bij
        (fun (i : Fin (2 ^ (k + 2))) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (2 ^ k)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := 2 ^ k)) h))
        (fun w _ => ⟨⟨w.val, lt_of_lt_of_le w.isLt (by rw [hpow4]; omega)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.isLt⟩, rfl⟩)
    · simp
  have hcard_pos : S_pos.card = 2 ^ k := by
    trans (Finset.univ : Finset (Fin (2 ^ k))).card
    · refine Finset.card_bij
        (fun (i : Fin (2 ^ (k + 2))) hi =>
          (⟨i.val - 2 ^ k, by have h := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (2 ^ k)))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ h₁ i₂ h₂ h => by
          have v := congrArg (Fin.val (n := 2 ^ k)) h
          dsimp only at v
          have b₁ := (Finset.mem_filter.mp h₁).2.1
          have b₂ := (Finset.mem_filter.mp h₂).2.1
          exact Fin.ext (by omega))
        (fun w _ => ⟨⟨w.val + 2 ^ k, by rw [hpow4]; have := w.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := w.isLt; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
    · simp
  have hraw_sum : (∑ i : Fin (2 ^ (k + 2)), rawW i) = Z := by
    have hrest : ∀ i : Fin (2 ^ (k + 2)),
        i ∉ S_neg → i ∉ S_pos → i ≠ i_def → rawW i = 0 := by
      intro i hn hp hd
      have h1 : ¬(i.val < 2 ^ k) := fun h => hn (by simp [S_neg, h])
      have h2 : ¬(i.val < 2 * 2 ^ k) := fun h => hp (by simp [S_pos]; omega)
      have h3 : i.val ≠ 2 * 2 ^ k := fun h => hd (Fin.ext h)
      simp [rawW, h1, h2, h3]
    have hd1 : Disjoint S_neg S_pos := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hd2 : i_def ∉ S_neg ∪ S_pos := by
      simp [S_neg, S_pos, i_def]
    have hsupp : (∑ i : Fin (2 ^ (k + 2)), rawW i) =
        ∑ i ∈ insert i_def (S_neg ∪ S_pos), rawW i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at hi
      exact hrest i hi.2.1 hi.2.2 hi.1
    rw [hsupp, Finset.sum_insert hd2, Finset.sum_union hd1]
    have hs_neg : (∑ i ∈ S_neg, rawW i) = (2 ^ k : ℝ) := by
      have hc : ∀ i ∈ S_neg, rawW i = 1 := fun i hi => by
        have h := (Finset.mem_filter.mp hi).2; simp [rawW, h]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_neg, nsmul_eq_mul, mul_one]
      push_cast; rfl
    have hs_pos : (∑ i ∈ S_pos, rawW i) = 1 / 3 := by
      have hc : ∀ i ∈ S_pos, rawW i = (1 : ℝ) / (3 * (2 ^ k : ℝ)) := fun i hi => by
        rcases (Finset.mem_filter.mp hi).2 with ⟨_, hlt⟩
        have hn : ¬(i.val < 2 ^ k) := by omega
        simp [rawW, hn, hlt]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_pos, nsmul_eq_mul]
      push_cast
      field_simp [h2k_pos.ne']
    have hs_def : rawW i_def = 1 / (9 * (4 ^ k : ℝ)) := by
      simp [rawW, i_def]
    rw [hs_def, hs_neg, hs_pos]
    unfold Z
    ring
  have hpw : IsProbWeight (dpSuperWitnessWeight k) := by
    refine ⟨fun i => ?_, ?_⟩
    · change 0 ≤ rawW i / Z
      refine div_nonneg ?_ hZ_pos.le
      dsimp only [rawW]
      split_ifs <;> positivity
    · change (∑ i, rawW i / Z) = 1
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hraw_sum]
      exact mul_inv_cancel₀ hZ_pos.ne'
  refine ⟨hpw, fun x y hdom => ?_⟩
  have hF_eq := (hDP x y hdom).symm
  let LR := dpToUPostBPPRects PiFam
  let T_set := Finset.univ.filter fun i : Fin (2 ^ (k + 2)) =>
    (LR.rects i).mem x y = true ∧ LR.labels i = true
  let F_set := Finset.univ.filter fun i : Fin (2 ^ (k + 2)) =>
    (LR.rects i).mem x y = true ∧ LR.labels i = false
  have hT_sub : T_set ⊆ S_pos := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨_, hlab⟩
    simp only [LR, dpToUPostBPPRects, decide_eq_true_eq] at hlab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlab⟩
  have hT_upper : (∑ i ∈ T_set, rawW i) ≤ 1 / 3 := by
    calc
      (∑ i ∈ T_set, rawW i) ≤ ∑ i ∈ S_pos, rawW i :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun i _ _ => by
          dsimp only [rawW]; split_ifs <;> positivity
      _ = 1 / 3 := by
        have hc : ∀ i ∈ S_pos, rawW i = (1 : ℝ) / (3 * (2 ^ k : ℝ)) := fun i hi => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨_, hlt⟩
          have hn : ¬(i.val < 2 ^ k) := by omega
          simp [rawW, hn, hlt]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_pos, nsmul_eq_mul]
        push_cast
        field_simp [h2k_pos.ne']
  have hi_def_in_F : i_def ∈ F_set := by
    simp [F_set, LR, dpToUPostBPPRects, i_def, CommRect.univ, CommRect.mem]
  suffices hraw_ineq :
      2 * (∑ i ∈ Finset.univ.filter
        (fun i => (LR.rects i).mem x y = true ∧ LR.labels i = !(F.val x y)), rawW i) <
      (∑ i ∈ Finset.univ.filter
        (fun i => (LR.rects i).mem x y = true ∧ LR.labels i = F.val x y), rawW i) by
    change 2 * (∑ i ∈ _, rawW i / Z) < (∑ i ∈ _, rawW i / Z)
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    have := mul_lt_mul_of_pos_right hraw_ineq (inv_pos.mpr hZ_pos)
    linarith
  by_cases hneg : 1 ≤ PiFam.neg.hitCount x y
  · have hFv : F.val x y = false := by
      rw [hF_eq, DPProtocol.eval]
      have hne0 : PiFam.neg.hitCount x y ≠ 0 := by omega
      simp [hne0]
    rw [hFv]
    simp only [Bool.not_false]
    change 2 * (∑ i ∈ T_set, rawW i) < ∑ i ∈ F_set, rawW i
    rcases Finset.one_le_card.mp hneg with ⟨w, hw⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    let i_w : Fin (2 ^ (k + 2)) := ⟨w.val, by rw [hpow4]; have := w.isLt; omega⟩
    have hiw_F : i_w ∈ F_set := by
      simp [F_set, LR, dpToUPostBPPRects, i_w, w.isLt, hw]
    have hiw_W : rawW i_w = 1 := by simp [rawW, i_w, w.isLt]
    have hle1 : (1 : ℝ) ≤ ∑ i ∈ F_set, rawW i := by
      rw [← hiw_W]
      exact Finset.single_le_sum
        (fun j _ => by dsimp only [rawW]; split_ifs <;> positivity) hiw_F
    linarith
  · have hneg0 : PiFam.neg.hitCount x y = 0 := by omega
    have hF_eq_singleton : F_set = {i_def} := by
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hm, hlab⟩
        simp only [LR, dpToUPostBPPRects] at hm hlab
        by_cases h0 : i.val < 2 ^ k
        · simp only [h0, ↓reduceDIte] at hm
          have hc1 : 1 ≤ PiFam.neg.hitCount x y :=
            Finset.one_le_card.mpr ⟨⟨i.val, h0⟩, by simp [hm]⟩
          omega
        · simp only [h0, ↓reduceDIte] at hm
          by_cases h1 : i.val < 2 * 2 ^ k
          · have : decide (2 ^ k ≤ i.val ∧ i.val < 2 * 2 ^ k) = true := by
              simp; omega
            rw [this] at hlab
            cases hlab
          · simp only [h1, ↓reduceDIte] at hm
            by_cases h2 : i.val = 2 * 2 ^ k
            · exact Fin.ext h2
            · simp only [h2, ↓reduceIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
                decide_false, Bool.and_self, Bool.false_eq_true] at hm
      · rintro rfl; exact hi_def_in_F
    have hF_sum : (∑ i ∈ F_set, rawW i) = (1 : ℝ) / (9 * (4 ^ k : ℝ)) := by
      rw [hF_eq_singleton, Finset.sum_singleton]
      simp [rawW, i_def]
    by_cases hpos : 1 ≤ PiFam.pos.hitCount x y
    · have hFv : F.val x y = true := by
        rw [hF_eq, DPProtocol.eval]; simp [hpos, hneg0]
      rw [hFv]
      simp only [Bool.not_true]
      change 2 * (∑ i ∈ F_set, rawW i) < ∑ i ∈ T_set, rawW i
      rcases Finset.one_le_card.mp hpos with ⟨w, hw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      let i_w : Fin (2 ^ (k + 2)) := ⟨w.val + 2 ^ k, by rw [hpow4]; have := w.isLt; omega⟩
      have hiw_T : i_w ∈ T_set := by
        have hn0 : ¬(w.val + 2 ^ k < 2 ^ k) := by omega
        have hl1 : w.val + 2 ^ k < 2 * 2 ^ k := by have := w.isLt; omega
        simp [T_set, LR, dpToUPostBPPRects, i_w, hn0, hl1, hw]
      have hiw_W : rawW i_w = (1 : ℝ) / (3 * (2 ^ k : ℝ)) := by
        have hn0 : ¬(w.val + 2 ^ k < 2 ^ k) := by omega
        have hl1 : w.val + 2 ^ k < 2 * 2 ^ k := by have := w.isLt; omega
        simp [rawW, i_w, hn0, hl1]
      have hT_lb : (1 : ℝ) / (3 * (2 ^ k : ℝ)) ≤ ∑ i ∈ T_set, rawW i := by
        rw [← hiw_W]
        exact Finset.single_le_sum
          (fun j _ => by dsimp only [rawW]; split_ifs <;> positivity) hiw_T
      rw [hF_sum]
      have h4k_eq : (4 ^ k : ℝ) = (2 ^ k : ℝ) * (2 ^ k : ℝ) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      have h1_le_2k : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.two_pow_pos k
      have hgap : 2 * ((1 : ℝ) / (9 * (4 ^ k : ℝ))) < (1 : ℝ) / (3 * (2 ^ k : ℝ)) := by
        have hl : 2 * ((1 : ℝ) / (9 * (4 ^ k : ℝ))) = (2 : ℝ) / (9 * (4 ^ k : ℝ)) := by ring
        rw [hl, div_lt_div_iff₀ (by positivity) (by positivity), h4k_eq]
        nlinarith
      linarith
    · have hpos0 : ¬(1 ≤ PiFam.pos.hitCount x y) := hpos
      have hFv : F.val x y = false := by
        rw [hF_eq, DPProtocol.eval]; simp [hpos0]
      rw [hFv]
      simp only [Bool.not_false]
      change 2 * (∑ i ∈ T_set, rawW i) < ∑ i ∈ F_set, rawW i
      have hT_emp : T_set = ∅ := by
        ext i
        simp only [Finset.notMem_empty, iff_false]
        intro hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hm, hlab⟩
        simp only [LR, dpToUPostBPPRects, decide_eq_true_eq] at hm hlab
        have hn0 : ¬(i.val < 2 ^ k) := by omega
        simp only [hn0, ↓reduceDIte, hlab.2] at hm
        have hc1 : 1 ≤ PiFam.pos.hitCount x y :=
          Finset.one_le_card.mpr ⟨⟨i.val - 2 ^ k, by omega⟩, by simp [hm]⟩
        exact hpos0 hc1
      rw [hT_emp, Finset.sum_empty, mul_zero, hF_sum]
      positivity

/-- Symmetric witness-certification compiler `P^{NP[1],cc} → S_2^cc` of parameter `k + 1` and
deterministic depth `≤ base.depth + 4`. -/
def pNP1ToS2P {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    (PiFam : PNP1Protocol X Y Bool k) : S2PProtocol X Y (k + 1) where
  table := fun w₀ w₁ =>
    PiFam.base.bind fun leafData =>
      let checkWit : Fin (2 ^ (k + 1)) → Protocol X Y Bool := fun u =>
        if hu : u.val < 2 ^ k then
          (leafData.1.rects ⟨u.val, hu⟩).testProto true false
        else
          .output false
      (checkWit w₁).bind fun b₁ =>
        if b₁ then .output (leafData.2 true)
        else (checkWit w₀).bind fun b₀ =>
          if b₀ then .output (leafData.2 true) else .output (leafData.2 false)

/-- **`P^{NP[1],cc} ⊆ S_2^cc`**. -/
theorem pNP1_to_s2p {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    {PiFam : PNP1Protocol X Y Bool k} {F : CommProb X Y} (hPiFam : ComputesPNP1 PiFam F) :
    (pNP1ToS2P PiFam).commCost ≤ PiFam.base.depth + 4 ∧ ComputesS2P (pNP1ToS2P PiFam) F := by
  refine ⟨?_, fun x y hdom => ?_⟩
  · unfold S2PProtocol.commCost pNP1ToS2P
    refine Finset.sup_le fun ⟨w₀, w₁⟩ _ => ?_
    refine Protocol.depth_bind_le (d := 4) fun leafData => ?_
    refine le_trans (Protocol.depth_bind_le (d := 2) fun b₁ => ?_) ?_
    · split_ifs
      · simp
      · refine le_trans (Protocol.depth_bind_le (d := 0) fun b₀ => ?_) ?_
        · split_ifs <;> simp
        · dsimp only
          split_ifs with hu0
          · have h2 := CommRect.depth_testProto_le (leafData.1.rects ⟨w₀.val, hu0⟩) true false
            omega
          · simp
    · dsimp only
      split_ifs with hu1
      · have h2 := CommRect.depth_testProto_le (leafData.1.rects ⟨w₁.val, hu1⟩) true false
        omega
      · simp
  · have heval := hPiFam x y hdom
    unfold PNP1Protocol.eval at heval
    let ld := PiFam.base.run x y
    let dummy : Fin (2 ^ (k + 1)) := ⟨2 ^ k, by rw [pow_succ]; have := Nat.two_pow_pos k; omega⟩
    let checkProto : Fin (2 ^ (k + 1)) → Protocol X Y Bool := fun u =>
      if hu : u.val < 2 ^ k then (ld.1.rects ⟨u.val, hu⟩).testProto true false else .output false
    have hrun_table : ∀ w₀ w₁ : Fin (2 ^ (k + 1)),
        ((pNP1ToS2P PiFam).table w₀ w₁).run x y =
          if (checkProto w₁).run x y then ld.2 true
          else if (checkProto w₀).run x y then ld.2 true
          else ld.2 false := by
      intro w₀ w₁
      unfold pNP1ToS2P
      rw [Protocol.run_bind]
      change ((checkProto w₁).bind fun b₁ =>
        if b₁ then Protocol.output (ld.2 true)
        else (checkProto w₀).bind fun b₀ =>
          if b₀ then Protocol.output (ld.2 true) else Protocol.output (ld.2 false)).run x y = _
      rw [Protocol.run_bind]
      cases (checkProto w₁).run x y
      · simp only [Bool.false_eq_true, ↓reduceIte, Protocol.run_bind]
        cases (checkProto w₀).run x y <;> rfl
      · simp
    have hcheck_valid : ∀ u : Fin (2 ^ (k + 1)),
        (checkProto u).run x y = true → 1 ≤ ld.1.hitCount x y := by
      intro u hm
      dsimp only [checkProto] at hm
      by_cases hu : u.val < 2 ^ k
      · simp only [hu, ↓reduceDIte, CommRect.run_testProto] at hm
        have hmem : (ld.1.rects ⟨u.val, hu⟩).mem x y = true := by
          cases h : (ld.1.rects ⟨u.val, hu⟩).mem x y <;> simp [h] at hm ⊢
        exact Finset.one_le_card.mpr ⟨⟨u.val, hu⟩, by simp [hmem]⟩
      · simp only [hu, ↓reduceDIte, Protocol.run_output, Bool.false_eq_true] at hm
    have hcheck_dummy : (checkProto dummy).run x y = false := by
      dsimp only [checkProto]
      have hdum : ¬(dummy.val < 2 ^ k) := by simp [dummy]
      simp [hdum]
    cases hF : F.val x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hwit : 1 ≤ ld.1.hitCount x y
      · have ho : ld.2 true = false := by simpa [ld, hwit, hF] using heval
        rcases Finset.one_le_card.mp hwit with ⟨w, hw⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        let w₀ : Fin (2 ^ (k + 1)) := ⟨w.val, by have := w.isLt; rw [pow_succ]; omega⟩
        have hcw : (checkProto w₀).run x y = true := by
          dsimp only [checkProto, w₀]
          simp [w.isLt, hw]
        refine ⟨w₀, fun w₁ => ?_⟩
        rw [hrun_table, hcw]
        cases (checkProto w₁).run x y <;> simp [ho]
      · have ho : ld.2 false = false := by simpa [ld, hwit, hF] using heval
        refine ⟨dummy, fun w₁ => ?_⟩
        have hc1 : (checkProto w₁).run x y = false := by
          cases h : (checkProto w₁).run x y
          · rfl
          · exact absurd (hcheck_valid w₁ h) hwit
        rw [hrun_table, hc1, hcheck_dummy]
        simp [ho]
    · simp only [↓reduceIte]
      by_cases hwit : 1 ≤ ld.1.hitCount x y
      · have ho : ld.2 true = true := by simpa [ld, hwit, hF] using heval
        rcases Finset.one_le_card.mp hwit with ⟨w, hw⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        let w₁ : Fin (2 ^ (k + 1)) := ⟨w.val, by have := w.isLt; rw [pow_succ]; omega⟩
        have hcw : (checkProto w₁).run x y = true := by
          dsimp only [checkProto, w₁]
          simp [w.isLt, hw]
        refine ⟨w₁, fun w₀ => ?_⟩
        rw [hrun_table, hcw]
        simp [ho]
      · have ho : ld.2 false = true := by simpa [ld, hwit, hF] using heval
        refine ⟨dummy, fun w₀ => ?_⟩
        have hc0 : (checkProto w₀).run x y = false := by
          cases h : (checkProto w₀).run x y
          · rfl
          · exact absurd (hcheck_valid w₀ h) hwit
        rw [hrun_table, hcheck_dummy, hc0]
        simp [ho]

/-- Coordinatewise XOR on `BitString r`. -/
def xorCoins {r : ℕ} (a b : BitString r) : BitString r :=
  fun i => xor (a i) (b i)

@[simp]
theorem xorCoins_cancel_left {r : ℕ} (a b : BitString r) :
    xorCoins a (xorCoins a b) = b := by
  funext i; unfold xorCoins; cases a i <;> cases b i <;> rfl

@[simp]
theorem xorCoins_cancel_right {r : ℕ} (a b : BitString r) :
    xorCoins (xorCoins a b) b = a := by
  funext i; unfold xorCoins; cases a i <;> cases b i <;> rfl

/-- Counting lemma for probabilistic shift arguments: if `1 ≤ t`, `M ≤ 2 ^ t`, and `2 * b < 2 ^ r`,
then `M * b ^ t < (2 ^ r) ^ t`. -/
theorem shift_tuple_bad_card_lt {r t M b : ℕ} (ht : 1 ≤ t) (hM : M ≤ 2 ^ t)
    (hb : 2 * b < 2 ^ r) :
    M * b ^ t < (2 ^ r) ^ t := by
  have hpow := Nat.pow_lt_pow_left hb (by omega : t ≠ 0)
  rw [mul_pow] at hpow
  exact lt_of_le_of_lt (Nat.mul_le_mul_right (b ^ t) hM) hpow

/-- Shift-based compiler `MA^cc → S_2^cc` with `t₀ = k + r + 1` and `t₁ = r * t₀ + 1`. -/
noncomputable def maToS2P {X Y : Type} {k r : ℕ}
    (PiFam : Fin (2 ^ k) → BitString r → Protocol X Y Bool) :
    S2PProtocol X Y (k + (r * (k + r + 1) + 1) * r) where
  table := fun w₀ w₁ =>
    let t₀ := k + r + 1
    let t₁ := r * t₀ + 1
    let eqv1 : (Fin (2 ^ k) × (Fin t₁ → BitString r)) ≃ Fin (2 ^ (k + t₁ * r)) :=
      Fintype.equivFinOfCardEq (by
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
        conv_rhs => rw [show k + t₁ * r = k + r * t₁ by ring, pow_add, pow_mul])
    let eqv0 : (Fin t₀ → BitString r) ≃ Fin (2 ^ (t₀ * r)) :=
      Fintype.equivFinOfCardEq (by
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        conv_rhs => rw [Nat.mul_comm t₀ r, pow_mul])
    let ms := eqv1.symm w₁
    let u : Fin t₀ → BitString r :=
      if h : w₀.val < 2 ^ (t₀ * r) then eqv0.symm ⟨w₀.val, h⟩ else fun _ _ => false
    detSeqOr t₁ (fun i => detSeqAnd t₀ (fun j => PiFam ms.1 (xorCoins (ms.2 i) (u j))))

/-- **Shift-based `MA^cc ⊆ S_2^cc`** (specializing at `k = 0` to `BPP^cc ⊆ S_2^cc`): any
Merlin–Arthur protocol over `BitString r` with witness length `k`, deterministic depth `≤ c`,
and coin error count `≤ b` satisfying `2 * ((k + r + 1) * b) < 2 ^ r` compiles into an `S_2^cc`
protocol of parameter `k + (r * (k + r + 1) + 1) * r` and depth
`≤ (r * (k + r + 1) + 1) * ((k + r + 1) * c)`. -/
theorem ma_to_s2p {X Y : Type} {k r b c : ℕ}
    (PiFam : Fin (2 ^ k) → BitString r → Protocol X Y Bool) (F : CommProb X Y)
    (hrb : 2 * ((k + r + 1) * b) < 2 ^ r)
    (hdepth : ∀ m v, (PiFam m v).depth ≤ c)
    (hMA : ∀ x y, F.dom x y = true →
      if F.val x y then
        ∃ m : Fin (2 ^ k), (Finset.univ.filter fun v => (PiFam m v).run x y = false).card ≤ b
      else
        ∀ m : Fin (2 ^ k), (Finset.univ.filter fun v => (PiFam m v).run x y = true).card ≤ b) :
    (maToS2P PiFam).commCost ≤ (r * (k + r + 1) + 1) * ((k + r + 1) * c) ∧
    ComputesS2P (maToS2P PiFam) F := by
  let t₀ := k + r + 1
  let t₁ := r * t₀ + 1
  refine ⟨?_, fun x y hdom => ?_⟩
  · unfold S2PProtocol.commCost maToS2P
    refine Finset.sup_le fun _ _ => ?_
    dsimp only
    exact depth_detSeqOr_le t₁ _ fun _ => depth_detSeqAnd_le t₀ _ fun _ => hdepth _ _
  · let eqv1 : (Fin (2 ^ k) × (Fin t₁ → BitString r)) ≃ Fin (2 ^ (k + t₁ * r)) :=
      Fintype.equivFinOfCardEq (by
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
        conv_rhs => rw [show k + t₁ * r = k + r * t₁ by ring, pow_add, pow_mul])
    let eqv0 : (Fin t₀ → BitString r) ≃ Fin (2 ^ (t₀ * r)) :=
      Fintype.equivFinOfCardEq (by
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        conv_rhs => rw [Nat.mul_comm t₀ r, pow_mul])
    have hpow_le : 2 ^ (t₀ * r) ≤ 2 ^ (k + t₁ * r) := by
      refine Nat.pow_le_pow_right (by omega) ?_
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · have : t₀ ≤ r * t₀ + 1 := by
          have : 1 * t₀ ≤ r * t₀ := Nat.mul_le_mul_right t₀ hr_pos
          omega
        have hm : t₀ * r ≤ t₁ * r := Nat.mul_le_mul_right r this
        omega
    have hm := hMA x y hdom
    cases hF : F.val x y
    · simp only [hF, Bool.false_eq_true, ↓reduceIte] at hm ⊢
      let A : Fin (2 ^ k) → Finset (BitString r) := fun m =>
        Finset.univ.filter fun v => (PiFam m v).run x y = true
      let BadU : Finset (Fin t₀ → BitString r) := Finset.univ.filter fun u =>
        ∃ mz : Fin (2 ^ k) × BitString r, ∀ j : Fin t₀, xorCoins mz.2 (u j) ∈ A mz.1
      have hsub : BadU ⊆ (Finset.univ : Finset (Fin (2 ^ k) × BitString r)).biUnion fun mz =>
          Finset.univ.filter fun u : Fin t₀ → BitString r =>
            ∀ j : Fin t₀, xorCoins mz.2 (u j) ∈ A mz.1 := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨mz, hmz⟩
        exact Finset.mem_biUnion.mpr ⟨mz, Finset.mem_univ mz, by simp [hmz]⟩
      have hcard_mz : ∀ mz : Fin (2 ^ k) × BitString r,
          (Finset.univ.filter fun u : Fin t₀ → BitString r =>
            ∀ j : Fin t₀, xorCoins mz.2 (u j) ∈ A mz.1).card ≤ b ^ t₀ := by
        intro mz
        let PA : Finset (Fin t₀ → BitString r) := Fintype.piFinset fun _ => A mz.1
        have hinj : (Finset.univ.filter fun u : Fin t₀ → BitString r =>
            ∀ j : Fin t₀, xorCoins mz.2 (u j) ∈ A mz.1).card ≤ PA.card := by
          refine Finset.card_le_card_of_injOn (fun u j => xorCoins mz.2 (u j))
            (fun u hu => Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hu).2)
            (fun u₁ _ u₂ _ h => by
              funext j
              have hj := congrFun h j
              dsimp only at hj
              rw [← xorCoins_cancel_left mz.2 (u₁ j), ← xorCoins_cancel_left mz.2 (u₂ j), hj])
        calc
          _ ≤ PA.card := hinj
          _ = (A mz.1).card ^ t₀ := by simp [PA, Fintype.card_piFinset]
          _ ≤ b ^ t₀ := Nat.pow_le_pow_left (hm mz.1) t₀
      have h2b : 2 * b < 2 ^ r := by
        have ht0_pos : 1 ≤ t₀ := by dsimp [t₀]; omega
        have hle_tb : 2 * b ≤ 2 * (t₀ * b) := by nlinarith
        dsimp only [t₀] at hle_tb
        omega
      have hBadU_lt : BadU.card < (Finset.univ : Finset (Fin t₀ → BitString r)).card := by
        have hle1 : BadU.card ≤ (2 ^ k * 2 ^ r) * b ^ t₀ := by
          calc
            BadU.card ≤ ((Finset.univ : Finset (Fin (2 ^ k) × BitString r)).biUnion _).card :=
              Finset.card_le_card hsub
            _ ≤ ∑ mz : Fin (2 ^ k) × BitString r, _ := Finset.card_biUnion_le
            _ ≤ ∑ _mz : Fin (2 ^ k) × BitString r, b ^ t₀ :=
              Finset.sum_le_sum fun mz _ => hcard_mz mz
            _ = (2 ^ k * 2 ^ r) * b ^ t₀ := by simp
        have hM : 2 ^ k * 2 ^ r ≤ 2 ^ t₀ := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by dsimp [t₀]; omega)
        have hlt := shift_tuple_bad_card_lt (by dsimp [t₀]; omega) hM h2b
        have hcu : (Finset.univ : Finset (Fin t₀ → BitString r)).card = (2 ^ r) ^ t₀ := by simp
        rw [hcu]
        exact lt_of_le_of_lt hle1 hlt
      rcases (Finset.sdiff_nonempty.mpr fun hs =>
          not_le_of_gt hBadU_lt (Finset.card_le_card hs)) with ⟨u₀, hu₀⟩
      have hgood : ∀ (m : Fin (2 ^ k)) (z : BitString r), ∃ j : Fin t₀,
          (PiFam m (xorCoins z (u₀ j))).run x y = false := by
        intro m z
        have hnot : u₀ ∉ BadU := (Finset.mem_sdiff.mp hu₀).2
        simp only [BadU, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_forall] at hnot
        rcases hnot (m, z) with ⟨j, hj⟩
        refine ⟨j, ?_⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases h : (PiFam m (xorCoins z (u₀ j))).run x y <;> simp_all
      let c0 := eqv0 u₀
      let w₀ : Fin (2 ^ (k + t₁ * r)) := ⟨c0.val, lt_of_lt_of_le c0.isLt hpow_le⟩
      refine ⟨w₀, fun w₁ => ?_⟩
      simp only [maToS2P]
      change (detSeqOr t₁ _).run x y = false
      rw [run_detSeqOr, decide_eq_false_iff_not]
      rintro ⟨i, hi⟩
      rw [run_detSeqAnd, decide_eq_true_eq] at hi
      have hw0_lt : w₀.val < 2 ^ (t₀ * r) := c0.isLt
      have hu_eq : (if h : w₀.val < 2 ^ (t₀ * r) then eqv0.symm ⟨w₀.val, h⟩
          else fun _ _ => false) = u₀ := by
        simp only [hw0_lt, ↓reduceDIte]
        exact eqv0.symm_apply_apply u₀
      rcases hgood (eqv1.symm w₁).1 ((eqv1.symm w₁).2 i) with ⟨j, hj⟩
      have hij := hi j
      rw [hu_eq] at hij
      rw [hij] at hj
      cases hj
    · simp only [hF, ↓reduceIte] at hm ⊢
      rcases hm with ⟨m₀, hm₀⟩
      let B : Finset (BitString r) := Finset.univ.filter fun v => (PiFam m₀ v).run x y = false
      let B_of_u : (Fin t₀ → BitString r) → Finset (BitString r) := fun u =>
        (Finset.univ : Finset (Fin t₀)).biUnion fun j =>
          Finset.univ.filter fun z : BitString r => xorCoins z (u j) ∈ B
      have hcard_Bu : ∀ u : Fin t₀ → BitString r, (B_of_u u).card ≤ t₀ * b := by
        intro u
        calc
          (B_of_u u).card ≤ ∑ j : Fin t₀,
              (Finset.univ.filter fun z : BitString r => xorCoins z (u j) ∈ B).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _j : Fin t₀, b := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hbij : (Finset.univ.filter fun z : BitString r =>
                xorCoins z (u j) ∈ B).card = B.card := by
              refine Finset.card_bij (fun z _ => xorCoins z (u j))
                (fun z hz => (Finset.mem_filter.mp hz).2)
                (fun z₁ _ z₂ _ h => by
                  have := congrArg (fun v => xorCoins v (u j)) h
                  simpa using this)
                (fun v hv => ⟨xorCoins v (u j), by simp [hv], xorCoins_cancel_right v (u j)⟩)
            rw [hbij]; exact hm₀
          _ = t₀ * b := by simp
      let BadS : Finset (Fin t₁ → BitString r) := Finset.univ.filter fun s =>
        ∃ u : Fin t₀ → BitString r, ∀ i : Fin t₁, s i ∈ B_of_u u
      have hsubS : BadS ⊆ (Finset.univ : Finset (Fin t₀ → BitString r)).biUnion fun u =>
          Fintype.piFinset (fun _ : Fin t₁ => B_of_u u) := by
        intro s hs
        rcases (Finset.mem_filter.mp hs).2 with ⟨u, hu⟩
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Fintype.mem_piFinset.mpr hu⟩
      have hBadS_lt : BadS.card < (Finset.univ : Finset (Fin t₁ → BitString r)).card := by
        have hle1 : BadS.card ≤ (2 ^ r) ^ t₀ * (t₀ * b) ^ t₁ := by
          calc
            BadS.card ≤ ((Finset.univ : Finset (Fin t₀ → BitString r)).biUnion _).card :=
              Finset.card_le_card hsubS
            _ ≤ ∑ u : Fin t₀ → BitString r,
                (Fintype.piFinset (fun _ : Fin t₁ => B_of_u u)).card := Finset.card_biUnion_le
            _ ≤ ∑ _u : Fin t₀ → BitString r, (t₀ * b) ^ t₁ := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact Nat.pow_le_pow_left (hcard_Bu u) t₁
            _ = (2 ^ r) ^ t₀ * (t₀ * b) ^ t₁ := by simp
        have hM : (2 ^ r) ^ t₀ ≤ 2 ^ t₁ := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by dsimp [t₁]; omega)
        have hlt := shift_tuple_bad_card_lt (by dsimp [t₁]; omega) hM hrb
        have hcs : (Finset.univ : Finset (Fin t₁ → BitString r)).card = (2 ^ r) ^ t₁ := by simp
        rw [hcs]
        exact lt_of_le_of_lt hle1 hlt
      rcases (Finset.sdiff_nonempty.mpr fun hs =>
          not_le_of_gt hBadS_lt (Finset.card_le_card hs)) with ⟨s₀, hs₀⟩
      have hnotS : s₀ ∉ BadS := (Finset.mem_sdiff.mp hs₀).2
      simp only [BadS, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_forall] at hnotS
      let w₁ := eqv1 (m₀, s₀)
      refine ⟨w₁, fun w₀ => ?_⟩
      simp only [maToS2P]
      change (detSeqOr t₁ _).run x y = true
      rw [run_detSeqOr, decide_eq_true_eq]
      let u : Fin t₀ → BitString r :=
        if h : w₀.val < 2 ^ (t₀ * r) then eqv0.symm ⟨w₀.val, h⟩ else fun _ _ => false
      rcases hnotS u with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [run_detSeqAnd, decide_eq_true_eq]
      intro j
      have hms : eqv1.symm w₁ = (m₀, s₀) := eqv1.symm_apply_apply (m₀, s₀)
      rw [hms]
      have hnotin : xorCoins (s₀ i) (u j) ∉ B := fun hmem =>
        hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hmem]⟩)
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hnotin
      cases hp : (PiFam m₀ (xorCoins (s₀ i) (u j))).run x y <;> simp_all

/-- Zero-error single-oracle compiler `BPP^cc → ZPP^{NP[1],cc}`. -/
noncomputable def bppToZPPNP1 {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {r c : ℕ}
    (PiFam : BitString r → Protocol X Y Bool) :
    Fin (2 ^ ((r + 1) * r)) → PNP1Protocol X Y TernaryOut (r + (r + 1) * c) :=
  let eqvS : (Fin (r + 1) → BitString r) ≃ Fin (2 ^ ((r + 1) * r)) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      rw [Nat.mul_comm (r + 1) r, pow_mul])
  let eqvW : (BitString r × (Fin (r + 1) → Fin (2 ^ c))) ≃ Fin (2 ^ (r + (r + 1) * c)) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      conv_rhs => rw [show r + (r + 1) * c = r + c * (r + 1) by ring, pow_add, pow_mul])
  fun coin =>
    let s := eqvS.symm coin
    ⟨(PiFam (s ⟨0, Nat.succ_pos r⟩)).bind fun b₀ =>
      .output
        (⟨fun w =>
          let ul := eqvW.symm w
          interRectFin fun i =>
            leafWitnessRect (PiFam (xorCoins (s i) ul.1)) (ul.2 i).val (!b₀)⟩,
         fun q => if q then .bot else TernaryOut.ofBool b₀)⟩

/-- **`BPP^cc ⊆ ZPP^{NP[1],cc}`**: any `BPP^cc` protocol over `BitString r` (`1 ≤ r`) with depth
`≤ c` and coin error count `≤ b` satisfying `8 * (r + 1) * b ≤ 2 ^ r` compiles into a
uniform-coin `ZPP^{NP[1],cc}` protocol of depth `≤ c`, witness length `r + (r + 1) * c`, and
abort probability `≤ 1 / 4`. -/
theorem bpp_to_zppNP1 {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {r b c : ℕ} (hr : 1 ≤ r)
    (PiFam : BitString r → Protocol X Y Bool) (F : CommProb X Y)
    (hrb : 8 * (r + 1) * b ≤ 2 ^ r)
    (hdepth : ∀ v, (PiFam v).depth ≤ c)
    (hBPP : ∀ x y, F.dom x y = true →
      (Finset.univ.filter fun v => (PiFam v).run x y ≠ F.val x y).card ≤ b) :
    (∀ coin, (bppToZPPNP1 (c := c) PiFam coin).base.depth ≤ c) ∧
    ComputesZPPNP1 (unifCoinWeight ((r + 1) * r))
      (bppToZPPNP1 (c := c) PiFam) F (1 / 4 : ℝ) := by
  let eqvS : (Fin (r + 1) → BitString r) ≃ Fin (2 ^ ((r + 1) * r)) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      conv_rhs => rw [Nat.mul_comm (r + 1) r, pow_mul])
  let eqvW : (BitString r × (Fin (r + 1) → Fin (2 ^ c))) ≃ Fin (2 ^ (r + (r + 1) * c)) :=
    Fintype.equivFinOfCardEq (by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      conv_rhs => rw [show r + (r + 1) * c = r + c * (r + 1) by ring, pow_add, pow_mul])
  refine ⟨fun coin => ?_, isProbWeight_unifCoinWeight _, fun x y hdom => ?_⟩
  · unfold bppToZPPNP1
    refine le_trans (Protocol.depth_bind_le (d := 0) fun _ => le_rfl) ?_
    have hc := hdepth
      ((eqvS.symm coin) ⟨0, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hr)⟩)
    omega
  · have heval_zpp : ∀ coin : Fin (2 ^ ((r + 1) * r)),
        (bppToZPPNP1 (c := c) PiFam coin).eval x y =
          if 1 ≤ ((bppToZPPNP1 (c := c) PiFam coin).base.run x y).1.hitCount x y then
            TernaryOut.bot
          else
            TernaryOut.ofBool ((PiFam ((eqvS.symm coin) ⟨0, Nat.succ_pos r⟩)).run x y) := by
      intro coin
      unfold PNP1Protocol.eval
      dsimp only
      by_cases h : 1 ≤ ((bppToZPPNP1 (c := c) PiFam coin).base.run x y).1.hitCount x y
      · simp only [h, decide_true, ↓reduceIte]
        unfold bppToZPPNP1
        rw [Protocol.run_bind]; rfl
      · simp only [h, decide_false, ↓reduceIte]
        unfold bppToZPPNP1
        rw [Protocol.run_bind]; rfl
    have hquery_iff : ∀ coin : Fin (2 ^ ((r + 1) * r)),
        let s := eqvS.symm coin
        let b₀ := (PiFam (s ⟨0, Nat.succ_pos r⟩)).run x y
        (1 ≤ ((bppToZPPNP1 (c := c) PiFam coin).base.run x y).1.hitCount x y) ↔
        ∃ u : BitString r, ∀ i : Fin (r + 1), (PiFam (xorCoins (s i) u)).run x y = !b₀ := by
      intro coin s b₀
      simp only [bppToZPPNP1, Protocol.run_bind, Protocol.run_output,
        RectFamily.hitCount, Finset.one_le_card]
      constructor
      · rintro ⟨w, hw⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interRectFin_iff,
          mem_leafWitnessRect_iff] at hw
        exact ⟨(eqvW.symm w).1, fun i => (hw i).2⟩
      · rintro ⟨u, hu⟩
        let ls : Fin (r + 1) → Fin (2 ^ c) := fun i =>
          let P_i := PiFam (xorCoins (s i) u)
          ⟨(P_i.leaf x y).val, lt_of_lt_of_le (P_i.leaf x y).isLt
            (le_trans (Protocol.leafCount_le_two_pow_depth P_i)
              (Nat.pow_le_pow_right (by omega) (hdepth (xorCoins (s i) u))))⟩
        let w := eqvW (u, ls)
        refine ⟨w, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_interRectFin_iff,
          mem_leafWitnessRect_iff]
        have hsymm : eqvW.symm w = (u, ls) := eqvW.symm_apply_apply (u, ls)
        rw [hsymm]
        intro i
        exact ⟨rfl, hu i⟩
    have hbad_le : (Finset.univ.filter fun v => (PiFam v).run x y ≠ F.val x y).card ≤ b :=
      hBPP x y hdom
    let BadV := Finset.univ.filter fun v : BitString r => (PiFam v).run x y ≠ F.val x y
    have hrb_strict : (r + 1) * b < 2 ^ r := by
      have hp : 1 ≤ 2 ^ r := Nat.two_pow_pos r
      nlinarith
    refine ⟨fun coin => ?_, ?_⟩
    · let s := eqvS.symm coin
      let b₀ := (PiFam (s ⟨0, Nat.succ_pos r⟩)).run x y
      by_cases hq : 1 ≤ ((bppToZPPNP1 (c := c) PiFam coin).base.run x y).1.hitCount x y
      · right
        rw [heval_zpp coin]
        simp [hq]
      · left
        by_cases hb0 : b₀ = F.val x y
        · rw [heval_zpp coin]
          simp only [hq, ↓reduceIte]
          exact congrArg TernaryOut.ofBool hb0
        · exfalso
          apply hq
          refine (hquery_iff coin).mpr ?_
          have hnot_b0 : F.val x y = !b₀ := by
            have hhelper : ∀ a b : Bool, a ≠ b → b = !a := by decide
            exact hhelper b₀ (F.val x y) hb0
          have hex : ∃ u : BitString r, ∀ i : Fin (r + 1), xorCoins (s i) u ∉ BadV := by
            let BadU := (Finset.univ : Finset (Fin (r + 1))).biUnion fun i =>
              Finset.univ.filter fun u : BitString r => xorCoins (s i) u ∈ BadV
            have hlt_u : BadU.card < (Finset.univ : Finset (BitString r)).card := by
              calc
                BadU.card ≤ ∑ i : Fin (r + 1),
                    (Finset.univ.filter fun u : BitString r => xorCoins (s i) u ∈ BadV).card :=
                  Finset.card_biUnion_le
                _ ≤ ∑ _i : Fin (r + 1), b := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hbij : (Finset.univ.filter fun u => xorCoins (s i) u ∈ BadV).card =
                      BadV.card := by
                    refine Finset.card_bij (fun u _ => xorCoins (s i) u)
                      (fun u hu => (Finset.mem_filter.mp hu).2)
                      (fun _ _ _ _ h => by
                        have := congrArg (xorCoins (s i)) h; simpa using this)
                      (fun v hv => ⟨xorCoins (s i) v, by simp [hv], xorCoins_cancel_left (s i) v⟩)
                  rw [hbij]; exact hbad_le
                _ = (r + 1) * b := by simp
                _ < 2 ^ r := hrb_strict
                _ = (Finset.univ : Finset (BitString r)).card := by simp
            rcases (Finset.sdiff_nonempty.mpr fun hs =>
                not_le_of_gt hlt_u (Finset.card_le_card hs)) with ⟨u, hu⟩
            exact ⟨u, fun i hi => (Finset.mem_sdiff.mp hu).2
              (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩)⟩
          rcases hex with ⟨u, hu⟩
          refine ⟨u, fun i => ?_⟩
          have hni := hu i
          simp only [BadV, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
          exact hni.trans hnot_b0
    · let AbortCoins := Finset.univ.filter fun coin : Fin (2 ^ ((r + 1) * r)) =>
        (bppToZPPNP1 (c := c) PiFam coin).eval x y = .bot
      let E₁ : Finset (Fin (r + 1) → BitString r) := Finset.univ.filter fun s =>
        s ⟨0, Nat.succ_pos r⟩ ∈ BadV
      let E₂ : Finset (Fin (r + 1) → BitString r) := Finset.univ.filter fun s =>
        ∃ u : BitString r, ∀ i : Fin (r + 1), xorCoins (s i) u ∈ BadV
      have habort_sub : AbortCoins.card ≤ (E₁ ∪ E₂).card := by
        refine Finset.card_le_card_of_injOn (fun coin => eqvS.symm coin)
          (fun coin hcoin => ?_)
          (fun _ _ _ _ h => eqvS.symm.injective h)
        have hbot := (Finset.mem_filter.mp hcoin).2
        let s := eqvS.symm coin
        by_cases hs0 : s ⟨0, Nat.succ_pos r⟩ ∈ BadV
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩)
        · refine Finset.mem_union_right _ (by
            simp only [E₂, Finset.mem_filter, Finset.mem_univ, true_and]
            have hgood0 : (PiFam (s ⟨0, Nat.succ_pos r⟩)).run x y = F.val x y := by
              simp only [BadV, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs0
              exact hs0
            have hq : 1 ≤ ((bppToZPPNP1 (c := c) PiFam coin).base.run x y).1.hitCount x y := by
              by_contra hnq
              rw [heval_zpp coin] at hbot
              simp only [hnq, ↓reduceIte] at hbot
              have hne : ∀ b : Bool, TernaryOut.ofBool b ≠ TernaryOut.bot := by decide
              exact hne _ hbot
            rcases (hquery_iff coin).mp hq with ⟨u, hu⟩
            refine ⟨u, fun i => ?_⟩
            simp only [BadV, Finset.mem_filter, Finset.mem_univ, true_and]
            have hi := hu i
            change (PiFam (xorCoins (s i) u)).run x y =
              !((PiFam (s ⟨0, Nat.succ_pos r⟩)).run x y) at hi
            rw [hgood0] at hi
            rw [hi]
            cases F.val x y <;> decide)
      have hE1_le : E₁.card ≤ b * (2 ^ r) ^ r := by
        let Tail := Fin r → BitString r
        let splitEquiv : (Fin (r + 1) → BitString r) ≃ (BitString r × Tail) :=
          { toFun := fun s => (s ⟨0, Nat.succ_pos r⟩, fun j => s j.succ)
            invFun := fun p i => Fin.cases p.1 p.2 i
            left_inv := fun s => by funext i; exact Fin.cases rfl (fun _ => rfl) i
            right_inv := fun ⟨_, _⟩ => rfl }
        have hbij : E₁.card = (BadV ×ˢ (Finset.univ : Finset Tail)).card := by
          refine Finset.card_bij (fun s _ => splitEquiv s)
            (fun s hs => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs).2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => splitEquiv.injective h)
            (fun p hp => ⟨splitEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have h0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp)
              change Fin.cases p.1 p.2 ⟨0, Nat.succ_pos r⟩ ∈ BadV
              rw [h0, Fin.cases_zero]
              exact (Finset.mem_product.mp hp).1⟩, splitEquiv.apply_symm_apply p⟩)
        rw [hbij, Finset.card_product]
        have htail : (Finset.univ : Finset Tail).card = (2 ^ r) ^ r := by simp [Tail]
        rw [htail]
        exact Nat.mul_le_mul_right _ hbad_le
      have hE2_le : E₂.card ≤ 2 ^ r * b ^ (r + 1) := by
        have hsub2 : E₂ ⊆ (Finset.univ : Finset (BitString r)).biUnion fun u =>
            Finset.univ.filter fun s : Fin (r + 1) → BitString r =>
              ∀ i : Fin (r + 1), xorCoins (s i) u ∈ BadV := by
          intro s hs
          rcases (Finset.mem_filter.mp hs).2 with ⟨u, hu⟩
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, by simp [hu]⟩
        calc
          E₂.card ≤ ((Finset.univ : Finset (BitString r)).biUnion _).card :=
            Finset.card_le_card hsub2
          _ ≤ ∑ u : BitString r, _ := Finset.card_biUnion_le
          _ ≤ ∑ _u : BitString r, b ^ (r + 1) := by
            refine Finset.sum_le_sum fun u _ => ?_
            let PB : Finset (Fin (r + 1) → BitString r) := Fintype.piFinset fun _ => BadV
            have hinj : (Finset.univ.filter fun s : Fin (r + 1) → BitString r =>
                ∀ i : Fin (r + 1), xorCoins (s i) u ∈ BadV).card ≤ PB.card := by
              refine Finset.card_le_card_of_injOn (fun s i => xorCoins (s i) u)
                (fun s hs => Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hs).2)
                (fun s₁ _ s₂ _ h => by
                  funext i
                  have hi := congrFun h i
                  dsimp only at hi
                  rw [← xorCoins_cancel_right (s₁ i) u, ← xorCoins_cancel_right (s₂ i) u, hi])
            calc
              _ ≤ PB.card := hinj
              _ = BadV.card ^ (r + 1) := by simp [PB, Fintype.card_piFinset]
              _ ≤ b ^ (r + 1) := Nat.pow_le_pow_left hbad_le (r + 1)
          _ = 2 ^ r * b ^ (r + 1) := by simp
      have h8b : 8 * b ≤ 2 ^ r := by nlinarith
      have h8_E1 : 8 * E₁.card ≤ 2 ^ ((r + 1) * r) := by
        have h1 : 8 * E₁.card ≤ (8 * b) * (2 ^ r) ^ r := by nlinarith
        have h2 : (8 * b) * (2 ^ r) ^ r ≤ 2 ^ r * (2 ^ r) ^ r := Nat.mul_le_mul_right _ h8b
        have h3 : 2 ^ r * (2 ^ r) ^ r = 2 ^ ((r + 1) * r) := by
          rw [← pow_succ', Nat.mul_comm (r + 1) r, pow_mul]
        omega
      have h8_E2 : 8 * E₂.card ≤ 2 ^ ((r + 1) * r) := by
        have hpow8 : (8 * b) ^ (r + 1) ≤ (2 ^ r) ^ (r + 1) := Nat.pow_le_pow_left h8b (r + 1)
        rw [mul_pow] at hpow8
        have h2r_le_8 : 8 * 2 ^ r ≤ 8 ^ (r + 1) := by
          rw [pow_succ']
          refine Nat.mul_le_mul_left 8 ?_
          exact Nat.pow_le_pow_left (by omega : 2 ≤ 8) r
        have h1 : 8 * E₂.card ≤ (8 * 2 ^ r) * b ^ (r + 1) := by nlinarith
        have h2 : (8 * 2 ^ r) * b ^ (r + 1) ≤ 8 ^ (r + 1) * b ^ (r + 1) :=
          Nat.mul_le_mul_right _ h2r_le_8
        have h3 : (2 ^ r) ^ (r + 1) = 2 ^ ((r + 1) * r) := by
          rw [Nat.mul_comm (r + 1) r, pow_mul]
        omega
      have h4_abort : 4 * AbortCoins.card ≤ 2 ^ ((r + 1) * r) := by
        have hu : AbortCoins.card ≤ E₁.card + E₂.card :=
          le_trans habort_sub (Finset.card_union_le _ _)
        omega
      have hsum_eq : (∑ coin ∈ AbortCoins, unifCoinWeight ((r + 1) * r) coin) =
          (AbortCoins.card : ℝ) / (2 ^ ((r + 1) * r) : ℝ) := by
        unfold unifCoinWeight
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum_eq]
      have hpos : (0 : ℝ) < (2 ^ ((r + 1) * r) : ℝ) := by positivity
      have hreal : 4 * (AbortCoins.card : ℝ) ≤ (2 ^ ((r + 1) * r) : ℝ) := by exact_mod_cast h4_abort
      rw [div_le_div_iff₀ hpos (by positivity)]
      linarith

/-! ## Total functional nondeterministic search (`TFNP^cc`) and pullback closure -/

/-- Compile a deterministic search protocol `P : Protocol X Y O` into a `TFNP^cc` rectangle cover
of cost `P.depth`. -/
noncomputable def detToTFNP {X Y O : Type} [Fintype X] [Fintype Y]
    (P : Protocol X Y O) (defaultOut : O) : TFNPProtocol X Y O P.depth where
  rects := fun w =>
    if h : w.val < P.leafCount then protocolLeafRect P ⟨w.val, h⟩ else CommRect.empty X Y
  outputs := fun w =>
    if h : w.val < P.leafCount then P.leafOutput ⟨w.val, h⟩ else defaultOut

/-- **`P^cc ⊆ TFNP^cc`** for arbitrary two-party search relations `R : X → Y → O → Prop`. -/
theorem det_to_tfnp {X Y O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {P : Protocol X Y O} {R : X → Y → O → Prop}
    (hP : P.Solves R Set.univ Set.univ) (defaultOut : O) :
    ComputesTFNP (detToTFNP P defaultOut) R := by
  refine ⟨fun w x y hmem => ?_, fun x y => ?_⟩
  · dsimp only [detToTFNP] at hmem ⊢
    by_cases hw : w.val < P.leafCount
    · simp only [hw, ↓reduceDIte] at hmem ⊢
      rw [mem_protocolLeafRect_iff] at hmem
      have hr := hP x trivial y trivial
      rw [Protocol.run_eq_leafOutput_leaf, hmem] at hr
      exact hr
    · simp only [hw, ↓reduceDIte, CommRect.empty, CommRect.mem, Finset.notMem_empty,
        decide_false, Bool.and_self, Bool.false_eq_true] at hmem
  · let ℓ := P.leaf x y
    have hlt : ℓ.val < 2 ^ P.depth :=
      lt_of_lt_of_le ℓ.isLt (Protocol.leafCount_le_two_pow_depth P)
    refine ⟨⟨ℓ.val, hlt⟩, ?_⟩
    dsimp only [detToTFNP]
    simp only [ℓ.isLt, ↓reduceDIte, mem_protocolLeafRect_iff]
    exact Fin.eta _ _

/-- **`(NP^cc ∩ coNP^cc) ⊆ TFNP^cc`** for total Boolean functions: combining a `1`-cover of cost
`k₁` and a `0`-cover of cost `k₀` produces a Boolean `TFNP^cc` protocol of cost `max k₁ k₀ + 1`. -/
theorem np_inter_conp_to_tfnp {X Y : Type} [DecidableEq X] [DecidableEq Y] {k₁ k₀ : ℕ}
    {F : X → Y → Bool} {PiFam1 : RectFamily X Y k₁} {PiFam0 : RectFamily X Y k₀}
    (hNP : ComputesNP PiFam1 (CommProb.ofTotal F))
    (hCo : ComputesCoNP PiFam0 (CommProb.ofTotal F)) :
    ∃ PiFam : TFNPProtocol X Y Bool (max k₁ k₀ + 1),
      ComputesTFNP PiFam (fun x y b => b = F x y) := by
  let m := max k₁ k₀
  have hle1 : 2 ^ k₁ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hle0 : 2 ^ k₀ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
  let PiFam : TFNPProtocol X Y Bool (m + 1) :=
    { rects := fun w =>
        if h1 : w.val < 2 ^ k₁ then
          PiFam1.rects ⟨w.val, h1⟩
        else if h0 : 2 ^ m ≤ w.val ∧ w.val - 2 ^ m < 2 ^ k₀ then
          PiFam0.rects ⟨w.val - 2 ^ m, h0.2⟩
        else
          CommRect.empty X Y
      outputs := fun w => decide (w.val < 2 ^ k₁) }
  refine ⟨PiFam, fun w x y hmem => ?_, fun x y => ?_⟩
  · dsimp only [PiFam] at hmem ⊢
    by_cases h1 : w.val < 2 ^ k₁
    · simp only [h1, ↓reduceDIte, decide_true] at hmem ⊢
      have hc : 1 ≤ PiFam1.hitCount x y :=
        Finset.one_le_card.mpr ⟨⟨w.val, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
      have hv := hNP x y rfl
      simp only [CommProb.ofTotal, hc, decide_true] at hv
      exact hv
    · simp only [h1, ↓reduceDIte, decide_false] at hmem ⊢
      by_cases h0 : 2 ^ m ≤ w.val ∧ w.val - 2 ^ m < 2 ^ k₀
      · rw [dite_eq_left_of_eq_true (eq_true h0)] at hmem
        have hc : 1 ≤ PiFam0.hitCount x y :=
          Finset.one_le_card.mpr
            ⟨⟨w.val - 2 ^ m, h0.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
        have hv := hCo x y rfl
        simp only [CommProb.ofTotal, CommProb.neg, hc, decide_true] at hv
        cases hFx : F x y <;> simp [hFx] at hv ⊢
      · rw [dite_eq_right_of_eq_false (eq_false h0)] at hmem
        simp [CommRect.empty, CommRect.mem] at hmem
  · cases hFx : F x y
    · have hv := hCo x y rfl
      simp only [CommProb.ofTotal, CommProb.neg, hFx, Bool.not_false, decide_eq_true_eq,
        RectFamily.hitCount, Finset.one_le_card] at hv
      rcases hv with ⟨u, hu⟩
      have hm := (Finset.mem_filter.mp hu).2
      have hlt : 2 ^ m + u.val < 2 ^ (m + 1) := by have := u.isLt; omega
      refine ⟨⟨2 ^ m + u.val, hlt⟩, ?_⟩
      dsimp only [PiFam]
      have hn1 : ¬(2 ^ m + u.val < 2 ^ k₁) := by omega
      have h0 : 2 ^ m ≤ 2 ^ m + u.val ∧ (2 ^ m + u.val) - 2 ^ m < 2 ^ k₀ := by
        have := u.isLt; omega
      rw [dite_eq_right_of_eq_false (eq_false hn1), dite_eq_left_of_eq_true (eq_true h0)]
      have hsub : (⟨(2 ^ m + u.val) - 2 ^ m, h0.2⟩ : Fin (2 ^ k₀)) = u :=
        Fin.ext (Nat.add_sub_cancel_left (2 ^ m) u.val)
      rwa [hsub]
    · have hv := hNP x y rfl
      simp only [CommProb.ofTotal, hFx, decide_eq_true_eq, RectFamily.hitCount,
        Finset.one_le_card] at hv
      rcases hv with ⟨u, hu⟩
      have hm := (Finset.mem_filter.mp hu).2
      have hlt : u.val < 2 ^ (m + 1) := by have := u.isLt; omega
      refine ⟨⟨u.val, hlt⟩, ?_⟩
      dsimp only [PiFam]
      simp only [u.isLt, ↓reduceDIte]
      exact hm

/-- **Boolean `TFNP^cc ⊆ NP^cc ∩ coNP^cc` (and hence `⊆ P^cc` on total functions)**: splitting
the witness rectangles by their Boolean output label yields simultaneous `NP^cc` and `coNP^cc`
covers of cost `k`. -/
theorem tfnp_to_np_and_conp {X Y : Type} [DecidableEq X] [DecidableEq Y] {k : ℕ}
    {F : X → Y → Bool} {PiFam : TFNPProtocol X Y Bool k}
    (hTFNP : ComputesTFNP PiFam (fun x y b => b = F x y)) :
    ComputesNP ⟨fun w => if PiFam.outputs w then PiFam.rects w else CommRect.empty X Y⟩
      (CommProb.ofTotal F) ∧
    ComputesCoNP ⟨fun w => if PiFam.outputs w then CommRect.empty X Y else PiFam.rects w⟩
      (CommProb.ofTotal F) := by
  refine ⟨fun x y _ => ?_, fun x y _ => ?_⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [CommProb.ofTotal, decide_eq_true_eq, RectFamily.hitCount, Finset.one_le_card]
    constructor
    · rintro ⟨w, hw⟩
      have hm := (Finset.mem_filter.mp hw).2
      cases ho : PiFam.outputs w
      · simp [ho, CommRect.empty, CommRect.mem] at hm
      · simp only [ho, ↓reduceIte] at hm
        have hEq := hTFNP.1 w x y hm
        rw [ho] at hEq
        exact hEq.symm
    · intro hFx
      rcases hTFNP.2 x y with ⟨w, hw⟩
      have ho : PiFam.outputs w = true := (hTFNP.1 w x y hw).trans hFx
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by simp [ho, hw]⟩⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [CommProb.ofTotal, CommProb.neg, decide_eq_true_eq, RectFamily.hitCount,
      Finset.one_le_card]
    constructor
    · rintro ⟨w, hw⟩
      have hm := (Finset.mem_filter.mp hw).2
      cases ho : PiFam.outputs w
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hm
        have hEq := hTFNP.1 w x y hm
        rw [ho] at hEq
        rw [← hEq]; rfl
      · simp [ho, CommRect.empty, CommRect.mem] at hm
    · intro hFx
      have hFf : F x y = false := by cases h : F x y <;> simp [h] at hFx ⊢
      rcases hTFNP.2 x y with ⟨w, hw⟩
      have ho : PiFam.outputs w = false := (hTFNP.1 w x y hw).trans hFf
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, by simp [ho, hw]⟩⟩

/-! ## Pullback closure under local input maps -/

theorem ComputesDet.comap {X Y X' Y' : Type} (gA : X → X') (gB : Y → Y')
    {P : Protocol X' Y' Bool} {F : CommProb X' Y'} (h : ComputesDet P F) :
    ComputesDet (P.comap gA gB) (F.comap gA gB) :=
  fun x y hdom => by simpa [CommProb.comap] using h (gA x) (gB y) hdom

theorem ComputesNP.comap {X Y X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [DecidableEq X'] [DecidableEq Y'] {k : ℕ}
    (gA : X → X') (gB : Y → Y') {PiFam : RectFamily X' Y' k} {F : CommProb X' Y'}
    (h : ComputesNP PiFam F) :
    ComputesNP (PiFam.comap gA gB) (F.comap gA gB) :=
  fun x y hdom => by simpa [CommProb.comap] using h (gA x) (gB y) hdom

theorem ComputesBPP.comap {X Y X' Y' Ω : Type} [Fintype Ω]
    (gA : X → X') (gB : Y → Y') {w : Ω → ℝ} {PiFam : Ω → Protocol X' Y' Bool}
    {F : CommProb X' Y'} (h : ComputesBPP w PiFam F) :
    ComputesBPP w (fun ω => (PiFam ω).comap gA gB) (F.comap gA gB) :=
  ⟨h.1, fun x y hdom => by simpa [CommProb.comap] using h.2 (gA x) (gB y) hdom⟩

end Cslib.Communication.Classes
