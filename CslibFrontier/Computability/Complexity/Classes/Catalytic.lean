/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Classes.ZPP
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic and Lossy Catalytic Space (`CSPACE`, `LCSPACE`, `CL`, `LCL`)

Deterministic catalytic and lossy catalytic Turing machines (`CatalyticTM`) and the complexity
classes `CSPACE`, `LCSPACE`, `CL`, and `LCL`, together with the foundational upper bounds
`CL ⊆ ZPP` [Buhrman–Cleve–Koucký–Loff–Speelman ] and `LCL[e] ⊆ PSPACE`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

A catalytic Turing machine has a read-only binary input tape, `k` clean binary work tapes
initialized to `false`, and a read-write binary catalytic tape initialized to an arbitrary string
`τ : Fin cLen → Bool`. A zero-error catalytic computation (`CSPACE`, `CL`) must restore the
catalytic tape identically to `τ` upon halting; a lossy catalytic computation (`LCSPACE`, `LCL`)
with error budget `e` must halt with Hamming distance `hammingDist τ final.catTape ≤ e n`.

## Main definitions

* `Cslib.Complexity.CatalyticTapeSym`: bounded-tape alphabet (`leftEnd`, `bit b`, `rightEnd`).
* `Cslib.Complexity.CatalyticAction`, `Cslib.Complexity.CatalyticTM`,
  `Cslib.Complexity.CatalyticCfg`: deterministic catalytic machine model and configurations.
* `Cslib.Complexity.CatalyticTM.DecidesLossy`, `Cslib.Complexity.CatalyticTM.DecidesCatalytic`:
  lossy and exact catalytic decision predicates.
* `Cslib.Complexity.LCSPACE`, `Cslib.Complexity.CSPACE`, `Cslib.Complexity.LCL`,
  `Cslib.Complexity.CL`: catalytic and lossy catalytic space complexity classes.

## Main results

* `Cslib.Complexity.card_catalyticCfg`: exact configuration count factoring out `2 ^ cLen`.
* `Cslib.Complexity.CSPACE_subset_LCSPACE`, `Cslib.Complexity.CL_subset_LCL`: monotonicity and
  zero-error inclusions.
* `Cslib.Complexity.CL_subset_ZPP`: `CL ⊆ ZPP` via trajectory disjointness, Markov counting, and a
  polynomial-time step simulator.
* `Cslib.Complexity.LCL_subset_PSPACE`: `LCL[e] ⊆ PSPACE` for every error function `e : ℕ → ℕ`.
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Finset

section CatalyticMachine

/-- Symbol read under a bounded tape head: left endmarker `⊢`, an inner `Bool` cell, or right
endmarker `⊣`. -/
inductive CatalyticTapeSym : Type
  /-- The left endmarker `⊢` at head index `0`. -/
  | leftEnd : CatalyticTapeSym
  /-- An inner cell bit `b : Bool` at head index `1 + i`. -/
  | bit : Bool → CatalyticTapeSym
  /-- The right endmarker `⊣` at head index `L + 1`. -/
  | rightEnd : CatalyticTapeSym
  deriving DecidableEq, Repr

/-- Canonical equivalence between `CatalyticTapeSym` and `Option Bool ⊕ Unit`. -/
def catalyticTapeSymEquiv : CatalyticTapeSym ≃ Option Bool ⊕ Unit where
  toFun
    | .leftEnd => .inl none
    | .bit b => .inl (some b)
    | .rightEnd => .inr ()
  invFun
    | .inl none => .leftEnd
    | .inl (some b) => .bit b
    | .inr () => .rightEnd
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (_ | b) | ⟨⟩ <;> rfl

instance instFintypeCatalyticTapeSym : Fintype CatalyticTapeSym :=
  Fintype.ofEquiv (Option Bool ⊕ Unit) catalyticTapeSymEquiv.symm

/-- Read the symbol at head position `pos : Fin (x.length + 2)` on a read-only binary input word
`x : List Bool`. -/
@[expose]
def readCatInputTape (x : List Bool) (pos : Fin (x.length + 2)) : CatalyticTapeSym :=
  if h₀ : pos.val = 0 then .leftEnd
  else if h₁ : pos.val = x.length + 1 then .rightEnd
  else .bit (x[pos.val - 1]'(by omega))

/-- Read the symbol at head position `pos : Fin (L + 2)` on a binary tape `tape : Fin L → Bool` of
length `L`. -/
@[expose]
def readCatBoundedTape {L : ℕ} (tape : Fin L → Bool) (pos : Fin (L + 2)) : CatalyticTapeSym :=
  if h₀ : pos.val = 0 then .leftEnd
  else if h₁ : pos.val = L + 1 then .rightEnd
  else .bit (tape ⟨pos.val - 1, by omega⟩)

/-- Move a head on a bounded tape of length `L` by `m : SignType`, clamped to `[0, L + 1]`. -/
@[expose]
def moveCatBoundedPos {L : ℕ} (pos : Fin (L + 2)) (m : SignType) : Fin (L + 2) :=
  Turing.moveInputPos pos m

/-- Optionally overwrite the bit at head position `pos : Fin (L + 2)` on a binary tape
`tape : Fin L → Bool` (no-op at either endmarker or when `w = none`). -/
@[expose]
def writeCatBoundedTape {L : ℕ} (tape : Fin L → Bool) (pos : Fin (L + 2)) (w : Option Bool) :
    Fin L → Bool :=
  match w with
  | none => tape
  | some b =>
    if h : 1 ≤ pos.val ∧ pos.val ≤ L then
      Function.update tape ⟨pos.val - 1, by omega⟩ b
    else
      tape

private theorem writeCatBoundedTape_none {L : ℕ} (tape : Fin L → Bool) (pos : Fin (L + 2)) :
    writeCatBoundedTape tape pos none = tape :=
  rfl

/-- One transition action of a `k`-work-tape catalytic Turing machine: an input-head move, an
optional single-bit write and head move on at most one clean work tape, an optional write and head
move on the catalytic tape, and either the next control state or a halting Boolean output. -/
@[ext]
structure CatalyticAction (k : ℕ) (State : Type) where
  /-- Movement direction on the read-only input tape. -/
  inputMove : SignType
  /-- Optional `(tapeIdx, optionalWriteVal, moveDir)` acting on at most one clean work tape. -/
  workAct : Option (Fin k × Option Bool × SignType)
  /-- Optional bit to write at the catalytic head position. -/
  catWrite : Option Bool
  /-- Movement direction on the catalytic tape. -/
  catMove : SignType
  /-- Either `Sum.inl q'` to continue in state `q'` or `Sum.inr b` to halt with output `b`. -/
  nextState : State ⊕ Bool
  deriving DecidableEq

/-- A uniform deterministic catalytic Turing machine with `k` clean binary work tapes, one binary
catalytic tape, initial state `q₀`, and deterministic transition function `tr`. -/
structure CatalyticTM (k : ℕ) (State : Type) where
  /-- Distinguished initial control state. -/
  q₀ : State
  /-- Transition function reading `(state, inputSym, workSyms, catSym)`. -/
  tr : State → CatalyticTapeSym → (Fin k → CatalyticTapeSym) → CatalyticTapeSym →
    CatalyticAction k State

/-- Instantaneous configuration of a `k`-work-tape catalytic Turing machine on an input of length
`n`, clean work-tape lengths `wLen : Fin k → ℕ`, and catalytic tape length `cLen : ℕ`. -/
@[ext]
structure CatalyticCfg (k : ℕ) (State : Type) (n : ℕ) (wLen : Fin k → ℕ) (cLen : ℕ) where
  /-- Current control state (`Sum.inl q`) or halted Boolean output (`Sum.inr b`). -/
  state : State ⊕ Bool
  /-- Head position on the read-only input tape (`0` = `⊢`, `n + 1` = `⊣`). -/
  inputPos : Fin (n + 2)
  /-- Contents of the `k` clean binary work tapes. -/
  workTapes : ∀ i : Fin k, Fin (wLen i) → Bool
  /-- Head positions on the `k` clean binary work tapes. -/
  workPos : ∀ i : Fin k, Fin (wLen i + 2)
  /-- Contents of the binary catalytic tape. -/
  catTape : Fin cLen → Bool
  /-- Head position on the binary catalytic tape. -/
  catPos : Fin (cLen + 2)
  deriving DecidableEq

/-- Equivalence between `CatalyticCfg` and a product of finite types, used for configuration
counting. -/
def catalyticCfgEquiv (k : ℕ) (State : Type) (n : ℕ) (wLen : Fin k → ℕ) (cLen : ℕ) :
    CatalyticCfg k State n wLen cLen ≃
      (State ⊕ Bool) × Fin (n + 2) × (∀ i : Fin k, Fin (wLen i) → Bool) ×
        (∀ i : Fin k, Fin (wLen i + 2)) × (Fin cLen → Bool) × Fin (cLen + 2) where
  toFun c := (c.state, c.inputPos, c.workTapes, c.workPos, c.catTape, c.catPos)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeCatalyticCfg (k : ℕ) (State : Type) [Fintype State] [DecidableEq State]
    (n : ℕ) (wLen : Fin k → ℕ) (cLen : ℕ) :
    Fintype (CatalyticCfg k State n wLen cLen) :=
  Fintype.ofEquiv _ (catalyticCfgEquiv k State n wLen cLen).symm

/-- Exact cardinality of `CatalyticCfg k State n wLen cLen`, factoring out `2 ^ cLen`. -/
theorem card_catalyticCfg (k : ℕ) (State : Type) [Fintype State] [DecidableEq State]
    (n : ℕ) (wLen : Fin k → ℕ) (cLen : ℕ) :
    Fintype.card (CatalyticCfg k State n wLen cLen) =
      (Fintype.card State + 2) * (n + 2) *
        (∏ i : Fin k, 2 ^ wLen i) * (∏ i : Fin k, (wLen i + 2)) *
        (cLen + 2) * 2 ^ cLen := by
  rw [Fintype.card_congr (catalyticCfgEquiv k State n wLen cLen)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [Fintype.card_pi, Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  ring

/-- Whether a configuration is still running (not yet halted). -/
@[expose]
def CatalyticCfg.isRunning {k : ℕ} {State : Type} {n : ℕ} {wLen : Fin k → ℕ} {cLen : ℕ}
    (cfg : CatalyticCfg k State n wLen cLen) : Bool :=
  match cfg.state with
  | .inl _ => true
  | .inr _ => false

/-- Initial configuration on input length `n`, clean work-tape lengths `wLen`, and initial
catalytic tape `τ : Fin cLen → Bool`. -/
@[expose]
def CatalyticTM.initCfg {k : ℕ} {State : Type} (M : CatalyticTM k State) (n : ℕ)
    (wLen : Fin k → ℕ) {cLen : ℕ} (τ : Fin cLen → Bool) :
    CatalyticCfg k State n wLen cLen where
  state := .inl M.q₀
  inputPos := 0
  workTapes := fun _ _ ↦ false
  workPos := fun _ ↦ 0
  catTape := τ
  catPos := 0

/-- Apply a `CatalyticAction` to a configuration. -/
@[expose]
def CatalyticAction.apply {k : ℕ} {State : Type} {n : ℕ} {wLen : Fin k → ℕ} {cLen : ℕ}
    (act : CatalyticAction k State) (cfg : CatalyticCfg k State n wLen cLen) :
    CatalyticCfg k State n wLen cLen where
  state := act.nextState
  inputPos := moveCatBoundedPos cfg.inputPos act.inputMove
  workTapes := fun i ↦
    match act.workAct with
    | none => cfg.workTapes i
    | some (j, wb, _) =>
      if h : i = j then h ▸ writeCatBoundedTape (cfg.workTapes j) (cfg.workPos j) wb
      else cfg.workTapes i
  workPos := fun i ↦
    match act.workAct with
    | none => cfg.workPos i
    | some (j, _, m) =>
      if h : i = j then h ▸ moveCatBoundedPos (cfg.workPos j) m
      else cfg.workPos i
  catTape := writeCatBoundedTape cfg.catTape cfg.catPos act.catWrite
  catPos := moveCatBoundedPos cfg.catPos act.catMove

/-- Single deterministic step of `M` on input `x : List Bool`; halted configurations are fixed
points. -/
@[expose]
def CatalyticTM.step {k : ℕ} {State : Type} (M : CatalyticTM k State) (x : List Bool)
    {wLen : Fin k → ℕ} {cLen : ℕ} (cfg : CatalyticCfg k State x.length wLen cLen) :
    CatalyticCfg k State x.length wLen cLen :=
  match cfg.state with
  | .inr _ => cfg
  | .inl q =>
    let act := M.tr q (readCatInputTape x cfg.inputPos)
      (fun i ↦ readCatBoundedTape (cfg.workTapes i) (cfg.workPos i))
      (readCatBoundedTape cfg.catTape cfg.catPos)
    act.apply cfg

/-- `t`-step iterated execution of `M` on input `x` from `cfg`. -/
@[expose]
def CatalyticTM.runFrom {k : ℕ} {State : Type} (M : CatalyticTM k State) (x : List Bool)
    {wLen : Fin k → ℕ} {cLen : ℕ} (cfg : CatalyticCfg k State x.length wLen cLen) (t : ℕ) :
    CatalyticCfg k State x.length wLen cLen :=
  (M.step x)^[t] cfg

theorem CatalyticTM.step_halted {k : ℕ} {State : Type} (M : CatalyticTM k State) (x : List Bool)
    {wLen : Fin k → ℕ} {cLen : ℕ} {cfg : CatalyticCfg k State x.length wLen cLen} {b : Bool}
    (h : cfg.state = .inr b) :
    M.step x cfg = cfg := by
  simp [CatalyticTM.step, h]

/-- Once halted at step `t₁`, `runFrom` stays at the same configuration for all `t₂ ≥ t₁`. -/
theorem CatalyticTM.runFrom_eq_of_halted {k : ℕ} {State : Type} (M : CatalyticTM k State)
    (x : List Bool) {wLen : Fin k → ℕ} {cLen : ℕ}
    (cfg : CatalyticCfg k State x.length wLen cLen) {t₁ t₂ : ℕ} {b : Bool}
    (hle : t₁ ≤ t₂) (h : (M.runFrom x cfg t₁).state = .inr b) :
    M.runFrom x cfg t₂ = M.runFrom x cfg t₁ := by
  obtain ⟨d, rfl⟩ : ∃ d, t₂ = t₁ + d := ⟨t₂ - t₁, by omega⟩
  clear hle
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [CatalyticTM.runFrom, Nat.add_succ, Function.iterate_succ_apply']
    change M.step x (M.runFrom x cfg (t₁ + d)) = M.runFrom x cfg t₁
    rw [ih, M.step_halted x h]

/-- If `runFrom` repeats a running configuration, then `M` never halts from `cfg`. -/
theorem CatalyticTM.not_halted_of_repeat {k : ℕ} {State : Type} (M : CatalyticTM k State)
    (x : List Bool) {wLen : Fin k → ℕ} {cLen : ℕ}
    (cfg : CatalyticCfg k State x.length wLen cLen) {t₁ t₂ : ℕ} (hlt : t₁ < t₂)
    (heq : M.runFrom x cfg t₁ = M.runFrom x cfg t₂)
    (hrun : (M.runFrom x cfg t₁).isRunning = true) :
    ∀ t b, (M.runFrom x cfg t).state ≠ .inr b := by
  intro t b hb
  obtain ⟨p, hp⟩ : ∃ p, t₂ = t₁ + (p + 1) := ⟨t₂ - t₁ - 1, by omega⟩
  have hstep_period : M.runFrom x (M.runFrom x cfg t₁) (p + 1) = M.runFrom x cfg t₁ := by
    simp only [CatalyticTM.runFrom] at heq ⊢
    rw [← Function.iterate_add_apply, Nat.add_comm (p + 1) t₁, ← hp]
    exact heq.symm
  have hloop : ∀ m : ℕ, M.runFrom x cfg (t₁ + m * (p + 1)) = M.runFrom x cfg t₁ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : t₁ + (m + 1) * (p + 1) = (p + 1) + (t₁ + m * (p + 1)) := by ring
      simp only [CatalyticTM.runFrom] at ih hstep_period ⊢
      rw [hsplit, Function.iterate_add_apply, ih, hstep_period]
  have hge : t ≤ t₁ + (t + 1) * (p + 1) := by nlinarith
  have hstay := M.runFrom_eq_of_halted x cfg hge hb
  rw [hloop (t + 1)] at hstay
  rw [← hstay] at hb
  simp [CatalyticCfg.isRunning, hb] at hrun

open scoped Classical in
/-- `M` lossily decides `A : Set α` under encoding `enc` with per-tape clean lengths `wLen`,
catalytic length `c`, and error budget `e` if on every `a : α` and every initial catalytic tape
`τ : Fin (c (enc a).length) → Bool`, `M` halts with output `decide (a ∈ A)` and final catalytic
tape within Hamming distance `e (enc a).length` of `τ`. -/
@[expose]
def CatalyticTM.DecidesLossy {α : Type*} {k : ℕ} {State : Type} (M : CatalyticTM k State)
    (enc : α ↪ List Bool) (A : Set α) (wLen : Fin k → ℕ → ℕ) (c e : ℕ → ℕ) : Prop :=
  ∀ (a : α) (τ : Fin (c (enc a).length) → Bool),
    ∃ t : ℕ,
      let final := M.runFrom (enc a) (M.initCfg (enc a).length (fun i ↦ wLen i (enc a).length) τ) t
      final.state = .inr (decide (a ∈ A)) ∧ hammingDist τ final.catTape ≤ e (enc a).length

/-- `M` catalytically decides `A : Set α` when it decides `A` with zero catalytic errors. -/
@[expose]
def CatalyticTM.DecidesCatalytic {α : Type*} {k : ℕ} {State : Type} (M : CatalyticTM k State)
    (enc : α ↪ List Bool) (A : Set α) (wLen : Fin k → ℕ → ℕ) (c : ℕ → ℕ) : Prop :=
  M.DecidesLossy enc A wLen c (fun _ ↦ 0)

open scoped Classical in
/-- Zero-error lossy catalytic decision is exact restoration `final.catTape = τ`. -/
theorem CatalyticTM.decidesCatalytic_iff {α : Type*} {k : ℕ} {State : Type}
    (M : CatalyticTM k State) (enc : α ↪ List Bool) (A : Set α) (wLen : Fin k → ℕ → ℕ)
    (c : ℕ → ℕ) :
    M.DecidesCatalytic enc A wLen c ↔
      ∀ (a : α) (τ : Fin (c (enc a).length) → Bool),
        ∃ t : ℕ,
          let final := M.runFrom (enc a)
            (M.initCfg (enc a).length (fun i ↦ wLen i (enc a).length) τ) t
          final.state = .inr (decide (a ∈ A)) ∧ final.catTape = τ := by
  unfold CatalyticTM.DecidesCatalytic CatalyticTM.DecidesLossy
  refine forall_congr' fun a ↦ forall_congr' fun τ ↦ exists_congr fun t ↦ and_congr_right' ?_
  rw [Nat.le_zero, hammingDist_eq_zero, eq_comm]

end CatalyticMachine

section CatalyticClasses

/-- **`LCSPACE[s, c, e]`**: problems decided by a deterministic lossy catalytic Turing machine
with total clean work space `≤ s n`, catalytic space `c n`, and at most `e n` catalytic errors. -/
@[expose]
def LCSPACE {α : Type*} (enc : α ↪ List Bool) (s c e : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
    (M : CatalyticTM k State) (wLen : Fin k → ℕ → ℕ),
    (∀ n, ∑ i : Fin k, wLen i n ≤ s n) ∧ M.DecidesLossy enc A wLen c e}

/-- **`CSPACE[s, c]`**: deterministic catalytic space (`LCSPACE[s, c, 0]`). -/
@[expose]
def CSPACE {α : Type*} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  LCSPACE enc s c (fun _ ↦ 0)

/-- **`LCL[e]`**: lossy catalytic logspace with `O(log n)` clean space, polynomial catalytic space
`(n + 1) ^ d`, and at most `e n` catalytic errors. -/
@[expose]
def LCL {α : Type*} (enc : α ↪ List Bool) (e : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Fintype State) (_ : DecidableEq State)
    (M : CatalyticTM k State) (c₁ c₂ : Fin k → ℕ) (d : ℕ),
    M.DecidesLossy enc A (fun i n ↦ c₁ i * Nat.log2 n + c₂ i) (fun n ↦ (n + 1) ^ d) e}

/-- **`CL`**: deterministic catalytic logspace (`LCL[0]`). -/
@[expose]
def CL {α : Type*} (enc : α ↪ List Bool) : Set (Set α) :=
  LCL enc (fun _ ↦ 0)

/-- `LCL[0] = CL`. -/
theorem LCL_zero_eq_CL {α : Type*} (enc : α ↪ List Bool) :
    LCL enc (fun _ ↦ 0) = CL enc :=
  rfl

/-- `LCSPACE` is monotone in clean work space `s` and error budget `e`. -/
theorem LCSPACE_mono_space_error {α : Type*} {enc : α ↪ List Bool} {s₁ s₂ c e₁ e₂ : ℕ → ℕ}
    (hs : ∀ n, s₁ n ≤ s₂ n) (he : ∀ n, e₁ n ≤ e₂ n) :
    LCSPACE enc s₁ c e₁ ⊆ LCSPACE enc s₂ c e₂ := by
  rintro A ⟨k, State, hfin, hdec, M, wLen, hw, hM⟩
  refine ⟨k, State, hfin, hdec, M, wLen, fun n ↦ (hw n).trans (hs n), fun a τ ↦ ?_⟩
  rcases hM a τ with ⟨t, hstate, herr⟩
  exact ⟨t, hstate, herr.trans (he (enc a).length)⟩

/-- `CSPACE` is monotone in clean work space `s`. -/
theorem CSPACE_mono_space {α : Type*} {enc : α ↪ List Bool} {s₁ s₂ c : ℕ → ℕ}
    (hs : ∀ n, s₁ n ≤ s₂ n) :
    CSPACE enc s₁ c ⊆ CSPACE enc s₂ c :=
  LCSPACE_mono_space_error hs fun _ ↦ le_rfl

/-- Every catalytic machine is a lossy catalytic machine (`CSPACE[s, c] ⊆ LCSPACE[s, c, e]`). -/
theorem CSPACE_subset_LCSPACE {α : Type*} (enc : α ↪ List Bool) (s c e : ℕ → ℕ) :
    CSPACE enc s c ⊆ LCSPACE enc s c e :=
  LCSPACE_mono_space_error (fun _ ↦ le_rfl) fun _ ↦ Nat.zero_le _

/-- `CL ⊆ LCL[e]` for every error function `e : ℕ → ℕ`. -/
theorem CL_subset_LCL {α : Type*} (enc : α ↪ List Bool) (e : ℕ → ℕ) :
    CL enc ⊆ LCL enc e := by
  rintro A ⟨k, State, hfin, hdec, M, c₁, c₂, d, hM⟩
  refine ⟨k, State, hfin, hdec, M, c₁, c₂, d, fun a τ ↦ ?_⟩
  rcases hM a τ with ⟨t, hstate, herr⟩
  exact ⟨t, hstate, herr.trans (Nat.zero_le _)⟩

end CatalyticClasses

section PolyTimeStepSimulator

private abbrev SimCfg (State : Type) : Type :=
  List Bool × (State ⊕ Bool) × ℕ × List (List Bool × ℕ) × List Bool × ℕ

private local instance instInhabitedSimCfg (State : Type) : Inhabited (SimCfg State) :=
  ⟨([], .inr false, 0, [], [], 0)⟩

private noncomputable def encSimCfg (State : Type) [Finite State] : SimCfg State ↪ List Bool :=
  encPair encBits
    (encPair (encFinite (State ⊕ Bool))
      (encPair encUnary
        (encPair (encList (encPair encBits encUnary))
          (encPair encBits encUnary))))

private def readListSym (w : List Bool) (pos : ℕ) : CatalyticTapeSym :=
  if pos == 0 then .leftEnd
  else if decide (pos ≤ w.length) then .bit (w.getD (pos - 1) false)
  else .rightEnd

private def moveListPos (len pos : ℕ) (m : SignType) : ℕ :=
  if m == .zero then pos
  else if m == .neg then pos - 1
  else min (len + 1) (pos + 1)

private def writeListTape (w : List Bool) (pos : ℕ) (wb : Option Bool) : List Bool :=
  if wb == none then w
  else if decide (1 ≤ pos) && decide (pos ≤ w.length) then
    w.take (pos - 1) ++ [if wb == some true then true else false] ++ w.drop pos
  else w

private def workWriteFor {k : ℕ} {State : Type} (i : Fin k)
    (act : CatalyticAction k State) : Option Bool :=
  match act.workAct with
  | none => none
  | some (j, wb, _) => if i = j then wb else none

private def workMoveFor {k : ℕ} {State : Type} (i : Fin k)
    (act : CatalyticAction k State) : SignType :=
  match act.workAct with
  | none => .zero
  | some (j, _, m) => if i = j then m else .zero

private def simStep {k : ℕ} {State : Type} (M : CatalyticTM k State)
    (cfg : SimCfg State) : SimCfg State :=
  let x := cfg.1
  let st := cfg.2.1
  let inPos := cfg.2.2.1
  let ws := cfg.2.2.2.1
  let cat := cfg.2.2.2.2.1
  let catPos := cfg.2.2.2.2.2
  if (Sum.elim (fun _ ↦ false) (fun _ ↦ true) st) then cfg
  else
    let inSym := readListSym x inPos
    let wSyms : Fin k → CatalyticTapeSym := fun i ↦
      let p := ws.getD i.val ([], 0)
      readListSym p.1 p.2
    let catSym := readListSym cat catPos
    let act : CatalyticAction k State :=
      match st with
      | .inl q => M.tr q inSym wSyms catSym
      | .inr _ => M.tr M.q₀ inSym wSyms catSym
    let inPos' := moveListPos x.length inPos act.inputMove
    let ws' := (List.finRange k).map fun i ↦
      let p := ws.getD i.val ([], 0)
      (writeListTape p.1 p.2 (workWriteFor i act),
        moveListPos p.1.length p.2 (workMoveFor i act))
    let cat' := writeListTape cat catPos act.catWrite
    let catPos' := moveListPos cat.length catPos act.catMove
    (x, act.nextState, inPos', ws', cat', catPos')

private def encodeCatalyticCfg {k : ℕ} {State : Type} {wLen : Fin k → ℕ} {cLen : ℕ}
    (x : List Bool) (cfg : CatalyticCfg k State x.length wLen cLen) : SimCfg State :=
  (x, cfg.state, cfg.inputPos.val,
    (List.finRange k).map fun i ↦ (List.ofFn (cfg.workTapes i), (cfg.workPos i).val),
    List.ofFn cfg.catTape, cfg.catPos.val)

private theorem readListSym_eq_readCatInputTape (x : List Bool) (pos : Fin (x.length + 2)) :
    readListSym x pos.val = readCatInputTape x pos := by
  unfold readListSym readCatInputTape
  by_cases h0 : pos.val = 0
  · simp [h0]
  · have hpos : 0 < pos.val := Nat.pos_of_ne_zero h0
    by_cases hle : pos.val ≤ x.length
    · have hne : pos.val ≠ x.length + 1 := by omega
      have hlt : pos.val - 1 < x.length := by omega
      simp [h0, hle, hne, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    · have heq : pos.val = x.length + 1 := by have := pos.isLt; omega
      simp [heq]

private theorem readListSym_eq_readCatBoundedTape {L : ℕ} (t : Fin L → Bool) (pos : Fin (L + 2)) :
    readListSym (List.ofFn t) pos.val = readCatBoundedTape t pos := by
  unfold readListSym readCatBoundedTape
  by_cases h0 : pos.val = 0
  · simp [h0]
  · by_cases hle : pos.val ≤ L
    · have hne : pos.val ≠ L + 1 := by omega
      have hlt : pos.val - 1 < L := by omega
      have hlen : (List.ofFn t).length = L := List.length_ofFn
      simp only [beq_iff_eq, h0, ↓reduceIte, hlen, hle, decide_true, hne, ↓reduceDIte]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hlt),
        Option.getD_some, List.getElem_ofFn]
    · have heq : pos.val = L + 1 := by have := pos.isLt; omega
      simp [heq]

private theorem moveListPos_eq_val_moveCatBoundedPos {L : ℕ} (pos : Fin (L + 2)) (m : SignType) :
    moveListPos L pos.val m = (moveCatBoundedPos pos m).val := by
  unfold moveListPos moveCatBoundedPos
  cases m with
  | zero => simp
  | neg =>
    have hval := Turing.val_moveInputPos_eq pos .neg
    change pos.val - 1 = (Turing.moveInputPos pos .neg).val
    have hcast : ((SignType.neg : SignType).cast : ℤ) = -1 := rfl
    rw [hcast] at hval
    have hlt := pos.isLt
    omega
  | pos =>
    have hval := Turing.val_moveInputPos_eq pos .pos
    change min (L + 1) (pos.val + 1) = (Turing.moveInputPos pos .pos).val
    have hcast : ((SignType.pos : SignType).cast : ℤ) = 1 := rfl
    rw [hcast] at hval
    have hlt := pos.isLt
    omega

private theorem writeListTape_eq_ofFn {L : ℕ} (t : Fin L → Bool) (pos : Fin (L + 2))
    (wb : Option Bool) :
    writeListTape (List.ofFn t) pos.val wb = List.ofFn (writeCatBoundedTape t pos wb) := by
  rcases wb with _ | b
  · simp [writeListTape, writeCatBoundedTape_none]
  · unfold writeListTape writeCatBoundedTape
    have hne : (some b == none) = false := rfl
    have hlen : (List.ofFn t).length = L := List.length_ofFn
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]
    by_cases h1 : 1 ≤ pos.val ∧ pos.val ≤ L
    · have hb : (if (some b == some true) then true else false) = b := by cases b <;> rfl
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp only [h1.1, h1.2, decide_true, Bool.and_self, ↓reduceIte, hb]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop, hlen]; omega
      · intro idx hi1 hi2
        have hiL : idx < L := by simpa [List.length_ofFn] using hi2
        rw [List.getElem_ofFn]
        have htake_len : ((List.ofFn t).take (pos.val - 1)).length = pos.val - 1 := by
          rw [List.length_take, hlen]; omega
        by_cases hlt : idx < pos.val - 1
        · have hne_idx : (⟨idx, hiL⟩ : Fin L) ≠ ⟨pos.val - 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Function.update_of_ne hne_idx, List.getElem_append_left (by simp [htake_len]; omega),
            List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
        · by_cases heq : idx = pos.val - 1
          · have heq_fin : (⟨idx, hiL⟩ : Fin L) = ⟨pos.val - 1, by omega⟩ := Fin.ext heq
            rw [heq_fin, Function.update_self,
              List.getElem_append_left (by simp [htake_len]; omega),
              List.getElem_append_right (by omega)]
            simp [htake_len, heq]
          · have hgt : pos.val ≤ idx := by omega
            have hne_idx : (⟨idx, hiL⟩ : Fin L) ≠ ⟨pos.val - 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hne_idx,
              List.getElem_append_right (by simp [htake_len]; omega), List.getElem_drop,
              List.getElem_ofFn]
            congr 1
            apply Fin.ext
            simp only [List.length_append, htake_len, List.length_singleton]
            omega
    · have hcond : (decide (1 ≤ pos.val) && decide (pos.val ≤ L)) = false := by
        by_cases h1a : 1 ≤ pos.val <;> by_cases h1b : pos.val ≤ L <;> simp_all
      simp [hcond, h1]

private theorem simStep_encodeCatalyticCfg {k : ℕ} {State : Type} {wLen : Fin k → ℕ} {cLen : ℕ}
    (M : CatalyticTM k State) (x : List Bool) (cfg : CatalyticCfg k State x.length wLen cLen) :
    simStep M (encodeCatalyticCfg x cfg) = encodeCatalyticCfg x (M.step x cfg) := by
  rcases hst : cfg.state with q | b
  · unfold simStep encodeCatalyticCfg CatalyticTM.step
    rw [hst]
    dsimp only [Sum.elim, Bool.false_eq_true, ↓reduceIte]
    have hget : ∀ i : Fin k,
        ((List.finRange k).map fun j ↦ (List.ofFn (cfg.workTapes j), (cfg.workPos j).val)).getD
          i.val ([], 0) = (List.ofFn (cfg.workTapes i), (cfg.workPos i).val) := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
        List.getElem_map, List.getElem_finRange]
      rfl
    have hin : readListSym x cfg.inputPos.val = readCatInputTape x cfg.inputPos :=
      readListSym_eq_readCatInputTape x cfg.inputPos
    have hws : (fun i : Fin k ↦
        let p := ((List.finRange k).map fun j ↦
          (List.ofFn (cfg.workTapes j), (cfg.workPos j).val)).getD i.val ([], 0)
        readListSym p.1 p.2) =
        fun i ↦ readCatBoundedTape (cfg.workTapes i) (cfg.workPos i) := by
      funext i; dsimp only; rw [hget i, readListSym_eq_readCatBoundedTape]
    have hcat : readListSym (List.ofFn cfg.catTape) cfg.catPos.val =
        readCatBoundedTape cfg.catTape cfg.catPos :=
      readListSym_eq_readCatBoundedTape cfg.catTape cfg.catPos
    rw [hin, hws, hcat]
    set act := M.tr q (readCatInputTape x cfg.inputPos)
      (fun i ↦ readCatBoundedTape (cfg.workTapes i) (cfg.workPos i))
      (readCatBoundedTape cfg.catTape cfg.catPos)
    dsimp only [CatalyticAction.apply]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · exact moveListPos_eq_val_moveCatBoundedPos cfg.inputPos act.inputMove
    · apply List.map_congr_left
      intro i _
      rw [hget i, List.length_ofFn]
      refine Prod.ext ?_ ?_
      · rw [writeListTape_eq_ofFn]
        unfold workWriteFor
        rcases act.workAct with _ | ⟨j, wb, _⟩
        · simp [writeCatBoundedTape_none]
        · by_cases hij : i = j
          · subst hij; simp
          · simp [hij, writeCatBoundedTape_none]
      · rw [moveListPos_eq_val_moveCatBoundedPos]
        unfold workMoveFor
        rcases act.workAct with _ | ⟨j, _, m⟩
        · simp [moveCatBoundedPos]
        · by_cases hij : i = j
          · subst hij; simp
          · simp [hij, moveCatBoundedPos]
    · exact writeListTape_eq_ofFn cfg.catTape cfg.catPos act.catWrite
    · rw [List.length_ofFn]
      exact moveListPos_eq_val_moveCatBoundedPos cfg.catPos act.catMove
  · unfold simStep encodeCatalyticCfg
    rw [M.step_halted x hst, hst]
    rfl

private theorem simStep_iterate_encodeCatalyticCfg {k : ℕ} {State : Type} {wLen : Fin k → ℕ}
    {cLen : ℕ} (M : CatalyticTM k State) (x : List Bool)
    (cfg : CatalyticCfg k State x.length wLen cLen) (t : ℕ) :
    (simStep M)^[t] (encodeCatalyticCfg x cfg) = encodeCatalyticCfg x (M.runFrom x cfg t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (simStep M)^[t + 1] (encodeCatalyticCfg x cfg) =
      encodeCatalyticCfg x ((M.step x)^[t + 1] cfg)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, simStep_encodeCatalyticCfg]
    rfl

private theorem computableInPolyTime_readListSym :
    ComputableInPolyTime (fun p : List Bool × ℕ ↦ readListSym p.1 p.2)
      (encPair encBits encUnary) (encFinite CatalyticTapeSym) := by
  unfold readListSym
  have hbit : ComputableInPolyTime CatalyticTapeSym.bit encBool (encFinite CatalyticTapeSym) :=
    ComputableInPolyTime.of_finite _
  fun_prop

private theorem computableInPolyTime_moveListPos :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × SignType ↦ moveListPos p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encFinite SignType)) encUnary := by
  unfold moveListPos
  fun_prop

private theorem computableInPolyTime_writeListTape :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × Option Bool ↦ writeListTape p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encUnary) (encFinite (Option Bool))) encBits := by
  unfold writeListTape
  have hsing : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × Option Bool ↦
        [if p.2 == some true then true else false])
      (encPair (encPair encBits encUnary) (encFinite (Option Bool))) encBits := by
    have h1 : ComputableInPolyTime (fun o : Option Bool ↦ [if o == some true then true else false])
        (encFinite (Option Bool)) encBits := ComputableInPolyTime.of_finite _
    fun_prop
  fun_prop

private theorem computableInPolyTime_simStep {k : ℕ} {State : Type} [Finite State]
    (M : CatalyticTM k State) :
    ComputableInPolyTime (simStep M) (encSimCfg State) (encSimCfg State) := by
  have : Finite (CatalyticAction k State) := by
    refine Finite.of_injective
      (fun a : CatalyticAction k State ↦
        (a.inputMove, a.workAct, a.catWrite, a.catMove, a.nextState))
      (fun a b h ↦ by
        rcases a with ⟨_, _, _, _, _⟩; rcases b with ⟨_, _, _, _, _⟩
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl)
  let encS := encSimCfg State
  have hx : ComputableInPolyTime (fun c : SimCfg State ↦ c.1) encS encBits := by
    dsimp [encS, encSimCfg]; fun_prop
  have hst : ComputableInPolyTime (fun c : SimCfg State ↦ c.2.1) encS (encFinite (State ⊕ Bool)) :=
    by dsimp [encS, encSimCfg]; fun_prop
  have hinPos : ComputableInPolyTime (fun c : SimCfg State ↦ c.2.2.1) encS encUnary := by
    dsimp [encS, encSimCfg]; fun_prop
  have hws : ComputableInPolyTime (fun c : SimCfg State ↦ c.2.2.2.1) encS
      (encList (encPair encBits encUnary)) := by
    dsimp [encS, encSimCfg]; fun_prop
  have hcat : ComputableInPolyTime (fun c : SimCfg State ↦ c.2.2.2.2.1) encS encBits := by
    dsimp [encS, encSimCfg]; fun_prop
  have hcatPos : ComputableInPolyTime (fun c : SimCfg State ↦ c.2.2.2.2.2) encS encUnary := by
    dsimp [encS, encSimCfg]; fun_prop
  have hhalted : ComputableInPolyTime
      (fun c : SimCfg State ↦ Sum.elim (fun _ ↦ false) (fun _ ↦ true) c.2.1) encS encBool :=
    (ComputableInPolyTime.of_finite (Sum.elim (fun _ : State ↦ false) (fun _ : Bool ↦ true))).comp
      hst
  have hinSym : ComputableInPolyTime (fun c : SimCfg State ↦ readListSym c.1 c.2.2.1) encS
      (encFinite CatalyticTapeSym) :=
    computableInPolyTime_readListSym.comp (hx.prod hinPos)
  have hcatSym : ComputableInPolyTime (fun c : SimCfg State ↦ readListSym c.2.2.2.2.1 c.2.2.2.2.2)
      encS (encFinite CatalyticTapeSym) :=
    computableInPolyTime_readListSym.comp (hcat.prod hcatPos)
  have hwReadI : ∀ i : Fin k, ComputableInPolyTime
      (fun c : SimCfg State ↦
        let p := c.2.2.2.1.getD i.val ([], 0)
        readListSym p.1 p.2) encS (encFinite CatalyticTapeSym) := fun i ↦ by
    have hp : ComputableInPolyTime (fun c : SimCfg State ↦ c.2.2.2.1.getD i.val ([], 0)) encS
        (encPair encBits encUnary) :=
      ComputableInPolyTime.listGetDWithInput hws (ComputableInPolyTime.const i.val) ([], 0)
    exact computableInPolyTime_readListSym.comp hp
  have hwSymsList : ComputableInPolyTime
      (fun c : SimCfg State ↦ (List.finRange k).map fun i ↦
        let p := c.2.2.2.1.getD i.val ([], 0)
        readListSym p.1 p.2) encS (encList (encFinite CatalyticTapeSym)) :=
    ComputableInPolyTime.mapConst (List.finRange k) fun i _ ↦ hwReadI i
  have hwSyms : ComputableInPolyTime
      (fun c : SimCfg State ↦ (fun i : Fin k ↦
        let p := c.2.2.2.1.getD i.val ([], 0)
        readListSym p.1 p.2)) encS (encFinFn k (encFinite CatalyticTapeSym)) :=
    hwSymsList.of_enc_eq fun c ↦ by simp [encFinFn_apply, List.ofFn_eq_map]
  have htr : ComputableInPolyTime
      (fun t : (State ⊕ Bool) × CatalyticTapeSym × (Fin k → CatalyticTapeSym) × CatalyticTapeSym ↦
        match t.1 with
        | .inl q => M.tr q t.2.1 t.2.2.1 t.2.2.2
        | .inr _ => M.tr M.q₀ t.2.1 t.2.2.1 t.2.2.2)
      (encPair (encFinite (State ⊕ Bool))
        (encPair (encFinite CatalyticTapeSym)
          (encPair (encFinFn k (encFinite CatalyticTapeSym)) (encFinite CatalyticTapeSym))))
      (encFinite (CatalyticAction k State)) :=
    ComputableInPolyTime.of_finite _
  have hact : ComputableInPolyTime
      (fun c : SimCfg State ↦
        match c.2.1 with
        | .inl q => M.tr q (readListSym c.1 c.2.2.1)
            (fun i ↦ let p := c.2.2.2.1.getD i.val ([], 0); readListSym p.1 p.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2)
        | .inr _ => M.tr M.q₀ (readListSym c.1 c.2.2.1)
            (fun i ↦ let p := c.2.2.2.1.getD i.val ([], 0); readListSym p.1 p.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2))
      encS (encFinite (CatalyticAction k State)) :=
    htr.comp (hst.prod (hinSym.prod (hwSyms.prod hcatSym)))
  have hnextSt : ComputableInPolyTime
      (fun c : SimCfg State ↦ (match c.2.1 with
        | .inl q => M.tr q (readListSym c.1 c.2.2.1)
            (fun i ↦ let p := c.2.2.2.1.getD i.val ([], 0); readListSym p.1 p.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2)
        | .inr _ => M.tr M.q₀ (readListSym c.1 c.2.2.1)
            (fun i ↦ let p := c.2.2.2.1.getD i.val ([], 0); readListSym p.1 p.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2)).nextState)
      encS (encFinite (State ⊕ Bool)) :=
    (ComputableInPolyTime.of_finite CatalyticAction.nextState).comp hact
  have hinPos' : ComputableInPolyTime
      (fun c : SimCfg State ↦ moveListPos c.1.length c.2.2.1 (match c.2.1 with
        | .inl q => M.tr q (readListSym c.1 c.2.2.1)
            (fun i ↦ let p := c.2.2.2.1.getD i.val ([], 0); readListSym p.1 p.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2)
        | .inr _ => M.tr M.q₀ (readListSym c.1 c.2.2.1)
            (fun i ↦ let p := c.2.2.2.1.getD i.val ([], 0); readListSym p.1 p.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2)).inputMove)
      encS encUnary :=
    computableInPolyTime_moveListPos.comp
      (((ComputableInPolyTime.length_bits_comp hx).prod hinPos).prod
        ((ComputableInPolyTime.of_finite CatalyticAction.inputMove).comp hact))
  have hws' : ComputableInPolyTime
      (fun c : SimCfg State ↦ (List.finRange k).map fun i ↦
        let p := c.2.2.2.1.getD i.val ([], 0)
        let act := match c.2.1 with
          | .inl q => M.tr q (readListSym c.1 c.2.2.1)
              (fun j ↦ let q' := c.2.2.2.1.getD j.val ([], 0); readListSym q'.1 q'.2)
              (readListSym c.2.2.2.2.1 c.2.2.2.2.2)
          | .inr _ => M.tr M.q₀ (readListSym c.1 c.2.2.1)
              (fun j ↦ let q' := c.2.2.2.1.getD j.val ([], 0); readListSym q'.1 q'.2)
              (readListSym c.2.2.2.2.1 c.2.2.2.2.2)
        (writeListTape p.1 p.2 (workWriteFor i act),
          moveListPos p.1.length p.2 (workMoveFor i act)))
      encS (encList (encPair encBits encUnary)) :=
    ComputableInPolyTime.mapConst (List.finRange k) fun i _ ↦ by
      have hp : ComputableInPolyTime (fun c : SimCfg State ↦ c.2.2.2.1.getD i.val ([], 0)) encS
          (encPair encBits encUnary) :=
        ComputableInPolyTime.listGetDWithInput hws (ComputableInPolyTime.const i.val) ([], 0)
      have hw1 := computableInPolyTime_writeListTape.comp
        (hp.prod ((ComputableInPolyTime.of_finite (workWriteFor i)).comp hact))
      have hw2 := computableInPolyTime_moveListPos.comp
        ((((ComputableInPolyTime.length_bits_comp hp.fst').prod hp.snd')).prod
          ((ComputableInPolyTime.of_finite (workMoveFor i)).comp hact))
      exact hw1.prod hw2
  have hcat' : ComputableInPolyTime
      (fun c : SimCfg State ↦ writeListTape c.2.2.2.2.1 c.2.2.2.2.2 (match c.2.1 with
        | .inl q => M.tr q (readListSym c.1 c.2.2.1)
            (fun j ↦ let q' := c.2.2.2.1.getD j.val ([], 0); readListSym q'.1 q'.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2)
        | .inr _ => M.tr M.q₀ (readListSym c.1 c.2.2.1)
            (fun j ↦ let q' := c.2.2.2.1.getD j.val ([], 0); readListSym q'.1 q'.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2)).catWrite)
      encS encBits :=
    computableInPolyTime_writeListTape.comp
      ((hcat.prod hcatPos).prod
        ((ComputableInPolyTime.of_finite CatalyticAction.catWrite).comp hact))
  have hcatPos' : ComputableInPolyTime
      (fun c : SimCfg State ↦ moveListPos c.2.2.2.2.1.length c.2.2.2.2.2 (match c.2.1 with
        | .inl q => M.tr q (readListSym c.1 c.2.2.1)
            (fun j ↦ let q' := c.2.2.2.1.getD j.val ([], 0); readListSym q'.1 q'.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2)
        | .inr _ => M.tr M.q₀ (readListSym c.1 c.2.2.1)
            (fun j ↦ let q' := c.2.2.2.1.getD j.val ([], 0); readListSym q'.1 q'.2)
            (readListSym c.2.2.2.2.1 c.2.2.2.2.2)).catMove)
      encS encUnary :=
    computableInPolyTime_moveListPos.comp
      (((ComputableInPolyTime.length_bits_comp hcat).prod hcatPos).prod
        ((ComputableInPolyTime.of_finite CatalyticAction.catMove).comp hact))
  unfold simStep
  exact hhalted.ite' ComputableInPolyTime.id'
    (hx.prod (hnextSt.prod (hinPos'.prod (hws'.prod (hcat'.prod hcatPos')))))

private theorem length_encSimCfg_encodeCatalyticCfg {k : ℕ} {State : Type} [Finite State]
    {wLen : Fin k → ℕ} {cLen : ℕ} (x : List Bool)
    (cfg : CatalyticCfg k State x.length wLen cLen) :
    (encSimCfg State (encodeCatalyticCfg x cfg)).length ≤
      4 * x.length + 2 * Nat.card (State ⊕ Bool) +
        12 * (∑ i : Fin k, wLen i) + 10 * k + 3 * cLen + 12 := by
  have hst := length_encFinite_lt cfg.state
  have hin := cfg.inputPos.isLt
  have hcatp := cfg.catPos.isLt
  have hws_len : (encList (encPair encBits encUnary)
      ((List.finRange k).map fun i ↦ (List.ofFn (cfg.workTapes i), (cfg.workPos i).val))).length ≤
      6 * (∑ i : Fin k, wLen i) + 5 * k := by
    rw [length_encList, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    calc
      ∑ i : Fin k, (2 * (encPair encBits encUnary
          (List.ofFn (cfg.workTapes i), (cfg.workPos i).val)).length + 1)
          ≤ ∑ i : Fin k, (6 * wLen i + 5) := by
        apply Finset.sum_le_sum
        intro i _
        have hwi := (cfg.workPos i).isLt
        simp only [length_encPair, encBits_apply, List.length_ofFn, encUnary_apply,
          List.length_replicate]
        omega
      _ = 6 * (∑ i : Fin k, wLen i) + 5 * k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_comm k 5]
  dsimp only [encSimCfg, encodeCatalyticCfg]
  simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate, List.length_ofFn]
  omega

private theorem nat_log2_eq_bits_len_sub_one (n : ℕ) : Nat.log2 n = (encNat n).length - 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle : n.size ≤ Nat.log2 n + 1 := Nat.size_le.mpr Nat.lt_log2_self
    have hgt : Nat.log2 n < n.size := by
      by_contra hle'
      have h1 : n < 2 ^ n.size := Nat.lt_size_self n
      have h2 : 2 ^ n.size ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn.ne'
      omega
    omega

private theorem computableInPolyTime_log2 :
    ComputableInPolyTime Nat.log2 encUnary encUnary := by
  have h1 : ComputableInPolyTime (fun n : ℕ ↦ (encNat n).length - 1) encUnary encUnary := by
    have hbits : ComputableInPolyTime (fun n : ℕ ↦ encNat n) encUnary encBits :=
      ComputableInPolyTime.encoding_comp ComputableInPolyTime.unary_to_binary
    exact ComputableInPolyTime.unary_sub' (ComputableInPolyTime.length_bits_comp hbits)
      (ComputableInPolyTime.const 1)
  exact h1.of_enc_eq fun n ↦ by rw [nat_log2_eq_bits_len_sub_one]

private theorem nat_bits_two_pow (m : ℕ) : (2 ^ m).bits = List.replicate m false ++ [true] := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ', Nat.bit0_bits _ (Nat.two_pow_pos m).ne', ih, List.replicate_succ,
      List.cons_append]

private theorem computableInPolyTime_two_pow :
    ComputableInPolyTime (fun m : ℕ ↦ 2 ^ m) encUnary encNat :=
  (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsReplicate false)
    (ComputableInPolyTime.const [true])).of_enc_eq fun m ↦ by
      simp [encNat_apply, nat_bits_two_pow]

end PolyTimeStepSimulator

section CatalyticUpperBounds

/-- **`CL ⊆ ZPP`** [Buhrman–Cleve–Koucký–Loff–Speelman ]: every problem in deterministic
catalytic logspace belongs to zero-error probabilistic polynomial time.
-/
theorem CL_subset_ZPP {α : Type} (enc : α ↪ List Bool) :
    CL enc ⊆ ZPP enc := by
  classical
  rintro A ⟨k, State, hfin, hdec, M, c₁, c₂, d, hM⟩
  let _ : Finite State := @Finite.of_fintype State hfin
  let wLen (i : Fin k) (n : ℕ) : ℕ := c₁ i * Nat.log2 n + c₂ i
  let cLen (n : ℕ) : ℕ := (n + 1) ^ d
  let D_w1 : ℕ := ∑ i : Fin k, c₁ i
  let C_w2 : ℕ := ∏ i : Fin k, 2 ^ (c₂ i)
  let C_wp : ℕ := ∏ i : Fin k, (c₁ i + c₂ i + 2)
  let C_cfg : ℕ := (Fintype.card State + 2) * 2 * C_w2 * C_wp * 3 + 1
  let D_cfg : ℕ := 1 + D_w1 + k + d
  let P_step : Polynomial ℕ := Polynomial.C C_cfg * (Polynomial.X + 1) ^ D_cfg + 1
  have hP_pos : ∀ n, 0 < P_step.eval n := fun n ↦ by simp [P_step]
  have hcard_le : ∀ n,
      (Fintype.card State + 2) * (n + 2) *
        (∏ i : Fin k, 2 ^ wLen i n) * (∏ i : Fin k, (wLen i n + 2)) * (cLen n + 2) ≤
      P_step.eval n := fun n ↦ by
    have hlog_le : Nat.log2 n ≤ n := Nat.log2_le_self n
    have h2log_le : 2 ^ Nat.log2 n ≤ n + 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (Nat.log2_self_le hn.ne').trans (Nat.le_succ n)
    have hprod1 : (∏ i : Fin k, 2 ^ wLen i n) ≤ C_w2 * (n + 1) ^ D_w1 := by
      calc
        ∏ i : Fin k, 2 ^ (c₁ i * Nat.log2 n + c₂ i)
            = ∏ i : Fin k, (2 ^ c₂ i * (2 ^ Nat.log2 n) ^ c₁ i) := by
          apply Finset.prod_congr rfl; intro i _
          rw [pow_add, mul_comm (2 ^ (c₁ i * Nat.log2 n)), mul_comm (c₁ i), pow_mul]
        _ ≤ ∏ i : Fin k, (2 ^ c₂ i * (n + 1) ^ c₁ i) := by
          apply Finset.prod_le_prod
          intro i _
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2log_le _)
        _ = C_w2 * (n + 1) ^ D_w1 := by
          dsimp only [D_w1]
          rw [Finset.prod_mul_distrib]
          congr 1
          exact Finset.prod_pow_eq_pow_sum ..
    have hprod2 : (∏ i : Fin k, (wLen i n + 2)) ≤ C_wp * (n + 1) ^ k := by
      calc
        ∏ i : Fin k, (c₁ i * Nat.log2 n + c₂ i + 2)
            ≤ ∏ i : Fin k, ((c₁ i + c₂ i + 2) * (n + 1)) := by
          apply Finset.prod_le_prod
          intro i _
          have := Nat.mul_le_mul_left (c₁ i) hlog_le
          nlinarith
        _ = C_wp * (n + 1) ^ k := by
          dsimp only [C_wp]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
    have hc2 : cLen n + 2 ≤ 3 * (n + 1) ^ d := by
      have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ (Nat.zero_lt_succ n)
      dsimp only [cLen]; omega
    have hmul : (Fintype.card State + 2) * (n + 2) * (∏ i : Fin k, 2 ^ wLen i n) *
          (∏ i : Fin k, (wLen i n + 2)) * (cLen n + 2) ≤
        (Fintype.card State + 2) * (2 * (n + 1)) * (C_w2 * (n + 1) ^ D_w1) *
          (C_wp * (n + 1) ^ k) * (3 * (n + 1) ^ d) := by
      gcongr
    have hpow_comb : (Fintype.card State + 2) * (2 * (n + 1)) * (C_w2 * (n + 1) ^ D_w1) *
          (C_wp * (n + 1) ^ k) * (3 * (n + 1) ^ d) =
        ((Fintype.card State + 2) * 2 * C_w2 * C_wp * 3) * (n + 1) ^ D_cfg := by
      dsimp only [D_cfg]
      rw [pow_add, pow_add, pow_add, pow_one]
      ring
    rw [hpow_comb] at hmul
    have hPeval : P_step.eval n = C_cfg * (n + 1) ^ D_cfg + 1 := by simp [P_step]
    rw [hPeval]
    have hC : (Fintype.card State + 2) * 2 * C_w2 * C_wp * 3 ≤ C_cfg := by dsimp [C_cfg]; omega
    exact hmul.trans (Nat.le_trans (Nat.mul_le_mul_right _ hC) (Nat.le_succ _))
  let p_rand : Polynomial ℕ := (Polynomial.X + 1) ^ d
  let initSim (p : α × List Bool) : SimCfg State :=
    let x := enc p.1
    let n := x.length
    (x, .inl M.q₀, 0,
      (List.finRange k).map fun i ↦ (List.replicate (wLen i n) false, 0),
      p.2.take (cLen n), 0)
  let stepCount (p : α × List Bool) : ℕ := 2 * P_step.eval (enc p.1).length
  let V (p : α × List Bool) : Option Bool :=
    Sum.elim (fun _ ↦ none) some ((simStep M)^[stepCount p] (initSim p)).2.1
  refine mem_ZPP.mpr ⟨p_rand, V, ?_, ?_⟩
  · let encIn := encPair enc encBits
    have hx : ComputableInPolyTime (fun p : α × List Bool ↦ enc p.1) encIn encBits :=
      ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst enc encBits)
    have hn : ComputableInPolyTime (fun p : α × List Bool ↦ (enc p.1).length) encIn encUnary :=
      ComputableInPolyTime.length_bits_comp hx
    have hlog : ComputableInPolyTime (fun p : α × List Bool ↦ Nat.log2 (enc p.1).length)
        encIn encUnary :=
      computableInPolyTime_log2.comp hn
    have hinit : ComputableInPolyTime initSim encIn (encSimCfg State) := by
      unfold initSim
      have hws0 : ComputableInPolyTime
          (fun p : α × List Bool ↦ (List.finRange k).map fun i ↦
            (List.replicate (wLen i (enc p.1).length) false, 0))
          encIn (encList (encPair encBits encUnary)) :=
        ComputableInPolyTime.mapConst (List.finRange k) fun i _ ↦ by
          have hw_i : ComputableInPolyTime (fun p : α × List Bool ↦ wLen i (enc p.1).length)
              encIn encUnary := by
            dsimp only [wLen]; fun_prop
          exact ((ComputableInPolyTime.bitsReplicate false).comp hw_i).prod
            (ComputableInPolyTime.const 0)
      have hcL : ComputableInPolyTime (fun p : α × List Bool ↦ cLen (enc p.1).length)
          encIn encUnary := by
        dsimp only [cLen]; fun_prop
      have hcat0 : ComputableInPolyTime (fun p : α × List Bool ↦ p.2.take (cLen (enc p.1).length))
          encIn encBits :=
        ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd enc encBits) hcL
      exact hx.prod ((ComputableInPolyTime.const (Sum.inl M.q₀ : State ⊕ Bool)).prod
        ((ComputableInPolyTime.const 0).prod (hws0.prod
          (hcat0.prod (ComputableInPolyTime.const 0)))))
    have hcnt : ComputableInPolyTime stepCount encIn encUnary := by
      dsimp only [stepCount]; fun_prop
    let B_sum : ℕ := ∑ i : Fin k, (c₁ i + c₂ i)
    let bound (p : α × List Bool) : ℕ :=
      let m := (encIn p).length
      4 * m + 2 * Nat.card (State ⊕ Bool) + 12 * (B_sum * (m + 1)) + 10 * k + 3 * (m + 1) ^ d + 12
    have hbound : PolyBounded (fun p ↦ (encIn p).length) bound :=
      PolyBounded.of_polynomiallyBounded
        (bound := fun m ↦ 4 * m + 2 * Nat.card (State ⊕ Bool) + 12 * (B_sum * (m + 1)) +
          10 * k + 3 * (m + 1) ^ d + 12)
        (fun p ↦ (encIn p).length) (by fun_prop)
    have hiter : ComputableInPolyTime
        (fun p : α × List Bool ↦ (simStep M)^[stepCount p] (initSim p))
        encIn (encSimCfg State) := by
      have h := ComputableInPolyTime.iterateWith (encPar := encBool) (par := fun _ ↦ false)
        (step := fun _ s ↦ simStep M s)
        (ComputableInPolyTime.const false) hcnt hinit
        ((computableInPolyTime_simStep M).comp (ComputableInPolyTime.snd encBool (encSimCfg State)))
        hbound (fun p t _ ↦ ?_)
      · simpa only using h
      · let x := enc p.1
        let n := x.length
        let catL := p.2.take (cLen n)
        let τ_list : Fin catL.length → Bool := fun j ↦ catL[j.val]
        have hinit_eq : initSim p = encodeCatalyticCfg x
            (M.initCfg n (fun i ↦ wLen i n) τ_list) := by
          dsimp only [initSim, encodeCatalyticCfg, CatalyticTM.initCfg]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))))
          · apply List.map_congr_left; intro i _
            refine Prod.ext ?_ rfl
            apply List.ext_getElem
            · simp [n, x]
            · intro j _ _; simp
          · apply List.ext_getElem
            · simp [catL, n, x]
            · intro j _ _; simp [τ_list, catL, n, x]
        rw [hinit_eq, simStep_iterate_encodeCatalyticCfg]
        have hlen := length_encSimCfg_encodeCatalyticCfg x
          (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ_list) t)
        have hn_le_m : n ≤ (encIn p).length := by
          dsimp only [encIn, n, x]; simp only [length_encPair]; omega
        have hcat_le : catL.length ≤ ((encIn p).length + 1) ^ d := by
          have h1 : catL.length ≤ cLen n := List.length_take_le _ _
          exact h1.trans (Nat.pow_le_pow_left (by omega) d)
        have hw_sum_le : (∑ i : Fin k, wLen i n) ≤ B_sum * ((encIn p).length + 1) := by
          have hlog_le : Nat.log2 n ≤ (encIn p).length := (Nat.log2_le_self n).trans hn_le_m
          calc
            ∑ i : Fin k, (c₁ i * Nat.log2 n + c₂ i)
                ≤ ∑ i : Fin k, (c₁ i + c₂ i) * ((encIn p).length + 1) := by
              apply Finset.sum_le_sum; intro i _
              have := Nat.mul_le_mul_left (c₁ i) hlog_le; nlinarith
            _ = B_sum * ((encIn p).length + 1) := (Finset.sum_mul ..).symm
        dsimp only [bound]
        omega
    have hst_out : ComputableInPolyTime
        (fun p : α × List Bool ↦ ((simStep M)^[stepCount p] (initSim p)).2.1)
        encIn (encFinite (State ⊕ Bool)) := by
      have hproj : ComputableInPolyTime (fun c : SimCfg State ↦ c.2.1)
          (encSimCfg State) (encFinite (State ⊕ Bool)) := by
        dsimp [encSimCfg]; fun_prop
      exact hproj.comp hiter
    exact (ComputableInPolyTime.of_finite (Sum.elim (fun _ : State ↦ none) some)).comp hst_out
  · intro a
    let x := enc a
    let n := x.length
    have hp_eval : p_rand.eval n = cLen n := by simp [p_rand, cLen]
    have hV_eq : ∀ r : Fin (cLen n) → Bool,
        V (a, List.ofFn r) =
          Sum.elim (fun _ ↦ none) some
            (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) r) (2 * P_step.eval n)).state := by
      intro r
      have hinit_r : initSim (a, List.ofFn r) =
          encodeCatalyticCfg x (M.initCfg n (fun i ↦ wLen i n) r) := by
        dsimp only [initSim, encodeCatalyticCfg, CatalyticTM.initCfg]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))))
        · apply List.map_congr_left; intro i _
          refine Prod.ext ?_ rfl
          apply List.ext_getElem
          · simp [n, x]
          · intro j _ _; simp
        · rw [List.take_of_length_le (by simp [n, x])]
      dsimp only [V, stepCount]
      rw [hinit_r, simStep_iterate_encodeCatalyticCfg]
      rfl
    constructor
    · intro r b hb
      let r' : Fin (cLen n) → Bool := fun j ↦ r (j.cast hp_eval.symm)
      have hr_ofFn : List.ofFn r = List.ofFn r' := by
        apply List.ext_getElem
        · simp [n, x, hp_eval]
        · intro j hj1 hj2; simp [r']
      rw [hr_ofFn, hV_eq r'] at hb
      rcases hst : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) r') (2 * P_step.eval n)).state
        with q | b'
      · rw [hst] at hb; simp at hb
      · rw [hst] at hb
        have hb_eq : b' = b := Option.some.inj (by simpa using hb)
        subst hb_eq
        rcases hM a r' with ⟨t₀, hst₀, _⟩
        have hb'_eq : b' = decide (a ∈ A) := by
          rcases le_total t₀ (2 * P_step.eval n) with hle | hge
          · have heq := M.runFrom_eq_of_halted x _ hle hst₀
            rw [heq, hst₀] at hst; exact (Sum.inr.inj hst).symm
          · have heq := M.runFrom_eq_of_halted x _ hge hst
            rw [heq, hst] at hst₀; exact Sum.inr.inj hst₀
        rw [hb'_eq, decide_eq_true_iff]
    · have hhalt_ex : ∀ τ : Fin (cLen n) → Bool,
          ∃ t, (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) t).isRunning = false := fun τ ↦ by
        rcases hM a τ with ⟨t, hst, _⟩
        refine ⟨t, ?_⟩
        dsimp only [CatalyticCfg.isRunning, x, n, wLen]
        rw [hst]
      let T (τ : Fin (cLen n) → Bool) : ℕ := Nat.find (hhalt_ex τ)
      have hT_halt : ∀ τ,
          (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) (T τ)).state = .inr (decide (a ∈ A)) ∧
          (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) (T τ)).catTape = τ := fun τ ↦ by
        have hnot : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) (T τ)).isRunning = false :=
          Nat.find_spec (hhalt_ex τ)
        rcases hst : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) (T τ)).state with q | b
        · simp [CatalyticCfg.isRunning, hst] at hnot
        · rcases hM a τ with ⟨t₀, hst₀, herr₀⟩
          have hst₀' : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) t₀).state =
              .inr (decide (a ∈ A)) := hst₀
          have hcat₀ : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) t₀).catTape = τ :=
            (hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero herr₀)).symm
          have hcfg_eq : M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) (T τ) =
              M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) t₀ := by
            rcases le_total (T τ) t₀ with hle | hge
            · exact (M.runFrom_eq_of_halted x _ hle hst).symm
            · exact M.runFrom_eq_of_halted x _ hge hst₀'
          rw [← hst, hcfg_eq]
          exact ⟨hst₀', hcat₀⟩
      let traj (τ : Fin (cLen n) → Bool) :
          Finset (CatalyticCfg k State n (fun i ↦ wLen i n) (cLen n)) :=
        (Finset.range (T τ)).image fun t ↦ M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) t
      have htraj_card : ∀ τ, (traj τ).card = T τ := fun τ ↦ by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hrun : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) t₁).isRunning = true := by
            rcases h : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) t₁).isRunning with _ | _
            · exact False.elim (Nat.find_min (hhalt_ex τ) ht₁ h)
            · rfl
          exact M.not_halted_of_repeat x _ hlt heq hrun (T τ) _ (hT_halt τ).1
        · have hrun : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) t₂).isRunning = true := by
            rcases h : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ) t₂).isRunning with _ | _
            · exact False.elim (Nat.find_min (hhalt_ex τ) ht₂ h)
            · rfl
          exact M.not_halted_of_repeat x _ hgt heq.symm hrun (T τ) _ (hT_halt τ).1
      have htraj_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (cLen n) → Bool)) traj := by
        intro τ₁ _ τ₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro cfg hc₁ hc₂
        obtain ⟨t₁, ht₁, heq₁⟩ := Finset.mem_image.mp hc₁
        obtain ⟨t₂, ht₂, heq₂⟩ := Finset.mem_image.mp hc₂
        have hstep_eq : M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₁) (t₁ + T τ₁ + T τ₂) =
            M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₂) (t₂ + T τ₁ + T τ₂) := by
          have h1 : M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₁) (t₁ + T τ₁ + T τ₂) =
              M.runFrom x cfg (T τ₁ + T τ₂) := by
            simp only [CatalyticTM.runFrom] at heq₁ ⊢
            rw [show t₁ + T τ₁ + T τ₂ = (T τ₁ + T τ₂) + t₁ by omega,
              Function.iterate_add_apply, heq₁]
          have h2 : M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₂) (t₂ + T τ₁ + T τ₂) =
              M.runFrom x cfg (T τ₁ + T τ₂) := by
            simp only [CatalyticTM.runFrom] at heq₂ ⊢
            rw [show t₂ + T τ₁ + T τ₂ = (T τ₁ + T τ₂) + t₂ by omega,
              Function.iterate_add_apply, heq₂]
          rw [h1, h2]
        have hl := M.runFrom_eq_of_halted x (M.initCfg n (fun i ↦ wLen i n) τ₁)
          (show T τ₁ ≤ t₁ + T τ₁ + T τ₂ by omega) (hT_halt τ₁).1
        have hr := M.runFrom_eq_of_halted x (M.initCfg n (fun i ↦ wLen i n) τ₂)
          (show T τ₂ ≤ t₂ + T τ₁ + T τ₂ by omega) (hT_halt τ₂).1
        rw [hl, hr] at hstep_eq
        have hτ := congrArg CatalyticCfg.catTape hstep_eq
        rw [(hT_halt τ₁).2, (hT_halt τ₂).2] at hτ
        exact hne hτ
      have hsum_T : (∑ τ : Fin (cLen n) → Bool, T τ) ≤ P_step.eval n * 2 ^ cLen n := by
        calc
          ∑ τ : Fin (cLen n) → Bool, T τ
              = ∑ τ : Fin (cLen n) → Bool, (traj τ).card := by
            apply Finset.sum_congr rfl; intro τ _; exact (htraj_card τ).symm
          _ = (Finset.univ.biUnion traj).card := (Finset.card_biUnion htraj_disj).symm
          _ ≤ Fintype.card (CatalyticCfg k State n (fun i ↦ wLen i n) (cLen n)) :=
            Finset.card_le_univ _
          _ = (Fintype.card State + 2) * (n + 2) *
                (∏ i : Fin k, 2 ^ wLen i n) * (∏ i : Fin k, (wLen i n + 2)) *
                (cLen n + 2) * 2 ^ cLen n := card_catalyticCfg k State n (fun i ↦ wLen i n) (cLen n)
          _ ≤ P_step.eval n * 2 ^ cLen n := Nat.mul_le_mul_right _ (hcard_le n)
      let S_good := Finset.univ.filter fun τ : Fin (cLen n) → Bool ↦ T τ ≤ 2 * P_step.eval n
      let S_bad := Finset.univ.filter fun τ : Fin (cLen n) → Bool ↦ ¬ (T τ ≤ 2 * P_step.eval n)
      have hbad_le : 2 * P_step.eval n * S_bad.card ≤ P_step.eval n * 2 ^ cLen n := by
        calc
          2 * P_step.eval n * S_bad.card
              = ∑ _ ∈ S_bad, (2 * P_step.eval n) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ τ ∈ S_bad, T τ := by
            apply Finset.sum_le_sum; intro τ hτ
            have := (Finset.mem_filter.mp hτ).2; omega
          _ ≤ ∑ τ : Fin (cLen n) → Bool, T τ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ ≤ P_step.eval n * 2 ^ cLen n := hsum_T
      have hbad2 : 2 * S_bad.card ≤ 2 ^ cLen n := by
        have hp := hP_pos n
        have hmul : P_step.eval n * (2 * S_bad.card) ≤ P_step.eval n * 2 ^ cLen n := by
          calc
            P_step.eval n * (2 * S_bad.card) = 2 * P_step.eval n * S_bad.card := by ring
            _ ≤ P_step.eval n * 2 ^ cLen n := hbad_le
        exact Nat.le_of_mul_le_mul_left hmul hp
      have hpart : S_good.card + S_bad.card = 2 ^ cLen n := by
        have h1 := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (cLen n) → Bool)))
          (p := fun τ ↦ T τ ≤ 2 * P_step.eval n)
        simpa [S_good, S_bad] using h1
      have hgood_half : 2 ^ cLen n ≤ 2 * S_good.card := by omega
      have hgood_le_acc : S_good.card ≤
          acceptCount (fun x ↦ (V x).isSome) a (p_rand.eval n) := by
        dsimp only [acceptCount]
        let eqv : (Fin (cLen n) → Bool) ≃ (Fin (p_rand.eval n) → Bool) :=
          Equiv.arrowCongr (Fin.castOrderIso hp_eval.symm).toEquiv (Equiv.refl Bool)
        have hcard_eq : (S_good.map eqv.toEmbedding).card = S_good.card := Finset.card_map _
        rw [← hcard_eq]
        apply Finset.card_le_card
        intro r hr
        obtain ⟨τ, hτ_mem, rfl⟩ := Finset.mem_map.mp hr
        have hT_le : T τ ≤ 2 * P_step.eval n := (Finset.mem_filter.mp hτ_mem).2
        have hofFn : List.ofFn (eqv τ) = List.ofFn τ := by
          apply List.ext_getElem
          · simp [List.length_ofFn, hp_eval]
          · intro j hj1 hj2; simp [List.getElem_ofFn, eqv]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (V (a, List.ofFn (eqv τ))).isSome = true
        rw [hofFn, hV_eq τ]
        have heq := M.runFrom_eq_of_halted x (M.initCfg n (fun i ↦ wLen i n) τ) hT_le (hT_halt τ).1
        rw [heq, (hT_halt τ).1]
        rfl
      rw [hp_eval] at hgood_le_acc ⊢
      exact hgood_half.trans (Nat.mul_le_mul_left 2 hgood_le_acc)

/-- **`LCL[e] ⊆ PSPACE`** for every error function `e : ℕ → ℕ`: every lossy catalytic logspace
machine has at most `2 ^ poly(n)` configurations and is decidable in deterministic polynomial
space. -/
theorem LCL_subset_PSPACE {α : Type} (enc : α ↪ List Bool) (e : ℕ → ℕ) :
    LCL enc e ⊆ PSPACE enc := by
  classical
  rintro A ⟨k, State, hfin, hdec, M, c₁, c₂, d, hM⟩
  let _ : Finite State := @Finite.of_fintype State hfin
  let wLen (i : Fin k) (n : ℕ) : ℕ := c₁ i * Nat.log2 n + c₂ i
  let cLen (n : ℕ) : ℕ := (n + 1) ^ d
  let B_w : ℕ := ∑ i : Fin k, (c₁ i + c₂ i)
  let P_exp : Polynomial ℕ :=
    Polynomial.C (Fintype.card State + 6 + 2 * k) +
      Polynomial.C (1 + 2 * B_w) * (Polynomial.X + 1) +
      Polynomial.C 2 * (Polynomial.X + 1) ^ d
  have hcard_le_pow : ∀ n,
      Fintype.card (CatalyticCfg k State n (fun i ↦ wLen i n) (cLen n)) ≤ 2 ^ P_exp.eval n := by
    intro n
    rw [card_catalyticCfg]
    have hst : Fintype.card State + 2 ≤ 2 ^ (Fintype.card State + 2) := Nat.lt_two_pow_self.le
    have hn2 : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
    have hp1 : (∏ i : Fin k, 2 ^ wLen i n) = 2 ^ (∑ i : Fin k, wLen i n) :=
      Finset.prod_pow_eq_pow_sum ..
    have hp2 : (∏ i : Fin k, (wLen i n + 2)) ≤ 2 ^ (∑ i : Fin k, (wLen i n + 2)) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun i _ ↦ Nat.lt_two_pow_self.le
    have hc2 : cLen n + 2 ≤ 2 ^ (cLen n + 2) := Nat.lt_two_pow_self.le
    have hmul : (Fintype.card State + 2) * (n + 2) * (∏ i : Fin k, 2 ^ wLen i n) *
          (∏ i : Fin k, (wLen i n + 2)) * (cLen n + 2) * 2 ^ cLen n ≤
        2 ^ (Fintype.card State + 2) * 2 ^ (n + 2) * 2 ^ (∑ i : Fin k, wLen i n) *
          2 ^ (∑ i : Fin k, (wLen i n + 2)) * 2 ^ (cLen n + 2) * 2 ^ cLen n := by
      rw [hp1]; gcongr
    have hcomb : 2 ^ (Fintype.card State + 2) * 2 ^ (n + 2) * 2 ^ (∑ i : Fin k, wLen i n) *
          2 ^ (∑ i : Fin k, (wLen i n + 2)) * 2 ^ (cLen n + 2) * 2 ^ cLen n =
        2 ^ ((Fintype.card State + 2) + (n + 2) + (∑ i : Fin k, wLen i n) +
          (∑ i : Fin k, (wLen i n + 2)) + (cLen n + 2) + cLen n) := by
      simp only [pow_add]
    rw [hcomb] at hmul
    refine hmul.trans (Nat.pow_le_pow_right (by decide) ?_)
    have hw_sum : (∑ i : Fin k, wLen i n) ≤ B_w * (n + 1) := by
      have hlog : Nat.log2 n ≤ n := Nat.log2_le_self n
      calc
        ∑ i : Fin k, (c₁ i * Nat.log2 n + c₂ i)
            ≤ ∑ i : Fin k, (c₁ i + c₂ i) * (n + 1) := by
          apply Finset.sum_le_sum; intro i _
          have := Nat.mul_le_mul_left (c₁ i) hlog; nlinarith
        _ = B_w * (n + 1) := (Finset.sum_mul ..).symm
    have hw_sum2 : (∑ i : Fin k, (wLen i n + 2)) = (∑ i : Fin k, wLen i n) + 2 * k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm k 2]
    have hPe : P_exp.eval n =
        (Fintype.card State + 6 + 2 * k) + (1 + 2 * B_w) * (n + 1) + 2 * (n + 1) ^ d := by
      simp [P_exp]
    rw [hw_sum2, hPe]
    dsimp only [cLen]
    nlinarith
  let initSim0 (a : α) : SimCfg State :=
    let x := enc a
    let n := x.length
    (x, .inl M.q₀, 0,
      (List.finRange k).map fun i ↦ (List.replicate (wLen i n) false, 0),
      List.replicate (cLen n) false, 0)
  let stepCnt (a : α) : ℕ := 2 ^ P_exp.eval (enc a).length
  let f (a : α) : Bool :=
    Sum.elim (fun _ ↦ false) id ((simStep M)^[stepCnt a] (initSim0 a)).2.1
  refine mem_PSPACE.mpr ⟨f, ?_, ?_⟩
  · have hx : ComputableInPolyTime (fun a : α ↦ enc a) enc encBits :=
      ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
    have hn : ComputableInPolyTime (fun a : α ↦ (enc a).length) enc encUnary :=
      ComputableInPolyTime.length_bits_comp hx
    have hlog : ComputableInPolyTime (fun a : α ↦ Nat.log2 (enc a).length) enc encUnary :=
      computableInPolyTime_log2.comp hn
    have hstepCnt : ComputableInPolyTime stepCnt enc encNat :=
      computableInPolyTime_two_pow.comp ((ComputableInPolyTime.unary_eval P_exp).comp hn)
    have hinit : ComputableInPolyTime initSim0 enc (encSimCfg State) := by
      unfold initSim0
      have hws0 : ComputableInPolyTime
          (fun a : α ↦ (List.finRange k).map fun i ↦
            (List.replicate (wLen i (enc a).length) false, 0))
          enc (encList (encPair encBits encUnary)) :=
        ComputableInPolyTime.mapConst (List.finRange k) fun i _ ↦ by
          have hw_i : ComputableInPolyTime (fun a : α ↦ wLen i (enc a).length) enc encUnary := by
            dsimp only [wLen]; fun_prop
          exact ((ComputableInPolyTime.bitsReplicate false).comp hw_i).prod
            (ComputableInPolyTime.const 0)
      have hcL : ComputableInPolyTime (fun a : α ↦ cLen (enc a).length) enc encUnary := by
        dsimp only [cLen]; fun_prop
      have hcat0 : ComputableInPolyTime (fun a : α ↦ List.replicate (cLen (enc a).length) false)
          enc encBits :=
        (ComputableInPolyTime.bitsReplicate false).comp hcL
      exact hx.prod ((ComputableInPolyTime.const (Sum.inl M.q₀ : State ⊕ Bool)).prod
        ((ComputableInPolyTime.const 0).prod (hws0.prod
          (hcat0.prod (ComputableInPolyTime.const 0)))))
    let bound (a : α) : ℕ :=
      let m := (enc a).length
      4 * m + 2 * Nat.card (State ⊕ Bool) + 12 * (B_w * (m + 1)) + 10 * k + 3 * (m + 1) ^ d + 12
    have hbound : PolyBounded (fun a ↦ (enc a).length) bound :=
      PolyBounded.of_polynomiallyBounded
        (bound := fun m ↦ 4 * m + 2 * Nat.card (State ⊕ Bool) + 12 * (B_w * (m + 1)) +
          10 * k + 3 * (m + 1) ^ d + 12)
        (fun a ↦ (enc a).length) (by fun_prop)
    have hiter : ComputableInPolySpace
        (fun a : α ↦ (simStep M)^[stepCnt a] (initSim0 a)) enc (encSimCfg State) :=
      ComputableInPolySpace.iterate hstepCnt (.of_polyTime hinit)
        (.of_polyTime (computableInPolyTime_simStep M)) hbound fun a t _ ↦ by
          let x := enc a
          let n := x.length
          let τ₀ : Fin (cLen n) → Bool := fun _ ↦ false
          have hinit_eq : initSim0 a =
              encodeCatalyticCfg x (M.initCfg n (fun i ↦ wLen i n) τ₀) := by
            dsimp only [initSim0, encodeCatalyticCfg, CatalyticTM.initCfg]
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))))
            · apply List.map_congr_left; intro i _
              refine Prod.ext ?_ rfl
              apply List.ext_getElem
              · simp [n, x]
              · intro j _ _; simp
            · apply List.ext_getElem
              · simp [n, x]
              · intro j _ _; simp [τ₀]
          rw [hinit_eq, simStep_iterate_encodeCatalyticCfg]
          have hlen := length_encSimCfg_encodeCatalyticCfg x
            (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₀) t)
          have hw_sum : (∑ i : Fin k, wLen i n) ≤ B_w * (n + 1) := by
            have hlog_le : Nat.log2 n ≤ n := Nat.log2_le_self n
            calc
              ∑ i : Fin k, (c₁ i * Nat.log2 n + c₂ i)
                  ≤ ∑ i : Fin k, (c₁ i + c₂ i) * (n + 1) := by
                apply Finset.sum_le_sum; intro i _
                have := Nat.mul_le_mul_left (c₁ i) hlog_le; nlinarith
              _ = B_w * (n + 1) := (Finset.sum_mul ..).symm
          dsimp only [bound, cLen, n, x] at hlen hw_sum ⊢
          omega
    have hproj : ComputableInPolyTime (fun c : SimCfg State ↦ Sum.elim (fun _ ↦ false) id c.2.1)
        (encSimCfg State) encBool := by
      have hst : ComputableInPolyTime (fun c : SimCfg State ↦ c.2.1)
          (encSimCfg State) (encFinite (State ⊕ Bool)) := by
        dsimp [encSimCfg]; fun_prop
      exact (ComputableInPolyTime.of_finite (Sum.elim (fun _ : State ↦ false) id)).comp hst
    exact (ComputableInPolySpace.of_polyTime hproj).comp hiter
  · intro a
    let x := enc a
    let n := x.length
    let τ₀ : Fin (cLen n) → Bool := fun _ ↦ false
    have hinit_eq : initSim0 a = encodeCatalyticCfg x (M.initCfg n (fun i ↦ wLen i n) τ₀) := by
      dsimp only [initSim0, encodeCatalyticCfg, CatalyticTM.initCfg]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))))
      · apply List.map_congr_left; intro i _
        refine Prod.ext ?_ rfl
        apply List.ext_getElem
        · simp [n, x]
        · intro j _ _; simp
      · apply List.ext_getElem
        · simp [n, x]
        · intro j _ _; simp [τ₀]
    rcases hM a τ₀ with ⟨t₀, hst₀, _⟩
    have hst₀' : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₀) t₀).state =
        .inr (decide (a ∈ A)) := hst₀
    have hex : ∃ t, (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₀) t).isRunning = false :=
      ⟨t₀, by dsimp only [CatalyticCfg.isRunning]; rw [hst₀']⟩
    let T := Nat.find hex
    have hT_le : T ≤ stepCnt a := by
      by_contra hgt
      have hlt_card :
          Fintype.card (CatalyticCfg k State n (fun i ↦ wLen i n) (cLen n)) <
            Fintype.card (Fin (stepCnt a + 1)) := by
        rw [Fintype.card_fin]
        exact Nat.lt_succ_of_le (hcard_le_pow n)
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun u : Fin (stepCnt a + 1) ↦ M.runFrom x (M.initCfg n (fun r ↦ wLen r n) τ₀) u.val)
        hlt_card
      have hne : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv)
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have hrun : (M.runFrom x (M.initCfg n (fun r ↦ wLen r n) τ₀) i.val).isRunning = true := by
          rcases h : (M.runFrom x (M.initCfg n (fun r ↦ wLen r n) τ₀) i.val).isRunning with _ | _
          · exact False.elim (Nat.find_min hex (by omega) h)
          · rfl
        exact M.not_halted_of_repeat x _ hlt heq hrun t₀ _ hst₀'
      · have hrun : (M.runFrom x (M.initCfg n (fun r ↦ wLen r n) τ₀) j.val).isRunning = true := by
          rcases h : (M.runFrom x (M.initCfg n (fun r ↦ wLen r n) τ₀) j.val).isRunning with _ | _
          · exact False.elim (Nat.find_min hex (by omega) h)
          · rfl
        exact M.not_halted_of_repeat x _ hgt' heq.symm hrun t₀ _ hst₀'
    have hT_state :
        (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₀) T).state = .inr (decide (a ∈ A)) := by
      have hnot : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₀) T).isRunning = false :=
        Nat.find_spec hex
      rcases hst : (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₀) T).state with q | b
      · simp [CatalyticCfg.isRunning, hst] at hnot
      · rcases le_total T t₀ with hle | hge
        · have heq := M.runFrom_eq_of_halted x _ hle hst
          rw [heq, hst] at hst₀'; exact hst₀'
        · have heq := M.runFrom_eq_of_halted x _ hge hst₀'
          rw [heq, hst₀'] at hst; exact hst.symm
    have hfinal := M.runFrom_eq_of_halted x (M.initCfg n (fun i ↦ wLen i n) τ₀) hT_le hT_state
    dsimp only [f]
    rw [hinit_eq, simStep_iterate_encodeCatalyticCfg]
    change a ∈ A ↔ Sum.elim (fun _ ↦ false) id
      (M.runFrom x (M.initCfg n (fun i ↦ wLen i n) τ₀) (stepCnt a)).state = true
    rw [hfinal, hT_state]
    simp

end CatalyticUpperBounds

end Cslib.Complexity
