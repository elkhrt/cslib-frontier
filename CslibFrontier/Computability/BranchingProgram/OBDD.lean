module

public import CslibFrontier.Computability.BranchingProgram.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Ordered Binary Decision Diagrams (OBDDs)

An *ordered binary decision diagram* (OBDD) over a variable set `V` with respect to a strict order
`lt : V → V → Prop` is a deterministic Boolean branching program (`BranchingProgram V Bool`) in
which every edge from a node querying `x` to a node querying `y` satisfies `lt x y`.

This module develops the core structure, ordered graph compilation, closure operations, and
layered/width theory of OBDDs over arbitrary variable types on top of
`Cslib.BranchingPrograms.BranchingProgram` and `Cslib.BranchingPrograms.ReadOnceProgram`:

* Structural node inspection (`OBDD.stepAt`) and the ordering predicate (`OBDD.IsOrdered`) on
  branching programs, packaged in `CslibFrontier.BranchingPrograms.OBDD`.
* Ordered graph compilation (`OBDD.OrderedGraph.toOBDD`), supporting layered / complete OBDDs
  from `ReadOnceProgram` (`OBDD.ofReadOnceProgram`) together with product width bounds
  (`OBDD.readOnceProd`).
* Size-preserving and size-bounding closure operations: constants (`OBDD.const`), negation
  (`OBDD.neg`), variable-polarity flipping (`OBDD.flipVars`), partial assignment restriction
  (`OBDD.restrict`, `OBDD.restrictVar`), order-preserving variable renaming (`OBDD.rename`,
  `OBDD.renameOnQueries`), binary synthesis (`OBDD.apply`), and existential variable quantification
  (`OBDD.existsVar`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `CslibFrontier.BranchingPrograms.OBDD.stepAt`: inspect the sink or branch action of a node.
* `CslibFrontier.BranchingPrograms.OBDD.IsOrdered`: the variable-ordering invariant on a branching
  program.
* `CslibFrontier.BranchingPrograms.OBDD`: an ordered binary decision diagram over variables `V`
  with strict order `lt`.
* `CslibFrontier.BranchingPrograms.OBDD.OrderedGraph`: an ordered ranked graph compiling to an
  `OBDD`.
* `CslibFrontier.BranchingPrograms.OBDD.const`, `CslibFrontier.BranchingPrograms.OBDD.neg`,
  `CslibFrontier.BranchingPrograms.OBDD.flipVars`, `CslibFrontier.BranchingPrograms.OBDD.restrict`,
  `CslibFrontier.BranchingPrograms.OBDD.rename`, `CslibFrontier.BranchingPrograms.OBDD.apply`,
  `CslibFrontier.BranchingPrograms.OBDD.existsVar`: closure operations on OBDDs.
* `CslibFrontier.BranchingPrograms.OBDD.ofReadOnceProgram`,
  `CslibFrontier.BranchingPrograms.OBDD.readOnceProd`: layered OBDD compilation and product width
  construction.

## Main results

* `CslibFrontier.BranchingPrograms.OBDD.queriesVar_of_dependsOn`: every essential variable labels
  some query node.
* `CslibFrontier.BranchingPrograms.OBDD.three_le_size_of_nonconst`,
  `CslibFrontier.BranchingPrograms.OBDD.card_add_two_le_size_of_dependsOn`: elementary node lower
  bounds from essential variables.
* `CslibFrontier.BranchingPrograms.OBDD.size_apply`,
  `CslibFrontier.BranchingPrograms.OBDD.eval_apply`,
  `CslibFrontier.BranchingPrograms.OBDD.queriesVar_apply_imp`: product size, semantics, and
  variable containment of binary OBDD synthesis.
* `CslibFrontier.BranchingPrograms.OBDD.size_ofReadOnceProgram`,
  `CslibFrontier.BranchingPrograms.OBDD.eval_ofReadOnceProgram`: width-to-size bound and semantics
  of layered OBDDs.
-/

public section

namespace CslibFrontier.BranchingPrograms

open Cslib.BranchingPrograms

/-! ### Inspecting nodes of a branching program -/

section Nodes

variable {ι α N₁ N₂ : Type*}

/-- Map the target node indices of a branching program step along `g`. -/
def OBDD.stepMap (g : N₁ → N₂) :
    BranchingProgram.Step ι α N₁ → BranchingProgram.Step ι α N₂
  | .sink b => .sink b
  | .branch i next => .branch i (g ∘ next)

/-- Mapping a sink step leaves it unchanged. -/
@[simp] theorem OBDD.stepMap_sink (g : N₁ → N₂) (b : Bool) :
    OBDD.stepMap (ι := ι) (α := α) g (.sink b) = .sink b := by rfl

/-- Mapping a branch step composes its successor function with `g`. -/
@[simp] theorem OBDD.stepMap_branch (g : N₁ → N₂) (i : ι) (next : α → N₁) :
    OBDD.stepMap g (.branch i next) = .branch i (g ∘ next) := by rfl

/-- Mapping a step twice equals mapping along the composite function. -/
theorem OBDD.stepMap_comp {N₃ : Type*} (h : N₂ → N₃) (g : N₁ → N₂)
    (s : BranchingProgram.Step ι α N₁) :
    OBDD.stepMap h (OBDD.stepMap g s) = OBDD.stepMap (h ∘ g) s := by
  cases s <;> rfl

/-- The action at node `v` of a topological sequence of branching program nodes, with successor
indices lifted into `Fin n`. -/
def OBDD.stepAt :
    {n : ℕ} → BranchingProgram.Nodes ι α n → Fin n → BranchingProgram.Step ι α (Fin n)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases (OBDD.stepMap Fin.castSucc step)
      (fun u => OBDD.stepMap Fin.castSucc (OBDD.stepAt P u)) v

/-- The last node of `.node P step` acts by `step` lifted via `Fin.castSucc`. -/
@[simp] theorem OBDD.stepAt_node_last {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (step : BranchingProgram.Step ι α (Fin n)) :
    OBDD.stepAt (.node P step) (Fin.last n) = OBDD.stepMap Fin.castSucc step := by
  simp [OBDD.stepAt]

/-- Earlier nodes of `.node P step` act as in `P`, lifted via `Fin.castSucc`. -/
@[simp] theorem OBDD.stepAt_node_castSucc {n : ℕ} (P : BranchingProgram.Nodes ι α n)
    (step : BranchingProgram.Step ι α (Fin n)) (u : Fin n) :
    OBDD.stepAt (.node P step) u.castSucc = OBDD.stepMap Fin.castSucc (OBDD.stepAt P u) := by
  simp [OBDD.stepAt]

/-- Every outgoing edge of a node in `BranchingProgram.Nodes` goes to a strictly earlier node. -/
theorem OBDD.stepAt_branch_lt :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n) {i : ι} {next : α → Fin n},
      OBDD.stepAt P v = .branch i next → ∀ a, (next a).val < v.val
  | _, .empty, v, _, _, _, _ => v.elim0
  | _, .node P step, v, i, next, hv, a => by
    induction v using Fin.lastCases with
    | last =>
      rw [OBDD.stepAt_node_last] at hv
      cases step with
      | sink b => cases hv
      | branch i₀ next₀ =>
        simp only [OBDD.stepMap_branch, BranchingProgram.Step.branch.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        exact (next₀ a).isLt
    | cast u =>
      rw [OBDD.stepAt_node_castSucc] at hv
      cases hu : OBDD.stepAt P u with
      | sink b =>
        rw [hu, OBDD.stepMap_sink] at hv
        cases hv
      | branch i₀ next₀ =>
        rw [hu, OBDD.stepMap_branch] at hv
        simp only [BranchingProgram.Step.branch.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        exact OBDD.stepAt_branch_lt P u hu a

/-- Evaluating `P` at a sink node returns the sink's Boolean value. -/
theorem OBDD.eval_eq_of_stepAt_sink (x : ι → α) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n) {b : Bool},
      OBDD.stepAt P v = .sink b → P.eval x v = b
  | _, .empty, v, _, _ => v.elim0
  | _, .node P step, v, b, hv => by
    induction v using Fin.lastCases with
    | last =>
      rw [OBDD.stepAt_node_last] at hv
      cases step with
      | sink b₀ =>
        simp only [OBDD.stepMap_sink, BranchingProgram.Step.sink.injEq] at hv
        subst hv
        exact BranchingProgram.Nodes.eval_node_last_sink P b₀ x
      | branch _ _ => cases hv
    | cast u =>
      rw [OBDD.stepAt_node_castSucc] at hv
      cases hu : OBDD.stepAt P u with
      | sink b₀ =>
        rw [hu, OBDD.stepMap_sink] at hv
        simp only [BranchingProgram.Step.sink.injEq] at hv
        subst hv
        rw [BranchingProgram.Nodes.eval_node_castSucc]
        exact OBDD.eval_eq_of_stepAt_sink x P u hu
      | branch _ _ =>
        rw [hu, OBDD.stepMap_branch] at hv
        cases hv

/-- Evaluating `P` at a branch node follows the edge selected by `x i`. -/
theorem OBDD.eval_eq_of_stepAt_branch (x : ι → α) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n) {i : ι} {next : α → Fin n},
      OBDD.stepAt P v = .branch i next → P.eval x v = P.eval x (next (x i))
  | _, .empty, v, _, _, _ => v.elim0
  | _, .node P step, v, i, next, hv => by
    induction v using Fin.lastCases with
    | last =>
      rw [OBDD.stepAt_node_last] at hv
      cases step with
      | sink _ => cases hv
      | branch i₀ next₀ =>
        simp only [OBDD.stepMap_branch, BranchingProgram.Step.branch.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        rw [BranchingProgram.Nodes.eval_node_last_branch, Function.comp_apply,
          BranchingProgram.Nodes.eval_node_castSucc]
    | cast u =>
      rw [OBDD.stepAt_node_castSucc] at hv
      cases hu : OBDD.stepAt P u with
      | sink _ =>
        rw [hu, OBDD.stepMap_sink] at hv
        cases hv
      | branch i₀ next₀ =>
        rw [hu, OBDD.stepMap_branch] at hv
        simp only [BranchingProgram.Step.branch.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        rw [BranchingProgram.Nodes.eval_node_castSucc, Function.comp_apply,
          BranchingProgram.Nodes.eval_node_castSucc]
        exact OBDD.eval_eq_of_stepAt_branch x P u hu

/-- `OBDD.stepAt` of `Nodes.ofFn f` at index `k` is `f k hk` with target indices cast into
`Fin n`. -/
theorem OBDD.stepAt_ofFn :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → BranchingProgram.Step ι α (Fin k))
      (k : ℕ) (hk : k < n),
      OBDD.stepAt (BranchingProgram.Nodes.ofFn f) ⟨k, hk⟩ =
        OBDD.stepMap (Fin.castLE hk.le) (f k hk)
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkeq
    · have hcast : (⟨k, hk⟩ : Fin (n + 1)) = (⟨k, hlt⟩ : Fin n).castSucc := rfl
      rw [hcast, BranchingProgram.Nodes.ofFn, OBDD.stepAt_node_castSucc,
        OBDD.stepAt_ofFn (fun j hj => f j (Nat.lt_succ_of_lt hj)) k hlt, OBDD.stepMap_comp]
      rfl
    · subst hkeq
      have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast, BranchingProgram.Nodes.ofFn, OBDD.stepAt_node_last]
      rfl

end Nodes

/-! ### Ordered Binary Decision Diagrams -/

/-- A branching program respects a strict order `lt` when every edge from a query node reading `x`
to a query node reading `y` satisfies `lt x y`. -/
def OBDD.IsOrdered {V α : Type*} (lt : V → V → Prop) (P : BranchingProgram V α) : Prop :=
  ∀ (v : Fin P.size) (x : V) (next : α → Fin P.size),
    OBDD.stepAt P.nodes v = .branch x next →
      ∀ (a : α) (y : V) (next' : α → Fin P.size),
        OBDD.stepAt P.nodes (next a) = .branch y next' → lt x y

/-- An *ordered binary decision diagram* (OBDD) over variables `V` respecting the relation `lt`. -/
structure OBDD {V : Type*} (lt : V → V → Prop) where
  /-- The underlying deterministic Boolean branching program. -/
  program : BranchingProgram V Bool
  /-- The variable-ordering invariant along every query-to-query edge. -/
  ordered : OBDD.IsOrdered lt program

namespace OBDD

variable {V W : Type*} {lt : V → V → Prop} {ltW : W → W → Prop}

/-- The number of nodes in an OBDD. -/
abbrev size (D : OBDD lt) : ℕ := D.program.size

/-- The Boolean function computed by an OBDD on an assignment `a : V → Bool`. -/
def eval (D : OBDD lt) (a : V → Bool) : Bool := D.program.eval a

/-- Evaluation of an OBDD starting from a specified node `v`. -/
def evalNode (D : OBDD lt) (a : V → Bool) (v : Fin D.size) : Bool :=
  D.program.nodes.eval a v

/-- `D.eval` is `D.evalNode` starting at `D.program.start`. -/
theorem eval_eq_evalNode_start (D : OBDD lt) (a : V → Bool) :
    D.eval a = D.evalNode a D.program.start := by rfl

/-- Evaluating an OBDD at a sink node returns its Boolean label. -/
theorem evalNode_sink (D : OBDD lt) (a : V → Bool) {v : Fin D.size} {b : Bool}
    (hv : stepAt D.program.nodes v = .sink b) :
    D.evalNode a v = b :=
  eval_eq_of_stepAt_sink a D.program.nodes v hv

/-- Evaluating an OBDD at a branch node steps to the successor selected by `a x`. -/
theorem evalNode_branch (D : OBDD lt) (a : V → Bool) {v : Fin D.size} {x : V}
    {next : Bool → Fin D.size} (hv : stepAt D.program.nodes v = .branch x next) :
    D.evalNode a v = D.evalNode a (next (a x)) :=
  eval_eq_of_stepAt_branch a D.program.nodes v hv

/-- Every OBDD has at least one node (its start node). -/
theorem one_le_size (D : OBDD lt) : 1 ≤ D.size :=
  Nat.one_le_of_lt D.program.start.isLt

/-- Along every edge from a node querying `x` to a node querying `y`, `lt x y` holds. -/
theorem ordered_edge (D : OBDD lt) {v : Fin D.size} {x : V} {next : Bool → Fin D.size}
    (hv : stepAt D.program.nodes v = .branch x next) (a : Bool) {y : V}
    {next' : Bool → Fin D.size} (hw : stepAt D.program.nodes (next a) = .branch y next') :
    lt x y :=
  D.ordered v x next hv a y next' hw

/-- Whether variable `x` labels at least one query node of `D`. -/
def queriesVar (D : OBDD lt) (x : V) : Prop :=
  ∃ (v : Fin D.size) (next : Bool → Fin D.size), stepAt D.program.nodes v = .branch x next

/-- The finite set of variables labeling query nodes of `D`. -/
def vars [DecidableEq V] (D : OBDD lt) : Finset V :=
  Finset.univ.biUnion fun v : Fin D.size =>
    match stepAt D.program.nodes v with
    | .sink _ => ∅
    | .branch x _ => {x}

/-- A variable belongs to `D.vars` if and only if `D.queriesVar x`. -/
theorem mem_vars_iff [DecidableEq V] (D : OBDD lt) (x : V) :
    x ∈ D.vars ↔ D.queriesVar x := by
  simp only [vars, queriesVar, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv⟩
    cases hs : stepAt D.program.nodes v with
    | sink b => simp [hs] at hv
    | branch y next =>
      simp only [hs, Finset.mem_singleton] at hv
      exact ⟨v, next, hv ▸ hs⟩
  · rintro ⟨v, next, hv⟩
    exact ⟨v, by simp [hv]⟩

/-- A Boolean function `f` essentially depends on variable `x` if flipping `x` changes `f` on some
assignment. -/
def dependsOn [DecidableEq V] (f : (V → Bool) → Bool) (x : V) : Prop :=
  ∃ a : V → Bool, f (Function.update a x false) ≠ f (Function.update a x true)

/-- Semantic characterization of essential variable dependence. -/
theorem dependsOn_iff [DecidableEq V] (f : (V → Bool) → Bool) (x : V) :
    dependsOn f x ↔
      ∃ a : V → Bool, f (Function.update a x false) ≠ f (Function.update a x true) := by
  rfl

/-- Extensionally equal Boolean functions have the same essential variables. -/
theorem dependsOn_congr [DecidableEq V] {f g : (V → Bool) → Bool} (h : ∀ a, f a = g a) (x : V) :
    dependsOn f x ↔ dependsOn g x := by
  simp only [dependsOn_iff, h]

/-- Two assignments that agree on all variables queried by `D` yield the same output at every
node of `D`. -/
theorem evalNode_congr (D : OBDD lt) {a b : V → Bool}
    (h : ∀ x, D.queriesVar x → a x = b x) :
    ∀ (v : Fin D.size), D.evalNode a v = D.evalNode b v := by
  intro v
  induction hval : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    cases hs : stepAt D.program.nodes v with
    | sink c =>
      rw [D.evalNode_sink a hs, D.evalNode_sink b hs]
    | branch x next =>
      have hx : a x = b x := h x ⟨v, next, hs⟩
      rw [D.evalNode_branch a hs, D.evalNode_branch b hs, hx]
      have hlt : (next (b x)).val < k := hval ▸ stepAt_branch_lt D.program.nodes v hs (b x)
      exact ih (next (b x)).val hlt (next (b x)) rfl

/-- Two assignments that agree on all variables queried by `D` give the same OBDD output. -/
theorem eval_congr (D : OBDD lt) {a b : V → Bool}
    (h : ∀ x, D.queriesVar x → a x = b x) :
    D.eval a = D.eval b :=
  D.evalNode_congr h D.program.start

/-- Any variable on which `D.eval` essentially depends must label some query node of `D`. -/
theorem queriesVar_of_dependsOn [DecidableEq V] (D : OBDD lt) {x : V}
    (hx : dependsOn D.eval x) : D.queriesVar x := by
  by_contra hnot
  obtain ⟨a, ha⟩ := hx
  apply ha
  refine D.eval_congr fun y hy => ?_
  have hne : y ≠ x := fun heq => hnot (heq ▸ hy)
  simp [Function.update, hne]

/-- Every node reachable from a node whose label is `≥ x` under a transitive relation `lt` agrees
on any two assignments matching on variables `≥ x`. -/
theorem evalNode_congr_of_ge [IsTrans V lt] (D : OBDD lt) {x : V} {a b : V → Bool}
    (hab : ∀ y, (y = x ∨ lt x y) → a y = b y) :
    ∀ (v : Fin D.size),
      (∀ z next, stepAt D.program.nodes v = .branch z next → z = x ∨ lt x z) →
      D.evalNode a v = D.evalNode b v := by
  intro v
  induction hval : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    intro hv
    cases hs : stepAt D.program.nodes v with
    | sink c =>
      rw [D.evalNode_sink a hs, D.evalNode_sink b hs]
    | branch z next =>
      have hz := hv z next hs
      rw [D.evalNode_branch a hs, D.evalNode_branch b hs, hab z hz]
      have hlt : (next (b z)).val < k := hval ▸ stepAt_branch_lt D.program.nodes v hs (b z)
      refine ih (next (b z)).val hlt (next (b z)) rfl fun w next' hw => ?_
      have hzw : lt z w := D.ordered v z next hs (b z) w next' hw
      rcases hz with rfl | hxz
      · exact Or.inr hzw
      · exact Or.inr (Trans.trans hxz hzw)

/-- Every evaluation path from node `v` terminates at a sink with label `D.evalNode a v`. -/
theorem exists_sink_of_evalNode (D : OBDD lt) (a : V → Bool) (v : Fin D.size) :
    ∃ u : Fin D.size, stepAt D.program.nodes u = .sink (D.evalNode a v) := by
  induction hval : v.val using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    cases hs : stepAt D.program.nodes v with
    | sink c => exact ⟨v, by rw [D.evalNode_sink a hs, hs]⟩
    | branch y next =>
      rw [D.evalNode_branch a hs]
      exact ih (next (a y)).val (hval ▸ stepAt_branch_lt D.program.nodes v hs (a y))
        (next (a y)) rfl

/-- A non-constant OBDD has at least 3 nodes (at least one query node and two distinct sinks). -/
theorem three_le_size_of_nonconst (D : OBDD lt) {a b : V → Bool}
    (hab : D.eval a ≠ D.eval b) : 3 ≤ D.size := by
  obtain ⟨u₁, hu₁⟩ := D.exists_sink_of_evalNode a D.program.start
  obtain ⟨u₂, hu₂⟩ := D.exists_sink_of_evalNode b D.program.start
  have hu12 : u₁ ≠ u₂ := fun h => hab (by
    rw [h] at hu₁
    exact BranchingProgram.Step.sink.inj (hu₁.symm.trans hu₂))
  have hbranch : ∃ u₃ : Fin D.size, ∃ y next, stepAt D.program.nodes u₃ = .branch y next := by
    by_contra hall
    push Not at hall
    cases hs : stepAt D.program.nodes D.program.start with
    | sink c =>
      exact hab (by rw [eval_eq_evalNode_start, D.evalNode_sink a hs,
        eval_eq_evalNode_start, D.evalNode_sink b hs])
    | branch y next => exact hall D.program.start y next hs
  obtain ⟨u₃, y, next, hu₃⟩ := hbranch
  have hu31 : u₃ ≠ u₁ := fun h => by rw [h, hu₁] at hu₃; cases hu₃
  have hu32 : u₃ ≠ u₂ := fun h => by rw [h, hu₂] at hu₃; cases hu₃
  have hcard : ({u₁, u₂, u₃} : Finset (Fin D.size)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hu32.symm
    · simp [hu12, hu31.symm]
  have hle : ({u₁, u₂, u₃} : Finset (Fin D.size)).card ≤ (Finset.univ : Finset (Fin D.size)).card :=
    Finset.card_le_univ _
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

/-- If `D.eval` essentially depends on every variable in a nonempty finset `S`, then `D` has at
least `S.card + 2` nodes. -/
theorem card_add_two_le_size_of_dependsOn [DecidableEq V] (D : OBDD lt) {S : Finset V}
    (hS : S.Nonempty) (hdep : ∀ x ∈ S, dependsOn D.eval x) : S.card + 2 ≤ D.size := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨a₀, ha₀⟩ := hdep x₀ hx₀
  obtain ⟨u₁, hu₁⟩ := D.exists_sink_of_evalNode (Function.update a₀ x₀ false) D.program.start
  obtain ⟨u₂, hu₂⟩ := D.exists_sink_of_evalNode (Function.update a₀ x₀ true) D.program.start
  have hu12 : u₁ ≠ u₂ := fun h => ha₀ (by
    rw [h] at hu₁
    exact BranchingProgram.Step.sink.inj (hu₁.symm.trans hu₂))
  have hbranch : ∀ x ∈ S, ∃ u : Fin D.size, ∃ next, stepAt D.program.nodes u = .branch x next :=
    fun x hx => D.queriesVar_of_dependsOn (hdep x hx)
  choose nodeOf hnodeOf using hbranch
  let B : Finset (Fin D.size) := S.attach.image fun x => nodeOf x.1 x.2
  have hBcard : B.card = S.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      dsimp only at heq
      obtain ⟨n₁, hn₁⟩ := hnodeOf x₁ hx₁
      obtain ⟨n₂, hn₂⟩ := hnodeOf x₂ hx₂
      rw [heq, hn₂] at hn₁
      exact Subtype.ext (BranchingProgram.Step.branch.inj hn₁).1.symm
  have hdisj : Disjoint B {u₁, u₂} := by
    rw [Finset.disjoint_left]
    intro u huB huS
    simp only [B, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at huB
    obtain ⟨x, hx, rfl⟩ := huB
    obtain ⟨n, hn⟩ := hnodeOf x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at huS
    rcases huS with h | h <;> simp_all
  have hle : (B ∪ {u₁, u₂}).card ≤ (Finset.univ : Finset (Fin D.size)).card :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hBcard,
    Finset.card_pair hu12, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

/-! ### Constant OBDDs -/

/-- The one-node constant OBDD returning `b`. -/
def const (lt : V → V → Prop) (b : Bool) : OBDD lt where
  program := BranchingProgram.const V Bool b
  ordered := fun v x next hv => by
    rcases v with ⟨k, hk⟩
    have hk0 : k = 0 := by simp [BranchingProgram.const] at hk; omega
    subst hk0
    have hstep : stepAt (BranchingProgram.const V Bool b).nodes ⟨0, hk⟩ = .sink b := rfl
    rw [hstep] at hv
    cases hv

/-- A constant OBDD evaluates to its Boolean constant on every assignment. -/
@[simp] theorem eval_const (lt : V → V → Prop) (b : Bool) (a : V → Bool) :
    (const lt b).eval a = b :=
  BranchingProgram.eval_const b a

/-- A constant OBDD has size `1`. -/
@[simp] theorem size_const (lt : V → V → Prop) (b : Bool) :
    (const lt b).size = 1 := by rfl

/-- A constant OBDD queries no variable. -/
theorem not_queriesVar_const (lt : V → V → Prop) (b : Bool) (x : V) :
    ¬ (const lt b).queriesVar x := by
  rintro ⟨⟨k, hk⟩, next, hv⟩
  have hk0 : k = 0 := by rw [size_const] at hk; omega
  subst hk0
  have hstep : stepAt (const lt b).program.nodes ⟨0, hk⟩ = .sink b := rfl
  rw [hstep] at hv
  cases hv

/-! ### Negation and variable-polarity flipping -/

/-- Negate the sink labels of a branching program node sequence. -/
private def negNodes :
    {n : ℕ} → BranchingProgram.Nodes V Bool n → BranchingProgram.Nodes V Bool n
  | _, .empty => .empty
  | _, .node P (.sink b) => .node (negNodes P) (.sink (!b))
  | _, .node P (.branch x next) => .node (negNodes P) (.branch x next)

private theorem stepAt_negNodes :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (v : Fin n),
      stepAt (negNodes P) v =
        match stepAt P v with
        | .sink b => .sink (!b)
        | .branch x next => .branch x next
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last => cases step <;> simp [negNodes, stepAt]
    | cast u =>
      have ih := stepAt_negNodes P u
      cases step with
      | sink b =>
        simp only [negNodes, stepAt_node_castSucc]
        rw [ih]
        cases stepAt P u <;> rfl
      | branch x next =>
        simp only [negNodes, stepAt_node_castSucc]
        rw [ih]
        cases stepAt P u <;> rfl

private theorem eval_negNodes (a : V → Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (v : Fin n),
      (negNodes P).eval a v = !(P.eval a v)
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [negNodes]
      | branch x next => simp [negNodes, eval_negNodes a P]
    | cast u =>
      cases step <;> simp [negNodes, eval_negNodes a P]

/-- Negate the Boolean function computed by an OBDD without changing its size or order. -/
def neg (D : OBDD lt) : OBDD lt where
  program := { nodes := negNodes D.program.nodes, start := D.program.start }
  ordered := fun v x next hv a y next' hw => by
    rw [stepAt_negNodes] at hv hw
    cases h1 : stepAt D.program.nodes v with
    | sink _ => rw [h1] at hv; cases hv
    | branch x₀ n₁ =>
      rw [h1] at hv
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hv
      cases h2 : stepAt D.program.nodes (n₁ a) with
      | sink _ => rw [h2] at hw; cases hw
      | branch y₀ n₂ =>
        rw [h2] at hw
        obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hw
        exact D.ordered v x₀ n₁ h1 a y₀ n₂ h2

/-- Negating an OBDD preserves its size. -/
@[simp] theorem size_neg (D : OBDD lt) : D.neg.size = D.size := by rfl

/-- Evaluating `D.neg` negates `D.eval`. -/
@[simp] theorem eval_neg (D : OBDD lt) (a : V → Bool) : D.neg.eval a = !(D.eval a) :=
  eval_negNodes a D.program.nodes D.program.start

/-- Negating an OBDD preserves its queried variables. -/
theorem queriesVar_neg_iff (D : OBDD lt) (x : V) : D.neg.queriesVar x ↔ D.queriesVar x := by
  constructor <;> rintro ⟨v, next, hv⟩
  · dsimp only [neg, size] at v next hv
    rw [stepAt_negNodes] at hv
    cases hs : stepAt D.program.nodes v with
    | sink _ => rw [hs] at hv; cases hv
    | branch y n =>
      rw [hs] at hv
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hv
      exact ⟨v, n, hs⟩
  · refine ⟨v, next, ?_⟩
    dsimp only [neg, size]
    rw [stepAt_negNodes, hv]

/-- Flip the `0`- and `1`-outgoing edges at every node querying a variable `x` with `flip x = true`.
-/
private def flipNodes (flip : V → Bool) :
    {n : ℕ} → BranchingProgram.Nodes V Bool n → BranchingProgram.Nodes V Bool n
  | _, .empty => .empty
  | _, .node P (.sink b) => .node (flipNodes flip P) (.sink b)
  | _, .node P (.branch x next) =>
    .node (flipNodes flip P)
      (.branch x fun b => next (if flip x then !b else b))

private theorem stepAt_flipNodes (flip : V → Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (v : Fin n),
      stepAt (flipNodes flip P) v =
        match stepAt P v with
        | .sink b => .sink b
        | .branch x next => .branch x fun b => next (if flip x then !b else b)
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [flipNodes, stepAt]
      | branch x next => simp [flipNodes, stepAt, Function.comp_def]
    | cast u =>
      have ih := stepAt_flipNodes flip P u
      cases step with
      | sink b =>
        simp only [flipNodes, stepAt_node_castSucc]
        rw [ih]
        cases stepAt P u <;> simp [stepMap, Function.comp_def]
      | branch x next =>
        simp only [flipNodes, stepAt_node_castSucc]
        rw [ih]
        cases stepAt P u <;> simp [stepMap, Function.comp_def]

private theorem eval_flipNodes (flip : V → Bool) (a : V → Bool) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (v : Fin n),
      (flipNodes flip P).eval a v = P.eval (fun x => if flip x then !(a x) else a x) v
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step with
      | sink b => simp [flipNodes]
      | branch x next => simp [flipNodes, eval_flipNodes flip a P]
    | cast u =>
      cases step <;> simp [flipNodes, eval_flipNodes flip a P]

/-- Flip literal polarities on the variables `x` with `flip x = true`, preserving OBDD size and
variable order. -/
def flipVars (flip : V → Bool) (D : OBDD lt) : OBDD lt where
  program := { nodes := flipNodes flip D.program.nodes, start := D.program.start }
  ordered := fun v x next hv a y next' hw => by
    rw [stepAt_flipNodes] at hv hw
    cases h1 : stepAt D.program.nodes v with
    | sink _ => rw [h1] at hv; cases hv
    | branch x₀ n₁ =>
      rw [h1] at hv
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hv
      cases h2 : stepAt D.program.nodes (n₁ (if flip x₀ then !a else a)) with
      | sink _ => rw [h2] at hw; cases hw
      | branch y₀ n₂ =>
        rw [h2] at hw
        obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hw
        exact D.ordered v x₀ n₁ h1 (if flip x₀ then !a else a) y₀ n₂ h2

/-- Flipping variable polarities preserves OBDD size. -/
@[simp] theorem size_flipVars (flip : V → Bool) (D : OBDD lt) : (D.flipVars flip).size = D.size :=
  by rfl

/-- Evaluating `D.flipVars flip` flips the input bits where `flip x = true`. -/
@[simp] theorem eval_flipVars (flip : V → Bool) (D : OBDD lt) (a : V → Bool) :
    (D.flipVars flip).eval a = D.eval (fun x => if flip x then !(a x) else a x) :=
  eval_flipNodes flip a D.program.nodes D.program.start

/-- Flipping variable polarities preserves queried variables. -/
theorem queriesVar_flipVars_iff (flip : V → Bool) (D : OBDD lt) (x : V) :
    (D.flipVars flip).queriesVar x ↔ D.queriesVar x := by
  constructor <;> rintro ⟨v, next, hv⟩
  · dsimp only [flipVars, size] at v next hv
    rw [stepAt_flipNodes] at hv
    cases hs : stepAt D.program.nodes v with
    | sink _ => rw [hs] at hv; cases hv
    | branch y n =>
      rw [hs] at hv
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hv
      exact ⟨v, n, hs⟩
  · refine ⟨v, fun b => next (if flip x then !b else b), ?_⟩
    dsimp only [flipVars, size]
    rw [stepAt_flipNodes, hv]

/-! ### Partial assignment restriction -/

/-- Resolve each node of `P` under a partial assignment `ρ : V → Option Bool`: whenever a node
queries `x` with `ρ x = some b`, redirect it to the already-resolved step of its `b`-successor. -/
private def restrictStepAt {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (ρ : V → Option Bool)
    (k : ℕ) (hk : k < n) : BranchingProgram.Step V Bool (Fin k) :=
  match hstep : stepAt P ⟨k, hk⟩ with
  | .sink b => .sink b
  | .branch x next =>
    match ρ x with
    | some b =>
      have hlt : (next b).val < k := stepAt_branch_lt P ⟨k, hk⟩ hstep b
      stepMap (Fin.castLE hlt.le) (restrictStepAt P ρ (next b).val (next b).isLt)
    | none =>
      .branch x fun b => ⟨(next b).val, stepAt_branch_lt P ⟨k, hk⟩ hstep b⟩
termination_by k

private theorem restrictStepAt_sink {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (ρ : V → Option Bool) {k : ℕ} (hk : k < n) {b : Bool} (hs : stepAt P ⟨k, hk⟩ = .sink b) :
    restrictStepAt P ρ k hk = .sink b := by
  conv_lhs => unfold restrictStepAt
  split <;> rename_i hstep
  · rw [hs] at hstep
    exact congrArg BranchingProgram.Step.sink (BranchingProgram.Step.sink.inj hstep).symm
  · rw [hs] at hstep; cases hstep

private theorem restrictStepAt_branch_some {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (ρ : V → Option Bool) {k : ℕ} (hk : k < n) {x : V} {next : Bool → Fin n}
    (hs : stepAt P ⟨k, hk⟩ = .branch x next) {b : Bool} (hρ : ρ x = some b) :
    restrictStepAt P ρ k hk =
      stepMap (Fin.castLE (stepAt_branch_lt P ⟨k, hk⟩ hs b).le)
        (restrictStepAt P ρ (next b).val (next b).isLt) := by
  conv_lhs => unfold restrictStepAt
  split <;> rename_i hstep
  · rw [hs] at hstep; cases hstep
  · rw [hs] at hstep
    obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hstep
    simp [hρ]

private theorem restrictStepAt_branch_none {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (ρ : V → Option Bool) {k : ℕ} (hk : k < n) {x : V} {next : Bool → Fin n}
    (hs : stepAt P ⟨k, hk⟩ = .branch x next) (hρ : ρ x = none) :
    restrictStepAt P ρ k hk =
      .branch x fun b => ⟨(next b).val, stepAt_branch_lt P ⟨k, hk⟩ hs b⟩ := by
  conv_lhs => unfold restrictStepAt
  split <;> rename_i hstep
  · rw [hs] at hstep; cases hstep
  · rw [hs] at hstep
    obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hstep
    simp [hρ]

private theorem restrictStepAt_var_ge [IsTrans V lt] (D : OBDD lt) (ρ : V → Option Bool) :
    ∀ (k : ℕ) (hk : k < D.size) (y : V) (next' : Bool → Fin k),
      restrictStepAt D.program.nodes ρ k hk = .branch y next' →
      ρ y = none ∧ D.queriesVar y ∧
      (∀ x next, stepAt D.program.nodes ⟨k, hk⟩ = .branch x next → y = x ∨ lt x y) ∧
      (∀ b, stepAt D.program.nodes ⟨k, hk⟩ ≠ .sink b) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk y next' hres
    cases hs : stepAt D.program.nodes ⟨k, hk⟩ with
    | sink c =>
      rw [restrictStepAt_sink _ _ hk hs] at hres
      cases hres
    | branch x next =>
      cases hρ : ρ x with
      | none =>
        rw [restrictStepAt_branch_none _ _ hk hs hρ] at hres
        obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hres
        refine ⟨hρ, ⟨⟨k, hk⟩, next, hs⟩, ?_, fun _ hc => by cases hc⟩
        intro x₀ n₀ h₀
        exact Or.inl (BranchingProgram.Step.branch.inj h₀).1
      | some b =>
        rw [restrictStepAt_branch_some _ _ hk hs hρ] at hres
        have hlt : (next b).val < k := stepAt_branch_lt D.program.nodes ⟨k, hk⟩ hs b
        cases hsub : restrictStepAt D.program.nodes ρ (next b).val (next b).isLt with
        | sink _ => rw [hsub, stepMap_sink] at hres; cases hres
        | branch y₀ n₀ =>
          rw [hsub, stepMap_branch] at hres
          obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hres
          obtain ⟨hρy, hqy, hge, hnsink⟩ := ih (next b).val hlt (next b).isLt y₀ n₀ hsub
          refine ⟨hρy, hqy, ?_, fun _ hc => by cases hc⟩
          intro x₀ n₀' h₀
          obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj h₀
          cases hs' : stepAt D.program.nodes (next b) with
          | sink c => exact absurd hs' (hnsink c)
          | branch z nz =>
            have hxz : lt x z := D.ordered ⟨k, hk⟩ x next hs b z nz hs'
            rcases hge z nz hs' with rfl | hzy
            · exact Or.inr hxz
            · exact Or.inr (Trans.trans hxz hzy)

private theorem restrictStepAt_ordered [IsTrans V lt] (D : OBDD lt) (ρ : V → Option Bool) :
    ∀ (k : ℕ) (hk : k < D.size) (x : V) (next : Bool → Fin k),
      restrictStepAt D.program.nodes ρ k hk = .branch x next →
      ∀ (a : Bool) (y : V) (next' : Bool → Fin (next a).val),
        restrictStepAt D.program.nodes ρ (next a).val ((next a).isLt.trans hk) = .branch y next' →
        lt x y := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk x next hres a y next' hres'
    cases hs : stepAt D.program.nodes ⟨k, hk⟩ with
    | sink c => rw [restrictStepAt_sink _ _ hk hs] at hres; cases hres
    | branch x₀ n₀ =>
      cases hρ : ρ x₀ with
      | none =>
        rw [restrictStepAt_branch_none _ _ hk hs hρ] at hres
        obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hres
        obtain ⟨_, _, hge, hnsink⟩ :=
          restrictStepAt_var_ge D ρ (n₀ a).val (n₀ a).isLt y next' hres'
        cases hs' : stepAt D.program.nodes (n₀ a) with
        | sink c => exact absurd hs' (hnsink c)
        | branch z nz =>
          have hxz : lt x₀ z := D.ordered ⟨k, hk⟩ x₀ n₀ hs a z nz hs'
          rcases hge z nz hs' with rfl | hzy
          · exact hxz
          · exact Trans.trans hxz hzy
      | some b =>
        rw [restrictStepAt_branch_some _ _ hk hs hρ] at hres
        have hlt : (n₀ b).val < k := stepAt_branch_lt D.program.nodes ⟨k, hk⟩ hs b
        cases hsub : restrictStepAt D.program.nodes ρ (n₀ b).val (n₀ b).isLt with
        | sink _ => rw [hsub, stepMap_sink] at hres; cases hres
        | branch x₁ n₁ =>
          rw [hsub, stepMap_branch] at hres
          obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hres
          exact ih (n₀ b).val hlt (n₀ b).isLt x₁ n₁ hsub a y next' hres'

private theorem eval_ofFn_restrictStepAt {n : ℕ} (P : BranchingProgram.Nodes V Bool n)
    (ρ : V → Option Bool) (a : V → Bool) :
    ∀ (k : ℕ) (hk : k < n),
      (BranchingProgram.Nodes.ofFn (restrictStepAt P ρ)).eval a ⟨k, hk⟩ =
        P.eval (fun v => (ρ v).getD (a v)) ⟨k, hk⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases hres : restrictStepAt P ρ k hk with
    | sink c =>
      rw [BranchingProgram.Nodes.eval_ofFn_sink a _ k hk hres]
      cases hs : stepAt P ⟨k, hk⟩ with
      | sink c₀ =>
        rw [restrictStepAt_sink _ _ hk hs] at hres
        obtain rfl := BranchingProgram.Step.sink.inj hres
        exact (eval_eq_of_stepAt_sink _ P ⟨k, hk⟩ hs).symm
      | branch x next =>
        cases hρ : ρ x with
        | none => rw [restrictStepAt_branch_none _ _ hk hs hρ] at hres; cases hres
        | some b =>
          rw [restrictStepAt_branch_some _ _ hk hs hρ] at hres
          have hlt : (next b).val < k := stepAt_branch_lt P ⟨k, hk⟩ hs b
          cases hsub : restrictStepAt P ρ (next b).val (next b).isLt with
          | branch _ _ => rw [hsub, stepMap_branch] at hres; cases hres
          | sink c₀ =>
            rw [hsub, stepMap_sink] at hres
            obtain rfl := BranchingProgram.Step.sink.inj hres
            rw [eval_eq_of_stepAt_branch _ P ⟨k, hk⟩ hs]
            simp only [hρ, Option.getD_some]
            have hih := ih (next b).val hlt (next b).isLt
            rw [BranchingProgram.Nodes.eval_ofFn_sink a _ _ _ hsub] at hih
            exact hih
    | branch x next =>
      rw [BranchingProgram.Nodes.eval_ofFn_branch a _ k hk hres]
      have hlt_next : (next (a x)).val < k := (next (a x)).isLt
      have hih_next := ih (next (a x)).val hlt_next (hlt_next.trans hk)
      rw [show (next (a x)).castLE hk.le = ⟨(next (a x)).val, hlt_next.trans hk⟩ from rfl, hih_next]
      cases hs : stepAt P ⟨k, hk⟩ with
      | sink _ => rw [restrictStepAt_sink _ _ hk hs] at hres; cases hres
      | branch x₀ n₀ =>
        cases hρ : ρ x₀ with
        | none =>
          rw [restrictStepAt_branch_none _ _ hk hs hρ] at hres
          obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hres
          rw [eval_eq_of_stepAt_branch _ P ⟨k, hk⟩ hs]
          simp [hρ]
        | some b =>
          rw [restrictStepAt_branch_some _ _ hk hs hρ] at hres
          have hlt : (n₀ b).val < k := stepAt_branch_lt P ⟨k, hk⟩ hs b
          cases hsub : restrictStepAt P ρ (n₀ b).val (n₀ b).isLt with
          | sink _ => rw [hsub, stepMap_sink] at hres; cases hres
          | branch x₁ n₁ =>
            rw [hsub, stepMap_branch] at hres
            obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hres
            rw [eval_eq_of_stepAt_branch _ P ⟨k, hk⟩ hs]
            simp only [hρ, Option.getD_some]
            have hih_sub := ih (n₀ b).val hlt (n₀ b).isLt
            rw [BranchingProgram.Nodes.eval_ofFn_branch a _ _ _ hsub] at hih_sub
            have hlt1 : (n₁ (a x₁)).val < k := (n₁ (a x₁)).isLt.trans hlt
            have hih1 := ih (n₁ (a x₁)).val hlt1 (hlt1.trans hk)
            rw [show (n₁ (a x₁)).castLE (n₀ b).isLt.le = ⟨(n₁ (a x₁)).val, hlt1.trans hk⟩
              from rfl, hih1] at hih_sub
            exact hih_sub

/-- Restrict an OBDD by a partial assignment `ρ : V → Option Bool`, preserving its variable order
and keeping its node count unchanged (hence non-increasing). -/
def restrict [IsTrans V lt] (ρ : V → Option Bool) (D : OBDD lt) : OBDD lt where
  program :=
    { nodes := BranchingProgram.Nodes.ofFn (restrictStepAt D.program.nodes ρ)
      start := D.program.start }
  ordered := fun v x next hv a y next' hw => by
    dsimp only at v next next' hv hw
    rw [stepAt_ofFn] at hv hw
    cases h1 : restrictStepAt D.program.nodes ρ v.val v.isLt with
    | sink _ => rw [h1, stepMap_sink] at hv; cases hv
    | branch x₀ n₀ =>
      rw [h1, stepMap_branch] at hv
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hv
      simp only [Function.comp_apply, Fin.val_castLE] at hw
      cases h2 : restrictStepAt D.program.nodes ρ (n₀ a).val ((n₀ a).isLt.trans v.isLt) with
      | sink _ => rw [h2, stepMap_sink] at hw; cases hw
      | branch y₀ n₁ =>
        rw [h2, stepMap_branch] at hw
        obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hw
        exact restrictStepAt_ordered D ρ v.val v.isLt x₀ n₀ h1 a y₀ n₁ h2

/-- Partial assignment restriction preserves the node count of an OBDD. -/
@[simp] theorem size_restrict [IsTrans V lt] (ρ : V → Option Bool) (D : OBDD lt) :
    (D.restrict ρ).size = D.size := by rfl

/-- Evaluating `D.restrict ρ` overrides `a` with `ρ`. -/
@[simp] theorem eval_restrict [IsTrans V lt] (ρ : V → Option Bool) (D : OBDD lt) (a : V → Bool) :
    (D.restrict ρ).eval a = D.eval (fun v => (ρ v).getD (a v)) :=
  eval_ofFn_restrictStepAt D.program.nodes ρ a D.program.start.val D.program.start.isLt

/-- Variables queried by `D.restrict ρ` were queried by `D` and left unassigned by `ρ`. -/
theorem queriesVar_restrict_imp [IsTrans V lt] (ρ : V → Option Bool) (D : OBDD lt) {x : V}
    (hx : (D.restrict ρ).queriesVar x) : D.queriesVar x ∧ ρ x = none := by
  obtain ⟨v, next, hv⟩ := hx
  dsimp only [restrict, size] at v next hv
  rw [stepAt_ofFn] at hv
  cases hres : restrictStepAt D.program.nodes ρ v.val v.isLt with
  | sink _ => rw [hres, stepMap_sink] at hv; cases hv
  | branch y n =>
    rw [hres, stepMap_branch] at hv
    obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hv
    obtain ⟨hρ, hq, _, _⟩ := restrictStepAt_var_ge D ρ v.val v.isLt y n hres
    exact ⟨hq, hρ⟩

/-- Single-variable restriction of an OBDD. -/
def restrictVar [DecidableEq V] [IsTrans V lt] (x : V) (b : Bool) (D : OBDD lt) : OBDD lt :=
  D.restrict (fun v => if v = x then some b else none)

/-- Single-variable restriction preserves OBDD size. -/
@[simp] theorem size_restrictVar [DecidableEq V] [IsTrans V lt] (x : V) (b : Bool) (D : OBDD lt) :
    (D.restrictVar x b).size = D.size := by rfl

/-- Evaluating `D.restrictVar x b` fixes variable `x` to `b`. -/
@[simp] theorem eval_restrictVar [DecidableEq V] [IsTrans V lt] (x : V) (b : Bool) (D : OBDD lt)
    (a : V → Bool) :
    (D.restrictVar x b).eval a = D.eval (Function.update a x b) := by
  rw [restrictVar, eval_restrict]
  congr 1
  funext v
  by_cases h : v = x <;> simp [Function.update, h]

/-- Variables queried by `D.restrictVar x b` were queried by `D` and differ from `x`. -/
theorem queriesVar_restrictVar_imp [DecidableEq V] [IsTrans V lt] (x : V) (b : Bool) (D : OBDD lt)
    {y : V} (hy : (D.restrictVar x b).queriesVar y) : D.queriesVar y ∧ y ≠ x := by
  obtain ⟨hq, hρ⟩ := D.queriesVar_restrict_imp (fun v => if v = x then some b else none) hy
  refine ⟨hq, ?_⟩
  rintro rfl
  simp at hρ

/-! ### Variable renaming -/

private theorem stepAt_rename (f : V → W) :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes V Bool n) (v : Fin n),
      stepAt (P.rename f) v = (stepAt P v).rename f
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last =>
      cases step <;> simp [BranchingProgram.Nodes.rename, BranchingProgram.Step.rename, stepAt]
    | cast u =>
      have ih := stepAt_rename f P u
      simp only [BranchingProgram.Nodes.rename, stepAt_node_castSucc, ih]
      cases stepAt P u <;> rfl

/-- Rename the variables of an OBDD along an order-preserving map `f : V → W`, preserving size. -/
def rename (f : V → W) (hf : ∀ x y, lt x y → ltW (f x) (f y)) (D : OBDD lt) : OBDD ltW where
  program := D.program.rename f
  ordered := fun v x next hv a y next' hw => by
    dsimp only [BranchingProgram.rename] at v next next' hv hw
    rw [stepAt_rename] at hv hw
    cases h1 : stepAt D.program.nodes v with
    | sink _ => rw [h1] at hv; cases hv
    | branch x₀ n₁ =>
      rw [h1] at hv
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hv
      cases h2 : stepAt D.program.nodes (n₁ a) with
      | sink _ => rw [h2] at hw; cases hw
      | branch y₀ n₂ =>
        rw [h2] at hw
        obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hw
        exact hf x₀ y₀ (D.ordered v x₀ n₁ h1 a y₀ n₂ h2)

/-- Renaming variables preserves OBDD size. -/
@[simp] theorem size_rename (f : V → W) (hf : ∀ x y, lt x y → ltW (f x) (f y)) (D : OBDD lt) :
    (D.rename f hf).size = D.size := by rfl

/-- Evaluating a renamed OBDD composes the assignment with `f`. -/
@[simp] theorem eval_rename (f : V → W) (hf : ∀ x y, lt x y → ltW (f x) (f y)) (D : OBDD lt)
    (a : W → Bool) :
    (D.rename f hf).eval a = D.eval (a ∘ f) :=
  BranchingProgram.eval_rename f D.program a

/-- Rename the variables of an OBDD along a map `f : V → W` that preserves order on all variables
actually queried by `D`. -/
def renameOnQueries (D : OBDD lt) (f : V → W)
    (hf : ∀ x y, D.queriesVar x → D.queriesVar y → lt x y → ltW (f x) (f y)) : OBDD ltW where
  program := D.program.rename f
  ordered := fun v x next hv a y next' hw => by
    dsimp only [BranchingProgram.rename] at v next next' hv hw
    rw [stepAt_rename] at hv hw
    cases h1 : stepAt D.program.nodes v with
    | sink _ => rw [h1] at hv; cases hv
    | branch x₀ n₁ =>
      rw [h1] at hv
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hv
      cases h2 : stepAt D.program.nodes (n₁ a) with
      | sink _ => rw [h2] at hw; cases hw
      | branch y₀ n₂ =>
        rw [h2] at hw
        obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hw
        exact hf x₀ y₀ ⟨v, n₁, h1⟩ ⟨n₁ a, n₂, h2⟩ (D.ordered v x₀ n₁ h1 a y₀ n₂ h2)

/-- Renaming on queried variables preserves OBDD size. -/
@[simp] theorem size_renameOnQueries (D : OBDD lt) (f : V → W)
    (hf : ∀ x y, D.queriesVar x → D.queriesVar y → lt x y → ltW (f x) (f y)) :
    (D.renameOnQueries f hf).size = D.size := by rfl

/-- Evaluating `D.renameOnQueries f hf` composes the assignment with `f`. -/
@[simp] theorem eval_renameOnQueries (D : OBDD lt) (f : V → W)
    (hf : ∀ x y, D.queriesVar x → D.queriesVar y → lt x y → ltW (f x) (f y)) (a : W → Bool) :
    (D.renameOnQueries f hf).eval a = D.eval (a ∘ f) :=
  BranchingProgram.eval_rename f D.program a

/-! ### Ordered graphs and compilation to OBDDs -/

/-- An ordered deterministic branching program presented as a ranked directed acyclic graph on a
node type `Node`, where every query-to-query edge strictly increases the variable with respect to
`lt`. -/
structure OrderedGraph {V : Type*} (lt : V → V → Prop) (Node : Type*) where
  /-- The start node. -/
  start : Node
  /-- The sink or query action at each node. -/
  node : Node → BranchingProgram.Step V Bool Node
  /-- A natural-number rank strictly decreasing along every edge. -/
  rank : Node → ℕ
  /-- Every outgoing edge strictly decreases `rank`. -/
  rank_lt : ∀ v x next b, node v = .branch x next → rank (next b) < rank v
  /-- Every edge between two query nodes strictly increases the queried variable under `lt`. -/
  ordered : ∀ v x next b y next',
    node v = .branch x next → node (next b) = .branch y next' → lt x y

namespace OrderedGraph

variable {V Node : Type*} {lt : V → V → Prop} [Fintype Node] (G : OrderedGraph lt Node)

@[instance_reducible]
private noncomputable def rankOrder : LinearOrder Node :=
  LinearOrder.lift' (fun v => toLex (G.rank v, Fintype.equivFin Node v)) fun _ _ h =>
    (Fintype.equivFin Node).injective (congrArg (fun p => (ofLex p).2) h)

private noncomputable def index : Node ≃ Fin (Fintype.card Node) :=
  let := G.rankOrder
  (monoEquivOfFin Node rfl).symm.toEquiv

private theorem index_lt_index {u v : Node} (h : G.rank u < G.rank v) : G.index u < G.index v := by
  let := G.rankOrder
  have huv : u < v := Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  exact (monoEquivOfFin Node rfl).symm.strictMono huv

private noncomputable def graphStepAt (k : ℕ) (hk : k < Fintype.card Node) :
    BranchingProgram.Step V Bool (Fin k) :=
  match h : G.node (G.index.symm ⟨k, hk⟩) with
  | .sink b => .sink b
  | .branch x next => .branch x fun a =>
    ⟨G.index (next a), by
      have hlt := G.index_lt_index (G.rank_lt _ x next a h)
      rw [Equiv.apply_symm_apply] at hlt
      exact hlt⟩

/-- Compile a finite `OrderedGraph` into an `OBDD` with one node per vertex of the graph. -/
noncomputable def toOBDD : OBDD lt where
  program :=
    { nodes := BranchingProgram.Nodes.ofFn G.graphStepAt
      start := G.index G.start }
  ordered := fun v x next hv a y next' hw => by
    rw [stepAt_ofFn] at hv hw
    unfold graphStepAt at hv hw
    split at hv
    · simp at hv
    · rename_i x₀ n₁ h1
      simp only [stepMap_branch, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      split at hw
      · simp at hw
      · rename_i y₀ n₂ h2
        simp only [stepMap_branch, BranchingProgram.Step.branch.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        simp only [Function.comp_apply, Fin.val_castLE] at h2
        have heq : G.index.symm ⟨(G.index (n₁ a)).val, (G.index (n₁ a)).isLt⟩ = n₁ a := by
          rw [Fin.eta, Equiv.symm_apply_apply]
        rw [heq] at h2
        exact G.ordered _ x₀ n₁ a y₀ n₂ h1 h2

/-- The compiled OBDD of an `OrderedGraph` has `Fintype.card Node` nodes. -/
@[simp] theorem size_toOBDD : G.toOBDD.size = Fintype.card Node := by rfl

/-- Evaluation of `G.toOBDD` from an arbitrary graph vertex `v`. -/
noncomputable def evalNode (a : V → Bool) (v : Node) : Bool :=
  G.toOBDD.evalNode a (G.index v)

/-- `G.toOBDD.eval` equals `G.evalNode` at `G.start`. -/
theorem eval_toOBDD (a : V → Bool) : G.toOBDD.eval a = G.evalNode a G.start := by rfl

/-- Evaluating `G` at a sink vertex returns its Boolean label. -/
theorem evalNode_sink (a : V → Bool) {v : Node} {b : Bool} (hv : G.node v = .sink b) :
    G.evalNode a v = b := by
  have hk : G.node (G.index.symm ⟨G.index v, (G.index v).isLt⟩) = .sink b := by
    rw [Fin.eta, Equiv.symm_apply_apply, hv]
  have hstep : G.graphStepAt (G.index v) (G.index v).isLt = .sink b := by
    unfold graphStepAt
    split <;> rename_i heq <;> rw [hk] at heq <;> cases heq
    rfl
  exact BranchingProgram.Nodes.eval_ofFn_sink a G.graphStepAt _ _ hstep

/-- Evaluating `G` at a branch vertex steps along `a x`. -/
theorem evalNode_branch (a : V → Bool) {v : Node} {x : V} {next : Bool → Node}
    (hv : G.node v = .branch x next) :
    G.evalNode a v = G.evalNode a (next (a x)) := by
  have hk : G.node (G.index.symm ⟨G.index v, (G.index v).isLt⟩) = .branch x next := by
    rw [Fin.eta, Equiv.symm_apply_apply, hv]
  have hstep : ∃ hlt : ∀ b, (G.index (next b) : ℕ) < G.index v,
      G.graphStepAt (G.index v) (G.index v).isLt =
        .branch x fun b => ⟨G.index (next b), hlt b⟩ := by
    unfold graphStepAt
    split <;> rename_i heq <;> rw [hk] at heq <;> cases heq
    exact ⟨fun b => G.index_lt_index (G.rank_lt v x next b hv), rfl⟩
  obtain ⟨_, hstep⟩ := hstep
  exact BranchingProgram.Nodes.eval_ofFn_branch a G.graphStepAt _ _ hstep

/-- The variables queried by `G.toOBDD` are precisely the branch labels of vertices in `G`. -/
theorem queriesVar_toOBDD_iff (x : V) :
    G.toOBDD.queriesVar x ↔ ∃ (v : Node) (next : Bool → Node), G.node v = .branch x next := by
  constructor
  · rintro ⟨u, next, hu⟩
    dsimp only [toOBDD, size] at u next hu
    rw [stepAt_ofFn] at hu
    unfold graphStepAt at hu
    split at hu
    · simp at hu
    · rename_i x₀ n₀ h0
      simp only [stepMap_branch, BranchingProgram.Step.branch.injEq] at hu
      exact ⟨G.index.symm u, n₀, hu.1 ▸ h0⟩
  · rintro ⟨v, next, hv⟩
    refine ⟨G.index v, fun b => G.index (next b), ?_⟩
    dsimp only [toOBDD, size]
    rw [stepAt_ofFn]
    unfold graphStepAt
    have hk : G.node (G.index.symm (G.index v)) = .branch x next := by
      rw [Equiv.symm_apply_apply, hv]
    split <;> rename_i heq
    · rw [hk] at heq; cases heq
    · rw [hk] at heq
      obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj heq
      rfl

end OrderedGraph

/-! ### Binary synthesis (Apply) and existential quantification -/

/-- The product ordered graph for Bryant's Apply operation combining two OBDDs with the same strict
linear order `hlin`. -/
def applyGraph (hlin : LinearOrder V) (op : Bool → Bool → Bool)
    (D₁ D₂ : OBDD (fun x y : V => @LT.lt V hlin.toLT x y)) :
    OrderedGraph (fun x y : V => @LT.lt V hlin.toLT x y) (Fin D₁.size × Fin D₂.size) :=
  let := hlin
  { start := (D₁.program.start, D₂.program.start)
    node := fun p =>
      match stepAt D₁.program.nodes p.1, stepAt D₂.program.nodes p.2 with
      | .sink b₁, .sink b₂ => .sink (op b₁ b₂)
      | .sink _, .branch y n₂ => .branch y fun a => (p.1, n₂ a)
      | .branch x n₁, .sink _ => .branch x fun a => (n₁ a, p.2)
      | .branch x n₁, .branch y n₂ =>
        if x < y then .branch x fun a => (n₁ a, p.2)
        else if y < x then .branch y fun a => (p.1, n₂ a)
        else .branch x fun a => (n₁ a, n₂ a)
    rank := fun p => p.1.val + p.2.val
    rank_lt := fun p z next a hp => by
      cases h1 : stepAt D₁.program.nodes p.1 <;> cases h2 : stepAt D₂.program.nodes p.2 <;>
        simp only [h1, h2] at hp
      · cases hp
      · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
        exact Nat.add_lt_add_left (stepAt_branch_lt D₂.program.nodes p.2 h2 a) p.1.val
      · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
        exact Nat.add_lt_add_right (stepAt_branch_lt D₁.program.nodes p.1 h1 a) p.2.val
      · rename_i x n₁ y n₂
        split_ifs at hp with hxy hyx
        · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
          exact Nat.add_lt_add_right (stepAt_branch_lt D₁.program.nodes p.1 h1 a) p.2.val
        · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
          exact Nat.add_lt_add_left (stepAt_branch_lt D₂.program.nodes p.2 h2 a) p.1.val
        · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
          exact Nat.add_lt_add (stepAt_branch_lt D₁.program.nodes p.1 h1 a)
            (stepAt_branch_lt D₂.program.nodes p.2 h2 a)
    ordered := fun p z next a w next' hp hq => by
      have step_lt : ∀ (u : Fin D₁.size) (v : Fin D₂.size) (c : V),
          (∀ x n₁, stepAt D₁.program.nodes u = .branch x n₁ → c < x) →
          (∀ y n₂, stepAt D₂.program.nodes v = .branch y n₂ → c < y) →
          ∀ w' nw',
            (match stepAt D₁.program.nodes u, stepAt D₂.program.nodes v with
            | .sink b₁, .sink b₂ => BranchingProgram.Step.sink (op b₁ b₂)
            | .sink _, .branch y n₂ => .branch y fun a => (u, n₂ a)
            | .branch x n₁, .sink _ => .branch x fun a => (n₁ a, v)
            | .branch x n₁, .branch y n₂ =>
              if x < y then .branch x fun a => (n₁ a, v)
              else if y < x then .branch y fun a => (u, n₂ a)
              else .branch x fun a => (n₁ a, n₂ a)) = .branch w' nw' → c < w' := by
        intro u v c h1lt h2lt w' nw' hmatch
        cases hu : stepAt D₁.program.nodes u <;> cases hv : stepAt D₂.program.nodes v <;>
          simp only [hu, hv] at hmatch
        · cases hmatch
        · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hmatch
          exact h2lt _ _ hv
        · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hmatch
          exact h1lt _ _ hu
        · split_ifs at hmatch with hxy hyx
          · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hmatch
            exact h1lt _ _ hu
          · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hmatch
            exact h2lt _ _ hv
          · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hmatch
            exact h1lt _ _ hu
      cases h1 : stepAt D₁.program.nodes p.1 <;> cases h2 : stepAt D₂.program.nodes p.2 <;>
        simp only [h1, h2] at hp
      · cases hp
      · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
        exact step_lt p.1 _ _
          (fun _ _ hc => by rw [h1] at hc; cases hc)
          (fun y' n₂' hy' => D₂.ordered p.2 _ _ h2 a y' n₂' hy') w next' hq
      · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
        exact step_lt _ p.2 _
          (fun x' n₁' hx' => D₁.ordered p.1 _ _ h1 a x' n₁' hx')
          (fun _ _ hc => by rw [h2] at hc; cases hc) w next' hq
      · rename_i x n₁ y n₂
        split_ifs at hp with hxy hyx
        · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
          exact step_lt (n₁ a) p.2 x
            (fun x' n₁' hx' => D₁.ordered p.1 x n₁ h1 a x' n₁' hx')
            (fun y' n₂' hy' => by
              rw [h2] at hy'
              obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hy'
              exact hxy) w next' hq
        · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
          exact step_lt p.1 (n₂ a) y
            (fun x' n₁' hx' => by
              rw [h1] at hx'
              obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hx'
              exact hyx)
            (fun y' n₂' hy' => D₂.ordered p.2 y n₂ h2 a y' n₂' hy') w next' hq
        · obtain ⟨rfl, rfl⟩ := BranchingProgram.Step.branch.inj hp
          have hxyeq : x = y := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy)
          exact step_lt (n₁ a) (n₂ a) x
            (fun x' n₁' hx' => D₁.ordered p.1 x n₁ h1 a x' n₁' hx')
            (fun y' n₂' hy' => hxyeq ▸ D₂.ordered p.2 y n₂ h2 a y' n₂' hy') w next' hq }

/-- Binary synthesis (`Apply`) of two OBDDs with the same strict linear order: computes
`fun a ↦ op (D₁.eval a) (D₂.eval a)` with size `D₁.size * D₂.size`. -/
noncomputable def apply (hlin : LinearOrder V) (op : Bool → Bool → Bool)
    (D₁ D₂ : OBDD (fun x y : V => @LT.lt V hlin.toLT x y)) :
    OBDD (fun x y : V => @LT.lt V hlin.toLT x y) :=
  (applyGraph hlin op D₁ D₂).toOBDD

/-- The size of `apply hlin op D₁ D₂` is `D₁.size * D₂.size`. -/
@[simp] theorem size_apply (hlin : LinearOrder V) (op : Bool → Bool → Bool)
    (D₁ D₂ : OBDD (fun x y : V => @LT.lt V hlin.toLT x y)) :
    (apply hlin op D₁ D₂).size = D₁.size * D₂.size := by
  simp [apply, OrderedGraph.size_toOBDD]

private theorem evalNode_applyGraph (hlin : LinearOrder V) (op : Bool → Bool → Bool)
    (D₁ D₂ : OBDD (fun x y : V => @LT.lt V hlin.toLT x y)) (a : V → Bool) :
    ∀ (r : ℕ) (p : Fin D₁.size × Fin D₂.size), p.1.val + p.2.val = r →
      (applyGraph hlin op D₁ D₂).evalNode a p = op (D₁.evalNode a p.1) (D₂.evalNode a p.2) := by
  let := hlin
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro p hr
    cases h1 : stepAt D₁.program.nodes p.1 with
    | sink b₁ =>
      cases h2 : stepAt D₂.program.nodes p.2 with
      | sink b₂ =>
        have hnode : (applyGraph hlin op D₁ D₂).node p = .sink (op b₁ b₂) := by
          simp [applyGraph, h1, h2]
        rw [(applyGraph hlin op D₁ D₂).evalNode_sink a hnode,
          D₁.evalNode_sink a h1, D₂.evalNode_sink a h2]
      | branch y n₂ =>
        have hnode : (applyGraph hlin op D₁ D₂).node p = .branch y fun b => (p.1, n₂ b) := by
          simp [applyGraph, h1, h2]
        rw [(applyGraph hlin op D₁ D₂).evalNode_branch a hnode,
          D₂.evalNode_branch a h2]
        have hlt : p.1.val + (n₂ (a y)).val < r :=
          hr ▸ Nat.add_lt_add_left (stepAt_branch_lt D₂.program.nodes p.2 h2 (a y)) p.1.val
        exact ih _ hlt (p.1, n₂ (a y)) rfl
    | branch x n₁ =>
      cases h2 : stepAt D₂.program.nodes p.2 with
      | sink b₂ =>
        have hnode : (applyGraph hlin op D₁ D₂).node p = .branch x fun b => (n₁ b, p.2) := by
          simp [applyGraph, h1, h2]
        rw [(applyGraph hlin op D₁ D₂).evalNode_branch a hnode,
          D₁.evalNode_branch a h1]
        have hlt : (n₁ (a x)).val + p.2.val < r :=
          hr ▸ Nat.add_lt_add_right (stepAt_branch_lt D₁.program.nodes p.1 h1 (a x)) p.2.val
        exact ih _ hlt (n₁ (a x), p.2) rfl
      | branch y n₂ =>
        by_cases hxy : x < y
        · have hnode : (applyGraph hlin op D₁ D₂).node p = .branch x fun b => (n₁ b, p.2) := by
            simp [applyGraph, h1, h2, hxy]
          rw [(applyGraph hlin op D₁ D₂).evalNode_branch a hnode,
            D₁.evalNode_branch a h1]
          have hlt : (n₁ (a x)).val + p.2.val < r :=
            hr ▸ Nat.add_lt_add_right (stepAt_branch_lt D₁.program.nodes p.1 h1 (a x)) p.2.val
          exact ih _ hlt (n₁ (a x), p.2) rfl
        · by_cases hyx : y < x
          · have hnode : (applyGraph hlin op D₁ D₂).node p =
                .branch y fun b => (p.1, n₂ b) := by
              simp [applyGraph, h1, h2, hxy, hyx]
            rw [(applyGraph hlin op D₁ D₂).evalNode_branch a hnode,
              D₂.evalNode_branch a h2]
            have hlt : p.1.val + (n₂ (a y)).val < r :=
              hr ▸ Nat.add_lt_add_left (stepAt_branch_lt D₂.program.nodes p.2 h2 (a y)) p.1.val
            exact ih _ hlt (p.1, n₂ (a y)) rfl
          · have hxeq : x = y := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy)
            have hnode : (applyGraph hlin op D₁ D₂).node p =
                .branch x fun b => (n₁ b, n₂ b) := by
              simp [applyGraph, h1, h2, hxy, hyx]
            rw [(applyGraph hlin op D₁ D₂).evalNode_branch a hnode,
              D₁.evalNode_branch a h1, D₂.evalNode_branch a h2, ← hxeq]
            have hlt : (n₁ (a x)).val + (n₂ (a x)).val < r :=
              hr ▸ Nat.add_lt_add (stepAt_branch_lt D₁.program.nodes p.1 h1 (a x))
                (stepAt_branch_lt D₂.program.nodes p.2 h2 (a x))
            exact ih _ hlt (n₁ (a x), n₂ (a x)) rfl

/-- Evaluating `apply hlin op D₁ D₂` applies `op` pointwise to `D₁.eval` and `D₂.eval`. -/
@[simp] theorem eval_apply (hlin : LinearOrder V) (op : Bool → Bool → Bool)
    (D₁ D₂ : OBDD (fun x y : V => @LT.lt V hlin.toLT x y)) (a : V → Bool) :
    (apply hlin op D₁ D₂).eval a = op (D₁.eval a) (D₂.eval a) :=
  evalNode_applyGraph hlin op D₁ D₂ a _ (D₁.program.start, D₂.program.start) rfl

/-- Variables queried by `apply hlin op D₁ D₂` are queried by at least one of `D₁` or `D₂`. -/
theorem queriesVar_apply_imp (hlin : LinearOrder V) (op : Bool → Bool → Bool)
    (D₁ D₂ : OBDD (fun x y : V => @LT.lt V hlin.toLT x y)) {z : V}
    (hz : (apply hlin op D₁ D₂).queriesVar z) : D₁.queriesVar z ∨ D₂.queriesVar z := by
  let := hlin
  rw [apply, OrderedGraph.queriesVar_toOBDD_iff] at hz
  obtain ⟨p, next, hp⟩ := hz
  dsimp only [applyGraph] at hp
  cases h1 : stepAt D₁.program.nodes p.1 <;> cases h2 : stepAt D₂.program.nodes p.2 <;>
    simp only [h1, h2] at hp
  · cases hp
  · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hp
    exact Or.inr ⟨p.2, _, h2⟩
  · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hp
    exact Or.inl ⟨p.1, _, h1⟩
  · split_ifs at hp
    · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hp
      exact Or.inl ⟨p.1, _, h1⟩
    · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hp
      exact Or.inr ⟨p.2, _, h2⟩
    · obtain ⟨rfl, _⟩ := BranchingProgram.Step.branch.inj hp
      exact Or.inl ⟨p.1, _, h1⟩

/-- Existential quantification `∃ x, D` computed by disjoining the `0`- and `1`-restrictions of `D`
at `x`. -/
noncomputable def existsVar (hlin : LinearOrder V) (x : V)
    (D : OBDD (fun u v : V => @LT.lt V hlin.toLT u v)) :
    OBDD (fun u v : V => @LT.lt V hlin.toLT u v) :=
  let := hlin
  apply hlin (· || ·) (D.restrictVar x false) (D.restrictVar x true)

/-- The size of `existsVar hlin x D` is `D.size * D.size`. -/
@[simp] theorem size_existsVar (hlin : LinearOrder V) (x : V)
    (D : OBDD (fun u v : V => @LT.lt V hlin.toLT u v)) :
    (existsVar hlin x D).size = D.size * D.size := by
  let := hlin
  simp [existsVar]

/-- Evaluating `existsVar hlin x D` disjoins the two single-variable restrictions at `x`. -/
theorem eval_existsVar (hlin : LinearOrder V) (x : V)
    (D : OBDD (fun u v : V => @LT.lt V hlin.toLT u v)) (a : V → Bool) :
    let := hlin
    (existsVar hlin x D).eval a =
      (D.eval (Function.update a x false) || D.eval (Function.update a x true)) := by
  let := hlin
  simp [existsVar]

/-- `existsVar hlin x D` evaluates to `true` on `a` iff `D` holds for some value of `x`. -/
theorem eval_existsVar_eq_true_iff (hlin : LinearOrder V) (x : V)
    (D : OBDD (fun u v : V => @LT.lt V hlin.toLT u v)) (a : V → Bool) :
    let := hlin
    (existsVar hlin x D).eval a = true ↔ ∃ b : Bool, D.eval (Function.update a x b) = true := by
  let := hlin
  rw [eval_existsVar, Bool.or_eq_true]
  exact ⟨fun h => h.elim (fun h0 => ⟨false, h0⟩) (fun h1 => ⟨true, h1⟩),
    fun ⟨b, hb⟩ => by cases b <;> [exact Or.inl hb; exact Or.inr hb]⟩

/-- Variables queried by `existsVar hlin x D` were queried by `D` and differ from `x`. -/
theorem queriesVar_existsVar_imp (hlin : LinearOrder V) (x : V)
    (D : OBDD (fun u v : V => @LT.lt V hlin.toLT u v)) {y : V}
    (hy : (existsVar hlin x D).queriesVar y) : D.queriesVar y ∧ y ≠ x := by
  let := hlin
  rcases queriesVar_apply_imp hlin (· || ·) _ _ hy with h0 | h1
  · exact D.queriesVar_restrictVar_imp x false h0
  · exact D.queriesVar_restrictVar_imp x true h1

/-! ### Layered (complete) OBDDs from `ReadOnceProgram` and product width -/

section Layered

variable {N : ℕ} {S₁ S₂ S : Type*}

/-- The strict linear order on `V` induced by a variable ordering bijection `order : Fin N ≃ V`. -/
@[expose] def orderLT (order : Fin N ≃ V) (x y : V) : Prop :=
  order.symm x < order.symm y

/-- Characterization of `orderLT order`. -/
theorem orderLT_iff (order : Fin N ≃ V) (x y : V) :
    orderLT order x y ↔ order.symm x < order.symm y := by
  rfl

/-- `orderLT order` is irreflexive. -/
theorem orderLT_irrefl (order : Fin N ≃ V) (x : V) : ¬ orderLT order x x :=
  lt_irrefl _

/-- `orderLT order` is transitive. -/
theorem orderLT_trans (order : Fin N ≃ V) {x y z : V}
    (h1 : orderLT order x y) (h2 : orderLT order y z) : orderLT order x z :=
  lt_trans h1 h2

/-- The `LinearOrder` on `V` induced by `order : Fin N ≃ V`. -/
@[expose, instance_reducible]
def linearOrderOfEquiv (order : Fin N ≃ V) : LinearOrder V :=
  LinearOrder.lift' order.symm order.symm.injective

/-- `<` in `linearOrderOfEquiv order` coincides with `orderLT order`. -/
theorem linearOrderOfEquiv_lt_iff (order : Fin N ≃ V) (x y : V) :
    @LT.lt V (linearOrderOfEquiv order).toLT x y ↔ orderLT order x y := by
  rfl

end Layered

end OBDD

end CslibFrontier.BranchingPrograms
