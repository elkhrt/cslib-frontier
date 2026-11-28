module

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find

/-!
# Regular Resolution, DAG Derivations, Height, Pruning, and Deduplication

This module formalizes directed acyclic graph (DAG) resolution derivations and refutations over
propositional CNF formulas `Cslib.Logic.PL.{Literal, Clause, CNF}`, together with directed paths,
derivation height, regularity, soundness, reachability pruning, potential-based regularity
certification, and clause deduplication.

A resolution DAG is represented as an indexed list of `ResStep V` entries pairing a clause with its
justification (`ResJust.init` or `ResJust.resolve left right pivot`). A resolution derivation
further requires all derived clauses to be distinct as literal sets, and a refutation ends in the
empty clause. A derivation is *regular* when no variable is resolved on more than once along any
directed path in its DAG.

## Main definitions

* `CslibFrontier.Logics.Propositional.Resolution.Clause.IsTautology`: tautological clauses.
* `CslibFrontier.Logics.Propositional.Resolution.Clause.SetEq`: extensional literal-set equality.
* `CslibFrontier.Logics.Propositional.Resolution.IsResolvent`,
  `CslibFrontier.Logics.Propositional.Resolution.resolveClause`: propositional resolution rule and
  computable duplicate-free resolvent.
* `CslibFrontier.Logics.Propositional.Resolution.ResJust`,
  `CslibFrontier.Logics.Propositional.Resolution.ResStep`,
  `CslibFrontier.Logics.Propositional.Resolution.StepValid`: steps and local validity of a
  resolution DAG.
* `CslibFrontier.Logics.Propositional.Resolution.IsResDAG`,
  `CslibFrontier.Logics.Propositional.Resolution.IsResDerivation`,
  `CslibFrontier.Logics.Propositional.Resolution.IsResRefutation`: resolution DAGs, distinct-clause
  derivations, and refutations.
* `CslibFrontier.Logics.Propositional.Resolution.StepEdge`,
  `CslibFrontier.Logics.Propositional.Resolution.StepPath`,
  `CslibFrontier.Logics.Propositional.Resolution.StepReach`,
  `CslibFrontier.Logics.Propositional.Resolution.StepReachPlus`: directed edges, paths, and
  reachability in a resolution DAG.
* `CslibFrontier.Logics.Propositional.Resolution.nodeHeight`,
  `CslibFrontier.Logics.Propositional.Resolution.derivationHeight`: longest directed path length.
* `CslibFrontier.Logics.Propositional.Resolution.IsRegular`,
  `CslibFrontier.Logics.Propositional.Resolution.IsRegularResRefutation`: regular resolution
  derivations and refutations.

## Main results

* `CslibFrontier.Logics.Propositional.Resolution.IsResRefutation.not_satisfiable`: soundness of
  resolution refutations.
* `CslibFrontier.Logics.Propositional.Resolution.IsResDAG.derivationHeight_le_card_of_regular`: a
  regular resolution derivation has height at most the number of distinct resolved variables.
* `CslibFrontier.Logics.Propositional.Resolution.IsResRefutation.prune`: pruning a refutation to
  nodes reaching the empty clause preserves size, height, and regularity.
* `CslibFrontier.Logics.Propositional.Resolution.isRegular_of_potential`: potential-function
  criterion for regularity.
* `CslibFrontier.Logics.Propositional.Resolution.IsResDAG.dedup_refutation`: deduplicating a
  resolution DAG into a distinct-clause refutation while tracking clause sets and edges.
-/

public section

namespace CslibFrontier.Logics.Propositional.Resolution

open Cslib.Logic.PL

section Clauses

variable {V : Type*}

/-- A clause is falsified under `σ` iff every literal in the clause is falsified. -/
theorem Clause.eval_eq_false_iff (σ : V → Bool) (c : Clause V) :
    c.eval σ = false ↔ ∀ l ∈ c, σ l.1 ≠ l.2 := by
  rw [Bool.eq_false_iff, Ne, Clause.eval_eq_true_iff]
  push Not
  rfl

/-- A clause is **tautological** if it contains a complementary pair of literals `x` and `¬x`. -/
@[expose] def Clause.IsTautology (c : Clause V) : Prop :=
  ∃ x : V, (x, true) ∈ c ∧ (x, false) ∈ c

/-- The variables occurring in a clause. -/
@[expose] def Clause.vars (c : Clause V) : List V :=
  c.map Prod.fst

/-- Membership in `Clause.vars`. -/
theorem Clause.mem_vars {c : Clause V} {x : V} :
    x ∈ Clause.vars c ↔ ∃ b : Bool, (x, b) ∈ c := by
  simp only [Clause.vars, List.mem_map, Prod.exists]
  exact ⟨fun ⟨_, b, hb, h⟩ => ⟨b, h ▸ hb⟩, fun ⟨b, hb⟩ => ⟨x, b, hb, rfl⟩⟩

/-- Two clauses represent the same set of literals. -/
@[expose] def Clause.SetEq (c₁ c₂ : Clause V) : Prop :=
  ∀ l : Literal V, l ∈ c₁ ↔ l ∈ c₂

theorem Clause.SetEq.refl (c : Clause V) : Clause.SetEq c c := fun _ => Iff.rfl

theorem Clause.SetEq.symm {c₁ c₂ : Clause V} (h : Clause.SetEq c₁ c₂) : Clause.SetEq c₂ c₁ :=
  fun l => (h l).symm

theorem Clause.SetEq.trans {c₁ c₂ c₃ : Clause V} (h₁ : Clause.SetEq c₁ c₂)
    (h₂ : Clause.SetEq c₂ c₃) : Clause.SetEq c₁ c₃ :=
  fun l => (h₁ l).trans (h₂ l)

/-- Equal literal sets evaluate identically under every assignment. -/
theorem Clause.SetEq.eval_eq {c₁ c₂ : Clause V} (h : Clause.SetEq c₁ c₂) (σ : V → Bool) :
    c₁.eval σ = c₂.eval σ := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_left fun _ => h l

/-- A tautological clause evaluates to `true` under every assignment. -/
theorem Clause.IsTautology.eval_eq_true {c : Clause V} (h : Clause.IsTautology c) (σ : V → Bool) :
    c.eval σ = true := by
  obtain ⟨x, ht, hf⟩ := h
  rw [Clause.eval_eq_true_iff]
  cases hx : σ x
  · exact ⟨(x, false), hf, hx⟩
  · exact ⟨(x, true), ht, hx⟩

/-- **The resolution rule**: `r` is the resolvent of `c₁` (containing `x`, not `¬x`) and `c₂`
(containing `¬x`, not `x`) on variable `x`, where `x` does not occur in the remaining literals of
either premise. -/
@[expose] def IsResolvent (c₁ c₂ r : Clause V) (x : V) : Prop :=
  (x, true) ∈ c₁ ∧ (x, false) ∉ c₁ ∧
  (x, false) ∈ c₂ ∧ (x, true) ∉ c₂ ∧
  ∀ l : Literal V, l ∈ r ↔ (l ∈ c₁ ∧ l ≠ (x, true)) ∨ (l ∈ c₂ ∧ l ≠ (x, false))

/-- The resolved variable does not occur in the resolvent. -/
theorem IsResolvent.not_mem_vars {c₁ c₂ r : Clause V} {x : V} (h : IsResolvent c₁ c₂ r x) :
    x ∉ Clause.vars r := by
  rw [Clause.mem_vars]
  rintro ⟨b, hb⟩
  rcases (h.2.2.2.2 _).1 hb with ⟨h1, hne⟩ | ⟨h2, hne⟩
  · cases b
    · exact h.2.1 h1
    · exact hne rfl
  · cases b
    · exact hne rfl
    · exact h.2.2.2.1 h2

/-- Resolution is sound: any assignment satisfying both premises satisfies the resolvent. -/
theorem IsResolvent.eval_eq_true {c₁ c₂ r : Clause V} {x : V} (h : IsResolvent c₁ c₂ r x)
    {σ : V → Bool} (h₁ : c₁.eval σ = true) (h₂ : c₂.eval σ = true) : r.eval σ = true := by
  rw [Clause.eval_eq_true_iff] at h₁ h₂ ⊢
  cases hx : σ x
  · obtain ⟨l, hl, hσ⟩ := h₁
    refine ⟨l, (h.2.2.2.2 l).2 (Or.inl ⟨hl, ?_⟩), hσ⟩
    intro heq
    rw [heq] at hσ
    exact Bool.noConfusion (hx.symm.trans hσ)
  · obtain ⟨l, hl, hσ⟩ := h₂
    refine ⟨l, (h.2.2.2.2 l).2 (Or.inr ⟨hl, ?_⟩), hσ⟩
    intro heq
    rw [heq] at hσ
    exact Bool.noConfusion (hx.symm.trans hσ)

/-- Under `IsResolvent`, a tautological left premise yields a tautological resolvent. -/
theorem IsResolvent.isTautology_left {c₁ c₂ r : Clause V} {x : V} (h : IsResolvent c₁ c₂ r x)
    (ht : Clause.IsTautology c₁) : Clause.IsTautology r := by
  obtain ⟨y, hy1, hy2⟩ := ht
  have hne : y ≠ x := by
    rintro rfl
    exact h.2.1 hy2
  exact ⟨y, (h.2.2.2.2 _).2 (Or.inl ⟨hy1, by simp [hne]⟩),
    (h.2.2.2.2 _).2 (Or.inl ⟨hy2, by simp [hne]⟩)⟩

/-- Under `IsResolvent`, a tautological right premise yields a tautological resolvent. -/
theorem IsResolvent.isTautology_right {c₁ c₂ r : Clause V} {x : V} (h : IsResolvent c₁ c₂ r x)
    (ht : Clause.IsTautology c₂) : Clause.IsTautology r := by
  obtain ⟨y, hy1, hy2⟩ := ht
  have hne : y ≠ x := by
    rintro rfl
    exact h.2.2.2.1 hy1
  exact ⟨y, (h.2.2.2.2 _).2 (Or.inr ⟨hy1, by simp [hne]⟩),
    (h.2.2.2.2 _).2 (Or.inr ⟨hy2, by simp [hne]⟩)⟩

/-- Every literal of a resolvent belongs to one of its premises. -/
theorem IsResolvent.mem_premises {c₁ c₂ r : Clause V} {x : V} (h : IsResolvent c₁ c₂ r x)
    {l : Literal V} (hl : l ∈ r) : l ∈ c₁ ∨ l ∈ c₂ := by
  rcases (h.2.2.2.2 l).1 hl with ⟨h1, -⟩ | ⟨h2, -⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- A literal of `c₁` absent from `r` must be `(x, true)`. -/
theorem IsResolvent.eq_pos_of_not_mem {c₁ c₂ r : Clause V} {x : V} (h : IsResolvent c₁ c₂ r x)
    {l : Literal V} (hl : l ∈ c₁) (hnr : l ∉ r) : l = (x, true) := by
  by_contra hne
  exact hnr ((h.2.2.2.2 l).2 (Or.inl ⟨hl, hne⟩))

/-- A literal of `c₂` absent from `r` must be `(x, false)`. -/
theorem IsResolvent.eq_neg_of_not_mem {c₁ c₂ r : Clause V} {x : V} (h : IsResolvent c₁ c₂ r x)
    {l : Literal V} (hl : l ∈ c₂) (hnr : l ∉ r) : l = (x, false) := by
  by_contra hne
  exact hnr ((h.2.2.2.2 l).2 (Or.inr ⟨hl, hne⟩))

variable [DecidableEq V]

/-- Computable duplicate-free resolvent of `c₁` and `c₂` on variable `x`. -/
def resolveClause (c₁ c₂ : Clause V) (x : V) : Clause V :=
  (c₁.resolvent c₂ x).dedup

/-- Membership in `resolveClause`. -/
theorem mem_resolveClause {c₁ c₂ : Clause V} {x : V} {l : Literal V} :
    l ∈ resolveClause c₁ c₂ x ↔
      (l ∈ c₁ ∧ l ≠ (x, true)) ∨ (l ∈ c₂ ∧ l ≠ (x, false)) := by
  simp [resolveClause]

/-- `resolveClause` is duplicate-free. -/
theorem nodup_resolveClause (c₁ c₂ : Clause V) (x : V) : (resolveClause c₁ c₂ x).Nodup :=
  List.nodup_dedup _

/-- `resolveClause` witnesses `IsResolvent` whenever the premise conditions hold. -/
theorem isResolvent_resolveClause {c₁ c₂ : Clause V} {x : V}
    (h1 : (x, true) ∈ c₁) (h1' : (x, false) ∉ c₁)
    (h2 : (x, false) ∈ c₂) (h2' : (x, true) ∉ c₂) :
    IsResolvent c₁ c₂ (resolveClause c₁ c₂ x) x :=
  ⟨h1, h1', h2, h2', fun _ => mem_resolveClause⟩

/-- `Clause.SetEq` is equivalent to equality of `List.toFinset`. -/
theorem Clause.setEq_iff_toFinset_eq {c₁ c₂ : Clause V} :
    Clause.SetEq c₁ c₂ ↔ c₁.toFinset = c₂.toFinset := by
  simp [Clause.SetEq, Finset.ext_iff]

end Clauses

/-! ### Resolution derivations and DAG structure -/

/-- Justification of a step in a resolution derivation: either an initial clause from the formula,
or a resolution inference from two earlier step indices `left` (containing `(pivot, true)`) and
`right` (containing `(pivot, false)`). -/
inductive ResJust (V : Type*)
  /-- Initial clause from the input formula. -/
  | init
  /-- Resolution inference from step `left` (`A ∨ pivot`) and step `right` (`B ∨ ¬pivot`). -/
  | resolve (left right : ℕ) (pivot : V)
  deriving DecidableEq

/-- The pivot variable of a step justification, if it is a resolution step. -/
@[expose] def ResJust.pivot {V : Type*} : ResJust V → Option V
  | .init => none
  | .resolve _ _ x => some x

@[simp] theorem ResJust.pivot_init {V : Type*} : (ResJust.init : ResJust V).pivot = none := rfl

@[simp] theorem ResJust.pivot_resolve {V : Type*} (i j : ℕ) (x : V) :
    (ResJust.resolve i j x).pivot = some x := rfl

/-- One line of a resolution derivation DAG, pairing a clause with its justification. -/
@[ext]
structure ResStep (V : Type*) where
  /-- The clause derived at this step. -/
  clause : Clause V
  /-- How this clause is justified from the formula or earlier steps. -/
  just : ResJust V
  deriving DecidableEq

section Derivations

variable {V : Type*}

/-- The pivot variable resolved at step `k`, if step `k` is a resolution inference. -/
@[expose] def stepPivot (steps : List (ResStep V)) (k : ℕ) : Option V :=
  (steps[k]?.map ResStep.just).bind ResJust.pivot

theorem stepPivot_eq_just_pivot {steps : List (ResStep V)} {k : ℕ} (hk : k < steps.length) :
    stepPivot steps k = steps[k].just.pivot := by
  simp [stepPivot, List.getElem?_eq_getElem hk]

/-- Step validity of a single index `k` in a resolution derivation from `φ`: either `steps[k]` is
an initial clause of `φ`, or it is a valid resolvent of two strictly earlier steps. -/
@[expose] def StepValid (φ : CNF V) (steps : List (ResStep V)) (k : ℕ) : Prop :=
  ∃ hk : k < steps.length,
    match steps[k].just with
    | .init => ∃ c ∈ φ, Clause.SetEq c steps[k].clause
    | .resolve i j x =>
      ∃ (hi : i < k) (hj : j < k),
        IsResolvent (steps[i]'(hi.trans hk)).clause (steps[j]'(hj.trans hk)).clause
          steps[k].clause x

/-- A **resolution DAG derivation** from `φ` (allowing clause repetitions prior to deduplication):
every step is locally justified by `StepValid`. -/
@[expose] def IsResDAG (φ : CNF V) (steps : List (ResStep V)) : Prop :=
  ∀ k : ℕ, k < steps.length → StepValid φ steps k

/-- A **resolution derivation** from `φ`: a resolution DAG whose clauses are pairwise distinct
as sets of literals. -/
@[expose] def IsResDerivation (φ : CNF V) (steps : List (ResStep V)) : Prop :=
  IsResDAG φ steps ∧
  ∀ i j : ℕ, (hi : i < steps.length) → (hj : j < steps.length) →
    Clause.SetEq steps[i].clause steps[j].clause → i = j

/-- A **resolution refutation** of `φ`: a resolution derivation whose last clause is the empty
clause `[]`. -/
@[expose] def IsResRefutation (φ : CNF V) (steps : List (ResStep V)) : Prop :=
  IsResDerivation φ steps ∧ ∃ h : 0 < steps.length, steps[steps.length - 1].clause = []

/-- Every clause derived in a resolution DAG is satisfied by every satisfying assignment of `φ`. -/
theorem IsResDAG.eval_eq_true {φ : CNF V} {steps : List (ResStep V)} (h : IsResDAG φ steps)
    {σ : V → Bool} (hσ : φ.eval σ = true) :
    ∀ k (hk : k < steps.length), steps[k].clause.eval σ = true := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨_, hval⟩ := h k hk
    cases hj : steps[k].just with
    | init =>
      rw [hj] at hval
      obtain ⟨c, hc, heq⟩ := hval
      rw [← heq.eval_eq σ]
      exact (CNF.eval_eq_true_iff σ φ).1 hσ c hc
    | resolve i j x =>
      rw [hj] at hval
      obtain ⟨hi, hj', hres⟩ := hval
      exact hres.eval_eq_true (ih i hi (hi.trans hk)) (ih j hj' (hj'.trans hk))

/-- **Soundness of resolution refutations**: a formula with a resolution refutation is
unsatisfiable. -/
theorem IsResRefutation.not_satisfiable {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResRefutation φ steps) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hder, hpos, hlast⟩ := h
  have hlt : steps.length - 1 < steps.length := Nat.sub_lt hpos Nat.one_pos
  have hev := hder.1.eval_eq_true hσ (steps.length - 1) hlt
  rw [hlast] at hev
  exact Bool.noConfusion hev

/-- A resolution DAG with an empty clause witnesses unsatisfiability. -/
theorem IsResDAG.not_satisfiable {φ : CNF V} {steps : List (ResStep V)} (h : IsResDAG φ steps)
    {k : ℕ} (hk : k < steps.length) (hnil : steps[k].clause = []) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hev := h.eval_eq_true hσ k hk
  rw [hnil] at hev
  exact Bool.noConfusion hev

/-! ### Directed graph, paths, height, and regularity -/

/-- Directed edge `i → k` in the resolution DAG: step `i` is a premise of the resolution inference
deriving step `k`. -/
@[expose] def StepEdge (steps : List (ResStep V)) (i k : ℕ) : Prop :=
  i < k ∧ ∃ (hk : k < steps.length) (j : ℕ) (x : V),
    steps[k].just = .resolve i j x ∨ steps[k].just = .resolve j i x

theorem StepEdge.lt {steps : List (ResStep V)} {i k : ℕ} (h : StepEdge steps i k) : i < k :=
  h.1

theorem StepEdge.right_lt {steps : List (ResStep V)} {i k : ℕ} (h : StepEdge steps i k) :
    k < steps.length :=
  h.2.1

theorem StepEdge.left_lt {steps : List (ResStep V)} {i k : ℕ} (h : StepEdge steps i k) :
    i < steps.length :=
  h.1.trans h.2.1

theorem StepEdge.exists_pivot {steps : List (ResStep V)} {i k : ℕ} (h : StepEdge steps i k) :
    ∃ x : V, stepPivot steps k = some x := by
  obtain ⟨_, hk, _, x, hj | hj⟩ := h
  · exact ⟨x, by rw [stepPivot_eq_just_pivot hk, hj]; rfl⟩
  · exact ⟨x, by rw [stepPivot_eq_just_pivot hk, hj]; rfl⟩

/-- A directed path `i →* k` in the resolution DAG. -/
inductive StepPath (steps : List (ResStep V)) : ℕ → ℕ → Type _
  /-- Empty path at node `i`. -/
  | nil (i : ℕ) (hi : i < steps.length) : StepPath steps i i
  /-- Prepending a directed edge `i → j` to a path `j →* k`. -/
  | cons {i j k : ℕ} (h : StepEdge steps i j) (p : StepPath steps j k) : StepPath steps i k

/-- Number of edges in a directed path. -/
@[expose] def StepPath.length {steps : List (ResStep V)} : {i k : ℕ} → StepPath steps i k → ℕ
  | _, _, .nil _ _ => 0
  | _, _, .cons _ p => p.length + 1

/-- Concatenation of two directed paths. -/
@[expose] def StepPath.append {steps : List (ResStep V)} :
    {i j k : ℕ} → StepPath steps i j → StepPath steps j k → StepPath steps i k
  | _, _, _, .nil _ _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

@[simp] theorem StepPath.length_nil {steps : List (ResStep V)} (i : ℕ) (hi : i < steps.length) :
    (StepPath.nil i hi).length = 0 := rfl

@[simp] theorem StepPath.length_cons {steps : List (ResStep V)} {i j k : ℕ}
    (h : StepEdge steps i j) (p : StepPath steps j k) :
    (StepPath.cons h p).length = p.length + 1 := rfl

@[simp] theorem StepPath.length_append {steps : List (ResStep V)} {i j k : ℕ}
    (p : StepPath steps i j) (q : StepPath steps j k) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ _ => simp [StepPath.append]
  | cons _ _ ih => simp [StepPath.append, ih]; omega

/-- Indices are non-decreasing along any directed path. -/
theorem StepPath.le {steps : List (ResStep V)} {i k : ℕ} (p : StepPath steps i k) : i ≤ k := by
  induction p with
  | nil _ _ => exact le_rfl
  | cons h _ ih => exact (Nat.le_of_lt h.1).trans ih

/-- Target index of any `StepPath` is in bounds. -/
theorem StepPath.right_lt {steps : List (ResStep V)} {i k : ℕ} (p : StepPath steps i k) :
    k < steps.length := by
  induction p with
  | nil _ hi => exact hi
  | cons _ _ ih => exact ih

/-- Source index of any `StepPath` is in bounds. -/
theorem StepPath.left_lt {steps : List (ResStep V)} {i k : ℕ} (p : StepPath steps i k) :
    i < steps.length :=
  p.le.trans_lt p.right_lt

/-- A nonempty path strictly increases the step index. -/
theorem StepPath.lt_of_length_pos {steps : List (ResStep V)} {i k : ℕ} (p : StepPath steps i k)
    (hp : 0 < p.length) : i < k := by
  cases p with
  | nil _ _ => simp at hp
  | cons h q => exact Nat.lt_of_lt_of_le h.1 q.le

/-- Length of any directed path is bounded by the index difference `k - i`. -/
theorem StepPath.length_le_sub {steps : List (ResStep V)} {i k : ℕ} (p : StepPath steps i k) :
    p.length ≤ k - i := by
  induction p with
  | nil _ _ => simp
  | cons h q ih =>
    have h1 := h.1
    have h2 := q.le
    simp only [StepPath.length_cons]
    omega

/-- Reachability `i →* k` (possibly zero edges) in the resolution DAG. -/
@[expose] def StepReach (steps : List (ResStep V)) (i k : ℕ) : Prop :=
  Nonempty (StepPath steps i k)

/-- Strict reachability `i →⁺ k` (at least one edge) in the resolution DAG. -/
@[expose] def StepReachPlus (steps : List (ResStep V)) (i k : ℕ) : Prop :=
  ∃ p : StepPath steps i k, 0 < p.length

theorem StepReach.refl {steps : List (ResStep V)} {i : ℕ} (hi : i < steps.length) :
    StepReach steps i i :=
  ⟨.nil i hi⟩

theorem StepReach.trans {steps : List (ResStep V)} {i j k : ℕ}
    (h1 : StepReach steps i j) (h2 : StepReach steps j k) : StepReach steps i k :=
  let ⟨p⟩ := h1; let ⟨q⟩ := h2; ⟨p.append q⟩

theorem StepReachPlus.of_edge {steps : List (ResStep V)} {i k : ℕ} (h : StepEdge steps i k) :
    StepReachPlus steps i k :=
  ⟨.cons h (.nil k h.right_lt), Nat.one_pos⟩

theorem StepReachPlus.trans_reach {steps : List (ResStep V)} {i j k : ℕ}
    (h1 : StepReachPlus steps i j) (h2 : StepReach steps j k) : StepReachPlus steps i k := by
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q⟩ := h2
  exact ⟨p.append q, by rw [StepPath.length_append]; omega⟩

theorem StepReach.trans_plus {steps : List (ResStep V)} {i j k : ℕ}
    (h1 : StepReach steps i j) (h2 : StepReachPlus steps j k) : StepReachPlus steps i k := by
  obtain ⟨p⟩ := h1
  obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, by rw [StepPath.length_append]; omega⟩

/-- **Regularity**: no variable is resolved on more than once along any directed path in `steps`. -/
@[expose] def IsRegular (steps : List (ResStep V)) : Prop :=
  ∀ u v : ℕ, StepReachPlus steps u v → ∀ x : V,
    stepPivot steps u = some x → stepPivot steps v ≠ some x

/-- A **regular resolution refutation** of `φ`. -/
@[expose] def IsRegularResRefutation (φ : CNF V) (steps : List (ResStep V)) : Prop :=
  IsResRefutation φ steps ∧ IsRegular steps

/-- The height (longest incoming directed path length) of node `k` in `steps`. -/
def nodeHeight (steps : List (ResStep V)) (k : ℕ) : ℕ :=
  match steps[k]?.map ResStep.just with
  | some (.resolve i j _) =>
    if _ : i < k ∧ j < k then
      1 + max (nodeHeight steps i) (nodeHeight steps j)
    else 0
  | _ => 0
termination_by k

/-- The **height** of a resolution derivation: the maximum length of any directed path in its
DAG. -/
def derivationHeight (steps : List (ResStep V)) : ℕ :=
  (List.range steps.length).foldl (fun acc k => max acc (nodeHeight steps k)) 0

/-- `nodeHeight` at an initial step is `0`. -/
theorem nodeHeight_init {steps : List (ResStep V)} {k : ℕ} (hk : k < steps.length)
    (hj : steps[k].just = .init) : nodeHeight steps k = 0 := by
  rw [nodeHeight]
  simp [List.getElem?_eq_getElem hk, hj]

/-- `nodeHeight` at a valid resolution step. -/
theorem nodeHeight_resolve {steps : List (ResStep V)} {k i j : ℕ} {x : V}
    (hk : k < steps.length) (hj : steps[k].just = .resolve i j x) (hi : i < k) (hjk : j < k) :
    nodeHeight steps k = 1 + max (nodeHeight steps i) (nodeHeight steps j) := by
  rw [nodeHeight]
  simp [List.getElem?_eq_getElem hk, hj, hi, hjk]

/-- Along any edge `i → k` in a valid resolution DAG, `nodeHeight i + 1 ≤ nodeHeight k`. -/
theorem IsResDAG.nodeHeight_lt_of_edge {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) {i k : ℕ} (he : StepEdge steps i k) :
    nodeHeight steps i + 1 ≤ nodeHeight steps k := by
  obtain ⟨_, hk, j, x, hjust | hjust⟩ := he
  · obtain ⟨_, hval⟩ := h k hk
    rw [hjust] at hval
    obtain ⟨hi, hjk, -⟩ := hval
    rw [nodeHeight_resolve hk hjust hi hjk]
    omega
  · obtain ⟨_, hval⟩ := h k hk
    rw [hjust] at hval
    obtain ⟨hjk, hi, -⟩ := hval
    rw [nodeHeight_resolve hk hjust hjk hi]
    omega

/-- Any path `a →* b` satisfies `nodeHeight a + p.length ≤ nodeHeight b`. -/
theorem IsResDAG.nodeHeight_add_path_length_le {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) {a b : ℕ} (p : StepPath steps a b) :
    nodeHeight steps a + p.length ≤ nodeHeight steps b := by
  induction p with
  | nil _ _ => simp
  | cons he _ ih =>
    have h1 := h.nodeHeight_lt_of_edge he
    simp only [StepPath.length_cons]
    omega

/-- Any path ending at `k` has length at most `nodeHeight steps k`. -/
theorem IsResDAG.path_length_le_nodeHeight {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) {i k : ℕ} (p : StepPath steps i k) :
    p.length ≤ nodeHeight steps k := by
  have := h.nodeHeight_add_path_length_le p
  omega

/-- Every node `k < steps.length` in a resolution DAG has an incoming path of length
`nodeHeight steps k`. -/
theorem IsResDAG.exists_path_nodeHeight {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) :
    ∀ k, k < steps.length → ∃ i, ∃ p : StepPath steps i k, p.length = nodeHeight steps k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨_, hval⟩ := h k hk
    cases hj : steps[k].just with
    | init =>
      exact ⟨k, .nil k hk, (nodeHeight_init hk hj).symm⟩
    | resolve i j x =>
      rw [hj] at hval
      obtain ⟨hi, hjk, -⟩ := hval
      rw [nodeHeight_resolve hk hj hi hjk]
      rcases le_total (nodeHeight steps i) (nodeHeight steps j) with hle | hle
      · obtain ⟨a, p, hp⟩ := ih j hjk (hjk.trans hk)
        have he : StepEdge steps j k := ⟨hjk, hk, i, x, Or.inr hj⟩
        exact ⟨a, p.append (.cons he (.nil k hk)), by simp [hp, max_eq_right hle]; omega⟩
      · obtain ⟨a, p, hp⟩ := ih i hi (hi.trans hk)
        have he : StepEdge steps i k := ⟨hi, hk, j, x, Or.inl hj⟩
        exact ⟨a, p.append (.cons he (.nil k hk)), by simp [hp, max_eq_left hle]; omega⟩

private theorem foldl_max_le {α : Type*} (f : α → ℕ) (l : List α) (init bound : ℕ)
    (hinit : init ≤ bound) (hl : ∀ x ∈ l, f x ≤ bound) :
    l.foldl (fun acc x => max acc (f x)) init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    exact ih (max init (f a)) (max_le hinit (hl a List.mem_cons_self))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem le_foldl_max_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih => exact (le_max_left init (f a)).trans (ih _)

private theorem le_foldl_max_of_mem {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ)
    {a : α} (ha : a ∈ l) :
    f a ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact (le_max_right init (f a)).trans (le_foldl_max_init f l _)
    · exact ih _ ha'

/-- `nodeHeight steps k ≤ derivationHeight steps` for every `k < steps.length`. -/
theorem nodeHeight_le_derivationHeight {steps : List (ResStep V)} {k : ℕ}
    (hk : k < steps.length) : nodeHeight steps k ≤ derivationHeight steps :=
  le_foldl_max_of_mem (nodeHeight steps) (List.range steps.length) 0 (List.mem_range.2 hk)

/-- `derivationHeight steps ≤ b` iff every node has `nodeHeight ≤ b`. -/
theorem derivationHeight_le_iff {steps : List (ResStep V)} {b : ℕ} :
    derivationHeight steps ≤ b ↔ ∀ k < steps.length, nodeHeight steps k ≤ b := by
  constructor
  · intro h k hk
    exact (nodeHeight_le_derivationHeight hk).trans h
  · intro h
    exact foldl_max_le _ _ 0 b (Nat.zero_le _) fun k hk => h k (List.mem_range.1 hk)

/-- Every directed path in a resolution DAG has length at most `derivationHeight`. -/
theorem IsResDAG.path_length_le_derivationHeight {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) {i k : ℕ} (hk : k < steps.length) (p : StepPath steps i k) :
    p.length ≤ derivationHeight steps :=
  (h.path_length_le_nodeHeight p).trans (nodeHeight_le_derivationHeight hk)

/-- `nodeHeight steps k ≤ k`, hence `derivationHeight steps ≤ steps.length`. -/
theorem nodeHeight_le_self (steps : List (ResStep V)) (k : ℕ) : nodeHeight steps k ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [nodeHeight]
    cases h : steps[k]?.map ResStep.just with
    | none => exact Nat.zero_le _
    | some j =>
      cases j with
      | init => exact Nat.zero_le _
      | resolve i j x =>
        dsimp only
        split_ifs with hlt
        · have hi := ih i hlt.1
          have hj' := ih j hlt.2
          omega
        · exact Nat.zero_le _

/-- The height of any derivation is at most its size. -/
theorem derivationHeight_le_length (steps : List (ResStep V)) :
    derivationHeight steps ≤ steps.length :=
  derivationHeight_le_iff.2 fun k hk => (nodeHeight_le_self steps k).trans (Nat.le_of_lt hk)

/-- Along a regular path, all resolved pivot variables are distinct, so the path length is bounded
by the cardinality of any set containing all pivots. -/
theorem StepPath.length_le_card_vars_of_regular
    {steps : List (ResStep V)} (hreg : IsRegular steps)
    {S : Finset V}
    (hS : ∀ k, k < steps.length → ∀ x : V, stepPivot steps k = some x → x ∈ S)
    {i k : ℕ} (p : StepPath steps i k) : p.length ≤ S.card := by
  classical
  have haux : ∀ {a b} (r : StepPath steps a b),
      ∃ ls : List V, ls.length = r.length ∧ ls.Nodup ∧ (∀ x ∈ ls, x ∈ S) ∧
        ∀ x ∈ ls, ∃ m, StepReachPlus steps a m ∧ StepReach steps m b ∧
          stepPivot steps m = some x := by
    intro a b r
    induction r with
    | nil u _ => exact ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
    | @cons u v w he q ih =>
      obtain ⟨ls, hlen, hnodup, hmemS, hreach⟩ := ih
      obtain ⟨x, hpiv⟩ := he.exists_pivot
      have hv : v < steps.length := he.right_lt
      have hxnot : x ∉ ls := by
        intro hxin
        obtain ⟨m, hvm, _, hm⟩ := hreach x hxin
        exact hreg v m hvm x hpiv hm
      refine ⟨x :: ls, by simp [hlen], List.nodup_cons.2 ⟨hxnot, hnodup⟩, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact hS v hv y hpiv
        · exact hmemS y hy'
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact ⟨v, StepReachPlus.of_edge he, ⟨q⟩, hpiv⟩
        · obtain ⟨m, hvm, hmw, hm⟩ := hreach y hy'
          exact ⟨m, StepReach.trans_plus ⟨.cons he (.nil v hv)⟩ hvm, hmw, hm⟩
  obtain ⟨ls, hlen, hnodup, hmemS, -⟩ := haux p
  rw [← hlen, ← List.toFinset_card_of_nodup hnodup]
  exact Finset.card_le_card fun x hx => hmemS x (List.mem_toFinset.1 hx)

/-- **Height bound for regular derivations**: if every resolved variable lies in `S`, then
`derivationHeight steps ≤ S.card`. -/
theorem IsResDAG.derivationHeight_le_card_of_regular
    {φ : CNF V} {steps : List (ResStep V)} (h : IsResDAG φ steps) (hreg : IsRegular steps)
    {S : Finset V}
    (hS : ∀ k, k < steps.length → ∀ x : V, stepPivot steps k = some x → x ∈ S) :
    derivationHeight steps ≤ S.card := by
  refine derivationHeight_le_iff.2 fun k hk => ?_
  obtain ⟨i, p, hp⟩ := h.exists_path_nodeHeight k hk
  rw [← hp]
  exact p.length_le_card_vars_of_regular hreg hS

/-! ### Non-tautologicity, variable containment, and pruning -/

/-- Along a directed path `i →* k`, a literal present at `i` and absent at `k` must have its
variable resolved on at some strictly later node `m` along the path (`i →⁺ m →* k`). -/
theorem IsResDAG.exists_pivot_along_path {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) {i k : ℕ} (p : StepPath steps i k) {l : Literal V}
    (hl : l ∈ (steps[i]'p.left_lt).clause) (hnl : l ∉ (steps[k]'p.right_lt).clause) :
    ∃ m, StepReachPlus steps i m ∧ StepReach steps m k ∧ stepPivot steps m = some l.1 := by
  induction p with
  | nil _ _ => exact absurd hl hnl
  | @cons u v w he q ih =>
    by_cases hlv : l ∈ (steps[v]'q.left_lt).clause
    · obtain ⟨m, hvm, hmw, hpiv⟩ := ih hlv hnl
      exact ⟨m, StepReach.trans_plus ⟨.cons he (.nil v q.left_lt)⟩ hvm, hmw, hpiv⟩
    · obtain ⟨huv, hv, j, x, hju | hju⟩ := he
      · obtain ⟨_, hval⟩ := h v hv
        rw [hju] at hval
        obtain ⟨_, _, hres⟩ := hval
        have hxeq : l = (x, true) := hres.eq_pos_of_not_mem hl hlv
        exact ⟨v, StepReachPlus.of_edge ⟨huv, hv, j, x, Or.inl hju⟩, ⟨q⟩,
          by rw [stepPivot_eq_just_pivot hv, hju, hxeq]; rfl⟩
      · obtain ⟨_, hval⟩ := h v hv
        rw [hju] at hval
        obtain ⟨_, _, hres⟩ := hval
        have hxeq : l = (x, false) := hres.eq_neg_of_not_mem hl hlv
        exact ⟨v, StepReachPlus.of_edge ⟨huv, hv, j, x, Or.inr hju⟩, ⟨q⟩,
          by rw [stepPivot_eq_just_pivot hv, hju, hxeq]; rfl⟩

/-- Every node that can reach a non-tautological clause in a resolution DAG is non-tautological. -/
theorem IsResDAG.not_isTautology_of_reach {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) {i k : ℕ} (p : StepPath steps i k)
    (hnt : ¬ Clause.IsTautology (steps[k]'p.right_lt).clause) :
    ¬ Clause.IsTautology (steps[i]'p.left_lt).clause := by
  induction p with
  | nil _ _ => exact hnt
  | @cons u v w he q ih =>
    intro ht
    apply ih hnt
    obtain ⟨_, hv, _, x, hju | hju⟩ := he
    · obtain ⟨_, hval⟩ := h v hv
      rw [hju] at hval
      obtain ⟨_, _, hres⟩ := hval
      exact hres.isTautology_left ht
    · obtain ⟨_, hval⟩ := h v hv
      rw [hju] at hval
      obtain ⟨_, _, hres⟩ := hval
      exact hres.isTautology_right ht

/-- Every literal occurring in any clause of a resolution DAG has its variable in `φ.vars`. -/
theorem IsResDAG.mem_vars_of_mem_clause {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) :
    ∀ k (hk : k < steps.length) {l : Literal V}, l ∈ steps[k].clause → l.1 ∈ φ.vars := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk l hl
    obtain ⟨_, hval⟩ := h k hk
    cases hj : steps[k].just with
    | init =>
      rw [hj] at hval
      obtain ⟨c, hc, heq⟩ := hval
      exact CNF.mem_vars.2 ⟨c, hc, l.2, (heq l).2 hl⟩
    | resolve i j x =>
      rw [hj] at hval
      obtain ⟨hi, hjk, hres⟩ := hval
      rcases hres.mem_premises hl with hl1 | hl2
      · exact ih i hi (hi.trans hk) hl1
      · exact ih j hjk (hjk.trans hk) hl2

/-- Every pivot variable resolved on in a resolution DAG lies in `φ.vars`. -/
theorem IsResDAG.pivot_mem_vars {φ : CNF V} {steps : List (ResStep V)} (h : IsResDAG φ steps)
    {k : ℕ} (hk : k < steps.length) {x : V} (hpiv : stepPivot steps k = some x) :
    x ∈ φ.vars := by
  obtain ⟨_, hval⟩ := h k hk
  rw [stepPivot_eq_just_pivot hk] at hpiv
  cases hj : steps[k].just with
  | init => simp [hj] at hpiv
  | resolve i j y =>
    simp only [hj, ResJust.pivot_resolve, Option.some.injEq] at hpiv
    subst hpiv
    rw [hj] at hval
    obtain ⟨hi, _, hres⟩ := hval
    exact h.mem_vars_of_mem_clause i (hi.trans hk) hres.1

/-! ### Reindexing and pruning a resolution DAG to reachable nodes -/

/-- Reindex a sublist of kept step indices `kept` (strictly increasing, closed under premises) into
a valid resolution DAG. -/
def reindexSteps (steps : List (ResStep V)) (kept : List ℕ) : List (ResStep V) :=
  kept.map fun idx =>
    match steps[idx]? with
    | some s =>
      match s.just with
      | .init => ⟨s.clause, .init⟩
      | .resolve i j x => ⟨s.clause, .resolve (kept.idxOf i) (kept.idxOf j) x⟩
    | none => ⟨[], .init⟩

theorem reindexSteps_length (steps : List (ResStep V)) (kept : List ℕ) :
    (reindexSteps steps kept).length = kept.length :=
  List.length_map _

/-- Pruning a resolution DAG to the indices that can reach a target index `target < steps.length`
produces a resolution DAG ending at `steps[target].clause`, of at most the same size, where every
node reaches the final node. -/
theorem IsResDAG.prune_to {φ : CNF V} {steps : List (ResStep V)} (h : IsResDAG φ steps)
    {target : ℕ} (htarget : target < steps.length) :
    ∃ (steps' : List (ResStep V)) (emb : ℕ → ℕ),
      IsResDAG φ steps' ∧
      steps'.length ≤ steps.length ∧
      (∃ hpos : 0 < steps'.length,
        (steps'[steps'.length - 1]'(Nat.sub_lt hpos Nat.one_pos)).clause = steps[target].clause) ∧
      (∀ k (hk : k < steps'.length), ∃ hlt : emb k < steps.length,
        steps'[k].clause = (steps[emb k]'hlt).clause ∧
        stepPivot steps' k = stepPivot steps (emb k) ∧
        StepReach steps (emb k) target) ∧
      (∀ k, k < steps'.length → StepReach steps' k (steps'.length - 1)) ∧
      (∀ a b, StepEdge steps' a b → StepEdge steps (emb a) (emb b)) ∧
      (∀ i j, i < steps'.length → j < steps'.length → emb i = emb j → i = j) := by
  classical
  let kept : List ℕ :=
    (List.range steps.length).filter (fun i => decide (StepReach steps i target))
  have hkept_mem : ∀ i, i ∈ kept ↔ i < steps.length ∧ StepReach steps i target := by
    intro i; simp [kept]
  have hkept_sorted : kept.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hkept_nodup : kept.Nodup := hkept_sorted.imp fun hlt => ne_of_lt hlt
  have hkept_lt : ∀ {a b : ℕ} (ha : a < kept.length) (hb : b < kept.length),
      a < b → kept[a] < kept[b] := fun {a b} ha hb hab =>
    List.pairwise_iff_getElem.1 hkept_sorted a b ha hb hab
  have hidx_get : ∀ (k : ℕ) (hk : k < kept.length), kept.idxOf kept[k] = k := by
    intro k hk
    have hlt : kept.idxOf kept[k] < kept.length :=
      List.idxOf_lt_length_iff.2 (List.getElem_mem hk)
    exact (List.Nodup.getElem_inj_iff hkept_nodup).1 (List.getElem_idxOf hlt)
  have hkept_idxOf_lt : ∀ {a b : ℕ}, a ∈ kept → b ∈ kept → a < b →
      kept.idxOf a < kept.idxOf b := by
    intro a b ha hb hab
    by_contra hge
    have hle : kept.idxOf b ≤ kept.idxOf a := Nat.le_of_not_lt hge
    have hba : kept[kept.idxOf b]'(List.idxOf_lt_length_iff.2 hb) ≤
        kept[kept.idxOf a]'(List.idxOf_lt_length_iff.2 ha) := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · simp [heq]
      · exact Nat.le_of_lt (hkept_lt (List.idxOf_lt_length_iff.2 hb)
          (List.idxOf_lt_length_iff.2 ha) hlt)
    rw [List.getElem_idxOf, List.getElem_idxOf] at hba
    omega
  have htarget_mem : target ∈ kept := (hkept_mem target).2 ⟨htarget, StepReach.refl htarget⟩
  have hkept_pos : 0 < kept.length := List.length_pos_of_mem htarget_mem
  have hkept_last : kept[kept.length - 1]'(Nat.sub_lt hkept_pos Nat.one_pos) = target := by
    have hlast_lt : kept.length - 1 < kept.length := Nat.sub_lt hkept_pos Nat.one_pos
    have hle1 : kept[kept.length - 1]'hlast_lt ≤ target := by
      have hm := (hkept_mem (kept[kept.length - 1]'hlast_lt)).1 (List.getElem_mem hlast_lt)
      obtain ⟨p⟩ := hm.2
      exact p.le
    have hidx_le : kept.idxOf target ≤ kept.length - 1 :=
      Nat.le_sub_one_of_lt (List.idxOf_lt_length_iff.2 htarget_mem)
    have hle2 : target ≤ kept[kept.length - 1]'hlast_lt := by
      rcases eq_or_lt_of_le hidx_le with heq | hlt
      · exact le_of_eq (calc
          target = kept[kept.idxOf target]'(List.idxOf_lt_length_iff.2 htarget_mem) :=
            (List.getElem_idxOf _).symm
          _ = kept[kept.length - 1]'hlast_lt := by congr 1)
      · have := hkept_lt (List.idxOf_lt_length_iff.2 htarget_mem) hlast_lt hlt
        rw [List.getElem_idxOf] at this
        exact Nat.le_of_lt this
    exact le_antisymm hle1 hle2
  let steps' := reindexSteps steps kept
  let emb : ℕ → ℕ := fun k => kept.getD k 0
  have hemb_eq : ∀ {k} (hk : k < kept.length), emb k = kept[k] := by
    intro k hk; simp [emb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hlen' : steps'.length = kept.length := reindexSteps_length steps kept
  have hlen_le : steps'.length ≤ steps.length := by
    rw [hlen']
    exact (List.length_filter_le _ _).trans (by simp)
  have hstep'_get : ∀ k (hk : k < steps'.length),
      ∃ (hk' : kept[k]'(hlen' ▸ hk) < steps.length),
        steps'[k].clause = steps[kept[k]'(hlen' ▸ hk)].clause ∧
        (steps[kept[k]'(hlen' ▸ hk)].just = .init → steps'[k].just = .init) ∧
        (∀ i j x, steps[kept[k]'(hlen' ▸ hk)].just = .resolve i j x →
          steps'[k].just = .resolve (kept.idxOf i) (kept.idxOf j) x) := by
    intro k hk
    have hkk : k < kept.length := hlen' ▸ hk
    have hmem := (hkept_mem (kept[k]'hkk)).1 (List.getElem_mem hkk)
    refine ⟨hmem.1, ?_, ?_, ?_⟩
    · simp only [steps', reindexSteps, List.getElem_map, List.getElem?_eq_getElem hmem.1]
      cases steps[kept[k]].just <;> rfl
    · intro hinit
      simp only [steps', reindexSteps, List.getElem_map, List.getElem?_eq_getElem hmem.1, hinit]
    · intro i j x hres
      simp only [steps', reindexSteps, List.getElem_map, List.getElem?_eq_getElem hmem.1, hres]
  have hdag' : IsResDAG φ steps' := by
    intro k hk
    have hkk : k < kept.length := hlen' ▸ hk
    have hmem := (hkept_mem (kept[k]'hkk)).1 (List.getElem_mem hkk)
    obtain ⟨hk', hcl, hinit, hres⟩ := hstep'_get k hk
    obtain ⟨_, hval⟩ := h (kept[k]'hkk) hk'
    refine ⟨hk, ?_⟩
    cases hj : steps[kept[k]'hkk].just with
    | init =>
      rw [hinit hj, hcl]
      simpa [hj] using hval
    | resolve i j x =>
      rw [hres i j x hj, hcl]
      rw [hj] at hval
      obtain ⟨hi, hjk, hresolv⟩ := hval
      have hi_mem : i ∈ kept := (hkept_mem i).2 ⟨hi.trans hk',
        StepReach.trans ⟨.cons ⟨hi, hk', j, x, Or.inl hj⟩ (.nil _ hk')⟩ hmem.2⟩
      have hj_mem : j ∈ kept := (hkept_mem j).2 ⟨hjk.trans hk',
        StepReach.trans ⟨.cons ⟨hjk, hk', i, x, Or.inr hj⟩ (.nil _ hk')⟩ hmem.2⟩
      have hi_lt : kept.idxOf i < k := by
        have := hkept_idxOf_lt hi_mem (List.getElem_mem hkk) hi
        rwa [hidx_get k hkk] at this
      have hj_lt : kept.idxOf j < k := by
        have := hkept_idxOf_lt hj_mem (List.getElem_mem hkk) hjk
        rwa [hidx_get k hkk] at this
      refine ⟨hi_lt, hj_lt, ?_⟩
      obtain ⟨_, hcl_i, _, _⟩ := hstep'_get (kept.idxOf i) (hi_lt.trans hk)
      obtain ⟨_, hcl_j, _, _⟩ := hstep'_get (kept.idxOf j) (hj_lt.trans hk)
      rw [hcl_i, hcl_j]
      simpa only [List.getElem_idxOf] using hresolv
  have hedge_emb : ∀ a b, StepEdge steps' a b → StepEdge steps (emb a) (emb b) := by
    intro a b he
    obtain ⟨hab, hb, j', x, hjb | hjb⟩ := he
    · have hbb : b < kept.length := hlen' ▸ hb
      have haa : a < kept.length := hab.trans hbb
      obtain ⟨hb', _, hinit, hres⟩ := hstep'_get b hb
      cases hj : steps[kept[b]'hbb].just with
      | init => rw [hinit hj] at hjb; cases hjb
      | resolve i j y =>
        rw [hres i j y hj] at hjb
        injection hjb with haeq _ hxeq
        subst hxeq
        obtain ⟨_, hval⟩ := h (kept[b]'hbb) hb'
        rw [hj] at hval
        obtain ⟨hi, _, -⟩ := hval
        have hmem_b := (hkept_mem (kept[b]'hbb)).1 (List.getElem_mem hbb)
        have hi_mem : i ∈ kept := (hkept_mem i).2 ⟨hi.trans hb',
          StepReach.trans ⟨.cons ⟨hi, hb', j, y, Or.inl hj⟩ (.nil _ hb')⟩ hmem_b.2⟩
        have hea : emb a = i := by
          rw [hemb_eq haa]
          calc kept[a]'haa = kept[kept.idxOf i]'(List.idxOf_lt_length_iff.2 hi_mem) := by
                congr 1; exact haeq.symm
            _ = i := List.getElem_idxOf _
        rw [hea, hemb_eq hbb]
        exact ⟨hi, hb', j, y, Or.inl hj⟩
    · have hbb : b < kept.length := hlen' ▸ hb
      have haa : a < kept.length := hab.trans hbb
      obtain ⟨hb', _, hinit, hres⟩ := hstep'_get b hb
      cases hj : steps[kept[b]'hbb].just with
      | init => rw [hinit hj] at hjb; cases hjb
      | resolve i j y =>
        rw [hres i j y hj] at hjb
        injection hjb with _ haeq hxeq
        subst hxeq
        obtain ⟨_, hval⟩ := h (kept[b]'hbb) hb'
        rw [hj] at hval
        obtain ⟨_, hjk, -⟩ := hval
        have hmem_b := (hkept_mem (kept[b]'hbb)).1 (List.getElem_mem hbb)
        have hj_mem : j ∈ kept := (hkept_mem j).2 ⟨hjk.trans hb',
          StepReach.trans ⟨.cons ⟨hjk, hb', i, y, Or.inr hj⟩ (.nil _ hb')⟩ hmem_b.2⟩
        have hea : emb a = j := by
          rw [hemb_eq haa]
          calc kept[a]'haa = kept[kept.idxOf j]'(List.idxOf_lt_length_iff.2 hj_mem) := by
                congr 1; exact haeq.symm
            _ = j := List.getElem_idxOf _
        rw [hea, hemb_eq hbb]
        exact ⟨hjk, hb', i, y, Or.inr hj⟩
  have hreach_back : ∀ {u v} (p : StepPath steps u v), u ∈ kept → v ∈ kept →
      StepReach steps' (kept.idxOf u) (kept.idxOf v) := by
    intro u v p hu hv
    induction p with
    | nil w _ => exact StepReach.refl (hlen'.symm ▸ List.idxOf_lt_length_iff.2 hu)
    | @cons a b c he q ih =>
      have hb_mem : b ∈ kept := (hkept_mem b).2 ⟨he.right_lt,
        StepReach.trans ⟨q⟩ ((hkept_mem c).1 hv).2⟩
      have hab_idx : kept.idxOf a < kept.idxOf b := hkept_idxOf_lt hu hb_mem he.1
      have hb_lt' : kept.idxOf b < steps'.length := hlen'.symm ▸ List.idxOf_lt_length_iff.2 hb_mem
      obtain ⟨_, _, _, hres⟩ := hstep'_get (kept.idxOf b) hb_lt'
      obtain ⟨_, _, j, x, hjb | hjb⟩ := he
      · have hjb' : steps[kept[kept.idxOf b]'(hlen' ▸ hb_lt')].just = .resolve a j x := by
          simpa only [List.getElem_idxOf] using hjb
        have he' : StepEdge steps' (kept.idxOf a) (kept.idxOf b) :=
          ⟨hab_idx, hb_lt', kept.idxOf j, x, Or.inl (hres a j x hjb')⟩
        exact StepReach.trans ⟨.cons he' (.nil _ hb_lt')⟩ (ih hb_mem hv)
      · have hjb' : steps[kept[kept.idxOf b]'(hlen' ▸ hb_lt')].just = .resolve j a x := by
          simpa only [List.getElem_idxOf] using hjb
        have he' : StepEdge steps' (kept.idxOf a) (kept.idxOf b) :=
          ⟨hab_idx, hb_lt', kept.idxOf j, x, Or.inr (hres j a x hjb')⟩
        exact StepReach.trans ⟨.cons he' (.nil _ hb_lt')⟩ (ih hb_mem hv)
  refine ⟨steps', emb, hdag', hlen_le, ⟨hlen'.symm ▸ hkept_pos, ?_⟩, ?_, ?_, hedge_emb, ?_⟩
  · have hlt' : steps'.length - 1 < steps'.length :=
      Nat.sub_lt (hlen'.symm ▸ hkept_pos) Nat.one_pos
    obtain ⟨_, hcl, _, _⟩ := hstep'_get (steps'.length - 1) hlt'
    rw [hcl]
    have hidx : kept[steps'.length - 1]'(hlen' ▸ hlt') = target := by simpa [hlen'] using hkept_last
    simp [hidx]
  · intro k hk
    have hkk : k < kept.length := hlen' ▸ hk
    have hmem := (hkept_mem (kept[k]'hkk)).1 (List.getElem_mem hkk)
    obtain ⟨hk', hcl, hinit, hres⟩ := hstep'_get k hk
    have hlt_emb : emb k < steps.length := by rw [hemb_eq hkk]; exact hmem.1
    refine ⟨hlt_emb, by simp only [hemb_eq hkk, hcl], ?_, by rw [hemb_eq hkk]; exact hmem.2⟩
    rw [stepPivot_eq_just_pivot hk, stepPivot_eq_just_pivot hlt_emb]
    simp only [hemb_eq hkk]
    cases hj : steps[kept[k]'hkk].just with
    | init => rw [hinit hj]
    | resolve i j x => rw [hres i j x hj]; rfl
  · intro k hk
    have hkk : k < kept.length := hlen' ▸ hk
    have hmem := (hkept_mem (kept[k]'hkk)).1 (List.getElem_mem hkk)
    obtain ⟨p⟩ := hmem.2
    have hr := hreach_back p (List.getElem_mem hkk) htarget_mem
    rw [hidx_get k hkk] at hr
    have hidx_last : kept.idxOf target = steps'.length - 1 := by
      have := hidx_get (steps'.length - 1) (by omega)
      have hlast' : kept[steps'.length - 1]'(by omega) = target := by simpa [hlen'] using hkept_last
      simpa [hlast'] using this
    rwa [hidx_last] at hr
  · intro i j hi hj heq
    have hii : i < kept.length := hlen' ▸ hi
    have hjj : j < kept.length := hlen' ▸ hj
    rw [hemb_eq hii, hemb_eq hjj] at heq
    exact (List.Nodup.getElem_inj_iff hkept_nodup).1 heq

/-- Pruning a resolution refutation yields a resolution refutation where every node reaches the
final empty clause (hence is non-tautological), preserving size, height, and regularity. -/
theorem IsResRefutation.prune {φ : CNF V} {steps : List (ResStep V)} (h : IsResRefutation φ steps) :
    ∃ steps' : List (ResStep V),
      IsResRefutation φ steps' ∧
      steps'.length ≤ steps.length ∧
      derivationHeight steps' ≤ derivationHeight steps ∧
      (IsRegular steps → IsRegular steps') ∧
      ∀ k, k < steps'.length → StepReach steps' k (steps'.length - 1) := by
  obtain ⟨⟨hdag, hdist⟩, hpos, hlast⟩ := h
  have htarget : steps.length - 1 < steps.length := Nat.sub_lt hpos Nat.one_pos
  obtain ⟨steps', emb, hdag', hlen, ⟨hpos', hlast'⟩, hinfo, hreach, hedge, hemb_inj⟩ :=
    IsResDAG.prune_to hdag htarget
  have hpath_emb : ∀ {a b} (p : StepPath steps' a b),
      ∃ q : StepPath steps (emb a) (emb b), q.length = p.length := by
    intro a b p
    induction p with
    | nil u hu => exact ⟨.nil (emb u) (hinfo u hu).1, rfl⟩
    | cons he _ ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨.cons (hedge _ _ he) q, by simp [hq]⟩
  have hdist' : ∀ i j (hi : i < steps'.length) (hj : j < steps'.length),
      Clause.SetEq steps'[i].clause steps'[j].clause → i = j := by
    intro i j hi hj hset
    obtain ⟨hi_lt, hci, -, -⟩ := hinfo i hi
    obtain ⟨hj_lt, hcj, -, -⟩ := hinfo j hj
    rw [hci, hcj] at hset
    exact hemb_inj i j hi hj (hdist (emb i) (emb j) hi_lt hj_lt hset)
  have hheight : derivationHeight steps' ≤ derivationHeight steps := by
    refine derivationHeight_le_iff.2 fun k hk => ?_
    obtain ⟨i, p, hp⟩ := hdag'.exists_path_nodeHeight k hk
    obtain ⟨q, hq⟩ := hpath_emb p
    rw [← hp, ← hq]
    exact hdag.path_length_le_derivationHeight (hinfo k hk).1 q
  have hreg_pres : IsRegular steps → IsRegular steps' := by
    intro hreg u v ⟨p, hp⟩ x hu hv
    have hu_lt := p.left_lt
    have hv_lt := p.right_lt
    obtain ⟨-, -, hpu, -⟩ := hinfo u hu_lt
    obtain ⟨-, -, hpv, -⟩ := hinfo v hv_lt
    rw [hpu] at hu
    rw [hpv] at hv
    obtain ⟨q, hq⟩ := hpath_emb p
    exact hreg (emb u) (emb v) ⟨q, by rwa [hq]⟩ x hu hv
  exact ⟨steps', ⟨⟨hdag', hdist'⟩, hpos', hlast'.trans hlast⟩, hlen, hheight, hreg_pres, hreach⟩

/-! ### Deduplicating a resolution DAG and potential-based regularity -/

/-- A resolution DAG is regular whenever a group/level potential decreases strictly on the resolved
group along every resolution step and is non-increasing on all groups along edges leaving non-leaf
clauses. -/
theorem isRegular_of_potential [DecidableEq V] {α : Type*} {steps : List (ResStep V)}
    (group : V → α) (level : V → ℕ) (Φ : Finset (Literal V) → α → ℕ)
    (hstep : ∀ k (hk : k < steps.length) (x : V), stepPivot steps k = some x →
      Φ steps[k].clause.toFinset (group x) < level x)
    (hedge : ∀ u v (he : StepEdge steps u v) (x : V), stepPivot steps v = some x →
      stepPivot steps u ≠ none →
      (∀ g : α, Φ (steps[v]'he.right_lt).clause.toFinset g ≤
        Φ (steps[u]'he.left_lt).clause.toFinset g) ∧
      level x ≤ Φ (steps[u]'he.left_lt).clause.toFinset (group x)) :
    IsRegular steps := by
  intro u v ⟨p, hp⟩ x hu hv
  have hmono : ∀ {a b} (q : StepPath steps a b), stepPivot steps a ≠ none →
      ∀ g : α, Φ (steps[b]'q.right_lt).clause.toFinset g ≤
        Φ (steps[a]'q.left_lt).clause.toFinset g := by
    intro a b q ha g
    induction q with
    | nil _ _ => exact le_rfl
    | @cons a₁ a₂ b₁ he q' ih =>
      obtain ⟨y, hpiv⟩ := he.exists_pivot
      exact (ih (by simp [hpiv])).trans ((hedge a₁ a₂ he y hpiv ha).1 g)
  have hlast : ∀ {a b} (q : StepPath steps a b), 0 < q.length →
      ∃ w, StepReach steps a w ∧ StepEdge steps w b := by
    intro a b q hq
    induction q with
    | nil _ _ => simp at hq
    | @cons a₁ a₂ b₁ he q' ih =>
      cases q' with
      | nil _ _ => exact ⟨a₁, StepReach.refl he.left_lt, he⟩
      | cons he' q'' =>
        obtain ⟨w, h1, h2⟩ := ih (Nat.succ_pos _)
        exact ⟨w, StepReach.trans ⟨.cons he (.nil a₂ he.right_lt)⟩ h1, h2⟩
  obtain ⟨w, ⟨pw⟩, hewv⟩ := hlast p hp
  have hw_piv : stepPivot steps w ≠ none := by
    cases pw with
    | nil _ _ => simp [hu]
    | @cons a₁ a₂ w' he' q' =>
      clear hewv hp p
      have hlast_piv : ∀ {a b} (q : StepPath steps a b),
          0 < q.length → stepPivot steps b ≠ none := by
        intro a b q hq
        induction q with
        | nil _ _ => simp at hq
        | @cons x₁ x₂ y₁ he₁ q₁ ih =>
          cases q₁ with
          | nil _ _ =>
            obtain ⟨z, hz⟩ := he₁.exists_pivot
            simp [hz]
          | cons he₂ q₂ => exact ih (Nat.succ_pos _)
      exact hlast_piv (.cons he' q') (Nat.succ_pos _)
  have h1 : Φ (steps[u]'p.left_lt).clause.toFinset (group x) < level x :=
    hstep u p.left_lt x hu
  have h2 : Φ (steps[w]'hewv.left_lt).clause.toFinset (group x) ≤
      Φ (steps[u]'p.left_lt).clause.toFinset (group x) :=
    hmono pw (by simp [hu]) (group x)
  have h3 : level x ≤ Φ (steps[w]'hewv.left_lt).clause.toFinset (group x) :=
    (hedge w v hewv x hv hw_piv).2
  omega

/-- Taking a prefix `steps.take n` of a resolution DAG preserves `IsResDAG`. -/
theorem IsResDAG.take {φ : CNF V} {steps : List (ResStep V)} (h : IsResDAG φ steps) (n : ℕ) :
    IsResDAG φ (steps.take n) := by
  intro k hk
  have hk_lt : k < steps.length :=
    Nat.lt_of_lt_of_le hk (by simp only [List.length_take]; exact Nat.min_le_right _ _)
  obtain ⟨_, hval⟩ := h k hk_lt
  refine ⟨hk, ?_⟩
  simp only [List.getElem_take]
  cases hj : steps[k].just with
  | init => simpa [hj] using hval
  | resolve i j x =>
    rw [hj] at hval
    obtain ⟨hi, hjk, hres⟩ := hval
    refine ⟨hi, hjk, ?_⟩
    simpa only [List.getElem_take] using hres

/-- Deduplicating a resolution DAG that derives `[]` produces a distinct-clause `IsResRefutation`
of at most the same length, where every step and every directed edge matches a step/edge of the
original DAG with the same clause sets and pivot. -/
theorem IsResDAG.dedup_refutation [DecidableEq V] {φ : CNF V} {steps : List (ResStep V)}
    (h : IsResDAG φ steps) {k₀ : ℕ} (hk₀ : k₀ < steps.length) (hnil : steps[k₀].clause = []) :
    ∃ steps' : List (ResStep V),
      IsResRefutation φ steps' ∧
      steps'.length ≤ steps.length ∧
      (∀ k (hk : k < steps'.length), ∃ orig, ∃ horig : orig < steps.length,
        steps'[k].clause = steps[orig].clause ∧
        stepPivot steps' k = stepPivot steps orig) ∧
      (∀ a b (he : StepEdge steps' a b),
        ∃ a₀ b₀, ∃ he₀ : StepEdge steps a₀ b₀,
          (steps'[a]'he.left_lt).clause.toFinset = (steps[a₀]'he₀.left_lt).clause.toFinset ∧
          (steps'[b]'he.right_lt).clause.toFinset = (steps[b₀]'he₀.right_lt).clause.toFinset ∧
          stepPivot steps' b = stepPivot steps b₀) := by
  classical
  have hex : ∃ m, ∃ hm : m < steps.length, (steps[m]'hm).clause = [] := ⟨k₀, hk₀, hnil⟩
  let m := Nat.find hex
  have hm_spec : ∃ hm : m < steps.length, (steps[m]'hm).clause = [] := Nat.find_spec hex
  have hm_lt : m < steps.length := hm_spec.1
  have hm_nil : (steps[m]'hm_lt).clause = [] := hm_spec.2
  have hm_min : ∀ j (hj : j < m), (steps[j]'(hj.trans hm_lt)).clause ≠ [] := by
    intro j hj hjeq
    exact Nat.find_min hex hj ⟨hj.trans hm_lt, hjeq⟩
  let pref := steps.take (m + 1)
  have hpref_len : pref.length = m + 1 := List.length_take_of_le (Nat.succ_le_of_lt hm_lt)
  have hpref_dag : IsResDAG φ pref := h.take (m + 1)
  let kept : List ℕ :=
    (List.range pref.length).filter fun k =>
      decide (∀ j < k, (pref.getD j ⟨[], .init⟩).clause.toFinset ≠
        (pref.getD k ⟨[], .init⟩).clause.toFinset)
  let canon (i : ℕ) : ℕ :=
    kept.findIdx fun k =>
      decide ((pref.getD k ⟨[], .init⟩).clause.toFinset =
        (pref.getD i ⟨[], .init⟩).clause.toFinset)
  have hkept_mem : ∀ k, k ∈ kept ↔ k < pref.length ∧
      ∀ j < k, (pref.getD j ⟨[], .init⟩).clause.toFinset ≠
        (pref.getD k ⟨[], .init⟩).clause.toFinset := by
    intro k; simp [kept]
  have hkept_sorted : kept.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hkept_nodup : kept.Nodup := hkept_sorted.imp fun hlt => ne_of_lt hlt
  have hkept_lt : ∀ {a b} (ha : a < kept.length) (hb : b < kept.length),
      a < b → kept[a] < kept[b] := fun {a b} ha hb hab =>
    List.pairwise_iff_getElem.1 hkept_sorted a b ha hb hab
  have hgetD_eq : ∀ {i} (hi : i < pref.length), pref.getD i ⟨[], .init⟩ = pref[i] := by
    intro i hi; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hcanon : ∀ i (hi : i < pref.length),
      ∃ (hci : canon i < kept.length) (hle : kept[canon i] ≤ i),
        (pref[kept[canon i]]'(Nat.lt_of_le_of_lt hle hi)).clause.toFinset =
          pref[i].clause.toFinset := by
    intro i hi
    have hex_first : ∃ j, j ≤ i ∧
        (pref.getD j ⟨[], .init⟩).clause.toFinset = (pref.getD i ⟨[], .init⟩).clause.toFinset :=
      ⟨i, le_rfl, rfl⟩
    let j₀ := Nat.find hex_first
    have hj₀ := Nat.find_spec hex_first
    have hj₀_lt : j₀ < pref.length := Nat.lt_of_le_of_lt hj₀.1 hi
    have hj₀_kept : j₀ ∈ kept := by
      refine (hkept_mem j₀).2 ⟨hj₀_lt, fun j hj heq => ?_⟩
      exact Nat.find_min hex_first hj ⟨hj.le.trans hj₀.1, heq.trans hj₀.2⟩
    have hex_pred : ∃ k ∈ kept, decide ((pref.getD k ⟨[], .init⟩).clause.toFinset =
        (pref.getD i ⟨[], .init⟩).clause.toFinset) = true :=
      ⟨j₀, hj₀_kept, decide_eq_true hj₀.2⟩
    have hci : canon i < kept.length := List.findIdx_lt_length.2 hex_pred
    have hpred : (pref.getD kept[canon i] ⟨[], .init⟩).clause.toFinset =
        (pref.getD i ⟨[], .init⟩).clause.toFinset :=
      of_decide_eq_true (List.findIdx_getElem (w := hci))
    have hmem_k := (hkept_mem kept[canon i]).1 (List.getElem_mem hci)
    have hle : kept[canon i] ≤ i := by
      by_contra hgt
      have hilt : i < kept[canon i] := Nat.lt_of_not_ge hgt
      exact hmem_k.2 i hilt hpred.symm
    refine ⟨hci, hle, ?_⟩
    rw [← hgetD_eq (Nat.lt_of_le_of_lt hle hi), ← hgetD_eq hi]
    exact hpred
  have hcanon_lt_of_lt : ∀ {a : ℕ} (ha : a < kept.length) {i : ℕ} (hi : i < kept[a]),
      canon i < a := by
    intro a ha i hi
    have hka_lt : kept[a] < pref.length := ((hkept_mem kept[a]).1 (List.getElem_mem ha)).1
    obtain ⟨hci, hle, _⟩ := hcanon i (hi.trans hka_lt)
    by_contra hge
    have hale : a ≤ canon i := Nat.le_of_not_lt hge
    have hkle : kept[a] ≤ kept[canon i] := by
      rcases eq_or_lt_of_le hale with heq | hlt
      · simp [heq]
      · exact Nat.le_of_lt (hkept_lt ha hci hlt)
    omega
  let steps' : List (ResStep V) := kept.map fun k =>
    match pref[k]? with
    | some s =>
      match s.just with
      | .init => ⟨s.clause, .init⟩
      | .resolve i j x => ⟨s.clause, .resolve (canon i) (canon j) x⟩
    | none => ⟨[], .init⟩
  have hlen' : steps'.length = kept.length := List.length_map _
  have hlen_le : steps'.length ≤ steps.length := by
    rw [hlen']
    calc kept.length ≤ pref.length := (List.length_filter_le _ _).trans (by simp)
      _ = m + 1 := hpref_len
      _ ≤ steps.length := Nat.succ_le_of_lt hm_lt
  have hm_kept : m ∈ kept := by
    refine (hkept_mem m).2 ⟨by omega, fun j hj heq => ?_⟩
    have hj_lt : j < pref.length := by omega
    rw [hgetD_eq hj_lt, hgetD_eq (show m < pref.length by omega)] at heq
    have hmj : (pref[m]'(by omega)).clause = [] := by
      simp [pref, List.getElem_take, hm_nil]
    rw [hmj, List.toFinset_nil, List.toFinset_eq_empty_iff] at heq
    have hjs : (steps[j]'(hj.trans hm_lt)).clause = [] := by
      simpa [pref, List.getElem_take] using heq
    exact hm_min j hj hjs
  have hkept_pos : 0 < kept.length := List.length_pos_of_mem hm_kept
  have hkept_last : kept[kept.length - 1]'(Nat.sub_lt hkept_pos Nat.one_pos) = m := by
    have hlast_lt : kept.length - 1 < kept.length := Nat.sub_lt hkept_pos Nat.one_pos
    have hle1 : kept[kept.length - 1]'hlast_lt ≤ m := by
      have := ((hkept_mem (kept[kept.length - 1]'hlast_lt)).1 (List.getElem_mem hlast_lt)).1
      omega
    have hidx_le : kept.idxOf m ≤ kept.length - 1 :=
      Nat.le_sub_one_of_lt (List.idxOf_lt_length_iff.2 hm_kept)
    have hle2 : m ≤ kept[kept.length - 1]'hlast_lt := by
      rcases eq_or_lt_of_le hidx_le with heq | hlt
      · exact le_of_eq (calc m = kept[kept.idxOf m]'(List.idxOf_lt_length_iff.2 hm_kept) :=
              (List.getElem_idxOf _).symm
          _ = kept[kept.length - 1]'hlast_lt := by congr 1)
      · have := hkept_lt (List.idxOf_lt_length_iff.2 hm_kept) hlast_lt hlt
        rw [List.getElem_idxOf] at this
        exact Nat.le_of_lt this
    exact le_antisymm hle1 hle2
  have hstep'_get : ∀ k (hk : k < steps'.length),
      ∃ (hk' : kept[k]'(hlen' ▸ hk) < pref.length),
        steps'[k].clause = pref[kept[k]'(hlen' ▸ hk)].clause ∧
        (pref[kept[k]'(hlen' ▸ hk)].just = .init → steps'[k].just = .init) ∧
        (∀ i j x, pref[kept[k]'(hlen' ▸ hk)].just = .resolve i j x →
          steps'[k].just = .resolve (canon i) (canon j) x) := by
    intro k hk
    have hkk : k < kept.length := hlen' ▸ hk
    have hk' : kept[k]'hkk < pref.length := ((hkept_mem _).1 (List.getElem_mem hkk)).1
    refine ⟨hk', ?_, ?_, ?_⟩
    · simp only [steps', List.getElem_map, List.getElem?_eq_getElem hk']
      cases pref[kept[k]].just <;> rfl
    · intro hinit
      simp only [steps', List.getElem_map, List.getElem?_eq_getElem hk', hinit]
    · intro i j x hres
      simp only [steps', List.getElem_map, List.getElem?_eq_getElem hk', hres]
  have hdag' : IsResDAG φ steps' := by
    intro k hk
    have hkk : k < kept.length := hlen' ▸ hk
    obtain ⟨hk', hcl, hinit, hres⟩ := hstep'_get k hk
    obtain ⟨_, hval⟩ := hpref_dag (kept[k]'hkk) hk'
    refine ⟨hk, ?_⟩
    cases hj : pref[kept[k]'hkk].just with
    | init =>
      rw [hinit hj, hcl]
      simpa [hj] using hval
    | resolve i j x =>
      rw [hres i j x hj, hcl]
      rw [hj] at hval
      obtain ⟨hi, hjk, hresolv⟩ := hval
      have hci : canon i < k := hcanon_lt_of_lt hkk hi
      have hcj : canon j < k := hcanon_lt_of_lt hkk hjk
      refine ⟨hci, hcj, ?_⟩
      obtain ⟨_, hcl_i, _, _⟩ := hstep'_get (canon i) (hci.trans hk)
      obtain ⟨_, hcl_j, _, _⟩ := hstep'_get (canon j) (hcj.trans hk)
      obtain ⟨_, hle_i, hfin_i⟩ := hcanon i (hi.trans hk')
      obtain ⟨_, hle_j, hfin_j⟩ := hcanon j (hjk.trans hk')
      have hset_i : Clause.SetEq steps'[canon i].clause pref[i].clause := by
        rw [Clause.setEq_iff_toFinset_eq, hcl_i]; exact hfin_i
      have hset_j : Clause.SetEq steps'[canon j].clause pref[j].clause := by
        rw [Clause.setEq_iff_toFinset_eq, hcl_j]; exact hfin_j
      refine ⟨(hset_i _).2 hresolv.1, fun h => hresolv.2.1 ((hset_i _).1 h),
        (hset_j _).2 hresolv.2.2.1, fun h => hresolv.2.2.2.1 ((hset_j _).1 h), fun l => ?_⟩
      rw [hresolv.2.2.2.2 l, hset_i l, hset_j l]
  have hdist' : ∀ a b (ha : a < steps'.length) (hb : b < steps'.length),
      Clause.SetEq steps'[a].clause steps'[b].clause → a = b := by
    intro a b ha hb hset
    have haa : a < kept.length := hlen' ▸ ha
    have hbb : b < kept.length := hlen' ▸ hb
    obtain ⟨ha', hcla, _, _⟩ := hstep'_get a ha
    obtain ⟨hb', hclb, _, _⟩ := hstep'_get b hb
    rw [Clause.setEq_iff_toFinset_eq, hcla, hclb] at hset
    rcases lt_trichotomy a b with hlt | heq | hgt
    · have hkl := hkept_lt haa hbb hlt
      have hmem := (hkept_mem kept[b]).1 (List.getElem_mem hbb)
      exact absurd (by rw [hgetD_eq ha', hgetD_eq hb']; exact hset) (hmem.2 kept[a] hkl)
    · exact heq
    · have hkl := hkept_lt hbb haa hgt
      have hmem := (hkept_mem kept[a]).1 (List.getElem_mem haa)
      exact absurd (by rw [hgetD_eq hb', hgetD_eq ha']; exact hset.symm) (hmem.2 kept[b] hkl)
  have hlast' : (steps'[steps'.length - 1]'(Nat.sub_lt (hlen'.symm ▸ hkept_pos) Nat.one_pos)).clause
      = [] := by
    have hlt' : steps'.length - 1 < steps'.length :=
      Nat.sub_lt (hlen'.symm ▸ hkept_pos) Nat.one_pos
    obtain ⟨_, hcl, _, _⟩ := hstep'_get (steps'.length - 1) hlt'
    rw [hcl]
    have hidx : kept[steps'.length - 1]'(hlen' ▸ hlt') = m := by simpa [hlen'] using hkept_last
    simp [pref, List.getElem_take, hidx, hm_nil]
  refine ⟨steps', ⟨⟨hdag', hdist'⟩, hlen'.symm ▸ hkept_pos, hlast'⟩, hlen_le, ?_, ?_⟩
  · intro k hk
    have hkk : k < kept.length := hlen' ▸ hk
    obtain ⟨hk', hcl, hinit, hres⟩ := hstep'_get k hk
    have horig : kept[k]'hkk < steps.length := by omega
    refine ⟨kept[k]'hkk, horig, ?_, ?_⟩
    · simpa [pref, List.getElem_take] using hcl
    · rw [stepPivot_eq_just_pivot hk, stepPivot_eq_just_pivot horig]
      cases hj : pref[kept[k]'hkk].just with
      | init =>
        rw [hinit hj]
        have hj' : steps[kept[k]'hkk].just = .init := by simpa [pref, List.getElem_take] using hj
        rw [hj']
      | resolve i j x =>
        rw [hres i j x hj]
        have hj' : steps[kept[k]'hkk].just = .resolve i j x := by
          simpa [pref, List.getElem_take] using hj
        rw [hj']; rfl
  · intro a b he
    obtain ⟨hab, hb, j', x, hjb | hjb⟩ := he
    · have hbb : b < kept.length := hlen' ▸ hb
      have haa : a < kept.length := hab.trans hbb
      obtain ⟨hb', hclb, hinitb, hresb⟩ := hstep'_get b hb
      obtain ⟨ha', hcla, _, _⟩ := hstep'_get a (hab.trans hb)
      cases hj : pref[kept[b]'hbb].just with
      | init => rw [hinitb hj] at hjb; cases hjb
      | resolve i j y =>
        rw [hresb i j y hj] at hjb
        injection hjb with haeq _ hxeq
        subst hxeq
        obtain ⟨_, hval⟩ := hpref_dag (kept[b]'hbb) hb'
        rw [hj] at hval
        obtain ⟨hi, _, -⟩ := hval
        obtain ⟨_, _, hfin_i⟩ := hcanon i (hi.trans hb')
        have horig_b : kept[b]'hbb < steps.length := by omega
        have hj_steps : steps[kept[b]'hbb].just = .resolve i j y := by
          simpa [pref, List.getElem_take] using hj
        refine ⟨i, kept[b]'hbb, ⟨hi, horig_b, j, y, Or.inl hj_steps⟩, ?_, ?_, ?_⟩
        · rw [hcla]
          have h1 : pref[kept[a]'haa].clause.toFinset = pref[i].clause.toFinset := by
            simpa [haeq] using hfin_i
          simpa [pref, List.getElem_take] using h1
        · simpa [pref, List.getElem_take] using congrArg List.toFinset hclb
        · rw [stepPivot_eq_just_pivot hb, stepPivot_eq_just_pivot horig_b,
            hresb i j y hj, hj_steps]; rfl
    · have hbb : b < kept.length := hlen' ▸ hb
      have haa : a < kept.length := hab.trans hbb
      obtain ⟨hb', hclb, hinitb, hresb⟩ := hstep'_get b hb
      obtain ⟨ha', hcla, _, _⟩ := hstep'_get a (hab.trans hb)
      cases hj : pref[kept[b]'hbb].just with
      | init => rw [hinitb hj] at hjb; cases hjb
      | resolve i j y =>
        rw [hresb i j y hj] at hjb
        injection hjb with _ haeq hxeq
        subst hxeq
        obtain ⟨_, hval⟩ := hpref_dag (kept[b]'hbb) hb'
        rw [hj] at hval
        obtain ⟨_, hjk, -⟩ := hval
        obtain ⟨_, _, hfin_j⟩ := hcanon j (hjk.trans hb')
        have horig_b : kept[b]'hbb < steps.length := by omega
        have hj_steps : steps[kept[b]'hbb].just = .resolve i j y := by
          simpa [pref, List.getElem_take] using hj
        refine ⟨j, kept[b]'hbb, ⟨hjk, horig_b, i, y, Or.inr hj_steps⟩, ?_, ?_, ?_⟩
        · rw [hcla]
          have h1 : pref[kept[a]'haa].clause.toFinset = pref[j].clause.toFinset := by
            simpa [haeq] using hfin_j
          simpa [pref, List.getElem_take] using h1
        · simpa [pref, List.getElem_take] using congrArg List.toFinset hclb
        · rw [stepPivot_eq_just_pivot hb, stepPivot_eq_just_pivot horig_b,
            hresb i j y hj, hj_steps]; rfl

end Derivations

end CslibFrontier.Logics.Propositional.Resolution
