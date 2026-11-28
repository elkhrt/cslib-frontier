module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Function
import Mathlib.Data.Fintype.Sum

/-!
# Multi-valued decomposable negation normal form (DNNF) circuits

Multi-valued decomposable negation normal form (DNNF) circuits over arbitrary variable index types
`ι` and domains `D`, extending Boolean NNF circuits with domain-valued assignment literals `x ↦ a`
and constant empty (`∅`) and unit (`{ε}`) inputs.

## Main definitions

* `CslibFrontier.Computability.Circuit.NNF.MVDNNF`, `MVDNNF.Gate`: DAG-ranked multi-valued NNF
  circuits over conjunction (`and`) and disjunction (`or`) gates.
* `CslibFrontier.Computability.Circuit.NNF.MVDNNF.eval`, `MVDNNF.toFun`, `MVDNNF.Represents`,
  `MVDNNF.captured`: Boolean evaluation and inductive partial-assignment semantics.
* `CslibFrontier.Computability.Circuit.NNF.MVDNNF.vars`, `MVDNNF.IsDecomposable`,
  `MVDNNF.IsStandard`, `MVDNNF.IsSmooth`: variable scope, decomposability, constant-freeness, and
  smoothness.
* `CslibFrontier.Computability.Circuit.NNF.MVDNNF.project`: existential projection onto a variable
  subset without size increase.

## Main results

* `CslibFrontier.Computability.Circuit.NNF.MVDNNF.eval_eq_true_iff_exists_captured`: equivalence
  between Boolean gate evaluation and inductive partial-assignment semantics.
* `CslibFrontier.Computability.Circuit.NNF.MVDNNF.standard_satisfiable`: every constant-free
  decomposable multi-valued DNNF accepts at least one assignment.
* `CslibFrontier.Computability.Circuit.NNF.MVDNNF.eliminate_constants`: bottom-up elimination of
  empty and unit constant inputs preserving decomposability and not increasing size.
* `CslibFrontier.Computability.Circuit.NNF.MVDNNF.project_represents`: projection of a decomposable
  multi-valued DNNF preserves decomposability and size while representing the projected relation.
-/

public section

namespace CslibFrontier.Computability.Circuit.NNF

open Finset

/-- Projection of a relation `S ⊆ (U → D)` onto a variable subset `Y ⊆ U`. -/
@[expose] def proj {U D : Type*} (Y : Set U) (S : Set (U → D)) : Set (Y → D) :=
  Y.domRestrict '' S

/-- Membership in `proj Y S`. -/
theorem mem_proj_iff {U D : Type*} {Y : Set U} {S : Set (U → D)} {α : Y → D} :
    α ∈ proj Y S ↔ ∃ β ∈ S, Y.domRestrict β = α := Iff.rfl


/-! ### Multi-valued DNNF circuits -/

/-- A gate of a multi-valued negation normal form circuit over variables `ι` and domain `D`,
with children among the nodes `N`, allowing generalized `∅` (`empty`) and `{ε}` (`eps`) inputs. -/
inductive MVDNNF.Gate (ι D N : Type*) where
  /-- Assignment input `x ↦ a`. -/
  | lit (i : ι) (a : D)
  /-- Empty input `∅` accepting no assignments. -/
  | empty
  /-- Unit input `{ε}` accepting every assignment. -/
  | eps
  /-- Conjunction (`×`) gate. -/
  | and (l r : N)
  /-- Disjunction (`∪`) gate. -/
  | or (l r : N)
  deriving DecidableEq

/-- A multi-valued circuit over `×` and `∪` on nodes `N`, with a rank strictly decreasing from
every inner gate to its children so the circuit is a DAG. -/
structure MVDNNF (ι D N : Type*) where
  /-- The gate at each node. -/
  gate : N → MVDNNF.Gate ι D N
  /-- Topological rank decreasing along edges. -/
  rank : N → ℕ
  /-- Both children of an `and` gate have strictly smaller rank. -/
  and_lt : ∀ v l r, gate v = .and l r → rank l < rank v ∧ rank r < rank v
  /-- Both children of an `or` gate have strictly smaller rank. -/
  or_lt : ∀ v l r, gate v = .or l r → rank l < rank v ∧ rank r < rank v
  /-- The output gate. -/
  root : N

namespace MVDNNF

variable {ι D N α : Type*} (C : MVDNNF ι D N)

/-- Bottom-up fold on a circuit bounded by rank `< k`. -/
@[expose] def foldBelow (lit : ι → D → α) (empty eps : α) (and or : α → α → α) :
    (k : ℕ) → (v : N) → C.rank v < k → α
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, v, h =>
    match hg : C.gate v with
    | .lit i a => lit i a
    | .empty => empty
    | .eps => eps
    | .and l r =>
      and (foldBelow lit empty eps and or k l
            (Nat.lt_of_lt_of_le (C.and_lt v l r hg).1 (Nat.le_of_lt_succ h)))
          (foldBelow lit empty eps and or k r
            (Nat.lt_of_lt_of_le (C.and_lt v l r hg).2 (Nat.le_of_lt_succ h)))
    | .or l r =>
      or (foldBelow lit empty eps and or k l
            (Nat.lt_of_lt_of_le (C.or_lt v l r hg).1 (Nat.le_of_lt_succ h)))
         (foldBelow lit empty eps and or k r
            (Nat.lt_of_lt_of_le (C.or_lt v l r hg).2 (Nat.le_of_lt_succ h)))

/-- Bottom-up fold of a multi-valued circuit at a node `v`. -/
@[expose] def fold (lit : ι → D → α) (empty eps : α) (and or : α → α → α) (v : N) : α :=
  C.foldBelow lit empty eps and or (C.rank v + 1) v (Nat.lt_succ_self _)

/-- `foldBelow` is independent of the rank upper bound `k`. -/
theorem foldBelow_congr (lit : ι → D → α) (empty eps : α) (and or : α → α → α) :
    ∀ (k k' : ℕ) (v : N) (h : C.rank v < k) (h' : C.rank v < k'),
      C.foldBelow lit empty eps and or k v h = C.foldBelow lit empty eps and or k' v h'
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h' => absurd h' (Nat.not_lt_zero _)
  | k + 1, k' + 1, v, h, h' => by
    simp only [foldBelow]
    split <;> first | rfl | (congr 1 <;> apply foldBelow_congr)

/-- Unfolding equation for `MVDNNF.fold`. -/
theorem fold_eq (lit : ι → D → α) (empty eps : α) (and or : α → α → α) (v : N) :
    C.fold lit empty eps and or v =
      match C.gate v with
      | .lit i a => lit i a
      | .empty => empty
      | .eps => eps
      | .and l r =>
          and (C.fold lit empty eps and or l) (C.fold lit empty eps and or r)
      | .or l r =>
          or (C.fold lit empty eps and or l) (C.fold lit empty eps and or r) := by
  conv_lhs => rw [fold, foldBelow]
  split <;> rename_i heq <;> simp only [heq] <;> congr 1 <;> apply foldBelow_congr

/-- Well-founded induction on nodes of `C` ordered by `C.rank`. -/
theorem induction_on {C : MVDNNF ι D N} {P : N → Prop}
    (h : ∀ v, (∀ u, C.rank u < C.rank v → P u) → P v) (v : N) : P v := by
  obtain ⟨n, hn⟩ : ∃ n, C.rank v = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih => exact h v fun u hu => ih (C.rank u) (hn ▸ hu) u rfl

/-- Boolean evaluation of a node `v` on an assignment `x : ι → D`. -/
def eval [DecidableEq D] (x : ι → D) : N → Bool :=
  C.fold (fun i a => decide (x i = a)) false true (· && ·) (· || ·)

/-- The Boolean function computed at the output gate `C.root`. -/
@[expose] def toFun [DecidableEq D] (x : ι → D) : Bool :=
  C.eval x C.root

/-- The size of a circuit on a finite node set `N`: its number of nodes. -/
@[expose] def size (C : MVDNNF ι D N) [Fintype N] : ℕ :=
  C.rank C.root * 0 + Fintype.card N

/-- `C.size` equals `Fintype.card N`. -/
@[simp] theorem size_eq_card (C : MVDNNF ι D N) [Fintype N] :
    C.size = Fintype.card N := by
  simp [size]

/-- A circuit `C` represents a constraint solution set `S ⊆ (ι → D)`. -/
@[expose] def Represents [DecidableEq D] (C : MVDNNF ι D N) (S : Set (ι → D)) : Prop :=
  ∀ x : ι → D, C.toFun x = true ↔ x ∈ S

/-- A circuit is *standard* if it contains no generalized `∅` or `{ε}` inputs. -/
@[expose] def IsStandard (C : MVDNNF ι D N) : Prop :=
  ∀ v : N, C.gate v ≠ .empty ∧ C.gate v ≠ .eps

section EvalSimps

variable {C} [DecidableEq D]

/-- Evaluation at a literal gate `x ↦ a`. -/
theorem eval_lit {x : ι → D} {v : N} {i : ι} {a : D} (h : C.gate v = .lit i a) :
    C.eval x v = decide (x i = a) := by
  rw [eval, fold_eq, h]

/-- Evaluation at an `empty` gate. -/
theorem eval_empty {x : ι → D} {v : N} (h : C.gate v = .empty) :
    C.eval x v = false := by
  rw [eval, fold_eq, h]

/-- Evaluation at an `eps` gate. -/
theorem eval_eps {x : ι → D} {v : N} (h : C.gate v = .eps) :
    C.eval x v = true := by
  rw [eval, fold_eq, h]

/-- Evaluation at an `and` gate. -/
theorem eval_and {x : ι → D} {v l r : N} (h : C.gate v = .and l r) :
    C.eval x v = (C.eval x l && C.eval x r) := by
  rw [eval, fold_eq, h]

/-- Evaluation at an `or` gate. -/
theorem eval_or {x : ι → D} {v l r : N} (h : C.gate v = .or l r) :
    C.eval x v = (C.eval x l || C.eval x r) := by
  rw [eval, fold_eq, h]

end EvalSimps

section Vars

variable [DecidableEq ι]

/-- The set of variables appearing in literal inputs below node `v`. -/
def vars (C : MVDNNF ι D N) : N → Finset ι :=
  C.fold (fun i _ => {i}) ∅ ∅ (· ∪ ·) (· ∪ ·)

variable {C}

/-- Variables of a literal gate. -/
theorem vars_lit {v : N} {i : ι} {a : D} (h : C.gate v = .lit i a) :
    C.vars v = {i} := by
  rw [vars, fold_eq, h]

/-- Variables of an `empty` gate. -/
theorem vars_empty {v : N} (h : C.gate v = .empty) :
    C.vars v = ∅ := by
  rw [vars, fold_eq, h]

/-- Variables of an `eps` gate. -/
theorem vars_eps {v : N} (h : C.gate v = .eps) :
    C.vars v = ∅ := by
  rw [vars, fold_eq, h]

/-- Variables of an `and` gate. -/
theorem vars_and {v l r : N} (h : C.gate v = .and l r) :
    C.vars v = C.vars l ∪ C.vars r := by
  rw [vars, fold_eq, h]

/-- Variables of an `or` gate. -/
theorem vars_or {v l r : N} (h : C.gate v = .or l r) :
    C.vars v = C.vars l ∪ C.vars r := by
  rw [vars, fold_eq, h]

/-- Locality: `C.eval x v` depends only on the variables in `C.vars v`. -/
theorem eval_congr [DecidableEq D] {x y : ι → D} (v : N) (h : ∀ i ∈ C.vars v, x i = y i) :
    C.eval x v = C.eval y v := by
  induction v using induction_on with
  | h v ih =>
    cases hg : C.gate v with
    | lit i a =>
      rw [eval_lit hg, eval_lit hg, h i (by rw [vars_lit hg]; exact mem_singleton_self i)]
    | empty => rw [eval_empty hg, eval_empty hg]
    | eps => rw [eval_eps hg, eval_eps hg]
    | and l r =>
      have hlt := C.and_lt v l r hg
      rw [eval_and hg, eval_and hg,
        ih l hlt.1 fun i hi => h i (vars_and hg ▸ mem_union_left _ hi),
        ih r hlt.2 fun i hi => h i (vars_and hg ▸ mem_union_right _ hi)]
    | or l r =>
      have hlt := C.or_lt v l r hg
      rw [eval_or hg, eval_or hg,
        ih l hlt.1 fun i hi => h i (vars_or hg ▸ mem_union_left _ hi),
        ih r hlt.2 fun i hi => h i (vars_or hg ▸ mem_union_right _ hi)]

variable (C) in
/-- A circuit is *decomposable* (a DNNF) if every `and` gate has children with disjoint
variable sets. -/
@[expose] def IsDecomposable : Prop :=
  ∀ v l r, C.gate v = .and l r → Disjoint (C.vars l) (C.vars r)

variable (C) in
/-- A circuit is *smooth* on variable set `X` if `C.vars C.root = X` and every `or` gate has
children with identical variable sets. -/
@[expose] def IsSmooth (X : Finset ι) : Prop :=
  C.vars C.root = X ∧ ∀ v l r, C.gate v = .or l r → C.vars l = C.vars r

/-- Inductive partial-assignment semantics `S(v)` of a multi-valued NNF node: a set of partial
assignments
`ι → Option D` captured inductively by node `v`. -/
def captured (C : MVDNNF ι D N) : N → Set (ι → Option D) :=
  C.fold
    (fun i a => { fun j => if j = i then some a else none })
    ∅
    { fun _ => none }
    (fun S₁ S₂ => { c | ∃ β₁ ∈ S₁, ∃ β₂ ∈ S₂, ∀ j, c j = (β₁ j).or (β₂ j) })
    (· ∪ ·)

/-- Every partial assignment in `C.captured v` is supported inside `C.vars v`. -/
theorem captured_support_subset {v : N} {β : ι → Option D} (hβ : β ∈ C.captured v) {j : ι}
    (hj : β j ≠ none) : j ∈ C.vars v := by
  induction v using induction_on generalizing β with
  | h v ih =>
    rw [captured, fold_eq] at hβ
    cases hg : C.gate v with
    | lit i a =>
      rw [hg] at hβ
      simp only [Set.mem_singleton_iff] at hβ
      subst hβ
      by_cases hji : j = i
      · subst hji; rw [vars_lit hg]; exact mem_singleton_self j
      · simp [hji] at hj
    | empty =>
      rw [hg] at hβ; exact hβ.elim
    | eps =>
      rw [hg] at hβ
      simp only [Set.mem_singleton_iff] at hβ
      subst hβ; exact absurd rfl hj
    | and l r =>
      rw [hg] at hβ
      obtain ⟨β₁, hβ₁, β₂, hβ₂, hcomb⟩ := hβ
      have hlt := C.and_lt v l r hg
      rw [vars_and hg]
      have hj' := hcomb j
      cases h1 : β₁ j with
      | none =>
        rw [h1, Option.none_or] at hj'
        exact mem_union_right _ (ih r hlt.2 hβ₂ (hj' ▸ hj))
      | some d =>
        exact mem_union_left _ (ih l hlt.1 hβ₁ (by simp [h1]))
    | or l r =>
      rw [hg] at hβ
      have hlt := C.or_lt v l r hg
      rw [vars_or hg]
      rcases hβ with h₁ | h₂
      · exact mem_union_left _ (ih l hlt.1 h₁ hj)
      · exact mem_union_right _ (ih r hlt.2 h₂ hj)

/-- Equivalence of Boolean evaluation `C.eval x v = true` with the paper's inductive
partial-assignment semantics: for any decomposable circuit `C`, `C.eval x v = true` iff `x`
extends some partial assignment `β ∈ C.captured v`. -/
theorem eval_eq_true_iff_exists_captured [DecidableEq D] (hC : C.IsDecomposable) (x : ι → D)
    (v : N) :
    C.eval x v = true ↔ ∃ β ∈ C.captured v, ∀ j d, β j = some d → x j = d := by
  induction v using induction_on with
  | h v ih =>
    cases hg : C.gate v with
    | lit i a =>
      rw [eval_lit hg, captured, fold_eq, hg]
      simp only [decide_eq_true_eq, Set.mem_singleton_iff, exists_eq_left]
      constructor
      · intro h j d hjd
        by_cases hji : j = i
        · subst hji; simp only [ite_true, Option.some.injEq] at hjd; exact h.trans hjd
        · simp [hji] at hjd
      · intro h
        exact h i a (by simp)
    | empty =>
      rw [eval_empty hg, captured, fold_eq, hg]
      simp
    | eps =>
      rw [eval_eps hg, captured, fold_eq, hg]
      simp
    | and l r =>
      have hlt := C.and_lt v l r hg
      have hdisj := hC v l r hg
      have hcap : C.captured v =
          { c | ∃ β₁ ∈ C.captured l, ∃ β₂ ∈ C.captured r, ∀ j, c j = (β₁ j).or (β₂ j) } := by
        rw [captured, fold_eq, hg]
      rw [eval_and hg, Bool.and_eq_true, ih l hlt.1, ih r hlt.2, hcap]
      constructor
      · rintro ⟨⟨β₁, hβ₁, hx₁⟩, ⟨β₂, hβ₂, hx₂⟩⟩
        refine ⟨fun j => (β₁ j).or (β₂ j), ⟨β₁, hβ₁, β₂, hβ₂, fun _ => rfl⟩, fun j d hjd => ?_⟩
        cases h1 : β₁ j with
        | none =>
          simp only [h1, Option.none_or] at hjd
          exact hx₂ j d hjd
        | some d₁ =>
          simp only [h1, Option.some_or, Option.some.injEq] at hjd
          exact (hx₁ j d₁ h1).trans hjd
      · rintro ⟨β, ⟨β₁, hβ₁, β₂, hβ₂, hcomb⟩, hx⟩
        refine ⟨⟨β₁, hβ₁, fun j d h1 => ?_⟩, ⟨β₂, hβ₂, fun j d h2 => ?_⟩⟩
        · exact hx j d (by rw [hcomb j, h1]; rfl)
        · have h1none : β₁ j = none := by
            by_contra hne
            have hjL := captured_support_subset hβ₁ hne
            have hjR := captured_support_subset hβ₂ (by rw [h2]; exact Option.some_ne_none _)
            exact Finset.disjoint_left.mp hdisj hjL hjR
          exact hx j d (by rw [hcomb j, h1none, Option.none_or, h2])
    | or l r =>
      have hlt := C.or_lt v l r hg
      have hcap : C.captured v = C.captured l ∪ C.captured r := by
        rw [captured, fold_eq, hg]
      rw [eval_or hg, Bool.or_eq_true, ih l hlt.1, ih r hlt.2, hcap]
      constructor
      · rintro (⟨β, hβ, hx⟩ | ⟨β, hβ, hx⟩)
        · exact ⟨β, Or.inl hβ, hx⟩
        · exact ⟨β, Or.inr hβ, hx⟩
      · rintro ⟨β, hβ | hβ, hx⟩
        · exact Or.inl ⟨β, hβ, hx⟩
        · exact Or.inr ⟨β, hβ, hx⟩

/-- Every standard (constant-free) decomposable DNNF accepts at least one assignment (so no
standard DNNF can represent the empty relation `∅`). -/
theorem standard_satisfiable [DecidableEq D]
    (hC : C.IsDecomposable) (hstd : C.IsStandard) :
    ∃ x : ι → D, C.toFun x = true := by
  have haux : ∀ v : N, ∃ x : ι → D, C.eval x v = true := by
    intro v
    induction v using induction_on with
    | h v ih =>
      cases hg : C.gate v with
      | lit i a =>
        exact ⟨fun _ => a, by rw [eval_lit hg]; simp⟩
      | empty => exact absurd hg (hstd v).1
      | eps => exact absurd hg (hstd v).2
      | and l r =>
        have hlt := C.and_lt v l r hg
        obtain ⟨x₁, hx₁⟩ := ih l hlt.1
        obtain ⟨x₂, hx₂⟩ := ih r hlt.2
        refine ⟨fun i => if i ∈ C.vars l then x₁ i else x₂ i, ?_⟩
        rw [eval_and hg, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · rw [C.eval_congr l (x := fun i => if i ∈ C.vars l then x₁ i else x₂ i) (y := x₁)
            fun i hi => by simp [hi]]
          exact hx₁
        · rw [C.eval_congr r (x := fun i => if i ∈ C.vars l then x₁ i else x₂ i) (y := x₂)
            fun i hi => by
              have hnot : i ∉ C.vars l := Finset.disjoint_right.mp (hC v l r hg) hi
              simp [hnot]]
          exact hx₂
      | or l r =>
        have hlt := C.or_lt v l r hg
        obtain ⟨x₁, hx₁⟩ := ih l hlt.1
        exact ⟨x₁, by rw [eval_or hg, hx₁]; rfl⟩
  exact haux C.root

/-! ### Eliminating empty and unit constant inputs -/

/-- Classification outcome of eliminating `∅` and `{ε}` inputs at a node: either identically
false (`constEmpty`), identically true (`constEps`), or equivalent to a standard node `u`. -/
private inductive ElimVal (N : Type*) where
  | constEmpty
  | constEps
  | keep (u : N)

/-- Bottom-up elimination of `∅` and `{ε}` inputs: every
decomposable DNNF `C` on `N` is either identically false (represents `∅`), identically true
(accepts all assignments), or equivalent to a standard decomposable DNNF on the same node set `N`
(hence of size `≤ C.size`, with reachable non-constant gates). -/
theorem eliminate_constants [DecidableEq D] (hC : C.IsDecomposable) :
    (∀ x, C.toFun x = false) ∨
    (∀ x, C.toFun x = true) ∨
    ∃ C' : MVDNNF ι D N, C'.IsDecomposable ∧ C'.IsStandard ∧ ∀ x, C'.toFun x = C.toFun x := by
  classical
  -- Classify every node bottom-up as `0` (empty), `1` (eps), or `2` (non-trivial).
  let status : N → Fin 3 :=
    C.fold (fun _ _ => 2) 0 1
      (fun a b => if a = 0 ∨ b = 0 then 0 else if a = 1 then b else if b = 1 then a else 2)
      (fun a b => if a = 1 ∨ b = 1 then 1 else if a = 0 then b else if b = 0 then a else 2)
  have hstatus_eq : ∀ v, status v = match C.gate v with
      | .lit _ _ => 2
      | .empty => 0
      | .eps => 1
      | .and l r =>
          if status l = 0 ∨ status r = 0 then 0
          else if status l = 1 then status r
          else if status r = 1 then status l else 2
      | .or l r =>
          if status l = 1 ∨ status r = 1 then 1
          else if status l = 0 then status r
          else if status r = 0 then status l else 2 :=
    fun v => C.fold_eq _ _ _ _ _ v
  have hstatus0 : ∀ v, status v = 0 → ∀ x, C.eval x v = false := by
    intro v
    induction v using induction_on with
    | h v ih =>
      intro hv x
      rw [hstatus_eq] at hv
      cases hg : C.gate v with
      | lit _ _ => simp only [hg] at hv; exact absurd hv (by decide)
      | empty => exact eval_empty hg
      | eps => simp only [hg] at hv; exact absurd hv (by decide)
      | and l r =>
        simp only [hg] at hv
        have hlt := C.and_lt v l r hg
        rw [eval_and hg]
        split_ifs at hv with h1 h2 h3
        · rcases h1 with hl | hr
          · rw [ih l hlt.1 hl x]; rfl
          · rw [ih r hlt.2 hr x, Bool.and_false]
        · rw [ih r hlt.2 hv x, Bool.and_false]
        · rw [ih l hlt.1 hv x]; rfl
        · exact absurd hv (by decide)
      | or l r =>
        simp only [hg] at hv
        have hlt := C.or_lt v l r hg
        rw [eval_or hg]
        split_ifs at hv with h1 h2 h3
        · exact absurd hv (by decide)
        · rw [ih l hlt.1 h2 x, ih r hlt.2 hv x]; rfl
        · rw [ih l hlt.1 hv x, ih r hlt.2 h3 x]; rfl
        · exact absurd hv (by decide)
  have hstatus1 : ∀ v, status v = 1 → ∀ x, C.eval x v = true := by
    intro v
    induction v using induction_on with
    | h v ih =>
      intro hv x
      rw [hstatus_eq] at hv
      cases hg : C.gate v with
      | lit _ _ => simp only [hg] at hv; exact absurd hv (by decide)
      | empty => simp only [hg] at hv; exact absurd hv (by decide)
      | eps => exact eval_eps hg
      | and l r =>
        simp only [hg] at hv
        have hlt := C.and_lt v l r hg
        rw [eval_and hg]
        split_ifs at hv with h1 h2 h3
        · exact absurd hv (by decide)
        · rw [ih l hlt.1 h2 x, ih r hlt.2 hv x]; rfl
        · rw [ih l hlt.1 hv x, ih r hlt.2 h3 x]; rfl
        · exact absurd hv (by decide)
      | or l r =>
        simp only [hg] at hv
        have hlt := C.or_lt v l r hg
        rw [eval_or hg]
        split_ifs at hv with h1 h2 h3
        · rcases h1 with hl | hr
          · rw [ih l hlt.1 hl x]; rfl
          · rw [ih r hlt.2 hr x, Bool.or_true]
        · rw [ih r hlt.2 hv x, Bool.or_true]
        · rw [ih l hlt.1 hv x]; rfl
        · exact absurd hv (by decide)
  -- Check the status of `C.root`.
  by_cases h0 : status C.root = 0
  · exact Or.inl (hstatus0 C.root h0)
  by_cases h1 : status C.root = 1
  · exact Or.inr (Or.inl (hstatus1 C.root h1))
  have hroot2 : status C.root = 2 := by omega
  -- Find a literal gate to serve as a dummy replacement for unreachable dead nodes.
  have hexLit : ∀ v, status v = 2 → ∃ i a, ∃ u : N, C.gate u = .lit i a := by
    intro v
    induction v using induction_on with
    | h v ih =>
      intro hv
      rw [hstatus_eq] at hv
      cases hg : C.gate v with
      | lit i a => exact ⟨i, a, v, hg⟩
      | empty => simp only [hg] at hv; exact absurd hv (by decide)
      | eps => simp only [hg] at hv; exact absurd hv (by decide)
      | and l r =>
        simp only [hg] at hv
        have hlt := C.and_lt v l r hg
        split_ifs at hv with h1' h2' h3'
        · exact absurd hv (by decide)
        · exact ih r hlt.2 hv
        · exact ih l hlt.1 hv
        · exact ih l hlt.1 (by omega)
      | or l r =>
        simp only [hg] at hv
        have hlt := C.or_lt v l r hg
        split_ifs at hv with h1' h2' h3'
        · exact absurd hv (by decide)
        · exact ih r hlt.2 hv
        · exact ih l hlt.1 hv
        · exact ih l hlt.1 (by omega)
  obtain ⟨i₀, a₀, _, _⟩ := hexLit C.root hroot2
  -- Resolve each status-2 node to its surviving canonical gate by following bypassed children.
  let resolve : (k : ℕ) → (v : N) → C.rank v < k → N :=
    Nat.rec (fun _ h => absurd h (Nat.not_lt_zero _)) fun k ih v h =>
      match hg : C.gate v with
      | .and l r =>
        if status l = 1 then ih r (Nat.lt_of_lt_of_le (C.and_lt v l r hg).2 (Nat.le_of_lt_succ h))
        else if status r = 1 then
          ih l (Nat.lt_of_lt_of_le (C.and_lt v l r hg).1 (Nat.le_of_lt_succ h))
        else v
      | .or l r =>
        if status l = 0 then ih r (Nat.lt_of_lt_of_le (C.or_lt v l r hg).2 (Nat.le_of_lt_succ h))
        else if status r = 0 then
          ih l (Nat.lt_of_lt_of_le (C.or_lt v l r hg).1 (Nat.le_of_lt_succ h))
        else v
      | _ => v
  let target (v : N) : N := resolve (C.rank v + 1) v (Nat.lt_succ_self _)
  have hres_congr : ∀ k k' v (h : C.rank v < k) (h' : C.rank v < k'),
      resolve k v h = resolve k' v h' := by
    intro k
    induction k with
    | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      intro k'
      cases k' with
      | zero => intro _ _ h'; exact absurd h' (Nat.not_lt_zero _)
      | succ k' =>
        intro v h h'
        dsimp only [resolve]
        split
        · split_ifs <;> first | rfl | apply ih
        · split_ifs <;> first | rfl | apply ih
        · rfl
  have htarget_eq : ∀ v, target v =
      match C.gate v with
      | .and l r =>
        if status l = 1 then target r else if status r = 1 then target l else v
      | .or l r =>
        if status l = 0 then target r else if status r = 0 then target l else v
      | _ => v := by
    intro v
    have hstep : ∀ (k : ℕ) (v : N) (h : C.rank v < k + 1),
        resolve (k + 1) v h =
          match C.gate v with
          | .and l r =>
            if status l = 1 then target r else if status r = 1 then target l else v
          | .or l r =>
            if status l = 0 then target r else if status r = 0 then target l else v
          | _ => v := by
      intro k v h
      change (match hg : C.gate v with
        | .and l r =>
          if status l = 1 then
            resolve k r (Nat.lt_of_lt_of_le (C.and_lt v l r hg).2 (Nat.le_of_lt_succ h))
          else if status r = 1 then
            resolve k l (Nat.lt_of_lt_of_le (C.and_lt v l r hg).1 (Nat.le_of_lt_succ h))
          else v
        | .or l r =>
          if status l = 0 then
            resolve k r (Nat.lt_of_lt_of_le (C.or_lt v l r hg).2 (Nat.le_of_lt_succ h))
          else if status r = 0 then
            resolve k l (Nat.lt_of_lt_of_le (C.or_lt v l r hg).1 (Nat.le_of_lt_succ h))
          else v
        | _ => v) = _
      split
      · rename_i l r heq
        simp only [heq]
        split_ifs
        · exact hres_congr k (C.rank r + 1) r _ (Nat.lt_succ_self _)
        · exact hres_congr k (C.rank l + 1) l _ (Nat.lt_succ_self _)
        · rfl
      · rename_i l r heq
        simp only [heq]
        split_ifs
        · exact hres_congr k (C.rank r + 1) r _ (Nat.lt_succ_self _)
        · exact hres_congr k (C.rank l + 1) l _ (Nat.lt_succ_self _)
        · rfl
      · rename_i hna hno
        cases hg : C.gate v with
        | lit _ _ | empty | eps => rfl
        | and l r => exact absurd hg (hna l r)
        | or l r => exact absurd hg (hno l r)
    exact hstep (C.rank v) v (Nat.lt_succ_self _)
  -- Key properties of `target v` for every node `v` with `status v = 2`.
  have htarget_props : ∀ v, status v = 2 →
      C.rank (target v) ≤ C.rank v ∧
      status (target v) = 2 ∧
      C.vars (target v) ⊆ C.vars v ∧
      (∀ x, C.eval x (target v) = C.eval x v) ∧
      (match C.gate (target v) with
        | .lit _ _ => True
        | .and l r => status l = 2 ∧ status r = 2
        | .or l r => status l = 2 ∧ status r = 2
        | _ => False) := by
    intro v
    induction v using induction_on with
    | h v ih =>
      intro hv
      have hst := hstatus_eq v
      rw [hv] at hst
      rw [htarget_eq v]
      cases hg : C.gate v with
      | lit i a =>
        simp [hg, hv]
      | empty => simp only [hg] at hst; exact absurd hst (by decide)
      | eps => simp only [hg] at hst; exact absurd hst (by decide)
      | and l r =>
        simp only [hg] at hst ⊢
        have hlt := C.and_lt v l r hg
        split_ifs at hst with h0' h1l h1r
        · exact absurd hst (by decide)
        · rw [ite_eq_left h1l]
          have hr2 : status r = 2 := hst.symm
          obtain ⟨hrk, hst', hvar, hev, hgt⟩ := ih r hlt.2 hr2
          refine ⟨hrk.trans hlt.2.le, hst', hvar.trans (vars_and hg ▸ subset_union_right),
            fun x => ?_, hgt⟩
          rw [hev x, eval_and hg, hstatus1 l h1l x, Bool.true_and]
        · rw [ite_eq_right h1l, ite_eq_left h1r]
          have hl2 : status l = 2 := hst.symm
          obtain ⟨hrk, hst', hvar, hev, hgt⟩ := ih l hlt.1 hl2
          refine ⟨hrk.trans hlt.1.le, hst', hvar.trans (vars_and hg ▸ subset_union_left),
            fun x => ?_, hgt⟩
          rw [hev x, eval_and hg, hstatus1 r h1r x, Bool.and_true]
        · rw [ite_eq_right h1l, ite_eq_right h1r]
          have hl2 : status l = 2 := by omega
          have hr2 : status r = 2 := by omega
          exact ⟨le_rfl, hv, subset_rfl, fun _ => rfl, by simp [hg, hl2, hr2]⟩
      | or l r =>
        simp only [hg] at hst ⊢
        have hlt := C.or_lt v l r hg
        split_ifs at hst with h1' h0l h0r
        · exact absurd hst (by decide)
        · rw [ite_eq_left h0l]
          have hr2 : status r = 2 := hst.symm
          obtain ⟨hrk, hst', hvar, hev, hgt⟩ := ih r hlt.2 hr2
          refine ⟨hrk.trans hlt.2.le, hst', hvar.trans (vars_or hg ▸ subset_union_right),
            fun x => ?_, hgt⟩
          rw [hev x, eval_or hg, hstatus0 l h0l x, Bool.false_or]
        · rw [ite_eq_right h0l, ite_eq_left h0r]
          have hl2 : status l = 2 := hst.symm
          obtain ⟨hrk, hst', hvar, hev, hgt⟩ := ih l hlt.1 hl2
          refine ⟨hrk.trans hlt.1.le, hst', hvar.trans (vars_or hg ▸ subset_union_left),
            fun x => ?_, hgt⟩
          rw [hev x, eval_or hg, hstatus0 r h0r x, Bool.or_false]
        · rw [ite_eq_right h0l, ite_eq_right h0r]
          have hl2 : status l = 2 := by omega
          have hr2 : status r = 2 := by omega
          exact ⟨le_rfl, hv, subset_rfl, fun _ => rfl, by simp [hg, hl2, hr2]⟩
  -- Build the standard circuit `C'` by replacing children with `target` and dead nodes by `lit i₀
  -- a₀`.
  let newGate (v : N) : Gate ι D N :=
    if status v = 2 then
      match C.gate (target v) with
      | .lit i a => .lit i a
      | .and l r => .and (target l) (target r)
      | .or l r => .or (target l) (target r)
      | _ => .lit i₀ a₀
    else .lit i₀ a₀
  let C' : MVDNNF ι D N :=
    { gate := newGate
      rank := C.rank
      and_lt := fun v l r hg => by
        by_cases hv : status v = 2
        · simp only [newGate, hv, ite_true] at hg
          obtain ⟨hrk, -, -, -, hgt⟩ := htarget_props v hv
          cases htv : C.gate (target v) with
          | and l₀ r₀ =>
            simp only [htv] at hg hgt
            injection hg with hl hr
            subst hl; subst hr
            have hlt := C.and_lt (target v) l₀ r₀ htv
            exact ⟨(htarget_props l₀ hgt.1).1.trans_lt (hlt.1.trans_le hrk),
              (htarget_props r₀ hgt.2).1.trans_lt (hlt.2.trans_le hrk)⟩
          | lit _ _ | empty | eps | or _ _ => simp only [htv] at hg; cases hg
        · simp only [newGate, hv, ite_false] at hg; cases hg
      or_lt := fun v l r hg => by
        by_cases hv : status v = 2
        · simp only [newGate, hv, ite_true] at hg
          obtain ⟨hrk, -, -, -, hgt⟩ := htarget_props v hv
          cases htv : C.gate (target v) with
          | or l₀ r₀ =>
            simp only [htv] at hg hgt
            injection hg with hl hr
            subst hl; subst hr
            have hlt := C.or_lt (target v) l₀ r₀ htv
            exact ⟨(htarget_props l₀ hgt.1).1.trans_lt (hlt.1.trans_le hrk),
              (htarget_props r₀ hgt.2).1.trans_lt (hlt.2.trans_le hrk)⟩
          | lit _ _ | empty | eps | and _ _ => simp only [htv] at hg; cases hg
        · simp only [newGate, hv, ite_false] at hg; cases hg
      root := target C.root }
  have htarget_idem : ∀ v, status v = 2 → target (target v) = target v := by
    intro v hv
    have hgtv := (htarget_props v hv).2.2.2.2
    rw [htarget_eq]
    cases hg' : C.gate (target v) with
    | lit _ _ => rfl
    | empty | eps => simp only [hg'] at hgtv
    | and a b =>
      simp only [hg'] at hgtv ⊢
      rw [ite_eq_right (by omega : status a ≠ 1), ite_eq_right (by omega : status b ≠ 1)]
    | or a b =>
      simp only [hg'] at hgtv ⊢
      rw [ite_eq_right (by omega : status a ≠ 0), ite_eq_right (by omega : status b ≠ 0)]
  have hC'vars : ∀ v, status v = 2 → C'.vars v ⊆ C.vars (target v) := by
    intro v
    induction v using induction_on with
    | h v ih =>
      intro hv
      obtain ⟨hrk, -, -, -, hgt⟩ := htarget_props v hv
      have hgv : C'.gate v =
          match C.gate (target v) with
          | .lit i a => .lit i a
          | .and l r => .and (target l) (target r)
          | .or l r => .or (target l) (target r)
          | _ => .lit i₀ a₀ := by
        simp [C', newGate, hv]
      cases htv : C.gate (target v) with
      | lit i a =>
        rw [htv] at hgv
        rw [vars_lit hgv, vars_lit htv]
      | empty | eps => rw [htv] at hgt; exact hgt.elim
      | and l₀ r₀ =>
        rw [htv] at hgv hgt
        have hlt := C.and_lt (target v) l₀ r₀ htv
        have htl_st := (htarget_props l₀ hgt.1).2.1
        have htr_st := (htarget_props r₀ hgt.2).2.1
        have htl_rk : C.rank (target l₀) < C.rank v :=
          (htarget_props l₀ hgt.1).1.trans_lt (hlt.1.trans_le hrk)
        have htr_rk : C.rank (target r₀) < C.rank v :=
          (htarget_props r₀ hgt.2).1.trans_lt (hlt.2.trans_le hrk)
        rw [vars_and hgv, vars_and htv]
        exact union_subset_union
          ((ih (target l₀) htl_rk htl_st).trans
            (by rw [htarget_idem l₀ hgt.1]; exact (htarget_props l₀ hgt.1).2.2.1))
          ((ih (target r₀) htr_rk htr_st).trans
            (by rw [htarget_idem r₀ hgt.2]; exact (htarget_props r₀ hgt.2).2.2.1))
      | or l₀ r₀ =>
        rw [htv] at hgv hgt
        have hlt := C.or_lt (target v) l₀ r₀ htv
        have htl_st := (htarget_props l₀ hgt.1).2.1
        have htr_st := (htarget_props r₀ hgt.2).2.1
        have htl_rk : C.rank (target l₀) < C.rank v :=
          (htarget_props l₀ hgt.1).1.trans_lt (hlt.1.trans_le hrk)
        have htr_rk : C.rank (target r₀) < C.rank v :=
          (htarget_props r₀ hgt.2).1.trans_lt (hlt.2.trans_le hrk)
        rw [vars_or hgv, vars_or htv]
        exact union_subset_union
          ((ih (target l₀) htl_rk htl_st).trans
            (by rw [htarget_idem l₀ hgt.1]; exact (htarget_props l₀ hgt.1).2.2.1))
          ((ih (target r₀) htr_rk htr_st).trans
            (by rw [htarget_idem r₀ hgt.2]; exact (htarget_props r₀ hgt.2).2.2.1))
  have hC'eval : ∀ v, status v = 2 → ∀ x, C'.eval x v = C.eval x (target v) := by
    intro v
    induction v using induction_on with
    | h v ih =>
      intro hv x
      obtain ⟨hrk, -, -, -, hgt⟩ := htarget_props v hv
      have hgv : C'.gate v =
          match C.gate (target v) with
          | .lit i a => .lit i a
          | .and l r => .and (target l) (target r)
          | .or l r => .or (target l) (target r)
          | _ => .lit i₀ a₀ := by
        simp [C', newGate, hv]
      cases htv : C.gate (target v) with
      | lit i a =>
        rw [htv] at hgv
        rw [eval_lit hgv, eval_lit htv]
      | empty | eps => rw [htv] at hgt; exact hgt.elim
      | and l₀ r₀ =>
        rw [htv] at hgv hgt
        have hlt := C.and_lt (target v) l₀ r₀ htv
        have htl_st := (htarget_props l₀ hgt.1).2.1
        have htr_st := (htarget_props r₀ hgt.2).2.1
        have htl_rk : C.rank (target l₀) < C.rank v :=
          (htarget_props l₀ hgt.1).1.trans_lt (hlt.1.trans_le hrk)
        have htr_rk : C.rank (target r₀) < C.rank v :=
          (htarget_props r₀ hgt.2).1.trans_lt (hlt.2.trans_le hrk)
        rw [eval_and hgv, eval_and htv, ih (target l₀) htl_rk htl_st x,
          ih (target r₀) htr_rk htr_st x, htarget_idem l₀ hgt.1, htarget_idem r₀ hgt.2,
          (htarget_props l₀ hgt.1).2.2.2.1 x, (htarget_props r₀ hgt.2).2.2.2.1 x]
      | or l₀ r₀ =>
        rw [htv] at hgv hgt
        have hlt := C.or_lt (target v) l₀ r₀ htv
        have htl_st := (htarget_props l₀ hgt.1).2.1
        have htr_st := (htarget_props r₀ hgt.2).2.1
        have htl_rk : C.rank (target l₀) < C.rank v :=
          (htarget_props l₀ hgt.1).1.trans_lt (hlt.1.trans_le hrk)
        have htr_rk : C.rank (target r₀) < C.rank v :=
          (htarget_props r₀ hgt.2).1.trans_lt (hlt.2.trans_le hrk)
        rw [eval_or hgv, eval_or htv, ih (target l₀) htl_rk htl_st x,
          ih (target r₀) htr_rk htr_st x, htarget_idem l₀ hgt.1, htarget_idem r₀ hgt.2,
          (htarget_props l₀ hgt.1).2.2.2.1 x, (htarget_props r₀ hgt.2).2.2.2.1 x]
  refine Or.inr (Or.inr ⟨C', ?_, ?_, ?_⟩)
  · intro v l r hg
    by_cases hv : status v = 2
    · simp only [C', newGate, hv, ite_true] at hg
      obtain ⟨-, -, -, -, hgt⟩ := htarget_props v hv
      cases htv : C.gate (target v) with
      | and l₀ r₀ =>
        simp only [htv] at hg hgt
        injection hg with hl hr
        subst hl; subst hr
        have htl_st := (htarget_props l₀ hgt.1).2.1
        have htr_st := (htarget_props r₀ hgt.2).2.1
        have hsubL : C'.vars (target l₀) ⊆ C.vars l₀ :=
          (hC'vars _ htl_st).trans
            (by rw [htarget_idem l₀ hgt.1]; exact (htarget_props l₀ hgt.1).2.2.1)
        have hsubR : C'.vars (target r₀) ⊆ C.vars r₀ :=
          (hC'vars _ htr_st).trans
            (by rw [htarget_idem r₀ hgt.2]; exact (htarget_props r₀ hgt.2).2.2.1)
        exact (hC (target v) l₀ r₀ htv).mono hsubL hsubR
      | lit _ _ | empty | eps | or _ _ => simp only [htv] at hg; cases hg
    · simp only [C', newGate, hv, ite_false] at hg; cases hg
  · intro v
    dsimp only [C', newGate]
    split_ifs with hv
    · cases C.gate (target v) <;> simp
    · simp
  · intro x
    have hr_st := (htarget_props C.root hroot2).2.1
    rw [toFun, show C'.root = target C.root from rfl, hC'eval _ hr_st x,
      htarget_idem C.root hroot2, (htarget_props C.root hroot2).2.2.2.1 x, toFun]

/-! ### Projection of decomposable multi-valued NNF circuits -/

/-- Projecting a decomposable multi-valued NNF circuit `C` onto a variable
subset `Y : Finset ι` by replacing every literal on `i ∉ Y` with `{ε}` yields a decomposable
DNNF on the exact same node set `N` (hence of size `= C.size`) representing `proj Y S`. -/
def project (C : MVDNNF ι D N) (Y : Finset ι) : MVDNNF Y D N where
  gate v :=
    match C.gate v with
    | .lit i a => if h : i ∈ Y then .lit ⟨i, h⟩ a else .eps
    | .empty => .empty
    | .eps => .eps
    | .and l r => .and l r
    | .or l r => .or l r
  rank := C.rank
  and_lt v l r hg := by
    cases hcv : C.gate v with
    | and l' r' =>
      simp only [hcv] at hg
      rcases Gate.and.inj hg with ⟨rfl, rfl⟩
      exact C.and_lt v l' r' hcv
    | lit i a =>
      simp only [hcv] at hg
      split_ifs at hg
    | empty | eps | or _ _ => simp only [hcv] at hg; cases hg
  or_lt v l r hg := by
    cases hcv : C.gate v with
    | or l' r' =>
      simp only [hcv] at hg
      rcases Gate.or.inj hg with ⟨rfl, rfl⟩
      exact C.or_lt v l' r' hcv
    | lit i a =>
      simp only [hcv] at hg
      split_ifs at hg
    | empty | eps | and _ _ => simp only [hcv] at hg; cases hg
  root := C.root

/-- Variables of `(C.project Y).vars v` map into `C.vars v`. -/
theorem vars_project_subset (C : MVDNNF ι D N) (Y : Finset ι) (v : N) :
    ((C.project Y).vars v).image Subtype.val ⊆ C.vars v := by
  induction v using induction_on with
  | h v ih =>
    cases hg : C.gate v with
    | lit i a =>
      by_cases hi : i ∈ Y
      · have hg' : (C.project Y).gate v = .lit ⟨i, hi⟩ a := by simp [project, hg, hi]
        rw [vars_lit hg', vars_lit hg]
        simp
      · have hg' : (C.project Y).gate v = .eps := by simp [project, hg, hi]
        rw [vars_eps hg']
        simp
    | empty =>
      have hg' : (C.project Y).gate v = .empty := by simp [project, hg]
      rw [vars_empty hg']; simp
    | eps =>
      have hg' : (C.project Y).gate v = .eps := by simp [project, hg]
      rw [vars_eps hg']; simp
    | and l r =>
      have hg' : (C.project Y).gate v = .and l r := by simp [project, hg]
      have hlt := C.and_lt v l r hg
      rw [vars_and hg', vars_and hg, image_union]
      exact union_subset_union (ih l hlt.1) (ih r hlt.2)
    | or l r =>
      have hg' : (C.project Y).gate v = .or l r := by simp [project, hg]
      have hlt := C.or_lt v l r hg
      rw [vars_or hg', vars_or hg, image_union]
      exact union_subset_union (ih l hlt.1) (ih r hlt.2)

/-- Projection preserves decomposability. -/
theorem isDecomposable_project (hC : C.IsDecomposable) (Y : Finset ι) :
    (C.project Y).IsDecomposable := by
  intro v l r hg
  cases hcv : C.gate v with
  | and l' r' =>
    simp only [project, hcv] at hg
    rcases Gate.and.inj hg with ⟨rfl, rfl⟩
    rw [Finset.disjoint_left]
    intro y hyL hyR
    exact Finset.disjoint_left.mp (hC v l' r' hcv)
      (vars_project_subset C Y l' (mem_image_of_mem _ hyL))
      (vars_project_subset C Y r' (mem_image_of_mem _ hyR))
  | lit i a =>
    simp only [project, hcv] at hg
    split_ifs at hg
  | empty | eps | or _ _ =>
    simp only [project, hcv] at hg; cases hg

/-- Correctness of `MVDNNF.project`: over a nonempty domain `D`,
`(C.project Y).eval α v = true` iff `α` extends to some `β : ι → D` with `C.eval β v = true`. -/
theorem eval_project_eq_true_iff [DecidableEq D] [Nonempty D]
    (hC : C.IsDecomposable) (Y : Finset ι) (α : Y → D) (v : N) :
    (C.project Y).eval α v = true ↔
      ∃ β : ι → D, (Y : Set ι).domRestrict β = α ∧ C.eval β v = true := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  induction v using induction_on with
  | h v ih =>
    cases hg : C.gate v with
    | lit i a =>
      by_cases hi : i ∈ Y
      · have hg' : (C.project Y).gate v = .lit ⟨i, hi⟩ a := by simp [project, hg, hi]
        rw [eval_lit hg', decide_eq_true_eq]
        constructor
        · intro h
          refine ⟨fun j => if hj : j ∈ Y then α ⟨j, hj⟩ else d₀, ?_, ?_⟩
          · funext ⟨j, hj⟩; simp [Set.domRestrict_apply, Finset.mem_coe.mp hj]
          · rw [eval_lit hg]; simp [hi, h]
        · rintro ⟨β, hβ, hev⟩
          rw [eval_lit hg, decide_eq_true_eq] at hev
          have := congrFun hβ ⟨i, hi⟩
          exact this.symm.trans hev
      · have hg' : (C.project Y).gate v = .eps := by simp [project, hg, hi]
        rw [eval_eps hg']
        simp only [true_iff]
        refine ⟨fun j => if hj : j ∈ Y then α ⟨j, hj⟩ else a, ?_, ?_⟩
        · funext ⟨j, hj⟩; simp [Set.domRestrict_apply, Finset.mem_coe.mp hj]
        · rw [eval_lit hg]; simp [hi]
    | empty =>
      have hg' : (C.project Y).gate v = .empty := by simp [project, hg]
      rw [eval_empty hg']
      simp [eval_empty hg]
    | eps =>
      have hg' : (C.project Y).gate v = .eps := by simp [project, hg]
      rw [eval_eps hg']
      simp only [true_iff]
      exact ⟨fun j => if hj : j ∈ Y then α ⟨j, hj⟩ else d₀,
        funext fun ⟨j, hj⟩ => by simp [Set.domRestrict_apply, Finset.mem_coe.mp hj], eval_eps hg⟩
    | and l r =>
      have hg' : (C.project Y).gate v = .and l r := by simp [project, hg]
      have hlt := C.and_lt v l r hg
      have hdisj := hC v l r hg
      rw [eval_and hg', Bool.and_eq_true, ih l hlt.1, ih r hlt.2]
      constructor
      · rintro ⟨⟨β₁, hβ₁, hev₁⟩, ⟨β₂, hβ₂, hev₂⟩⟩
        let β : ι → D := fun j => if j ∈ C.vars l then β₁ j else β₂ j
        refine ⟨β, ?_, ?_⟩
        · funext ⟨j, hj⟩
          simp only [Set.domRestrict_apply, β]
          split_ifs
          · exact congrFun hβ₁ ⟨j, hj⟩
          · exact congrFun hβ₂ ⟨j, hj⟩
        · rw [eval_and hg, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · rw [C.eval_congr l (x := β) (y := β₁) fun j hj => by simp [β, hj]]
            exact hev₁
          · rw [C.eval_congr r (x := β) (y := β₂) fun j hj => by
              have hnot : j ∉ C.vars l := Finset.disjoint_right.mp hdisj hj
              simp [β, hnot]]
            exact hev₂
      · rintro ⟨β, hβ, hev⟩
        rw [eval_and hg, Bool.and_eq_true] at hev
        exact ⟨⟨β, hβ, hev.1⟩, ⟨β, hβ, hev.2⟩⟩
    | or l r =>
      have hg' : (C.project Y).gate v = .or l r := by simp [project, hg]
      have hlt := C.or_lt v l r hg
      rw [eval_or hg', Bool.or_eq_true, ih l hlt.1, ih r hlt.2]
      constructor
      · rintro (⟨β, hβ, hev⟩ | ⟨β, hβ, hev⟩)
        · exact ⟨β, hβ, by rw [eval_or hg, hev]; rfl⟩
        · exact ⟨β, hβ, by rw [eval_or hg, hev, Bool.or_true]⟩
      · rintro ⟨β, hβ, hev⟩
        rw [eval_or hg, Bool.or_eq_true] at hev
        rcases hev with h | h
        · exact Or.inl ⟨β, hβ, h⟩
        · exact Or.inr ⟨β, hβ, h⟩

/-- `MVDNNF.project` represents `proj Y S` with exact size `C.size`. -/
theorem project_represents [DecidableEq D] [Nonempty D] [Fintype N]
    (hC : C.IsDecomposable) {S : Set (ι → D)} (hrep : C.Represents S) (Y : Finset ι) :
    (C.project Y).IsDecomposable ∧
      (C.project Y).Represents (proj (Y : Set ι) S) ∧
      (C.project Y).size = C.size := by
  refine ⟨isDecomposable_project hC Y, fun α => ?_, rfl⟩
  rw [toFun, show (C.project Y).root = C.root from rfl, eval_project_eq_true_iff hC Y α C.root,
    mem_proj_iff]
  constructor
  · rintro ⟨β, hβ, hev⟩
    exact ⟨β, (hrep β).mp hev, hβ⟩
  · rintro ⟨β, hβS, hβ⟩
    exact ⟨β, hβ, (hrep β).mpr hβS⟩

end Vars

end MVDNNF

end CslibFrontier.Computability.Circuit.NNF
