module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort

/-!
# Multi-Valued Query Trees and Partial Assignments

This module defines multi-valued decision trees (`QueryTree`) and partial assignments
(`PartialAssignment`) over arbitrary finite input alphabets, together with evaluation, depth,
execution paths, monadic composition (`bind`), query substitution (`substitute`), path-aware
relabeling (`relabelByPath`), restriction by a partial assignment (`restrict`), and full-input
enumeration (`ofFunction`).

-/

public section

namespace CslibFrontier.Computability.Complexity.BlackBoxTFNP

/-! ### Partial Assignments -/

/-- A partial assignment on coordinates `ι` over alphabet `σ`, with `none` representing `*`. -/
abbrev PartialAssignment (ι σ : Type*) : Type _ :=
  ι → Option σ

namespace PartialAssignment

variable {ι σ : Type*}

/-- The empty partial assignment leaving every coordinate unassigned (`*`). -/
@[expose] def empty : PartialAssignment ι σ :=
  fun _ ↦ none

/-- The total partial assignment determined by an input `x`. -/
@[expose] def ofInput (x : ι → σ) : PartialAssignment ι σ :=
  fun i ↦ some (x i)

/-- The finite set of non-`*` coordinates of a partial assignment. -/
def support [Fintype ι] (ρ : PartialAssignment ι σ) : Finset ι :=
  Finset.univ.filter fun i ↦ (ρ i).isSome

/-- The size `|ρ|` of a partial assignment: the number of non-`*` coordinates. -/
def size [Fintype ι] (ρ : PartialAssignment ι σ) : ℕ :=
  ρ.support.card

/-- The set of unassigned (`*`) coordinates of a partial assignment. -/
def freeCoords [Fintype ι] (ρ : PartialAssignment ι σ) : Finset ι :=
  Finset.univ.filter fun i ↦ ρ i = none

/-- An input `x` extends a partial assignment `ρ` (`x ⊐ ρ`) if they agree on all non-`*`
positions of `ρ`. -/
def Extends (x : ι → σ) (ρ : PartialAssignment ι σ) : Prop :=
  ∀ i a, ρ i = some a → x i = a

/-- Partial assignment `ρ₁` extends `ρ₂` (`ρ₁ ⊐ ρ₂`) if they agree on all non-`*`
positions of `ρ₂`. -/
def ExtendsPA (ρ₁ ρ₂ : PartialAssignment ι σ) : Prop :=
  ∀ i a, ρ₂ i = some a → ρ₁ i = some a

/-- Two partial assignments are consistent if some input extends both. -/
def Consistent (ρ₁ ρ₂ : PartialAssignment ι σ) : Prop :=
  ∃ x : ι → σ, Extends x ρ₁ ∧ Extends x ρ₂

/-- Two partial assignments are consistent relative to a set of inputs `X` if some input in `X`
extends both. -/
def ConsistentOn (X : Set (ι → σ)) (ρ₁ ρ₂ : PartialAssignment ι σ) : Prop :=
  ∃ x ∈ X, Extends x ρ₁ ∧ Extends x ρ₂

theorem extends_iff {x : ι → σ} {ρ : PartialAssignment ι σ} :
    Extends x ρ ↔ ∀ i a, ρ i = some a → x i = a :=
  Iff.rfl

theorem extendsPA_iff {ρ₁ ρ₂ : PartialAssignment ι σ} :
    ExtendsPA ρ₁ ρ₂ ↔ ∀ i a, ρ₂ i = some a → ρ₁ i = some a :=
  Iff.rfl

theorem consistent_iff {ρ₁ ρ₂ : PartialAssignment ι σ} :
    Consistent ρ₁ ρ₂ ↔ ∃ x : ι → σ, Extends x ρ₁ ∧ Extends x ρ₂ :=
  Iff.rfl

theorem consistentOn_iff {X : Set (ι → σ)} {ρ₁ ρ₂ : PartialAssignment ι σ} :
    ConsistentOn X ρ₁ ρ₂ ↔ ∃ x ∈ X, Extends x ρ₁ ∧ Extends x ρ₂ :=
  Iff.rfl

/-- Left-biased overlay of two partial assignments. -/
@[expose] def union (ρ₁ ρ₂ : PartialAssignment ι σ) : PartialAssignment ι σ :=
  fun i ↦ (ρ₁ i).or (ρ₂ i)

theorem union_apply (ρ₁ ρ₂ : PartialAssignment ι σ) (i : ι) :
    (union ρ₁ ρ₂) i = (ρ₁ i).or (ρ₂ i) :=
  rfl

@[simp] theorem empty_apply (i : ι) : (empty : PartialAssignment ι σ) i = none :=
  rfl

@[simp] theorem ofInput_apply (x : ι → σ) (i : ι) : ofInput x i = some (x i) :=
  rfl

@[simp] theorem mem_support_iff [Fintype ι] {ρ : PartialAssignment ι σ} {i : ι} :
    i ∈ ρ.support ↔ (ρ i).isSome := by
  simp [support]

@[simp] theorem mem_freeCoords_iff [Fintype ι] {ρ : PartialAssignment ι σ} {i : ι} :
    i ∈ ρ.freeCoords ↔ ρ i = none := by
  simp [freeCoords]

theorem size_eq_card_support [Fintype ι] (ρ : PartialAssignment ι σ) :
    ρ.size = ρ.support.card := by
  rfl

@[simp] theorem support_empty [Fintype ι] :
    (empty : PartialAssignment ι σ).support = ∅ := by
  ext i
  simp

@[simp] theorem size_empty [Fintype ι] :
    (empty : PartialAssignment ι σ).size = 0 := by
  simp [size]

theorem support_update_some [Fintype ι] [DecidableEq ι] (ρ : PartialAssignment ι σ)
    (i : ι) (a : σ) :
    PartialAssignment.support (Function.update ρ i (some a)) = insert i ρ.support := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [support]
  · simp [support, hji]

theorem size_update_some_le [Fintype ι] [DecidableEq ι] (ρ : PartialAssignment ι σ)
    (i : ι) (a : σ) :
    PartialAssignment.size (Function.update ρ i (some a)) ≤ ρ.size + 1 := by
  rw [size, support_update_some]
  exact Finset.card_insert_le i ρ.support

theorem size_le_card [Fintype ι] (ρ : PartialAssignment ι σ) :
    ρ.size ≤ Fintype.card ι := by
  simpa [size] using Finset.card_le_univ ρ.support

theorem card_freeCoords_add_size [Fintype ι] (ρ : PartialAssignment ι σ) :
    ρ.freeCoords.card + ρ.size = Fintype.card ι := by
  classical
  have hdisj : Disjoint ρ.freeCoords ρ.support := by
    rw [Finset.disjoint_left]
    intro i hfree hsupp
    rw [mem_freeCoords_iff] at hfree
    rw [mem_support_iff, hfree] at hsupp
    simp at hsupp
  have hunion : ρ.freeCoords ∪ ρ.support = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_freeCoords_iff, mem_support_iff, Finset.mem_univ, iff_true]
    cases h : ρ i <;> simp
  rw [size, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

theorem card_freeCoords [Fintype ι] (ρ : PartialAssignment ι σ) :
    ρ.freeCoords.card = Fintype.card ι - ρ.size := by
  have h := ρ.card_freeCoords_add_size
  omega

theorem extends_empty (x : ι → σ) : Extends x empty := by
  intro i a h
  simp at h

theorem extendsPA_refl (ρ : PartialAssignment ι σ) : ExtendsPA ρ ρ :=
  fun _ _ h ↦ h

theorem extendsPA_empty (ρ : PartialAssignment ι σ) : ExtendsPA ρ empty := by
  intro i a h
  simp at h

theorem extendsPA_trans {ρ₁ ρ₂ ρ₃ : PartialAssignment ι σ}
    (h₁₂ : ExtendsPA ρ₁ ρ₂) (h₂₃ : ExtendsPA ρ₂ ρ₃) : ExtendsPA ρ₁ ρ₃ :=
  fun i a h ↦ h₁₂ i a (h₂₃ i a h)

theorem extends_of_extendsPA {x : ι → σ} {ρ₁ ρ₂ : PartialAssignment ι σ}
    (hx : Extends x ρ₁) (h₁₂ : ExtendsPA ρ₁ ρ₂) : Extends x ρ₂ :=
  fun i a h ↦ hx i a (h₁₂ i a h)

theorem extends_iff_extendsPA_ofInput (x : ι → σ) (ρ : PartialAssignment ι σ) :
    Extends x ρ ↔ ExtendsPA (ofInput x) ρ := by
  constructor
  · intro hx i a h
    simp [hx i a h]
  · intro h i a hρ
    have h' := h i a hρ
    simpa using h'

theorem extendsPA_antisymm {ρ₁ ρ₂ : PartialAssignment ι σ}
    (h₁₂ : ExtendsPA ρ₁ ρ₂) (h₂₁ : ExtendsPA ρ₂ ρ₁) : ρ₁ = ρ₂ := by
  funext i
  cases h1 : ρ₁ i with
  | none =>
    cases h2 : ρ₂ i with
    | none => rfl
    | some a =>
      have := h₁₂ i a h2
      rw [h1] at this
      cases this
  | some a =>
    exact (h₂₁ i a h1).symm

theorem support_subset_of_extendsPA [Fintype ι] {ρ₁ ρ₂ : PartialAssignment ι σ}
    (h : ExtendsPA ρ₁ ρ₂) : ρ₂.support ⊆ ρ₁.support := by
  intro i hi
  rw [mem_support_iff] at hi ⊢
  cases h2 : ρ₂ i with
  | none => simp [h2] at hi
  | some a => simp [h i a h2]

theorem size_le_of_extendsPA [Fintype ι] {ρ₁ ρ₂ : PartialAssignment ι σ}
    (h : ExtendsPA ρ₁ ρ₂) : ρ₂.size ≤ ρ₁.size :=
  Finset.card_le_card (support_subset_of_extendsPA h)

theorem extendsPA_of_extends_of_size_eq [Fintype ι] {x : ι → σ} {ρ₁ ρ₂ : PartialAssignment ι σ}
    (h1 : Extends x ρ₁) (h2 : Extends x ρ₂) (hsub : ρ₂.support ⊆ ρ₁.support) :
    ExtendsPA ρ₁ ρ₂ := by
  intro i a hρ2
  have hi2 : i ∈ ρ₂.support := by simp [hρ2]
  have hi1 : i ∈ ρ₁.support := hsub hi2
  rw [mem_support_iff] at hi1
  cases hρ1 : ρ₁ i with
  | none => simp [hρ1] at hi1
  | some b =>
    have hxa : x i = a := h2 i a hρ2
    have hxb : x i = b := h1 i b hρ1
    rw [← hxb, hxa]

theorem consistentOn_symm {X : Set (ι → σ)} {ρ₁ ρ₂ : PartialAssignment ι σ}
    (h : ConsistentOn X ρ₁ ρ₂) : ConsistentOn X ρ₂ ρ₁ :=
  let ⟨x, hx, h1, h2⟩ := h
  ⟨x, hx, h2, h1⟩

theorem consistentOn_mono {X Y : Set (ι → σ)} {ρ₁ ρ₂ : PartialAssignment ι σ}
    (hXY : X ⊆ Y) (h : ConsistentOn X ρ₁ ρ₂) : ConsistentOn Y ρ₁ ρ₂ :=
  let ⟨x, hx, h1, h2⟩ := h
  ⟨x, hXY hx, h1, h2⟩

theorem consistentOn_of_extendsPA {X : Set (ι → σ)} {ρ₁ ρ₂ ρ₃ : PartialAssignment ι σ}
    (h : ConsistentOn X ρ₁ ρ₂) (h₂₃ : ExtendsPA ρ₂ ρ₃) : ConsistentOn X ρ₁ ρ₃ :=
  let ⟨x, hx, h1, h2⟩ := h
  ⟨x, hx, h1, extends_of_extendsPA h2 h₂₃⟩

theorem union_empty_left (ρ : PartialAssignment ι σ) : union empty ρ = ρ := by
  funext i
  simp [union]

theorem union_empty_right (ρ : PartialAssignment ι σ) : union ρ empty = ρ := by
  funext i
  cases h : ρ i <;> simp [union, h]

theorem extendsPA_union_left (ρ₁ ρ₂ : PartialAssignment ι σ) : ExtendsPA (union ρ₁ ρ₂) ρ₁ := by
  intro i a h
  simp [union, h]

theorem extends_update_some [DecidableEq ι] {x : ι → σ} {ρ : PartialAssignment ι σ}
    (hx : Extends x ρ) (i : ι) : Extends x (Function.update ρ i (some (x i))) := by
  intro j a h
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self, Option.some.injEq] at h
    exact h
  · rw [Function.update_of_ne hji] at h
    exact hx j a h

/-- Order-preserving bijection between `Fin (l - ρ.size)` and the unassigned coordinates of `ρ`. -/
noncomputable def freeCoordEquiv {l : ℕ} (ρ : PartialAssignment (Fin l) σ) :
    Fin (l - ρ.size) ≃ { i : Fin l // ρ i = none } :=
  have hcard : ρ.freeCoords.card = l - ρ.size := by
    simpa [Fintype.card_fin] using ρ.card_freeCoords
  (ρ.freeCoords.orderIsoOfFin hcard).toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_freeCoords_iff)

/-- Substitute an input `x'` on the unassigned coordinates into `ρ`, producing an input in
`Fin l → σ`. -/
noncomputable def subst {l : ℕ} (ρ : PartialAssignment (Fin l) σ)
    (x' : Fin (l - ρ.size) → σ) : Fin l → σ :=
  fun i ↦
    match h : ρ i with
    | some a => a
    | none => x' ((freeCoordEquiv ρ).symm ⟨i, h⟩)

theorem subst_of_some {l : ℕ} (ρ : PartialAssignment (Fin l) σ)
    (x' : Fin (l - ρ.size) → σ) {i : Fin l} {a : σ} (h : ρ i = some a) :
    subst ρ x' i = a := by
  simp only [subst]
  split
  · rename_i b hb
    rw [h] at hb
    exact (Option.some.inj hb).symm
  · rename_i hnone
    rw [h] at hnone
    cases hnone

theorem subst_of_none {l : ℕ} (ρ : PartialAssignment (Fin l) σ)
    (x' : Fin (l - ρ.size) → σ) {i : Fin l} (h : ρ i = none) :
    subst ρ x' i = x' ((freeCoordEquiv ρ).symm ⟨i, h⟩) := by
  simp only [subst]
  split
  · rename_i b hb
    rw [h] at hb
    cases hb
  · rfl

theorem subst_freeCoordEquiv {l : ℕ} (ρ : PartialAssignment (Fin l) σ)
    (x' : Fin (l - ρ.size) → σ) (j : Fin (l - ρ.size)) :
    subst ρ x' (freeCoordEquiv ρ j).val = x' j := by
  rw [subst_of_none ρ x' (freeCoordEquiv ρ j).property]
  simp

theorem extends_subst {l : ℕ} (ρ : PartialAssignment (Fin l) σ)
    (x' : Fin (l - ρ.size) → σ) : Extends (subst ρ x') ρ := by
  intro i a h
  exact subst_of_some ρ x' h

theorem subst_injective {l : ℕ} (ρ : PartialAssignment (Fin l) σ) :
    Function.Injective (subst ρ) := by
  intro x₁ x₂ h
  funext j
  have h' := congrFun h (freeCoordEquiv ρ j).val
  simpa [subst_freeCoordEquiv] using h'

/-- Extract the restriction of an input `x` to the unassigned coordinates of `ρ`. -/
noncomputable def unsubst {l : ℕ} (ρ : PartialAssignment (Fin l) σ)
    (x : Fin l → σ) : Fin (l - ρ.size) → σ :=
  fun j ↦ x (freeCoordEquiv ρ j).val

theorem subst_unsubst {l : ℕ} {ρ : PartialAssignment (Fin l) σ} {x : Fin l → σ}
    (hx : Extends x ρ) : subst ρ (unsubst ρ x) = x := by
  funext i
  cases h : ρ i with
  | some a =>
    rw [subst_of_some ρ _ h]
    exact (hx i a h).symm
  | none =>
    rw [subst_of_none ρ _ h, unsubst]
    simp

theorem unsubst_subst {l : ℕ} (ρ : PartialAssignment (Fin l) σ)
    (x' : Fin (l - ρ.size) → σ) : unsubst ρ (subst ρ x') = x' := by
  funext j
  exact subst_freeCoordEquiv ρ x' j

/-- Equivalence between inputs on the free coordinates of `ρ` and full inputs extending `ρ`. -/
noncomputable def substEquiv {l : ℕ} (ρ : PartialAssignment (Fin l) σ) :
    (Fin (l - ρ.size) → σ) ≃ { x : Fin l → σ // Extends x ρ } where
  toFun x' := ⟨subst ρ x', extends_subst ρ x'⟩
  invFun x := unsubst ρ x.val
  left_inv := unsubst_subst ρ
  right_inv x := Subtype.ext (subst_unsubst x.property)

end PartialAssignment

/-! ### Multi-Valued Query Trees -/

/-- A multi-valued decision tree querying coordinates in `ι` with answers in `σ` and returning a
value in `β`. -/
inductive QueryTree (ι σ β : Type*) where
  /-- A leaf returning a fixed output value `val`. -/
  | leaf (val : β) : QueryTree ι σ β
  /-- An internal node querying coordinate `query` and branching on its value in `σ`. -/
  | branch (query : ι) (children : σ → QueryTree ι σ β) : QueryTree ι σ β

namespace QueryTree

variable {ι ι' σ σ' α β γ : Type*}

/-- Evaluate a query tree on an input `x : ι → σ`. -/
def eval : QueryTree ι σ β → (ι → σ) → β
  | .leaf b, _ => b
  | .branch i ch, x => (ch (x i)).eval x

@[simp] theorem eval_leaf (b : β) (x : ι → σ) : (leaf b : QueryTree ι σ β).eval x = b := by
  rfl

@[simp] theorem eval_branch (i : ι) (ch : σ → QueryTree ι σ β) (x : ι → σ) :
    (branch i ch).eval x = (ch (x i)).eval x := by
  rfl

/-- The depth (worst-case number of queries) of a query tree over a finite alphabet `σ`. -/
def depth [Fintype σ] : QueryTree ι σ β → ℕ
  | .leaf _ => 0
  | .branch _ ch => Finset.univ.sup (fun a ↦ (ch a).depth) + 1

@[simp] theorem depth_leaf [Fintype σ] (b : β) : (leaf b : QueryTree ι σ β).depth = 0 := by
  rfl

theorem depth_branch [Fintype σ] (i : ι) (ch : σ → QueryTree ι σ β) :
    (branch i ch).depth = Finset.univ.sup (fun a ↦ (ch a).depth) + 1 := by
  rfl

theorem depth_child_lt [Fintype σ] (i : ι) (ch : σ → QueryTree ι σ β) (a : σ) :
    (ch a).depth < (branch i ch).depth := by
  rw [depth_branch]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun s ↦ (ch s).depth) (Finset.mem_univ a))

theorem depth_branch_le [Fintype σ] {i : ι} {ch : σ → QueryTree ι σ β} {d : ℕ}
    (h : ∀ a, (ch a).depth ≤ d) : (branch i ch).depth ≤ d + 1 := by
  rw [depth_branch]
  exact Nat.add_le_add_right (Finset.sup_le fun a _ ↦ h a) 1

/-- The partial assignment recording all queries and answers along the execution of a query tree
on input `x`. -/
def path [DecidableEq ι] : QueryTree ι σ β → (ι → σ) → PartialAssignment ι σ
  | .leaf _, _ => PartialAssignment.empty
  | .branch i ch, x => Function.update ((ch (x i)).path x) i (some (x i))

@[simp] theorem path_leaf [DecidableEq ι] (b : β) (x : ι → σ) :
    (leaf b : QueryTree ι σ β).path x = PartialAssignment.empty := by
  rfl

theorem path_branch [DecidableEq ι] (i : ι) (ch : σ → QueryTree ι σ β) (x : ι → σ) :
    (branch i ch).path x = Function.update ((ch (x i)).path x) i (some (x i)) := by
  rfl

theorem extends_path [DecidableEq ι] (t : QueryTree ι σ β) (x : ι → σ) :
    PartialAssignment.Extends x (t.path x) := by
  induction t with
  | leaf b => exact PartialAssignment.extends_empty x
  | branch i ch ih =>
    rw [path_branch]
    exact PartialAssignment.extends_update_some (ih (x i)) i

theorem size_path_le_depth [Fintype ι] [DecidableEq ι] [Fintype σ]
    (t : QueryTree ι σ β) (x : ι → σ) :
    (t.path x).size ≤ t.depth := by
  induction t with
  | leaf b => simp
  | branch i ch ih =>
    rw [path_branch]
    calc
      PartialAssignment.size (Function.update ((ch (x i)).path x) i (some (x i)))
          ≤ ((ch (x i)).path x).size + 1 :=
            PartialAssignment.size_update_some_le _ _ _
      _ ≤ (ch (x i)).depth + 1 := Nat.add_le_add_right (ih (x i)) 1
      _ ≤ (branch i ch).depth := Nat.succ_le_of_lt (depth_child_lt i ch (x i))

theorem eval_eq_of_extends_path [DecidableEq ι] (t : QueryTree ι σ β) {x y : ι → σ}
    (h : PartialAssignment.Extends y (t.path x)) : t.eval y = t.eval x := by
  induction t with
  | leaf b => rfl
  | branch i ch ih =>
    have hyi : y i = x i := h i (x i) (by simp [path_branch])
    simp only [eval_branch, hyi]
    refine ih (x i) fun j a hj ↦ ?_
    by_cases hji : j = i
    · subst hji
      have hxi : x j = a := extends_path (ch (x j)) x j a hj
      rw [hyi, hxi]
    · exact h j a (by simp [path_branch, hji, hj])

theorem path_eq_of_extends_path [DecidableEq ι] (t : QueryTree ι σ β) {x y : ι → σ}
    (h : PartialAssignment.Extends y (t.path x)) : t.path y = t.path x := by
  induction t with
  | leaf b => rfl
  | branch i ch ih =>
    have hyi : y i = x i := h i (x i) (by simp [path_branch])
    simp only [path_branch, hyi]
    congr 1
    refine ih (x i) fun j a hj ↦ ?_
    by_cases hji : j = i
    · subst hji
      have hxi : x j = a := extends_path (ch (x j)) x j a hj
      rw [hyi, hxi]
    · exact h j a (by simp [path_branch, hji, hj])

/-- Post-process the leaf outputs of a query tree. -/
def map (f : β → γ) : QueryTree ι σ β → QueryTree ι σ γ
  | .leaf b => .leaf (f b)
  | .branch i ch => .branch i fun a ↦ (ch a).map f

@[simp] theorem eval_map (f : β → γ) (t : QueryTree ι σ β) (x : ι → σ) :
    (t.map f).eval x = f (t.eval x) := by
  induction t with
  | leaf b => rfl
  | branch i ch ih => exact ih (x i)

@[simp] theorem depth_map [Fintype σ] (f : β → γ) (t : QueryTree ι σ β) :
    (t.map f).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | branch i ch ih =>
    simp only [map, depth_branch, ih]

@[simp] theorem path_map [DecidableEq ι] (f : β → γ) (t : QueryTree ι σ β) (x : ι → σ) :
    (t.map f).path x = t.path x := by
  induction t with
  | leaf b => rfl
  | branch i ch ih =>
    simp only [map, path_branch]
    rw [ih (x i)]

/-- Monadic composition of query trees: run `t`, then run `k` on its output. -/
def bind : QueryTree ι σ α → (α → QueryTree ι σ β) → QueryTree ι σ β
  | .leaf a, k => k a
  | .branch i ch, k => .branch i fun s ↦ (ch s).bind k

@[simp] theorem eval_bind (t : QueryTree ι σ α) (k : α → QueryTree ι σ β) (x : ι → σ) :
    (t.bind k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | branch i ch ih => exact ih (x i)

theorem depth_bind_le [Fintype σ] (t : QueryTree ι σ α) (k : α → QueryTree ι σ β) {d : ℕ}
    (hk : ∀ a, (k a).depth ≤ d) :
    (t.bind k).depth ≤ t.depth + d := by
  induction t with
  | leaf a =>
    simpa [bind] using hk a
  | branch i ch ih =>
    simp only [bind, depth_branch]
    have hle : ∀ a : σ, ((ch a).bind k).depth ≤
        Finset.univ.sup (fun s ↦ (ch s).depth) + d := fun a ↦
      (ih a).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun s ↦ (ch s).depth) (Finset.mem_univ a)) d)
    have hsup := Finset.sup_le (s := (Finset.univ : Finset σ)) fun a _ ↦ hle a
    omega

theorem extendsPA_path_bind_left [DecidableEq ι] (t : QueryTree ι σ α)
    (k : α → QueryTree ι σ β) (x : ι → σ) :
    PartialAssignment.ExtendsPA ((t.bind k).path x) (t.path x) := by
  induction t with
  | leaf a => exact PartialAssignment.extendsPA_empty _
  | branch i ch ih =>
    intro j s hj
    simp only [bind, path_branch] at hj ⊢
    by_cases hji : j = i
    · subst hji
      simpa using hj
    · rw [Function.update_of_ne hji] at hj ⊢
      exact ih (x i) j s hj

theorem extendsPA_path_bind_right [DecidableEq ι] (t : QueryTree ι σ α)
    (k : α → QueryTree ι σ β) (x : ι → σ) :
    PartialAssignment.ExtendsPA ((t.bind k).path x) ((k (t.eval x)).path x) := by
  induction t with
  | leaf a => exact PartialAssignment.extendsPA_refl _
  | branch i ch ih =>
    intro j s hj
    simp only [bind, path_branch]
    by_cases hji : j = i
    · subst hji
      have hx : x j = s := extends_path (k ((ch (x j)).eval x)) x j s hj
      simp [hx]
    · rw [Function.update_of_ne hji]
      exact ih (x i) j s hj

/-- Substitute every coordinate query `j : ι'` in a tree over `ι' → σ'` with the tree `f j` over
`ι → σ`. -/
def substitute (f : ι' → QueryTree ι σ σ') : QueryTree ι' σ' β → QueryTree ι σ β
  | .leaf b => .leaf b
  | .branch j ch => (f j).bind fun a ↦ (ch a).substitute f

theorem eval_substitute (f : ι' → QueryTree ι σ σ') (t : QueryTree ι' σ' β) (x : ι → σ) :
    (t.substitute f).eval x = t.eval (fun j ↦ (f j).eval x) := by
  induction t with
  | leaf b => rfl
  | branch j ch ih =>
    simp only [substitute, eval_bind, eval_branch]
    exact ih ((f j).eval x)

theorem depth_substitute_le [Fintype σ] [Fintype σ'] (f : ι' → QueryTree ι σ σ')
    (t : QueryTree ι' σ' β) {d : ℕ} (hf : ∀ j, (f j).depth ≤ d) :
    (t.substitute f).depth ≤ t.depth * d := by
  induction t with
  | leaf b => simp [substitute]
  | branch j ch ih =>
    simp only [substitute]
    have hch : ∀ a : σ', ((ch a).substitute f).depth ≤
        Finset.univ.sup (fun s ↦ (ch s).depth) * d := fun a ↦
      (ih a).trans (Nat.mul_le_mul_right d
        (Finset.le_sup (f := fun s ↦ (ch s).depth) (Finset.mem_univ a)))
    calc
      ((f j).bind fun a ↦ (ch a).substitute f).depth
          ≤ (f j).depth + Finset.univ.sup (fun s ↦ (ch s).depth) * d :=
            depth_bind_le (f j) _ hch
      _ ≤ d + Finset.univ.sup (fun s ↦ (ch s).depth) * d := Nat.add_le_add_right (hf j) _
      _ = (Finset.univ.sup (fun s ↦ (ch s).depth) + 1) * d := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ = (branch j ch).depth * d := rfl

/-- Relabel each leaf using the accumulated consistent partial assignment along the path from the
root, pruning any redundant queries to already-assigned coordinates. -/
def relabelByPath [DecidableEq ι] (f : PartialAssignment ι σ → β → γ)
    (ρ : PartialAssignment ι σ) : QueryTree ι σ β → QueryTree ι σ γ
  | .leaf b => .leaf (f ρ b)
  | .branch i ch =>
    match ρ i with
    | some a => (ch a).relabelByPath f ρ
    | none => .branch i fun a ↦ (ch a).relabelByPath f (Function.update ρ i (some a))

theorem depth_relabelByPath_le [DecidableEq ι] [Fintype σ]
    (f : PartialAssignment ι σ → β → γ) (ρ : PartialAssignment ι σ) (t : QueryTree ι σ β) :
    (t.relabelByPath f ρ).depth ≤ t.depth := by
  induction t generalizing ρ with
  | leaf b => simp [relabelByPath]
  | branch i ch ih =>
    simp only [relabelByPath]
    cases hρ : ρ i with
    | some a =>
      exact (ih a ρ).trans (Nat.le_of_lt (depth_child_lt i ch a))
    | none =>
      refine depth_branch_le fun a ↦ ?_
      exact (ih a _).trans (Finset.le_sup (f := fun s ↦ (ch s).depth) (Finset.mem_univ a))

private theorem union_update_comm [DecidableEq ι] {ρ₁ ρ₂ : PartialAssignment ι σ}
    {x : ι → σ} {i : ι} (hρ₁ : PartialAssignment.Extends x ρ₁) :
    PartialAssignment.union (Function.update ρ₁ i (some (x i))) ρ₂ =
      PartialAssignment.union ρ₁ (Function.update ρ₂ i (some (x i))) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp only [PartialAssignment.union, Function.update_self]
    cases h : ρ₁ j with
    | none => simp
    | some a =>
      have ha : x j = a := hρ₁ j a h
      simp [ha]
  · simp [PartialAssignment.union, Function.update_of_ne hji]

private theorem union_of_some_eq [DecidableEq ι] {ρ₁ ρ₂ : PartialAssignment ι σ}
    {i : ι} {a : σ} (h : ρ₁ i = some a) :
    PartialAssignment.union ρ₁ (Function.update ρ₂ i (some a)) =
      PartialAssignment.union ρ₁ ρ₂ := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [PartialAssignment.union, h]
  · simp [PartialAssignment.union, Function.update_of_ne hji]

private theorem eval_relabelByPath_aux [DecidableEq ι]
    (f : PartialAssignment ι σ → β → γ) (t : QueryTree ι σ β)
    (ρ : PartialAssignment ι σ) (x : ι → σ) (hρ : PartialAssignment.Extends x ρ) :
    (t.relabelByPath f ρ).eval x = f (PartialAssignment.union ρ (t.path x)) (t.eval x) := by
  induction t generalizing ρ with
  | leaf b =>
    simp [relabelByPath, PartialAssignment.union_empty_right]
  | branch i ch ih =>
    simp only [relabelByPath]
    cases hρi : ρ i with
    | some a =>
      have hxa : x i = a := hρ i a hρi
      rw [ih a ρ hρ]
      simp only [eval_branch, path_branch, hxa]
      rw [union_of_some_eq hρi]
    | none =>
      simp only [eval_branch, path_branch]
      rw [ih (x i) (Function.update ρ i (some (x i)))
        (PartialAssignment.extends_update_some hρ i)]
      rw [union_update_comm hρ]

private theorem path_relabelByPath_aux [DecidableEq ι]
    (f : PartialAssignment ι σ → β → γ) (t : QueryTree ι σ β)
    (ρ : PartialAssignment ι σ) (x : ι → σ) (hρ : PartialAssignment.Extends x ρ) :
    PartialAssignment.union ρ ((t.relabelByPath f ρ).path x) =
      PartialAssignment.union ρ (t.path x) := by
  induction t generalizing ρ with
  | leaf b =>
    simp [relabelByPath]
  | branch i ch ih =>
    simp only [relabelByPath]
    cases hρi : ρ i with
    | some a =>
      have hxa : x i = a := hρ i a hρi
      rw [ih a ρ hρ]
      simp only [path_branch, hxa]
      rw [union_of_some_eq hρi]
    | none =>
      simp only [path_branch]
      have hstep := ih (x i) (Function.update ρ i (some (x i)))
        (PartialAssignment.extends_update_some hρ i)
      rw [union_update_comm hρ] at hstep
      rw [union_update_comm hρ] at hstep
      exact hstep

/-- Evaluating a path-relabeled tree from the empty partial assignment passes `t.path x` and
`t.eval x` to `f`. -/
theorem eval_relabelByPath [DecidableEq ι] (f : PartialAssignment ι σ → β → γ)
    (t : QueryTree ι σ β) (x : ι → σ) :
    (t.relabelByPath f PartialAssignment.empty).eval x = f (t.path x) (t.eval x) := by
  simpa [PartialAssignment.union_empty_left] using
    eval_relabelByPath_aux f t PartialAssignment.empty x (PartialAssignment.extends_empty x)

/-- Path-relabeling from the empty partial assignment preserves the execution path on every
input. -/
theorem path_relabelByPath [DecidableEq ι] (f : PartialAssignment ι σ → β → γ)
    (t : QueryTree ι σ β) (x : ι → σ) :
    (t.relabelByPath f PartialAssignment.empty).path x = t.path x := by
  simpa [PartialAssignment.union_empty_left] using
    path_relabelByPath_aux f t PartialAssignment.empty x (PartialAssignment.extends_empty x)

/-- Restrict a query tree over `Fin l → σ` by a partial assignment `ρ`, resolving all queries to
coordinates already assigned in `ρ`. -/
noncomputable def restrict {l : ℕ} (ρ : PartialAssignment (Fin l) σ) :
    QueryTree (Fin l) σ β → QueryTree (Fin (l - ρ.size)) σ β
  | .leaf b => .leaf b
  | .branch i ch =>
    match h : ρ i with
    | some a => (ch a).restrict ρ
    | none => .branch ((PartialAssignment.freeCoordEquiv ρ).symm ⟨i, h⟩) fun a ↦ (ch a).restrict ρ

theorem eval_restrict {l : ℕ} (ρ : PartialAssignment (Fin l) σ)
    (t : QueryTree (Fin l) σ β) (x' : Fin (l - ρ.size) → σ) :
    (t.restrict ρ).eval x' = t.eval (PartialAssignment.subst ρ x') := by
  induction t with
  | leaf b => rfl
  | branch i ch ih =>
    simp only [restrict]
    split
    · rename_i a h
      simp only [eval_branch, PartialAssignment.subst_of_some ρ x' h]
      exact ih a
    · rename_i h
      simp only [eval_branch, PartialAssignment.subst_of_none ρ x' h]
      exact ih (x' ((PartialAssignment.freeCoordEquiv ρ).symm ⟨i, h⟩))

theorem depth_restrict_le [Fintype σ] {l : ℕ} (ρ : PartialAssignment (Fin l) σ)
    (t : QueryTree (Fin l) σ β) :
    (t.restrict ρ).depth ≤ t.depth := by
  induction t with
  | leaf b => simp [restrict]
  | branch i ch ih =>
    simp only [restrict]
    split
    · rename_i a _
      exact (ih a).trans (Nat.le_of_lt (depth_child_lt i ch a))
    · refine depth_branch_le fun a ↦ ?_
      exact (ih a).trans (Finset.le_sup (f := fun s ↦ (ch s).depth) (Finset.mem_univ a))

/-- Helper building a query tree of depth at most `k` that queries coordinates `0, ..., k - 1`. -/
private def ofFunctionAux {l : ℕ} :
    (k : ℕ) → (hk : k ≤ l) → ((Fin k → σ) → β) → QueryTree (Fin l) σ β
  | 0, _, f => .leaf (f Fin.elim0)
  | k + 1, hk, f =>
    .branch ⟨k, hk⟩ fun a ↦
      ofFunctionAux k (Nat.le_of_succ_le hk) fun g ↦ f (Fin.snoc g a)

private theorem eval_ofFunctionAux {l : ℕ} (k : ℕ) (hk : k ≤ l) (f : (Fin k → σ) → β)
    (x : Fin l → σ) :
    (ofFunctionAux k hk f).eval x = f (fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) := by
  induction k with
  | zero =>
    simp only [ofFunctionAux, eval_leaf]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    simp only [ofFunctionAux, eval_branch]
    rw [ih (Nat.le_of_succ_le hk)]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc]
    · simp [Fin.snoc]

private theorem depth_ofFunctionAux_le [Fintype σ] {l : ℕ} (k : ℕ) (hk : k ≤ l)
    (f : (Fin k → σ) → β) :
    (ofFunctionAux k hk f).depth ≤ k := by
  induction k with
  | zero => simp [ofFunctionAux]
  | succ k ih =>
    simp only [ofFunctionAux]
    exact depth_branch_le fun a ↦ ih (Nat.le_of_succ_le hk) _

/-- A brute-force query tree of depth at most `l` computing any function `(Fin l → σ) → β`. -/
def ofFunction {l : ℕ} (f : (Fin l → σ) → β) : QueryTree (Fin l) σ β :=
  ofFunctionAux l le_rfl f

theorem eval_ofFunction {l : ℕ} (f : (Fin l → σ) → β) (x : Fin l → σ) :
    (ofFunction f).eval x = f x := by
  simpa [ofFunction] using eval_ofFunctionAux l le_rfl f x

theorem depth_ofFunction_le [Fintype σ] {l : ℕ} (f : (Fin l → σ) → β) :
    (ofFunction f).depth ≤ l :=
  depth_ofFunctionAux_le l le_rfl f

/-- Map the coordinate indices of a query tree along `e : ι → ι'`. -/
def mapQueries (e : ι → ι') : QueryTree ι σ β → QueryTree ι' σ β
  | .leaf b => .leaf b
  | .branch i ch => .branch (e i) fun a ↦ (ch a).mapQueries e

@[simp] theorem eval_mapQueries (e : ι → ι') (t : QueryTree ι σ β) (x : ι' → σ) :
    (t.mapQueries e).eval x = t.eval (x ∘ e) := by
  induction t with
  | leaf b => rfl
  | branch i ch ih => exact ih (x (e i))

@[simp] theorem depth_mapQueries [Fintype σ] (e : ι → ι') (t : QueryTree ι σ β) :
    (t.mapQueries e).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | branch i ch ih =>
    simp only [mapQueries, depth_branch, ih]

/-- Single-query tree reading coordinate `i` and applying `f` to the observed symbol. -/
def queryCoord (i : ι) (f : σ → β) : QueryTree ι σ β :=
  .branch i fun a ↦ .leaf (f a)

@[simp] theorem eval_queryCoord (i : ι) (f : σ → β) (x : ι → σ) :
    (queryCoord i f).eval x = f (x i) := by
  rfl

theorem depth_queryCoord_le [Fintype σ] (i : ι) (f : σ → β) :
    (queryCoord i f).depth ≤ 1 :=
  depth_branch_le fun _ ↦ le_rfl

end QueryTree

end CslibFrontier.Computability.Complexity.BlackBoxTFNP
