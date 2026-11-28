/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Synthesis
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.Monotone.Synthesis
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Search DAGs and Propositional Proof Systems

This module develops a unified search-DAG framework connecting propositional proof systems
(resolution and semantic cutting planes) with dag-like search protocols under standard Lean axioms.

## Main definitions

* `CslibFrontier.ProofComplexity.PartialBoolFn`: partial Boolean functions and monotonicity
  (`PartialBoolFn.IsMonotone`).
* `CslibFrontier.ProofComplexity.circuitNodeSize`: total node size `C.size + C.inputSupport.card`
  of a circuit.
* `CslibFrontier.ProofComplexity.SearchDag`: topologically ordered search DAGs of fan-out at most
  `2` with a unique root solving a total search relation.
* `CslibFrontier.ProofComplexity.ConjunctionDag`, `CslibFrontier.ProofComplexity.HalfspaceDag`:
  search-DAG instantiations for resolution and semantic cutting planes.
* `CslibFrontier.ProofComplexity.SemanticCP.IsProof`,
  `CslibFrontier.ProofComplexity.SemanticCP.RefutableInSize`: semantic cutting planes refutations
  over Boolean assignments.

## Main results

* `CslibFrontier.ProofComplexity.resolution_iff_conjunctionDag`: size-`s` resolution refutations
  of an unsatisfiable CNF exist iff size-`s` conjunction-DAGs solve its falsified-clause search
  relation.
* `CslibFrontier.ProofComplexity.semanticCP_iff_halfspaceDag`: size-`s` semantic cutting planes
  refutations exist iff size-`s` halfspace-DAGs solve the falsified-clause search relation.
-/

public section

namespace CslibFrontier.ProofComplexity

open Cslib.Circuits Cslib.Communication Cslib.Logic.PL

/-! ### 1. Partial Boolean functions and circuit node size -/

/-- A partial Boolean function `f : {0, 1}ⁿ → {0, 1, *}`, where `none` represents `*`. -/
abbrev PartialBoolFn (n : ℕ) : Type := (Fin n → Bool) → Option Bool

namespace PartialBoolFn

variable {n : ℕ}

/-- The set of `1`-inputs `f⁻¹(1)` of a partial Boolean function. -/
@[expose] def oneSet (f : PartialBoolFn n) : Set (Fin n → Bool) :=
  {x | f x = some true}

/-- Membership characterization for `PartialBoolFn.oneSet`. -/
@[simp] theorem mem_oneSet {f : PartialBoolFn n} {x : Fin n → Bool} :
    x ∈ f.oneSet ↔ f x = some true := Iff.rfl

/-- The set of `0`-inputs `f⁻¹(0)` of a partial Boolean function. -/
@[expose] def zeroSet (f : PartialBoolFn n) : Set (Fin n → Bool) :=
  {x | f x = some false}

/-- Membership characterization for `PartialBoolFn.zeroSet`. -/
@[simp] theorem mem_zeroSet {f : PartialBoolFn n} {x : Fin n → Bool} :
    x ∈ f.zeroSet ↔ f x = some false := Iff.rfl

/-- The subtype of `1`-inputs `f⁻¹(1)`. -/
abbrev OneType (f : PartialBoolFn n) : Type := {x : Fin n → Bool // f x = some true}

/-- The subtype of `0`-inputs `f⁻¹(0)`. -/
abbrev ZeroType (f : PartialBoolFn n) : Type := {y : Fin n → Bool // f y = some false}

/-- A partial Boolean function is monotone if `x ≤ y` and `f x = 1` implies `f y ≠ 0`. -/
@[expose] def IsMonotone (f : PartialBoolFn n) : Prop :=
  ∀ ⦃x y : Fin n → Bool⦄, x ≤ y → f x = some true → f y ≠ some false

/-- A total Boolean function viewed as a partial Boolean function. -/
@[expose] def ofTotal (g : (Fin n → Bool) → Bool) : PartialBoolFn n :=
  fun x => some (g x)

@[simp] theorem ofTotal_apply (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ofTotal g x = some (g x) := rfl

/-- Monotonicity of a total Boolean function agrees with `PartialBoolFn.IsMonotone`. -/
theorem isMonotone_ofTotal_iff {g : (Fin n → Bool) → Bool} :
    (ofTotal g).IsMonotone ↔ Monotone g := by
  constructor
  · intro h x y hxy
    cases hx : g x with
    | false => exact Bool.false_le _
    | true =>
      have hy := h hxy (by simp [ofTotal, hx])
      cases hy' : g y with
      | true => exact Bool.le_refl _
      | false => exact absurd (by simp [ofTotal, hy']) hy
  · intro h x y hxy hx hy
    have hx' : g x = true := Option.some.inj hx
    have hy' : g y = false := Option.some.inj hy
    have hle := h hxy
    rw [hx', hy'] at hle
    exact absurd (Bool.le_iff_imp.1 hle rfl) Bool.false_ne_true

/-- If `f` is monotone, then every `(x, y) ∈ f⁻¹(1) × f⁻¹(0)` has a coordinate `i` with
`x i = true` and `y i = false`. -/
theorem exists_exceedsAt_of_isMonotone {f : PartialBoolFn n} (hf : f.IsMonotone)
    {x y : Fin n → Bool} (hx : f x = some true) (hy : f y = some false) :
    ∃ i : Fin n, ExceedsAt x y i := by
  by_contra h
  push Not at h
  have hxy : x ≤ y := fun i => by
    have hi := h i
    cases hxi : x i <;> cases hyi : y i <;> simp_all [ExceedsAt]
  exact hf hxy hx hy

/-- A partial Boolean function is monotone iff the monotone Karchmer–Wigderson relation is total on
`f⁻¹(1) × f⁻¹(0)`. -/
theorem isMonotone_iff_forall_exceedsAt {f : PartialBoolFn n} :
    f.IsMonotone ↔ ∀ x y, f x = some true → f y = some false → ∃ i, ExceedsAt x y i := by
  refine ⟨fun hf _ _ hx hy => exists_exceedsAt_of_isMonotone hf hx hy, fun h x y hxy hx hy => ?_⟩
  obtain ⟨i, hxi, hyi⟩ := h x y hx hy
  have hle := hxy i
  rw [hxi, hyi] at hle
  exact absurd (Bool.le_iff_imp.1 hle rfl) Bool.false_ne_true

/-- The Karchmer–Wigderson search relation `KW(f) ⊆ f⁻¹(1) × f⁻¹(0) × [n]`. -/
@[expose] def kwRel (f : PartialBoolFn n) (p : f.OneType × f.ZeroType) (i : Fin n) : Prop :=
  DiffersAt p.1.1 p.2.1 i

/-- The monotone Karchmer–Wigderson search relation `mKW(f) ⊆ f⁻¹(1) × f⁻¹(0) × [n]`. -/
@[expose] def mkwRel (f : PartialBoolFn n) (p : f.OneType × f.ZeroType) (i : Fin n) : Prop :=
  ExceedsAt p.1.1 p.2.1 i

/-- A formula computes a partial Boolean function `f` if it agrees with `f` on every defined
input. -/
@[expose] def ComputedByFormula {σ : Signature} (I : Interpretation σ Bool)
    (F : Formula σ n) (f : PartialBoolFn n) : Prop :=
  ∀ x b, f x = some b → F.eval I x = b

/-- A single-output circuit computes a partial Boolean function `f` if it agrees with `f` on every
defined input. -/
@[expose] def ComputedByCircuit {σ : Signature} (I : Interpretation σ Bool)
    (C : Circuit σ n 1) (f : PartialBoolFn n) : Prop :=
  ∀ x b, f x = some b → C.eval I x 0 = b

end PartialBoolFn

/-- Total node size of a circuit, counting both internal gates and referenced input variables. -/
@[expose] def circuitNodeSize {σ : Signature} {n r : ℕ} (C : Circuit σ n r) : ℕ :=
  C.size + C.inputSupport.card

/-- Total node size of a circuit equals its internal gate count plus input-support cardinality. -/
theorem circuitNodeSize_eq_size_add_card {σ : Signature} {n r : ℕ} (C : Circuit σ n r) :
    circuitNodeSize C = C.size + C.inputSupport.card := rfl

/-- Total node size of a circuit is at least its internal gate count. -/
theorem le_circuitNodeSize {σ : Signature} {n r : ℕ} (C : Circuit σ n r) :
    C.size ≤ circuitNodeSize C :=
  Nat.le_add_right _ _

/-- Total node size of a circuit is at most `C.size + n`. -/
theorem circuitNodeSize_le_size_add {σ : Signature} {n r : ℕ} (C : Circuit σ n r) :
    circuitNodeSize C ≤ C.size + n :=
  Nat.add_le_add_left ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)) _

private theorem lines_wires_lt_last {σ : Signature} {n g' : ℕ}
    (l₁ : Line σ n (g' + 1)) (l₂ : Line σ n g')
    (h : l₁ = l₂.mapWires Wire.Renaming.castSucc) (a : Fin (σ.Arity l₁.op))
    (j' : Fin (g' + 1)) (hj : l₁.wires a = Wire.gate j') :
    j' < Fin.last g' := by
  subst h
  change Wire.Renaming.castSucc.apply (l₂.wires a) = Wire.gate j' at hj
  rw [Wire.Renaming.castSucc_apply] at hj
  cases hw : l₂.wires a with
  | input _ => rw [hw] at hj; cases hj
  | gate k =>
    rw [hw] at hj
    cases hj
    exact k.isLt

private theorem lines_wires_lt_castSucc {σ : Signature} {n g' : ℕ} {j₀ : Fin g'}
    (l₁ : Line σ n (g' + 1)) (l₂ : Line σ n g')
    (h : l₁ = l₂.mapWires Wire.Renaming.castSucc)
    (ih : ∀ (a : Fin (σ.Arity l₂.op)) (j'' : Fin g'), l₂.wires a = Wire.gate j'' → j'' < j₀)
    (a : Fin (σ.Arity l₁.op)) (j' : Fin (g' + 1)) (hj : l₁.wires a = Wire.gate j') :
    j' < j₀.castSucc := by
  subst h
  change Wire.Renaming.castSucc.apply (l₂.wires a) = Wire.gate j' at hj
  rw [Wire.Renaming.castSucc_apply] at hj
  cases hw : l₂.wires a with
  | input _ => rw [hw] at hj; cases hj
  | gate k =>
    rw [hw] at hj
    cases hj
    exact Fin.castSucc_lt_castSucc_iff.2 (ih a k hw)

/-- Every gate wire read by `p.lines j` has strictly smaller gate index than `j`. -/
theorem program_lines_wires_lt {σ : Signature} {n g : ℕ} (p : Program σ n g) (j : Fin g)
    (a : Fin (σ.Arity (p.lines j).op)) (j' : Fin g) (hj : (p.lines j).wires a = Wire.gate j') :
    j' < j := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g' p' line ih =>
    revert a j' hj
    refine Fin.lastCases ?_ ?_ j
    · exact lines_wires_lt_last _ line (Program.lines_gate_last p' line)
    · intro j₀
      exact lines_wires_lt_castSucc _ (p'.lines j₀)
        (Program.lines_gate_castSucc p' line j₀) (ih j₀)

private theorem wireSupport_lines_last {σ : Signature} {n g' : ℕ}
    (p' : Program σ n g') (line : Line σ n g')
    (l₁ : Line σ n (g' + 1)) (h : l₁ = line.mapWires Wire.Renaming.castSucc)
    (a : Fin (σ.Arity l₁.op)) :
    (p'.gate line).wireSupport (l₁.wires a) ⊆
      (p'.gate line).wireSupport (Wire.gate (Fin.last g')) := by
  subst h
  intro i hi
  change i ∈ (p'.gate line).wireSupport (Wire.Renaming.castSucc.apply (line.wires a)) at hi
  rw [Wire.Renaming.castSucc_apply, Program.wireSupport_gate_castSucc] at hi
  rw [Program.wireSupport_gate_last, Line.mem_inputSupport]
  exact ⟨a, hi⟩

private theorem wireSupport_lines_castSucc {σ : Signature} {n g' : ℕ}
    (p' : Program σ n g') (line : Line σ n g') (j' : Fin g')
    (l₁ : Line σ n (g' + 1)) (h : l₁ = (p'.lines j').mapWires Wire.Renaming.castSucc)
    (ih : ∀ a : Fin (σ.Arity (p'.lines j').op),
      p'.wireSupport ((p'.lines j').wires a) ⊆ p'.wireSupport (Wire.gate j'))
    (a : Fin (σ.Arity l₁.op)) :
    (p'.gate line).wireSupport (l₁.wires a) ⊆
      (p'.gate line).wireSupport (Wire.gate j'.castSucc) := by
  subst h
  intro i hi
  change i ∈
    (p'.gate line).wireSupport (Wire.Renaming.castSucc.apply ((p'.lines j').wires a)) at hi
  rw [Wire.Renaming.castSucc_apply, Program.wireSupport_gate_castSucc] at hi
  have h1 := ih a hi
  have h2 := Program.wireSupport_gate_castSucc p' line (Wire.gate j')
  simpa only [Wire.castSucc] using h2.symm ▸ h1

/-- The input support of every wire read by `p.lines j` is contained in that of gate `j`. -/
theorem program_wireSupport_lines_wires_subset {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (j : Fin g) (a : Fin (σ.Arity (p.lines j).op)) :
    p.wireSupport ((p.lines j).wires a) ⊆ p.wireSupport (Wire.gate j) := by
  induction p with
  | empty => exact Fin.elim0 j
  | @gate g' p' line ih =>
    revert a
    refine Fin.lastCases ?_ ?_ j
    · exact wireSupport_lines_last p' line _ (Program.lines_gate_last p' line)
    · intro j'
      exact wireSupport_lines_castSucc p' line j' _
        (Program.lines_gate_castSucc p' line j') (ih j')

/-! ### 2. General `F`-dags for total search problems -/

/-- An `F`-dag solving a search relation `S ⊆ I × O`: a topologically ordered directed acyclic
graph on `Fin size` (root at index `size - 1`) of fan-out at most `2` with a unique fan-in-`0`
root, node functions in `F`, internal consistency, and valid leaf outputs. -/
structure SearchDag {I O : Type*} (S : I → O → Prop) (F : Set (I → Bool)) where
  /-- The number of nodes in the DAG. -/
  size : ℕ
  /-- The DAG has at least one node (the root). -/
  size_pos : 0 < size
  /-- Function from `F` associated with each node. -/
  fn : Fin size → I → Bool
  /-- Every node function belongs to the family `F`. -/
  mem_family : ∀ v, fn v ∈ F
  /-- Each node is either a leaf labelled `o : O` or an internal node with children `(u, w)`. -/
  step : Fin size → Sum O (Fin size × Fin size)
  /-- Acyclicity: every edge points to a strictly smaller topological index. -/
  dag_lt : ∀ v u w, step v = Sum.inr (u, w) → u < v ∧ w < v
  /-- Root condition: the unique root `size - 1` is associated with the constant `true` function. -/
  root_eq_true : ∀ x, fn ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ x = true
  /-- Uniqueness of the root: every non-root node has fan-in at least `1`. -/
  unique_root : ∀ v : Fin size, v.val + 1 < size →
    ∃ p u w, step p = Sum.inr (u, w) ∧ (v = u ∨ v = w)
  /-- Internal consistency: `f_v⁻¹(1) ⊆ f_u⁻¹(1) ∪ f_w⁻¹(1)`. -/
  internal_consistent : ∀ v u w, step v = Sum.inr (u, w) →
    ∀ x, fn v x = true → fn u x = true ∨ fn w x = true
  /-- Solution condition: every leaf `v` labelled `o` satisfies `f_v⁻¹(1) ⊆ S⁻¹(o)`. -/
  leaf_sound : ∀ v o, step v = Sum.inl o → ∀ x, fn v x = true → S x o

namespace SearchDag

/-- The unique root node of a `SearchDag`. -/
@[expose] def root {I O : Type*} {S : I → O → Prop} {F : Set (I → Bool)}
    (D : SearchDag S F) : Fin D.size :=
  ⟨D.size - 1, Nat.sub_lt D.size_pos Nat.one_pos⟩

/-- Index of the unique root node of a `SearchDag`. -/
@[simp] theorem root_val {I O : Type*} {S : I → O → Prop} {F : Set (I → Bool)}
    (D : SearchDag S F) : D.root.val = D.size - 1 := rfl

/-- Every `SearchDag` solves its search relation: for every input `x : I`, following satisfied
children from the root reaches a leaf witnessing `∃ o, S x o`. -/
theorem total_of_searchDag {I O : Type*} {S : I → O → Prop} {F : Set (I → Bool)}
    (D : SearchDag S F) (x : I) : ∃ o : O, S x o := by
  have hgo : ∀ (k : ℕ) (hk : k < D.size), D.fn ⟨k, hk⟩ x = true → ∃ o, S x o := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hfx
      cases hs : D.step ⟨k, hk⟩ with
      | inl o => exact ⟨o, D.leaf_sound ⟨k, hk⟩ o hs x hfx⟩
      | inr uw =>
        rcases uw with ⟨u, w⟩
        have ⟨hu, hw⟩ := D.dag_lt ⟨k, hk⟩ u w hs
        rcases D.internal_consistent ⟨k, hk⟩ u w hs x hfx with hfu | hfw
        · exact ih u.val hu u.isLt hfu
        · exact ih w.val hw w.isLt hfw
  exact hgo (D.size - 1) (Nat.sub_lt D.size_pos Nat.one_pos) (D.root_eq_true x)

/-- Prune an acyclic search-DAG (which may have unreachable nodes of fan-in `0`) to a genuine
`SearchDag` with a unique root and size at most `size`. -/
theorem ofAcyclic {I O : Type*} {S : I → O → Prop} {F : Set (I → Bool)}
    {size : ℕ} (hpos : 0 < size)
    (fn : Fin size → I → Bool) (hmem : ∀ v, fn v ∈ F)
    (step : Fin size → Sum O (Fin size × Fin size))
    (hdag : ∀ v u w, step v = Sum.inr (u, w) → u < v ∧ w < v)
    (hroot : ∀ x, fn ⟨size - 1, Nat.sub_lt hpos Nat.one_pos⟩ x = true)
    (hcons : ∀ v u w, step v = Sum.inr (u, w) → ∀ x, fn v x = true → fn u x = true ∨ fn w x = true)
    (hleaf : ∀ v o, step v = Sum.inl o → ∀ x, fn v x = true → S x o) :
    ∃ D : SearchDag S F, D.size ≤ size := by
  classical
  let r : Fin size := ⟨size - 1, Nat.sub_lt hpos Nat.one_pos⟩
  let Edge : Fin size → Fin size → Prop := fun p c =>
    ∃ u w, step p = Sum.inr (u, w) ∧ (c = u ∨ c = w)
  let Reach : Fin size → Prop := Relation.ReflTransGen Edge r
  have hReach_root : Reach r := Relation.ReflTransGen.refl
  have hReach_child : ∀ {p u w}, Reach p → step p = Sum.inr (u, w) → Reach u ∧ Reach w :=
    fun {_ u w} hp hsp => ⟨hp.tail ⟨u, w, hsp, Or.inl rfl⟩, hp.tail ⟨u, w, hsp, Or.inr rfl⟩⟩
  let R : Finset (Fin size) := Finset.univ.filter fun v => Reach v
  have hrR : r ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ _, hReach_root⟩
  have hRpos : 0 < R.card := Finset.card_pos.2 ⟨r, hrR⟩
  have hRle : R.card ≤ size := (Finset.card_le_univ R).trans_eq (Fintype.card_fin size)
  let e : Fin R.card ≃o R := R.orderIsoOfFin rfl
  have he_top : (e ⟨R.card - 1, Nat.sub_lt hRpos Nat.one_pos⟩).1 = r := by
    apply le_antisymm
    · exact Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt (e _).1.isLt)
    · let idx : Fin R.card := e.symm ⟨r, hrR⟩
      have hle : idx ≤ ⟨R.card - 1, Nat.sub_lt hRpos Nat.one_pos⟩ :=
        Fin.le_iff_val_le_val.2 (Nat.le_sub_one_of_lt idx.isLt)
      have hmono : e idx ≤ e ⟨R.card - 1, Nat.sub_lt hRpos Nat.one_pos⟩ := e.monotone hle
      have hval : (e idx).1 ≤ (e ⟨R.card - 1, Nat.sub_lt hRpos Nat.one_pos⟩).1 := hmono
      simpa [idx] using hval
  let step' : Fin R.card → Sum O (Fin R.card × Fin R.card) := fun v =>
    match h : step (e v).1 with
    | Sum.inl o => Sum.inl o
    | Sum.inr (u, w) =>
      have hvR : Reach (e v).1 := (Finset.mem_filter.1 (e v).2).2
      have hch := hReach_child hvR h
      Sum.inr (e.symm ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hch.1⟩⟩,
               e.symm ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hch.2⟩⟩)
  refine ⟨{
    size := R.card
    size_pos := hRpos
    fn := fun v => fn (e v).1
    mem_family := fun v => hmem (e v).1
    step := step'
    dag_lt := by
      intro v u' w' hs
      simp only [step'] at hs
      split at hs
      · cases hs
      · rename_i u w hsw
        cases hs
        have hlt := hdag (e v).1 u w hsw
        constructor
        · rw [← e.lt_iff_lt]
          change (e (e.symm _)).1 < (e v).1
          simpa using hlt.1
        · rw [← e.lt_iff_lt]
          change (e (e.symm _)).1 < (e v).1
          simpa using hlt.2
    root_eq_true := fun x => by
      rw [he_top]
      exact hroot x
    unique_root := by
      intro v hv
      have hne : (e v).1 ≠ r := by
        intro heq
        have hv' : v = ⟨R.card - 1, Nat.sub_lt hRpos Nat.one_pos⟩ :=
          e.injective (Subtype.ext (heq.trans he_top.symm))
        have := congrArg Fin.val hv'
        dsimp only at this
        omega
      have hvR : Reach (e v).1 := (Finset.mem_filter.1 (e v).2).2
      rcases Relation.ReflTransGen.cases_tail hvR with hEq | ⟨p, hpR, hEdge⟩
      · exact absurd hEq hne
      · obtain ⟨u, w, hsp, hvuw⟩ := hEdge
        let p' := e.symm ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hpR⟩⟩
        have hep' : (e p').1 = p := by simp [p']
        have hch := hReach_child hpR hsp
        let u' := e.symm ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hch.1⟩⟩
        let w' := e.symm ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hch.2⟩⟩
        refine ⟨p', u', w', ?_, ?_⟩
        · simp only [step']
          split
          · rename_i o ho
            rw [hep', hsp] at ho
            cases ho
          · rename_i u₁ w₁ huw₁
            have hpair : (u₁, w₁) = (u, w) := by
              rw [hep'] at huw₁
              exact Sum.inr.inj (huw₁.symm.trans hsp)
            cases hpair
            rfl
        · rcases hvuw with hvu | hvw
          · left; exact e.injective (Subtype.ext (by simp [u', hvu]))
          · right; exact e.injective (Subtype.ext (by simp [w', hvw]))
    internal_consistent := by
      intro v u' w' hs x hfx
      simp only [step'] at hs
      split at hs
      · cases hs
      · rename_i u w hsw
        cases hs
        simpa using hcons (e v).1 u w hsw x hfx
    leaf_sound := by
      intro v o hs x hfx
      simp only [step'] at hs
      split at hs
      · rename_i o₀ ho₀
        cases hs
        exact hleaf (e v).1 o ho₀ x hfx
      · cases hs
  }, hRle⟩

/-- Pull back a `SearchDag` along a map `g : I' → I` and output relabelling `h : O → O'`. -/
theorem comap {I I' O O' : Type*} {S : I → O → Prop} {S' : I' → O' → Prop}
    {F : Set (I → Bool)} {F' : Set (I' → Bool)}
    (D : SearchDag S F) (g : I' → I) (h : O → O')
    (hF : ∀ f ∈ F, (fun x => f (g x)) ∈ F')
    (hS : ∀ x o, S (g x) o → S' x (h o)) :
    ∃ D' : SearchDag S' F', D'.size = D.size := by
  refine ⟨{
    size := D.size
    size_pos := D.size_pos
    fn := fun v x => D.fn v (g x)
    mem_family := fun v => hF (D.fn v) (D.mem_family v)
    step := fun v => match D.step v with
      | Sum.inl o => Sum.inl (h o)
      | Sum.inr uw => Sum.inr uw
    dag_lt := by
      intro v u w hs
      cases hst : D.step v with
      | inl o => simp [hst] at hs
      | inr uw =>
        simp only [hst, Sum.inr.injEq] at hs
        subst hs
        exact D.dag_lt v u w hst
    root_eq_true := fun x => D.root_eq_true (g x)
    unique_root := by
      intro v hv
      obtain ⟨p, u, w, hsp, hvuw⟩ := D.unique_root v hv
      exact ⟨p, u, w, by simp [hsp], hvuw⟩
    internal_consistent := by
      intro v u w hs x hfx
      cases hst : D.step v with
      | inl o => simp [hst] at hs
      | inr uw =>
        simp only [hst, Sum.inr.injEq] at hs
        subst hs
        exact D.internal_consistent v u w hst (g x) hfx
    leaf_sound := by
      intro v o' hs x hfx
      cases hst : D.step v with
      | inl o =>
        simp only [hst, Sum.inl.injEq] at hs
        subst hs
        exact hS x o (D.leaf_sound v o hst (g x) hfx)
      | inr uw => simp [hst] at hs
  }, rfl⟩

end SearchDag

/-! ### 3. Falsified-clause search and conjunction-dags vs resolution -/

/-- A clause evaluates to `false` iff every literal in it is falsified. -/
theorem clause_eval_eq_false_iff {V : Type*} (σ : V → Bool) (c : Clause V) :
    Clause.eval σ c = false ↔ ∀ l ∈ c, σ l.1 ≠ l.2 := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  push Not
  rfl

/-- The falsified-clause search relation `Search(φ) ⊆ {0, 1}^V × Fin φ.length`: `(σ, i)` is valid
when `σ` falsifies the `i`-th clause of `φ`. -/
@[expose] def searchRel {V : Type*} (φ : CNF V) (σ : V → Bool) (i : Fin φ.length) : Prop :=
  Clause.eval σ φ[i] = false

/-- Characterization of `searchRel φ σ i`. -/
@[simp] theorem searchRel_iff {V : Type*} (φ : CNF V) (σ : V → Bool) (i : Fin φ.length) :
    searchRel φ σ i ↔ Clause.eval σ φ[i] = false := Iff.rfl

/-- The family of conjunctions of Boolean literals over `V`. -/
@[expose] def conjunctionFamily (V : Type*) : Set ((V → Bool) → Bool) :=
  {f | ∃ ls : List (Literal V), ∀ σ, f σ = ls.all (Literal.eval σ)}

/-- A conjunction-dag solving `Search(φ)`. -/
abbrev ConjunctionDag {V : Type*} (φ : CNF V) : Type _ :=
  SearchDag (searchRel φ) (conjunctionFamily V)

private theorem all_negate_eq_not_eval {V : Type*} (c : Clause V) (σ : V → Bool) :
    (c.map Std.Sat.Literal.negate).all (Literal.eval σ) = !(Clause.eval σ c) := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
    simp [Clause.eval_cons, Literal.eval_negate, ih]

/-- Resolution proofs with weakening (every line is in `φ`, a resolvent of two earlier lines, or a
weakening of an earlier line by adding a literal). -/
inductive ResolutionWeakProof {V : Type*} [DecidableEq V] (φ : CNF V) : List (Clause V) → Prop
  | nil : ResolutionWeakProof φ []
  | mem {ls : List (Clause V)} {c : Clause V} (h : ResolutionWeakProof φ ls) (hc : c ∈ φ) :
      ResolutionWeakProof φ (c :: ls)
  | resolvent {ls : List (Clause V)} {c₁ c₂ : Clause V} (v : V) (h : ResolutionWeakProof φ ls)
      (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      ResolutionWeakProof φ (c₁.resolvent c₂ v :: ls)
  | weaken {ls : List (Clause V)} {c : Clause V} (l : Literal V) (h : ResolutionWeakProof φ ls)
      (hc : c ∈ ls) : ResolutionWeakProof φ ((l :: c) :: ls)

/-- `φ` has a resolution refutation (with weakening) of at most `s` lines. -/
def RefutableInSizeWeak {V : Type*} [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls, ResolutionWeakProof φ ls ∧ [] ∈ ls ∧ ls.length ≤ s

/-- Every standard resolution proof is a resolution proof with weakening. -/
theorem resolutionWeakProof_of_isProof {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} (h : φ.IsProof ls) : ResolutionWeakProof φ ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem hc
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih => exact ih.resolvent v h₁ h₂ hv₁ hv₂

/-- Standard `RefutableInSize` implies `RefutableInSizeWeak`. -/
theorem refutableInSizeWeak_of_refutableInSize {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) : RefutableInSizeWeak φ s :=
  let ⟨ls, hp, hnil, hlen⟩ := h
  ⟨ls, resolutionWeakProof_of_isProof hp, hnil, hlen⟩

private theorem exists_weakProof_head_nil {V : Type*} [DecidableEq V] {φ : CNF V}
    {ls : List (Clause V)} (hp : ResolutionWeakProof φ ls) (hnil : [] ∈ ls) :
    ∃ ls', ResolutionWeakProof φ ([] :: ls') ∧ ls'.length + 1 ≤ ls.length := by
  induction hp with
  | nil => simp at hnil
  | @mem ls c h hc ih =>
    rcases List.mem_cons.1 hnil with rfl | hmem
    · exact ⟨ls, h.mem hc, le_rfl⟩
    · obtain ⟨ls', hp', hl'⟩ := ih hmem
      exact ⟨ls', hp', by simp; omega⟩
  | @resolvent ls c₁ c₂ v h h₁ h₂ hv₁ hv₂ ih =>
    rcases List.mem_cons.1 hnil with hEq | hmem
    · exact ⟨ls, hEq ▸ h.resolvent v h₁ h₂ hv₁ hv₂, le_rfl⟩
    · obtain ⟨ls', hp', hl'⟩ := ih hmem
      exact ⟨ls', hp', by simp; omega⟩
  | @weaken ls c l h hc ih =>
    rcases List.mem_cons.1 hnil with hEq | hmem
    · cases hEq
    · obtain ⟨ls', hp', hl'⟩ := ih hmem
      exact ⟨ls', hp', by simp; omega⟩

/-- Every resolution refutation (even with weakening) of size at most `s` yields a conjunction-dag
of size at most `s` solving `Search(φ)`. -/
theorem exists_conjunctionDag_of_refutableInSizeWeak {V : Type*} [DecidableEq V]
    {φ : CNF V} {s : ℕ} (h : RefutableInSizeWeak φ s) :
    ∃ D : ConjunctionDag φ, D.size ≤ s := by
  classical
  obtain ⟨ls₀, hp₀, hnil₀, hlen₀⟩ := h
  obtain ⟨tail, hp, hlen⟩ := exists_weakProof_head_nil hp₀ hnil₀
  set ls := [] :: tail
  have hpos : 0 < ls.length := Nat.succ_pos _
  let clauseAt : Fin ls.length → Clause V := fun v => ls[ls.length - 1 - v.val]'(by omega)
  have hroot_clause : clauseAt ⟨ls.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ = [] := by
    simp [clauseAt, ls]
  have hstep_all : ∀ (m : List (Clause V)), ResolutionWeakProof φ m →
      ∀ (j : ℕ) (hj : j < m.length),
        (∃ idx : Fin φ.length, φ[idx] = m[j]) ∨
        (∃ j₁ : ℕ, ∃ j₂ : ℕ, ∃ hj₁ : j₁ < m.length, ∃ hj₂ : j₂ < m.length, j < j₁ ∧ j < j₂ ∧
          ∀ σ, Clause.eval σ m[j] = false →
            Clause.eval σ (m[j₁]'hj₁) = false ∨ Clause.eval σ (m[j₂]'hj₂) = false) := by
    intro m hm
    induction hm with
    | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | @mem m c h hc ih =>
      intro j hj
      cases j with
      | zero =>
        obtain ⟨idx, hidx, hcEq⟩ := List.getElem_of_mem hc
        exact Or.inl ⟨⟨idx, hidx⟩, hcEq⟩
      | succ j' =>
        rcases ih j' (by simpa using hj) with
          ⟨idx, hidx⟩ | ⟨j₁, j₂, hj₁, hj₂, h1, h2, hsound⟩
        · exact Or.inl ⟨idx, hidx⟩
        · exact Or.inr ⟨j₁ + 1, j₂ + 1, by simp; omega, by simp; omega, by omega, by omega, hsound⟩
    | @resolvent m c₁ c₂ v h h₁ h₂ hv₁ hv₂ ih =>
      intro j hj
      cases j with
      | zero =>
        obtain ⟨j₁, hj₁, hc₁⟩ := List.getElem_of_mem h₁
        obtain ⟨j₂, hj₂, hc₂⟩ := List.getElem_of_mem h₂
        refine Or.inr ⟨j₁ + 1, j₂ + 1, by simp; omega, by simp; omega, by omega, by omega, ?_⟩
        intro σ hf
        by_contra hcon
        push Not at hcon
        have h1t : Clause.eval σ c₁ = true := by
          have := hcon.1
          simp only [List.getElem_cons_succ, hc₁] at this
          exact Bool.eq_true_of_not_eq_false this
        have h2t : Clause.eval σ c₂ = true := by
          have := hcon.2
          simp only [List.getElem_cons_succ, hc₂] at this
          exact Bool.eq_true_of_not_eq_false this
        have hrt := Clause.eval_resolvent v h1t h2t
        simp [hrt] at hf
      | succ j' =>
        rcases ih j' (by simpa using hj) with
          ⟨idx, hidx⟩ | ⟨j₁, j₂, hj₁, hj₂, h1, h2, hsound⟩
        · exact Or.inl ⟨idx, hidx⟩
        · exact Or.inr ⟨j₁ + 1, j₂ + 1, by simp; omega, by simp; omega, by omega, by omega, hsound⟩
    | @weaken m c l h hc ih =>
      intro j hj
      cases j with
      | zero =>
        obtain ⟨j₁, hj₁, hc₁⟩ := List.getElem_of_mem hc
        refine Or.inr ⟨j₁ + 1, j₁ + 1, by simp; omega, by simp; omega, by omega, by omega, ?_⟩
        intro σ hf
        simp only [List.getElem_cons_zero, Clause.eval_cons, Bool.or_eq_false_iff] at hf
        simp [hc₁, hf.2]
      | succ j' =>
        rcases ih j' (by simpa using hj) with
          ⟨idx, hidx⟩ | ⟨j₁, j₂, hj₁, hj₂, h1, h2, hsound⟩
        · exact Or.inl ⟨idx, hidx⟩
        · exact Or.inr ⟨j₁ + 1, j₂ + 1, by simp; omega, by simp; omega, by omega, by omega, hsound⟩
  let stepFun : Fin ls.length → Sum (Fin φ.length) (Fin ls.length × Fin ls.length) := fun v =>
    let j := ls.length - 1 - v.val
    have hj : j < ls.length := by omega
    if h1 : ∃ idx : Fin φ.length, φ[idx] = ls[j] then
      Sum.inl h1.choose
    else
      have h2 := (hstep_all ls hp j hj).resolve_left h1
      let j₁ := h2.choose
      let j₂ := h2.choose_spec.choose
      have hj₁ : j₁ < ls.length := h2.choose_spec.choose_spec.choose
      have hj₂ : j₂ < ls.length := h2.choose_spec.choose_spec.choose_spec.choose
      Sum.inr (⟨ls.length - 1 - j₁, by omega⟩, ⟨ls.length - 1 - j₂, by omega⟩)
  obtain ⟨D, hDle⟩ := SearchDag.ofAcyclic (S := searchRel φ) (F := conjunctionFamily V)
    (size := ls.length) hpos
    (fn := fun v σ => !(Clause.eval σ (clauseAt v)))
    (hmem := fun v => ⟨(clauseAt v).map Std.Sat.Literal.negate,
      fun σ => (all_negate_eq_not_eval (clauseAt v) σ).symm⟩)
    (step := stepFun)
    (hdag := by
      intro v u w hst
      dsimp only [stepFun] at hst
      split_ifs at hst with h1
      cases hst
      have h2 := (hstep_all ls hp (ls.length - 1 - v.val) (by omega)).resolve_left h1
      have hspec := h2.choose_spec.choose_spec.choose_spec.choose_spec
      have hbd1 : h2.choose < ls.length := h2.choose_spec.choose_spec.choose
      have hbd2 : h2.choose_spec.choose < ls.length :=
        h2.choose_spec.choose_spec.choose_spec.choose
      exact ⟨Fin.lt_def.2 (by dsimp only; omega), Fin.lt_def.2 (by dsimp only; omega)⟩)
    (hroot := fun σ => by simp [hroot_clause])
    (hcons := by
      intro v u w hst σ hfv
      dsimp only [stepFun] at hst
      split_ifs at hst with h1
      cases hst
      have h2 := (hstep_all ls hp (ls.length - 1 - v.val) (by omega)).resolve_left h1
      have hbd1 : h2.choose < ls.length := h2.choose_spec.choose_spec.choose
      have hbd2 : h2.choose_spec.choose < ls.length :=
        h2.choose_spec.choose_spec.choose_spec.choose
      have hsound := h2.choose_spec.choose_spec.choose_spec.choose_spec.2.2
      have hvf : Clause.eval σ (ls[ls.length - 1 - v.val]'(by omega)) = false := by
        simpa [clauseAt] using hfv
      rcases hsound σ hvf with hf1 | hf2
      · left
        have hi : ls.length - 1 - (ls.length - 1 - h2.choose) = h2.choose := by omega
        simpa only [clauseAt, Bool.not_eq_true', hi] using hf1
      · right
        have hi : ls.length - 1 - (ls.length - 1 - h2.choose_spec.choose) =
            h2.choose_spec.choose := by omega
        simpa only [clauseAt, Bool.not_eq_true', hi] using hf2)
    (hleaf := by
      intro v o hst σ hfv
      dsimp only [stepFun] at hst
      split_ifs at hst with h1
      cases hst
      have hvf : Clause.eval σ (ls[ls.length - 1 - v.val]'(by omega)) = false := by
        simpa [clauseAt] using hfv
      simpa [searchRel, h1.choose_spec] using hvf)
  exact ⟨D, hDle.trans (by simp [ls]; omega)⟩

private theorem subset_clause_of_falsifies_imp {V : Type*}
    {C D : Clause V} (hC : ∃ σ : V → Bool, Clause.eval σ C = false)
    (himp : ∀ σ : V → Bool, Clause.eval σ C = false → Clause.eval σ D = false) :
    ∀ l ∈ D, l ∈ C := by
  classical
  intro l hl
  by_contra hlC
  obtain ⟨σ, hσC⟩ := hC
  have hσC' := (clause_eval_eq_false_iff σ C).1 hσC
  by_cases hneg : l.negate ∈ C
  · have h1 := hσC' l.negate hneg
    have h2 := (clause_eval_eq_false_iff σ D).1 (himp σ hσC) l hl
    rcases l with ⟨v, b⟩
    simp only [Std.Sat.Literal.negate] at h1
    cases b <;> cases hσv : σ v <;> simp_all
  · let σ' := Function.update σ l.1 l.2
    have hσ'C : Clause.eval σ' C = false := by
      rw [clause_eval_eq_false_iff]
      intro l' hl'
      by_cases hv : l'.1 = l.1
      · rcases l with ⟨v, b⟩
        rcases l' with ⟨v', b'⟩
        dsimp only at hv
        subst hv
        cases hb : b <;> cases hb' : b'
        · exact absurd (by simpa [hb, hb'] using hl') hlC
        · exact absurd (by simpa [Std.Sat.Literal.negate, hb, hb'] using hl') hneg
        · exact absurd (by simpa [Std.Sat.Literal.negate, hb, hb'] using hl') hneg
        · exact absurd (by simpa [hb, hb'] using hl') hlC
      · dsimp only [σ']
        rw [Function.update_of_ne hv]
        exact hσC' l' hl'
    have hD := (clause_eval_eq_false_iff σ' D).1 (himp σ' hσ'C) l hl
    simp [σ'] at hD

private theorem clause_semantic_binary {V : Type*}
    {C A B : Clause V} (hC : ∃ σ : V → Bool, Clause.eval σ C = false)
    (himp : ∀ σ : V → Bool,
      Clause.eval σ C = false → Clause.eval σ A = false ∨ Clause.eval σ B = false) :
    (∀ l ∈ A, l ∈ C) ∨ (∀ l ∈ B, l ∈ C) ∨
      (∃ v : V, (∀ l ∈ A, l ∈ C ∨ l = (v, true)) ∧ (∀ l ∈ B, l ∈ C ∨ l = (v, false))) ∨
      (∃ v : V, (∀ l ∈ B, l ∈ C ∨ l = (v, true)) ∧ (∀ l ∈ A, l ∈ C ∨ l = (v, false))) := by
  classical
  by_cases hAC : ∀ l ∈ A, l ∈ C
  · exact Or.inl hAC
  by_cases hBC : ∀ l ∈ B, l ∈ C
  · exact Or.inr (Or.inl hBC)
  by_cases hAneg : ∃ l ∈ A, l.negate ∈ C
  · obtain ⟨l, hlA, hlnC⟩ := hAneg
    refine Or.inr (Or.inl (subset_clause_of_falsifies_imp hC fun σ hσC => ?_))
    rcases himp σ hσC with hAf | hBf
    · have h1 := (clause_eval_eq_false_iff σ C).1 hσC l.negate hlnC
      have h2 := (clause_eval_eq_false_iff σ A).1 hAf l hlA
      rcases l with ⟨v, b⟩
      simp only [Std.Sat.Literal.negate] at h1
      cases b <;> cases hσv : σ v <;> simp_all
    · exact hBf
  by_cases hBneg : ∃ l ∈ B, l.negate ∈ C
  · obtain ⟨l, hlB, hlnC⟩ := hBneg
    refine Or.inl (subset_clause_of_falsifies_imp hC fun σ hσC => ?_)
    rcases himp σ hσC with hAf | hBf
    · exact hAf
    · have h1 := (clause_eval_eq_false_iff σ C).1 hσC l.negate hlnC
      have h2 := (clause_eval_eq_false_iff σ B).1 hBf l hlB
      rcases l with ⟨v, b⟩
      simp only [Std.Sat.Literal.negate] at h1
      cases b <;> cases hσv : σ v <;> simp_all
  push Not at hAC hBC hAneg hBneg
  obtain ⟨l₁, hl₁A, hl₁C⟩ := hAC
  obtain ⟨l₂, hl₂B, hl₂C⟩ := hBC
  have hcomp : ∀ la ∈ A, la ∉ C → ∀ lb ∈ B, lb ∉ C → lb = la.negate := by
    intro la hlaA hlaC lb hlbB hlbC
    by_contra hne
    obtain ⟨σ, hσC⟩ := hC
    have hσC' := (clause_eval_eq_false_iff σ C).1 hσC
    have hvarA : ∀ l ∈ C, l.1 ≠ la.1 := by
      intro l hlC hv
      rcases la with ⟨v, b⟩; rcases l with ⟨v', b'⟩; dsimp only at hv; subst hv
      cases hb : b <;> cases hb' : b'
      · exact hlaC (by simpa [hb, hb'] using hlC)
      · exact hAneg _ hlaA (by simpa [Std.Sat.Literal.negate, hb, hb'] using hlC)
      · exact hAneg _ hlaA (by simpa [Std.Sat.Literal.negate, hb, hb'] using hlC)
      · exact hlaC (by simpa [hb, hb'] using hlC)
    have hvarB : ∀ l ∈ C, l.1 ≠ lb.1 := by
      intro l hlC hv
      rcases lb with ⟨v, b⟩; rcases l with ⟨v', b'⟩; dsimp only at hv; subst hv
      cases hb : b <;> cases hb' : b'
      · exact hlbC (by simpa [hb, hb'] using hlC)
      · exact hBneg _ hlbB (by simpa [Std.Sat.Literal.negate, hb, hb'] using hlC)
      · exact hBneg _ hlbB (by simpa [Std.Sat.Literal.negate, hb, hb'] using hlC)
      · exact hlbC (by simpa [hb, hb'] using hlC)
    let σ' := Function.update (Function.update σ la.1 la.2) lb.1 lb.2
    have hσ'C : Clause.eval σ' C = false := by
      rw [clause_eval_eq_false_iff]
      intro l hlC
      dsimp only [σ']
      rw [Function.update_of_ne (hvarB l hlC), Function.update_of_ne (hvarA l hlC)]
      exact hσC' l hlC
    have hσ'la : σ' la.1 = la.2 := by
      by_cases hvv : la.1 = lb.1
      · rcases la with ⟨va, ba⟩; rcases lb with ⟨vb, bb⟩
        dsimp only at hvv; subst hvv
        dsimp only [σ']
        rw [Function.update_self]
        cases ba <;> cases bb <;> simp_all [Std.Sat.Literal.negate]
      · dsimp only [σ']
        rw [Function.update_of_ne hvv, Function.update_self]
    have hσ'lb : σ' lb.1 = lb.2 := Function.update_self _ _ _
    rcases himp σ' hσ'C with hAf | hBf
    · exact absurd hσ'la ((clause_eval_eq_false_iff σ' A).1 hAf la hlaA)
    · exact absurd hσ'lb ((clause_eval_eq_false_iff σ' B).1 hBf lb hlbB)
  have h12 : l₂ = l₁.negate := hcomp l₁ hl₁A hl₁C l₂ hl₂B hl₂C
  have hAsub : ∀ l ∈ A, l ∈ C ∨ l = l₁ := by
    intro l hlA
    by_cases hlC : l ∈ C
    · exact Or.inl hlC
    · right
      have h1 := hcomp l hlA hlC l₂ hl₂B hl₂C
      have h2 := congrArg Std.Sat.Literal.negate h1
      rw [h12, negate_negate, negate_negate] at h2
      exact h2.symm
  have hBsub : ∀ l ∈ B, l ∈ C ∨ l = l₁.negate := by
    intro l hlB
    by_cases hlC : l ∈ C
    · exact Or.inl hlC
    · exact Or.inr (hcomp l₁ hl₁A hl₁C l hlB hlC)
  rcases l₁ with ⟨v, b⟩
  cases b with
  | true =>
    exact Or.inr (Or.inr (Or.inl ⟨v, hAsub, by simpa [Std.Sat.Literal.negate] using hBsub⟩))
  | false =>
    exact Or.inr (Or.inr (Or.inr ⟨v, by simpa [Std.Sat.Literal.negate] using hBsub, hAsub⟩))

/-- Every conjunction-dag of size at most `s` solving `Search(φ)` yields a standard resolution
refutation of `φ` of size at most `s`. -/
theorem refutableInSize_of_conjunctionDag {V : Type*} [DecidableEq V]
    {φ : CNF V} (D : ConjunctionDag φ) :
    φ.RefutableInSize D.size := by
  classical
  choose conjAt hconjAt using fun v => D.mem_family v
  let clauseAt : Fin D.size → Clause V := fun v => (conjAt v).map Std.Sat.Literal.negate
  have heval_clause : ∀ v σ, Clause.eval σ (clauseAt v) = !(D.fn v σ) := by
    intro v σ
    have h1 := all_negate_eq_not_eval (clauseAt v) σ
    have h2 : (clauseAt v).map Std.Sat.Literal.negate = conjAt v := by
      simp [clauseAt, List.map_map, Function.comp_def]
    rw [h2, ← hconjAt v σ] at h1
    rw [h1, Bool.not_not]
  have hbuild : ∀ (k : ℕ), k ≤ D.size →
      ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ k ∧
        ∀ (v : Fin D.size), v.val < k →
          (∀ σ, Clause.eval σ (clauseAt v) = true) ∨
          (∃ c ∈ ls, ∀ l ∈ c, l ∈ clauseAt v) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨[], .nil, le_rfl, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨ls, hp, hlen, hprev⟩ := ih (by omega)
      let v : Fin D.size := ⟨k, hk⟩
      by_cases htaut : ∀ σ, Clause.eval σ (clauseAt v) = true
      · refine ⟨ls, hp, by omega, fun v' hv' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hlt | heq
        · exact hprev v' hlt
        · exact Or.inl (by convert htaut; exact Fin.ext heq)
      · push Not at htaut
        have hsat : ∃ σ, Clause.eval σ (clauseAt v) = false := by
          obtain ⟨σ, hσ⟩ := htaut
          exact ⟨σ, Bool.eq_false_iff.2 hσ⟩
        have finish : ∀ (ls' : List (Clause V)), φ.IsProof ls' → ls'.length ≤ k + 1 →
            (∀ c ∈ ls, c ∈ ls') → (∃ c ∈ ls', ∀ l ∈ c, l ∈ clauseAt v) →
            ∃ ls'', φ.IsProof ls'' ∧ ls''.length ≤ k + 1 ∧
              ∀ (v' : Fin D.size), v'.val < k + 1 →
                (∀ σ, Clause.eval σ (clauseAt v') = true) ∨
                (∃ c ∈ ls'', ∀ l ∈ c, l ∈ clauseAt v') := by
          intro ls' hp' hlen' hsub hcur
          refine ⟨ls', hp', hlen', fun v' hv' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hlt | heq
          · rcases hprev v' hlt with ht | ⟨c, hc, hcs⟩
            · exact Or.inl ht
            · exact Or.inr ⟨c, hsub c hc, hcs⟩
          · exact Or.inr (by convert hcur; exact Fin.ext heq)
        cases hst : D.step v with
        | inl idx =>
          have hsub : ∀ l ∈ φ[idx], l ∈ clauseAt v :=
            subset_clause_of_falsifies_imp hsat fun σ hσ =>
              D.leaf_sound v idx hst σ (by have := heval_clause v σ; rw [hσ] at this; simp_all)
          exact finish (φ[idx] :: ls) (hp.mem (List.getElem_mem _)) (by simp; omega)
            (fun c hc => List.mem_cons_of_mem _ hc) ⟨φ[idx], List.mem_cons_self, hsub⟩
        | inr uw =>
          rcases uw with ⟨u, w⟩
          have ⟨huv, hwv⟩ := D.dag_lt v u w hst
          have himp : ∀ σ, Clause.eval σ (clauseAt v) = false →
              Clause.eval σ (clauseAt u) = false ∨ Clause.eval σ (clauseAt w) = false := by
            intro σ hσ
            have hfv : D.fn v σ = true := by
              have := heval_clause v σ; rw [hσ] at this; simp_all
            rcases D.internal_consistent v u w hst σ hfv with hfu | hfw
            · left; rw [heval_clause u σ, hfu]; rfl
            · right; rw [heval_clause w σ, hfw]; rfl
          rcases hprev u huv with hu_taut | ⟨cu, hcu_mem, hcu_sub⟩
          · have hsub_w : ∀ l ∈ clauseAt w, l ∈ clauseAt v :=
              subset_clause_of_falsifies_imp hsat fun σ hσ =>
                (himp σ hσ).resolve_left (by simp [hu_taut σ])
            rcases hprev w hwv with hw_taut | ⟨cw, hcw_mem, hcw_sub⟩
            · obtain ⟨σ, hσ⟩ := hsat
              have := (himp σ hσ).resolve_left (by simp [hu_taut σ])
              rw [hw_taut σ] at this; cases this
            · exact finish ls hp (by omega) (fun _ h => h)
                ⟨cw, hcw_mem, fun l hl => hsub_w l (hcw_sub l hl)⟩
          · rcases hprev w hwv with hw_taut | ⟨cw, hcw_mem, hcw_sub⟩
            · have hsub_u : ∀ l ∈ clauseAt u, l ∈ clauseAt v :=
                subset_clause_of_falsifies_imp hsat fun σ hσ =>
                  (himp σ hσ).resolve_right (by simp [hw_taut σ])
              exact finish ls hp (by omega) (fun _ h => h)
                ⟨cu, hcu_mem, fun l hl => hsub_u l (hcu_sub l hl)⟩
            · rcases clause_semantic_binary hsat himp with
                hAC | hBC | ⟨x, hAx, hBx⟩ | ⟨x, hBx, hAx⟩
              · exact finish ls hp (by omega) (fun _ h => h)
                  ⟨cu, hcu_mem, fun l hl => hAC l (hcu_sub l hl)⟩
              · exact finish ls hp (by omega) (fun _ h => h)
                  ⟨cw, hcw_mem, fun l hl => hBC l (hcw_sub l hl)⟩
              · by_cases hxu : (x, true) ∈ cu
                · by_cases hxw : (x, false) ∈ cw
                  · refine finish (cu.resolvent cw x :: ls)
                      (hp.resolvent x hcu_mem hcw_mem hxu hxw) (by simp; omega)
                      (fun _ hc => List.mem_cons_of_mem _ hc)
                      ⟨cu.resolvent cw x, List.mem_cons_self, fun l hl => ?_⟩
                    rcases Clause.mem_resolvent.1 hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
                    · exact (hAx l (hcu_sub l hl)).resolve_right hne
                    · exact (hBx l (hcw_sub l hl)).resolve_right hne
                  · exact finish ls hp (by omega) (fun _ h => h)
                      ⟨cw, hcw_mem, fun l hl => (hBx l (hcw_sub l hl)).resolve_right
                        fun he => hxw (he ▸ hl)⟩
                · exact finish ls hp (by omega) (fun _ h => h)
                    ⟨cu, hcu_mem, fun l hl => (hAx l (hcu_sub l hl)).resolve_right
                      fun he => hxu (he ▸ hl)⟩
              · by_cases hxw : (x, true) ∈ cw
                · by_cases hxu : (x, false) ∈ cu
                  · refine finish (cw.resolvent cu x :: ls)
                      (hp.resolvent x hcw_mem hcu_mem hxw hxu) (by simp; omega)
                      (fun _ hc => List.mem_cons_of_mem _ hc)
                      ⟨cw.resolvent cu x, List.mem_cons_self, fun l hl => ?_⟩
                    rcases Clause.mem_resolvent.1 hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
                    · exact (hBx l (hcw_sub l hl)).resolve_right hne
                    · exact (hAx l (hcu_sub l hl)).resolve_right hne
                  · exact finish ls hp (by omega) (fun _ h => h)
                      ⟨cu, hcu_mem, fun l hl => (hAx l (hcu_sub l hl)).resolve_right
                        fun he => hxu (he ▸ hl)⟩
                · exact finish ls hp (by omega) (fun _ h => h)
                    ⟨cw, hcw_mem, fun l hl => (hBx l (hcw_sub l hl)).resolve_right
                      fun he => hxw (he ▸ hl)⟩
  obtain ⟨ls, hp, hlen, hall⟩ := hbuild D.size le_rfl
  let r : Fin D.size := D.root
  have hroot_false : ∀ σ, Clause.eval σ (clauseAt r) = false := by
    intro σ
    have hr : D.fn r σ = true := D.root_eq_true σ
    rw [heval_clause r σ, hr]
    rfl
  rcases hall r r.isLt with htaut | ⟨c, hc_mem, hc_sub⟩
  · have h1 := htaut (fun _ => false)
    rw [hroot_false] at h1
    cases h1
  · have hc_nil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
      have hl' := hc_sub l hl
      have hfalse := (clause_eval_eq_false_iff (fun _ => l.2) (clauseAt r)).1
        (hroot_false (fun _ => l.2)) l hl'
      exact hfalse rfl
    exact ⟨ls, hp, hc_nil ▸ hc_mem, hlen⟩

/-- **Resolution vs Conjunction-DAGs.** An unsatisfiable CNF formula `φ` has a resolution
refutation of size at most `s` iff there is a conjunction-dag of size at most `s` solving
`Search(φ)`. -/
theorem resolution_iff_conjunctionDag {V : Type*} [DecidableEq V] (φ : CNF V) (s : ℕ) :
    φ.RefutableInSize s ↔ ∃ D : ConjunctionDag φ, D.size ≤ s :=
  ⟨fun h => exists_conjunctionDag_of_refutableInSizeWeak
      (refutableInSizeWeak_of_refutableInSize h),
   fun ⟨D, hD⟩ => (refutableInSize_of_conjunctionDag D).mono hD⟩

/-- Same equivalence when resolution proofs may also use the weakening rule. -/
theorem resolutionWeak_iff_conjunctionDag {V : Type*} [DecidableEq V] (φ : CNF V) (s : ℕ) :
    RefutableInSizeWeak φ s ↔ ∃ D : ConjunctionDag φ, D.size ≤ s :=
  ⟨exists_conjunctionDag_of_refutableInSizeWeak,
   fun ⟨D, hD⟩ => refutableInSizeWeak_of_refutableInSize
     ((refutableInSize_of_conjunctionDag D).mono hD)⟩

/-! ### 4. Semantic cutting planes and halfspace-dags -/

/-- The Boolean box axioms `xᵥ ≥ 0` and `-xᵥ ≥ -1` for all variables `v : V`. -/
def boxIneqs (V : Type*) : Set (Ineq V) :=
  {I | (∃ v : V, I = Ineq.nonneg v) ∨ (∃ v : V, I = Ineq.leOne v)}

/-- Every box axiom holds on every Boolean assignment. -/
theorem holds_of_mem_boxIneqs {V : Type*} {I : Ineq V} (hI : I ∈ boxIneqs V) (σ : V → Bool) :
    I.Holds σ := by
  rcases hI with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact Ineq.holds_nonneg σ v
  · exact Ineq.holds_leOne σ v

/-- A semantic cutting planes proof from an inequality system `Γ`: each line is either in `Γ`, or
semantically implied over `{0, 1}` assignments by two earlier lines. -/
inductive SemanticCP.IsProof {V : Type*} (Γ : Set (Ineq V)) : List (Ineq V) → Prop
  | nil : SemanticCP.IsProof Γ []
  | hyp {ls : List (Ineq V)} {I : Ineq V} (h : SemanticCP.IsProof Γ ls) (hI : I ∈ Γ) :
      SemanticCP.IsProof Γ (I :: ls)
  | infer {ls : List (Ineq V)} {I I₁ I₂ : Ineq V} (h : SemanticCP.IsProof Γ ls)
      (h₁ : I₁ ∈ ls) (h₂ : I₂ ∈ ls)
      (himp : ∀ σ : V → Bool, I₁.Holds σ → I₂.Holds σ → I.Holds σ) :
      SemanticCP.IsProof Γ (I :: ls)

/-- `Γ` has a semantic cutting planes refutation (deriving `0 ≥ 1`) of length at most `s`. -/
def SemanticCP.RefutableInSize {V : Type*} (Γ : Set (Ineq V)) (s : ℕ) : Prop :=
  ∃ ls, SemanticCP.IsProof Γ ls ∧ Ineq.contra ∈ ls ∧ ls.length ≤ s

/-- Every syntactic cutting planes proof from `Γ` is a semantic cutting planes proof from
`Γ ∪ boxIneqs V` of the exact same length. -/
theorem cuttingPlanes_to_semanticCP {V : Type*} {Γ : Set (Ineq V)} {ls : List (Ineq V)}
    (h : CuttingPlanes.IsProof Γ ls) :
    SemanticCP.IsProof (Γ ∪ boxIneqs V) ls := by
  induction h with
  | nil => exact .nil
  | hyp _ hI ih => exact ih.hyp (Or.inl hI)
  | nonneg _ v ih => exact ih.hyp (Or.inr (Or.inl ⟨v, rfl⟩))
  | leOne _ v ih => exact ih.hyp (Or.inr (Or.inr ⟨v, rfl⟩))
  | add _ hI hJ ih =>
    exact ih.infer hI hJ fun _ h1 h2 => h1.add h2
  | smul _ c _ hI ih =>
    exact ih.infer hI hI fun _ h1 _ => h1.nsmul c
  | div _ _ _ hdvd hI ih =>
    exact ih.infer hI hI fun _ h1 _ => h1.div hdvd

/-- Every syntactic cutting planes refutation of `φ` of length at most `s` is a semantic cutting
planes refutation of `φ.toIneqs ∪ boxIneqs V` of length at most `s`. -/
theorem cuttingPlanes_refutableInSize_to_semanticCP {V : Type*} [DecidableEq V]
    {φ : CNF V} {s : ℕ} (h : CuttingPlanes.RefutableInSize φ.toIneqs s) :
    SemanticCP.RefutableInSize (φ.toIneqs ∪ boxIneqs V) s :=
  let ⟨ls, hp, hbot, hlen⟩ := h
  ⟨ls, cuttingPlanes_to_semanticCP hp, hbot, hlen⟩

/-- The family of halfspace indicators over `{0, 1}^V`: `f σ = true ↔ ¬ I.Holds σ` for an integer
linear inequality `I` (equivalently, `<` halfspaces `∑ aᵥ xᵥ < b`, which equals
`∑ (-aᵥ) xᵥ ≥ 1 - b`). -/
@[expose] def halfspaceFamily (V : Type*) : Set ((V → Bool) → Bool) :=
  {f | ∃ I : Ineq V, ∀ σ, f σ = true ↔ ¬ I.Holds σ}

/-- Negating an integer linear inequality flips its satisfaction predicate:
`∑ (-aᵥ) xᵥ ≥ 1 - b ↔ ¬ (∑ aᵥ xᵥ ≥ b)`. -/
theorem mem_halfspaceFamily_of_holds {V : Type*} (I : Ineq V) (f : (V → Bool) → Bool)
    (hf : ∀ σ, f σ = true ↔ I.Holds σ) :
    f ∈ halfspaceFamily V := by
  let J : Ineq V := ⟨-I.coeff, 1 - I.bound⟩
  refine ⟨J, fun σ => ?_⟩
  rw [hf σ]
  have hlhs : J.lhs σ = (-1 : ℤ) * I.lhs σ :=
    Ineq.lhs_of_coeff_eq_smul σ (c := -1) (by simp [J])
  simp only [Ineq.Holds, J, hlhs]
  omega

/-- A halfspace-dag solving `Search(φ)`. -/
abbrev HalfspaceDag {V : Type*} (φ : CNF V) : Type _ :=
  SearchDag (searchRel φ) (halfspaceFamily V)

private theorem exists_semanticCP_head_contra {V : Type*} {Γ : Set (Ineq V)}
    {ls : List (Ineq V)} (hp : SemanticCP.IsProof Γ ls) (hbot : Ineq.contra ∈ ls) :
    ∃ tail, SemanticCP.IsProof Γ (Ineq.contra :: tail) ∧ tail.length + 1 ≤ ls.length := by
  induction hp with
  | nil => simp at hbot
  | @hyp ls I h hI ih =>
    rcases List.mem_cons.1 hbot with rfl | hm
    · exact ⟨ls, h.hyp hI, le_rfl⟩
    · obtain ⟨t, ht, hl⟩ := ih hm; exact ⟨t, ht, by simp; omega⟩
  | @infer ls I I₁ I₂ h h₁ h₂ himp ih =>
    rcases List.mem_cons.1 hbot with rfl | hm
    · exact ⟨ls, h.infer h₁ h₂ himp, le_rfl⟩
    · obtain ⟨t, ht, hl⟩ := ih hm; exact ⟨t, ht, by simp; omega⟩

/-- Every semantic cutting planes refutation of `φ` of size at most `s` yields a halfspace-dag of
size at most `s` solving `Search(φ)`. -/
theorem exists_halfspaceDag_of_semanticCP {V : Type*} [DecidableEq V]
    {φ : CNF V} {s : ℕ} (hunsat : ¬ φ.Satisfiable)
    (h : SemanticCP.RefutableInSize (φ.toIneqs ∪ boxIneqs V) s) :
    ∃ D : HalfspaceDag φ, D.size ≤ s := by
  classical
  have hφne : 0 < φ.length := by
    by_contra h0
    have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hunsat ⟨fun _ => false, by simp [hnil, CNF.eval]⟩
  obtain ⟨ls₀, hp₀, hbot₀, hlen₀⟩ := h
  obtain ⟨tail, hp, hlen⟩ := exists_semanticCP_head_contra hp₀ hbot₀
  set ls := Ineq.contra :: tail
  have hpos : 0 < ls.length := Nat.succ_pos _
  let ineqAt : Fin ls.length → Ineq V := fun v => ls[ls.length - 1 - v.val]'(by omega)
  have hroot_ineq : ineqAt ⟨ls.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ = Ineq.contra := by
    simp [ineqAt, ls]
  have hstep_all : ∀ (m : List (Ineq V)), SemanticCP.IsProof (φ.toIneqs ∪ boxIneqs V) m →
      ∀ (j : ℕ) (hj : j < m.length),
        (∃ idx : Fin φ.length, ∀ σ, ¬ (m[j]).Holds σ → Clause.eval σ φ[idx] = false) ∨
        (∃ j₁ : ℕ, ∃ j₂ : ℕ, ∃ hj₁ : j₁ < m.length, ∃ hj₂ : j₂ < m.length, j < j₁ ∧ j < j₂ ∧
          ∀ σ, ¬ (m[j]).Holds σ → ¬ (m[j₁]'hj₁).Holds σ ∨ ¬ (m[j₂]'hj₂).Holds σ) := by
    intro m hm
    induction hm with
    | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | @hyp m I h hI ih =>
      intro j hj
      cases j with
      | zero =>
        rcases hI with ⟨c, hc, rfl⟩ | hbox
        · obtain ⟨idx, hidx, hcEq⟩ := List.getElem_of_mem hc
          refine Or.inl ⟨⟨idx, hidx⟩, fun σ hf => ?_⟩
          have hcf : ¬ Clause.eval σ c = true := fun ht => hf ((Clause.holds_toIneq_iff σ c).2 ht)
          change Clause.eval σ φ[idx] = false
          rw [hcEq]
          exact Bool.eq_false_iff.2 hcf
        · exact Or.inl ⟨⟨0, hφne⟩, fun σ hf => absurd (holds_of_mem_boxIneqs hbox σ) hf⟩
      | succ j' =>
        rcases ih j' (by simpa using hj) with
          ⟨idx, hidx⟩ | ⟨j₁, j₂, hj₁, hj₂, h1, h2, hsound⟩
        · exact Or.inl ⟨idx, hidx⟩
        · exact Or.inr ⟨j₁ + 1, j₂ + 1, by simp; omega, by simp; omega, by omega, by omega, hsound⟩
    | @infer m I I₁ I₂ h h₁ h₂ himp ih =>
      intro j hj
      cases j with
      | zero =>
        obtain ⟨j₁, hj₁, hEq₁⟩ := List.getElem_of_mem h₁
        obtain ⟨j₂, hj₂, hEq₂⟩ := List.getElem_of_mem h₂
        refine Or.inr ⟨j₁ + 1, j₂ + 1, by simp; omega, by simp; omega, by omega, by omega, ?_⟩
        intro σ hf
        by_contra hcon
        push Not at hcon
        simp only [List.getElem_cons_succ, hEq₁, hEq₂] at hcon
        exact hf (himp σ hcon.1 hcon.2)
      | succ j' =>
        rcases ih j' (by simpa using hj) with
          ⟨idx, hidx⟩ | ⟨j₁, j₂, hj₁, hj₂, h1, h2, hsound⟩
        · exact Or.inl ⟨idx, hidx⟩
        · exact Or.inr ⟨j₁ + 1, j₂ + 1, by simp; omega, by simp; omega, by omega, by omega, hsound⟩
  let stepFun : Fin ls.length → Sum (Fin φ.length) (Fin ls.length × Fin ls.length) := fun v =>
    let j := ls.length - 1 - v.val
    have hj : j < ls.length := by omega
    if h1 : ∃ idx : Fin φ.length, ∀ σ, ¬ (ls[j]).Holds σ → Clause.eval σ φ[idx] = false then
      Sum.inl h1.choose
    else
      have h2 := (hstep_all ls hp j hj).resolve_left h1
      let j₁ := h2.choose
      let j₂ := h2.choose_spec.choose
      have hj₁ : j₁ < ls.length := h2.choose_spec.choose_spec.choose
      have hj₂ : j₂ < ls.length := h2.choose_spec.choose_spec.choose_spec.choose
      Sum.inr (⟨ls.length - 1 - j₁, by omega⟩, ⟨ls.length - 1 - j₂, by omega⟩)
  obtain ⟨D, hDle⟩ := SearchDag.ofAcyclic (S := searchRel φ) (F := halfspaceFamily V)
    (size := ls.length) hpos
    (fn := fun v σ => !decide ((ineqAt v).Holds σ))
    (hmem := fun v => ⟨ineqAt v, fun σ => by simp⟩)
    (step := stepFun)
    (hdag := by
      intro v u w hst
      dsimp only [stepFun] at hst
      split_ifs at hst with h1
      cases hst
      have h2 := (hstep_all ls hp (ls.length - 1 - v.val) (by omega)).resolve_left h1
      have hspec := h2.choose_spec.choose_spec.choose_spec.choose_spec
      have hbd1 : h2.choose < ls.length := h2.choose_spec.choose_spec.choose
      have hbd2 : h2.choose_spec.choose < ls.length :=
        h2.choose_spec.choose_spec.choose_spec.choose
      exact ⟨Fin.lt_def.2 (by dsimp only; omega), Fin.lt_def.2 (by dsimp only; omega)⟩)
    (hroot := fun σ => by simp [hroot_ineq, Ineq.not_holds_contra])
    (hcons := by
      intro v u w hst σ hfv
      dsimp only [stepFun] at hst
      split_ifs at hst with h1
      cases hst
      have h2 := (hstep_all ls hp (ls.length - 1 - v.val) (by omega)).resolve_left h1
      have hbd1 : h2.choose < ls.length := h2.choose_spec.choose_spec.choose
      have hbd2 : h2.choose_spec.choose < ls.length :=
        h2.choose_spec.choose_spec.choose_spec.choose
      have hsound := h2.choose_spec.choose_spec.choose_spec.choose_spec.2.2
      have hvf : ¬ (ls[ls.length - 1 - v.val]'(by omega)).Holds σ := by
        simpa [ineqAt] using hfv
      rcases hsound σ hvf with hf1 | hf2
      · left
        have hi : ls.length - 1 - (ls.length - 1 - h2.choose) = h2.choose := by omega
        simpa only [ineqAt, Bool.not_eq_true', decide_eq_false_iff_not, hi] using hf1
      · right
        have hi : ls.length - 1 - (ls.length - 1 - h2.choose_spec.choose) =
            h2.choose_spec.choose := by omega
        simpa only [ineqAt, Bool.not_eq_true', decide_eq_false_iff_not, hi] using hf2)
    (hleaf := by
      intro v o hst σ hfv
      dsimp only [stepFun] at hst
      split_ifs at hst with h1
      cases hst
      have hvf : ¬ (ls[ls.length - 1 - v.val]'(by omega)).Holds σ := by
        simpa [ineqAt] using hfv
      exact h1.choose_spec σ hvf)
  exact ⟨D, hDle.trans (by simp [ls]; omega)⟩

/-- Every halfspace-dag of size at most `s` solving `Search(φ)` yields a semantic cutting planes
refutation of `φ` of size at most `s`. -/
theorem semanticCP_of_halfspaceDag {V : Type*} [DecidableEq V]
    {φ : CNF V} (D : HalfspaceDag φ) :
    SemanticCP.RefutableInSize (φ.toIneqs ∪ boxIneqs V) D.size := by
  classical
  choose ineqAt hineqAt using fun v => D.mem_family v
  let lineAt : Fin D.size → Ineq V := fun v =>
    if v.val + 1 = D.size then Ineq.contra
    else match D.step v with
      | Sum.inl idx => (φ[idx]).toIneq
      | Sum.inr _ => ineqAt v
  have hstrong : ∀ v σ, (lineAt v).Holds σ → (ineqAt v).Holds σ := by
    intro v σ h
    simp only [lineAt] at h
    split_ifs at h with hr
    · exact absurd h (Ineq.not_holds_contra σ)
    · cases hst : D.step v with
      | inl idx =>
        rw [hst] at h
        by_contra hnf
        have hfn : D.fn v σ = true := (hineqAt v σ).2 hnf
        have hf := D.leaf_sound v idx hst σ hfn
        have ht := (Clause.holds_toIneq_iff σ φ[idx]).1 h
        rw [hf] at ht; cases ht
      | inr _ => rw [hst] at h; exact h
  have hbuild : ∀ (k : ℕ) (hk : k ≤ D.size),
      ∃ ls : List (Ineq V), SemanticCP.IsProof (φ.toIneqs ∪ boxIneqs V) ls ∧
        ls.length = k ∧ ∀ v : Fin D.size, v.val < k → lineAt v ∈ ls := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], .nil, rfl, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨ls, hp, hlen, hmem⟩ := ih (by omega)
      let v : Fin D.size := ⟨k, hk⟩
      have hp' : SemanticCP.IsProof (φ.toIneqs ∪ boxIneqs V) (lineAt v :: ls) := by
        cases hst : D.step v with
        | inl idx =>
          by_cases hr : v.val + 1 = D.size
          · have hr' : k + 1 = D.size := hr
            have hnil : φ[idx] = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
              have hroot : D.fn v (fun _ => l.2) = true := by
                have hvEq : v = D.root := Fin.ext (by dsimp only [SearchDag.root, v]; omega)
                rw [hvEq]; exact D.root_eq_true _
              have hf := D.leaf_sound v idx hst (fun _ => l.2) hroot
              exact (clause_eval_eq_false_iff _ _).1 hf l hl rfl
            have hcontra_mem : Ineq.contra ∈ φ.toIneqs :=
              ⟨φ[idx], List.getElem_mem _, by simp [hnil]⟩
            simpa [lineAt, hr] using hp.hyp (Or.inl hcontra_mem)
          · have hI : (φ[idx]).toIneq ∈ φ.toIneqs := ⟨φ[idx], List.getElem_mem _, rfl⟩
            simpa [lineAt, hr, hst] using hp.hyp (Or.inl hI)
        | inr uw =>
          rcases uw with ⟨u, w⟩
          have ⟨huv, hwv⟩ := D.dag_lt v u w hst
          refine hp.infer (hmem u huv) (hmem w hwv) fun σ hu hw => ?_
          have hu' := hstrong u σ hu
          have hw' := hstrong w σ hw
          have hfv : D.fn v σ ≠ true := by
            intro hft
            rcases D.internal_consistent v u w hst σ hft with h1 | h2
            · exact (hineqAt u σ).1 h1 hu'
            · exact (hineqAt w σ).1 h2 hw'
          by_cases hr : v.val + 1 = D.size
          · have hr' : k + 1 = D.size := hr
            have hvEq : v = D.root := Fin.ext (by dsimp only [SearchDag.root, v]; omega)
            exact absurd (hvEq ▸ D.root_eq_true σ) hfv
          · simp only [lineAt, hr, ↓reduceIte, hst]
            by_contra hnv
            exact hfv ((hineqAt v σ).2 hnv)
      refine ⟨lineAt v :: ls, hp', by simp [hlen], fun v' hv' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv' with hlt | heq
      · exact List.mem_cons_of_mem _ (hmem v' hlt)
      · have : v' = v := Fin.ext heq
        subst this; exact List.mem_cons_self
  obtain ⟨ls, hp, hlen, hmem⟩ := hbuild D.size le_rfl
  have hroot_line : lineAt D.root = Ineq.contra := by
    have hpos := D.size_pos
    simp [lineAt, SearchDag.root]
    omega
  exact ⟨ls, hp, hroot_line ▸ hmem D.root D.root.isLt, hlen.le⟩

/-- **Semantic Cutting Planes vs Halfspace-DAGs.** For any unsatisfiable CNF formula `φ`, there is
a semantic cutting planes refutation of `φ` of size at most `s` iff there is a halfspace-dag of
size at most `s` solving `Search(φ)`. -/
theorem semanticCP_iff_halfspaceDag {V : Type*} [DecidableEq V] {φ : CNF V}
    (hunsat : ¬ φ.Satisfiable) (s : ℕ) :
    SemanticCP.RefutableInSize (φ.toIneqs ∪ boxIneqs V) s ↔ ∃ D : HalfspaceDag φ, D.size ≤ s :=
  ⟨exists_halfspaceDag_of_semanticCP hunsat,
   fun ⟨D, hD⟩ =>
     let ⟨ls, hp, hbot, hlen⟩ := semanticCP_of_halfspaceDag D
     ⟨ls, hp, hbot, hlen.trans hD⟩⟩

end CslibFrontier.ProofComplexity
