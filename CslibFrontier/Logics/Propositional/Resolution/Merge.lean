module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Merge Resolution, Input Resolution, and 1-Empowering Clauses

Formalizes input resolution, unit resolution, 1-empowering and absorbed clauses, merge resolution
proof systems (`RML`, `RMA`, `REL`, `LRML`, `LRMA`, and `LREML`), and the linear-overhead
simulation of general DAG resolution by locally regular empowering merge resolution (`LREML`).

Built directly on `Cslib.Logic.PL.Literal` and `Cslib.Logic.PL.ClauseSet`, clauses are represented
as non-tautological finite sets of literals (`Finset (Literal V)`).

## Main definitions

* `CslibFrontier.Logics.Propositional.Resolution.Merge.NonTautological`, `resolvent`,
  `IsResStep`, `IsMerge`, `resolventLit`, `IsResStepLit`, `IsMergeLit`: syntactic resolution steps
  and merge steps (where the two premises share at least one non-pivot literal).
* `CslibFrontier.Logics.Propositional.Resolution.Merge.InputDeriv`, `InputDeriv.IsStronglyRegular`:
  input (centipede) resolution derivations and strong regularity (no pivot variable recurs in any
  subsequent spine clause).
* `CslibFrontier.Logics.Propositional.Resolution.Merge.UnitDerives`, `InputClosure`, `UPClosed`,
  `IsOneEmpowering`, `IsAbsorbed`: unit resolution, input-resolution closure, unit-propagation
  closure, 1-empowering clauses, and absorbed clauses.
* `CslibFrontier.Logics.Propositional.Resolution.Merge.InputSeq`, `InputSeq.IsRML`,
  `InputSeq.IsRMA`, `InputSeq.IsREL`, `InputSeq.IsLocallyRegular`, `InputSeq.IsLRML`,
  `InputSeq.IsLRMA`, `InputSeq.IsLREML`: input-structured merge resolution proof systems.
* `CslibFrontier.Logics.Propositional.Resolution.Merge.ResDeriv`: general DAG resolution
  derivations.

## Main results

* `inputClosure_iff_unitDerives_empty`: a non-tautological clause lies in the input-resolution
  closure of a clause set iff adding its negated literals yields a unit refutation.
* `exists_short_stronglyRegular_inputDeriv`: every clause in the input-resolution closure of `D`
  has a subclause derivable by a strongly regular input derivation of length at most the number of
  variables occurring in `D`.
* `isMerge_of_isAbsorbed_of_isOneEmpowering` and `InputDeriv.exists_first_empowering_merge`: a
  1-empowering resolvent of two absorbed clauses must be a merge, and the first 1-empowering spine
  clause of an input derivation is produced by a merge step.
* `inputClosure_of_isAbsorbed`: the resolvent of two absorbed clauses lies in the input-resolution
  closure.
* `InputSeq.IsREL.isRMA`: every derivation in `REL` is a derivation in `RMA`.
* `exists_lreml_refutation_of_resDeriv`: any DAG resolution refutation of length `L` of a CNF over
  `n` variables can be simulated by an `LREML` refutation of length at most `2 * n * L + n`.
-/

public section

namespace CslibFrontier.Logics.Propositional.Resolution.Merge

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Literals, clauses, semantics, and syntactic resolution -/

/-- The opposite (negated) literal of `l = (v, b)`, namely `(v, !b)`. -/
@[expose] def negLit (l : Literal V) : Literal V := (l.1, !l.2)

/-- Negating a literal twice returns the original literal. -/
@[simp] theorem negLit_negLit (l : Literal V) : negLit (negLit l) = l := by
  rcases l with ⟨v, b⟩; simp [negLit]

/-- Negating a literal preserves its variable. -/
@[simp] theorem negLit_fst (l : Literal V) : (negLit l).1 = l.1 := rfl

/-- Negating a literal flips its polarity. -/
@[simp] theorem negLit_snd (l : Literal V) : (negLit l).2 = !l.2 := rfl

/-- A literal is never equal to its negation. -/
theorem negLit_ne_self (l : Literal V) : negLit l ≠ l := by
  rcases l with ⟨v, b⟩; cases b <;> simp [negLit]

/-- Literal negation is injective. -/
theorem negLit_injective : Function.Injective (negLit (V := V)) :=
  Function.Involutive.injective negLit_negLit

/-- The finite set of variables occurring in a set-clause `C`. -/
@[expose] def clauseVars [DecidableEq V] (C : Finset (Literal V)) : Finset V :=
  C.image Prod.fst

/-- Membership characterization for `clauseVars`. -/
theorem mem_clauseVars [DecidableEq V] {C : Finset (Literal V)} {v : V} :
    v ∈ clauseVars C ↔ ∃ b : Bool, (v, b) ∈ C := by
  simp only [clauseVars, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨_, b, hb, rfl⟩; exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩; exact ⟨v, b, hb, rfl⟩

/-- The finite set of variables occurring in a clause set `F`. -/
@[expose] def formulaVars [DecidableEq V] (F : ClauseSet V) : Finset V :=
  F.biUnion clauseVars

/-- Membership characterization for `formulaVars`. -/
theorem mem_formulaVars [DecidableEq V] {F : ClauseSet V} {v : V} :
    v ∈ formulaVars F ↔ ∃ C ∈ F, ∃ b : Bool, (v, b) ∈ C := by
  simp only [formulaVars, Finset.mem_biUnion, mem_clauseVars]

/-- A set-clause is non-tautological if it contains no pair of opposite literals. -/
@[expose] def NonTautological (C : Finset (Literal V)) : Prop :=
  ∀ v : V, ¬ ((v, true) ∈ C ∧ (v, false) ∈ C)

/-- The empty clause is non-tautological. -/
@[simp] theorem nonTautological_empty : NonTautological (∅ : Finset (Literal V)) := by
  intro v h; exact Finset.notMem_empty _ h.1

/-- Any singleton clause is non-tautological. -/
theorem nonTautological_singleton (l : Literal V) : NonTautological ({l} : Finset (Literal V)) := by
  intro v ⟨h1, h2⟩
  rw [Finset.mem_singleton] at h1 h2
  have := h1.trans h2.symm
  simp at this

/-- Any subclause of a non-tautological clause is non-tautological. -/
theorem NonTautological.subset {C₁ C₂ : Finset (Literal V)} (h : NonTautological C₂)
    (hsub : C₁ ⊆ C₂) : NonTautological C₁ :=
  fun v ⟨h1, h2⟩ => h v ⟨hsub h1, hsub h2⟩

/-- In a non-tautological clause, if `l ∈ C` then `negLit l ∉ C`. -/
theorem NonTautological.negLit_notMem {C : Finset (Literal V)} (h : NonTautological C)
    {l : Literal V} (hl : l ∈ C) : negLit l ∉ C := by
  rcases l with ⟨v, b⟩
  cases b with
  | true => exact fun hn => h v ⟨hl, hn⟩
  | false => exact fun hn => h v ⟨hn, hl⟩

/-- A clause `C` is satisfied by a total Boolean assignment `σ : V → Bool`. -/
@[expose] def ClauseSat (σ : V → Bool) (C : Finset (Literal V)) : Prop :=
  ∃ l ∈ C, σ l.1 = l.2

/-- A clause set `F` semantically entails a clause `C`. -/
@[expose] def Entails (F : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  ∀ σ : V → Bool, F.Sat σ → ClauseSat σ C

/-- Every clause in `F` is entailed by `F`. -/
theorem entails_of_mem {F : ClauseSet V} {C : Finset (Literal V)} (hC : C ∈ F) :
    Entails F C :=
  fun _ hσ => hσ C hC

/-- The set-based resolvent of `C₁` (containing `(v, true)`) and `C₂` (containing `(v, false)`)
on pivot variable `v`. -/
@[expose] def resolvent [DecidableEq V] (C₁ C₂ : Finset (Literal V)) (v : V) :
    Finset (Literal V) :=
  C₁.erase (v, true) ∪ C₂.erase (v, false)

/-- Membership in `resolvent`. -/
theorem mem_resolvent [DecidableEq V] {C₁ C₂ : Finset (Literal V)} {v : V} {l : Literal V} :
    l ∈ resolvent C₁ C₂ v ↔ (l ≠ (v, true) ∧ l ∈ C₁) ∨ (l ≠ (v, false) ∧ l ∈ C₂) := by
  simp [resolvent]

/-- Soundness of resolution on `ClauseSat`. -/
theorem clauseSat_resolvent [DecidableEq V] {σ : V → Bool} {C₁ C₂ : Finset (Literal V)} (v : V)
    (h₁ : ClauseSat σ C₁) (h₂ : ClauseSat σ C₂) : ClauseSat σ (resolvent C₁ C₂ v) := by
  obtain ⟨l₁, hl₁, he₁⟩ := h₁
  obtain ⟨l₂, hl₂, he₂⟩ := h₂
  cases hv : σ v
  · refine ⟨l₁, mem_resolvent.2 (Or.inl ⟨?_, hl₁⟩), he₁⟩
    rintro rfl; simp [hv] at he₁
  · refine ⟨l₂, mem_resolvent.2 (Or.inr ⟨?_, hl₂⟩), he₂⟩
    rintro rfl; simp [hv] at he₂

/-- A valid syntactic resolution step resolving `C₁` (containing `(v, true)`) and `C₂` (containing
`(v, false)`) into a non-tautological resolvent `C`. -/
structure IsResStep [DecidableEq V] (C₁ C₂ : Finset (Literal V)) (v : V)
    (C : Finset (Literal V)) : Prop where
  /-- The positive pivot literal occurs in `C₁`. -/
  pos_mem : (v, true) ∈ C₁
  /-- The negative pivot literal occurs in `C₂`. -/
  neg_mem : (v, false) ∈ C₂
  /-- The conclusion equals the resolvent of `C₁` and `C₂` on `v`. -/
  eq_resolvent : C = resolvent C₁ C₂ v
  /-- The resolvent is non-tautological. -/
  nonTaut : NonTautological C

/-- A resolution step on `v` is a **merge** if `C₁ \ {(v, true)}` and `C₂ \ {(v, false)}` share
at least one literal. -/
@[expose] def IsMerge [DecidableEq V] (C₁ C₂ : Finset (Literal V)) (v : V) : Prop :=
  ∃ l : Literal V, l ∈ C₁.erase (v, true) ∧ l ∈ C₂.erase (v, false)

/-- Literal-oriented resolvent of `C₁` (containing `l`) and `C₂` (containing `negLit l`). -/
@[expose] def resolventLit [DecidableEq V] (C₁ C₂ : Finset (Literal V)) (l : Literal V) :
    Finset (Literal V) :=
  C₁.erase l ∪ C₂.erase (negLit l)

/-- Membership in `resolventLit`. -/
theorem mem_resolventLit [DecidableEq V] {C₁ C₂ : Finset (Literal V)} {l m : Literal V} :
    m ∈ resolventLit C₁ C₂ l ↔ (m ≠ l ∧ m ∈ C₁) ∨ (m ≠ negLit l ∧ m ∈ C₂) := by
  simp [resolventLit]

/-- Soundness of literal-oriented resolution. -/
theorem clauseSat_resolventLit [DecidableEq V] {σ : V → Bool} {C₁ C₂ : Finset (Literal V)}
    {l : Literal V} (h₁ : ClauseSat σ C₁) (h₂ : ClauseSat σ C₂) :
    ClauseSat σ (resolventLit C₁ C₂ l) := by
  rcases l with ⟨v, b⟩
  cases b with
  | true => exact clauseSat_resolvent v h₁ h₂
  | false =>
    have heq : resolventLit C₁ C₂ (v, false) = resolvent C₂ C₁ v := by
      simp [resolventLit, resolvent, negLit, Finset.union_comm]
    rw [heq]
    exact clauseSat_resolvent v h₂ h₁

/-- A valid literal-oriented resolution step resolving `C₁` (containing `l`) and `C₂` (containing
`negLit l`) into a non-tautological resolvent `C`. -/
structure IsResStepLit [DecidableEq V] (C₁ C₂ : Finset (Literal V)) (l : Literal V)
    (C : Finset (Literal V)) : Prop where
  /-- The pivot literal occurs in `C₁`. -/
  left_mem : l ∈ C₁
  /-- The negated pivot literal occurs in `C₂`. -/
  right_mem : negLit l ∈ C₂
  /-- The conclusion equals the literal-oriented resolvent. -/
  eq_resolvent : C = resolventLit C₁ C₂ l
  /-- The resolvent is non-tautological. -/
  nonTaut : NonTautological C

/-- Literal-oriented merge predicate. -/
@[expose] def IsMergeLit [DecidableEq V] (C₁ C₂ : Finset (Literal V)) (l : Literal V) : Prop :=
  ∃ m : Literal V, m ∈ C₁.erase l ∧ m ∈ C₂.erase (negLit l)

/-- Symmetry of `IsMergeLit`. -/
theorem isMergeLit_symm [DecidableEq V] {C₁ C₂ : Finset (Literal V)} {l : Literal V} :
    IsMergeLit C₁ C₂ l ↔ IsMergeLit C₂ C₁ (negLit l) := by
  simp only [IsMergeLit, negLit_negLit]
  exact ⟨fun ⟨m, h1, h2⟩ => ⟨m, h2, h1⟩, fun ⟨m, h1, h2⟩ => ⟨m, h2, h1⟩⟩

/-- Converting `IsResStepLit` to `IsResStep` by inspecting polarity. -/
theorem IsResStepLit.toIsResStep [DecidableEq V] {C₁ C₂ C : Finset (Literal V)} {v : V} {b : Bool}
    (h : IsResStepLit C₁ C₂ (v, b) C) :
    (b = true ∧ IsResStep C₁ C₂ v C) ∨ (b = false ∧ IsResStep C₂ C₁ v C) := by
  cases b with
  | true => exact Or.inl ⟨rfl, h.left_mem, h.right_mem, h.eq_resolvent, h.nonTaut⟩
  | false =>
    refine Or.inr ⟨rfl, h.right_mem, h.left_mem, ?_, h.nonTaut⟩
    rw [h.eq_resolvent]
    simp [resolventLit, resolvent, negLit, Finset.union_comm]

/-! ### Input resolution derivations and strong regularity -/

/-- A single step in an input resolution derivation. -/
structure InputStep (V : Type*) where
  /-- The side axiom clause used in this step. -/
  side : Finset (Literal V)
  /-- The pivot literal present in the current spine clause. -/
  lit : Literal V
  /-- The resulting spine clause. -/
  concl : Finset (Literal V)

/-- Spine clause at position `i ≤ steps.length` given starting clause `start` and `steps`. -/
@[expose] def inputSpine (start : Finset (Literal V)) (steps : List (InputStep V))
    (i : ℕ) (hi : i ≤ steps.length) : Finset (Literal V) :=
  match i with
  | 0 => start
  | j + 1 => (steps[j]'hi).concl

/-- An input (centipede) resolution derivation from a clause set `F`. -/
structure InputDeriv [DecidableEq V] (F : ClauseSet V) where
  /-- The starting axiom clause. -/
  start : Finset (Literal V)
  /-- The starting clause belongs to `F`. -/
  start_mem : start ∈ F
  /-- The starting clause is non-tautological. -/
  start_nonTaut : NonTautological start
  /-- The sequence of input resolution steps. -/
  steps : List (InputStep V)
  /-- Every step resolves the previous spine clause with a non-tautological side axiom in `F`. -/
  valid : ∀ (i : ℕ) (hi : i < steps.length),
    steps[i].side ∈ F ∧ NonTautological steps[i].side ∧
      IsResStepLit (inputSpine start steps i (Nat.le_of_lt hi))
        steps[i].side steps[i].lit steps[i].concl

namespace InputDeriv

variable [DecidableEq V] {F G : ClauseSet V}

/-- The length (number of resolution steps) of an input derivation. -/
@[expose] def length (d : InputDeriv F) : ℕ := d.steps.length

/-- The spine clause at position `i ≤ d.length`. -/
@[expose] def spineAt (d : InputDeriv F) (i : ℕ) (hi : i ≤ d.length) : Finset (Literal V) :=
  inputSpine d.start d.steps i hi

/-- The final conclusion clause of an input derivation. -/
@[expose] def concl (d : InputDeriv F) : Finset (Literal V) :=
  d.spineAt d.length le_rfl

/-- At `i = 0`, `spineAt` is `start`. -/
@[simp] theorem spineAt_zero (d : InputDeriv F) : d.spineAt 0 (Nat.zero_le _) = d.start := rfl

/-- At `i + 1`, `spineAt` is `(d.steps[i]).concl`. -/
@[simp] theorem spineAt_succ (d : InputDeriv F) (i : ℕ) (hi : i < d.length) :
    d.spineAt (i + 1) hi = (d.steps[i]'hi).concl := rfl

/-- Every spine clause is non-tautological. -/
theorem nonTautological_spineAt (d : InputDeriv F) (i : ℕ) (hi : i ≤ d.length) :
    NonTautological (d.spineAt i hi) := by
  cases i with
  | zero => exact d.start_nonTaut
  | succ j => rw [spineAt_succ]; exact (d.valid j hi).2.2.nonTaut

/-- The conclusion of an input derivation is non-tautological. -/
theorem nonTautological_concl (d : InputDeriv F) : NonTautological d.concl :=
  d.nonTautological_spineAt d.length le_rfl

/-- Every spine clause is semantically entailed by `F`. -/
theorem entails_spineAt (d : InputDeriv F) :
    ∀ (i : ℕ) (hi : i ≤ d.length), Entails F (d.spineAt i hi) := by
  intro i
  induction i with
  | zero => intro _; exact entails_of_mem d.start_mem
  | succ j ih =>
    intro hi
    rw [spineAt_succ]
    have hstep := d.valid j hi
    intro σ hσ
    rw [hstep.2.2.eq_resolvent]
    exact clauseSat_resolventLit (ih (Nat.le_of_lt hi) σ hσ) (entails_of_mem hstep.1 σ hσ)

/-- The conclusion of an input derivation is semantically entailed by `F`. -/
theorem entails_concl (d : InputDeriv F) : Entails F d.concl :=
  d.entails_spineAt d.length le_rfl

/-- Whether step `i < d.length` is a merge inference. -/
@[expose] def IsMergeStep (d : InputDeriv F) (i : ℕ) (hi : i < d.length) : Prop :=
  IsMergeLit (d.spineAt i (Nat.le_of_lt hi)) (d.steps[i]'hi).side (d.steps[i]'hi).lit

/-- Whether `d` contains at least one merge step. -/
@[expose] def HasMerge (d : InputDeriv F) : Prop :=
  ∃ (i : ℕ) (hi : i < d.length), d.IsMergeStep i hi

/-- Whether the final inference of `d` exists and is a merge. -/
@[expose] def ConclIsMerge (d : InputDeriv F) : Prop :=
  ∃ (hpos : 0 < d.length), d.IsMergeStep (d.length - 1) (Nat.sub_lt hpos Nat.one_pos)

/-- If the conclusion is a merge, then `d` contains a merge. -/
theorem ConclIsMerge.hasMerge {d : InputDeriv F} (h : d.ConclIsMerge) : d.HasMerge :=
  let ⟨hpos, hm⟩ := h
  ⟨d.length - 1, Nat.sub_lt hpos Nat.one_pos, hm⟩

/-- An input derivation is **strongly regular** if no pivot variable reappears in any subsequent
spine clause. -/
@[expose] def IsStronglyRegular (d : InputDeriv F) : Prop :=
  ∀ (i : ℕ) (hi : i < d.length) (j : ℕ) (hj : j ≤ d.length),
    i < j → (d.steps[i]'hi).lit.1 ∉ clauseVars (d.spineAt j hj)

/-- In a strongly regular input derivation, all pivot variables are pairwise distinct. -/
theorem IsStronglyRegular.pivots_nodup {d : InputDeriv F} (hsr : d.IsStronglyRegular) :
    (d.steps.map (fun s => s.lit.1)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  simp only [List.getElem_map] at hab
  by_contra hne
  have ha : a.1 < d.length := by simpa [length] using a.2
  have hb : b.1 < d.length := by simpa [length] using b.2
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
  · exact hsr a.1 ha b.1 (Nat.le_of_lt hb) h
      (hab ▸ mem_clauseVars.2 ⟨_, (d.valid b.1 hb).2.2.left_mem⟩)
  · exact hsr b.1 hb a.1 (Nat.le_of_lt ha) h
      (hab.symm ▸ mem_clauseVars.2 ⟨_, (d.valid a.1 ha).2.2.left_mem⟩)

/-- Every pivot variable in an input derivation belongs to `formulaVars F`. -/
theorem pivot_mem_formulaVars (d : InputDeriv F) (i : ℕ) (hi : i < d.length) :
    (d.steps[i]'hi).lit.1 ∈ formulaVars F :=
  mem_formulaVars.2 ⟨(d.steps[i]'hi).side, (d.valid i hi).1, !(d.steps[i]'hi).lit.2,
    (d.valid i hi).2.2.right_mem⟩

/-- A strongly regular input derivation from `F` has length at most `(formulaVars F).card`. -/
theorem IsStronglyRegular.length_le_card_vars {d : InputDeriv F} (hsr : d.IsStronglyRegular) :
    d.length ≤ (formulaVars F).card := by
  have hsub : (d.steps.map (fun s => s.lit.1)).toFinset ⊆ formulaVars F := by
    intro v hv
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨s, hs, rfl⟩ := hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact d.pivot_mem_formulaVars i hi
  calc d.length = (d.steps.map (fun s => s.lit.1)).length := by simp [length]
    _ = (d.steps.map (fun s => s.lit.1)).toFinset.card :=
      (List.toFinset_card_of_nodup hsr.pivots_nodup).symm
    _ ≤ (formulaVars F).card := Finset.card_le_card hsub

/-- Zero-step input derivation from a single axiom in `F`. -/
@[expose] def ofAxiom {C : Finset (Literal V)} (hC : C ∈ F) (hnt : NonTautological C) :
    InputDeriv F where
  start := C
  start_mem := hC
  start_nonTaut := hnt
  steps := []
  valid _ hi := absurd hi (Nat.not_lt_zero _)

/-- A zero-step input derivation is strongly regular. -/
theorem isStronglyRegular_ofAxiom {C : Finset (Literal V)} (hC : C ∈ F)
    (hnt : NonTautological C) : (ofAxiom hC hnt).IsStronglyRegular :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Lifting an input derivation along a formula inclusion `F ⊆ G`. -/
@[expose] def mono (d : InputDeriv F) (hFG : F ⊆ G) : InputDeriv G where
  start := d.start
  start_mem := hFG d.start_mem
  start_nonTaut := d.start_nonTaut
  steps := d.steps
  valid i hi := ⟨hFG (d.valid i hi).1, (d.valid i hi).2.1, (d.valid i hi).2.2⟩

/-- Lifting preserves length. -/
@[simp] theorem length_mono (d : InputDeriv F) (hFG : F ⊆ G) : (d.mono hFG).length = d.length := rfl

omit [DecidableEq V] in
private theorem inputSpine_append_left (start : Finset (Literal V))
    (s₁ s₂ : List (InputStep V)) (i : ℕ) (hi : i ≤ s₁.length) :
    inputSpine start (s₁ ++ s₂) i (le_trans hi (by simp)) = inputSpine start s₁ i hi := by
  cases i with
  | zero => rfl
  | succ j =>
    simp only [inputSpine]
    exact congrArg InputStep.concl (List.getElem_append_left (Nat.lt_of_succ_le hi))

/-- Appending one resolution step to an input derivation. -/
@[expose] def snoc (d : InputDeriv F) (side : Finset (Literal V)) (hside : side ∈ F)
    (hnt : NonTautological side) (lit : Literal V) (concl : Finset (Literal V))
    (hres : IsResStepLit d.concl side lit concl) : InputDeriv F where
  start := d.start
  start_mem := d.start_mem
  start_nonTaut := d.start_nonTaut
  steps := d.steps ++ [InputStep.mk side lit concl]
  valid i hi := by
    have hlen : (d.steps ++ [InputStep.mk side lit concl]).length = d.steps.length + 1 := by simp
    rw [hlen] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · have hget : (d.steps ++ [InputStep.mk side lit concl])[i]'(by simp; omega) =
          d.steps[i]'hlt := List.getElem_append_left hlt
      rw [hget, inputSpine_append_left d.start d.steps _ i (Nat.le_of_lt hlt)]
      exact d.valid i hlt
    · have hget : (d.steps ++ [InputStep.mk side lit concl])[d.steps.length]'(by simp) =
          InputStep.mk side lit concl := by
        rw [List.getElem_append_right le_rfl]; simp
      rw [hget, inputSpine_append_left d.start d.steps _ d.steps.length le_rfl]
      exact ⟨hside, hnt, hres⟩

/-- Length of `snoc`. -/
theorem length_snoc (d : InputDeriv F) (side : Finset (Literal V)) (hside : side ∈ F)
    (hnt : NonTautological side) (lit : Literal V) (concl : Finset (Literal V))
    (hres : IsResStepLit d.concl side lit concl) :
    (d.snoc side hside hnt lit concl hres).length = d.length + 1 := by
  simp [snoc, length]

/-- Conclusion of `snoc`. -/
theorem concl_snoc (d : InputDeriv F) (side : Finset (Literal V)) (hside : side ∈ F)
    (hnt : NonTautological side) (lit : Literal V) (concl : Finset (Literal V))
    (hres : IsResStepLit d.concl side lit concl) :
    (d.snoc side hside hnt lit concl hres).concl = concl := by
  have hc : ∀ (k : ℕ) (hk : k ≤ (d.steps ++ [InputStep.mk side lit concl]).length),
      k = d.steps.length + 1 →
      inputSpine d.start (d.steps ++ [InputStep.mk side lit concl]) k hk = concl := by
    intro k hk hkeq; subst hkeq
    simp only [inputSpine]
    rw [List.getElem_append_right le_rfl]; simp
  exact hc _ le_rfl (by simp)

/-- Prefix spine agreement for `snoc`. -/
theorem spineAt_snoc_of_le (d : InputDeriv F) (side : Finset (Literal V)) (hside : side ∈ F)
    (hnt : NonTautological side) (lit : Literal V) (concl : Finset (Literal V))
    (hres : IsResStepLit d.concl side lit concl) {i : ℕ} (hi : i ≤ d.length) :
    (d.snoc side hside hnt lit concl hres).spineAt i (by rw [length_snoc]; omega) =
      d.spineAt i hi :=
  inputSpine_append_left d.start d.steps [InputStep.mk side lit concl] i hi

/-- Taking the first `k` steps of an input derivation. -/
@[expose] def take (d : InputDeriv F) (k : ℕ) : InputDeriv F where
  start := d.start
  start_mem := d.start_mem
  start_nonTaut := d.start_nonTaut
  steps := d.steps.take k
  valid i hi := by
    have hi' : i < d.steps.length := lt_of_lt_of_le hi (List.length_take_le' k d.steps)
    have hsp : inputSpine d.start (d.steps.take k) i (Nat.le_of_lt hi) =
        inputSpine d.start d.steps i (Nat.le_of_lt hi') := by
      cases i with
      | zero => rfl
      | succ j => simp only [inputSpine]; exact congrArg InputStep.concl List.getElem_take
    rw [List.getElem_take, hsp]; exact d.valid i hi'

/-- Length of `take` when `k ≤ d.length`. -/
theorem length_take (d : InputDeriv F) {k : ℕ} (hk : k ≤ d.length) :
    (d.take k).length = k := by
  simp only [take, length, List.length_take]; exact Nat.min_eq_left hk

/-- Spine agreement for `take`. -/
theorem spineAt_take (d : InputDeriv F) {k i : ℕ} (hi : i ≤ (d.take k).length) :
    (d.take k).spineAt i hi =
      d.spineAt i (le_trans hi (List.length_take_le' k d.steps)) := by
  cases i with
  | zero => rfl
  | succ j =>
    simp only [spineAt, inputSpine, take]
    exact congrArg InputStep.concl List.getElem_take

/-- Conclusion of `take` when `k ≤ d.length`. -/
theorem concl_take (d : InputDeriv F) {k : ℕ} (hk : k ≤ d.length) :
    (d.take k).concl = d.spineAt k hk := by
  have h := d.spineAt_take (k := k) (i := (d.take k).length) le_rfl
  simp only [InputDeriv.concl, d.length_take hk] at h ⊢; exact h

/-- `take` preserves strong regularity. -/
theorem IsStronglyRegular.take {d : InputDeriv F} (hsr : d.IsStronglyRegular) (k : ℕ) :
    (d.take k).IsStronglyRegular := by
  intro i hi j hj hij
  rw [d.spineAt_take hj, show (d.take k).steps[i]'hi =
    d.steps[i]'(lt_of_lt_of_le hi (List.length_take_le' k d.steps)) from List.getElem_take]
  exact hsr i _ j _ hij

/-- Dropping the first `k` steps of `d` produces an input derivation starting from `d.spineAt k`
in `insert (d.spineAt k hk) F`. -/
@[expose] def drop (d : InputDeriv F) (k : ℕ) (hk : k ≤ d.length) :
    InputDeriv (insert (d.spineAt k hk) F) where
  start := d.spineAt k hk
  start_mem := Finset.mem_insert_self _ _
  start_nonTaut := d.nonTautological_spineAt k hk
  steps := d.steps.drop k
  valid i hi := by
    have hi' : k + i < d.steps.length := by rw [List.length_drop] at hi; omega
    have hsp : inputSpine (d.spineAt k hk) (d.steps.drop k) i (Nat.le_of_lt hi) =
        inputSpine d.start d.steps (k + i) (Nat.le_of_lt hi') := by
      cases i with
      | zero => rfl
      | succ j => simp only [inputSpine]; exact congrArg InputStep.concl List.getElem_drop
    rw [List.getElem_drop, hsp]
    have hv := d.valid (k + i) hi'
    exact ⟨Finset.mem_insert_of_mem hv.1, hv.2.1, hv.2.2⟩

/-- Length of `drop`. -/
theorem length_drop (d : InputDeriv F) (k : ℕ) (hk : k ≤ d.length) :
    (d.drop k hk).length = d.length - k := by simp [drop, length]

/-- Spine agreement for `drop`. -/
theorem spineAt_drop (d : InputDeriv F) (k : ℕ) (hk : k ≤ d.length) (i : ℕ)
    (hi : i ≤ (d.drop k hk).length) :
    (d.drop k hk).spineAt i hi =
      d.spineAt (k + i) (by rw [length_drop] at hi; omega) := by
  cases i with
  | zero => rfl
  | succ j =>
    simp only [spineAt, inputSpine, drop]
    exact congrArg InputStep.concl List.getElem_drop

/-- Conclusion of `drop` equals conclusion of `d`. -/
theorem concl_drop (d : InputDeriv F) (k : ℕ) (hk : k ≤ d.length) :
    (d.drop k hk).concl = d.concl := by
  have h := d.spineAt_drop k hk (d.drop k hk).length le_rfl
  simp only [InputDeriv.concl, length_drop, Nat.add_sub_cancel' hk] at h ⊢; exact h

/-- `drop` preserves strong regularity. -/
theorem IsStronglyRegular.drop {d : InputDeriv F} (hsr : d.IsStronglyRegular)
    (k : ℕ) (hk : k ≤ d.length) : (d.drop k hk).IsStronglyRegular := by
  intro i hi j hj hij
  have hi' : k + i < d.length := by rw [length_drop] at hi; omega
  have hj' : k + j ≤ d.length := by rw [length_drop] at hj; omega
  rw [d.spineAt_drop k hk j hj, show (d.drop k hk).steps[i]'hi = d.steps[k + i]'hi' from
    List.getElem_drop]
  exact hsr (k + i) hi' (k + j) hj' (Nat.add_lt_add_left hij k)

/-- Every clause derived by an input derivation uses only variables in `formulaVars F`. -/
theorem clauseVars_spineAt_subset (d : InputDeriv F) :
    ∀ (k : ℕ) (hk : k ≤ d.length), clauseVars (d.spineAt k hk) ⊆ formulaVars F := by
  intro k
  induction k with
  | zero => intro _; exact Finset.subset_biUnion_of_mem clauseVars d.start_mem
  | succ j ih =>
    intro hk v hvm
    have hv := d.valid j hk
    rw [spineAt_succ, mem_clauseVars] at hvm
    obtain ⟨b, hb⟩ := hvm
    rw [hv.2.2.eq_resolvent, mem_resolventLit] at hb
    rcases hb with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact ih (Nat.le_of_lt hk) (mem_clauseVars.2 ⟨b, h1⟩)
    · exact Finset.subset_biUnion_of_mem clauseVars hv.1 (mem_clauseVars.2 ⟨b, h2⟩)

end InputDeriv

/-! ### Unit resolution, input closure, 1-empowerment, and absorption -/

/-- The clause set of negated unit clauses `{negLit l}` for `l ∈ C`. -/
@[expose] def negUnits [DecidableEq V] (C : Finset (Literal V)) : ClauseSet V :=
  C.image fun l => ({negLit l} : Finset (Literal V))

/-- Membership in `negUnits C`. -/
theorem mem_negUnits [DecidableEq V] {C D : Finset (Literal V)} :
    D ∈ negUnits C ↔ ∃ l ∈ C, D = {negLit l} := by
  simp [negUnits, eq_comm]

/-- Monotonicity of `negUnits`. -/
theorem negUnits_mono [DecidableEq V] {C₁ C₂ : Finset (Literal V)} (h : C₁ ⊆ C₂) :
    negUnits C₁ ⊆ negUnits C₂ :=
  Finset.image_subset_image h

/-- Unit resolution derivability (`F ⊢₁ C`): at every step, at least one premise is a unit
clause. -/
inductive UnitDerives [DecidableEq V] (F : ClauseSet V) : Finset (Literal V) → Prop where
  /-- A non-tautological axiom in `F`. -/
  | ax {C : Finset (Literal V)} (hC : C ∈ F) (hnt : NonTautological C) : UnitDerives F C
  /-- A resolution step where at least one premise has cardinality `1`. -/
  | res {C₁ C₂ C : Finset (Literal V)} (v : V) (h₁ : UnitDerives F C₁) (h₂ : UnitDerives F C₂)
      (hunit : C₁.card = 1 ∨ C₂.card = 1) (hstep : IsResStep C₁ C₂ v C) : UnitDerives F C

namespace UnitDerives

variable [DecidableEq V] {F G : ClauseSet V}

/-- Every unit-derivable clause is non-tautological. -/
theorem nonTautological {C : Finset (Literal V)} (h : UnitDerives F C) : NonTautological C := by
  induction h with
  | ax _ hnt => exact hnt
  | res _ _ _ _ hstep => exact hstep.nonTaut

/-- Monotonicity of unit resolution in the clause set. -/
theorem mono {C : Finset (Literal V)} (h : UnitDerives F C) (hFG : F ⊆ G) : UnitDerives G C := by
  induction h with
  | ax hC hnt => exact .ax (hFG hC) hnt
  | res v _ _ hunit hstep ih₁ ih₂ => exact .res v ih₁ ih₂ hunit hstep

/-- Cut/transitivity for unit resolution. -/
theorem cut {C : Finset (Literal V)} (h : UnitDerives G C)
    (hGF : ∀ D ∈ G, NonTautological D → UnitDerives F D) : UnitDerives F C := by
  induction h with
  | ax hD hnt => exact hGF _ hD hnt
  | res v _ _ hunit hstep ih₁ ih₂ => exact .res v ih₁ ih₂ hunit hstep

/-- Resolving a clause `C` with `{negLit l}` (when `l ∈ C`) yields `C.erase l`. -/
theorem erase_of_unit {C : Finset (Literal V)} {l : Literal V}
    (hC : UnitDerives F C) (hl : l ∈ C) (hunit : UnitDerives F {negLit l}) :
    UnitDerives F (C.erase l) := by
  rcases l with ⟨v, b⟩
  cases b with
  | true =>
    refine .res v hC hunit (Or.inr (Finset.card_singleton _))
      ⟨hl, Finset.mem_singleton_self _, ?_, hC.nonTautological.subset (Finset.erase_subset _ _)⟩
    simp [resolvent, negLit]
  | false =>
    refine .res v hunit hC (Or.inl (Finset.card_singleton _))
      ⟨Finset.mem_singleton_self _, hl, ?_, hC.nonTautological.subset (Finset.erase_subset _ _)⟩
    simp [resolvent, negLit]

/-- Resolving `C` against `{negLit l}` for every `l ∈ S` yields `C \ S`. -/
theorem sdiff_of_units {C S : Finset (Literal V)}
    (hC : UnitDerives F C) (hS : ∀ l ∈ S, UnitDerives F {negLit l}) :
    UnitDerives F (C \ S) := by
  induction S using Finset.induction_on generalizing C with
  | empty => simpa using hC
  | insert a s _ ih =>
    have h1 := ih hC (fun l hl => hS l (Finset.mem_insert_of_mem hl))
    by_cases haC : a ∈ C \ s
    · have h2 := h1.erase_of_unit haC (hS a (Finset.mem_insert_self a s))
      rwa [show (C \ s).erase a = C \ insert a s by
        ext x; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, and_left_comm]] at h2
    · rwa [show C \ insert a s = C \ s by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun h => haC (Finset.mem_sdiff.2 ⟨h ▸ h1, h ▸ h2⟩), h2⟩⟩]

/-- If `C ∈ F` is non-tautological and `C ⊆ D`, then `F ∪ negUnits D ⊢₁ ∅`. -/
theorem empty_of_subset {C D : Finset (Literal V)} (hC : C ∈ F) (hnt : NonTautological C)
    (hsub : C ⊆ D) : UnitDerives (F ∪ negUnits D) ∅ := by
  simpa using (UnitDerives.ax (Finset.mem_union_left _ hC) hnt).sdiff_of_units (S := C) fun l hl =>
    .ax (Finset.mem_union_right _ (mem_negUnits.2 ⟨l, hsub hl, rfl⟩)) (nonTautological_singleton _)

/-- If `C ∈ F` is non-tautological and `l ∈ C`, then `F ∪ negUnits (C.erase l) ⊢₁ {l}`. -/
theorem singleton_of_mem {C : Finset (Literal V)} {l : Literal V}
    (hC : C ∈ F) (hnt : NonTautological C) (hl : l ∈ C) :
    UnitDerives (F ∪ negUnits (C.erase l)) {l} := by
  have h2 := (UnitDerives.ax (Finset.mem_union_left _ hC) hnt).sdiff_of_units (S := C.erase l)
    fun m hm => .ax (Finset.mem_union_right _ (mem_negUnits.2 ⟨m, hm, rfl⟩))
      (nonTautological_singleton _)
  rwa [show C \ C.erase l = {l} by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
    exact ⟨fun ⟨hx, hn⟩ => by_contra fun h => hn h hx,
      fun h => h.symm ▸ ⟨hl, fun h' _ => h' rfl⟩⟩] at h2

end UnitDerives

/-- The input-resolution closure of `F`: clauses containing a subclause derivable from `F` by an
input resolution derivation. -/
@[expose] def InputClosure [DecidableEq V] (F : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  ∃ (d : InputDeriv F), d.concl ⊆ C

/-- Monotonicity of `InputClosure` in the formula. -/
theorem InputClosure.mono_formula [DecidableEq V] {F G : ClauseSet V} {C : Finset (Literal V)}
    (h : InputClosure F C) (hFG : F ⊆ G) : InputClosure G C :=
  let ⟨d, hsub⟩ := h; ⟨d.mono hFG, hsub⟩

/-- Monotonicity of `InputClosure` in the clause. -/
theorem InputClosure.mono_clause [DecidableEq V] {F : ClauseSet V} {C₁ C₂ : Finset (Literal V)}
    (h : InputClosure F C₁) (hsub : C₁ ⊆ C₂) : InputClosure F C₂ :=
  let ⟨d, hd⟩ := h; ⟨d, hd.trans hsub⟩

/-- Every non-tautological clause in `F` lies in `InputClosure F`. -/
theorem inputClosure_of_mem [DecidableEq V] {F : ClauseSet V} {C : Finset (Literal V)}
    (hC : C ∈ F) (hnt : NonTautological C) : InputClosure F C :=
  ⟨InputDeriv.ofAxiom hC hnt, subset_rfl⟩

/-- If `d : InputDeriv F` derives `C' ⊆ C`, then `F ∪ negUnits C ⊢₁ ∅`. -/
theorem unitDerives_empty_of_inputDeriv [DecidableEq V] {F : ClauseSet V}
    (d : InputDeriv F) {C : Finset (Literal V)} (hsub : d.concl ⊆ C) :
    UnitDerives (F ∪ negUnits C) ∅ := by
  suffices ∀ (k : ℕ) (hk : k ≤ d.length) (D : Finset (Literal V)),
      d.spineAt k hk ⊆ D → UnitDerives (F ∪ negUnits D) ∅ from
    this d.length le_rfl C hsub
  intro k
  induction k with
  | zero => intro _ D hD; exact UnitDerives.empty_of_subset d.start_mem d.start_nonTaut hD
  | succ j ih =>
    intro hk D hD
    rw [InputDeriv.spineAt_succ] at hD
    have hv := d.valid j hk
    set E := (d.steps[j]'hk).side
    set l := (d.steps[j]'hk).lit
    have hE_sub : E.erase (negLit l) ⊆ D := fun m hm =>
      hD (by rw [hv.2.2.eq_resolvent, mem_resolventLit]; exact Or.inr (Finset.mem_erase.1 hm))
    by_cases hneg : negLit l ∈ D
    · exact UnitDerives.empty_of_subset hv.1 hv.2.1 fun m hm =>
        if hml : m = negLit l then hml ▸ hneg else hE_sub (Finset.mem_erase.2 ⟨hml, hm⟩)
    · have hE_unit : UnitDerives (F ∪ negUnits D) {negLit l} :=
        (UnitDerives.singleton_of_mem hv.1 hv.2.1 hv.2.2.right_mem).mono
          (Finset.union_subset_union_right (negUnits_mono hE_sub))
      have hprev_sub : d.spineAt j (Nat.le_of_lt hk) ⊆ insert l D := fun m hm =>
        if hml : m = l then hml ▸ Finset.mem_insert_self l D
        else Finset.mem_insert_of_mem (hD (by
          rw [hv.2.2.eq_resolvent, mem_resolventLit]; exact Or.inl ⟨hml, hm⟩))
      refine (ih (Nat.le_of_lt hk) (insert l D) hprev_sub).cut fun K hK hntK => ?_
      rcases Finset.mem_union.1 hK with hKF | hKD
      · exact .ax (Finset.mem_union_left _ hKF) hntK
      · obtain ⟨m, hm, rfl⟩ := mem_negUnits.1 hKD
        rcases Finset.mem_insert.1 hm with rfl | hmD
        · exact hE_unit
        · exact .ax (Finset.mem_union_right _ (mem_negUnits.2 ⟨m, hmD, rfl⟩))
            (nonTautological_singleton _)

/-- A consistent set of literals `L` is **unit-propagation closed** for `F` if no clause of `F` is
falsified by `L` and every clause of `F` that becomes unit under `L` already has its remaining
literal in `L`. -/
structure UPClosed [DecidableEq V] (F : ClauseSet V) (L : Finset (Literal V)) : Prop where
  /-- No literal and its negation both belong to `L`. -/
  consistent : ∀ l ∈ L, negLit l ∉ L
  /-- No non-tautological clause in `F` is falsified by `L`. -/
  no_falsified : ∀ E ∈ F, NonTautological E → ∃ m ∈ E, negLit m ∉ L
  /-- Every non-tautological clause in `F` that becomes unit under `L` is satisfied in `L`. -/
  unit_closed : ∀ E ∈ F, NonTautological E → ∀ l ∈ E,
    (∀ m ∈ E.erase l, negLit m ∈ L) → l ∈ L

/-- Every clause unit-derivable from `F` plus unit clauses in `L` preserves the `UPClosed`
invariant. -/
theorem UPClosed.preserves_unitDerives [DecidableEq V] {F : ClauseSet V}
    {L : Finset (Literal V)} (hL : UPClosed F L) {U : ClauseSet V}
    (hU : ∀ D ∈ U, ∃ l ∈ L, D = {l}) {K : Finset (Literal V)}
    (hK : UnitDerives (F ∪ U) K) :
    (∃ m ∈ K, negLit m ∉ L) ∧
      (∀ l ∈ K, (∀ m ∈ K.erase l, negLit m ∈ L) → l ∈ L) := by
  induction hK with
  | @ax C hC hnt =>
    rcases Finset.mem_union.1 hC with hCF | hCU
    · exact ⟨hL.no_falsified C hCF hnt, hL.unit_closed C hCF hnt⟩
    · obtain ⟨l, hlL, rfl⟩ := hU C hCU
      refine ⟨⟨l, Finset.mem_singleton_self l, hL.consistent l hlL⟩, fun m hm _ => ?_⟩
      rw [Finset.mem_singleton] at hm; exact hm ▸ hlL
  | @res C₁ C₂ C v _ _ hunit hstep ih₁ ih₂ =>
    have hsing : ∀ {A : Finset (Literal V)} {a : Literal V}, A.card = 1 → a ∈ A → A = {a} :=
      fun hc ha => Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx =>
        (Finset.card_eq_one.1 hc).elim fun b hb => by
          rw [hb, Finset.mem_singleton] at hx ha; exact hx.trans ha.symm⟩
    have hstep_elim : ∀ {A B : Finset (Literal V)} {la lb : Literal V},
        A.card = 1 → la ∈ A → negLit lb = la → C = B.erase lb →
        ((∃ m ∈ A, negLit m ∉ L) ∧ ∀ l ∈ A, (∀ m ∈ A.erase l, negLit m ∈ L) → l ∈ L) →
        ((∃ m ∈ B, negLit m ∉ L) ∧ ∀ l ∈ B, (∀ m ∈ B.erase l, negLit m ∈ L) → l ∈ L) →
        (∃ m ∈ C, negLit m ∉ L) ∧ ∀ l ∈ C, (∀ m ∈ C.erase l, negLit m ∈ L) → l ∈ L := by
      intro A B la lb hcard hla hneg hCeq ihA ihB
      have hlaL : la ∈ L := ihA.2 la hla (by simp [hsing hcard hla])
      rw [hCeq]
      refine ⟨?_, fun l hl hrest => ?_⟩
      · obtain ⟨m, hmB, hmnot⟩ := ihB.1
        exact ⟨m, Finset.mem_erase.2 ⟨fun heq => hmnot (by subst heq; rwa [hneg]), hmB⟩, hmnot⟩
      · obtain ⟨_, hlB⟩ := Finset.mem_erase.1 hl
        refine ihB.2 l hlB fun m hm => ?_
        obtain ⟨hml, hmB⟩ := Finset.mem_erase.1 hm
        by_cases hmb : m = lb
        · subst hmb; rwa [hneg]
        · exact hrest m (Finset.mem_erase.2 ⟨hml, Finset.mem_erase.2 ⟨hmb, hmB⟩⟩)
    rcases hunit with hc1 | hc2
    · exact hstep_elim (lb := (v, false)) hc1 hstep.pos_mem rfl
        (by rw [hstep.eq_resolvent, resolvent, hsing hc1 hstep.pos_mem]; simp) ih₁ ih₂
    · exact hstep_elim (lb := (v, true)) hc2 hstep.neg_mem rfl
        (by rw [hstep.eq_resolvent, resolvent, hsing hc2 hstep.neg_mem]; simp) ih₂ ih₁

/-- A `UPClosed` literal set prevents unit derivation of `∅`. -/
theorem UPClosed.not_unitDerives_empty [DecidableEq V] {F : ClauseSet V}
    {L : Finset (Literal V)} (hL : UPClosed F L) {U : ClauseSet V}
    (hU : ∀ D ∈ U, ∃ l ∈ L, D = {l}) : ¬ UnitDerives (F ∪ U) ∅ := fun h =>
  let ⟨m, hm, _⟩ := (hL.preserves_unitDerives hU h).1; Finset.notMem_empty m hm

private def upTrailLits [DecidableEq V] (α₀ : Finset (Literal V)) :
    List (Literal V × Finset (Literal V)) → Finset (Literal V)
  | [] => α₀
  | (l, _) :: τ => insert l (upTrailLits α₀ τ)

private def upTrailVars [DecidableEq V] (α₀ : Finset (Literal V))
    (τ : List (Literal V × Finset (Literal V))) : Finset V :=
  (upTrailLits α₀ τ).image Prod.fst

private inductive UPTrail [DecidableEq V] (F : ClauseSet V) (α₀ : Finset (Literal V)) :
    List (Literal V × Finset (Literal V)) → Prop where
  | nil : UPTrail F α₀ []
  | cons {τ : List (Literal V × Finset (Literal V))} {l : Literal V} {E : Finset (Literal V)}
      (hτ : UPTrail F α₀ τ) (hE : E ∈ F) (hnt : NonTautological E) (hl : l ∈ E)
      (hnew : l.1 ∉ upTrailVars α₀ τ)
      (hfals : ∀ m ∈ E.erase l, negLit m ∈ upTrailLits α₀ τ) :
      UPTrail F α₀ ((l, E) :: τ)

private theorem upTrailLits_consistent [DecidableEq V] {F : ClauseSet V} {α₀ : Finset (Literal V)}
    (hα₀ : ∀ l ∈ α₀, negLit l ∉ α₀) {τ : List (Literal V × Finset (Literal V))}
    (hτ : UPTrail F α₀ τ) : ∀ l ∈ upTrailLits α₀ τ, negLit l ∉ upTrailLits α₀ τ := by
  induction hτ with
  | nil => exact hα₀
  | @cons τ' a E _ _ _ _ hnew _ ih =>
    intro l hl hneg
    simp only [upTrailLits, Finset.mem_insert] at hl hneg
    rcases hl with rfl | hl'
    · rcases hneg with h1 | h2
      · exact negLit_ne_self _ h1
      · exact hnew (Finset.mem_image.2 ⟨negLit l, h2, rfl⟩)
    · rcases hneg with h1 | h2
      · have hfst : a.1 = l.1 := by simpa using (congrArg Prod.fst h1).symm
        exact hnew (Finset.mem_image.2 ⟨l, hl', hfst.symm⟩)
      · exact ih l hl' h2

private theorem image_negLit_consistent [DecidableEq V] {C₀ : Finset (Literal V)}
    (hntC : NonTautological C₀) :
    ∀ l ∈ C₀.image negLit, negLit l ∉ C₀.image negLit := by
  intro l hl hneg
  obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨c₂, hc₂, heq⟩ := Finset.mem_image.1 hneg
  have hc2' : negLit c₁ = c₂ := by simpa using (congrArg negLit heq).symm
  exact hntC.negLit_notMem hc₁ (hc2'.symm ▸ hc₂)

private theorem exists_falsified_upTrail [DecidableEq V] {F : ClauseSet V}
    {C₀ : Finset (Literal V)} (hntC : NonTautological C₀)
    (hunit : UnitDerives (F ∪ negUnits C₀) ∅) :
    ∃ (τ : List (Literal V × Finset (Literal V))) (E : Finset (Literal V)),
      UPTrail F (C₀.image negLit) τ ∧ E ∈ F ∧ NonTautological E ∧
        ∀ m ∈ E, negLit m ∈ upTrailLits (C₀.image negLit) τ := by
  classical
  let α₀ := C₀.image negLit
  have hα₀ := image_negLit_consistent hntC
  have hcontra_of_stuck : ∀ τ, UPTrail F α₀ τ →
      (∀ E ∈ F, NonTautological E → ∃ m ∈ E, negLit m ∉ upTrailLits α₀ τ) →
      (∀ l E, E ∈ F → NonTautological E → l ∈ E → l.1 ∉ upTrailVars α₀ τ →
        ∃ m ∈ E.erase l, negLit m ∉ upTrailLits α₀ τ) → False := by
    intro τ hτ hnf hns
    have hclosed : UPClosed F (upTrailLits α₀ τ) := by
      refine ⟨upTrailLits_consistent hα₀ hτ, hnf, fun E hE hnt l hl hrest => ?_⟩
      by_cases hin : l.1 ∈ upTrailVars α₀ τ
      · obtain ⟨m, hmL, hmv⟩ := Finset.mem_image.1 hin
        by_cases hml : m = l
        · exact hml ▸ hmL
        · have hneg : negLit l = m := by
            rcases l with ⟨v, b⟩; rcases m with ⟨v', b'⟩
            simp only at hmv; subst hmv; cases b <;> cases b' <;> simp_all [negLit]
          obtain ⟨q, hqE, hqnot⟩ := hnf E hE hnt
          exact absurd (if hql : q = l then hql ▸ hneg ▸ hmL else
            hrest q (Finset.mem_erase.2 ⟨hql, hqE⟩)) hqnot
      · obtain ⟨m, hm, hnot⟩ := hns l E hE hnt hl hin
        exact absurd (hrest m hm) hnot
    have hU : ∀ D ∈ negUnits C₀, ∃ l ∈ upTrailLits α₀ τ, D = {l} := by
      intro D hD; obtain ⟨c, hc, rfl⟩ := mem_negUnits.1 hD
      refine ⟨negLit c, ?_, rfl⟩
      have hbase : negLit c ∈ α₀ := Finset.mem_image.2 ⟨c, hc, rfl⟩
      clear hclosed hnf hns
      induction hτ with
      | nil => exact hbase
      | cons _ _ _ _ _ _ ih => exact Finset.mem_insert_of_mem ih
    exact hclosed.not_unitDerives_empty hU hunit
  suffices hgo : ∀ (k : ℕ) (τ : List (Literal V × Finset (Literal V))),
      UPTrail F α₀ τ → (formulaVars F \ upTrailVars α₀ τ).card ≤ k →
      ∃ (τ' : List (Literal V × Finset (Literal V))) (E : Finset (Literal V)),
        UPTrail F α₀ τ' ∧ E ∈ F ∧ NonTautological E ∧
          ∀ m ∈ E, negLit m ∈ upTrailLits α₀ τ' from
    hgo (formulaVars F).card [] .nil (Finset.card_le_card Finset.sdiff_subset)
  intro k
  induction k with
  | zero =>
    intro τ hτ hcard
    have hempty := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    by_contra hnone; push Not at hnone
    exact hcontra_of_stuck τ hτ (fun E hE hnt => hnone τ E hτ hE hnt)
      fun l E hE _ hl hnew => False.elim <| Finset.notMem_empty l.1 <|
        hempty ▸ Finset.mem_sdiff.2 ⟨mem_formulaVars.2 ⟨E, hE, l.2, hl⟩, hnew⟩
  | succ k ih =>
    intro τ hτ hcard
    by_cases hfals : ∃ E ∈ F, NonTautological E ∧ ∀ m ∈ E, negLit m ∈ upTrailLits α₀ τ
    · obtain ⟨E, hE, hnt, hm⟩ := hfals; exact ⟨τ, E, hτ, hE, hnt, hm⟩
    · by_cases hstep : ∃ (l : Literal V) (E : Finset (Literal V)),
          E ∈ F ∧ NonTautological E ∧ l ∈ E ∧ l.1 ∉ upTrailVars α₀ τ ∧
            ∀ m ∈ E.erase l, negLit m ∈ upTrailLits α₀ τ
      · obtain ⟨l, E, hE, hnt, hl, hnew, hrest⟩ := hstep
        have hmem_sdiff : l.1 ∈ formulaVars F \ upTrailVars α₀ τ :=
          Finset.mem_sdiff.2 ⟨mem_formulaVars.2 ⟨E, hE, l.2, hl⟩, hnew⟩
        have hsub : formulaVars F \ upTrailVars α₀ ((l, E) :: τ) ⊆
            (formulaVars F \ upTrailVars α₀ τ).erase l.1 := fun v hv => by
          obtain ⟨hvF, hvnot⟩ := Finset.mem_sdiff.1 hv
          exact Finset.mem_erase.2 ⟨fun heq => hvnot (heq ▸
            Finset.mem_image.2 ⟨l, Finset.mem_insert_self _ _, rfl⟩),
            Finset.mem_sdiff.2 ⟨hvF, fun hvin => by
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hvin
              exact hvnot (Finset.mem_image.2 ⟨m, Finset.mem_insert_of_mem hm, rfl⟩)⟩⟩
        have h1 := Finset.card_le_card hsub; have h2 := Finset.card_erase_of_mem hmem_sdiff
        exact ih ((l, E) :: τ) (.cons hτ hE hnt hl hnew hrest) (by omega)
      · exfalso; push Not at hfals hstep; exact hcontra_of_stuck τ hτ hfals hstep

/-- From a unit refutation `F ∪ negUnits C₀ ⊢₁ ∅` (with `C₀` non-tautological), construct a
strongly regular input resolution derivation of a subclause `C' ⊆ C₀` from `F`. -/
theorem exists_stronglyRegular_inputDeriv_of_unitDerives [DecidableEq V] {F : ClauseSet V}
    {C₀ : Finset (Literal V)} (hntC : NonTautological C₀)
    (hunit : UnitDerives (F ∪ negUnits C₀) ∅) :
    ∃ d : InputDeriv F, d.IsStronglyRegular ∧ d.concl ⊆ C₀ := by
  obtain ⟨τ, E, hτ, hEF, hntE, hfalsE⟩ := exists_falsified_upTrail hntC hunit
  let α₀ := C₀.image negLit
  have hα₀ := image_negLit_consistent hntC
  suffices hback : ∀ (τ' : List (Literal V × Finset (Literal V))), UPTrail F α₀ τ' →
      ∀ (d : InputDeriv F), d.IsStronglyRegular →
        (∀ m ∈ d.concl, negLit m ∈ upTrailLits α₀ τ') →
        (∀ (i : ℕ) (hi : i < d.length), (d.steps[i]'hi).lit.1 ∉ upTrailVars α₀ τ') →
        ∃ d' : InputDeriv F, d'.IsStronglyRegular ∧ d'.concl ⊆ C₀ from
    hback τ hτ (InputDeriv.ofAxiom hEF hntE) (InputDeriv.isStronglyRegular_ofAxiom hEF hntE)
      hfalsE (fun _ hi => absurd hi (Nat.not_lt_zero _))
  intro τ' hτ'
  induction hτ' with
  | nil =>
    intro d hsr hfals _
    refine ⟨d, hsr, fun m hm => ?_⟩
    obtain ⟨c, hc, heq⟩ := Finset.mem_image.1 (hfals m hm)
    exact (negLit_injective heq.symm) ▸ hc
  | @cons τ'' l E' hτ'' hE' hntE' hlE' hnew hrest ih =>
    intro d hsr hfals hpiv
    have hsub_vars : upTrailVars α₀ τ'' ⊆ upTrailVars α₀ ((l, E') :: τ'') := fun v hv => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_image.2 ⟨m, Finset.mem_insert_of_mem hm, rfl⟩
    by_cases hneg : negLit l ∈ d.concl
    · let K := resolventLit d.concl E' (negLit l)
      have hKfals : ∀ m ∈ K, negLit m ∈ upTrailLits α₀ τ'' := by
        intro m hm
        rcases mem_resolventLit.1 hm with ⟨hne, hmD⟩ | ⟨hne, hmE⟩
        · rcases Finset.mem_insert.1 (hfals m hmD) with heq | hmem''
          · exact absurd (negLit_injective (by simpa using heq)) hne
          · exact hmem''
        · rw [negLit_negLit] at hne; exact hrest m (Finset.mem_erase.2 ⟨hne, hmE⟩)
      have hKnt : NonTautological K := fun v ⟨h1, h2⟩ =>
        upTrailLits_consistent hα₀ hτ'' (v, false) (hKfals (v, true) h1)
          (by simpa [negLit] using hKfals (v, false) h2)
      have hres : IsResStepLit d.concl E' (negLit l) K := ⟨hneg, by simpa using hlE', rfl, hKnt⟩
      let d1 := d.snoc E' hE' hntE' (negLit l) K hres
      have hlen1 : d1.length = d.length + 1 := d.length_snoc ..
      have hpiv1 : ∀ (i : ℕ) (hi : i < d1.length), (d1.steps[i]'hi).lit.1 ∉ upTrailVars α₀ τ'' := by
        intro i hi
        by_cases hilt : i < d.length
        · rw [show d1.steps[i]'hi = d.steps[i]'hilt from List.getElem_append_left hilt]
          exact fun h => hpiv i hilt (hsub_vars h)
        · have hieq : i = d.length := by omega
          subst hieq
          have hg : d1.steps[d.length]'hi = ⟨E', negLit l, K⟩ := by
            simp only [d1, InputDeriv.snoc, InputDeriv.length]
            rw [List.getElem_append_right le_rfl]; simp
          rw [hg]; exact hnew
      have hsr1 : d1.IsStronglyRegular := by
        intro i hi j hj hij
        by_cases hjlast : j = d.length + 1
        · subst hjlast
          have hsp : d1.spineAt (d.length + 1) hj = K := by
            simpa [InputDeriv.concl, d1, hlen1] using d.concl_snoc E' hE' hntE' (negLit l) K hres
          rw [hsp, mem_clauseVars]; rintro ⟨b, hb⟩
          exact hpiv1 i hi
            (Finset.mem_image.2 ⟨negLit ((d1.steps[i]'hi).lit.1, b), hKfals _ hb, rfl⟩)
        · have hjle : j ≤ d.length := by omega
          have hilt : i < d.length := by omega
          rw [show d1.steps[i]'hi = d.steps[i]'hilt from List.getElem_append_left hilt,
            d.spineAt_snoc_of_le E' hE' hntE' (negLit l) K hres hjle]
          exact hsr i hilt j hjle hij
      exact ih d1 hsr1 (by rw [d.concl_snoc]; exact hKfals) hpiv1
    · refine ih d hsr (fun m hm => ?_) (fun i hi h => hpiv i hi (hsub_vars h))
      rcases Finset.mem_insert.1 (hfals m hm) with heq | hmem''
      · exact absurd ((negLit_injective (heq.trans (negLit_negLit l).symm)) ▸ hm) hneg
      · exact hmem''

/-- Equivalence of input-resolution closure and unit refutation for non-tautological clauses. -/
theorem inputClosure_iff_unitDerives_empty [DecidableEq V] {F : ClauseSet V}
    {C : Finset (Literal V)} (hnt : NonTautological C) :
    InputClosure F C ↔ UnitDerives (F ∪ negUnits C) ∅ :=
  ⟨fun ⟨d, hd⟩ => unitDerives_empty_of_inputDeriv d hd, fun h =>
    let ⟨d, _, hd⟩ := exists_stronglyRegular_inputDeriv_of_unitDerives hnt h; ⟨d, hd⟩⟩

/-- Every clause in `InputClosure D` has a subclause derivable by a strongly regular input
derivation of length at most `(formulaVars D).card`. -/
theorem exists_short_stronglyRegular_inputDeriv [DecidableEq V] {D : ClauseSet V}
    {C : Finset (Literal V)} (h : InputClosure D C) :
    ∃ d : InputDeriv D, d.IsStronglyRegular ∧ d.concl ⊆ C ∧ d.length ≤ (formulaVars D).card := by
  obtain ⟨d₀, hd₀⟩ := h
  obtain ⟨d, hsr, hsub⟩ := exists_stronglyRegular_inputDeriv_of_unitDerives
    d₀.nonTautological_concl (unitDerives_empty_of_inputDeriv d₀ subset_rfl)
  exact ⟨d, hsr, hsub.trans hd₀, hsr.length_le_card_vars⟩

/-- A non-tautological clause `C` is **1-empowering** with respect to `F` if `F` entails `C` and
there exists `l ∈ C` such that `F ∪ negUnits (C.erase l)` derives neither `∅` nor `{l}` by unit
resolution. -/
@[expose] def IsOneEmpowering [DecidableEq V] (F : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  NonTautological C ∧ Entails F C ∧
    ∃ l ∈ C, ¬ UnitDerives (F ∪ negUnits (C.erase l)) ∅ ∧
      ¬ UnitDerives (F ∪ negUnits (C.erase l)) {l}

/-- A non-tautological clause `C` entailed by `F` is **absorbed** by `F` if for every `l ∈ C`,
`F ∪ negUnits (C.erase l)` unit-derives `∅` or `{l}`. -/
@[expose] def IsAbsorbed [DecidableEq V] (F : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  NonTautological C ∧ Entails F C ∧
    ∀ l ∈ C, UnitDerives (F ∪ negUnits (C.erase l)) ∅ ∨
      UnitDerives (F ∪ negUnits (C.erase l)) {l}

/-- Dichotomy between `IsOneEmpowering` and `IsAbsorbed` for non-tautological entailed clauses. -/
theorem isOneEmpowering_iff_not_isAbsorbed [DecidableEq V] {F : ClauseSet V}
    {C : Finset (Literal V)} (hnt : NonTautological C) (hent : Entails F C) :
    IsOneEmpowering F C ↔ ¬ IsAbsorbed F C := by
  simp only [IsOneEmpowering, IsAbsorbed, hnt, hent, true_and, not_forall, not_or, exists_prop]

/-- Every non-tautological axiom in `F` is absorbed by `F`. -/
theorem isAbsorbed_of_mem [DecidableEq V] {F : ClauseSet V} {C : Finset (Literal V)}
    (hC : C ∈ F) (hnt : NonTautological C) : IsAbsorbed F C :=
  ⟨hnt, entails_of_mem hC, fun _ hl => Or.inr (UnitDerives.singleton_of_mem hC hnt hl)⟩

/-- If `C₁` and `C₂` are absorbed by `F` and their resolvent `C` on `v` is 1-empowering with
respect to `F`, then the resolution step is a merge. -/
theorem isMerge_of_isAbsorbed_of_isOneEmpowering [DecidableEq V] {F : ClauseSet V}
    {C₁ C₂ C : Finset (Literal V)} {v : V}
    (hstep : IsResStep C₁ C₂ v C)
    (h₁ : IsAbsorbed F C₁) (h₂ : IsAbsorbed F C₂) (hemp : IsOneEmpowering F C) :
    IsMerge C₁ C₂ v := by
  obtain ⟨_, _, l, hlC, hnotEmpty, hnotLit⟩ := hemp
  by_contra hnomerge
  have hside : ∀ {A B : Finset (Literal V)} {la lb : Literal V},
      C = A.erase la ∪ B.erase lb → negLit la = lb → la ∈ A → lb ∈ B →
      IsAbsorbed F A → IsAbsorbed F B → l ∈ A.erase la → l ∉ B.erase lb → False := by
    intro A B la lb hCeq hneg hla hlb hA hB hlA hlB_not
    have hBsub : B.erase lb ⊆ C.erase l := fun m hm =>
      Finset.mem_erase.2 ⟨fun hml => hlB_not (hml ▸ hm), hCeq ▸ Finset.mem_union_right _ hm⟩
    have hAsub : (A.erase la).erase l ⊆ C.erase l := fun m hm => by
      obtain ⟨hml, hmA⟩ := Finset.mem_erase.1 hm
      exact Finset.mem_erase.2 ⟨hml, hCeq ▸ Finset.mem_union_left _ hmA⟩
    rcases hB.2.2 lb hlb with hbotB | hunitB
    · exact hnotEmpty (hbotB.mono (Finset.union_subset_union_right (negUnits_mono hBsub)))
    · have hlb_u : UnitDerives (F ∪ negUnits (C.erase l)) {lb} :=
        hunitB.mono (Finset.union_subset_union_right (negUnits_mono hBsub))
      have hcut : ∀ D ∈ F ∪ negUnits (A.erase l), NonTautological D →
          UnitDerives (F ∪ negUnits (C.erase l)) D := by
        intro D hD hntD
        rcases Finset.mem_union.1 hD with hDF | hDU
        · exact .ax (Finset.mem_union_left _ hDF) hntD
        · obtain ⟨m, hm, rfl⟩ := mem_negUnits.1 hDU
          obtain ⟨hml, hmA⟩ := Finset.mem_erase.1 hm
          by_cases hma : m = la
          · subst hma; rwa [hneg]
          · exact .ax (Finset.mem_union_right _ (mem_negUnits.2
              ⟨m, hAsub (Finset.mem_erase.2 ⟨hml, Finset.mem_erase.2 ⟨hma, hmA⟩⟩), rfl⟩)) hntD
      rcases hA.2.2 l (Finset.mem_of_mem_erase hlA) with hbotA | hlitA
      · exact hnotEmpty (hbotA.cut hcut)
      · exact hnotLit (hlitA.cut hcut)
  rcases Finset.mem_union.1 (by rwa [hstep.eq_resolvent, resolvent] at hlC) with hl1 | hl2
  · exact hside (hstep.eq_resolvent) rfl hstep.pos_mem hstep.neg_mem h₁ h₂ hl1
      (fun h => hnomerge ⟨l, hl1, h⟩)
  · exact hside (hstep.eq_resolvent.trans (Finset.union_comm _ _)) rfl hstep.neg_mem hstep.pos_mem
      h₂ h₁ hl2 (fun h => hnomerge ⟨l, h, hl2⟩)

/-- Literal-oriented form of `isMerge_of_isAbsorbed_of_isOneEmpowering`. -/
theorem isMergeLit_of_isAbsorbed_of_isOneEmpowering [DecidableEq V] {F : ClauseSet V}
    {C₁ C₂ C : Finset (Literal V)} {l : Literal V}
    (hstep : IsResStepLit C₁ C₂ l C)
    (h₁ : IsAbsorbed F C₁) (h₂ : IsAbsorbed F C₂) (hemp : IsOneEmpowering F C) :
    IsMergeLit C₁ C₂ l := by
  rcases l with ⟨v, b⟩
  rcases hstep.toIsResStep with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · exact isMerge_of_isAbsorbed_of_isOneEmpowering hs h₁ h₂ hemp
  · rw [isMergeLit_symm]; exact isMerge_of_isAbsorbed_of_isOneEmpowering hs h₂ h₁ hemp

/-- If the conclusion of an input derivation `d` from `F` is 1-empowering, then the first
1-empowering spine clause along `d` is obtained by a merge step. -/
theorem InputDeriv.exists_first_empowering_merge [DecidableEq V] {F : ClauseSet V}
    (d : InputDeriv F) (hemp : IsOneEmpowering F d.concl) :
    ∃ (k : ℕ) (hk : k < d.length),
      IsOneEmpowering F (d.spineAt (k + 1) hk) ∧ d.IsMergeStep k hk := by
  classical
  have hex : ∃ j : ℕ, ∃ hj : j ≤ d.length, IsOneEmpowering F (d.spineAt j hj) :=
    ⟨d.length, le_rfl, hemp⟩
  obtain ⟨hm_le, hm_emp⟩ := Nat.find_spec hex
  generalize hm_eq : Nat.find hex = m at hm_le hm_emp
  cases m with
  | zero =>
    exfalso
    exact (isOneEmpowering_iff_not_isAbsorbed d.start_nonTaut (entails_of_mem d.start_mem)).1
      hm_emp (isAbsorbed_of_mem d.start_mem d.start_nonTaut)
  | succ k =>
    have hk : k < d.length := by omega
    have hprev_not : ¬ IsOneEmpowering F (d.spineAt k (Nat.le_of_lt hk)) := fun hc =>
      Nat.find_min hex (by omega) ⟨Nat.le_of_lt hk, hc⟩
    have hprev_abs : IsAbsorbed F (d.spineAt k (Nat.le_of_lt hk)) := by
      by_contra hna
      exact hprev_not ((isOneEmpowering_iff_not_isAbsorbed
        (d.nonTautological_spineAt k (Nat.le_of_lt hk))
        (d.entails_spineAt k (Nat.le_of_lt hk))).2 hna)
    have hv := d.valid k hk
    exact ⟨k, hk, hm_emp, isMergeLit_of_isAbsorbed_of_isOneEmpowering hv.2.2 hprev_abs
      (isAbsorbed_of_mem hv.1 hv.2.1) hm_emp⟩

/-- If `F` absorbs `C₁` and `C₂` and `C` is their resolvent on `v`, then `C ∈ InputClosure F`. -/
theorem inputClosure_of_isAbsorbed [DecidableEq V] {F : ClauseSet V}
    {C₁ C₂ C : Finset (Literal V)} {v : V}
    (hstep : IsResStep C₁ C₂ v C) (h₁ : IsAbsorbed F C₁) (h₂ : IsAbsorbed F C₂) :
    InputClosure F C := by
  rw [inputClosure_iff_unitDerives_empty hstep.nonTaut]
  have hsub1 : C₁.erase (v, true) ⊆ C := fun m hm => by
    rw [hstep.eq_resolvent, resolvent]; exact Finset.mem_union_left _ hm
  have hsub2 : C₂.erase (v, false) ⊆ C := fun m hm => by
    rw [hstep.eq_resolvent, resolvent]; exact Finset.mem_union_right _ hm
  rcases h₁.2.2 (v, true) hstep.pos_mem with hbot1 | hunit1
  · exact hbot1.mono (Finset.union_subset_union_right (negUnits_mono hsub1))
  · rcases h₂.2.2 (v, false) hstep.neg_mem with hbot2 | hunit2
    · exact hbot2.mono (Finset.union_subset_union_right (negUnits_mono hsub2))
    · refine .res v (hunit1.mono (Finset.union_subset_union_right (negUnits_mono hsub1)))
        (hunit2.mono (Finset.union_subset_union_right (negUnits_mono hsub2)))
        (Or.inl (Finset.card_singleton _))
        ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _, by simp [resolvent],
          nonTautological_empty⟩

/-! ### Input-structured merge resolution proof systems -/

/-- An input-structured sequence of input resolution derivations from `F`: a nonempty sequence of
input derivations where each derivation may use `F` together with all earlier lemma conclusions. -/
inductive InputSeq [DecidableEq V] : ClauseSet V → Type _ where
  /-- Final input derivation from `F`. -/
  | single {F : ClauseSet V} (d : InputDeriv F) : InputSeq F
  /-- A lemma derivation `d` from `F`, followed by an `InputSeq` from `insert d.concl F`. -/
  | cons {F : ClauseSet V} (d : InputDeriv F) (rest : InputSeq (insert d.concl F)) : InputSeq F

namespace InputSeq

variable [DecidableEq V]

/-- Total number of resolution steps in an `InputSeq`. -/
@[expose] def length : {F : ClauseSet V} → InputSeq F → ℕ
  | _, .single d => d.length
  | _, .cons d rest => d.length + rest.length

/-- Final conclusion clause of an `InputSeq`. -/
@[expose] def concl : {F : ClauseSet V} → InputSeq F → Finset (Literal V)
  | _, .single d => d.concl
  | _, .cons _ rest => rest.concl

/-- Whether an `InputSeq` derives the empty clause. -/
@[expose] def IsRefutation {F : ClauseSet V} (seq : InputSeq F) : Prop :=
  seq.concl = ∅

/-- Resolution with Merge Lemmas (`RML`): every lemma is derived by a merge step. -/
@[expose] def IsRML : {F : ClauseSet V} → InputSeq F → Prop
  | _, .single _ => True
  | _, .cons d rest => d.ConclIsMerge ∧ rest.IsRML

/-- Resolution with Merge Ancestors (`RMA`): every lemma derivation contains a merge step. -/
@[expose] def IsRMA : {F : ClauseSet V} → InputSeq F → Prop
  | _, .single _ => True
  | _, .cons d rest => d.HasMerge ∧ rest.IsRMA

/-- Resolution with Empowering Lemmas (`REL`): every lemma is 1-empowering with respect to the
current clause set. -/
@[expose] def IsREL : {F : ClauseSet V} → InputSeq F → Prop
  | _, .single _ => True
  | F, .cons d rest => IsOneEmpowering F d.concl ∧ rest.IsREL

/-- Locally regular input-structured sequence: every constituent input derivation is strongly
regular. -/
@[expose] def IsLocallyRegular : {F : ClauseSet V} → InputSeq F → Prop
  | _, .single d => d.IsStronglyRegular
  | _, .cons d rest => d.IsStronglyRegular ∧ rest.IsLocallyRegular

/-- Locally Regular `RML` (`LRML`). -/
@[expose] def IsLRML {F : ClauseSet V} (seq : InputSeq F) : Prop :=
  seq.IsRML ∧ seq.IsLocallyRegular

/-- Locally Regular `RMA` (`LRMA`). -/
@[expose] def IsLRMA {F : ClauseSet V} (seq : InputSeq F) : Prop :=
  seq.IsRMA ∧ seq.IsLocallyRegular

/-- Locally Regular Empowering Merge Resolution (`LREML`): both `LRML` and `REL`. -/
@[expose] def IsLREML {F : ClauseSet V} (seq : InputSeq F) : Prop :=
  seq.IsLRML ∧ seq.IsREL

/-- Every `RML` derivation is an `RMA` derivation. -/
theorem IsRML.isRMA : {F : ClauseSet V} → {seq : InputSeq F} → seq.IsRML → seq.IsRMA
  | _, .single _, _ => trivial
  | _, .cons _ _, h => ⟨h.1.hasMerge, h.2.isRMA⟩

/-- Every `REL` derivation is an `RMA` derivation. -/
theorem IsREL.isRMA : {F : ClauseSet V} → {seq : InputSeq F} → seq.IsREL → seq.IsRMA
  | _, .single _, _ => trivial
  | _, .cons d _, h =>
    let ⟨k, hk, _, hm⟩ := d.exists_first_empowering_merge h.1
    ⟨⟨k, hk, hm⟩, h.2.isRMA⟩

/-- A prefix of lemma derivations transforming a clause set `F` into `D`. -/
inductive LemmaSeq : ClauseSet V → ClauseSet V → Type _ where
  /-- Empty lemma prefix. -/
  | nil (F : ClauseSet V) : LemmaSeq F F
  /-- Prepend one lemma derivation. -/
  | cons {F D : ClauseSet V} (d : InputDeriv F) (rest : LemmaSeq (insert d.concl F) D) :
      LemmaSeq F D

namespace LemmaSeq

/-- Total resolution length of a lemma prefix. -/
@[expose] def length : {F D : ClauseSet V} → LemmaSeq F D → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons d rest => d.length + rest.length

/-- Formula inclusion `F ⊆ D` witnessed by a lemma prefix. -/
theorem subset : {F D : ClauseSet V} → LemmaSeq F D → F ⊆ D
  | _, _, .nil _ => subset_rfl
  | _, _, .cons _ rest => (Finset.subset_insert _ _).trans rest.subset

/-- Concatenation of two lemma prefixes. -/
@[expose] def append : {F D E : ClauseSet V} → LemmaSeq F D → LemmaSeq D E → LemmaSeq F E
  | _, _, _, .nil _, s₂ => s₂
  | _, _, _, .cons d rest, s₂ => .cons d (rest.append s₂)

/-- Length of concatenated lemma prefixes. -/
@[simp] theorem length_append : {F D E : ClauseSet V} → (s₁ : LemmaSeq F D) → (s₂ : LemmaSeq D E) →
    (s₁.append s₂).length = s₁.length + s₂.length
  | _, _, _, .nil _, _ => by simp [append, length]
  | _, _, _, .cons _ rest, s₂ => by simp [append, length, length_append rest s₂, Nat.add_assoc]

/-- Prepending a lemma prefix onto an `InputSeq`. -/
@[expose] def toInputSeq : {F D : ClauseSet V} → LemmaSeq F D → InputSeq D → InputSeq F
  | _, _, .nil _, tail => tail
  | _, _, .cons d rest, tail => .cons d (rest.toInputSeq tail)

/-- Conclusion of `toInputSeq`. -/
@[simp] theorem concl_toInputSeq : {F D : ClauseSet V} → (s : LemmaSeq F D) → (tail : InputSeq D) →
    (s.toInputSeq tail).concl = tail.concl
  | _, _, .nil _, _ => rfl
  | _, _, .cons _ rest, tail => concl_toInputSeq rest tail

/-- Length of `toInputSeq`. -/
@[simp] theorem length_toInputSeq : {F D : ClauseSet V} → (s : LemmaSeq F D) → (tail : InputSeq D) →
    (s.toInputSeq tail).length = s.length + tail.length
  | _, _, .nil _, _ => by simp [toInputSeq, length]
  | _, _, .cons _ rest, tail => by
    simp [toInputSeq, InputSeq.length, length, length_toInputSeq rest tail, Nat.add_assoc]

/-- `LREML` property on a lemma prefix: every lemma is a merge, strongly regular, and
1-empowering. -/
@[expose] def IsLREML : {F D : ClauseSet V} → LemmaSeq F D → Prop
  | _, _, .nil _ => True
  | F, _, .cons d rest =>
      (d.ConclIsMerge ∧ d.IsStronglyRegular ∧ IsOneEmpowering F d.concl) ∧ rest.IsLREML

/-- Concatenation preserves `IsLREML`. -/
theorem IsLREML.append : {F D E : ClauseSet V} → {s₁ : LemmaSeq F D} → {s₂ : LemmaSeq D E} →
    s₁.IsLREML → s₂.IsLREML → (s₁.append s₂).IsLREML
  | _, _, _, .nil _, _, _, h₂ => h₂
  | _, _, _, .cons _ _, _, h₁, h₂ => ⟨h₁.1, h₁.2.append h₂⟩

/-- `toInputSeq` preserves `IsLREML`. -/
theorem IsLREML.toInputSeq : {F D : ClauseSet V} → {s : LemmaSeq F D} → {t : InputSeq D} →
    s.IsLREML → t.IsLREML → (s.toInputSeq t).IsLREML
  | _, _, .nil _, _, _, ht => ht
  | _, _, .cons _ _, _, hs, ht =>
      have hr := hs.2.toInputSeq ht
      ⟨⟨⟨hs.1.1, hr.1.1⟩, ⟨hs.1.2.1, hr.1.2⟩⟩, ⟨hs.1.2.2, hr.2⟩⟩

/-- A lemma prefix introduces no new variables. -/
theorem formulaVars_subset : {F D : ClauseSet V} → LemmaSeq F D → formulaVars D ⊆ formulaVars F
  | _, _, .nil _ => subset_rfl
  | F, _, .cons d rest => by
    have h1 : formulaVars (insert d.concl F) ⊆ formulaVars F := by
      intro v hv
      obtain ⟨C, hC, b, hb⟩ := mem_formulaVars.1 hv
      rcases Finset.mem_insert.1 hC with rfl | hCF
      · exact d.clauseVars_spineAt_subset d.length le_rfl (mem_clauseVars.2 ⟨b, hb⟩)
      · exact mem_formulaVars.2 ⟨C, hCF, b, hb⟩
    exact rest.formulaVars_subset.trans h1

end LemmaSeq
end InputSeq

/-! ### DAG resolution and linear-overhead simulation by `LREML` -/

/-- A single step in an annotated DAG resolution derivation. -/
inductive ResStep (V : Type*) where
  /-- An axiom clause from the formula. -/
  | ax (clause : Finset (Literal V))
  /-- Resolution of lines `p` and `q` on pivot variable `v`, producing `clause`. -/
  | res (p q : ℕ) (v : V) (clause : Finset (Literal V))

/-- The clause produced by a `ResStep`. -/
@[expose] def ResStep.clause : ResStep V → Finset (Literal V)
  | .ax C => C
  | .res _ _ _ C => C

/-- An annotated DAG resolution derivation from `F`. -/
structure ResDeriv [DecidableEq V] (F : ClauseSet V) where
  /-- Ordered list of derivation steps. -/
  steps : List (ResStep V)
  /-- Validity of every step. -/
  valid : ∀ (i : ℕ) (hi : i < steps.length),
    match steps[i] with
    | .ax C => C ∈ F ∧ NonTautological C
    | .res p q v C =>
        ∃ (hp : p < i) (hq : q < i),
          IsResStep (steps[p]'(lt_trans hp hi)).clause (steps[q]'(lt_trans hq hi)).clause v C

namespace ResDeriv

variable [DecidableEq V] {F : ClauseSet V}

/-- The length (number of lines) of a DAG resolution derivation. -/
@[expose] def length (η : ResDeriv F) : ℕ := η.steps.length

/-- The clause at line `i < η.length`. -/
@[expose] def clauseAt (η : ResDeriv F) (i : ℕ) (hi : i < η.length) : Finset (Literal V) :=
  (η.steps[i]'hi).clause

/-- Whether a DAG resolution derivation is a refutation (nonempty, ending with `∅`). -/
@[expose] def IsRefutation (η : ResDeriv F) : Prop :=
  ∃ hpos : 0 < η.length, η.clauseAt (η.length - 1) (Nat.sub_lt hpos Nat.one_pos) = ∅

end ResDeriv

private theorem castInputDeriv_props [DecidableEq V] {A B : ClauseSet V} (h : A = B)
    (d : InputDeriv A) :
    (h ▸ d).IsStronglyRegular = d.IsStronglyRegular ∧
      (h ▸ d).concl = d.concl ∧ (h ▸ d).length = d.length := by
  subst h; exact ⟨rfl, rfl, rfl⟩

private theorem split_at_first_empowering [DecidableEq V] {D : ClauseSet V}
    (d : InputDeriv D) (hsr : d.IsStronglyRegular) (hemp : IsOneEmpowering D d.concl) :
    ∃ (pref : InputDeriv D) (suff : InputDeriv (insert pref.concl D)),
      pref.ConclIsMerge ∧ pref.IsStronglyRegular ∧ IsOneEmpowering D pref.concl ∧
      suff.IsStronglyRegular ∧ suff.concl = d.concl ∧
      0 < pref.length ∧ pref.length + suff.length = d.length := by
  obtain ⟨k, hk, hempK, hmergeK⟩ := d.exists_first_empowering_merge hemp
  let pref := d.take (k + 1)
  let suff0 := d.drop (k + 1) (Nat.succ_le_of_lt hk)
  have hpref_len : pref.length = k + 1 := d.length_take (Nat.succ_le_of_lt hk)
  have hpref_concl : pref.concl = d.spineAt (k + 1) hk := d.concl_take (Nat.succ_le_of_lt hk)
  have hpref_cm : pref.ConclIsMerge := by
    refine ⟨show 0 < pref.length by omega, ?_⟩
    unfold InputDeriv.IsMergeStep
    have h1 : pref.length - 1 = k := by omega
    have hsp : pref.spineAt (pref.length - 1) (Nat.sub_le _ _) = d.spineAt k (Nat.le_of_lt hk) := by
      have h := d.spineAt_take (k := k + 1) (i := pref.length - 1) (Nat.sub_le _ _)
      simpa [h1] using h
    have hlt_p : pref.length - 1 < pref.length := Nat.sub_lt (by omega) Nat.one_pos
    have hst : pref.steps[pref.length - 1]'hlt_p = d.steps[k]'hk := by
      have hc : ∀ (a : ℕ) (ha : a < pref.length), a = k → pref.steps[a]'ha = d.steps[k]'hk :=
        fun _ _ h => by subst h; exact List.getElem_take
      exact hc _ hlt_p h1
    rw [hsp, hst]; exact hmergeK
  have hcast := castInputDeriv_props (congrArg (fun E => insert E D) hpref_concl.symm) suff0
  let suff : InputDeriv (insert pref.concl D) :=
    congrArg (fun E => insert E D) hpref_concl.symm ▸ suff0
  exact ⟨pref, suff, hpref_cm, hsr.take (k + 1), hpref_concl.symm ▸ hempK,
    hcast.1.symm ▸ hsr.drop (k + 1) (Nat.succ_le_of_lt hk),
    hcast.2.1.trans (d.concl_drop (k + 1) (Nat.succ_le_of_lt hk)), by omega,
    by rw [hpref_len, hcast.2.2, d.length_drop (k + 1) (Nat.succ_le_of_lt hk)]; omega⟩

private theorem lreml_sim_step [DecidableEq V] :
    ∀ (q : ℕ) {D : ClauseSet V} {A B C : Finset (Literal V)} {v : V}
      (_hres : IsResStep A B v C) (dA dB : InputDeriv D),
      dA.IsStronglyRegular → dB.IsStronglyRegular →
      dA.concl ⊆ A → dB.concl ⊆ B → dA.length + dB.length ≤ q →
      ∃ (D' : ClauseSet V) (pre : InputSeq.LemmaSeq D D'),
        pre.IsLREML ∧ pre.length ≤ q ∧ InputClosure D' C := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro D A B C v hres dA dB hsrA hsrB hAsub hBsub hq
    by_cases hCcl : InputClosure D C
    · exact ⟨D, .nil D, trivial, Nat.zero_le _, hCcl⟩
    · have hvp : (v, true) ∈ dA.concl := by
        by_contra hnot
        exact hCcl ⟨dA, fun m hm => by
          rw [hres.eq_resolvent, mem_resolvent]; exact Or.inl ⟨fun h => hnot (h ▸ hm), hAsub hm⟩⟩
      have hvq : (v, false) ∈ dB.concl := by
        by_contra hnot
        exact hCcl ⟨dB, fun m hm => by
          rw [hres.eq_resolvent, mem_resolvent]; exact Or.inr ⟨fun h => hnot (h ▸ hm), hBsub hm⟩⟩
      let C' := resolvent dA.concl dB.concl v
      have hC'sub : C' ⊆ C := fun m hm => by
        rw [hres.eq_resolvent, mem_resolvent]
        rcases mem_resolvent.1 hm with ⟨hne, h1⟩ | ⟨hne, h2⟩
        · exact Or.inl ⟨hne, hAsub h1⟩
        · exact Or.inr ⟨hne, hBsub h2⟩
      have hres' : IsResStep dA.concl dB.concl v C' :=
        ⟨hvp, hvq, rfl, hres.nonTaut.subset hC'sub⟩
      have hor : IsOneEmpowering D dA.concl ∨ IsOneEmpowering D dB.concl := by
        by_contra hneither; push Not at hneither
        have hAabs : IsAbsorbed D dA.concl := by
          by_contra hna
          exact hneither.1 ((isOneEmpowering_iff_not_isAbsorbed
            dA.nonTautological_concl dA.entails_concl).2 hna)
        have hBabs : IsAbsorbed D dB.concl := by
          by_contra hna
          exact hneither.2 ((isOneEmpowering_iff_not_isAbsorbed
            dB.nonTautological_concl dB.entails_concl).2 hna)
        exact hCcl ((inputClosure_of_isAbsorbed hres' hAabs hBabs).mono_clause hC'sub)
      rcases hor with hempA | hempB
      · obtain ⟨pref, suff, hcm, hpsr, hpemp, hssr, hscl, hpos, hsum⟩ :=
          split_at_first_empowering dA hsrA hempA
        obtain ⟨D', rest, hlreml', hlen', hcl'⟩ :=
          ih (q - pref.length) (by omega) hres suff (dB.mono (Finset.subset_insert pref.concl D))
            hssr hsrB (hscl ▸ hAsub) hBsub (by rw [InputDeriv.length_mono]; omega)
        exact ⟨D', .cons pref rest, ⟨⟨hcm, hpsr, hpemp⟩, hlreml'⟩,
          by simp only [InputSeq.LemmaSeq.length]; omega, hcl'⟩
      · obtain ⟨pref, suff, hcm, hpsr, hpemp, hssr, hscl, hpos, hsum⟩ :=
          split_at_first_empowering dB hsrB hempB
        obtain ⟨D', rest, hlreml', hlen', hcl'⟩ :=
          ih (q - pref.length) (by omega) hres (dA.mono (Finset.subset_insert pref.concl D)) suff
            hsrA hssr hAsub (hscl ▸ hBsub) (by rw [InputDeriv.length_mono]; omega)
        exact ⟨D', .cons pref rest, ⟨⟨hcm, hpsr, hpemp⟩, hlreml'⟩,
          by simp only [InputSeq.LemmaSeq.length]; omega, hcl'⟩

/-- Linear-overhead simulation of general DAG resolution by `LREML`: if a clause set `F` over at
most `n` variables has a DAG resolution refutation `η` of length `L`, then `F` has an `LREML`
refutation of length at most `2 * n * L + n`. -/
theorem exists_lreml_refutation_of_resDeriv [DecidableEq V] {F : ClauseSet V} {n : ℕ}
    (hn : (formulaVars F).card ≤ n) (η : ResDeriv F) (href : η.IsRefutation) :
    ∃ seq : InputSeq F,
      seq.IsLREML ∧ seq.IsRefutation ∧ seq.length ≤ 2 * n * η.length + n := by
  suffices hbuild : ∀ (t : ℕ) (ht : t ≤ η.length),
      ∃ (D : ClauseSet V) (pre : InputSeq.LemmaSeq F D),
        pre.IsLREML ∧ pre.length ≤ 2 * n * t ∧
        ∀ (i : ℕ) (hi : i < t), InputClosure D (η.clauseAt i (lt_of_lt_of_le hi ht)) by
    obtain ⟨D, pre, hlreml, hlen, hcl⟩ := hbuild η.length le_rfl
    obtain ⟨hpos, hlast⟩ := href
    have hempty : InputClosure D ∅ := hlast ▸ hcl (η.length - 1) (Nat.sub_lt hpos Nat.one_pos)
    obtain ⟨final, hfsr, hsub, hflen⟩ := exists_short_stronglyRegular_inputDeriv hempty
    have hvarsD : (formulaVars D).card ≤ n := (Finset.card_le_card pre.formulaVars_subset).trans hn
    refine ⟨pre.toInputSeq (.single final), hlreml.toInputSeq ⟨⟨trivial, hfsr⟩, trivial⟩, ?_, ?_⟩
    · simp only [InputSeq.IsRefutation, InputSeq.LemmaSeq.concl_toInputSeq, InputSeq.concl]
      exact Finset.subset_empty.1 hsub
    · simp only [InputSeq.LemmaSeq.length_toInputSeq, InputSeq.length]; omega
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨F, .nil F, trivial, Nat.zero_le _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht
    obtain ⟨D, pre, hlreml, hlen, hcl⟩ := ih (Nat.le_of_lt ht)
    have hvarsD : (formulaVars D).card ≤ n := (Finset.card_le_card pre.formulaVars_subset).trans hn
    set C := η.clauseAt t ht
    by_cases hCcl : InputClosure D C
    · refine ⟨D, pre, hlreml, hlen.trans (Nat.mul_le_mul_left _ (Nat.le_succ t)), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · exact hcl i hi'
      · exact hCcl
    · have hv := η.valid t ht
      cases hstep : η.steps[t]'ht with
      | ax A =>
        exfalso; simp only [hstep] at hv
        have hCeq : C = A := by simp [C, ResDeriv.clauseAt, hstep, ResStep.clause]
        exact hCcl (hCeq ▸ inputClosure_of_mem (pre.subset hv.1) hv.2)
      | res p q v C₀ =>
        simp only [hstep] at hv; obtain ⟨hp, hq, hres⟩ := hv
        have hCeq : C = C₀ := by simp [C, ResDeriv.clauseAt, hstep, ResStep.clause]
        obtain ⟨dA, hsrA, hAsub, hAlen⟩ := exists_short_stronglyRegular_inputDeriv (hcl p hp)
        obtain ⟨dB, hsrB, hBsub, hBlen⟩ := exists_short_stronglyRegular_inputDeriv (hcl q hq)
        obtain ⟨D', preStep, hlremlS, hlenS, hclC⟩ :=
          lreml_sim_step (2 * n) hres dA dB hsrA hsrB hAsub hBsub (by omega)
        refine ⟨D', pre.append preStep, hlreml.append hlremlS, ?_, fun i hi => ?_⟩
        · simp only [InputSeq.LemmaSeq.length_append]
          have : 2 * n * (t + 1) = 2 * n * t + 2 * n := by ring
          omega
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
          · exact (hcl i hi').mono_formula preStep.subset
          · have hce : η.clauseAt i (lt_of_lt_of_le (Nat.lt_succ_self i) ht) = C₀ := hCeq
            rw [hce]; exact hclC

end CslibFrontier.Logics.Propositional.Resolution.Merge
