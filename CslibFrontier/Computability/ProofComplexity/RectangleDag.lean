/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.ProofComplexity.SearchDag
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Rectangles and Monotone Boolean Circuits

This module proves the exact equivalence between monotone Boolean circuit node size and
rectangle-DAG size for monotone Karchmer-Wigderson relations under standard Lean axioms.

## Main definitions

* `CslibFrontier.ProofComplexity.IsCombinatorialRectangle`: combinatorial rectangles in a product
  domain.
* `CslibFrontier.ProofComplexity.rectangleFamily`: the family of combinatorial rectangle
  indicators.
* `CslibFrontier.ProofComplexity.RectangleDag`: rectangle-DAGs solving monotone Karchmer-Wigderson
  search relations.

## Main results

* `CslibFrontier.ProofComplexity.exists_rectangleDag_of_monotoneCircuit`: monotone Boolean circuits
  of node size at most `s` yield rectangle-DAGs of size at most `s`.
* `CslibFrontier.ProofComplexity.exists_monotoneCircuit_of_rectangleDag`: rectangle-DAGs of size at
  most `s` yield monotone Boolean circuits of node size at most `s`.
* `CslibFrontier.ProofComplexity.monotoneCircuit_iff_rectangleDag`: exact size equivalence between
  monotone Boolean circuits and rectangle-DAGs.
-/

public section

namespace CslibFrontier.ProofComplexity

open Cslib.Circuits Cslib.Communication

/-- Indicator function `R : X × Y → Bool` is a combinatorial rectangle if
`R (x, y) = A x && B y`. -/
@[expose] def IsCombinatorialRectangle {X Y : Type*} (R : X × Y → Bool) : Prop :=
  ∃ (A : X → Bool) (B : Y → Bool), ∀ x y, R (x, y) = (A x && B y)

/-- The family of combinatorial rectangles over `X × Y`. -/
@[expose] def rectangleFamily (X Y : Type*) : Set (X × Y → Bool) :=
  {R | IsCombinatorialRectangle R}

/-- Membership in `rectangleFamily` is equivalent to `IsCombinatorialRectangle`. -/
@[simp] theorem mem_rectangleFamily_iff {X Y : Type*} {R : X × Y → Bool} :
    R ∈ rectangleFamily X Y ↔ IsCombinatorialRectangle R := Iff.rfl

/-- The constant-`true` indicator is a combinatorial rectangle. -/
@[simp] theorem isCombinatorialRectangle_const_true {X Y : Type*} :
    IsCombinatorialRectangle (fun _ : X × Y => true) :=
  ⟨fun _ => true, fun _ => true, fun _ _ => rfl⟩

/-- The constant-`false` indicator is a combinatorial rectangle. -/
@[simp] theorem isCombinatorialRectangle_const_false {X Y : Type*} :
    IsCombinatorialRectangle (fun _ : X × Y => false) :=
  ⟨fun _ => false, fun _ => false, fun _ _ => rfl⟩

/-- Every product indicator `(x, y) ↦ A x && B y` is a combinatorial rectangle. -/
@[simp] theorem isCombinatorialRectangle_and {X Y : Type*} (A : X → Bool) (B : Y → Bool) :
    IsCombinatorialRectangle (fun p : X × Y => A p.1 && B p.2) :=
  ⟨A, B, fun _ _ => rfl⟩

/-- A rectangle-dag solving `mKW(f)`. -/
abbrev RectangleDag {n : ℕ} (f : PartialBoolFn n) : Type :=
  SearchDag f.mkwRel (rectangleFamily f.OneType f.ZeroType)

private theorem rectangle_cover_cases {X Y : Type*}
    {A A₁ A₂ : X → Bool} {B B₁ B₂ : Y → Bool}
    (hcov : ∀ x y, A x = true → B y = true →
      (A₁ x = true ∧ B₁ y = true) ∨ (A₂ x = true ∧ B₂ y = true)) :
    (∀ x, A x = true → A₁ x = true) ∧ (∀ y, B y = true → B₁ y = true) ∨
    (∀ x, A x = true → A₂ x = true) ∧ (∀ y, B y = true → B₂ y = true) ∨
    (∀ x, A x = true → A₁ x = true ∨ A₂ x = true) ∧
      (∀ y, B y = true → B₁ y = true ∧ B₂ y = true) ∨
    (∀ x, A x = true → A₁ x = true ∧ A₂ x = true) ∧
      (∀ y, B y = true → B₁ y = true ∨ B₂ y = true) ∨
    (∀ x, A x = false) ∨ (∀ y, B y = false) := by
  classical
  by_cases hA : ∀ x, A x = false
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hA))))
  by_cases hB : ∀ y, B y = false
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hB))))
  push Not at hA hB
  obtain ⟨x₀, hx₀⟩ := hA; have hx₀t : A x₀ = true := Bool.eq_true_of_not_eq_false hx₀
  obtain ⟨y₀, hy₀⟩ := hB; have hy₀t : B y₀ = true := Bool.eq_true_of_not_eq_false hy₀
  by_cases h1 : (∀ x, A x = true → A₁ x = true) ∧ (∀ y, B y = true → B₁ y = true)
  · exact Or.inl h1
  by_cases h2 : (∀ x, A x = true → A₂ x = true) ∧ (∀ y, B y = true → B₂ y = true)
  · exact Or.inr (Or.inl h2)
  by_cases hA1 : ∀ x, A x = true → A₁ x = true
  · have hB1 : ¬ ∀ y, B y = true → B₁ y = true := fun h => h1 ⟨hA1, h⟩
    push Not at hB1
    obtain ⟨y₁, hy₁B, hy₁1⟩ := hB1
    have hA2 : ∀ x, A x = true → A₂ x = true := fun x hx =>
      ((hcov x y₁ hx hy₁B).resolve_left fun h => hy₁1 h.2).1
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨fun x hx => ⟨hA1 x hx, hA2 x hx⟩, fun y hy => ?_⟩)))
    rcases hcov x₀ y hx₀t hy with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  · push Not at hA1
    obtain ⟨x₁, hx₁A, hx₁1⟩ := hA1
    have hB2 : ∀ y, B y = true → B₂ y = true := fun y hy =>
      ((hcov x₁ y hx₁A hy).resolve_left fun h => hx₁1 h.1).2
    have hA2 : ¬ ∀ x, A x = true → A₂ x = true := fun h => h2 ⟨h, hB2⟩
    push Not at hA2
    obtain ⟨x₂, hx₂A, hx₂2⟩ := hA2
    have hB1 : ∀ y, B y = true → B₁ y = true := fun y hy =>
      ((hcov x₂ y hx₂A hy).resolve_right fun h => hx₂2 h.1).2
    refine Or.inr (Or.inr (Or.inl ⟨fun x hx => ?_, fun y hy => ⟨hB1 y hy, hB2 y hy⟩⟩))
    rcases hcov x y₀ hx hy₀t with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1

private def monotoneLineChildren {n g : ℕ} (line : Line Monotone.signature n g) :
    Option (Wire n g × Wire n g) :=
  match line with
  | ⟨.const _, _⟩ => none
  | ⟨.and, ws⟩ => some (ws 0, ws 1)
  | ⟨.or, ws⟩ => some (ws 0, ws 1)

private theorem monotoneLineChildren_none_eval {n g : ℕ} (line : Line Monotone.signature n g)
    (h : monotoneLineChildren line = none) (x₁ x₂ : Fin n → Bool) (gs₁ gs₂ : Fin g → Bool) :
    line.eval Monotone.interpretation x₁ gs₁ = line.eval Monotone.interpretation x₂ gs₂ := by
  rcases line with ⟨op, ws⟩
  cases op with
  | const b => rfl
  | and => simp [monotoneLineChildren] at h
  | or => simp [monotoneLineChildren] at h

private theorem monotoneLineChildren_some_mem {n g : ℕ} (p : Program Monotone.signature n g)
    (j : Fin g) {w0 w1 : Wire n g} (h : monotoneLineChildren (p.lines j) = some (w0, w1)) :
    (∀ j', w0 = .gate j' → j' < j) ∧
    (∀ j', w1 = .gate j' → j' < j) ∧
    p.wireSupport w0 ⊆ p.wireSupport (.gate j) ∧
    p.wireSupport w1 ⊆ p.wireSupport (.gate j) ∧
    ∀ (x y : Fin n → Bool),
      p.trace Monotone.interpretation x (.gate j) = true →
      p.trace Monotone.interpretation y (.gate j) = false →
      (p.trace Monotone.interpretation x w0 = true ∧
        p.trace Monotone.interpretation y w0 = false) ∨
      (p.trace Monotone.interpretation x w1 = true ∧
        p.trace Monotone.interpretation y w1 = false) := by
  have hlt : ∀ (a : Fin (Monotone.signature.Arity (p.lines j).op)) (j' : Fin g),
      (p.lines j).wires a = .gate j' → j' < j := program_lines_wires_lt p j
  have hsup : ∀ a : Fin (Monotone.signature.Arity (p.lines j).op),
      p.wireSupport ((p.lines j).wires a) ⊆ p.wireSupport (.gate j) :=
    program_wireSupport_lines_wires_subset p j
  have hev : ∀ z : Fin n → Bool,
      Monotone.interpretation (p.lines j).op
        (fun a => p.trace Monotone.interpretation z ((p.lines j).wires a)) =
        p.trace Monotone.interpretation z (.gate j) :=
    fun z => Program.lines_eval p Monotone.interpretation z j
  generalize p.lines j = line at h hlt hsup hev
  rcases line with ⟨op, ws⟩
  cases op with
  | const b => simp [monotoneLineChildren] at h
  | and =>
    simp only [monotoneLineChildren, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨hlt 0, hlt 1, hsup 0, hsup 1, fun x y hx hy => ?_⟩
    have hx' : (p.trace Monotone.interpretation x (ws 0) &&
        p.trace Monotone.interpretation x (ws 1)) = true := (hev x).trans hx
    have hy' : (p.trace Monotone.interpretation y (ws 0) &&
        p.trace Monotone.interpretation y (ws 1)) = false := (hev y).trans hy
    simp only [Bool.and_eq_true, Bool.and_eq_false_iff] at hx' hy'
    rcases hy' with h20 | h21
    · exact Or.inl ⟨hx'.1, h20⟩
    · exact Or.inr ⟨hx'.2, h21⟩
  | or =>
    simp only [monotoneLineChildren, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨hlt 0, hlt 1, hsup 0, hsup 1, fun x y hx hy => ?_⟩
    have hx' : (p.trace Monotone.interpretation x (ws 0) ||
        p.trace Monotone.interpretation x (ws 1)) = true := (hev x).trans hx
    have hy' : (p.trace Monotone.interpretation y (ws 0) ||
        p.trace Monotone.interpretation y (ws 1)) = false := (hev y).trans hy
    simp only [Bool.or_eq_true, Bool.or_eq_false_iff] at hx' hy'
    rcases hx' with h10 | h11
    · exact Or.inl ⟨h10, hy'.1⟩
    · exact Or.inr ⟨h11, hy'.2⟩

/-- Every monotone Boolean circuit of node size at most `s` computing a partial Boolean function
`f` yields a rectangle-dag of size at most `s` solving `mKW(f)`. -/
theorem exists_rectangleDag_of_monotoneCircuit {n s : ℕ} [NeZero n] {f : PartialBoolFn n}
    {C : Circuit Monotone.signature n 1}
    (hC : f.ComputedByCircuit Monotone.interpretation C) (hsize : circuitNodeSize C ≤ s) :
    ∃ D : RectangleDag f, D.size ≤ s := by
  classical
  let k := C.inputSupport.card
  let eIn : Fin k ≃o C.inputSupport := C.inputSupport.orderIsoOfFin rfl
  let total := k + C.size
  have hpos : 0 < total := by
    cases ho : C.outputs 0 with
    | input i =>
      have hi : i ∈ C.inputSupport := Circuit.mem_inputSupport.2 ⟨0, by simp [ho]⟩
      have hk : 0 < k := Finset.card_pos.2 ⟨i, hi⟩
      omega
    | gate j =>
      have hj : 0 < C.size := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      omega
  let nodeEval : Fin total → (Fin n → Bool) → Bool := fun v x =>
    if hv : v.val < k then x (eIn ⟨v.val, hv⟩).1
    else C.program.trace Monotone.interpretation x (Wire.gate ⟨v.val - k, by omega⟩)
  let wireIdx (w : Wire n C.size) (hw : C.program.wireSupport w ⊆ C.inputSupport) : Fin total :=
    match w with
    | .input i => ⟨(eIn.symm ⟨i, hw (by simp)⟩).val, by omega⟩
    | .gate j => ⟨k + j.val, by omega⟩
  have hwireIdx_eval : ∀ w hw x, nodeEval (wireIdx w hw) x =
      C.program.trace Monotone.interpretation x w := by
    intro w hw x
    cases w with
    | input i =>
      have hlt : (eIn.symm ⟨i, hw (by simp)⟩).val < k := (eIn.symm _).isLt
      simp [wireIdx, nodeEval, hlt]
    | gate j =>
      have hge : ¬ (k + j.val < k) := by omega
      simp [wireIdx, nodeEval, hge]
  have hwireIdx_lt : ∀ {v : Fin total} (hv : ¬ v.val < k) (j : Fin C.size),
      j.val = v.val - k → ∀ (w : Wire n C.size) (hw : C.program.wireSupport w ⊆ C.inputSupport),
      (∀ j', w = .gate j' → j' < j) → (wireIdx w hw).val < v.val := by
    intro v hv j hj w hw hlt
    cases w with
    | input i =>
      have := (eIn.symm ⟨i, hw (by simp)⟩).isLt
      simp only [wireIdx]; omega
    | gate j' =>
      have hlt' : j'.val < j.val := hlt j' rfl
      simp only [wireIdx]; omega
  have hout_sup : C.program.wireSupport (C.outputs 0) ⊆ C.inputSupport := fun i hi =>
    Circuit.mem_inputSupport.2 ⟨0, hi⟩
  let outIdx : Fin total := wireIdx (C.outputs 0) hout_sup
  let size' := outIdx.val + 1
  have hsize'_pos : 0 < size' := Nat.succ_pos _
  have hsize'_le : size' ≤ total := outIdx.isLt
  let validNode : Fin size' → Prop := fun v =>
    v.val < k ∨ ∃ (hj : v.val - k < C.size),
      C.program.wireSupport (.gate ⟨v.val - k, hj⟩) ⊆ C.inputSupport
  have hvalid_wire : ∀ (w' : Wire n C.size) (hw' : C.program.wireSupport w' ⊆ C.inputSupport)
      (hlt' : (wireIdx w' hw').val < size'), validNode ⟨(wireIdx w' hw').val, hlt'⟩ := by
    intro w' hw' hlt'
    cases w' with
    | input i => left; exact (eIn.symm _).isLt
    | gate j' =>
      right
      refine ⟨by simp [wireIdx], ?_⟩
      have hjeq : (⟨(wireIdx (.gate j') hw').val - k, by simp [wireIdx]⟩ : Fin C.size) = j' :=
        Fin.ext (by simp [wireIdx])
      simpa [hjeq] using hw'
  let fn' : Fin size' → f.OneType × f.ZeroType → Bool := fun v p =>
    if validNode v then
      nodeEval ⟨v.val, by omega⟩ p.1.1 && !(nodeEval ⟨v.val, by omega⟩ p.2.1)
    else false
  have hvalid_root : validNode ⟨size' - 1, Nat.sub_lt hsize'_pos Nat.one_pos⟩ := by
    cases ho : C.outputs 0 with
    | input i =>
      left
      have h1 : outIdx.val < k := by simp [outIdx, ho, wireIdx]
      have h2 : size' - 1 = outIdx.val := by simp [size']
      omega
    | gate j =>
      right
      have hEq : size' - 1 = k + j.val := by simp [size', outIdx, ho, wireIdx]
      have hjlt : size' - 1 - k < C.size := by rw [hEq, Nat.add_sub_cancel_left]; exact j.isLt
      refine ⟨hjlt, ?_⟩
      have hjeq : (⟨size' - 1 - k, hjlt⟩ : Fin C.size) = j := Fin.ext (by dsimp only; omega)
      rw [hjeq, ← ho]
      exact hout_sup
  let step' : Fin size' → Sum (Fin n) (Fin size' × Fin size') := fun v =>
    if hv : v.val < k then Sum.inl (eIn ⟨v.val, hv⟩).1
    else
      let j : Fin C.size := ⟨v.val - k, by omega⟩
      if hsup : C.program.wireSupport (.gate j) ⊆ C.inputSupport then
        match hch : monotoneLineChildren (C.program.lines j) with
        | none => Sum.inl 0
        | some (w0, w1) =>
          have hmem := monotoneLineChildren_some_mem C.program j hch
          let u0 := wireIdx w0 (hmem.2.2.1.trans hsup)
          let u1 := wireIdx w1 (hmem.2.2.2.1.trans hsup)
          have hu0 : u0.val < v.val :=
            hwireIdx_lt (v := ⟨v.val, by omega⟩) hv j rfl w0 _ hmem.1
          have hu1 : u1.val < v.val :=
            hwireIdx_lt (v := ⟨v.val, by omega⟩) hv j rfl w1 _ hmem.2.1
          Sum.inr (⟨u0.val, by omega⟩, ⟨u1.val, by omega⟩)
      else Sum.inl 0
  obtain ⟨D, hDle⟩ := SearchDag.ofAcyclic (S := f.mkwRel)
    (F := rectangleFamily f.OneType f.ZeroType) (size := size') hsize'_pos fn'
    (hmem := fun v => by
      by_cases hv : validNode v
      · exact ⟨fun x => nodeEval ⟨v.val, by omega⟩ x.1,
               fun y => !(nodeEval ⟨v.val, by omega⟩ y.1), fun _ _ => by simp [fn', hv]⟩
      · exact ⟨fun _ => false, fun _ => false, fun _ _ => by simp [fn', hv]⟩)
    (step := step')
    (hdag := by
      intro v u w hst
      dsimp only [step'] at hst
      split_ifs at hst with hv hsup
      split at hst
      · cases hst
      · rename_i w0 w1 hch
        cases hst
        have hmem := monotoneLineChildren_some_mem C.program ⟨v.val - k, by omega⟩ hch
        exact ⟨hwireIdx_lt (v := ⟨v.val, by omega⟩) hv ⟨v.val - k, by omega⟩ rfl w0 _ hmem.1,
               hwireIdx_lt (v := ⟨v.val, by omega⟩) hv ⟨v.val - k, by omega⟩ rfl w1 _ hmem.2.1⟩)
    (hroot := fun p => by
      have hidx : (⟨size' - 1, by omega⟩ : Fin total) = outIdx := Fin.ext (by simp [size'])
      have he1 : nodeEval outIdx p.1.1 = true := by
        rw [hwireIdx_eval]; exact hC p.1.1 true p.1.2
      have he2 : nodeEval outIdx p.2.1 = false := by
        rw [hwireIdx_eval]; exact hC p.2.1 false p.2.2
      simp only [fn', hvalid_root, ↓reduceIte, hidx, he1, he2, Bool.not_false, Bool.and_self])
    (hcons := by
      intro v u w hst p hfp
      dsimp only [step'] at hst
      split_ifs at hst with hv hsup
      split at hst
      · cases hst
      · rename_i w0 w1 hch
        cases hst
        have hv_val : validNode v := Or.inr ⟨by omega, hsup⟩
        simp only [fn', hv_val, ↓reduceIte, nodeEval, hv, ↓reduceDIte, Bool.and_eq_true,
          Bool.not_eq_true'] at hfp
        have hmem := monotoneLineChildren_some_mem C.program ⟨v.val - k, by omega⟩ hch
        rcases hmem.2.2.2.2 p.1.1 p.2.1 hfp.1 hfp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          dsimp only [fn']
          rw [ite_eq_left (hvalid_wire _ _ _), hwireIdx_eval, hwireIdx_eval, h1, h2]
          rfl
        · right
          dsimp only [fn']
          rw [ite_eq_left (hvalid_wire _ _ _), hwireIdx_eval, hwireIdx_eval, h1, h2]
          rfl)
    (hleaf := by
      intro v o hst p hfp
      dsimp only [step'] at hst
      split_ifs at hst with hv hsup
      · cases hst
        have hvv : validNode v := Or.inl hv
        simp only [fn', hvv, ↓reduceIte, nodeEval, hv, ↓reduceDIte, Bool.and_eq_true,
          Bool.not_eq_true'] at hfp
        exact hfp
      · split at hst
        · rename_i hch
          have hv_val : validNode v := Or.inr ⟨by omega, hsup⟩
          simp only [fn', hv_val, ↓reduceIte, nodeEval, hv, ↓reduceDIte, Bool.and_eq_true,
            Bool.not_eq_true'] at hfp
          have h1 := Program.lines_eval C.program Monotone.interpretation p.1.1
            ⟨v.val - k, by omega⟩
          have h2 := Program.lines_eval C.program Monotone.interpretation p.2.1
            ⟨v.val - k, by omega⟩
          have heq := monotoneLineChildren_none_eval _ hch p.1.1 p.2.1
            (C.program.eval Monotone.interpretation p.1.1)
            (C.program.eval Monotone.interpretation p.2.1)
          have h1' : C.program.eval Monotone.interpretation p.1.1 ⟨v.val - k, by omega⟩ = true :=
            hfp.1
          have h2' : C.program.eval Monotone.interpretation p.2.1 ⟨v.val - k, by omega⟩ = false :=
            hfp.2
          rw [h1', heq] at h1
          rw [h2'] at h2
          rw [h1] at h2
          cases h2
        · cases hst
      · have hnv : ¬ validNode v := by
          rintro (h1 | ⟨_, h2⟩)
          · exact hv h1
          · exact hsup h2
        simp [fn', hnv] at hfp)
  exact ⟨D, hDle.trans (hsize'_le.trans (by
    rw [circuitNodeSize_eq_size_add_card] at hsize
    simp only [total, k] at hsize ⊢; omega))⟩

/-- Every rectangle-dag of size at most `s` solving `mKW(f)` yields a monotone Boolean circuit of
node size at most `s` computing `f`. -/
theorem exists_monotoneCircuit_of_rectangleDag {n : ℕ} {f : PartialBoolFn n}
    (D : RectangleDag f) :
    ∃ C : Circuit Monotone.signature n 1,
      f.ComputedByCircuit Monotone.interpretation C ∧ circuitNodeSize C ≤ D.size := by
  classical
  choose A B hAB using fun v => D.mem_family v
  have hbuild : ∀ (k : ℕ), k ≤ D.size →
      ∃ (g : ℕ) (p : Program Monotone.signature n g) (used : Finset (Fin n))
        (w : ∀ v : Fin D.size, v.val < k → Wire n g),
        g + used.card ≤ k ∧
        (∀ v (hv : v.val < k), p.wireSupport (w v hv) ⊆ used) ∧
        (∀ v (hv : v.val < k),
          (∀ x : f.OneType, A v x = true → p.trace Monotone.interpretation x.1 (w v hv) = true) ∧
          (∀ y : f.ZeroType, B v y = true →
            p.trace Monotone.interpretation y.1 (w v hv) = false)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, .empty, ∅, fun v hv => absurd hv (Nat.not_lt_zero _), le_rfl,
        fun v hv => absurd hv (Nat.not_lt_zero _), fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, p, used, w, hbudget, hsup, hsep⟩ := ih (by omega)
      let v : Fin D.size := ⟨k, hk⟩
      have extend_same : ∀ (wv : Wire n g) (used' : Finset (Fin n)),
          used ⊆ used' → p.wireSupport wv ⊆ used' → g + used'.card ≤ k + 1 →
          (∀ x : f.OneType, A v x = true → p.trace Monotone.interpretation x.1 wv = true) →
          (∀ y : f.ZeroType, B v y = true → p.trace Monotone.interpretation y.1 wv = false) →
          ∃ (g' : ℕ) (p' : Program Monotone.signature n g') (used'' : Finset (Fin n))
            (w' : ∀ v' : Fin D.size, v'.val < k + 1 → Wire n g'),
            g' + used''.card ≤ k + 1 ∧
            (∀ v' (hv' : v'.val < k + 1), p'.wireSupport (w' v' hv') ⊆ used'') ∧
            (∀ v' (hv' : v'.val < k + 1),
              (∀ x : f.OneType, A v' x = true →
                p'.trace Monotone.interpretation x.1 (w' v' hv') = true) ∧
              (∀ y : f.ZeroType, B v' y = true →
                p'.trace Monotone.interpretation y.1 (w' v' hv') = false)) := by
        intro wv used' husub hwsup hbud hx hy
        refine ⟨g, p, used', fun v' hv' => if hlt : v'.val < k then w v' hlt else wv, hbud, ?_, ?_⟩
        · intro v' hv'
          dsimp only
          split_ifs with hlt
          · exact (hsup v' hlt).trans husub
          · exact hwsup
        · intro v' hv'
          dsimp only
          split_ifs with hlt
          · exact hsep v' hlt
          · have hvEq : v' = v := Fin.ext (by dsimp only [v]; omega)
            subst hvEq; exact ⟨hx, hy⟩
      have extend_gate : ∀ (line : Line Monotone.signature n g),
          (∀ a, p.wireSupport (line.wires a) ⊆ used) →
          (∀ x : f.OneType, A v x = true →
            Monotone.interpretation line.op
              (fun a => p.trace Monotone.interpretation x.1 (line.wires a)) = true) →
          (∀ y : f.ZeroType, B v y = true →
            Monotone.interpretation line.op
              (fun a => p.trace Monotone.interpretation y.1 (line.wires a)) = false) →
          ∃ (g' : ℕ) (p' : Program Monotone.signature n g') (used'' : Finset (Fin n))
            (w' : ∀ v' : Fin D.size, v'.val < k + 1 → Wire n g'),
            g' + used''.card ≤ k + 1 ∧
            (∀ v' (hv' : v'.val < k + 1), p'.wireSupport (w' v' hv') ⊆ used'') ∧
            (∀ v' (hv' : v'.val < k + 1),
              (∀ x : f.OneType, A v' x = true →
                p'.trace Monotone.interpretation x.1 (w' v' hv') = true) ∧
              (∀ y : f.ZeroType, B v' y = true →
                p'.trace Monotone.interpretation y.1 (w' v' hv') = false)) := by
        intro line hlsup hx hy
        refine ⟨g + 1, p.gate line, used,
          fun v' hv' => if hlt : v'.val < k then (w v' hlt).castSucc else Wire.gate (Fin.last g),
          by omega, ?_, ?_⟩
        · intro v' hv'
          dsimp only
          split_ifs with hlt
          · simpa [Program.wireSupport_gate_castSucc] using hsup v' hlt
          · intro i hi
            rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at hi
            obtain ⟨a, ha⟩ := hi
            exact hlsup a ha
        · intro v' hv'
          dsimp only
          split_ifs with hlt
          · simp only [Program.trace_gate_castSucc]
            exact hsep v' hlt
          · have hvEq : v' = v := Fin.ext (by dsimp only [v]; omega)
            subst hvEq
            refine ⟨fun x hAx => ?_, fun y hBy => ?_⟩
            · change (p.gate line).eval Monotone.interpretation x.1 (Fin.last g) = true
              rw [Program.eval_gate_last]; exact hx x hAx
            · change (p.gate line).eval Monotone.interpretation y.1 (Fin.last g) = false
              rw [Program.eval_gate_last]; exact hy y hBy
      cases hst : D.step v with
      | inl i =>
        by_cases hA : ∀ x : f.OneType, A v x = false
        · exact extend_gate ⟨.const false, Fin.elim0⟩ (fun a => Fin.elim0 a)
            (fun x hAx => by simp [hA x] at hAx) (fun _ _ => rfl)
        · by_cases hB : ∀ y : f.ZeroType, B v y = false
          · exact extend_gate ⟨.const true, Fin.elim0⟩ (fun a => Fin.elim0 a)
              (fun _ _ => rfl) (fun y hBy => by simp [hB y] at hBy)
          · push Not at hA hB
            obtain ⟨x₀, hx₀⟩ := hA; have hx₀t : A v x₀ = true := Bool.eq_true_of_not_eq_false hx₀
            obtain ⟨y₀, hy₀⟩ := hB; have hy₀t : B v y₀ = true := Bool.eq_true_of_not_eq_false hy₀
            refine extend_same (Wire.input i) (insert i used) (Finset.subset_insert _ _)
              (by simp) (by have := Finset.card_insert_le i used; omega) ?_ ?_
            · intro x hAx
              have hfn : D.fn v (x, y₀) = true := by rw [hAB v x y₀, hAx, hy₀t]; rfl
              exact (D.leaf_sound v i hst (x, y₀) hfn).1
            · intro y hBy
              have hfn : D.fn v (x₀, y) = true := by rw [hAB v x₀ y, hx₀t, hBy]; rfl
              exact (D.leaf_sound v i hst (x₀, y) hfn).2
      | inr uw =>
        rcases uw with ⟨u, w'⟩
        have ⟨huv, hwv⟩ := D.dag_lt v u w' hst
        have hcov : ∀ x y, A v x = true → B v y = true →
            (A u x = true ∧ B u y = true) ∨ (A w' x = true ∧ B w' y = true) := by
          intro x y hAx hBy
          have hfn : D.fn v (x, y) = true := by rw [hAB v x y, hAx, hBy]; rfl
          rcases D.internal_consistent v u w' hst (x, y) hfn with hu | hw
          · left; rw [hAB u x y, Bool.and_eq_true] at hu; exact hu
          · right; rw [hAB w' x y, Bool.and_eq_true] at hw; exact hw
        rcases rectangle_cover_cases hcov with ⟨hA1, hB1⟩ | ⟨hA2, hB2⟩ | ⟨hAo, hBo⟩ | ⟨hAa, hBa⟩ |
            hA0 | hB0
        · exact extend_same (w u huv) used Finset.Subset.rfl (hsup u huv) (by omega)
            (fun x hAx => (hsep u huv).1 x (hA1 x hAx))
            (fun y hBy => (hsep u huv).2 y (hB1 y hBy))
        · exact extend_same (w w' hwv) used Finset.Subset.rfl (hsup w' hwv) (by omega)
            (fun x hAx => (hsep w' hwv).1 x (hA2 x hAx))
            (fun y hBy => (hsep w' hwv).2 y (hB2 y hBy))
        · exact extend_gate ⟨.or, fun a => if a.val = 0 then w u huv else w w' hwv⟩
            (fun a => by dsimp only; split_ifs <;> exact hsup _ _)
            (fun x hAx => by
              simp only [Monotone.interpretation, Bool.or_eq_true, Fin.val_zero, ↓reduceIte,
                Fin.val_one, one_ne_zero]
              rcases hAo x hAx with h1 | h2
              · exact Or.inl ((hsep u huv).1 x h1)
              · exact Or.inr ((hsep w' hwv).1 x h2))
            (fun y hBy => by
              simp only [Monotone.interpretation, Bool.or_eq_false_iff, Fin.val_zero, ↓reduceIte,
                Fin.val_one, one_ne_zero]
              exact ⟨(hsep u huv).2 y (hBo y hBy).1, (hsep w' hwv).2 y (hBo y hBy).2⟩)
        · exact extend_gate ⟨.and, fun a => if a.val = 0 then w u huv else w w' hwv⟩
            (fun a => by dsimp only; split_ifs <;> exact hsup _ _)
            (fun x hAx => by
              simp only [Monotone.interpretation, Bool.and_eq_true, Fin.val_zero, ↓reduceIte,
                Fin.val_one, one_ne_zero]
              exact ⟨(hsep u huv).1 x (hAa x hAx).1, (hsep w' hwv).1 x (hAa x hAx).2⟩)
            (fun y hBy => by
              simp only [Monotone.interpretation, Bool.and_eq_false_iff, Fin.val_zero, ↓reduceIte,
                Fin.val_one, one_ne_zero]
              rcases hBa y hBy with h1 | h2
              · exact Or.inl ((hsep u huv).2 y h1)
              · exact Or.inr ((hsep w' hwv).2 y h2))
        · exact extend_gate ⟨.const false, Fin.elim0⟩ (fun a => Fin.elim0 a)
            (fun x hAx => by simp [hA0 x] at hAx) (fun _ _ => rfl)
        · exact extend_gate ⟨.const true, Fin.elim0⟩ (fun a => Fin.elim0 a)
            (fun _ _ => rfl) (fun y hBy => by simp [hB0 y] at hBy)
  obtain ⟨g, p, used, w, hbudget, hsup, hsep⟩ := hbuild D.size le_rfl
  by_cases h1ne : Nonempty f.OneType
  · by_cases h0ne : Nonempty f.ZeroType
    · let r : Fin D.size := D.root
      let C : Circuit Monotone.signature n 1 := ⟨p, fun _ => w r r.isLt⟩
      have hC_sup : C.inputSupport ⊆ used := by
        intro i hi
        obtain ⟨o, ho⟩ := Circuit.mem_inputSupport.1 hi
        exact hsup r r.isLt ho
      refine ⟨C, ?_, ?_⟩
      · intro x b hfb
        cases b with
        | true =>
          obtain ⟨y₀⟩ := h0ne
          have hfn : D.fn r (⟨x, hfb⟩, y₀) = true := D.root_eq_true _
          rw [hAB r ⟨x, hfb⟩ y₀, Bool.and_eq_true] at hfn
          exact (hsep r r.isLt).1 ⟨x, hfb⟩ hfn.1
        | false =>
          obtain ⟨x₀⟩ := h1ne
          have hfn : D.fn r (x₀, ⟨x, hfb⟩) = true := D.root_eq_true _
          rw [hAB r x₀ ⟨x, hfb⟩, Bool.and_eq_true] at hfn
          exact (hsep r r.isLt).2 ⟨x, hfb⟩ hfn.2
      · have hcard : C.inputSupport.card ≤ used.card := Finset.card_le_card hC_sup
        rw [circuitNodeSize_eq_size_add_card]
        exact (Nat.add_le_add_left hcard g).trans hbudget
    · let C : Circuit Monotone.signature n 1 :=
        ⟨Program.empty.gate ⟨.const true, Fin.elim0⟩, fun _ => Wire.gate (Fin.last 0)⟩
      refine ⟨C, fun x b hfb => ?_, ?_⟩
      · cases b with
        | true => rfl
        | false => exact absurd ⟨⟨x, hfb⟩⟩ h0ne
      · have hsup0 : C.inputSupport = ∅ := by
          ext i
          simp only [Circuit.mem_inputSupport, Finset.notMem_empty, iff_false, not_exists, C]
          intro _ hi
          rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at hi
          obtain ⟨a, _⟩ := hi
          exact Fin.elim0 a
        have := D.size_pos
        rw [circuitNodeSize_eq_size_add_card, hsup0]
        simp only [Finset.card_empty, add_zero, C]
        omega
  · let C : Circuit Monotone.signature n 1 :=
      ⟨Program.empty.gate ⟨.const false, Fin.elim0⟩, fun _ => Wire.gate (Fin.last 0)⟩
    refine ⟨C, fun x b hfb => ?_, ?_⟩
    · cases b with
      | false => rfl
      | true => exact absurd ⟨⟨x, hfb⟩⟩ h1ne
    · have hsup0 : C.inputSupport = ∅ := by
        ext i
        simp only [Circuit.mem_inputSupport, Finset.notMem_empty, iff_false, not_exists, C]
        intro _ hi
        rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at hi
        obtain ⟨a, _⟩ := hi
        exact Fin.elim0 a
      have := D.size_pos
      rw [circuitNodeSize_eq_size_add_card, hsup0]
      simp only [Finset.card_empty, add_zero, C]
      omega

/-- **Monotone Boolean Circuits vs Rectangle-DAGs**.
A partial monotone Boolean function `f` on `n ≥ 1` variables has a monotone Boolean circuit of node
size at most `s` iff there is a rectangle-dag of size at most `s` solving `mKW(f)`. -/
theorem monotoneCircuit_iff_rectangleDag {n : ℕ} [NeZero n] (f : PartialBoolFn n) (s : ℕ) :
    (∃ C : Circuit Monotone.signature n 1,
      f.ComputedByCircuit Monotone.interpretation C ∧ circuitNodeSize C ≤ s) ↔
    ∃ D : RectangleDag f, D.size ≤ s :=
  ⟨fun ⟨_, hC, hs⟩ => exists_rectangleDag_of_monotoneCircuit hC hs,
   fun ⟨D, hD⟩ =>
     let ⟨C, hC, hs⟩ := exists_monotoneCircuit_of_rectangleDag D
     ⟨C, hC, hs.trans hD⟩⟩

end CslibFrontier.ProofComplexity
