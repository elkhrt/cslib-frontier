/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.ProofComplexity.RectangleDag
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Monotone Real Circuits and Combinatorial Triangle-DAGs

This module formalizes monotone real circuits (arbitrary fan-in-`2` componentwise non-decreasing
real gates), combinatorial triangles, and the exact equivalence between monotone real circuit node
size and triangle-DAG size for monotone Karchmer-Wigderson relations under standard Lean axioms.

## Main definitions

* `CslibFrontier.ProofComplexity.MonotoneRealOp`,
  `CslibFrontier.ProofComplexity.monotoneRealSignature`:
  the signature and interpretation of monotone real gates.
* `CslibFrontier.ProofComplexity.PartialBoolFn.ComputedByRealCircuit`: computation of partial
  Boolean functions by monotone real circuits.
* `CslibFrontier.ProofComplexity.IsCombinatorialTriangle`,
  `CslibFrontier.ProofComplexity.TriangleDag`: combinatorial triangles and triangle-DAGs for
  monotone Karchmer-Wigderson relations.

## Main results

* `CslibFrontier.ProofComplexity.exists_realCircuit_of_monotoneCircuit`: every monotone Boolean
  circuit embeds into a monotone real circuit of the same node size.
* `CslibFrontier.ProofComplexity.isCombinatorialTriangle_iff_exists_real_labels`: characterization
  of combinatorial triangles by real-valued Alice/Bob threshold labelings.
* `CslibFrontier.ProofComplexity.monotoneRealCircuit_iff_triangleDag`: exact size equivalence
  between monotone real circuits and triangle-DAGs.
-/

public section

namespace CslibFrontier.ProofComplexity

open Cslib.Circuits Cslib.Communication

/-! ### 1. Monotone real circuits -/

/-- A binary real operation that is non-decreasing in each argument. -/
@[ext]
structure MonotoneRealOp where
  /-- The underlying binary real function. -/
  toFun : ℝ → ℝ → ℝ
  /-- Componentwise monotonicity. -/
  mono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → toFun a₁ b₁ ≤ toFun a₂ b₂

/-- Gate symbols for monotone real circuits: real constants (arity `0`) and binary non-decreasing
real functions (arity `2`). -/
inductive MonotoneRealGate where
  /-- A real constant gate. -/
  | const (c : ℝ)
  /-- A binary monotone real gate. -/
  | bin (op : MonotoneRealOp)

/-- Arity of a monotone real gate symbol. -/
abbrev monotoneRealArity : MonotoneRealGate → ℕ
  | .const _ => 0
  | .bin _ => 2

/-- The circuit signature for monotone real circuits. -/
abbrev monotoneRealSignature : Signature where
  Op := MonotoneRealGate
  Arity := monotoneRealArity

/-- The standard real-valued interpretation of monotone real circuits. -/
@[expose] def monotoneRealInterpretation : Interpretation monotoneRealSignature ℝ
  | .const c, _ => c
  | .bin op, x => op.toFun (x 0) (x 1)

/-- Convert a Boolean input vector `{0, 1}ⁿ` into a real vector in `{0, 1}ⁿ ⊆ ℝⁿ`. -/
@[expose] def boolToReal {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => if x i then 1 else 0

@[simp] theorem boolToReal_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    boolToReal x i = if x i then 1 else 0 := rfl

/-- A monotone real circuit computes a partial Boolean function `f` if on every defined input `x`
with `f x = b`, the output wire evaluates to `1` when `b = true` and `0` when `b = false`. -/
@[expose] def PartialBoolFn.ComputedByRealCircuit {n : ℕ}
    (C : Circuit monotoneRealSignature n 1) (f : PartialBoolFn n) : Prop :=
  ∀ x b, f x = some b → C.eval monotoneRealInterpretation (boolToReal x) 0 = if b then 1 else 0

private def boolToRealVal (b : Bool) : ℝ := if b then 1 else 0

private def monotoneLineToReal {n g : ℕ} (line : Line Monotone.signature n g) :
    Line monotoneRealSignature n g :=
  match line with
  | ⟨.const b, _⟩ => ⟨.const (boolToRealVal b), Fin.elim0⟩
  | ⟨.and, ws⟩ => ⟨.bin ⟨min, fun _ _ _ _ ha hb => min_le_min ha hb⟩, ws⟩
  | ⟨.or, ws⟩ => ⟨.bin ⟨max, fun _ _ _ _ ha hb => max_le_max ha hb⟩, ws⟩

private def monotoneProgramToReal {n g : ℕ} :
    Program Monotone.signature n g → Program monotoneRealSignature n g
  | .empty => .empty
  | .gate p line => (monotoneProgramToReal p).gate (monotoneLineToReal line)

private theorem trace_monotoneProgramToReal {n g : ℕ} (p : Program Monotone.signature n g)
    (x : Fin n → Bool) (w : Wire n g) :
    (monotoneProgramToReal p).trace monotoneRealInterpretation (boolToReal x) w =
      boolToRealVal (p.trace Monotone.interpretation x w) := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact Fin.elim0 j
  | @gate g' p' line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      refine Fin.lastCases ?_ ?_ j
      · change ((monotoneProgramToReal p').gate (monotoneLineToReal line)).eval
            monotoneRealInterpretation (boolToReal x) (Fin.last g') =
          boolToRealVal ((p'.gate line).eval Monotone.interpretation x (Fin.last g'))
        rw [Program.eval_gate_last, Program.eval_gate_last]
        rcases line with ⟨op, ws⟩
        cases op with
        | const b => rfl
        | and =>
          change min ((monotoneProgramToReal p').trace monotoneRealInterpretation
              (boolToReal x) (ws 0))
            ((monotoneProgramToReal p').trace monotoneRealInterpretation (boolToReal x) (ws 1)) =
            boolToRealVal (p'.trace Monotone.interpretation x (ws 0) &&
              p'.trace Monotone.interpretation x (ws 1))
          rw [ih (ws 0), ih (ws 1)]
          cases p'.trace Monotone.interpretation x (ws 0) <;>
            cases p'.trace Monotone.interpretation x (ws 1) <;> simp [boolToRealVal]
        | or =>
          change max ((monotoneProgramToReal p').trace monotoneRealInterpretation
              (boolToReal x) (ws 0))
            ((monotoneProgramToReal p').trace monotoneRealInterpretation (boolToReal x) (ws 1)) =
            boolToRealVal (p'.trace Monotone.interpretation x (ws 0) ||
              p'.trace Monotone.interpretation x (ws 1))
          rw [ih (ws 0), ih (ws 1)]
          cases p'.trace Monotone.interpretation x (ws 0) <;>
            cases p'.trace Monotone.interpretation x (ws 1) <;> simp [boolToRealVal]
      · intro k
        have h1 := Program.trace_gate_castSucc (monotoneProgramToReal p')
          (monotoneLineToReal line) monotoneRealInterpretation (boolToReal x) (Wire.gate k)
        have h2 := Program.trace_gate_castSucc p' line Monotone.interpretation x (Wire.gate k)
        simpa [monotoneProgramToReal, Wire.castSucc, h1, h2] using ih (Wire.gate k)

private theorem wireSupport_monotoneProgramToReal {n g : ℕ} (p : Program Monotone.signature n g)
    (w : Wire n g) :
    (monotoneProgramToReal p).wireSupport w = p.wireSupport w := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact Fin.elim0 j
  | @gate g' p' line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      refine Fin.lastCases ?_ ?_ j
      · ext i
        simp only [monotoneProgramToReal, Program.wireSupport_gate_last, Line.mem_inputSupport]
        rcases line with ⟨op, ws⟩
        cases op with
        | const b =>
          simp only [monotoneLineToReal]
          exact ⟨fun ⟨a, _⟩ => Fin.elim0 a, fun ⟨a, _⟩ => Fin.elim0 a⟩
        | and =>
          simp only [monotoneLineToReal]
          exact exists_congr fun a => by rw [ih (ws a)]
        | or =>
          simp only [monotoneLineToReal]
          exact exists_congr fun a => by rw [ih (ws a)]
      · intro k
        have h1 := Program.wireSupport_gate_castSucc (monotoneProgramToReal p')
          (monotoneLineToReal line) (Wire.gate k)
        have h2 := Program.wireSupport_gate_castSucc p' line (Wire.gate k)
        change ((monotoneProgramToReal p').gate (monotoneLineToReal line)).wireSupport
            (Wire.gate k).castSucc =
          (p'.gate line).wireSupport (Wire.gate k).castSucc
        rw [h1, h2, ih (Wire.gate k)]

/-- Every monotone Boolean circuit embeds into a monotone real circuit of identical gate count and
node size computing the same partial Boolean function. -/
theorem exists_realCircuit_of_monotoneCircuit {n : ℕ} {f : PartialBoolFn n}
    {C : Circuit Monotone.signature n 1}
    (hC : f.ComputedByCircuit Monotone.interpretation C) :
    ∃ C' : Circuit monotoneRealSignature n 1,
      f.ComputedByRealCircuit C' ∧ C'.size = C.size ∧ circuitNodeSize C' = circuitNodeSize C := by
  let C' : Circuit monotoneRealSignature n 1 := ⟨monotoneProgramToReal C.program, C.outputs⟩
  have hsup : C'.inputSupport = C.inputSupport := by
    ext i
    simp only [Circuit.mem_inputSupport, C', wireSupport_monotoneProgramToReal]
  refine ⟨C', ?_, rfl, by
    rw [circuitNodeSize_eq_size_add_card, circuitNodeSize_eq_size_add_card, hsup]⟩
  intro x b hfb
  have hev := trace_monotoneProgramToReal C.program x (C.outputs 0)
  have hcb : C.program.trace Monotone.interpretation x (C.outputs 0) = b := hC x b hfb
  change (monotoneProgramToReal C.program).trace monotoneRealInterpretation
    (boolToReal x) (C.outputs 0) = if b then 1 else 0
  rw [hev, hcb]
  rfl

/-! ### 2. Combinatorial triangles and triangle-dags -/

/-- A subset `T ⊆ X × Y` (as a Boolean indicator) is a combinatorial triangle if whenever
`(x, y) ∈ T` and `(x', y') ∈ T`, at least one of `(x, y') ∈ T` or `(x', y) ∈ T` holds. -/
@[expose] def IsCombinatorialTriangle {X Y : Type*} (T : X × Y → Bool) : Prop :=
  ∀ x y x' y', T (x, y) = true → T (x', y') = true → T (x, y') = true ∨ T (x', y) = true

/-- Every combinatorial rectangle is a combinatorial triangle. -/
theorem IsCombinatorialRectangle.isCombinatorialTriangle {X Y : Type*} {R : X × Y → Bool}
    (hR : IsCombinatorialRectangle R) : IsCombinatorialTriangle R := by
  obtain ⟨A, B, hAB⟩ := hR
  intro x y x' y' h1 h2
  rw [hAB] at h1 h2
  simp only [Bool.and_eq_true] at h1 h2
  left
  rw [hAB, h1.1, h2.2]
  rfl

/-- Row-inclusion trichotomy for a combinatorial triangle: for any `x, x' : X`, either the row of
`x` is contained in the row of `x'` or vice versa. -/
theorem IsCombinatorialTriangle.row_subset_or_subset {X Y : Type*} {T : X × Y → Bool}
    (hT : IsCombinatorialTriangle T) (x x' : X) :
    (∀ y, T (x, y) = true → T (x', y) = true) ∨ (∀ y, T (x', y) = true → T (x, y) = true) := by
  by_contra h
  push Not at h
  obtain ⟨⟨y, hxy, hx'y⟩, ⟨y', hx'y', hxy'⟩⟩ := h
  rcases hT x y x' y' hxy hx'y' with h1 | h2
  · exact hxy' h1
  · exact hx'y h2

/-- Finite characterization of combinatorial triangles: `T` is a combinatorial triangle iff there
exist real labels `a : X → ℝ` and `b : Y → ℝ` with `T (x, y) = true ↔ a x < b y`. -/
theorem isCombinatorialTriangle_iff_exists_real_labels {X Y : Type*} [Finite Y]
    {T : X × Y → Bool} :
    IsCombinatorialTriangle T ↔ ∃ (a : X → ℝ) (b : Y → ℝ), ∀ x y, T (x, y) = true ↔ a x < b y := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  constructor
  · intro hT
    let rowCard : X → ℕ := fun x => (Finset.univ.filter fun y : Y => T (x, y) = true).card
    let a : X → ℝ := fun x => -(rowCard x : ℝ)
    let S (y : Y) : Finset (Fin (Fintype.card Y + 1)) :=
      Finset.univ.filter fun c => ∃ x, T (x, y) = true ∧ rowCard x = c.val
    have hSne : ∀ y, (∃ x : X, T (x, y) = true) → (S y).Nonempty := by
      rintro y ⟨x, hx⟩
      exact ⟨⟨rowCard x, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩⟩
    let colMin : Y → ℝ := fun y =>
      if h : ∃ x : X, T (x, y) = true then
        -(((S y).min' (hSne y h)).val : ℝ) + (1 / 2 : ℝ)
      else
        -((Fintype.card Y : ℝ) + 1)
    refine ⟨a, colMin, fun x y => ?_⟩
    constructor
    · intro hxy
      have hex : ∃ x', T (x', y) = true := ⟨x, hxy⟩
      simp only [colMin, hex, ↓reduceDIte, a]
      have hmem : (⟨rowCard x, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ :
          Fin (Fintype.card Y + 1)) ∈ S y :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hxy, rfl⟩
      have hmin_le : ((S y).min' (hSne y hex)).val ≤ rowCard x :=
        Finset.min'_le (S y) _ hmem
      have hmin_le' : (((S y).min' (hSne y hex)).val : ℝ) ≤ rowCard x := by
        exact_mod_cast hmin_le
      linarith
    · intro hlt
      by_cases hex : ∃ x', T (x', y) = true
      · simp only [colMin, hex, ↓reduceDIte, a] at hlt
        have hmem := Finset.min'_mem (S y) (hSne y hex)
        obtain ⟨x', hx'y, hrx'⟩ := (Finset.mem_filter.1 hmem).2
        have hle_real : (rowCard x' : ℝ) < (rowCard x : ℝ) + 1 / 2 := by
          have hcast : (rowCard x' : ℝ) = (((S y).min' (hSne y hex)).val : ℝ) := by
            exact_mod_cast hrx'
          linarith
        have hle : rowCard x' ≤ rowCard x := by
          by_contra hgt
          push Not at hgt
          have : (rowCard x : ℝ) + 1 ≤ (rowCard x' : ℝ) := by exact_mod_cast hgt
          linarith
        rcases hT.row_subset_or_subset x' x with hsub | hsub
        · exact hsub y hx'y
        · have heq : (Finset.univ.filter fun y' : Y => T (x, y') = true) =
              (Finset.univ.filter fun y' : Y => T (x', y') = true) :=
            Finset.eq_of_subset_of_card_le
              (fun y' hy' => Finset.mem_filter.2
                ⟨Finset.mem_univ _, hsub y' (Finset.mem_filter.1 hy').2⟩)
              hle
          have : y ∈ Finset.univ.filter fun y' : Y => T (x, y') = true := by
            rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'y⟩
          exact (Finset.mem_filter.1 this).2
      · simp only [colMin, hex, ↓reduceDIte, a] at hlt
        have hcard : (rowCard x : ℝ) ≤ Fintype.card Y := by
          exact_mod_cast Finset.card_le_univ (Finset.univ.filter fun y' : Y => T (x, y') = true)
        linarith
  · rintro ⟨a, b, hab⟩ x y x' y' h1 h2
    have h1' := (hab x y).1 h1
    have h2' := (hab x' y').1 h2
    rcases le_total (a x) (a x') with hle | hle
    · exact Or.inl ((hab x y').2 (lt_of_le_of_lt hle h2'))
    · exact Or.inr ((hab x' y).2 (lt_of_le_of_lt hle h1'))

/-- The family of combinatorial triangles over `X × Y`. -/
@[expose] def triangleFamily (X Y : Type*) : Set (X × Y → Bool) :=
  {T | IsCombinatorialTriangle T}

/-- A triangle-dag solving `mKW(f)`. -/
abbrev TriangleDag {n : ℕ} (f : PartialBoolFn n) : Type :=
  SearchDag f.mkwRel (triangleFamily f.OneType f.ZeroType)

/-- Every rectangle-dag solving `mKW(f)` is in particular a triangle-dag of the same size. -/
theorem exists_triangleDag_of_rectangleDag {n : ℕ} {f : PartialBoolFn n} (D : RectangleDag f) :
    ∃ D' : TriangleDag f, D'.size = D.size :=
  D.comap id id (fun _ hR => hR.isCombinatorialTriangle) (fun _ _ h => h)

/-! ### 3. Monotone real circuits versus triangle-dags -/

private def realLineChildren {n g : ℕ} (line : Line monotoneRealSignature n g) :
    Option (Wire n g × Wire n g) :=
  match line with
  | ⟨.const _, _⟩ => none
  | ⟨.bin _, ws⟩ => some (ws 0, ws 1)

private theorem realLineChildren_none_eval {n g : ℕ} (line : Line monotoneRealSignature n g)
    (h : realLineChildren line = none) (x₁ x₂ : Fin n → ℝ) (gs₁ gs₂ : Fin g → ℝ) :
    line.eval monotoneRealInterpretation x₁ gs₁ = line.eval monotoneRealInterpretation x₂ gs₂ := by
  rcases line with ⟨op, ws⟩
  cases op with
  | const c => rfl
  | bin _ => simp [realLineChildren] at h

private theorem realLineChildren_some_mem {n g : ℕ} (p : Program monotoneRealSignature n g)
    (j : Fin g) {w0 w1 : Wire n g} (h : realLineChildren (p.lines j) = some (w0, w1)) :
    (∀ j', w0 = .gate j' → j' < j) ∧
    (∀ j', w1 = .gate j' → j' < j) ∧
    p.wireSupport w0 ⊆ p.wireSupport (.gate j) ∧
    p.wireSupport w1 ⊆ p.wireSupport (.gate j) ∧
    ∀ (x y : Fin n → ℝ),
      p.trace monotoneRealInterpretation y (.gate j) <
        p.trace monotoneRealInterpretation x (.gate j) →
      p.trace monotoneRealInterpretation y w0 < p.trace monotoneRealInterpretation x w0 ∨
      p.trace monotoneRealInterpretation y w1 < p.trace monotoneRealInterpretation x w1 := by
  have hlt : ∀ (a : Fin (monotoneRealSignature.Arity (p.lines j).op)) (j' : Fin g),
      (p.lines j).wires a = .gate j' → j' < j := program_lines_wires_lt p j
  have hsup : ∀ a : Fin (monotoneRealSignature.Arity (p.lines j).op),
      p.wireSupport ((p.lines j).wires a) ⊆ p.wireSupport (.gate j) :=
    program_wireSupport_lines_wires_subset p j
  have hev : ∀ z : Fin n → ℝ,
      monotoneRealInterpretation (p.lines j).op
        (fun a => p.trace monotoneRealInterpretation z ((p.lines j).wires a)) =
        p.trace monotoneRealInterpretation z (.gate j) :=
    fun z => Program.lines_eval p monotoneRealInterpretation z j
  generalize p.lines j = line at h hlt hsup hev
  rcases line with ⟨op, ws⟩
  cases op with
  | const c => simp [realLineChildren] at h
  | bin op =>
    simp only [realLineChildren, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨hlt 0, hlt 1, hsup 0, hsup 1, fun x y hxy => ?_⟩
    have hlt_op : op.toFun (p.trace monotoneRealInterpretation y (ws 0))
        (p.trace monotoneRealInterpretation y (ws 1)) <
        op.toFun (p.trace monotoneRealInterpretation x (ws 0))
          (p.trace monotoneRealInterpretation x (ws 1)) := by
      rw [← hev x, ← hev y] at hxy
      exact hxy
    by_contra hcon
    push Not at hcon
    exact not_le_of_gt hlt_op (op.mono hcon.1 hcon.2)

/-- **Krajíček direction**: every monotone real circuit of node size at most `s` computing
`f` yields a triangle-dag of size at most `s` solving `mKW(f)`.
-/
theorem exists_triangleDag_of_monotoneRealCircuit {n s : ℕ} [NeZero n] {f : PartialBoolFn n}
    {C : Circuit monotoneRealSignature n 1}
    (hC : f.ComputedByRealCircuit C) (hsize : circuitNodeSize C ≤ s) :
    ∃ D : TriangleDag f, D.size ≤ s := by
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
  let nodeEval : Fin total → (Fin n → Bool) → ℝ := fun v x =>
    if hv : v.val < k then boolToReal x (eIn ⟨v.val, hv⟩).1
    else C.program.trace monotoneRealInterpretation (boolToReal x) (Wire.gate ⟨v.val - k, by omega⟩)
  let wireIdx (w : Wire n C.size) (hw : C.program.wireSupport w ⊆ C.inputSupport) : Fin total :=
    match w with
    | .input i => ⟨(eIn.symm ⟨i, hw (by simp)⟩).val, by omega⟩
    | .gate j => ⟨k + j.val, by omega⟩
  have hwireIdx_eval : ∀ w hw x, nodeEval (wireIdx w hw) x =
      C.program.trace monotoneRealInterpretation (boolToReal x) w := by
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
      decide (nodeEval ⟨v.val, by omega⟩ p.2.1 < nodeEval ⟨v.val, by omega⟩ p.1.1)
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
        match hch : realLineChildren (C.program.lines j) with
        | none => Sum.inl 0
        | some (w0, w1) =>
          have hmem := realLineChildren_some_mem C.program j hch
          let u0 := wireIdx w0 (hmem.2.2.1.trans hsup)
          let u1 := wireIdx w1 (hmem.2.2.2.1.trans hsup)
          have hu0 : u0.val < v.val :=
            hwireIdx_lt (v := ⟨v.val, by omega⟩) hv j rfl w0 _ hmem.1
          have hu1 : u1.val < v.val :=
            hwireIdx_lt (v := ⟨v.val, by omega⟩) hv j rfl w1 _ hmem.2.1
          Sum.inr (⟨u0.val, by omega⟩, ⟨u1.val, by omega⟩)
      else Sum.inl 0
  obtain ⟨D, hDle⟩ := SearchDag.ofAcyclic (S := f.mkwRel)
    (F := triangleFamily f.OneType f.ZeroType) (size := size') hsize'_pos fn'
    (hmem := fun v => by
      by_cases hv : validNode v
      · intro x y x' y' h1 h2
        simp only [fn', hv, ↓reduceIte, decide_eq_true_eq] at h1 h2 ⊢
        rcases le_total (nodeEval ⟨v.val, by omega⟩ x.1) (nodeEval ⟨v.val, by omega⟩ x'.1) with
          h | h
        · exact Or.inr (lt_of_lt_of_le h1 h)
        · exact Or.inl (lt_of_lt_of_le h2 h)
      · intro x y x' y' h1 _
        simp [fn', hv] at h1)
    (step := step')
    (hdag := by
      intro v u w hst
      dsimp only [step'] at hst
      split_ifs at hst with hv hsup
      split at hst
      · cases hst
      · rename_i w0 w1 hch
        cases hst
        have hmem := realLineChildren_some_mem C.program ⟨v.val - k, by omega⟩ hch
        exact ⟨hwireIdx_lt (v := ⟨v.val, by omega⟩) hv ⟨v.val - k, by omega⟩ rfl w0 _ hmem.1,
               hwireIdx_lt (v := ⟨v.val, by omega⟩) hv ⟨v.val - k, by omega⟩ rfl w1 _ hmem.2.1⟩)
    (hroot := fun p => by
      have hidx : (⟨size' - 1, by omega⟩ : Fin total) = outIdx := Fin.ext (by simp [size'])
      have he1 : nodeEval outIdx p.1.1 = 1 := by
        rw [hwireIdx_eval]
        exact hC p.1.1 true p.1.2
      have he2 : nodeEval outIdx p.2.1 = 0 := by
        rw [hwireIdx_eval]
        exact hC p.2.1 false p.2.2
      simp only [fn', hvalid_root, ↓reduceIte, hidx, he1, he2, decide_eq_true_eq]
      norm_num)
    (hcons := by
      intro v u w hst p hfp
      dsimp only [step'] at hst
      split_ifs at hst with hv hsup
      split at hst
      · cases hst
      · rename_i w0 w1 hch
        cases hst
        have hv_val : validNode v := Or.inr ⟨by omega, hsup⟩
        simp only [fn', hv_val, ↓reduceIte, nodeEval, hv, ↓reduceDIte,
          decide_eq_true_eq] at hfp
        have hmem := realLineChildren_some_mem C.program ⟨v.val - k, by omega⟩ hch
        rcases hmem.2.2.2.2 (boolToReal p.1.1) (boolToReal p.2.1) hfp with h0 | h1
        · left
          dsimp only [fn']
          rw [ite_eq_left (hvalid_wire _ _ _), hwireIdx_eval, hwireIdx_eval]
          exact decide_eq_true h0
        · right
          dsimp only [fn']
          rw [ite_eq_left (hvalid_wire _ _ _), hwireIdx_eval, hwireIdx_eval]
          exact decide_eq_true h1)
    (hleaf := by
      intro v o hst p hfp
      dsimp only [step'] at hst
      split_ifs at hst with hv hsup
      · cases hst
        have hvv : validNode v := Or.inl hv
        simp only [fn', hvv, ↓reduceIte, nodeEval, hv, ↓reduceDIte, boolToReal_apply,
          decide_eq_true_eq] at hfp
        cases h1 : p.1.1 (eIn ⟨v.val, hv⟩).1 <;> cases h2 : p.2.1 (eIn ⟨v.val, hv⟩).1
        · simp [h1, h2] at hfp
        · simp [h1, h2] at hfp; linarith
        · exact ⟨h1, h2⟩
        · simp [h1, h2] at hfp
      · split at hst
        · rename_i hch
          have hv_val : validNode v := Or.inr ⟨by omega, hsup⟩
          simp only [fn', hv_val, ↓reduceIte, nodeEval, hv, ↓reduceDIte,
            decide_eq_true_eq] at hfp
          have h1 := Program.lines_eval C.program monotoneRealInterpretation (boolToReal p.1.1)
            ⟨v.val - k, by omega⟩
          have h2 := Program.lines_eval C.program monotoneRealInterpretation (boolToReal p.2.1)
            ⟨v.val - k, by omega⟩
          have heq := realLineChildren_none_eval _ hch (boolToReal p.1.1) (boolToReal p.2.1)
            (C.program.eval monotoneRealInterpretation (boolToReal p.1.1))
            (C.program.eval monotoneRealInterpretation (boolToReal p.2.1))
          have hsame : C.program.trace monotoneRealInterpretation (boolToReal p.1.1)
              (.gate ⟨v.val - k, by omega⟩) =
            C.program.trace monotoneRealInterpretation (boolToReal p.2.1)
              (.gate ⟨v.val - k, by omega⟩) := by
            change C.program.eval _ _ _ = C.program.eval _ _ _
            rw [← h1, ← h2, heq]
          rw [hsame] at hfp
          exact absurd hfp (lt_irrefl _)
        · cases hst
      · have hnv : ¬ validNode v := by
          rintro (h1 | ⟨_, h2⟩)
          · exact hv h1
          · exact hsup h2
        simp [fn', hnv] at hfp)
  exact ⟨D, hDle.trans (hsize'_le.trans (by
    rw [circuitNodeSize_eq_size_add_card] at hsize
    simp only [total, k] at hsize ⊢; omega))⟩

/-- **Hrubeš–Pudlák direction**: every triangle-dag of size at most `s` solving `mKW(f)`
yields a monotone real circuit of node size at most `s` computing `f`.
-/
theorem exists_monotoneRealCircuit_of_triangleDag {n : ℕ} {f : PartialBoolFn n}
    (D : TriangleDag f) :
    ∃ C : Circuit monotoneRealSignature n 1,
      f.ComputedByRealCircuit C ∧ circuitNodeSize C ≤ D.size := by
  classical
  let rowCard : Fin D.size → f.OneType → ℕ := fun v x =>
    (Finset.univ.filter fun y : f.ZeroType => D.fn v (x, y) = true).card
  have hrow_lt : ∀ v (x x' : f.OneType) (y : f.ZeroType),
      D.fn v (x, y) = true → D.fn v (x', y) = false → rowCard v x' < rowCard v x := by
    intro v x x' y hxy hx'y
    rcases (D.mem_family v).row_subset_or_subset x' x with hsub | hsub
    · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
      · intro y' hy'
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub y' (Finset.mem_filter.1 hy').2⟩
      · intro heq
        have hy_in : y ∈ Finset.univ.filter fun y' : f.ZeroType => D.fn v (x, y') = true :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩
        rw [← heq] at hy_in
        have := (Finset.mem_filter.1 hy_in).2
        rw [hx'y] at this; cases this
    · have := hsub y hxy
      rw [hx'y] at this; cases this
  by_cases h1ne : Nonempty f.OneType
  · by_cases h0ne : Nonempty f.ZeroType
    · have hbuild : ∀ (k : ℕ), k ≤ D.size →
          ∃ (g : ℕ) (p : Program monotoneRealSignature n g) (used : Finset (Fin n))
            (w : ∀ v : Fin D.size, v.val < k → Wire n g),
            g + used.card ≤ k ∧
            (∀ v (hv : v.val < k), p.wireSupport (w v hv) ⊆ used) ∧
            (∀ v (hv : v.val < k) (x : f.OneType) (y : f.ZeroType),
              D.fn v (x, y) = true →
              p.trace monotoneRealInterpretation (boolToReal y.1) (w v hv) <
                p.trace monotoneRealInterpretation (boolToReal x.1) (w v hv)) := by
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
          cases hst : D.step v with
          | inl i =>
            refine ⟨g, p, insert i used,
              fun v' hv' => if hlt : v'.val < k then w v' hlt else Wire.input i,
              by have := Finset.card_insert_le i used; omega, ?_, ?_⟩
            · intro v' hv'
              dsimp only
              split_ifs with hlt
              · exact (hsup v' hlt).trans (Finset.subset_insert _ _)
              · simp
            · intro v' hv' x y hfn
              dsimp only
              split_ifs with hlt
              · exact hsep v' hlt x y hfn
              · have hvEq : v' = v := Fin.ext (by dsimp only [v]; omega)
                subst hvEq
                obtain ⟨hxi, hyi⟩ := D.leaf_sound v i hst (x, y) hfn
                change x.1 i = true at hxi
                change y.1 i = false at hyi
                simp [boolToReal, hxi, hyi]
          | inr uw =>
            rcases uw with ⟨u, w'⟩
            have ⟨huv, hwv⟩ := D.dag_lt v u w' hst
            let gu : (Fin n → Bool) → ℝ := fun z =>
              p.trace monotoneRealInterpretation (boolToReal z) (w u huv)
            let gw : (Fin n → Bool) → ℝ := fun z =>
              p.trace monotoneRealInterpretation (boolToReal z) (w w' hwv)
            let phiFun : ℝ → ℝ → ℝ := fun a b =>
              let S := (Finset.univ : Finset f.OneType).filter fun x => gu x.1 ≤ a ∧ gw x.1 ≤ b
              if hS : S.Nonempty then ((S.image (rowCard v)).max' (hS.image _) : ℝ) else -1
            have hphi_mono : ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, a₁ ≤ a₂ → b₁ ≤ b₂ →
                phiFun a₁ b₁ ≤ phiFun a₂ b₂ := by
              intro a₁ a₂ b₁ b₂ ha hb
              simp only [phiFun]
              set S₁ := (Finset.univ : Finset f.OneType).filter fun x => gu x.1 ≤ a₁ ∧ gw x.1 ≤ b₁
              set S₂ := (Finset.univ : Finset f.OneType).filter fun x => gu x.1 ≤ a₂ ∧ gw x.1 ≤ b₂
              have hsub : S₁ ⊆ S₂ := fun x hx => by
                have h := (Finset.mem_filter.1 hx).2
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h.1.trans ha, h.2.trans hb⟩
              split_ifs with h1 h2 h3
              · exact_mod_cast Finset.max'_le _ _ _ fun c hc =>
                  Finset.le_max' _ c (Finset.image_subset_image hsub hc)
              · exact absurd (h1.mono hsub) h2
              · have : (0 : ℝ) ≤ ((S₂.image (rowCard v)).max' (h3.image _) : ℝ) := by positivity
                linarith
              · exact le_rfl
            let op : MonotoneRealOp := ⟨phiFun, hphi_mono⟩
            let line : Line monotoneRealSignature n g :=
              ⟨.bin op, fun a => if a.val = 0 then w u huv else w w' hwv⟩
            refine ⟨g + 1, p.gate line, used,
              fun v' hv' =>
                if hlt : v'.val < k then (w v' hlt).castSucc else Wire.gate (Fin.last g),
              by omega, ?_, ?_⟩
            · intro v' hv'
              dsimp only
              split_ifs with hlt
              · simpa [Program.wireSupport_gate_castSucc] using hsup v' hlt
              · intro i hi
                rw [Program.wireSupport_gate_last, Line.mem_inputSupport] at hi
                obtain ⟨a, ha⟩ := hi
                dsimp only [line] at ha
                split_ifs at ha
                · exact hsup u huv ha
                · exact hsup w' hwv ha
            · intro v' hv' x y hfn
              dsimp only
              split_ifs with hlt
              · simp only [Program.trace_gate_castSucc]
                exact hsep v' hlt x y hfn
              · have hvEq : v' = v := Fin.ext (by dsimp only [v]; omega)
                subst hvEq
                change (p.gate line).eval monotoneRealInterpretation (boolToReal y.1) (Fin.last g) <
                  (p.gate line).eval monotoneRealInterpretation (boolToReal x.1) (Fin.last g)
                rw [Program.eval_gate_last, Program.eval_gate_last]
                change phiFun (gu y.1) (gw y.1) < phiFun (gu x.1) (gw x.1)
                have hx_ge : (rowCard v x : ℝ) ≤ phiFun (gu x.1) (gw x.1) := by
                  simp only [phiFun]
                  set Sx : Finset f.OneType :=
                    (Finset.univ : Finset f.OneType).filter
                      fun x' => gu x'.1 ≤ gu x.1 ∧ gw x'.1 ≤ gw x.1
                  have hne : Sx.Nonempty :=
                    ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, le_rfl, le_rfl⟩⟩
                  simp only [hne, ↓reduceDIte]
                  exact_mod_cast Finset.le_max' (Sx.image (rowCard v)) (rowCard v x)
                    (Finset.mem_image_of_mem _
                      (Finset.mem_filter.2 ⟨Finset.mem_univ x, le_rfl, le_rfl⟩))
                have hy_lt : phiFun (gu y.1) (gw y.1) < (rowCard v x : ℝ) := by
                  simp only [phiFun]
                  split_ifs with hSy
                  · have hmax_lt :
                        ((Finset.image (rowCard v) _).max' (hSy.image _)) < rowCard v x := by
                      rw [Finset.max'_lt_iff]
                      intro c hc
                      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hc
                      obtain ⟨hx'u, hx'w⟩ := (Finset.mem_filter.1 hx').2
                      have hnu : D.fn u (x', y) = false := by
                        by_contra ht
                        exact not_lt_of_ge hx'u
                          (hsep u huv x' y (Bool.eq_true_of_not_eq_false ht))
                      have hnw : D.fn w' (x', y) = false := by
                        by_contra ht
                        exact not_lt_of_ge hx'w
                          (hsep w' hwv x' y (Bool.eq_true_of_not_eq_false ht))
                      have hnv : D.fn v (x', y) = false := by
                        by_contra ht
                        rcases D.internal_consistent v u w' hst (x', y)
                            (Bool.eq_true_of_not_eq_false ht) with h1 | h2
                        · rw [hnu] at h1; cases h1
                        · rw [hnw] at h2; cases h2
                      exact hrow_lt v x x' y hfn hnv
                    exact_mod_cast hmax_lt
                  · have : (0 : ℝ) ≤ (rowCard v x : ℝ) := by positivity
                    linarith
                exact lt_of_lt_of_le hy_lt hx_ge
      obtain ⟨g₀, p₀, used₀, w₀, hbud₀, hsup₀, hsep₀⟩ := hbuild (D.size - 1) (Nat.sub_le _ _)
      let r : Fin D.size := D.root
      cases hst : D.step r with
      | inl i =>
        let C : Circuit monotoneRealSignature n 1 := ⟨p₀, fun _ => Wire.input i⟩
        refine ⟨C, fun x b hfb => ?_, ?_⟩
        · cases b with
          | true =>
            obtain ⟨y₀⟩ := h0ne
            obtain ⟨hxi, _⟩ := D.leaf_sound r i hst (⟨x, hfb⟩, y₀) (D.root_eq_true _)
            change x i = true at hxi
            change p₀.trace monotoneRealInterpretation (boolToReal x) (Wire.input i) = 1
            simp [boolToReal, hxi]
          | false =>
            obtain ⟨x₀⟩ := h1ne
            obtain ⟨_, hyi⟩ := D.leaf_sound r i hst (x₀, ⟨x, hfb⟩) (D.root_eq_true _)
            change x i = false at hyi
            change p₀.trace monotoneRealInterpretation (boolToReal x) (Wire.input i) = 0
            simp [boolToReal, hyi]
        · have hsupC : C.inputSupport = {i} := by
            ext j
            simp only [Circuit.mem_inputSupport, Finset.mem_singleton, C,
              Program.wireSupport_input, exists_const, eq_comm]
          have : g₀ ≤ D.size - 1 := by omega
          have hpos := D.size_pos
          rw [circuitNodeSize_eq_size_add_card, hsupC]
          simp only [Finset.card_singleton, C]
          omega
      | inr uw =>
        rcases uw with ⟨u, w'⟩
        have ⟨hur, hwr⟩ := D.dag_lt r u w' hst
        have huv : u.val < D.size - 1 := hur
        have hwv : w'.val < D.size - 1 := hwr
        let gu : (Fin n → Bool) → ℝ := fun z =>
          p₀.trace monotoneRealInterpretation (boolToReal z) (w₀ u huv)
        let gw : (Fin n → Bool) → ℝ := fun z =>
          p₀.trace monotoneRealInterpretation (boolToReal z) (w₀ w' hwv)
        let opRoot : MonotoneRealOp :=
          ⟨fun a b => if ∃ x : f.OneType, gu x.1 ≤ a ∧ gw x.1 ≤ b then 1 else 0,
           fun a₁ a₂ b₁ b₂ ha hb => by
            split_ifs with h1 h2
            · exact le_rfl
            · obtain ⟨x, hx1, hx2⟩ := h1
              exact absurd ⟨x, hx1.trans ha, hx2.trans hb⟩ h2
            · norm_num
            · exact le_rfl⟩
        let line : Line monotoneRealSignature n g₀ :=
          ⟨.bin opRoot, fun a => if a.val = 0 then w₀ u huv else w₀ w' hwv⟩
        let C : Circuit monotoneRealSignature n 1 :=
          ⟨p₀.gate line, fun _ => Wire.gate (Fin.last g₀)⟩
        refine ⟨C, fun x b hfb => ?_, ?_⟩
        · cases b with
          | true =>
            change (p₀.gate line).eval monotoneRealInterpretation (boolToReal x) (Fin.last g₀) = 1
            rw [Program.eval_gate_last]
            change (if ∃ x' : f.OneType, gu x'.1 ≤ gu x ∧ gw x'.1 ≤ gw x then 1 else 0) = 1
            exact ite_eq_left ⟨⟨x, hfb⟩, le_rfl, le_rfl⟩
          | false =>
            change (p₀.gate line).eval monotoneRealInterpretation (boolToReal x) (Fin.last g₀) = 0
            rw [Program.eval_gate_last]
            change (if ∃ x' : f.OneType, gu x'.1 ≤ gu x ∧ gw x'.1 ≤ gw x then 1 else 0) = 0
            refine ite_eq_right ?_
            rintro ⟨x', hx'u, hx'w⟩
            rcases D.internal_consistent r u w' hst (x', ⟨x, hfb⟩) (D.root_eq_true _) with h1 | h2
            · exact not_lt_of_ge hx'u (hsep₀ u huv x' ⟨x, hfb⟩ h1)
            · exact not_lt_of_ge hx'w (hsep₀ w' hwv x' ⟨x, hfb⟩ h2)
        · have hsupC : C.inputSupport ⊆ used₀ := by
            intro j hj
            obtain ⟨o, ho⟩ := Circuit.mem_inputSupport.1 hj
            simp only [C, Program.wireSupport_gate_last, Line.mem_inputSupport] at ho
            obtain ⟨a, ha⟩ := ho
            dsimp only [line] at ha
            split_ifs at ha
            · exact hsup₀ u huv ha
            · exact hsup₀ w' hwv ha
          have hcard := Finset.card_le_card hsupC
          have hpos := D.size_pos
          rw [circuitNodeSize_eq_size_add_card]
          change g₀ + 1 + C.inputSupport.card ≤ D.size
          omega
    · let C : Circuit monotoneRealSignature n 1 :=
        ⟨Program.empty.gate ⟨.const 1, Fin.elim0⟩, fun _ => Wire.gate (Fin.last 0)⟩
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
  · let C : Circuit monotoneRealSignature n 1 :=
      ⟨Program.empty.gate ⟨.const 0, Fin.elim0⟩, fun _ => Wire.gate (Fin.last 0)⟩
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

/-- **Monotone Real Circuits vs Triangle-DAGs**.
A partial monotone Boolean function `f` on `n ≥ 1` variables has a monotone real circuit of node
size at most `s` iff there is a triangle-dag of size at most `s` solving `mKW(f)`. -/
theorem monotoneRealCircuit_iff_triangleDag {n : ℕ} [NeZero n] (f : PartialBoolFn n) (s : ℕ) :
    (∃ C : Circuit monotoneRealSignature n 1,
      f.ComputedByRealCircuit C ∧ circuitNodeSize C ≤ s) ↔
    ∃ D : TriangleDag f, D.size ≤ s :=
  ⟨fun ⟨_, hC, hs⟩ => exists_triangleDag_of_monotoneRealCircuit hC hs,
   fun ⟨D, hD⟩ =>
     let ⟨C, hC, hs⟩ := exists_monotoneRealCircuit_of_triangleDag D
     ⟨C, hC, hs.trans hD⟩⟩

end CslibFrontier.ProofComplexity
