module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Basic

import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.MapOp
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normalized Constant-Depth Unbounded-Fan-In AND/OR Circuits

This module defines the normalized constant-depth unbounded-fan-in AND/OR Boolean circuit model
with negations and constants pushed to input leaves, built directly on `Cslib.Circuits.Circuit`
and `Cslib.Circuits.Boolean.Unbounded`.

## Main definitions

* `CslibFrontier.Circuits.Boolean.Normalized.Leaf`, `leafBasis`: literal-and-constant leaf basis
  expanding `n` Boolean inputs into `2 * n + 2` input wires (`x_i`, `¬x_i`, `false`, `true`).
* `CslibFrontier.Circuits.Boolean.Normalized.NormCircuit`, `IsAndOrCircuit`, `ComputesOn`:
  single-output normalized AND/OR circuits and promised Boolean computation.
* `CslibFrontier.Circuits.Boolean.Normalized.IsSigma`, `IsPi`: alternating layered circuit
  orientations (`Σ_d`, `Π_d`).
* `CslibFrontier.Circuits.Boolean.Normalized.circuitSize`, `sigmaSize`, `piSize`: minimum
  non-input gate counts in `ℕ∞`.
* `CslibFrontier.Circuits.Boolean.Normalized.ProjMap`, `ProjReducible`: depth-zero projections
  between promised Boolean functions.

## Main results

* `circuitSize_not`: exact De Morgan dualization `size_d(¬f) = size_d(f)`.
* `exists_pruned_depth_le`: pruning unreachable deep gates without increasing circuit size.
* `circuitSize_three_eq_min`: depth-3 flattening identity
  `size_3(g) = min (size_{Σ_3}(g)) (size_{Π_3}(g))`.
* `projection_monotonicity`, `projection_monotonicity_sigma`, `projection_monotonicity_pi`:
  depth-zero projections preserve circuit size, depth, and alternating orientation.
-/

public section

namespace CslibFrontier.Circuits.Boolean.Normalized

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Finset
open scoped ENNReal

/-! ### 1. Literal-and-Constant Leaf Basis -/

/-- A leaf in a normalized circuit over `n` Boolean inputs: a constant, positive literal,
or negative literal. -/
public inductive Leaf (n : ℕ) where
  | const (b : Bool)
  | pos (i : Fin n)
  | neg (i : Fin n)
  deriving DecidableEq

/-- Evaluate a leaf on a bit string `x : BitString n`. -/
@[expose] public def Leaf.eval {n : ℕ} (x : BitString n) : Leaf n → Bool
  | .const b => b
  | .pos i => x i
  | .neg i => !x i

@[simp] public theorem Leaf.eval_const {n : ℕ} (x : BitString n) (b : Bool) :
    (Leaf.const b).eval x = b := rfl

@[simp] public theorem Leaf.eval_pos {n : ℕ} (x : BitString n) (i : Fin n) :
    (Leaf.pos i).eval x = x i := rfl

@[simp] public theorem Leaf.eval_neg {n : ℕ} (x : BitString n) (i : Fin n) :
    (Leaf.neg i).eval x = !x i := rfl

/-- Negate a leaf. -/
@[expose] public def Leaf.negate {n : ℕ} : Leaf n → Leaf n
  | .const b => .const (!b)
  | .pos i => .neg i
  | .neg i => .pos i

@[simp] public theorem Leaf.eval_negate {n : ℕ} (x : BitString n) (l : Leaf n) :
    l.negate.eval x = !l.eval x := by
  cases l <;> simp [Leaf.eval, Leaf.negate]

@[simp] public theorem Leaf.negate_negate {n : ℕ} (l : Leaf n) : l.negate.negate = l := by
  cases l <;> simp [Leaf.negate]

/-- Encode a `Leaf n` into `Fin (2 * n + 2)`. -/
@[expose] public def Leaf.toFin {n : ℕ} : Leaf n → Fin (2 * n + 2)
  | .pos i => ⟨i.1, by omega⟩
  | .neg i => ⟨n + i.1, by omega⟩
  | .const false => ⟨2 * n, by omega⟩
  | .const true => ⟨2 * n + 1, by omega⟩

/-- Decode an index in `Fin (2 * n + 2)` to a `Leaf n`. -/
@[expose] public def Leaf.ofFin {n : ℕ} (j : Fin (2 * n + 2)) : Leaf n :=
  if h1 : j.1 < n then .pos ⟨j.1, h1⟩
  else if h2 : j.1 < 2 * n then .neg ⟨j.1 - n, by omega⟩
  else if j.1 = 2 * n then .const false
  else .const true

@[simp] public theorem Leaf.ofFin_toFin {n : ℕ} (l : Leaf n) : Leaf.ofFin l.toFin = l := by
  cases l with
  | const b =>
    cases b
    · have h1 : ¬ 2 * n < n := by omega
      simp [Leaf.toFin, Leaf.ofFin, h1]
    · have h1 : ¬ 2 * n + 1 < n := by omega
      have h2 : ¬ 2 * n + 1 < 2 * n := by omega
      simp [Leaf.toFin, Leaf.ofFin, h1, h2]
  | pos i => simp [Leaf.toFin, Leaf.ofFin, i.2]
  | neg i =>
    have h1 : ¬ n + i.1 < n := by omega
    have h2 : n + i.1 < 2 * n := by omega
    simp [Leaf.toFin, Leaf.ofFin, h1, h2]

@[simp] public theorem Leaf.toFin_ofFin {n : ℕ} (j : Fin (2 * n + 2)) :
    (Leaf.ofFin j).toFin = j := by
  unfold Leaf.ofFin
  split_ifs with h1 h2 h3
  · rfl
  · ext; dsimp [Leaf.toFin]; omega
  · ext; dsimp [Leaf.toFin]; omega
  · ext; dsimp [Leaf.toFin]; omega

/-- The canonical leaf valuation `leafBasis x : BitString (2 * n + 2)` placing `x_i`, `¬x_i`,
`false`, and `true` on the `2 * n + 2` input wires. -/
@[expose] public def leafBasis {n : ℕ} (x : BitString n) : BitString (2 * n + 2) :=
  fun j => (Leaf.ofFin j).eval x

public theorem leafBasis_apply {n : ℕ} (x : BitString n) (j : Fin (2 * n + 2)) :
    leafBasis x j = (Leaf.ofFin j).eval x := rfl

@[simp] public theorem leafBasis_toFin {n : ℕ} (x : BitString n) (l : Leaf n) :
    leafBasis x l.toFin = l.eval x := by
  simp [leafBasis]

/-- Negate every wire in the leaf basis (`x_i ↔ ¬x_i`, `false ↔ true`). -/
@[expose] public def negLeafWire (n : ℕ) (j : Fin (2 * n + 2)) : Fin (2 * n + 2) :=
  (Leaf.ofFin j).negate.toFin

@[simp] public theorem leafBasis_negLeafWire {n : ℕ} (x : BitString n) (j : Fin (2 * n + 2)) :
    leafBasis x (negLeafWire n j) = !leafBasis x j := by
  simp [negLeafWire, leafBasis]

/-! ### 2. Normalized Unbounded-Fan-In AND/OR Circuits -/

/-- Type alias for a single-output unbounded-fan-in circuit over the literal-and-constant leaf
basis of `n` inputs. -/
public abbrev NormCircuit (n : ℕ) := Circuit Unbounded.signature (2 * n + 2) 1

/-- Every internal gate of `C` is an AND or OR gate (negations occur only at input leaves). -/
@[expose] public def IsAndOrCircuit {n : ℕ} (C : NormCircuit n) : Prop :=
  ∀ k : Fin C.size, (C.program.lines k).op ≠ .not

/-- Evaluate a normalized circuit `C` on `x : BitString n`. -/
@[expose] public def NormCircuit.evalOn {n : ℕ} (C : NormCircuit n) (x : BitString n) : Bool :=
  C.eval Unbounded.interpretation (leafBasis x) 0

public theorem NormCircuit.evalOn_eq_trace {n : ℕ} (C : NormCircuit n) (x : BitString n) :
    C.evalOn x = C.program.trace Unbounded.interpretation (leafBasis x) (C.outputs 0) := rfl

/-- `C` computes a promised Boolean function `(D, f)` when `C.evalOn x = f x` for all `x` in
the promise domain `D`. -/
@[expose] public def ComputesOn {n : ℕ} (D : BitString n → Prop) (f : BitString n → Bool)
    (C : NormCircuit n) : Prop :=
  ∀ x, D x → C.evalOn x = f x

/-- Whether an `Unbounded.Op` is an OR gate. -/
@[expose] public def opIsOr : Unbounded.Op → Bool
  | .or _ => true
  | _ => false

@[simp] public theorem opIsOr_or (m : ℕ) : opIsOr (.or m) = true := rfl
@[simp] public theorem opIsOr_and (m : ℕ) : opIsOr (.and m) = false := rfl
@[simp] public theorem opIsOr_not : opIsOr .not = false := rfl

/-- Whether an `Unbounded.Op` is an AND gate. -/
@[expose] public def opIsAnd : Unbounded.Op → Bool
  | .and _ => true
  | _ => false

@[simp] public theorem opIsAnd_and (m : ℕ) : opIsAnd (.and m) = true := rfl
@[simp] public theorem opIsAnd_or (m : ℕ) : opIsAnd (.or m) = false := rfl
@[simp] public theorem opIsAnd_not : opIsAnd .not = false := rfl

/-- An `Unbounded.Op` with `opIsOr op = true` is an OR gate of some arity. -/
public theorem exists_eq_or_of_opIsOr {op : Unbounded.Op} (h : opIsOr op = true) :
    ∃ r, op = .or r := by
  cases op with
  | or r => exact ⟨r, rfl⟩
  | and _ => simp [opIsOr] at h
  | not => simp [opIsOr] at h

/-- An `Unbounded.Op` with `op ≠ .not` and `opIsOr op = false` is an AND gate of some arity. -/
public theorem exists_eq_and_of_opIsOr_eq_false {op : Unbounded.Op}
    (hne : op ≠ .not) (h : opIsOr op = false) :
    ∃ r, op = .and r := by
  cases op with
  | and r => exact ⟨r, rfl⟩
  | or _ => simp [opIsOr] at h
  | not => exact absurd rfl hne

/-- Swap AND and OR gates in `Unbounded.Op`. -/
@[expose] public def dualOp : Unbounded.Op → Unbounded.Op
  | .not => .not
  | .and m => .or m
  | .or m => .and m

/-- Signature homomorphism swapping AND and OR gates. -/
@[expose] public def dualHom : Unbounded.signature.Hom Unbounded.signature :=
  ⟨dualOp, fun op => by cases op <;> rfl⟩

@[simp] public theorem dualHom_apply (op : Unbounded.Op) : dualHom op = dualOp op := rfl

/-- `C` is a `Σ_d`-oriented alternating circuit (`OR` at top layer `d`, `AND` at layer `d - 1`,
etc., with all wires strictly increasing in layer). -/
@[expose] public def IsSigma (d : ℕ) {n : ℕ} (C : NormCircuit n) : Prop :=
  ∃ L : Fin C.size → ℕ,
    (∀ k, 1 ≤ L k ∧ L k ≤ d) ∧
    (∀ k a j, (C.program.lines k).wires a = .gate j → L j < L k) ∧
    (∀ k, if (d - L k) % 2 = 0 then opIsOr (C.program.lines k).op = true
      else opIsAnd (C.program.lines k).op = true)

/-- `C` is a `Π_d`-oriented alternating circuit (`AND` at top layer `d`, `OR` at layer `d - 1`,
etc., with all wires strictly increasing in layer). -/
@[expose] public def IsPi (d : ℕ) {n : ℕ} (C : NormCircuit n) : Prop :=
  ∃ L : Fin C.size → ℕ,
    (∀ k, 1 ≤ L k ∧ L k ≤ d) ∧
    (∀ k a j, (C.program.lines k).wires a = .gate j → L j < L k) ∧
    (∀ k, if (d - L k) % 2 = 0 then opIsAnd (C.program.lines k).op = true
      else opIsOr (C.program.lines k).op = true)

private theorem depths_le_of_layer' {n g : ℕ} {p : Program Unbounded.signature n g}
    {L : Fin g → ℕ} (hpos : ∀ k, 1 ≤ L k)
    (hstep : ∀ k a j, (p.lines k).wires a = .gate j → L j < L k) :
    ∀ k : Fin g, p.depths k ≤ L k := by
  intro k
  have hmain : ∀ m, ∀ k : Fin g, (k : ℕ) = m → p.depths k ≤ L k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      rw [p.depths_eq_depth_lines, ← Line.depthWith_one, Line.depthWith_eq_sup]
      simp only [Pi.one_apply]
      have hle : ∀ a, p.wireDepths ((p.lines k).wires a) ≤ L k - 1 := by
        intro a
        cases hw : (p.lines k).wires a with
        | input i => simp
        | gate j =>
          have hlt := p.lt_of_lines_wires_eq_gate k a j hw
          have hj := ih j.1 (hk ▸ hlt) j rfl
          have hL := hstep k a j hw
          simp only [Program.wireDepths_gateWire]
          omega
      have hkpos := hpos k
      exact (Nat.add_le_add_right (Finset.sup_le fun a _ => hle a) 1).trans (by omega)
  exact hmain k.1 k rfl

/-- Every `Σ_d`-layered circuit is an AND/OR circuit. -/
public theorem IsSigma.isAndOr {d n : ℕ} {C : NormCircuit n} (h : IsSigma d C) :
    IsAndOrCircuit C := by
  obtain ⟨L, _, _, hty⟩ := h
  intro k
  have hk := hty k
  cases hop : (C.program.lines k).op <;> simp [hop, opIsOr, opIsAnd] at hk ⊢

/-- Every `Π_d`-layered circuit is an AND/OR circuit. -/
public theorem IsPi.isAndOr {d n : ℕ} {C : NormCircuit n} (h : IsPi d C) :
    IsAndOrCircuit C := by
  obtain ⟨L, _, _, hty⟩ := h
  intro k
  have hk := hty k
  cases hop : (C.program.lines k).op <;> simp [hop, opIsOr, opIsAnd] at hk ⊢

/-- Every `Σ_d`-layered circuit has `C.depth ≤ d`. -/
public theorem IsSigma.depth_le {d n : ℕ} {C : NormCircuit n} (h : IsSigma d C) :
    C.depth ≤ d := by
  obtain ⟨L, hrange, hstep, _⟩ := h
  have hd : ∀ k, C.program.depths k ≤ d := fun k =>
    (depths_le_of_layer' (fun j => (hrange j).1) hstep k).trans (hrange k).2
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro o
  cases hw : C.outputs o with
  | input i => simp [Program.wireDepthsWith_input]
  | gate k =>
    simpa [Program.wireDepthsWith_gateWire, Program.depthsWith_one] using hd k

/-- Every `Π_d`-layered circuit has `C.depth ≤ d`. -/
public theorem IsPi.depth_le {d n : ℕ} {C : NormCircuit n} (h : IsPi d C) :
    C.depth ≤ d := by
  obtain ⟨L, hrange, hstep, _⟩ := h
  have hd : ∀ k, C.program.depths k ≤ d := fun k =>
    (depths_le_of_layer' (fun j => (hrange j).1) hstep k).trans (hrange k).2
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro o
  cases hw : C.outputs o with
  | input i => simp [Program.wireDepthsWith_input]
  | gate k =>
    simpa [Program.wireDepthsWith_gateWire, Program.depthsWith_one] using hd k

/-- Minimum non-input gate count of an AND/OR circuit of depth at most `d` computing `(D, f)`. -/
public noncomputable def circuitSize (d : ℕ) {n : ℕ}
    (D : BitString n → Prop) (f : BitString n → Bool) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ C : NormCircuit n,
    IsAndOrCircuit C ∧ C.depth ≤ d ∧ ComputesOn D f C ∧ (C.size : ℕ∞) = s}

/-- Minimum non-input gate count of a `Σ_d` (`OR ∘ AND ∘ ...`) circuit computing `(D, f)`. -/
public noncomputable def sigmaSize (d : ℕ) {n : ℕ}
    (D : BitString n → Prop) (f : BitString n → Bool) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ C : NormCircuit n,
    IsSigma d C ∧ ComputesOn D f C ∧ (C.size : ℕ∞) = s}

/-- Minimum non-input gate count of a `Π_d` (`AND ∘ OR ∘ ...`) circuit computing `(D, f)`. -/
public noncomputable def piSize (d : ℕ) {n : ℕ}
    (D : BitString n → Prop) (f : BitString n → Bool) : ℕ∞ :=
  sInf {s : ℕ∞ | ∃ C : NormCircuit n,
    IsPi d C ∧ ComputesOn D f C ∧ (C.size : ℕ∞) = s}

/-- Minimum `Σ_3` (`OR ∘ AND ∘ OR`) circuit size. -/
public noncomputable abbrev sigma3Size {n : ℕ}
    (D : BitString n → Prop) (f : BitString n → Bool) : ℕ∞ :=
  sigmaSize 3 D f

/-- Minimum `Π_3` (`AND ∘ OR ∘ AND`) circuit size. -/
public noncomputable abbrev pi3Size {n : ℕ}
    (D : BitString n → Prop) (f : BitString n → Bool) : ℕ∞ :=
  piSize 3 D f

/-- Total-domain circuit size (`D = fun _ => True`). -/
public noncomputable abbrev totalCircuitSize (d : ℕ) {n : ℕ} (f : BitString n → Bool) : ℕ∞ :=
  circuitSize d (fun _ => True) f

/-- Total-domain `Σ_3` circuit size. -/
public noncomputable abbrev totalSigma3Size {n : ℕ} (f : BitString n → Bool) : ℕ∞ :=
  sigma3Size (fun _ => True) f

/-- Total-domain `Π_3` circuit size. -/
public noncomputable abbrev totalPi3Size {n : ℕ} (f : BitString n → Bool) : ℕ∞ :=
  pi3Size (fun _ => True) f

public theorem le_circuitSize_iff {d n : ℕ} {D : BitString n → Prop} {f : BitString n → Bool}
    {B : ℕ∞} :
    B ≤ circuitSize d D f ↔
      ∀ C : NormCircuit n, IsAndOrCircuit C → C.depth ≤ d → ComputesOn D f C → B ≤ C.size := by
  simp only [circuitSize, le_sInf_iff, Set.mem_ofPred_eq]
  exact ⟨fun h C hAO hd hcomp => h C.size ⟨C, hAO, hd, hcomp, rfl⟩,
    fun h s ⟨C, hAO, hd, hcomp, hs⟩ => hs ▸ h C hAO hd hcomp⟩

public theorem circuitSize_le_of_circuit {d n : ℕ} {D : BitString n → Prop}
    {f : BitString n → Bool} (C : NormCircuit n) (hAO : IsAndOrCircuit C)
    (hd : C.depth ≤ d) (hcomp : ComputesOn D f C) :
    circuitSize d D f ≤ C.size :=
  sInf_le ⟨C, hAO, hd, hcomp, rfl⟩

public theorem sigmaSize_le_of_circuit {d n : ℕ} {D : BitString n → Prop}
    {f : BitString n → Bool} (C : NormCircuit n) (hS : IsSigma d C)
    (hcomp : ComputesOn D f C) :
    sigmaSize d D f ≤ C.size :=
  sInf_le ⟨C, hS, hcomp, rfl⟩

public theorem piSize_le_of_circuit {d n : ℕ} {D : BitString n → Prop}
    {f : BitString n → Bool} (C : NormCircuit n) (hP : IsPi d C)
    (hcomp : ComputesOn D f C) :
    piSize d D f ≤ C.size :=
  sInf_le ⟨C, hP, hcomp, rfl⟩

public theorem le_sigmaSize_iff {d n : ℕ} {D : BitString n → Prop} {f : BitString n → Bool}
    {B : ℕ∞} :
    B ≤ sigmaSize d D f ↔
      ∀ C : NormCircuit n, IsSigma d C → ComputesOn D f C → B ≤ C.size := by
  simp only [sigmaSize, le_sInf_iff, Set.mem_ofPred_eq]
  exact ⟨fun h C hS hcomp => h C.size ⟨C, hS, hcomp, rfl⟩,
    fun h s ⟨C, hS, hcomp, hs⟩ => hs ▸ h C hS hcomp⟩

public theorem le_piSize_iff {d n : ℕ} {D : BitString n → Prop} {f : BitString n → Bool}
    {B : ℕ∞} :
    B ≤ piSize d D f ↔
      ∀ C : NormCircuit n, IsPi d C → ComputesOn D f C → B ≤ C.size := by
  simp only [piSize, le_sInf_iff, Set.mem_ofPred_eq]
  exact ⟨fun h C hP hcomp => h C.size ⟨C, hP, hcomp, rfl⟩,
    fun h s ⟨C, hP, hcomp, hs⟩ => hs ▸ h C hP hcomp⟩

/-- Real-valued lower bound characterization for `circuitSize`:
`ENNReal.ofReal r ≤ (circuitSize d D f).toENNReal` iff every valid depth-`≤ d` circuit has
`(C.size : ℝ) ≥ r`. -/
public theorem ofReal_le_circuitSize_iff {d n : ℕ} {D : BitString n → Prop}
    {f : BitString n → Bool} {r : ℝ} :
    ENNReal.ofReal r ≤ (circuitSize d D f).toENNReal ↔
      ∀ C : NormCircuit n, IsAndOrCircuit C → C.depth ≤ d → ComputesOn D f C →
        r ≤ (C.size : ℝ) := by
  constructor
  · intro h C hAO hd hcomp
    have hle : (circuitSize d D f).toENNReal ≤ (C.size : ℝ≥0∞) := by
      have h1 := circuitSize_le_of_circuit C hAO hd hcomp
      simpa using ENat.toENNReal_mono h1
    have h2 : ENNReal.ofReal r ≤ ENNReal.ofReal (C.size : ℝ) := by
      simpa [ENNReal.ofReal_natCast] using h.trans hle
    by_cases hr : r ≤ 0
    · exact hr.trans (Nat.cast_nonneg _)
    · push Not at hr
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 h2
  · intro h
    by_cases hr : r ≤ 0
    · rw [ENNReal.ofReal_eq_zero.2 hr]; exact bot_le
    · push Not at hr
      have hceil : (Nat.ceil r : ℕ∞) ≤ circuitSize d D f := by
        rw [le_circuitSize_iff]
        intro C hAO hd hcomp
        exact_mod_cast Nat.ceil_le.2 (h C hAO hd hcomp)
      have h1 : ENNReal.ofReal r ≤ ((Nat.ceil r : ℕ∞).toENNReal) := by
        simp only [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil r)
      exact h1.trans (ENat.toENNReal_mono hceil)

/-! ### 3. Input Mapping, Depth-Zero Projections, and Monotonicity -/

public theorem program_lines_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (k : Fin g) :
    (p.mapInputs f).lines k = (p.lines k).mapInputs f := by
  induction p with
  | empty => exact k.elim0
  | gate p line ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [Program.mapInputs_gate, Program.lines_gate_last, Program.lines_gate_last]
      refine Line.ext rfl (funext fun a => ?_)
      change Wire.Renaming.castSucc (Wire.mapInputs f (line.wires a)) =
        Wire.mapInputs f (Wire.Renaming.castSucc (line.wires a))
      rw [Wire.Renaming.castSucc_apply, Wire.Renaming.castSucc_apply]
      cases line.wires a <;> rfl
    | cast k =>
      rw [Program.mapInputs_gate, Program.lines_gate_castSucc, Program.lines_gate_castSucc, ih]
      refine Line.ext rfl (funext fun a => ?_)
      change Wire.Renaming.castSucc (Wire.mapInputs f ((p.lines k).wires a)) =
        Wire.mapInputs f (Wire.Renaming.castSucc ((p.lines k).wires a))
      rw [Wire.Renaming.castSucc_apply, Wire.Renaming.castSucc_apply]
      cases (p.lines k).wires a <;> rfl

public theorem program_depths_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) : (p.mapInputs f).depths = p.depths := by
  funext k
  have hmain : ∀ m, ∀ k : Fin g, (k : ℕ) = m → (p.mapInputs f).depths k = p.depths k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      rw [(p.mapInputs f).depths_eq_depth_lines, p.depths_eq_depth_lines,
        program_lines_mapInputs, ← Line.depthWith_one, ← Line.depthWith_one,
        Line.depthWith_eq_sup, Line.depthWith_eq_sup]
      congr 1
      refine Finset.sup_congr rfl fun a _ => ?_
      simp only [Line.mapInputs_wires, Function.comp_apply]
      cases hw : (p.lines k).wires a with
      | input i => simp [Wire.mapInputs]
      | gate j =>
        simp only [Wire.mapInputs, Program.wireDepths_gateWire]
        exact ih j.1 (hk ▸ p.lt_of_lines_wires_eq_gate k a j hw) j rfl
  exact hmain k.1 k rfl

private theorem circuit_depth_mapInputs {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (C : Circuit σ n m) : (C.mapInputs f).depth = C.depth := by
  change Fin.foldl m (fun depth k =>
      max depth ((C.mapInputs f).program.wireDepths ((C.mapInputs f).outputs k))) 0 =
    Fin.foldl m (fun depth k => max depth (C.program.wireDepths (C.outputs k))) 0
  have hfun : (fun depth k => max depth ((C.mapInputs f).program.wireDepths
      ((C.mapInputs f).outputs k))) =
      (fun depth k => max depth (C.program.wireDepths (C.outputs k))) := by
    funext depth o
    congr 1
    simp only [Circuit.mapInputs_outputs, Circuit.mapInputs_program, Function.comp_apply]
    cases C.outputs o with
    | input i => simp [Wire.mapInputs]
    | gate k => simp [Wire.mapInputs, program_depths_mapInputs]
  exact congrArg (fun g => Fin.foldl m g 0) hfun

/-- A depth-zero projection map from `n` source bits to `m` target bits:
each target bit is a constant, a source bit, or a negated source bit. -/
public abbrev ProjMap (n m : ℕ) := Fin m → Leaf n

/-- Evaluate a projection map on a source bit string. -/
@[expose] public def ProjMap.eval {n m : ℕ} (R : ProjMap n m) (x : BitString n) : BitString m :=
  fun j => (R j).eval x

public theorem ProjMap.eval_apply {n m : ℕ} (R : ProjMap n m) (x : BitString n) (j : Fin m) :
    R.eval x j = (R j).eval x := rfl

/-- Lift a projection map `R : ProjMap n m` to the literal-and-constant leaf basis. -/
@[expose] public def ProjMap.toLeafWire {n m : ℕ} (R : ProjMap n m) :
    Fin (2 * m + 2) → Fin (2 * n + 2) := fun j =>
  match Leaf.ofFin j with
  | .const b => (Leaf.const b).toFin
  | .pos i => (R i).toFin
  | .neg i => (R i).negate.toFin

@[simp] public theorem ProjMap.leafBasis_comp_toLeafWire {n m : ℕ} (R : ProjMap n m)
    (x : BitString n) :
    leafBasis x ∘ R.toLeafWire = leafBasis (R.eval x) := by
  funext j
  simp only [Function.comp_apply, ProjMap.toLeafWire, leafBasis]
  cases hl : Leaf.ofFin j with
  | const b => simp [Leaf.eval]
  | pos i => simp only [Leaf.ofFin_toFin]; rfl
  | neg i => simp only [Leaf.ofFin_toFin, Leaf.eval_negate]; rfl

/-- `F ≤_proj G`: there is a depth-zero projection mapping `D₁` into `D₂`
and preserving function values on `D₁`. -/
@[expose] public def ProjReducible {n m : ℕ} (D₁ : BitString n → Prop) (f₁ : BitString n → Bool)
    (D₂ : BitString m → Prop) (f₂ : BitString m → Bool) : Prop :=
  ∃ R : ProjMap n m, (∀ x, D₁ x → D₂ (R.eval x)) ∧ (∀ x, D₁ x → f₁ x = f₂ (R.eval x))

/-- Reflexivity of depth-zero projection reducibility. -/
public theorem ProjReducible.refl {n : ℕ} (D : BitString n → Prop) (f : BitString n → Bool) :
    ProjReducible D f D f :=
  ⟨fun i => .pos i, fun _ hx => hx, fun _ _ => rfl⟩

/-- Compose two depth-zero projection maps. -/
@[expose] public def ProjMap.comp {n m r : ℕ} (R₂ : ProjMap m r) (R₁ : ProjMap n m) :
    ProjMap n r := fun k =>
  match R₂ k with
  | .const b => .const b
  | .pos j => R₁ j
  | .neg j => (R₁ j).negate

@[simp] public theorem ProjMap.eval_comp {n m r : ℕ} (R₂ : ProjMap m r) (R₁ : ProjMap n m)
    (x : BitString n) :
    (R₂.comp R₁).eval x = R₂.eval (R₁.eval x) := by
  funext k
  simp only [ProjMap.eval, ProjMap.comp]
  cases R₂ k with
  | const b => rfl
  | pos j => rfl
  | neg j => exact Leaf.eval_negate x (R₁ j)

/-- Transitivity of depth-zero projection reducibility. -/
public theorem ProjReducible.trans {n m r : ℕ}
    {D₁ : BitString n → Prop} {f₁ : BitString n → Bool}
    {D₂ : BitString m → Prop} {f₂ : BitString m → Bool}
    {D₃ : BitString r → Prop} {f₃ : BitString r → Bool}
    (h₁ : ProjReducible D₁ f₁ D₂ f₂) (h₂ : ProjReducible D₂ f₂ D₃ f₃) :
    ProjReducible D₁ f₁ D₃ f₃ := by
  obtain ⟨R₁, hD₁, hf₁⟩ := h₁
  obtain ⟨R₂, hD₂, hf₂⟩ := h₂
  refine ⟨R₂.comp R₁, fun x hx => ?_, fun x hx => ?_⟩
  · rw [ProjMap.eval_comp]; exact hD₂ _ (hD₁ x hx)
  · rw [ProjMap.eval_comp, hf₁ x hx]; exact hf₂ _ (hD₁ x hx)

/-- **Lemma**: If `F ≤_proj G`, then `size_d(F) ≤ size_d(G)`
for every depth `d`. -/
public theorem projection_monotonicity {n m : ℕ} (d : ℕ)
    {D₁ : BitString n → Prop} {f₁ : BitString n → Bool}
    {D₂ : BitString m → Prop} {f₂ : BitString m → Bool}
    (h : ProjReducible D₁ f₁ D₂ f₂) :
    circuitSize d D₁ f₁ ≤ circuitSize d D₂ f₂ := by
  obtain ⟨R, hD, hf⟩ := h
  rw [le_circuitSize_iff]
  intro C hAO hd hcomp
  let C' : NormCircuit n := C.mapInputs R.toLeafWire
  have hAO' : IsAndOrCircuit C' := by
    intro k
    simpa [C', program_lines_mapInputs] using hAO k
  have hd' : C'.depth ≤ d := by
    simpa [C', circuit_depth_mapInputs] using hd
  have hcomp' : ComputesOn D₁ f₁ C' := by
    intro x hx
    simp only [C', NormCircuit.evalOn, Circuit.eval_mapInputs,
      ProjMap.leafBasis_comp_toLeafWire, hf x hx]
    exact hcomp (R.eval x) (hD x hx)
  exact circuitSize_le_of_circuit C' hAO' hd' hcomp'

/-- Depth-zero projections preserve `Σ_d` circuit size. -/
public theorem projection_monotonicity_sigma {n m : ℕ} (d : ℕ)
    {D₁ : BitString n → Prop} {f₁ : BitString n → Bool}
    {D₂ : BitString m → Prop} {f₂ : BitString m → Bool}
    (h : ProjReducible D₁ f₁ D₂ f₂) :
    sigmaSize d D₁ f₁ ≤ sigmaSize d D₂ f₂ := by
  obtain ⟨R, hD, hf⟩ := h
  rw [le_sigmaSize_iff]
  intro C hS hcomp
  let C' : NormCircuit n := C.mapInputs R.toLeafWire
  have hS' : IsSigma d C' := by
    obtain ⟨L, hrange, hstep, hty⟩ := hS
    refine ⟨L, hrange, fun k a j hw => ?_, fun k => ?_⟩
    · revert a hw
      change ∀ a, ((C.program.mapInputs R.toLeafWire).lines k).wires a = .gate j → L j < L k
      rw [program_lines_mapInputs]
      intro a hw
      simp only [Line.mapInputs_wires, Function.comp_apply] at hw
      cases hw₀ : (C.program.lines k).wires a with
      | input i => rw [hw₀] at hw; cases hw
      | gate j' =>
        rw [hw₀] at hw
        simp only [Wire.mapInputs, Wire.gate.injEq] at hw
        exact hw ▸ hstep k a j' hw₀
    · simpa [C', Circuit.mapInputs_program, program_lines_mapInputs] using hty k
  have hcomp' : ComputesOn D₁ f₁ C' := by
    intro x hx
    simp only [C', NormCircuit.evalOn, Circuit.eval_mapInputs,
      ProjMap.leafBasis_comp_toLeafWire, hf x hx]
    exact hcomp (R.eval x) (hD x hx)
  exact sigmaSize_le_of_circuit C' hS' hcomp'

/-- Depth-zero projections preserve `Π_d` circuit size. -/
public theorem projection_monotonicity_pi {n m : ℕ} (d : ℕ)
    {D₁ : BitString n → Prop} {f₁ : BitString n → Bool}
    {D₂ : BitString m → Prop} {f₂ : BitString m → Bool}
    (h : ProjReducible D₁ f₁ D₂ f₂) :
    piSize d D₁ f₁ ≤ piSize d D₂ f₂ := by
  obtain ⟨R, hD, hf⟩ := h
  rw [le_piSize_iff]
  intro C hP hcomp
  let C' : NormCircuit n := C.mapInputs R.toLeafWire
  have hP' : IsPi d C' := by
    obtain ⟨L, hrange, hstep, hty⟩ := hP
    refine ⟨L, hrange, fun k a j hw => ?_, fun k => ?_⟩
    · revert a hw
      change ∀ a, ((C.program.mapInputs R.toLeafWire).lines k).wires a = .gate j → L j < L k
      rw [program_lines_mapInputs]
      intro a hw
      simp only [Line.mapInputs_wires, Function.comp_apply] at hw
      cases hw₀ : (C.program.lines k).wires a with
      | input i => rw [hw₀] at hw; cases hw
      | gate j' =>
        rw [hw₀] at hw
        simp only [Wire.mapInputs, Wire.gate.injEq] at hw
        exact hw ▸ hstep k a j' hw₀
    · simpa [C', Circuit.mapInputs_program, program_lines_mapInputs] using hty k
  have hcomp' : ComputesOn D₁ f₁ C' := by
    intro x hx
    simp only [C', NormCircuit.evalOn, Circuit.eval_mapInputs,
      ProjMap.leafBasis_comp_toLeafWire, hf x hx]
    exact hcomp (R.eval x) (hD x hx)
  exact piSize_le_of_circuit C' hP' hcomp'

/-! ### 4. De Morgan Dualization (`size_d(¬f) = size_d(f)`) -/

/-- De Morgan dual of a normalized circuit: swaps AND/OR gates and negates all input leaves. -/
@[expose] public def NormCircuit.dual {n : ℕ} (C : NormCircuit n) : NormCircuit n :=
  (C.mapOp dualHom).mapInputs (negLeafWire n)

public theorem program_lines_mapOp {σ τ : Signature} {n g : ℕ} (φ : σ.Hom τ)
    (p : Program σ n g) (k : Fin g) :
    (p.mapOp φ).lines k = (p.lines k).mapOp φ := by
  induction p with
  | empty => exact k.elim0
  | gate p line ih =>
    induction k using Fin.lastCases with
    | last =>
      rw [Program.mapOp_gate, Program.lines_gate_last, Program.lines_gate_last]
      exact Line.ext rfl (funext fun _ => rfl)
    | cast k =>
      rw [Program.mapOp_gate, Program.lines_gate_castSucc, Program.lines_gate_castSucc, ih]
      exact Line.ext rfl (funext fun _ => rfl)

public theorem eval_dual {n : ℕ} (C : NormCircuit n) (hAO : IsAndOrCircuit C)
    (x : BitString n) :
    C.dual.evalOn x = !C.evalOn x := by
  have htrace : ∀ w : Wire (2 * n + 2) C.size,
      (C.program.mapOp dualHom).trace Unbounded.interpretation
        (leafBasis x ∘ negLeafWire n) w =
      !(C.program.trace Unbounded.interpretation (leafBasis x) w) := by
    intro w
    refine C.program.wire_induction
      (P := fun w => (C.program.mapOp dualHom).trace Unbounded.interpretation
        (leafBasis x ∘ negLeafWire n) w =
        !(C.program.trace Unbounded.interpretation (leafBasis x) w))
      (fun i => ?_) (fun k ih => ?_) w
    · simp [Program.trace, Function.comp_apply]
    · rw [Program.trace_gate, Program.trace_gate, program_lines_mapOp]
      by_cases hOr : opIsOr (C.program.lines k).op = true
      · obtain ⟨m, hop⟩ := exists_eq_or_of_opIsOr hOr
        have hdual_op : ((C.program.lines k).mapOp dualHom).op = .and m := by
          rw [Line.mapOp_op, hop]; rfl
        rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_and hdual_op,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Unbounded.interpretation_of_op_eq_or hop]
        push Not
        constructor
        · intro hall a
          have ha := hall (Fin.cast (dualHom.arity_eq _).symm a)
          dsimp only [Line.mapOp] at ha
          rw [Fin.cast_cast, Fin.cast_refl, id_eq, ih a] at ha
          cases h2 : C.program.trace Unbounded.interpretation (leafBasis x)
              ((C.program.lines k).wires a) <;> simp_all
        · intro hall a
          dsimp only [Line.mapOp]
          rw [ih]
          have h1 := hall (Fin.cast (dualHom.arity_eq _) a)
          cases h2 : C.program.trace Unbounded.interpretation (leafBasis x)
              ((C.program.lines k).wires (Fin.cast (dualHom.arity_eq _) a)) <;> simp_all
      · obtain ⟨m, hop⟩ := exists_eq_and_of_opIsOr_eq_false (hAO k) (Bool.eq_false_iff.2 hOr)
        have hdual_op : ((C.program.lines k).mapOp dualHom).op = .or m := by
          rw [Line.mapOp_op, hop]; rfl
        rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hdual_op,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Unbounded.interpretation_of_op_eq_and hop]
        push Not
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨Fin.cast (dualHom.arity_eq _) a, ?_⟩
          have h1 := ih (Fin.cast (dualHom.arity_eq _) a)
          dsimp only [Line.mapOp] at ha
          rw [h1] at ha
          cases h2 : C.program.trace Unbounded.interpretation (leafBasis x)
              ((C.program.lines k).wires (Fin.cast (dualHom.arity_eq _) a)) <;> simp_all
        · rintro ⟨a, ha⟩
          refine ⟨Fin.cast (dualHom.arity_eq _).symm a, ?_⟩
          dsimp only [Line.mapOp]
          rw [Fin.cast_cast, Fin.cast_refl, id_eq, ih a]
          cases h2 : C.program.trace Unbounded.interpretation (leafBasis x)
              ((C.program.lines k).wires a) <;> simp_all
  rw [NormCircuit.evalOn, NormCircuit.dual, Circuit.eval_mapInputs]
  exact htrace (C.outputs 0)

public theorem NormCircuit.dual_isAndOr {n : ℕ} {C : NormCircuit n} (h : IsAndOrCircuit C) :
    IsAndOrCircuit C.dual := by
  intro (k : Fin C.size)
  change (((C.program.mapOp dualHom).mapInputs (negLeafWire n)).lines k).op ≠ .not
  rw [program_lines_mapInputs, Line.mapInputs_op, program_lines_mapOp, Line.mapOp_op]
  have hk := h k
  cases hop : (C.program.lines k).op with
  | not => exact absurd hop hk
  | and m => exact fun h => by cases h
  | or m => exact fun h => by cases h

public theorem NormCircuit.dual_size {n : ℕ} (C : NormCircuit n) : C.dual.size = C.size := rfl

public theorem NormCircuit.dual_depth {n : ℕ} (C : NormCircuit n) : C.dual.depth = C.depth := by
  simp [NormCircuit.dual, circuit_depth_mapInputs, Circuit.depth_mapOp]

/-- Exact De Morgan dualization: `size_d(¬f) = size_d(f)`. -/
public theorem circuitSize_not (d : ℕ) {n : ℕ} (D : BitString n → Prop) (f : BitString n → Bool) :
    circuitSize d D (fun x => !f x) = circuitSize d D f := by
  have hle : ∀ g : BitString n → Bool, circuitSize d D (fun x => !g x) ≤ circuitSize d D g := by
    intro g
    rw [le_circuitSize_iff]
    intro C hAO hd hcomp
    refine (circuitSize_le_of_circuit C.dual (C.dual_isAndOr hAO)
      (C.dual_depth ▸ hd) fun x hx => ?_).trans_eq (by simp [NormCircuit.dual_size])
    rw [eval_dual C hAO x, hcomp x hx]
  refine le_antisymm (hle f) ?_
  have h2 := hle (fun x => !f x)
  simpa using h2

/-! ### 5. Pruning, Flattening, and `size_3(g) = min (size_{Σ_3}(g)) (size_{Π_3}(g))` -/

/-- Prune a circuit to keep only gates of depth at most `d`. -/
public theorem exists_pruned_depth_le {n d : ℕ} (C : NormCircuit n) (hAO : IsAndOrCircuit C)
    (hd : C.depth ≤ d) :
    ∃ C' : NormCircuit n, IsAndOrCircuit C' ∧ (∀ k, C'.program.depths k ≤ d) ∧
      C'.size ≤ C.size ∧ ∀ x, C'.evalOn x = C.evalOn x := by
  classical
  let keep : Finset (Fin C.size) := Finset.univ.filter fun k => C.program.depths k ≤ d
  let m := keep.card
  let e : Fin m ≃o keep := keep.orderIsoOfFin rfl
  let emb : Fin m → Fin C.size := fun i => (e i).1
  have hemb_mono : StrictMono emb := fun i j hij => e.strictMono hij
  have hemb_le : ∀ i, C.program.depths (emb i) ≤ d := fun i =>
    (Finset.mem_filter.1 (e i).2).2
  have build : ∀ r (hr : r ≤ m),
      ∃ p : Program Unbounded.signature (2 * n + 2) r,
        (∀ i : Fin r, (p.lines i).op = (C.program.lines (emb ⟨i.1, by omega⟩)).op) ∧
        (∀ i : Fin r, p.depths i ≤ C.program.depths (emb ⟨i.1, by omega⟩)) ∧
        (∀ x (i : Fin r), p.trace Unbounded.interpretation x (.gate i) =
          C.program.trace Unbounded.interpretation x (.gate (emb ⟨i.1, by omega⟩))) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨.empty, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
    | succ r ih =>
      intro hr
      obtain ⟨p, hop, hdep, htr⟩ := ih (by omega)
      let k₀ : Fin C.size := emb ⟨r, hr⟩
      let l₀ := C.program.lines k₀
      let hmap : Fin (Unbounded.signature.Arity l₀.op) → Wire (2 * n + 2) r := fun a =>
        match hw : l₀.wires a with
        | .input u => .input u
        | .gate j =>
          have hj_lt : j < k₀ := C.program.lt_of_lines_wires_eq_gate k₀ a j hw
          have hj_dep : C.program.depths j ≤ d := by
            have := C.program.wireDepths_lines_lt k₀ a
            rw [hw, Program.wireDepths_gateWire] at this
            have hk₀ : C.program.depths k₀ ≤ d := hemb_le ⟨r, hr⟩
            omega
          let i := e.symm ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj_dep⟩⟩
          have hi_lt : i.1 < r := by
            by_contra hge
            push Not at hge
            have hle : (⟨r, hr⟩ : Fin m) ≤ i := hge
            have h1 : k₀ ≤ emb i := hemb_mono.monotone hle
            have h2 : emb i = j := by simp [emb, i]
            rw [h2] at h1
            exact not_lt_of_ge h1 hj_lt
          .gate ⟨i.1, hi_lt⟩
      let line : Line Unbounded.signature (2 * n + 2) r := ⟨l₀.op, hmap⟩
      have hmap_tr : ∀ x a, p.trace Unbounded.interpretation x (hmap a) =
          C.program.trace Unbounded.interpretation x (l₀.wires a) := by
        intro x a
        dsimp only [hmap]
        split
        · rename_i u hu; rw [hu]; rfl
        · rename_i j hj
          rw [htr x]
          simp only [emb, Fin.eta, OrderIso.apply_symm_apply]
          exact congrArg (C.program.trace Unbounded.interpretation x) hj.symm
      have hmap_dep : ∀ a, p.wireDepths (hmap a) ≤ C.program.wireDepths (l₀.wires a) := by
        intro a
        dsimp only [hmap]
        split
        · rename_i u hu; rw [hu]; simp
        · rename_i j hj
          rw [Program.wireDepths_gateWire]
          refine (hdep _).trans_eq ?_
          simp only [emb, Fin.eta, OrderIso.apply_symm_apply]
          rw [hj, Program.wireDepths_gateWire]
      refine ⟨p.gate line, fun i => ?_, fun i => ?_, fun x i => ?_⟩
      · induction i using Fin.lastCases with
        | last => simp [line, l₀, k₀]
        | cast i => simpa using hop i
      · induction i using Fin.lastCases with
        | last =>
          rw [Program.depths_gate_last, C.program.depths_eq_depth_lines]
          rw [← Line.depthWith_one, ← Line.depthWith_one, Line.depthWith_eq_sup,
            Line.depthWith_eq_sup]
          exact Nat.add_le_add_right (Finset.sup_mono_fun fun a _ => hmap_dep a) 1
        | cast i =>
          simpa using hdep i
      · induction i using Fin.lastCases with
        | last =>
          rw [Program.trace_gate_last, C.program.trace_gate]
          simp only [line, l₀, k₀]
          congr 1
          funext a
          exact hmap_tr x a
        | cast i =>
          simpa [Program.trace_gate_castSucc] using htr x i
  obtain ⟨p, hop, hdep, htr⟩ := build m le_rfl
  let outWire : Wire (2 * n + 2) m :=
    match hw : C.outputs 0 with
    | .input u => .input u
    | .gate k =>
      have hk_dep : C.program.depths k ≤ d := by
        have h0 : C.program.wireDepths (C.outputs 0) ≤ C.depth := C.outputDepths_le_depth 0
        rw [hw, Program.wireDepths_gateWire] at h0
        exact h0.trans hd
      .gate (e.symm ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk_dep⟩⟩)
  let C' : NormCircuit n := ⟨p, fun _ => outWire⟩
  refine ⟨C', fun i => by rw [hop i]; exact hAO _, fun i => (hdep i).trans (hemb_le i),
    by simpa [C', m] using Finset.card_le_univ keep, fun x => ?_⟩
  rw [NormCircuit.evalOn_eq_trace, NormCircuit.evalOn_eq_trace]
  dsimp only [C', outWire]
  split
  · rename_i u hu; rw [hu]; rfl
  · rename_i k hk
    rw [htr]
    simp only [emb, Fin.eta, OrderIso.apply_symm_apply]
    exact congrArg (C.program.trace Unbounded.interpretation (leafBasis x)) hk.symm

/-- Flatten consecutive gates of the same connective by collecting all boundary wires
(inputs and opposite-polarity gates) feeding into gate `k`. -/
private def collectFlat {n g : ℕ} (p : Program Unbounded.signature (2 * n + 2) g) :
    (m : ℕ) → (k : Fin g) → k.1 < m → List (Wire (2 * n + 2) g)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk =>
    (List.finRange (Unbounded.signature.Arity (p.lines k).op)).flatMap fun a =>
      match hw : (p.lines k).wires a with
      | .input u => [.input u]
      | .gate j =>
        if opIsOr (p.lines j).op = opIsOr (p.lines k).op then
          collectFlat p m j
            (lt_of_lt_of_le (p.lt_of_lines_wires_eq_gate k a j hw) (Nat.lt_succ_iff.1 hk))
        else
          [.gate j]

private theorem collectFlat_props {n g : ℕ} (p : Program Unbounded.signature (2 * n + 2) g) :
    ∀ m (k : Fin g) (hk : k.1 < m) (w : Wire (2 * n + 2) g),
      w ∈ collectFlat p m k hk →
        match w with
        | .input _ => True
        | .gate j => j < k ∧ p.depths j < p.depths k ∧
            opIsOr (p.lines j).op ≠ opIsOr (p.lines k).op := by
  intro m
  induction m with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    intro k hk w hw
    simp only [collectFlat, List.mem_flatMap] at hw
    obtain ⟨a, _, hw'⟩ := hw
    split at hw'
    · simp only [List.mem_singleton] at hw'
      subst hw'; trivial
    · rename_i j hwa
      have hjk := p.lt_of_lines_wires_eq_gate k a j hwa
      have hdj : p.depths j < p.depths k := by
        have := p.wireDepths_lines_lt k a
        rwa [hwa, Program.wireDepths_gateWire] at this
      by_cases hsame : opIsOr (p.lines j).op = opIsOr (p.lines k).op
      · simp only [hsame, ↓reduceIte] at hw'
        have hrec := ih j (lt_of_lt_of_le hjk (Nat.lt_succ_iff.1 hk)) w hw'
        cases w with
        | input _ => trivial
        | gate j' => exact ⟨hrec.1.trans hjk, hrec.2.1.trans hdj, hsame ▸ hrec.2.2⟩
      · simp only [hsame, ↓reduceIte, List.mem_singleton] at hw'
        subst hw'
        exact ⟨hjk, hdj, hsame⟩

private theorem collectFlat_eval {n g : ℕ} (p : Program Unbounded.signature (2 * n + 2) g)
    (hAO : ∀ k, (p.lines k).op ≠ .not) (x : BitString (2 * n + 2)) :
    ∀ m (k : Fin g) (hk : k.1 < m),
      (if opIsOr (p.lines k).op then
        decide (∃ w ∈ collectFlat p m k hk, p.trace Unbounded.interpretation x w = true)
      else
        decide (∀ w ∈ collectFlat p m k hk, p.trace Unbounded.interpretation x w = true)) =
      p.trace Unbounded.interpretation x (.gate k) := by
  intro m
  induction m with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ m ih =>
    intro k hk
    rw [p.trace_gate]
    by_cases hOrk : opIsOr (p.lines k).op = true
    · obtain ⟨r, hop⟩ := exists_eq_or_of_opIsOr hOrk
      rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop]
      simp only [hOrk, ↓reduceIte, decide_eq_true_iff]
      constructor
      · rintro ⟨w, hw, hwt⟩
        simp only [collectFlat, List.mem_flatMap] at hw
        obtain ⟨a, _, hw'⟩ := hw
        refine ⟨a, ?_⟩
        split at hw'
        · rename_i u hwa
          simp only [List.mem_singleton] at hw'
          rw [hwa, ← hw']; exact hwt
        · rename_i j hwa
          rw [hwa]
          by_cases hsame : opIsOr (p.lines j).op = opIsOr (p.lines k).op
          · simp only [hsame, ↓reduceIte] at hw'
            have hrec := ih j (lt_of_lt_of_le
              (p.lt_of_lines_wires_eq_gate k a j hwa) (Nat.lt_succ_iff.1 hk))
            rw [hsame, hOrk] at hrec
            simp only [↓reduceIte] at hrec
            rw [← hrec, decide_eq_true_iff]
            exact ⟨w, hw', hwt⟩
          · simp only [hsame, ↓reduceIte, List.mem_singleton] at hw'
            rw [← hw']; exact hwt
      · rintro ⟨a, ha⟩
        cases hwa : (p.lines k).wires a with
        | input u =>
          refine ⟨.input u, ?_, by rwa [hwa] at ha⟩
          simp only [collectFlat, List.mem_flatMap]
          refine ⟨a, List.mem_finRange a, ?_⟩
          split
          · rename_i u' hu'; rw [hwa] at hu'; cases hu'; simp
          · rename_i j' hj'; rw [hwa] at hj'; cases hj'
        | gate j =>
          rw [hwa] at ha
          by_cases hsame : opIsOr (p.lines j).op = opIsOr (p.lines k).op
          · have hrec := ih j (lt_of_lt_of_le
              (p.lt_of_lines_wires_eq_gate k a j hwa) (Nat.lt_succ_iff.1 hk))
            rw [hsame, hOrk] at hrec
            simp only [↓reduceIte] at hrec
            rw [← hrec, decide_eq_true_iff] at ha
            obtain ⟨w, hw, hwt⟩ := ha
            refine ⟨w, ?_, hwt⟩
            simp only [collectFlat, List.mem_flatMap]
            refine ⟨a, List.mem_finRange a, ?_⟩
            split
            · rename_i u' hu'; rw [hwa] at hu'; cases hu'
            · rename_i j' hj'
              have hjeq : j' = j := (Wire.gate.inj (by rw [← hwa, hj'])).symm
              subst hjeq
              simp [hsame, hw]
          · refine ⟨.gate j, ?_, ha⟩
            simp only [collectFlat, List.mem_flatMap]
            refine ⟨a, List.mem_finRange a, ?_⟩
            split
            · rename_i u' hu'; rw [hwa] at hu'; cases hu'
            · rename_i j' hj'
              have hjeq : j' = j := (Wire.gate.inj (by rw [← hwa, hj'])).symm
              subst hjeq
              simp [hsame]
    · have hOrk' : opIsOr (p.lines k).op = false := Bool.eq_false_iff.2 hOrk
      obtain ⟨r, hop⟩ := exists_eq_and_of_opIsOr_eq_false (hAO k) hOrk'
      rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_and hop]
      simp only [hOrk', Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff]
      constructor
      · intro hall a
        cases hwa : (p.lines k).wires a with
        | input u =>
          refine hall (.input u) ?_
          simp only [collectFlat, List.mem_flatMap]
          refine ⟨a, List.mem_finRange a, ?_⟩
          split
          · rename_i u' hu'; rw [hwa] at hu'; cases hu'; simp
          · rename_i j' hj'; rw [hwa] at hj'; cases hj'
        | gate j =>
          by_cases hsame : opIsOr (p.lines j).op = opIsOr (p.lines k).op
          · have hrec := ih j (lt_of_lt_of_le
              (p.lt_of_lines_wires_eq_gate k a j hwa) (Nat.lt_succ_iff.1 hk))
            rw [hsame, hOrk'] at hrec
            simp only [Bool.false_eq_true, ↓reduceIte] at hrec
            rw [← hrec, decide_eq_true_iff]
            intro w hw
            refine hall w ?_
            simp only [collectFlat, List.mem_flatMap]
            refine ⟨a, List.mem_finRange a, ?_⟩
            split
            · rename_i u' hu'; rw [hwa] at hu'; cases hu'
            · rename_i j' hj'
              have hjeq : j' = j := (Wire.gate.inj (by rw [← hwa, hj'])).symm
              subst hjeq
              simp [hsame, hw]
          · refine hall (.gate j) ?_
            simp only [collectFlat, List.mem_flatMap]
            refine ⟨a, List.mem_finRange a, ?_⟩
            split
            · rename_i u' hu'; rw [hwa] at hu'; cases hu'
            · rename_i j' hj'
              have hjeq : j' = j := (Wire.gate.inj (by rw [← hwa, hj'])).symm
              subst hjeq
              simp [hsame]
      · intro hall w hw
        simp only [collectFlat, List.mem_flatMap] at hw
        obtain ⟨a, _, hw'⟩ := hw
        have ha := hall a
        split at hw'
        · rename_i u hwa
          rw [hwa] at ha; simp only [List.mem_singleton] at hw'; rw [hw']; exact ha
        · rename_i j hwa
          rw [hwa] at ha
          by_cases hsame : opIsOr (p.lines j).op = opIsOr (p.lines k).op
          · simp only [hsame, ↓reduceIte] at hw'
            have hrec := ih j (lt_of_lt_of_le
              (p.lt_of_lines_wires_eq_gate k a j hwa) (Nat.lt_succ_iff.1 hk))
            rw [hsame, hOrk'] at hrec
            simp only [Bool.false_eq_true, ↓reduceIte] at hrec
            rw [← hrec, decide_eq_true_iff] at ha
            exact ha w hw'
          · simp only [hsame, ↓reduceIte, List.mem_singleton] at hw'
            rw [hw']; exact ha

/-- Every depth-`≤ 3` AND/OR circuit flattens without increasing gate count to a `Σ_3` or `Π_3`
circuit computing the same Boolean function. -/
private theorem exists_sigma3_or_pi3_of_depth_le_three {n : ℕ} (C : NormCircuit n)
    (hAO : IsAndOrCircuit C) (hd : C.depth ≤ 3) :
    ∃ C' : NormCircuit n, (IsSigma 3 C' ∨ IsPi 3 C') ∧ C'.size ≤ C.size ∧
      ∀ x, C'.evalOn x = C.evalOn x := by
  classical
  obtain ⟨C₁, hAO₁, hdep₁, hsz₁, hev₁⟩ := exists_pruned_depth_le C hAO hd
  cases hout : C₁.outputs 0 with
  | input u =>
    let C0 : NormCircuit n := ⟨.empty, fun _ => .input u⟩
    refine ⟨C0, Or.inl ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩,
      Nat.zero_le _, fun x => ?_⟩
    rw [← hev₁ x, NormCircuit.evalOn_eq_trace, NormCircuit.evalOn_eq_trace]
    simp [C0, hout, Program.trace]
  | gate k_out =>
    let isOrGate : Fin C₁.size → Bool := fun k => opIsOr (C₁.program.lines k).op
    have buildFlat : ∀ r (hr : r ≤ C₁.size),
        ∃ p : Program Unbounded.signature (2 * n + 2) r,
          (∀ i : Fin r, opIsOr (p.lines i).op = isOrGate ⟨i.1, by omega⟩ ∧
            (p.lines i).op ≠ .not) ∧
          (∀ i : Fin r, ∀ a (j : Fin r), (p.lines i).wires a = .gate j →
            C₁.program.depths ⟨j.1, by omega⟩ < C₁.program.depths ⟨i.1, by omega⟩ ∧
            isOrGate ⟨j.1, by omega⟩ ≠ isOrGate ⟨i.1, by omega⟩) ∧
          (∀ x (i : Fin r), p.trace Unbounded.interpretation x (.gate i) =
            C₁.program.trace Unbounded.interpretation x (.gate ⟨i.1, by omega⟩)) := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨.empty, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
      | succ r ih =>
        intro hr
        obtain ⟨p, hop, hstep, htr⟩ := ih (by omega)
        let k₀ : Fin C₁.size := ⟨r, hr⟩
        let ws := collectFlat C₁.program C₁.size k₀ k₀.2
        let op' : Unbounded.Op := if isOrGate k₀ then .or ws.length else .and ws.length
        have harity : Unbounded.signature.Arity op' = ws.length := by
          dsimp [op']; split_ifs <;> rfl
        let wires' : Fin (Unbounded.signature.Arity op') → Wire (2 * n + 2) r := fun a =>
          let w := ws.get (Fin.cast harity a)
          match hw : w with
          | .input u => .input u
          | .gate j =>
            have hmem : w ∈ ws := List.get_mem ws (Fin.cast harity a)
            have hjlt : j.1 < r := by
              have hp := collectFlat_props C₁.program C₁.size k₀ k₀.2 w hmem
              rw [hw] at hp
              exact hp.1
            .gate ⟨j.1, hjlt⟩
        let line : Line Unbounded.signature (2 * n + 2) r := ⟨op', wires'⟩
        refine ⟨p.gate line, fun i => ?_, fun i a j hw => ?_, fun x i => ?_⟩
        · induction i using Fin.lastCases with
          | last =>
            simp only [Program.lines_gate_last, Line.mapWires_op, line, op', Fin.val_last]
            cases isOrGate k₀ <;> simp [opIsOr]
          | cast i => simpa using hop i
        · induction i using Fin.lastCases with
          | last =>
            revert a hw
            rw [Program.lines_gate_last]
            intro a hw
            change Wire.Renaming.castSucc (wires' a) = .gate j at hw
            rw [Wire.Renaming.castSucc_apply] at hw
            dsimp only [wires'] at hw
            split at hw
            · cases hw
            · rename_i j' hj'
              simp only [Wire.castSucc, Wire.gate.injEq] at hw
              have hmem : Wire.gate j' ∈ ws := hj' ▸ List.get_mem ws (Fin.cast harity a)
              have hp := collectFlat_props C₁.program C₁.size k₀ k₀.2 (.gate j') hmem
              have hj_eq : (⟨j.1, by omega⟩ : Fin C₁.size) = j' := by
                ext; exact (congrArg Fin.val hw).symm
              have hi_eq : (⟨(Fin.last r).1, by omega⟩ : Fin C₁.size) = k₀ := rfl
              rw [hj_eq, hi_eq]
              exact ⟨hp.2.1, hp.2.2⟩
          | cast i =>
            revert a hw
            rw [Program.lines_gate_castSucc]
            intro a hw
            change Wire.Renaming.castSucc ((p.lines i).wires a) = .gate j at hw
            rw [Wire.Renaming.castSucc_apply] at hw
            cases hwa : (p.lines i).wires a with
            | input u => rw [hwa] at hw; cases hw
            | gate j' =>
              rw [hwa] at hw
              simp only [Wire.castSucc, Wire.gate.injEq] at hw
              have hj_eq : (⟨j.1, by omega⟩ : Fin C₁.size) = ⟨j'.1, by omega⟩ := by
                ext; exact (congrArg Fin.val hw).symm
              rw [hj_eq]
              exact hstep i a j' hwa
        · induction i using Fin.lastCases with
          | last =>
            rw [Program.trace_gate_last]
            have hwev : ∀ a : Fin (Unbounded.signature.Arity op'),
                p.trace Unbounded.interpretation x (wires' a) =
                C₁.program.trace Unbounded.interpretation x (ws.get (Fin.cast harity a)) := by
              intro a
              dsimp only [wires']
              split
              · rename_i u hu; rw [hu]; rfl
              · rename_i j' hj'
                rw [htr x]
                exact congrArg (C₁.program.trace Unbounded.interpretation x) hj'.symm
            have hev := collectFlat_eval C₁.program hAO₁ x C₁.size k₀ k₀.2
            have hlast_eq : (⟨(Fin.last r).1, by omega⟩ : Fin C₁.size) = k₀ := rfl
            rw [hlast_eq, ← hev]
            by_cases hor : isOrGate k₀ = true
            · have hop_eq : line.op = .or ws.length := by simp [line, op', hor]
              rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop_eq]
              simp only [isOrGate] at hor
              simp only [hor, ↓reduceIte, decide_eq_true_iff]
              constructor
              · rintro ⟨a, ha⟩
                refine ⟨ws.get (Fin.cast harity a), List.get_mem _ _, ?_⟩
                rw [← hwev a]; exact ha
              · rintro ⟨w, hw, hwt⟩
                obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hw
                refine ⟨Fin.cast harity.symm idx, ?_⟩
                rw [show line.wires (Fin.cast harity.symm idx) =
                    wires' (Fin.cast harity.symm idx) from rfl, hwev, Fin.cast_cast,
                  Fin.cast_refl, id_eq]
                exact hwt
            · have hfalse : isOrGate k₀ = false := Bool.eq_false_iff.2 hor
              have hop_eq : line.op = .and ws.length := by simp [line, op', hfalse]
              rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_and hop_eq]
              simp only [isOrGate] at hfalse
              simp only [hfalse, Bool.false_eq_true, ↓reduceIte, decide_eq_true_iff]
              constructor
              · intro hall w hw
                obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hw
                have h1 := hall (Fin.cast harity.symm idx)
                rw [show line.wires (Fin.cast harity.symm idx) =
                    wires' (Fin.cast harity.symm idx) from rfl, hwev, Fin.cast_cast,
                  Fin.cast_refl, id_eq] at h1
                exact h1
              · intro hall a
                rw [show line.wires a = wires' a from rfl, hwev a]
                exact hall _ (List.get_mem _ _)
          | cast i => simpa [Program.trace_gate_castSucc] using htr x i
    obtain ⟨p, hop, hstep, htr⟩ := buildFlat C₁.size le_rfl
    let topOr : Bool := isOrGate k_out
    let keep2 : Finset (Fin C₁.size) :=
      Finset.univ.filter fun k => C₁.program.depths k ≤ 2 ∨ k = k_out
    let m2 := keep2.card
    let e2 : Fin m2 ≃o keep2 := keep2.orderIsoOfFin rfl
    let emb2 : Fin m2 → Fin C₁.size := fun i => (e2 i).1
    have hemb2_mono : StrictMono emb2 := fun i j hij => e2.strictMono hij
    have hbuild2 : ∀ r (hr : r ≤ m2),
        ∃ q : Program Unbounded.signature (2 * n + 2) r,
          (∀ i : Fin r, opIsOr (q.lines i).op = isOrGate (emb2 ⟨i.1, by omega⟩) ∧
            (q.lines i).op ≠ .not) ∧
          (∀ i : Fin r, ∀ a (j : Fin r), (q.lines i).wires a = .gate j →
            C₁.program.depths (emb2 ⟨j.1, by omega⟩) <
              C₁.program.depths (emb2 ⟨i.1, by omega⟩) ∧
            isOrGate (emb2 ⟨j.1, by omega⟩) ≠ isOrGate (emb2 ⟨i.1, by omega⟩)) ∧
          (∀ x (i : Fin r), q.trace Unbounded.interpretation x (.gate i) =
            p.trace Unbounded.interpretation x (.gate (emb2 ⟨i.1, by omega⟩))) := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨.empty, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
      | succ r ih =>
        intro hr
        obtain ⟨q, hqop, hqstep, hqtr⟩ := ih (by omega)
        let k₀ := emb2 ⟨r, hr⟩
        let l₀ := p.lines k₀
        let hmap2 : Fin (Unbounded.signature.Arity l₀.op) → Wire (2 * n + 2) r := fun a =>
          match hw : l₀.wires a with
          | .input u => .input u
          | .gate j =>
            have hj_lt : j < k₀ := p.lt_of_lines_wires_eq_gate k₀ a j hw
            have hj_dep : C₁.program.depths j ≤ 2 := by
              have h1 := (hstep k₀ a j hw).1
              simp only [Fin.eta] at h1
              have h2 := hdep₁ k₀
              omega
            let i := e2.symm ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, Or.inl hj_dep⟩⟩
            have hi_lt : i.1 < r := by
              by_contra hge
              push Not at hge
              have h1 : k₀ ≤ emb2 i := hemb2_mono.monotone hge
              have h2 : emb2 i = j := by simp [emb2, i]
              rw [h2] at h1
              exact not_lt_of_ge h1 hj_lt
            .gate ⟨i.1, hi_lt⟩
        let line2 : Line Unbounded.signature (2 * n + 2) r := ⟨l₀.op, hmap2⟩
        refine ⟨q.gate line2, fun i => ?_, fun i a j hw => ?_, fun x i => ?_⟩
        · induction i using Fin.lastCases with
          | last => simpa [line2, l₀, k₀] using hop k₀
          | cast i => simpa using hqop i
        · induction i using Fin.lastCases with
          | last =>
            revert a hw
            rw [Program.lines_gate_last]
            intro a hw
            change Wire.Renaming.castSucc (hmap2 a) = .gate j at hw
            rw [Wire.Renaming.castSucc_apply] at hw
            dsimp only [hmap2] at hw
            split at hw
            · cases hw
            · rename_i j' hj'
              simp only [Wire.castSucc, Wire.gate.injEq] at hw
              have hj_eq : emb2 ⟨j.1, by omega⟩ = j' := by
                have hval : j.1 = (e2.symm ⟨j', _⟩).1 := (congrArg Fin.val hw).symm
                have : (⟨j.1, by omega⟩ : Fin m2) = e2.symm ⟨j', _⟩ := Fin.ext hval
                rw [this]; simp [emb2]
              have hi_eq : emb2 ⟨(Fin.last r).1, by omega⟩ = k₀ := rfl
              rw [hj_eq, hi_eq]
              exact hstep k₀ a j' hj'
          | cast i =>
            revert a hw
            rw [Program.lines_gate_castSucc]
            intro a hw
            change Wire.Renaming.castSucc ((q.lines i).wires a) = .gate j at hw
            rw [Wire.Renaming.castSucc_apply] at hw
            cases hwa : (q.lines i).wires a with
            | input u => rw [hwa] at hw; cases hw
            | gate j' =>
              rw [hwa] at hw
              simp only [Wire.castSucc, Wire.gate.injEq] at hw
              have hj_eq : (⟨j.1, by omega⟩ : Fin m2) = ⟨j'.1, by omega⟩ := by
                ext; exact (congrArg Fin.val hw).symm
              rw [hj_eq]
              exact hqstep i a j' hwa
        · induction i using Fin.lastCases with
          | last =>
            rw [Program.trace_gate_last, p.trace_gate]
            have hlast : emb2 ⟨(Fin.last r).1, by omega⟩ = k₀ := rfl
            rw [hlast]
            change Unbounded.interpretation l₀.op (fun a => q.trace Unbounded.interpretation x
                (hmap2 a)) =
              Unbounded.interpretation l₀.op (fun a => p.trace Unbounded.interpretation x
                (l₀.wires a))
            congr 1
            funext a
            dsimp only [hmap2]
            split
            · rename_i u hu; rw [hu]; rfl
            · rename_i j' hj'
              rw [hqtr x]
              simp only [emb2, Fin.eta, OrderIso.apply_symm_apply]
              exact congrArg (p.trace Unbounded.interpretation x) hj'.symm
          | cast i => simpa [Program.trace_gate_castSucc] using hqtr x i
    obtain ⟨q, hqop, hqstep, hqtr⟩ := hbuild2 m2 le_rfl
    let i_out : Fin m2 := e2.symm ⟨k_out, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr rfl⟩⟩
    let C' : NormCircuit n := ⟨q, fun _ => .gate i_out⟩
    let L : Fin m2 → ℕ := fun i =>
      if isOrGate (emb2 i) = topOr then
        if C₁.program.depths (emb2 i) = 1 then 1 else 3
      else 2
    have hL_range : ∀ i, 1 ≤ L i ∧ L i ≤ 3 := by
      intro i; dsimp only [L]; split_ifs <;> omega
    have hL_step : ∀ i a j, (C'.program.lines i).wires a = .gate j → L j < L i := by
      intro i a j hw
      obtain ⟨hdep_lt, hpol_ne⟩ := hqstep i a j hw
      simp only [Fin.eta] at hdep_lt hpol_ne
      have hi_keep : C₁.program.depths (emb2 i) ≤ 2 ∨ emb2 i = k_out :=
        (Finset.mem_filter.1 (e2 i).2).2
      have hj_pos := C₁.program.depths_pos (emb2 j)
      dsimp only [L]
      by_cases hi_top : isOrGate (emb2 i) = topOr
      · have hj_top : isOrGate (emb2 j) ≠ topOr := hi_top ▸ hpol_ne
        have hi_ne1 : C₁.program.depths (emb2 i) ≠ 1 := by omega
        simp [hi_top, hj_top, hi_ne1]
      · have hj_top : isOrGate (emb2 j) = topOr := by
          cases h1 : isOrGate (emb2 j) <;> cases h2 : isOrGate (emb2 i) <;>
            cases h3 : topOr <;> simp_all
        have hi_ne_out : emb2 i ≠ k_out := fun h => hi_top (by simp [h, topOr])
        have hi_le2 : C₁.program.depths (emb2 i) ≤ 2 := hi_keep.resolve_right hi_ne_out
        have hj_eq1 : C₁.program.depths (emb2 j) = 1 := by omega
        simp [hi_top, hj_top, hj_eq1]
    have hsz' : C'.size ≤ C.size :=
      (Finset.card_le_univ keep2).trans (by simpa using hsz₁)
    have hev' : ∀ x, C'.evalOn x = C.evalOn x := by
      intro x
      rw [← hev₁ x, NormCircuit.evalOn_eq_trace, NormCircuit.evalOn_eq_trace]
      dsimp only [C']; rw [hout]
      rw [hqtr, htr]
      have hio : emb2 i_out = k_out := by simp [emb2, i_out]
      rw [hio]
    refine ⟨C', ?_, hsz', hev'⟩
    by_cases htop : topOr = true
    · refine Or.inl ⟨L, hL_range, hL_step, fun i => ?_⟩
      obtain ⟨hor, hne⟩ := hqop i
      simp only [Fin.eta] at hor
      dsimp only [C', L]
      by_cases hi : isOrGate (emb2 i) = topOr
      · have hor' : opIsOr (q.lines i).op = true := by rw [hor, hi, htop]
        by_cases hd1 : C₁.program.depths (emb2 i) = 1 <;> simp [hi, hd1, hor']
      · have hor' : opIsOr (q.lines i).op = false := by
          rw [hor]; cases h1 : isOrGate (emb2 i) <;> simp_all
        have hand' : opIsAnd (q.lines i).op = true := by
          cases h2 : (q.lines i).op <;> simp_all [opIsOr, opIsAnd]
        simp [hi, hand']
    · have htop' : topOr = false := Bool.eq_false_iff.2 htop
      refine Or.inr ⟨L, hL_range, hL_step, fun i => ?_⟩
      obtain ⟨hor, hne⟩ := hqop i
      simp only [Fin.eta] at hor
      dsimp only [C', L]
      by_cases hi : isOrGate (emb2 i) = topOr
      · have hor' : opIsOr (q.lines i).op = false := by rw [hor, hi, htop']
        have hand' : opIsAnd (q.lines i).op = true := by
          cases h2 : (q.lines i).op <;> simp_all [opIsOr, opIsAnd]
        by_cases hd1 : C₁.program.depths (emb2 i) = 1 <;> simp [hi, hd1, hand']
      · have hor' : opIsOr (q.lines i).op = true := by
          rw [hor]; cases h1 : isOrGate (emb2 i) <;> simp_all
        simp [hi, hor']

/-- **Equation**: `size_3(g) = min (size_{Σ_3}(g)) (size_{Π_3}(g))`. -/
public theorem circuitSize_three_eq_min {n : ℕ} (D : BitString n → Prop)
    (f : BitString n → Bool) :
    circuitSize 3 D f = min (sigma3Size D f) (pi3Size D f) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · rw [le_sigmaSize_iff]
      intro C hS hcomp
      exact circuitSize_le_of_circuit C hS.isAndOr hS.depth_le hcomp
    · rw [le_piSize_iff]
      intro C hP hcomp
      exact circuitSize_le_of_circuit C hP.isAndOr hP.depth_le hcomp
  · rw [le_circuitSize_iff]
    intro C hAO hd hcomp
    obtain ⟨C', hSP, hsz, hev⟩ := exists_sigma3_or_pi3_of_depth_le_three C hAO hd
    have hcomp' : ComputesOn D f C' := fun x hx => (hev x).trans (hcomp x hx)
    rcases hSP with hS | hP
    · exact (min_le_left _ _).trans
        ((sigmaSize_le_of_circuit C' hS hcomp').trans (by exact_mod_cast hsz))
    · exact (min_le_right _ _).trans
        ((piSize_le_of_circuit C' hP hcomp').trans (by exact_mod_cast hsz))

end CslibFrontier.Circuits.Boolean.Normalized
