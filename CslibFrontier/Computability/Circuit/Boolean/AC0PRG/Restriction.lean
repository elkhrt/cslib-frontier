module

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Simulation
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.Fooling
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restrictions, Constant Propagation, and Strict Fooling for Unbounded-Fan-In Circuits

This module develops restriction closure, gate-by-gate constant propagation, top-level conjunction
merging, and strict distributional fooling for unbounded-fan-in Boolean circuits (`AC⁰`).

## Main definitions

* `CslibFrontier.Circuit.ac0Functions`: Boolean functions on `n` bits computed by unbounded-fan-in
  circuits of AND/OR depth at most `d` and AND/OR gate count at most `S`.
* `CslibFrontier.Circuit.ac0SizeFunctions`: Boolean functions on `n` bits computed by
unbounded-fan-in
  circuits of AND/OR depth at most `d` and total gate count at most `S`.
* `CslibFrontier.Circuit.compRestriction`: composition of partial assignments, keeping all bits
already
  fixed by the first restriction and applying the second to the remaining free bits.
* `CslibFrontier.Circuit.FoolsDist`: strict `ε`-fooling (`|Pr_μ[f] - Pr_Unif[f]| < ε`) of a Boolean
  distinguisher by a probability mass function on bit strings.
* `CslibFrontier.Circuit.HasTopAnd`: unbounded-fan-in circuits whose output gate is a conjunction
gate.

## Main results

* `CslibFrontier.Circuit.restrict_mem_ac0Functions`,
`CslibFrontier.Circuit.restrict_mem_ac0SizeFunctions`:
  gate-by-gate constant propagation shows that `ac0Functions` and `ac0SizeFunctions` are closed
  under arbitrary restrictions without increasing depth or gate count (`1 ≤ d`, `1 ≤ S`).
* `CslibFrontier.Circuit.FoolsDist.marginal`, `CslibFrontier.Circuit.FoolsDist.prod`,
  `CslibFrontier.Circuit.FoolsDist.prod_uniform_right`: closure of strict fooling under coordinate
  projections and independent products for restriction- and projection-closed classes.
* `CslibFrontier.Circuit.exists_and_merge_circuit`: merging top-level conjunction circuits without
  increasing AND/OR depth.

-/

public section

namespace CslibFrontier.Circuit

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open scoped BigOperators

/-! ### Bounded-depth unbounded-fan-in function classes -/

/-- Boolean functions on `n` bits computed by unbounded-fan-in circuits of AND/OR depth at most `d`
and at most `S` conjunction/disjunction gates (negations are free in both depth and gate count). -/
def ac0Functions (n d S : ℕ) : Set (BooleanFunction n) :=
  {f | ∃ C : Circuit Unbounded.signature n 1,
    C.Computes Unbounded.interpretation (single f) ∧
    C.depthWith Unbounded.andOrCost ≤ d ∧
    C.program.cost Unbounded.andOrCost ≤ S}

/-- Boolean functions on `n` bits computed by unbounded-fan-in circuits of AND/OR depth at most `d`
and at most `S` total gates (counting negations in size). -/
def ac0SizeFunctions (n d S : ℕ) : Set (BooleanFunction n) :=
  {f | ∃ C : Circuit Unbounded.signature n 1,
    C.Computes Unbounded.interpretation (single f) ∧
    C.depthWith Unbounded.andOrCost ≤ d ∧
    C.size ≤ S}

/-- Semantic membership characterization for `ac0Functions`. -/
theorem mem_ac0Functions_iff {n d S : ℕ} {f : BooleanFunction n} :
    f ∈ ac0Functions n d S ↔
      ∃ C : Circuit Unbounded.signature n 1,
        C.Computes Unbounded.interpretation (single f) ∧
        C.depthWith Unbounded.andOrCost ≤ d ∧
        C.program.cost Unbounded.andOrCost ≤ S :=
  Iff.rfl

/-- Semantic membership characterization for `ac0SizeFunctions`. -/
theorem mem_ac0SizeFunctions_iff {n d S : ℕ} {f : BooleanFunction n} :
    f ∈ ac0SizeFunctions n d S ↔
      ∃ C : Circuit Unbounded.signature n 1,
        C.Computes Unbounded.interpretation (single f) ∧
        C.depthWith Unbounded.andOrCost ≤ d ∧
        C.size ≤ S :=
  Iff.rfl

/-- Total gate count upper-bounds AND/OR gate count. -/
theorem ac0SizeFunctions_subset_ac0Functions (n d S : ℕ) :
    ac0SizeFunctions n d S ⊆ ac0Functions n d S := by
  rintro f ⟨C, hcomp, hd, hs⟩
  refine ⟨C, hcomp, hd, ?_⟩
  have hle := C.program.cost_le_mul Unbounded.andOrCost_le_one
  omega

/-- Monotonicity of `ac0Functions` in depth and size bounds. -/
theorem ac0Functions_mono {n d₁ d₂ S₁ S₂ : ℕ} (hd : d₁ ≤ d₂) (hS : S₁ ≤ S₂) :
    ac0Functions n d₁ S₁ ⊆ ac0Functions n d₂ S₂ := by
  rintro f ⟨C, hcomp, hCd, hCS⟩
  exact ⟨C, hcomp, hCd.trans hd, hCS.trans hS⟩

/-- Monotonicity of `ac0SizeFunctions` in depth and size bounds. -/
theorem ac0SizeFunctions_mono {n d₁ d₂ S₁ S₂ : ℕ} (hd : d₁ ≤ d₂) (hS : S₁ ≤ S₂) :
    ac0SizeFunctions n d₁ S₁ ⊆ ac0SizeFunctions n d₂ S₂ := by
  rintro f ⟨C, hcomp, hCd, hCS⟩
  exact ⟨C, hcomp, hCd.trans hd, hCS.trans hS⟩

/-- Every coordinate projection belongs to `ac0SizeFunctions n d S` for all `d, S`. -/
theorem proj_mem_ac0SizeFunctions (n d S : ℕ) (i : Fin n) :
    (fun x : BitString n => x i) ∈ ac0SizeFunctions n d S := by
  refine ⟨Circuit.wiring Unbounded.signature (fun _ => i), ?_, ?_, by simp⟩
  · intro x
    funext j
    rw [Subsingleton.elim j 0]
    rfl
  · have h0 : (Circuit.wiring Unbounded.signature (fun _ : Fin 1 => i)).depthWith
        Unbounded.andOrCost = 0 :=
      Nat.eq_zero_of_le_zero ((Circuit.depthWith_le_depth Unbounded.andOrCost_le_one _).trans
        (by simp))
    omega

/-- Constant Boolean functions belong to `ac0SizeFunctions n d S` whenever `1 ≤ d` and `1 ≤ S`. -/
theorem const_mem_ac0SizeFunctions {n d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S) (b : Bool) :
    (fun _ : BitString n => b) ∈ ac0SizeFunctions n d S := by
  let C : Circuit Unbounded.signature n 1 := Unbounded.constCircuit (.id _) b
  refine ⟨C, ?_, ?_, ?_⟩
  · intro x
    funext j
    simp [C, single]
  · exact (C.depthWith_le_depth Unbounded.andOrCost_le_one).trans
      ((Unbounded.depth_constCircuit_le (φ := .id _) b).trans hd)
  · simp [C, hS]

/-- Constant Boolean functions belong to `ac0Functions n d S` whenever `1 ≤ d` and `1 ≤ S`. -/
theorem const_mem_ac0Functions {n d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S) (b : Bool) :
    (fun _ : BitString n => b) ∈ ac0Functions n d S :=
  ac0SizeFunctions_subset_ac0Functions n d S (const_mem_ac0SizeFunctions hd hS b)

/-- `ac0Functions` is closed under negation with zero increase in AND/OR depth or AND/OR cost. -/
theorem not_mem_ac0Functions {n d S : ℕ} {f : BooleanFunction n}
    (hf : f ∈ ac0Functions n d S) : (fun x => !f x) ∈ ac0Functions n d S := by
  obtain ⟨C, hcomp, hd, hS⟩ := hf
  let gNot : Circuit Unbounded.signature 1 1 :=
    Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not (fun _ => 0)
  let C' : Circuit Unbounded.signature n 1 := gNot.comp C
  refine ⟨C', ?_, ?_, ?_⟩
  · intro x
    funext j
    rw [Subsingleton.elim j 0]
    simp [C', gNot, single, congrFun (hcomp x) 0]
  · calc C'.depthWith Unbounded.andOrCost
        ≤ gNot.depthWith Unbounded.andOrCost + C.depthWith Unbounded.andOrCost :=
          Circuit.depthWith_comp_le _ _ _
      _ ≤ d := by simpa [gNot] using hd
  · have hcost0 : gNot.program.cost Unbounded.andOrCost = 0 :=
      Circuit.cost_program_oneGate (σ := Unbounded.signature)
        Unbounded.Op.not (fun _ => 0) Unbounded.andOrCost
    have hcomp_cost : C'.program.cost Unbounded.andOrCost =
        C.program.cost Unbounded.andOrCost + gNot.program.cost Unbounded.andOrCost :=
      Circuit.cost_program_comp gNot C Unbounded.andOrCost
    omega

/-! ### Input remapping (projections and padding) -/

private theorem cost_program_mapInputs {σ : Signature} {n n' g : ℕ}
    (f : Fin n → Fin n') (p : Program σ n g) (cost : σ.Op → ℕ) :
    (p.mapInputs f).cost cost = p.cost cost := by
  induction p with
  | empty => simp [Program.cost_empty]
  | gate q line ih => simp [Program.mapInputs_gate, Program.cost_gate, ih]

private theorem wireDepthsWith_mapInputs {σ : Signature} {n n' g : ℕ}
    (f : Fin n → Fin n') (p : Program σ n g) (cost : σ.Op → ℕ) (w : Wire n g) :
    (p.mapInputs f).wireDepthsWith cost (w.mapInputs f) = p.wireDepthsWith cost w := by
  cases w with
  | input i => rfl
  | gate k =>
    change (p.mapInputs f).eval (depthInterpretation cost) (fun _ => 0) k =
      p.eval (depthInterpretation cost) (fun _ => 0) k
    rw [p.eval_mapInputs]
    rfl

/-- Remapping inputs preserves weighted circuit depth. -/
theorem depthWith_mapInputs {σ : Signature} {n n' m : ℕ}
    (f : Fin n → Fin n') (C : Circuit σ n m) (cost : σ.Op → ℕ) :
    (C.mapInputs f).depthWith cost ≤ C.depthWith cost := by
  refine (Circuit.depthWith_le_iff cost _).2 fun o => ?_
  change (C.program.mapInputs f).wireDepthsWith cost ((C.outputs o).mapInputs f) ≤ _
  rw [wireDepthsWith_mapInputs]
  exact C.wireDepthsWith_outputs_le_depthWith cost o

/-- Precomposing with a coordinate map preserves membership in `ac0SizeFunctions`. -/
theorem comp_proj_mem_ac0SizeFunctions {n n' d S : ℕ} (π : Fin n → Fin n')
    {f : BooleanFunction n} (hf : f ∈ ac0SizeFunctions n d S) :
    (fun x : BitString n' => f (x ∘ π)) ∈ ac0SizeFunctions n' d S := by
  obtain ⟨C, hcomp, hd, hS⟩ := hf
  refine ⟨C.mapInputs π, ?_, (depthWith_mapInputs π C _).trans hd, by simpa using hS⟩
  intro x
  rw [C.eval_mapInputs, hcomp (x ∘ π)]
  rfl

/-- Precomposing with a coordinate map preserves membership in `ac0Functions`. -/
theorem comp_proj_mem_ac0Functions {n n' d S : ℕ} (π : Fin n → Fin n')
    {f : BooleanFunction n} (hf : f ∈ ac0Functions n d S) :
    (fun x : BitString n' => f (x ∘ π)) ∈ ac0Functions n' d S := by
  obtain ⟨C, hcomp, hd, hS⟩ := hf
  refine ⟨C.mapInputs π, ?_, (depthWith_mapInputs π C _).trans hd, ?_⟩
  · intro x
    rw [C.eval_mapInputs, hcomp (x ∘ π)]
    rfl
  · simpa [cost_program_mapInputs] using hS

/-! ### Gate-by-gate constant propagation under partial assignments -/

private structure PropagatedProgram (n g : ℕ) where
  size : ℕ
  program : Program Unbounded.signature n size
  wmap : Wire n g → Wire n size ⊕ Bool

private def evalSymWire {n g' : ℕ} (p' : Program Unbounded.signature n g') (x : BitString n) :
    Wire n g' ⊕ Bool → Bool
  | .inl w' => p'.trace Unbounded.interpretation x w'
  | .inr b => b

private def symWireDepth {n g' : ℕ} (p' : Program Unbounded.signature n g') :
    Wire n g' ⊕ Bool → ℕ
  | .inl w' => p'.wireDepthsWith Unbounded.andOrCost w'
  | .inr _ => 0

private def liftWMap {n g g' : ℕ} (wmap : Wire n g → Wire n g' ⊕ Bool)
    (top : Wire n (g' + 1) ⊕ Bool) : Wire n (g + 1) → Wire n (g' + 1) ⊕ Bool
  | .input i => Sum.map Wire.Renaming.castSucc id (wmap (.input i))
  | .gate k => Fin.lastCases top (fun j => Sum.map Wire.Renaming.castSucc id (wmap (.gate j))) k

private def keepWMap {n g g' : ℕ} (wmap : Wire n g → Wire n g' ⊕ Bool)
    (b : Bool) : Wire n (g + 1) → Wire n g' ⊕ Bool
  | .input i => wmap (.input i)
  | .gate k => Fin.lastCases (.inr b) (fun j => wmap (.gate j)) k

private def liveArgs {n g g' m : ℕ} (wmap : Wire n g → Wire n g' ⊕ Bool)
    (wires : Fin m → Wire n g) : List (Wire n g') :=
  (List.finRange m).filterMap fun a =>
    match wmap (wires a) with
    | .inl w' => some w'
    | .inr _ => none

private def propagateStep {n g : ℕ} (st : PropagatedProgram n g) :
    Line Unbounded.signature n g → PropagatedProgram n (g + 1)
  | ⟨.not, wires⟩ =>
    match st.wmap (wires 0) with
    | .inr b => ⟨st.size, st.program, keepWMap st.wmap (!b)⟩
    | .inl w' =>
      ⟨st.size + 1, st.program.gate ⟨.not, fun _ => w'⟩,
        liftWMap st.wmap (.inl (.gate (Fin.last st.size)))⟩
  | ⟨.and m, wires⟩ =>
    if (List.finRange m).any (fun a => st.wmap (wires a) == .inr false) then
      ⟨st.size, st.program, keepWMap st.wmap false⟩
    else
      let live := liveArgs st.wmap wires
      match live with
      | [] => ⟨st.size, st.program, keepWMap st.wmap true⟩
      | _ :: _ =>
        ⟨st.size + 1, st.program.gate ⟨.and live.length, fun j => live.get j⟩,
          liftWMap st.wmap (.inl (.gate (Fin.last st.size)))⟩
  | ⟨.or m, wires⟩ =>
    if (List.finRange m).any (fun a => st.wmap (wires a) == .inr true) then
      ⟨st.size, st.program, keepWMap st.wmap true⟩
    else
      let live := liveArgs st.wmap wires
      match live with
      | [] => ⟨st.size, st.program, keepWMap st.wmap false⟩
      | _ :: _ =>
        ⟨st.size + 1, st.program.gate ⟨.or live.length, fun j => live.get j⟩,
          liftWMap st.wmap (.inl (.gate (Fin.last st.size)))⟩

private def propagateProgram {n : ℕ} (ρ : PartialAssignment (Fin n)) :
    {g : ℕ} → Program Unbounded.signature n g → PropagatedProgram n g
  | 0, .empty =>
    { size := 0
      program := .empty
      wmap := fun
        | .input i =>
          match ρ i with
          | none => .inl (.input i)
          | some b => .inr b
        | .gate k => k.elim0 }
  | _ + 1, .gate q line => propagateStep (propagateProgram ρ q) line

private theorem mem_liveArgs_iff {n g g' m : ℕ} (wmap : Wire n g → Wire n g' ⊕ Bool)
    (wires : Fin m → Wire n g) (w' : Wire n g') :
    w' ∈ liveArgs wmap wires ↔ ∃ a : Fin m, wmap (wires a) = .inl w' := by
  simp only [liveArgs, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, ha⟩
    cases hw : wmap (wires a) with
    | inl w'' =>
      simp only [hw, Option.some.injEq] at ha
      exact ⟨a, ha ▸ hw⟩
    | inr b =>
      simp [hw] at ha
  · rintro ⟨a, ha⟩
    exact ⟨a, by simp [ha]⟩

private theorem propagateStep_spec {n g : ℕ} (ρ : PartialAssignment (Fin n))
    (q : Program Unbounded.signature n g) (line : Line Unbounded.signature n g)
    (st : PropagatedProgram n g)
    (hsize : st.size ≤ g)
    (hcost : st.program.cost Unbounded.andOrCost ≤ q.cost Unbounded.andOrCost)
    (hdepth : ∀ w, symWireDepth st.program (st.wmap w) ≤
      q.wireDepthsWith Unbounded.andOrCost w)
    (heval : ∀ x w, evalSymWire st.program x (st.wmap w) =
      q.trace Unbounded.interpretation (ρ.fill x) w) :
    let st' := propagateStep st line
    st'.size ≤ g + 1 ∧
      st'.program.cost Unbounded.andOrCost ≤ (q.gate line).cost Unbounded.andOrCost ∧
      (∀ w, symWireDepth st'.program (st'.wmap w) ≤
        (q.gate line).wireDepthsWith Unbounded.andOrCost w) ∧
      (∀ x w, evalSymWire st'.program x (st'.wmap w) =
        (q.gate line).trace Unbounded.interpretation (ρ.fill x) w) := by
  have hold_keep (b : Bool)
      (hb : ∀ x, b = Unbounded.interpretation line.op
        (fun a => q.trace Unbounded.interpretation (ρ.fill x) (line.wires a))) :
      st.size ≤ g + 1 ∧
        st.program.cost Unbounded.andOrCost ≤ (q.gate line).cost Unbounded.andOrCost ∧
        (∀ w, symWireDepth st.program (keepWMap st.wmap b w) ≤
          (q.gate line).wireDepthsWith Unbounded.andOrCost w) ∧
        (∀ x w, evalSymWire st.program x (keepWMap st.wmap b w) =
          (q.gate line).trace Unbounded.interpretation (ρ.fill x) w) := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Program.cost_gate]
      exact hcost.trans (Nat.le_add_right _ _)
    · intro w
      cases w with
      | input i => simpa [keepWMap] using hdepth (.input i)
      | gate k =>
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp [keepWMap, symWireDepth]
        · simpa [keepWMap] using hdepth (.gate j)
    · intro x w
      cases w with
      | input i => simpa [keepWMap] using heval x (.input i)
      | gate k =>
        refine Fin.lastCases ?_ (fun j => ?_) k
        · rw [keepWMap, Fin.lastCases_last, evalSymWire,
            q.trace_gate_last line Unbounded.interpretation (ρ.fill x)]
          exact hb x
        · simpa [keepWMap] using heval x (.gate j)
  have hold_append (line' : Line Unbounded.signature n st.size)
      (hcost_op : Unbounded.andOrCost line'.op ≤ Unbounded.andOrCost line.op)
      (hdepth_op : line'.depthWith Unbounded.andOrCost
          (st.program.wireDepthsWith Unbounded.andOrCost) ≤
        line.depthWith Unbounded.andOrCost (q.wireDepthsWith Unbounded.andOrCost))
      (heval_op : ∀ x, Unbounded.interpretation line'.op
          (fun j => st.program.trace Unbounded.interpretation x (line'.wires j)) =
        Unbounded.interpretation line.op
          (fun a => q.trace Unbounded.interpretation (ρ.fill x) (line.wires a))) :
      st.size + 1 ≤ g + 1 ∧
        (st.program.gate line').cost Unbounded.andOrCost ≤
          (q.gate line).cost Unbounded.andOrCost ∧
        (∀ w, symWireDepth (st.program.gate line')
            (liftWMap st.wmap (.inl (.gate (Fin.last st.size))) w) ≤
          (q.gate line).wireDepthsWith Unbounded.andOrCost w) ∧
        (∀ x w, evalSymWire (st.program.gate line') x
            (liftWMap st.wmap (.inl (.gate (Fin.last st.size))) w) =
          (q.gate line).trace Unbounded.interpretation (ρ.fill x) w) := by
    have hpreserve_depth (s : Wire n st.size ⊕ Bool) :
        symWireDepth (st.program.gate line') (Sum.map Wire.Renaming.castSucc id s) =
          symWireDepth st.program s := by
      cases s with
      | inl w' => simp [symWireDepth, Wire.Renaming.castSucc_apply]
      | inr _ => rfl
    have hpreserve_eval (x : BitString n) (s : Wire n st.size ⊕ Bool) :
        evalSymWire (st.program.gate line') x (Sum.map Wire.Renaming.castSucc id s) =
          evalSymWire st.program x s := by
      cases s with
      | inl w' => simp [evalSymWire, Wire.Renaming.castSucc_apply]
      | inr _ => rfl
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Program.cost_gate, Program.cost_gate]
      exact Nat.add_le_add hcost hcost_op
    · intro w
      cases w with
      | input i =>
        rw [liftWMap, hpreserve_depth]
        simpa using hdepth (.input i)
      | gate k =>
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simpa [liftWMap, symWireDepth] using hdepth_op
        · rw [liftWMap, Fin.lastCases_castSucc, hpreserve_depth]
          simpa using hdepth (.gate j)
    · intro x w
      cases w with
      | input i =>
        rw [liftWMap, hpreserve_eval]
        simpa using heval x (.input i)
      | gate k =>
        refine Fin.lastCases ?_ (fun j => ?_) k
        · rw [liftWMap, Fin.lastCases_last, evalSymWire,
            st.program.trace_gate_last line' Unbounded.interpretation x,
            q.trace_gate_last line Unbounded.interpretation (ρ.fill x)]
          exact heval_op x
        · rw [liftWMap, Fin.lastCases_castSucc, hpreserve_eval]
          simpa using heval x (.gate j)
  rcases line with ⟨op, wires⟩
  cases op with
  | not =>
    dsimp only [propagateStep]
    cases hw : st.wmap (wires 0) with
    | inr b =>
      refine hold_keep (!b) fun x => ?_
      have hx := heval x (wires 0)
      rw [hw] at hx
      simp only [evalSymWire] at hx
      simp [hx]
    | inl w' =>
      refine hold_append ⟨.not, fun _ => w'⟩ le_rfl ?_ fun x => ?_
      · rw [Line.depthWith_eq_sup, Line.depthWith_eq_sup]
        simp only [Unbounded.andOrCost_not, add_zero]
        refine Finset.sup_le fun j _ => ?_
        have hd0 := hdepth (wires 0)
        rw [hw, symWireDepth] at hd0
        exact hd0.trans (Finset.le_sup (f := fun a : Fin 1 =>
          q.wireDepthsWith Unbounded.andOrCost (wires a)) (mem_univ 0))
      · have hx := heval x (wires 0)
        rw [hw, evalSymWire] at hx
        simp [hx]
  | and m =>
    dsimp only [propagateStep]
    by_cases hfalse : (List.finRange m).any
        (fun a => st.wmap (wires a) == .inr false) = true
    · rw [ite_eq_left hfalse]
      refine hold_keep false fun x => ?_
      obtain ⟨a, -, ha⟩ := List.any_eq_true.1 hfalse
      have hwa : st.wmap (wires a) = .inr false := by simpa using ha
      have hx := heval x (wires a)
      rw [hwa, evalSymWire] at hx
      symm
      rw [Unbounded.interpretation_and, decide_eq_false_iff_not, not_forall]
      exact ⟨a, by simp [← hx]⟩
    · rw [ite_eq_right hfalse]
      have hnofalse (a : Fin m) : st.wmap (wires a) ≠ .inr false := by
        intro hcontra
        apply hfalse
        rw [List.any_eq_true]
        exact ⟨a, List.mem_finRange a, by simp [hcontra]⟩
      set live := liveArgs st.wmap wires
      cases hlive : live with
      | nil =>
        refine hold_keep true fun x => ?_
        symm
        rw [Unbounded.interpretation_and, decide_eq_true_iff]
        intro a
        cases hwa : st.wmap (wires a) with
        | inl w' =>
          have hmem : w' ∈ live := (mem_liveArgs_iff st.wmap wires w').2 ⟨a, hwa⟩
          rw [hlive] at hmem
          cases hmem
        | inr b =>
          have hb : b = true := by
            cases b
            · exact absurd hwa (hnofalse a)
            · rfl
          have hx := heval x (wires a)
          rw [hwa, hb, evalSymWire] at hx
          exact hx.symm
      | cons w₀ ws =>
        refine hold_append ⟨.and (w₀ :: ws).length, fun j => (w₀ :: ws).get j⟩ le_rfl ?_ fun x => ?_
        · rw [Line.depthWith_eq_sup, Line.depthWith_eq_sup]
          refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) _
          have hmem : (w₀ :: ws).get j ∈ live := by
            rw [hlive]
            exact List.get_mem (w₀ :: ws) j
          obtain ⟨a, ha⟩ := (mem_liveArgs_iff st.wmap wires _).1 hmem
          have hda := hdepth (wires a)
          rw [ha, symWireDepth] at hda
          exact hda.trans (Finset.le_sup (f := fun a : Fin m =>
            q.wireDepthsWith Unbounded.andOrCost (wires a)) (mem_univ a))
        · rw [Bool.eq_iff_iff]
          simp only [Unbounded.interpretation_and, decide_eq_true_iff]
          constructor
          · intro hall a
            cases hwa : st.wmap (wires a) with
            | inl w' =>
              have hmem : w' ∈ w₀ :: ws := by
                rw [← hlive]
                exact (mem_liveArgs_iff st.wmap wires w').2 ⟨a, hwa⟩
              obtain ⟨j, rfl⟩ := List.get_of_mem hmem
              have hx := heval x (wires a)
              rw [hwa, evalSymWire] at hx
              exact hx.symm.trans (hall j)
            | inr b =>
              have hb : b = true := by
                cases b
                · exact absurd hwa (hnofalse a)
                · rfl
              have hx := heval x (wires a)
              rw [hwa, hb, evalSymWire] at hx
              exact hx.symm
          · intro hall j
            have hmem : (w₀ :: ws).get j ∈ live := by
              rw [hlive]
              exact List.get_mem (w₀ :: ws) j
            obtain ⟨a, ha⟩ := (mem_liveArgs_iff st.wmap wires _).1 hmem
            have hx := heval x (wires a)
            rw [ha, evalSymWire] at hx
            exact hx.trans (hall a)
  | or m =>
    dsimp only [propagateStep]
    by_cases htrue : (List.finRange m).any
        (fun a => st.wmap (wires a) == .inr true) = true
    · rw [ite_eq_left htrue]
      refine hold_keep true fun x => ?_
      obtain ⟨a, -, ha⟩ := List.any_eq_true.1 htrue
      have hwa : st.wmap (wires a) = .inr true := by simpa using ha
      have hx := heval x (wires a)
      rw [hwa, evalSymWire] at hx
      symm
      rw [Unbounded.interpretation_or, decide_eq_true_iff]
      exact ⟨a, hx.symm⟩
    · rw [ite_eq_right htrue]
      have hnotrue (a : Fin m) : st.wmap (wires a) ≠ .inr true := by
        intro hcontra
        apply htrue
        rw [List.any_eq_true]
        exact ⟨a, List.mem_finRange a, by simp [hcontra]⟩
      set live := liveArgs st.wmap wires
      cases hlive : live with
      | nil =>
        refine hold_keep false fun x => ?_
        symm
        rw [Unbounded.interpretation_or, decide_eq_false_iff_not, not_exists]
        intro a
        cases hwa : st.wmap (wires a) with
        | inl w' =>
          have hmem : w' ∈ live := (mem_liveArgs_iff st.wmap wires w').2 ⟨a, hwa⟩
          rw [hlive] at hmem
          cases hmem
        | inr b =>
          have hb : b = false := by
            cases b
            · rfl
            · exact absurd hwa (hnotrue a)
          have hx := heval x (wires a)
          rw [hwa, hb, evalSymWire] at hx
          simp [← hx]
      | cons w₀ ws =>
        refine hold_append ⟨.or (w₀ :: ws).length, fun j => (w₀ :: ws).get j⟩ le_rfl ?_ fun x => ?_
        · rw [Line.depthWith_eq_sup, Line.depthWith_eq_sup]
          refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) _
          have hmem : (w₀ :: ws).get j ∈ live := by
            rw [hlive]
            exact List.get_mem (w₀ :: ws) j
          obtain ⟨a, ha⟩ := (mem_liveArgs_iff st.wmap wires _).1 hmem
          have hda := hdepth (wires a)
          rw [ha, symWireDepth] at hda
          exact hda.trans (Finset.le_sup (f := fun a : Fin m =>
            q.wireDepthsWith Unbounded.andOrCost (wires a)) (mem_univ a))
        · rw [Bool.eq_iff_iff]
          simp only [Unbounded.interpretation_or, decide_eq_true_iff]
          constructor
          · rintro ⟨j, hj⟩
            have hmem : (w₀ :: ws).get j ∈ live := by
              rw [hlive]
              exact List.get_mem (w₀ :: ws) j
            obtain ⟨a, ha⟩ := (mem_liveArgs_iff st.wmap wires _).1 hmem
            have hx := heval x (wires a)
            rw [ha, evalSymWire] at hx
            exact ⟨a, hx.symm.trans hj⟩
          · rintro ⟨a, ha⟩
            cases hwa : st.wmap (wires a) with
            | inl w' =>
              have hmem : w' ∈ w₀ :: ws := by
                rw [← hlive]
                exact (mem_liveArgs_iff st.wmap wires w').2 ⟨a, hwa⟩
              obtain ⟨j, rfl⟩ := List.get_of_mem hmem
              have hx := heval x (wires a)
              rw [hwa, evalSymWire] at hx
              exact ⟨j, hx.trans ha⟩
            | inr b =>
              have hb : b = false := by
                cases b
                · rfl
                · exact absurd hwa (hnotrue a)
              have hx := heval x (wires a)
              rw [hwa, hb, evalSymWire] at hx
              simp [← hx] at ha

private theorem propagateProgram_spec {n g : ℕ} (ρ : PartialAssignment (Fin n))
    (p : Program Unbounded.signature n g) :
    let st := propagateProgram ρ p
    st.size ≤ g ∧
      st.program.cost Unbounded.andOrCost ≤ p.cost Unbounded.andOrCost ∧
      (∀ w, symWireDepth st.program (st.wmap w) ≤ p.wireDepthsWith Unbounded.andOrCost w) ∧
      (∀ x w, evalSymWire st.program x (st.wmap w) =
        p.trace Unbounded.interpretation (ρ.fill x) w) := by
  induction p with
  | empty =>
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · intro w
      cases w with
      | input i =>
        dsimp only [propagateProgram]
        cases ρ i <;> rfl
      | gate k => exact k.elim0
    · intro x w
      cases w with
      | input i =>
        dsimp only [propagateProgram]
        cases hρ : ρ i with
        | none => simp [evalSymWire, PartialAssignment.fill, hρ, Program.trace]
        | some b => simp [evalSymWire, PartialAssignment.fill, hρ, Program.trace]
      | gate k => exact k.elim0
  | gate q line ih =>
    exact propagateStep_spec ρ q line (propagateProgram ρ q) ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

/-- **Constant propagation under a partial assignment**: restricting an unbounded-fan-in
single-output circuit `C` by `ρ` produces either a constant value `b : Bool` or a simplified
circuit whose size, AND/OR gate count, and AND/OR depth do not exceed those of `C`. -/
theorem exists_propagated_circuit {n : ℕ} (ρ : PartialAssignment (Fin n))
    (C : Circuit Unbounded.signature n 1) :
    (∃ b : Bool, ∀ x, C.eval Unbounded.interpretation (ρ.fill x) 0 = b) ∨
      ∃ C' : Circuit Unbounded.signature n 1,
        (∀ x, C'.eval Unbounded.interpretation x 0 =
          C.eval Unbounded.interpretation (ρ.fill x) 0) ∧
        C'.size ≤ C.size ∧
        C'.program.cost Unbounded.andOrCost ≤ C.program.cost Unbounded.andOrCost ∧
        C'.depthWith Unbounded.andOrCost ≤ C.depthWith Unbounded.andOrCost := by
  have ⟨hsz, hcost, hdepth, heval⟩ := propagateProgram_spec ρ C.program
  set st := propagateProgram ρ C.program
  cases hout : st.wmap (C.outputs 0) with
  | inr b =>
    refine Or.inl ⟨b, fun x => ?_⟩
    have hx := heval x (C.outputs 0)
    rw [hout, evalSymWire] at hx
    exact hx.symm
  | inl w' =>
    let C' : Circuit Unbounded.signature n 1 := ⟨st.program, fun _ => w'⟩
    refine Or.inr ⟨C', fun x => ?_, hsz, hcost, ?_⟩
    · have hx := heval x (C.outputs 0)
      rw [hout, evalSymWire] at hx
      exact hx
    · refine (C'.depthWith_le_iff Unbounded.andOrCost).2 fun o => ?_
      rw [Subsingleton.elim o 0]
      have hd0 := hdepth (C.outputs 0)
      rw [hout, symWireDepth] at hd0
      exact hd0.trans (C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0)

/-- `ac0SizeFunctions n d S` is closed under arbitrary restrictions whenever `1 ≤ d` and `1 ≤ S`. -/
theorem restrict_mem_ac0SizeFunctions {n d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (ρ : PartialAssignment (Fin n)) {f : BooleanFunction n}
    (hf : f ∈ ac0SizeFunctions n d S) :
    (fun x => f (ρ.fill x)) ∈ ac0SizeFunctions n d S := by
  obtain ⟨C, hcomp, hCd, hCS⟩ := hf
  rcases exists_propagated_circuit ρ C with ⟨b, hb⟩ | ⟨C', heval, hsz, _, hdepth⟩
  · have hfb : (fun x => f (ρ.fill x)) = fun _ => b :=
      funext fun x => (congrFun (hcomp (ρ.fill x)) 0).symm.trans (hb x)
    rw [hfb]
    exact const_mem_ac0SizeFunctions hd hS b
  · refine ⟨C', ?_, hdepth.trans hCd, hsz.trans hCS⟩
    intro x
    funext j
    rw [Subsingleton.elim j 0]
    exact (heval x).trans (congrFun (hcomp (ρ.fill x)) 0)

/-- `ac0Functions n d S` is closed under arbitrary restrictions whenever `1 ≤ d` and `1 ≤ S`. -/
theorem restrict_mem_ac0Functions {n d S : ℕ} (hd : 1 ≤ d) (hS : 1 ≤ S)
    (ρ : PartialAssignment (Fin n)) {f : BooleanFunction n}
    (hf : f ∈ ac0Functions n d S) :
    (fun x => f (ρ.fill x)) ∈ ac0Functions n d S := by
  obtain ⟨C, hcomp, hCd, hCS⟩ := hf
  rcases exists_propagated_circuit ρ C with ⟨b, hb⟩ | ⟨C', heval, _, hcost, hdepth⟩
  · have hfb : (fun x => f (ρ.fill x)) = fun _ => b :=
      funext fun x => (congrFun (hcomp (ρ.fill x)) 0).symm.trans (hb x)
    rw [hfb]
    exact const_mem_ac0Functions hd hS b
  · refine ⟨C', ?_, hdepth.trans hCd, hcost.trans hCS⟩
    intro x
    funext j
    rw [Subsingleton.elim j 0]
    exact (heval x).trans (congrFun (hcomp (ρ.fill x)) 0)

/-! ### Composition of partial assignments -/

/-- Compose two partial assignments on `ι`: keep all values assigned by `ρ₀`, and apply `ρ₁` to the
remaining free coordinates of `ρ₀`. -/
def compRestriction {ι : Type*} (ρ₀ ρ₁ : PartialAssignment ι) : PartialAssignment ι :=
  fun u => (ρ₀ u).or (ρ₁ u)

/-- Evaluating `compRestriction ρ₀ ρ₁` at `u` returns `(ρ₀ u).or (ρ₁ u)`. -/
theorem compRestriction_apply {ι : Type*} (ρ₀ ρ₁ : PartialAssignment ι) (u : ι) :
    compRestriction ρ₀ ρ₁ u = (ρ₀ u).or (ρ₁ u) := by
  unfold compRestriction
  rfl

/-- Composition of partial assignments is associative. -/
theorem compRestriction_assoc {ι : Type*} (ρ₀ ρ₁ ρ₂ : PartialAssignment ι) :
    compRestriction (compRestriction ρ₀ ρ₁) ρ₂ = compRestriction ρ₀ (compRestriction ρ₁ ρ₂) := by
  funext u
  simp [compRestriction, Option.or_assoc]

/-- Filling under `compRestriction ρ₀ ρ₁` is sequential filling `ρ₀.fill (ρ₁.fill x)`. -/
@[simp] theorem fill_compRestriction {ι : Type*} (ρ₀ ρ₁ : PartialAssignment ι) (x : ι → Bool) :
    (compRestriction ρ₀ ρ₁).fill x = ρ₀.fill (ρ₁.fill x) := by
  funext u
  cases h₀ : ρ₀ u <;> cases h₁ : ρ₁ u <;> simp [compRestriction, PartialAssignment.fill, h₀, h₁]

/-- A coordinate is free under `compRestriction ρ₀ ρ₁` iff it is free under both `ρ₀` and `ρ₁`. -/
theorem free_compRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ₀ ρ₁ : PartialAssignment ι) :
    (compRestriction ρ₀ ρ₁).free = ρ₀.free ∩ ρ₁.free := by
  ext u
  cases h₀ : ρ₀ u <;> cases h₁ : ρ₁ u <;>
    simp [compRestriction, PartialAssignment.mem_free, h₀, h₁]

/-- `compRestriction ρ₀ ρ₁` extends `ρ₀`. -/
theorem extends_compRestriction {ι : Type*} (ρ₀ ρ₁ : PartialAssignment ι) :
    (compRestriction ρ₀ ρ₁).Extends ρ₀ := by
  intro u b hu
  simp [compRestriction, hu]

/-! ### Strict distributional fooling and closure under projections and products -/

/-- Acceptance probability of a Boolean function `f` under a probability mass function `μ`. -/
@[expose] noncomputable def acceptProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) : ℝ :=
  ∑ x, (μ x).toReal * bitVal ℝ (f x)

/-- Uniform acceptance probability of a Boolean function `f` on `ι → Bool`. -/
@[expose] noncomputable def unifAcceptProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℝ :=
  𝔼 x, bitVal ℝ (f x)

/-- A distribution `μ` on `ι → Bool` **strictly `ε`-fools** a Boolean function `f` if its
acceptance probability differs from the uniform acceptance probability by strictly less than `ε`. -/
@[expose] def FoolsDist {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF (ι → Bool)) (ε : ℝ)
    (f : (ι → Bool) → Bool) : Prop :=
  |acceptProb μ f - unifAcceptProb f| < ε

/-- Sum formula for `acceptProb`. -/
theorem acceptProb_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (ι → Bool)) (f : (ι → Bool) → Bool) :
    acceptProb μ f = ∑ x, (μ x).toReal * bitVal ℝ (f x) := by
  rfl

/-- Expectation formula for `unifAcceptProb`. -/
theorem unifAcceptProb_eq_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    unifAcceptProb f = 𝔼 x, bitVal ℝ (f x) := by
  rfl

/-- Characterization of `FoolsDist`. -/
theorem foolsDist_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF (ι → Bool)) (ε : ℝ) (f : (ι → Bool) → Bool) :
    FoolsDist μ ε f ↔ |acceptProb μ f - unifAcceptProb f| < ε := by
  rfl

/-- Non-strict `Fools` with error `ε₀ < ε` implies strict `FoolsDist` with error `ε`. -/
theorem FoolsDist.of_fools_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : PMF (ι → Bool)} {ε₀ ε : ℝ} {f : (ι → Bool) → Bool}
    (h : Fools μ ε₀ (fun x => bitVal ℝ (f x))) (hlt : ε₀ < ε) :
    FoolsDist μ ε f :=
  lt_of_le_of_lt h hlt

/-- Monotonicity of `FoolsDist` in the error threshold. -/
theorem FoolsDist.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : PMF (ι → Bool)} {ε δ : ℝ}
    {f : (ι → Bool) → Bool} (h : FoolsDist μ ε f) (hle : ε ≤ δ) :
    FoolsDist μ δ f :=
  lt_of_lt_of_le h hle

/-- The uniform distribution strictly `ε`-fools every Boolean function for every `ε > 0`. -/
theorem foolsDist_uniformOfFintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : 0 < ε) (f : (ι → Bool) → Bool) :
    FoolsDist (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) ε f := by
  unfold FoolsDist acceptProb unifAcceptProb
  rw [sum_uniformOfFintype_mul, sub_self, abs_zero]
  exact hε

/-- Acceptance probability under the pushforward `μ.map π` equals the expected acceptance indicator
along `π`. -/
theorem acceptProb_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (μ : PMF α) (π : α → (β → Bool)) (f : (β → Bool) → Bool) :
    acceptProb (μ.map π) f = ∑ a, (μ a).toReal * bitVal ℝ (f (π a)) := by
  classical
  unfold acceptProb
  have hmap (y : β → Bool) :
      ((μ.map π) y).toReal = ∑ a with π a = y, (μ a).toReal := by
    have hfin : (μ.map π) y = ∑ a with π a = y, μ a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ => by
        by_cases h : y = π a <;> simp [h, eq_comm]
    rw [hfin, ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
  simp_rw [hmap, Finset.sum_mul]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset α))
    (t := (univ : Finset (β → Bool))) (g := π) (fun _ _ => mem_univ _)
    (fun a => (μ a).toReal * bitVal ℝ (f (π a)))
  refine Eq.trans (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a ha => ?_) hfib
  rw [(mem_filter.1 ha).2]

/-- **Marginal fooling**: if `e : κ ↪ ι` embeds coordinates into `ι`, then the marginal of `μ` on
`κ` strictly `ε`-fools `f` whenever `μ` strictly `ε`-fools the padded function `x ↦ f (x ∘ e)`. -/
theorem FoolsDist.marginal {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (e : κ ↪ ι) {μ : PMF (ι → Bool)} {ε : ℝ} {f : (κ → Bool) → Bool}
    (h : FoolsDist μ ε (fun x => f (x ∘ e))) :
    FoolsDist (μ.map (fun x => x ∘ e)) ε f := by
  classical
  unfold FoolsDist at h ⊢
  rw [acceptProb_map]
  suffices hunif : unifAcceptProb (fun x : ι → Bool => f (x ∘ e)) = unifAcceptProb f by
    rw [← hunif]
    exact h
  have hsurj : Function.Surjective (fun x : ι → Bool => x ∘ e) := by
    intro y
    refine ⟨fun i => if h : ∃ k, e k = i then y h.choose else false, ?_⟩
    funext k
    have hex : ∃ k', e k' = e k := ⟨k, rfl⟩
    simp only [Function.comp_apply, dite_eq_left hex]
    rw [e.injective hex.choose_spec]
  have hmapU : (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)).map (fun x => x ∘ e) =
      Cslib.Probability.PMF.uniformOfFintype (κ → Bool) := by
    let proj : (ι → Bool) →+ (κ → Bool) :=
      { toFun := fun x => x ∘ e
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    ext y
    rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply]
    have hcard_fiber : #{x : ι → Bool | y = x ∘ e} * Fintype.card (κ → Bool) =
        Fintype.card (ι → Bool) := by
      obtain ⟨x₀, rfl⟩ := hsurj y
      have hbij : #{x : ι → Bool | proj x₀ = proj x} = #{z : ι → Bool | proj z = 0} := by
        refine Finset.card_bij (fun x _ => x - x₀) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx ⊢
          rw [map_sub, hx, sub_self]
        · intro x₁ _ x₂ _ hsub
          exact sub_left_inj.1 hsub
        · intro z hz
          refine ⟨z + x₀, ?_, add_sub_cancel_right z x₀⟩
          simp only [mem_filter, mem_univ, true_and] at hz ⊢
          rw [map_add, hz, zero_add]
      have hlag : proj.ker.index * Fintype.card proj.ker = Fintype.card (ι → Bool) := by
        simpa [Nat.card_eq_fintype_card] using AddSubgroup.index_mul_card proj.ker
      have hidx : proj.ker.index = Fintype.card (κ → Bool) := by
        rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
        exact Fintype.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective proj hsurj).toEquiv
      have hker : Fintype.card proj.ker = #{z : ι → Bool | proj z = 0} := by
        rw [Fintype.card_subtype]
        rfl
      change #{x : ι → Bool | proj x₀ = proj x} * Fintype.card (κ → Bool) = _
      rw [hbij, ← hker, ← hidx, mul_comm, hlag]
    have hne0 : (Fintype.card (ι → Bool) : ENNReal) ≠ 0 := by positivity
    have hneT : (Fintype.card (ι → Bool) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hsum : (∑ x : ι → Bool, if y = x ∘ e then (Fintype.card (ι → Bool) : ENNReal)⁻¹ else 0) =
        (#{x : ι → Bool | y = x ∘ e} : ENNReal) * (Fintype.card (ι → Bool) : ENNReal)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    apply ENNReal.mul_left_inj (c := (Fintype.card (κ → Bool) : ENNReal))
      (by positivity) (ENNReal.natCast_ne_top _) |>.1
    rw [ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)]
    calc (#{x : ι → Bool | y = x ∘ e} : ENNReal) * (Fintype.card (ι → Bool) : ENNReal)⁻¹ *
          (Fintype.card (κ → Bool) : ENNReal)
        = ((#{x : ι → Bool | y = x ∘ e} * Fintype.card (κ → Bool) : ℕ) : ENNReal) *
            (Fintype.card (ι → Bool) : ENNReal)⁻¹ := by push_cast; ring
      _ = 1 := by rw [hcard_fiber, ENNReal.mul_inv_cancel hne0 hneT]
  unfold unifAcceptProb
  rw [← sum_uniformOfFintype_mul (F := fun y : κ → Bool => bitVal ℝ (f y)), ← hmapU]
  change (𝔼 x : ι → Bool, bitVal ℝ (f (x ∘ e))) =
    acceptProb ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)).map (fun x => x ∘ e)) f
  rw [acceptProb_map, ← sum_uniformOfFintype_mul]

/-- Weighted average of numbers strictly below `ε` under a finite probability mass function stays
strictly below `ε`. -/
private theorem sum_pmf_mul_lt {α : Type*} [Fintype α] (μ : PMF α) {g : α → ℝ} {ε : ℝ}
    (hg : ∀ a, (μ a).toReal ≠ 0 → g a < ε) :
    ∑ a, (μ a).toReal * g a < ε := by
  have hsum1 : ∑ a, (μ a).toReal = 1 := Cslib.Probability.PMF.sum_toReal μ
  have hex : ∃ a₀, (μ a₀).toReal ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hsum1
  obtain ⟨a₀, ha₀⟩ := hex
  have hle : ∀ a ∈ (univ : Finset α), (μ a).toReal * g a ≤ (μ a).toReal * ε := by
    intro a _
    by_cases h0 : (μ a).toReal = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hg a h0).le ENNReal.toReal_nonneg
  have hlt : (μ a₀).toReal * g a₀ < (μ a₀).toReal * ε :=
    mul_lt_mul_of_pos_left (hg a₀ ha₀)
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha₀))
  calc ∑ a, (μ a).toReal * g a
      < ∑ a, (μ a).toReal * ε := Finset.sum_lt_sum hle ⟨a₀, mem_univ a₀, hlt⟩
    _ = (∑ a, (μ a).toReal) * ε := (Finset.sum_mul _ _ _).symm
    _ = ε := by rw [hsum1, one_mul]

/-- Concatenate two bit strings of lengths `N₁` and `N₂` into `BitString (N₁ + N₂)`. -/
def appendBits {N₁ N₂ : ℕ} (x : BitString N₁) (y : BitString N₂) : BitString (N₁ + N₂) :=
  Fin.append x y

/-- Independent product of two distributions on `BitString N₁` and `BitString N₂`. -/
noncomputable def prodDist {N₁ N₂ : ℕ} (μ₁ : PMF (BitString N₁))
    (μ₂ : PMF (BitString N₂)) : PMF (BitString (N₁ + N₂)) :=
  μ₁.bind fun x => μ₂.map fun y => appendBits x y

private theorem acceptProb_prodDist {N₁ N₂ : ℕ} (μ₁ : PMF (BitString N₁))
    (μ₂ : PMF (BitString N₂)) (f : BitString (N₁ + N₂) → Bool) :
    acceptProb (prodDist μ₁ μ₂) f =
      ∑ x : BitString N₁, (μ₁ x).toReal *
        ∑ y : BitString N₂, (μ₂ y).toReal * bitVal ℝ (f (appendBits x y)) := by
  unfold acceptProb prodDist
  let e : BitString N₁ × BitString N₂ ≃ BitString (N₁ + N₂) :=
    { toFun := fun p => appendBits p.1 p.2
      invFun := fun z => (fun i => z (Fin.castAdd N₂ i), fun j => z (Fin.natAdd N₁ j))
      left_inv := fun ⟨x, y⟩ => by
        ext i <;> simp [appendBits]
      right_inv := fun z => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [appendBits] }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have happ : ((μ₁.bind fun x' => μ₂.map fun y' => appendBits x' y') (e (x, y))).toReal =
      (μ₁ x).toReal * (μ₂ y).toReal := by
    rw [Cslib.Probability.PMF.bind_apply_toReal]
    rw [Finset.sum_eq_single x]
    · congr 1
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
      · simp [e]
      · intro y' _ hy'
        have hne : appendBits x y ≠ appendBits x y' := fun h => by
          have he : e (x, y) = e (x, y') := h
          exact hy' (Prod.ext_iff.1 (e.injective he)).2.symm
        exact ite_eq_right hne
      · simp
    · intro x' _ hx'
      have hz : ((μ₂.map fun y' => appendBits x' y') (e (x, y))).toReal = 0 := by
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
        · simp
        · intro y' _
          have hne : appendBits x y ≠ appendBits x' y' := fun h => by
            have he : e (x, y) = e (x', y') := h
            exact hx' (Prod.ext_iff.1 (e.injective he)).1.symm
          exact ite_eq_right hne
      rw [hz, mul_zero]
    · simp
  rw [happ, mul_assoc]
  rfl

private theorem unifAcceptProb_appendBits {N₁ N₂ : ℕ} (f : BitString (N₁ + N₂) → Bool) :
    unifAcceptProb f =
      ∑ x : BitString N₁, ((Cslib.Probability.PMF.uniformOfFintype (BitString N₁)) x).toReal *
        ∑ y : BitString N₂, ((Cslib.Probability.PMF.uniformOfFintype (BitString N₂)) y).toReal *
          bitVal ℝ (f (appendBits x y)) := by
  let e : BitString N₁ × BitString N₂ ≃ BitString (N₁ + N₂) :=
    { toFun := fun p => appendBits p.1 p.2
      invFun := fun z => (fun i => z (Fin.castAdd N₂ i), fun j => z (Fin.natAdd N₁ j))
      left_inv := fun ⟨x, y⟩ => by ext i <;> simp [appendBits]
      right_inv := fun z => by
        funext k
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [appendBits] }
  have hcard : Fintype.card (BitString (N₁ + N₂)) =
      Fintype.card (BitString N₁) * Fintype.card (BitString N₂) :=
    (Fintype.card_congr e).symm.trans (Fintype.card_prod _ _)
  unfold unifAcceptProb
  rw [← sum_uniformOfFintype_mul, ← e.sum_comp]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Cslib.Probability.PMF.uniformOfFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change (Fintype.card (BitString (N₁ + N₂)) : ℝ)⁻¹ * bitVal ℝ (f (appendBits x y)) = _
  rw [hcard, Nat.cast_mul, mul_inv]
  ring

/-- **Product with uniform on the right preserves strict `ε₁`-fooling** (zero error loss). -/
theorem FoolsDist.prod_uniform_right {N₁ N₂ : ℕ} {μ₁ : PMF (BitString N₁)} {ε₁ : ℝ}
    {f : BitString (N₁ + N₂) → Bool}
    (hf : ∀ y : BitString N₂, FoolsDist μ₁ ε₁ (fun x => f (appendBits x y))) :
    FoolsDist (prodDist μ₁ (Cslib.Probability.PMF.uniformOfFintype (BitString N₂))) ε₁ f := by
  unfold FoolsDist
  rw [acceptProb_prodDist, unifAcceptProb_appendBits]
  set U₁ := Cslib.Probability.PMF.uniformOfFintype (BitString N₁)
  set U₂ := Cslib.Probability.PMF.uniformOfFintype (BitString N₂)
  have hswap₁ : ∑ x, (μ₁ x).toReal * ∑ y, (U₂ y).toReal * bitVal ℝ (f (appendBits x y)) =
      ∑ y, (U₂ y).toReal * acceptProb μ₁ (fun x => f (appendBits x y)) := by
    simp only [acceptProb, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hswap₂ : ∑ x, (U₁ x).toReal * ∑ y, (U₂ y).toReal * bitVal ℝ (f (appendBits x y)) =
      ∑ y, (U₂ y).toReal * unifAcceptProb (fun x => f (appendBits x y)) := by
    have hunif (y : BitString N₂) :
        unifAcceptProb (fun x => f (appendBits x y)) =
          ∑ x, (U₁ x).toReal * bitVal ℝ (f (appendBits x y)) :=
      (sum_uniformOfFintype_mul (fun x => bitVal ℝ (f (appendBits x y)))).symm
    simp_rw [hunif, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hswap₁, hswap₂, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc |∑ y, (U₂ y).toReal * (acceptProb μ₁ (fun x => f (appendBits x y)) -
          unifAcceptProb (fun x => f (appendBits x y)))|
      ≤ ∑ y, |(U₂ y).toReal * (acceptProb μ₁ (fun x => f (appendBits x y)) -
          unifAcceptProb (fun x => f (appendBits x y)))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, (U₂ y).toReal * |acceptProb μ₁ (fun x => f (appendBits x y)) -
          unifAcceptProb (fun x => f (appendBits x y))| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ < ε₁ := sum_pmf_mul_lt U₂ fun y _ => hf y

/-- **Hybrid product fooling**: if `μ₁` strictly `ε₁`-fools every right-fixing of `f` and `μ₂`
strictly `ε₂`-fools every left-fixing of `f` on `supp(μ₁)`, then `prodDist μ₁ μ₂` strictly
`(ε₁ + ε₂)`-fools `f`. -/
theorem FoolsDist.prod {N₁ N₂ : ℕ} {μ₁ : PMF (BitString N₁)} {μ₂ : PMF (BitString N₂)}
    {ε₁ ε₂ : ℝ} {f : BitString (N₁ + N₂) → Bool}
    (h₁ : ∀ y : BitString N₂, FoolsDist μ₁ ε₁ (fun x => f (appendBits x y)))
    (h₂ : ∀ x : BitString N₁, (μ₁ x).toReal ≠ 0 →
      FoolsDist μ₂ ε₂ (fun y => f (appendBits x y))) :
    FoolsDist (prodDist μ₁ μ₂) (ε₁ + ε₂) f := by
  set U₂ := Cslib.Probability.PMF.uniformOfFintype (BitString N₂)
  have hstep₂ : |acceptProb (prodDist μ₁ μ₂) f - acceptProb (prodDist μ₁ U₂) f| < ε₂ := by
    rw [acceptProb_prodDist, acceptProb_prodDist, ← Finset.sum_sub_distrib]
    have hunif (x : BitString N₁) :
        (∑ y, (U₂ y).toReal * bitVal ℝ (f (appendBits x y))) =
          unifAcceptProb (fun y => f (appendBits x y)) :=
      sum_uniformOfFintype_mul (fun y => bitVal ℝ (f (appendBits x y)))
    simp_rw [← mul_sub, hunif]
    calc |∑ x, (μ₁ x).toReal * (acceptProb μ₂ (fun y => f (appendBits x y)) -
            unifAcceptProb (fun y => f (appendBits x y)))|
        ≤ ∑ x, |(μ₁ x).toReal * (acceptProb μ₂ (fun y => f (appendBits x y)) -
            unifAcceptProb (fun y => f (appendBits x y)))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, (μ₁ x).toReal * |acceptProb μ₂ (fun y => f (appendBits x y)) -
            unifAcceptProb (fun y => f (appendBits x y))| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ < ε₂ := sum_pmf_mul_lt μ₁ fun x hx => h₂ x hx
  have hstep₁ : |acceptProb (prodDist μ₁ U₂) f - unifAcceptProb f| < ε₁ :=
    FoolsDist.prod_uniform_right h₁
  unfold FoolsDist
  calc |acceptProb (prodDist μ₁ μ₂) f - unifAcceptProb f|
      = |(acceptProb (prodDist μ₁ μ₂) f - acceptProb (prodDist μ₁ U₂) f) +
          (acceptProb (prodDist μ₁ U₂) f - unifAcceptProb f)| := by congr 1; ring
    _ ≤ |acceptProb (prodDist μ₁ μ₂) f - acceptProb (prodDist μ₁ U₂) f| +
          |acceptProb (prodDist μ₁ U₂) f - unifAcceptProb f| := abs_add_le _ _
    _ < ε₂ + ε₁ := add_lt_add hstep₂ hstep₁
    _ = ε₁ + ε₂ := add_comm _ _

/-! ### Top-level conjunction merging -/

/-- A single-output circuit `C` has a top-level conjunction gate when `1 ≤ d` and `C` is obtained
by applying one `.and` gate to a subcircuit of AND/OR depth at most `d - 1`. -/
def HasTopAnd (n d S : ℕ) (f : BooleanFunction n) : Prop :=
  ∃ (m : ℕ) (sub : Circuit Unbounded.signature n m),
    (∀ x, (∀ j : Fin m, sub.eval Unbounded.interpretation x j = true) ↔ f x = true) ∧
    sub.depthWith Unbounded.andOrCost ≤ d - 1 ∧
    sub.size + 1 ≤ S

/-- Semantic characterization of `HasTopAnd`. -/
theorem hasTopAnd_iff {n d S : ℕ} {f : BooleanFunction n} :
    HasTopAnd n d S f ↔
      ∃ (m : ℕ) (sub : Circuit Unbounded.signature n m),
        (∀ x, (∀ j : Fin m, sub.eval Unbounded.interpretation x j = true) ↔ f x = true) ∧
        sub.depthWith Unbounded.andOrCost ≤ d - 1 ∧
        sub.size + 1 ≤ S := by
  rfl

/-- Every function satisfying `HasTopAnd n d S` (with `1 ≤ d`) belongs to `ac0SizeFunctions n d S`
via a circuit whose output gate is an `.and` gate. -/
theorem HasTopAnd.mem_ac0SizeFunctions {n d S : ℕ} (hd : 1 ≤ d) {f : BooleanFunction n}
    (hf : HasTopAnd n d S f) : f ∈ ac0SizeFunctions n d S := by
  obtain ⟨m, sub, heval, hsubd, hsubs⟩ := hf
  let top : Circuit Unbounded.signature m 1 :=
    Circuit.oneGate (σ := Unbounded.signature) (.and m) id
  refine ⟨top.comp sub, ?_, ?_, ?_⟩
  · intro x
    funext o
    rw [Subsingleton.elim o 0, Bool.eq_iff_iff]
    simp only [top, Circuit.eval_comp, Circuit.eval_oneGate, id_eq, Unbounded.interpretation_and,
      single, decide_eq_true_iff]
    exact heval x
  · calc (top.comp sub).depthWith Unbounded.andOrCost
        ≤ top.depthWith Unbounded.andOrCost + sub.depthWith Unbounded.andOrCost :=
          Circuit.depthWith_comp_le _ _ _
      _ ≤ 1 + (d - 1) := by
          have htop : top.depthWith Unbounded.andOrCost = 1 := by simp [top]
          omega
      _ = d := by omega
  · simpa [top] using hsubs

/-- **Merging Top-Level Conjunctions**: the conjunction of `M` functions satisfying
`HasTopAnd n d S` (`1 ≤ d`) satisfies `HasTopAnd n d (M * S + 1)`, so its AND/OR depth remains at
most `d` (collapsing the two adjacent conjunction layers) and its size is at most `M * S + 1`. -/
theorem exists_and_merge_circuit {n M d S : ℕ} (_hd : 1 ≤ d)
    (fs : Fin M → BooleanFunction n)
    (hfs : ∀ i : Fin M, HasTopAnd n d S (fs i)) :
    HasTopAnd n d (M * S + 1) (fun x => decide (∀ i : Fin M, fs i x = true)) := by
  choose ms subs heval hsubd hsubs using hfs
  have hcombine : ∀ r : ℕ, (hr : r ≤ M) →
      ∃ (tot : ℕ) (comb : Circuit Unbounded.signature n tot),
        (∀ x, (∀ j : Fin tot, comb.eval Unbounded.interpretation x j = true) ↔
          ∀ i : Fin r, fs ⟨i.val, i.isLt.trans_le hr⟩ x = true) ∧
        comb.depthWith Unbounded.andOrCost ≤ d - 1 ∧
        comb.size ≤ r * S := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨0, Circuit.wiring Unbounded.signature Fin.elim0, ?_, ?_, by simp⟩
      · intro x
        simp
      · exact (Circuit.depthWith_le_depth Unbounded.andOrCost_le_one _).trans (by simp)
    | succ r ih =>
      intro hr
      obtain ⟨tot, comb, hcomb_eval, hcomb_d, hcomb_s⟩ := ih (by omega)
      let i_last : Fin M := ⟨r, hr⟩
      let comb' := comb.append (subs i_last)
      refine ⟨tot + ms i_last, comb', ?_, ?_, ?_⟩
      · intro x
        simp only [comb', Circuit.eval_append]
        constructor
        · intro hall i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · exact (heval i_last x).1 fun j => by simpa using hall (Fin.natAdd tot j)
          · exact (hcomb_eval x).1 (fun j => by simpa using hall (Fin.castAdd (ms i_last) j)) i'
        · intro hall o
          refine Fin.addCases (fun j => ?_) (fun j => ?_) o
          · simpa using (hcomb_eval x).2 (fun i' => hall i'.castSucc) j
          · simpa using (heval i_last x).2 (hall (Fin.last r)) j
      · exact (Circuit.depthWith_append_le _ _ _).trans (max_le hcomb_d (hsubd i_last))
      · rw [Circuit.size_append]
        have hs_last := hsubs i_last
        calc comb.size + (subs i_last).size ≤ r * S + S := Nat.add_le_add hcomb_s (by omega)
          _ = (r + 1) * S := by ring
  obtain ⟨tot, comb, hcomb_eval, hcomb_d, hcomb_s⟩ := hcombine M le_rfl
  refine ⟨tot, comb, fun x => ?_, hcomb_d, by omega⟩
  rw [hcomb_eval x, decide_eq_true_iff]

-- Private non-vacuity sanity check on concrete nontrivial Boolean functions
example : (fun x : BitString 2 => !(x 0 && x 1)) ∈ ac0Functions 2 1 1 := by
  apply not_mem_ac0Functions
  refine ⟨Circuit.oneGate (σ := Unbounded.signature) (.and 2) id, ?_, by simp, ?_⟩
  · intro x
    funext j
    rw [Subsingleton.elim j 0]
    simp [single, Fin.forall_fin_two]
  · rw [Circuit.cost_program_oneGate]
    rfl

end CslibFrontier.Circuit

