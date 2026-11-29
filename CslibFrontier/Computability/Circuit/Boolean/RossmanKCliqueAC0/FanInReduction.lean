/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FanInTwo
public import CslibFrontier.Computability.Circuit.Boolean.Hastad
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Computability.Circuit.SimulationDepth
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Bounded fan-in tree reduction, mask restrictions, and wire-size bounds

This module develops structural transformations for unbounded fan-in Boolean circuits:

* **Wire size**: `totalFanIn C` is the sum of gate arities in `C`, and `wireSize C = C.size +
  totalFanIn C`.
* **Balanced `B`-ary fan-in reduction**: any unbounded fan-in Boolean circuit whose gates have
  arity at most `B ^ h` (for `B ≥ 2`, `h ≥ 1`) can be simulated by an equivalent circuit with
  fan-in at most `B`, gate count at most `wireSize C`, and depth at most `h * C.depth`
  (`exists_fanInAtMost_circuit`).
* **Mask restriction circuits**: restricting a circuit to a coordinate subset `M ⊆ Fin N` by
  setting all coordinates outside `M` to `false` (`restrictToMask`) increases gate count and
  depth by at most `1` while preserving every internal gate evaluation.
* **Exact `k = 2` wire lower bound**: while `clique n 2` is computed by a single-gate depth-1 OR
  circuit (`cliqueTwoCircuit`), any unbounded fan-in circuit computing `clique n 2` on `n ≥ 3`
  vertices has total fan-in at least `n.choose 2`
  (`choose_two_le_totalFanIn_of_computes_clique_two`).

## Main definitions

* `Cslib.Circuits.Boolean.RossmanKClique.totalFanIn`: sum of gate arities.
* `Cslib.Circuits.Boolean.RossmanKClique.wireSize`: gate count plus total fan-in.
* `Cslib.Circuits.Boolean.RossmanKClique.bAryFold`: balanced `B`-ary tree circuit for an `m`-ary
  conjunction or disjunction.
* `Cslib.Circuits.Boolean.RossmanKClique.extendZero`: zero-extension of a bit string from a mask
  `M` to `Fin N`.
* `Cslib.Circuits.Boolean.RossmanKClique.restrictToMask`: circuit obtained by fixing all inputs
  outside `M` to `false`.
* `Cslib.Circuits.Boolean.RossmanKClique.cliqueTwoCircuit`: single-gate depth-1 circuit computing
  `clique n 2`.

## Main results

* `Cslib.Circuits.Boolean.RossmanKClique.wireSize_dedup_le`: deduplicating wires bounds `wireSize`
  quadratically in gate count and input count.
* `Cslib.Circuits.Boolean.RossmanKClique.exists_fanInAtMost_circuit`: balanced `B`-ary fan-in
  reduction preserving the computed function with size at most `wireSize C` and depth at most
  `h * C.depth`.
* `Cslib.Circuits.Boolean.RossmanKClique.shallow_restrictToMask_gate_and_children`: if all shallow
  gates of `restrictToMask C M eM` are `w`-shallow under a restriction, then every gate of `C` of
  depth at most `C.depth` and all of its child wires are `w`-shallow under that restriction.
* `Cslib.Circuits.Boolean.RossmanKClique.choose_two_le_totalFanIn_of_computes_clique_two`: every
  circuit computing `clique n 2` on `n ≥ 3` vertices has total fan-in at least `n.choose 2`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.RossmanKClique

open Cslib.BitString Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.Unbounded Finset

section WireSize

variable {N : ℕ}

/-- Total fan-in (sum of gate arities) of an unbounded fan-in Boolean circuit. -/
def totalFanIn (C : Circuit Unbounded.signature N 1) : ℕ :=
  ∑ j : Fin C.size, (C.program.lines j).op.arity

/-- Wire size of an unbounded fan-in Boolean circuit: gate count plus total fan-in. -/
def wireSize (C : Circuit Unbounded.signature N 1) : ℕ :=
  C.size + totalFanIn C

/-- `totalFanIn C` equals the program cost weighted by operation arity. -/
theorem totalFanIn_eq_cost (C : Circuit Unbounded.signature N 1) :
    totalFanIn C = C.program.cost Unbounded.Op.arity :=
  (C.program.cost_eq_sum Unbounded.Op.arity).symm

/-- `wireSize C` equals the program cost weighted by `1 + arity`. -/
theorem wireSize_eq_cost (C : Circuit Unbounded.signature N 1) :
    wireSize C = C.program.cost (fun op => 1 + op.arity) := by
  rw [wireSize, totalFanIn, Program.cost_eq_sum, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- Every gate arity of `C` is at most `totalFanIn C`. -/
theorem arity_lines_le_totalFanIn (C : Circuit Unbounded.signature N 1) (j : Fin C.size) :
    (C.program.lines j).op.arity ≤ totalFanIn C :=
  Finset.single_le_sum (f := fun k : Fin C.size => (C.program.lines k).op.arity)
    (fun _ _ => Nat.zero_le _) (mem_univ j)

/-- Deduplicating wires of `C` yields wire size at most `C.size + C.size * (N + C.size)`. -/
theorem wireSize_dedup_le (C : Circuit Unbounded.signature N 1) :
    wireSize (Unbounded.dedup C) ≤ C.size + C.size * (N + C.size) := by
  rw [wireSize, Unbounded.size_dedup, totalFanIn]
  refine Nat.add_le_add_left ?_ C.size
  calc ∑ j : Fin C.size, ((Unbounded.dedup C).program.lines j).op.arity
      ≤ ∑ _j : Fin C.size, (N + C.size) :=
        sum_le_sum fun j _ => Unbounded.arity_lines_dedup_le C j
    _ = C.size * (N + C.size) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end WireSize

section FanInHelpers

variable {σ τ : Signature} {n m k p g g₁ g₂ r : ℕ}

/-- Continuing a program with bounded fan-in preserves the fan-in bound. -/
theorem program_fanInAtMost_append {P : Program σ n g₁} {feed : Fin k → Wire n g₁}
    {Q : Program σ k g₂} (hP : P.FanInAtMost r) (hQ : Q.FanInAtMost r) :
    (P.append feed Q).FanInAtMost r := by
  induction Q with
  | empty => exact hP
  | gate Q line ih =>
    exact ⟨ih hQ.1, by simpa only [Line.mapWires_op] using hQ.2⟩

/-- Relabeling inputs preserves program fan-in bounds. -/
theorem program_fanInAtMost_mapInputs {P : Program σ n g} (f : Fin n → Fin m)
    (hP : P.FanInAtMost r) : (P.mapInputs f).FanInAtMost r := by
  induction P with
  | empty => trivial
  | gate P line ih =>
    exact ⟨ih hP.1, by simpa only [Line.mapInputs, Line.mapWires_op] using hP.2⟩

/-- Sequential composition preserves circuit fan-in bounds. -/
theorem circuit_fanInAtMost_comp {d : Circuit σ m p} {c : Circuit σ n m}
    (hd : d.FanInAtMost r) (hc : c.FanInAtMost r) : (d.comp c).FanInAtMost r :=
  program_fanInAtMost_append hc hd

/-- Parallel composition preserves circuit fan-in bounds. -/
theorem circuit_fanInAtMost_append {c : Circuit σ n m} {d : Circuit σ n p}
    (hc : c.FanInAtMost r) (hd : d.FanInAtMost r) : (c.append d).FanInAtMost r :=
  program_fanInAtMost_append hc hd

/-- Side-by-side composition `Circuit.pi` preserves circuit fan-in bounds. -/
theorem circuit_fanInAtMost_pi {cs : Fin m → Circuit σ n 1}
    (h : ∀ j, (cs j).FanInAtMost r) : (Circuit.pi cs).FanInAtMost r := by
  induction m with
  | zero => exact Circuit.fanInAtMost_wiring _ _
  | succ m ih => exact circuit_fanInAtMost_append (ih fun j => h j.castSucc) (h (Fin.last m))

/-- Relabeling inputs preserves circuit fan-in bounds. -/
theorem circuit_fanInAtMost_mapInputs {c : Circuit σ n m} (f : Fin n → Fin p)
    (hc : c.FanInAtMost r) : (c.mapInputs f).FanInAtMost r :=
  program_fanInAtMost_mapInputs f hc

/-- Replacing every gate by a bounded fan-in circuit preserves the fan-in bound. -/
theorem program_fanInAtMost_simulateProgram (P : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (himpl : ∀ op, (impl op).FanInAtMost r) :
    (P.simulateProgram impl).FanInAtMost r := by
  induction P with
  | empty => trivial
  | gate P line ih =>
    exact program_fanInAtMost_append ih (himpl line.op)

/-- Simulating a circuit using bounded fan-in replacements yields a bounded fan-in circuit. -/
theorem circuit_fanInAtMost_simulate (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (himpl : ∀ op, (impl op).FanInAtMost r) :
    (c.simulate impl).FanInAtMost r :=
  program_fanInAtMost_simulateProgram c.program impl himpl

/-- Relabeling inputs does not change wire depths in a program. -/
theorem program_wireDepths_mapInputs (P : Program σ n g) (f : Fin n → Fin m) (w : Wire n g) :
    (P.mapInputs f).wireDepths (w.mapInputs f) = P.wireDepths w := by
  induction P with
  | empty =>
    cases w with
    | input _ => rfl
    | gate j => exact j.elim0
  | gate P line ih =>
    refine Wire.lastCases ?_ (fun w => ?_) w
    · simp only [Program.mapInputs_gate, Wire.mapInputs_gate, Program.wireDepths_gateWire,
        Program.depths_gate_last, Line.depth, Line.mapInputs, Function.comp_apply]
      have hfn : (fun (depth : ℕ) (k : Fin (σ.Arity line.op)) =>
            max depth ((P.mapInputs f).wireDepths ((line.wires k).mapInputs f))) =
          (fun (depth : ℕ) (k : Fin (σ.Arity line.op)) =>
            max depth (P.wireDepths (line.wires k))) := by
        funext depth k
        rw [ih]
      change Fin.foldl (σ.Arity line.op)
          (fun depth k => max depth ((P.mapInputs f).wireDepths ((line.wires k).mapInputs f))) 0 +
          1 = _
      rw [hfn]
    · cases w with
      | input i => rfl
      | gate j =>
        simp only [Wire.castSucc_gate, Wire.mapInputs_gate, Program.mapInputs_gate,
          Program.wireDepths_gateWire, Program.depths_gate_castSucc]
        exact ih (.gate j)

/-- Relabeling inputs does not change circuit depth. -/
theorem circuit_depth_mapInputs (c : Circuit σ n m) (f : Fin n → Fin p) :
    (c.mapInputs f).depth = c.depth := by
  have hout : (c.mapInputs f).outputDepths = c.outputDepths := by
    funext j
    exact program_wireDepths_mapInputs c.program f (c.outputs j)
  simp only [Circuit.depth, hout]

/-- If every gate line in a program has operation cost at most `b`, then every wire's weighted
depth is at most `b` times its unweighted depth. -/
theorem program_wireDepthsWith_le_mul_of_lines (P : Program σ n g) (cost : σ.Op → ℕ) {b : ℕ}
    (hcost : ∀ j : Fin g, cost (P.lines j).op ≤ b) (w : Wire n g) :
    P.wireDepthsWith cost w ≤ b * P.wireDepths w := by
  refine P.wire_induction (P := fun w => P.wireDepthsWith cost w ≤ b * P.wireDepths w)
    (fun _ => Nat.zero_le _) ?_ w
  intro j ih
  rw [Program.wireDepthsWith_gateWire, Program.wireDepths_gateWire,
    Program.depthsWith_eq_depthWith_lines, Program.depths_eq_depth_lines,
    Line.depthWith_eq_sup, ← Line.depthWith_one, Line.depthWith_eq_sup]
  have hsup : (Finset.univ.sup fun a => P.wireDepthsWith cost ((P.lines j).wires a)) ≤
      b * (Finset.univ.sup fun a => P.wireDepths ((P.lines j).wires a)) := by
    refine Finset.sup_le fun a _ => (ih a).trans ?_
    exact Nat.mul_le_mul_left b
      (Finset.le_sup (f := fun a => P.wireDepths ((P.lines j).wires a)) (mem_univ a))
  have h1 : (1 : σ.Op → ℕ) (P.lines j).op = 1 := rfl
  rw [h1, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add hsup (hcost j)

/-- If every gate line in a circuit has operation cost at most `b`, then the circuit's weighted
depth is at most `b * c.depth`. -/
theorem circuit_depthWith_le_mul_of_lines (c : Circuit σ n m) (cost : σ.Op → ℕ) {b : ℕ}
    (hcost : ∀ j : Fin c.size, cost (c.program.lines j).op ≤ b) :
    c.depthWith cost ≤ b * c.depth := by
  refine (Circuit.depthWith_le_iff cost _).2 fun j => ?_
  exact (program_wireDepthsWith_le_mul_of_lines c.program cost hcost (c.outputs j)).trans
    (Nat.mul_le_mul_left b (c.outputDepths_le_depth j))

end FanInHelpers

section BAryTreeReduction

/-- The Boolean function of an `m`-ary conjunction (`isAnd = true`) or `m`-ary disjunction
(`isAnd = false`). -/
def foldEval (isAnd : Bool) {m : ℕ} (x : BitString m) : Bool :=
  match isAnd with
  | true => decide (∀ i : Fin m, x i = true)
  | false => decide (∃ i : Fin m, x i = true)

/-- Single-gate circuit computing `foldEval isAnd` on `m` inputs. -/
def oneGateFold (isAnd : Bool) (m : ℕ) : Circuit Unbounded.signature m 1 :=
  match isAnd with
  | true => Circuit.oneGate (.and m) id
  | false => Circuit.oneGate (.or m) id

/-- `oneGateFold isAnd m` has size `1`. -/
@[simp] theorem size_oneGateFold (isAnd : Bool) (m : ℕ) : (oneGateFold isAnd m).size = 1 := by
  cases isAnd <;> rfl

/-- `oneGateFold isAnd m` has depth `1`. -/
@[simp] theorem depth_oneGateFold (isAnd : Bool) (m : ℕ) : (oneGateFold isAnd m).depth = 1 := by
  cases isAnd <;> exact Circuit.depth_oneGate _ _

/-- `oneGateFold isAnd m` evaluates to `foldEval isAnd`. -/
@[simp] theorem eval_oneGateFold (isAnd : Bool) {m : ℕ} (x : BitString m) (o : Fin 1) :
    (oneGateFold isAnd m).eval Unbounded.interpretation x o = foldEval isAnd x := by
  cases isAnd <;> rfl

/-- `oneGateFold isAnd m` has fan-in at most `r` iff `m ≤ r`. -/
@[simp] theorem fanInAtMost_oneGateFold (isAnd : Bool) (m r : ℕ) :
    (oneGateFold isAnd m).FanInAtMost r ↔ m ≤ r := by
  cases isAnd <;> exact Circuit.fanInAtMost_oneGate _ _ _

/-- Arithmetic identity for splitting `m` items into `r = ⌈m / q⌉` chunks of size at most `q`. -/
private theorem sum_min_sub_mul_eq {m q r : ℕ} (hq : 0 < q) (hr : r = (m + q - 1) / q) :
    ∑ b : Fin r, min q (m - b.1 * q) = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hr0 : r = 0 := by
      rw [hr, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
    subst hr0
    simp
  · have hr_pos : 1 ≤ r := by
      rw [hr]
      exact (Nat.le_div_iff_mul_le hq).2 (by omega)
    have hrq : (r - 1) * q + q = r * q := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hr_pos]
    have hlow : (r - 1) * q < m := by
      have hmul : r * q ≤ m + q - 1 := by
        rw [hr]
        exact Nat.div_mul_le_self _ _
      omega
    have hhigh : m ≤ r * q := by
      have hlt : m + q - 1 < q * (r + 1) := by
        rw [hr]
        exact Nat.lt_mul_div_succ (m + q - 1) hq
      have hmul : q * (r + 1) = r * q + q := by ring
      omega
    have hrew : ∀ (s : ℕ), r = s + 1 →
        ∑ b : Fin r, min q (m - b.1 * q) =
          (∑ b : Fin s, min q (m - b.1 * q)) + min q (m - s * q) := by
      intro s hs
      subst hs
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hrew (r - 1) (by omega)]
    have hpref : ∀ b : Fin (r - 1), min q (m - b.1 * q) = q := by
      intro b
      have hb : (b.1 + 1) * q ≤ (r - 1) * q :=
        Nat.mul_le_mul_right q (Nat.succ_le_of_lt b.2)
      have hb' : b.1 * q + q ≤ m := by
        have : b.1 * q + q = (b.1 + 1) * q := by ring
        omega
      exact min_eq_left (by omega)
    rw [sum_congr rfl fun b _ => hpref b, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      min_eq_right (by omega)]
    omega

/-- Helper bound for Euclidean chunk indexing. -/
theorem mul_add_lt_of_lt_min {m q : ℕ} (hq : 0 < q)
    (b : Fin ((m + q - 1) / q)) (t : Fin (min q (m - b.1 * q))) :
    b.1 * q + t.1 < m := by
  have ht : t.1 < m - b.1 * q := lt_of_lt_of_le t.2 (min_le_right _ _)
  have hbr : b.1 + 1 ≤ (m + q - 1) / q := Nat.succ_le_of_lt b.2
  have hmul : ((m + q - 1) / q) * q ≤ m + q - 1 := Nat.div_mul_le_self _ _
  have h1 : b.1 * q + q ≤ ((m + q - 1) / q) * q := by
    calc b.1 * q + q = (b.1 + 1) * q := by ring
      _ ≤ ((m + q - 1) / q) * q := Nat.mul_le_mul_right q hbr
  omega

/-- Balanced `B`-ary tree circuit computing `foldEval isAnd` whenever `m ≤ B ^ h` (`B ≥ 2`). -/
def bAryFold (isAnd : Bool) (B : ℕ) (hB : 2 ≤ B) :
    ∀ (h m : ℕ), m ≤ B ^ h → Circuit Unbounded.signature m 1
  | 0, m, hm =>
    if hm0 : m = 0 then
      oneGateFold isAnd m
    else
      Circuit.wiring Unbounded.signature (fun _ => ⟨0, by omega⟩)
  | h + 1, m, hm =>
    if hle : m ≤ B ^ h then
      bAryFold isAnd B hB h m hle
    else
      let q := B ^ h
      let r := (m + q - 1) / q
      let sz : Fin r → ℕ := fun b => min q (m - b.1 * q)
      let idx : ∀ b : Fin r, Fin (sz b) → Fin m := fun b t =>
        ⟨b.1 * q + t.1, mul_add_lt_of_lt_min (Nat.pow_pos (by omega)) b t⟩
      let sub : Fin r → Circuit Unbounded.signature m 1 := fun b =>
        (bAryFold isAnd B hB h (sz b) (min_le_left _ _)).mapInputs (idx b)
      (oneGateFold isAnd r).comp (Circuit.pi sub)

/-- `bAryFold` computes `foldEval isAnd`. -/
theorem bAryFold_computes (isAnd : Bool) (B : ℕ) (hB : 2 ≤ B) :
    ∀ (h m : ℕ) (hm : m ≤ B ^ h),
      (bAryFold isAnd B hB h m hm).Computes Unbounded.interpretation
        (single (foldEval isAnd)) := by
  intro h
  induction h with
  | zero =>
    intro m hm x
    funext o
    simp only [bAryFold, single_apply]
    split_ifs with hm0
    · exact eval_oneGateFold isAnd x o
    · have hm1 : m = 1 := by
        rw [pow_zero] at hm
        omega
      subst hm1
      simp only [Circuit.eval_wiring, Function.comp_apply]
      cases isAnd
      · apply Bool.eq_iff_iff.2
        simp only [foldEval, decide_eq_true_iff]
        exact ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by rwa [Subsingleton.elim i 0] at hi⟩
      · apply Bool.eq_iff_iff.2
        simp only [foldEval, decide_eq_true_iff]
        exact ⟨fun h i => by rwa [Subsingleton.elim i 0], fun h => h 0⟩
  | succ h ih =>
    intro m hm x
    simp only [bAryFold]
    split_ifs with hle
    · exact ih m hle x
    · funext o
      simp only [Circuit.eval_comp, eval_oneGateFold, Circuit.eval_pi, Circuit.eval_mapInputs,
        single_apply]
      set q := B ^ h
      set r := (m + q - 1) / q
      have hq : 0 < q := Nat.pow_pos (by omega)
      have hmul_r : m ≤ r * q := by
        have hlt : m + q - 1 < q * (r + 1) := Nat.lt_mul_div_succ (m + q - 1) hq
        have h1 : q * (r + 1) = r * q + q := by ring
        omega
      have hsub_eval : ∀ b : Fin r,
          (bAryFold isAnd B hB h (min q (m - b.1 * q)) (min_le_left _ _)).eval
            Unbounded.interpretation (x ∘ fun t : Fin (min q (m - b.1 * q)) =>
              (⟨b.1 * q + t.1, mul_add_lt_of_lt_min hq b t⟩ : Fin m)) 0 =
            foldEval isAnd (fun t : Fin (min q (m - b.1 * q)) =>
              x ⟨b.1 * q + t.1, mul_add_lt_of_lt_min hq b t⟩) :=
        fun b => congrFun (ih _ (min_le_left _ _) _) 0
      have hstep : (fun b : Fin r =>
          (bAryFold isAnd B hB h (min q (m - b.1 * q)) (min_le_left _ _)).eval
            Unbounded.interpretation (x ∘ fun t : Fin (min q (m - b.1 * q)) =>
              (⟨b.1 * q + t.1, mul_add_lt_of_lt_min hq b t⟩ : Fin m)) 0) =
          fun b : Fin r =>
            foldEval isAnd (fun t : Fin (min q (m - b.1 * q)) =>
              x ⟨b.1 * q + t.1, mul_add_lt_of_lt_min hq b t⟩) :=
        funext hsub_eval
      rw [hstep]
      cases isAnd
      · apply Bool.eq_iff_iff.2
        simp only [foldEval, decide_eq_true_iff]
        constructor
        · rintro ⟨b, t, ht⟩
          exact ⟨_, ht⟩
        · rintro ⟨i, hi⟩
          have hdiv : i.1 / q < r :=
            (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_le i.2 hmul_r)
          have hdm : (i.1 / q) * q + i.1 % q = i.1 := by
            rw [mul_comm]; exact Nat.div_add_mod i.1 q
          have hmod_lt : i.1 % q < min q (m - (i.1 / q) * q) :=
            lt_min (Nat.mod_lt _ hq) (by omega)
          refine ⟨⟨i.1 / q, hdiv⟩, ⟨i.1 % q, hmod_lt⟩, ?_⟩
          have heq : (⟨(i.1 / q) * q + i.1 % q,
              mul_add_lt_of_lt_min hq ⟨i.1 / q, hdiv⟩ ⟨i.1 % q, hmod_lt⟩⟩ : Fin m) = i := by
            ext; exact hdm
          simpa only [heq] using hi
      · apply Bool.eq_iff_iff.2
        simp only [foldEval, decide_eq_true_iff]
        constructor
        · intro hall i
          have hdiv : i.1 / q < r :=
            (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_le i.2 hmul_r)
          have hdm : (i.1 / q) * q + i.1 % q = i.1 := by
            rw [mul_comm]; exact Nat.div_add_mod i.1 q
          have hmod_lt : i.1 % q < min q (m - (i.1 / q) * q) :=
            lt_min (Nat.mod_lt _ hq) (by omega)
          have h := hall ⟨i.1 / q, hdiv⟩ ⟨i.1 % q, hmod_lt⟩
          have heq : (⟨(i.1 / q) * q + i.1 % q,
              mul_add_lt_of_lt_min hq ⟨i.1 / q, hdiv⟩ ⟨i.1 % q, hmod_lt⟩⟩ : Fin m) = i := by
            ext; exact hdm
          simpa only [heq] using h
        · intro hall b t
          exact hall _

/-- `bAryFold` has fan-in at most `B`. -/
theorem bAryFold_fanInAtMost (isAnd : Bool) (B : ℕ) (hB : 2 ≤ B) :
    ∀ (h m : ℕ) (hm : m ≤ B ^ h), (bAryFold isAnd B hB h m hm).FanInAtMost B := by
  intro h
  induction h with
  | zero =>
    intro m hm
    simp only [bAryFold]
    split_ifs with hm0
    · rw [fanInAtMost_oneGateFold, hm0]
      exact Nat.zero_le B
    · exact Circuit.fanInAtMost_wiring _ _
  | succ h ih =>
    intro m hm
    simp only [bAryFold]
    split_ifs with hle
    · exact ih m hle
    · refine circuit_fanInAtMost_comp ?_
        (circuit_fanInAtMost_pi fun b => circuit_fanInAtMost_mapInputs _ (ih _ (min_le_left _ _)))
      rw [fanInAtMost_oneGateFold]
      have hq : 0 < B ^ h := Nat.pow_pos (by omega)
      have hpow : B ^ (h + 1) = B * B ^ h := by rw [pow_succ']
      have hlt : m + B ^ h - 1 < (B + 1) * B ^ h := by
        have h1 : (B + 1) * B ^ h = B * B ^ h + B ^ h := by ring
        omega
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hq).2 hlt)

/-- Gate-count bound for `bAryFold`: `0` inputs cost `1` gate, and `m ≥ 1` inputs cost at most
`m - 1` gates. -/
theorem bAryFold_size_le (isAnd : Bool) (B : ℕ) (hB : 2 ≤ B) :
    ∀ (h m : ℕ) (hm : m ≤ B ^ h),
      (m = 0 → (bAryFold isAnd B hB h m hm).size = 1) ∧
      (1 ≤ m → (bAryFold isAnd B hB h m hm).size ≤ m - 1) := by
  intro h
  induction h with
  | zero =>
    intro m hm
    simp only [bAryFold]
    split_ifs with hm0
    · exact ⟨fun _ => size_oneGateFold isAnd m, fun h1 => by omega⟩
    · exact ⟨fun h0 => absurd h0 hm0, fun _ => Nat.zero_le _⟩
  | succ h ih =>
    intro m hm
    simp only [bAryFold]
    split_ifs with hle
    · exact ih m hle
    · have hq : 0 < B ^ h := Nat.pow_pos (by omega)
      have hm_gt : B ^ h < m := Nat.lt_of_not_ge hle
      refine ⟨fun h0 => by omega, fun _ => ?_⟩
      set r := (m + B ^ h - 1) / B ^ h
      have hr2 : 2 ≤ r := (Nat.le_div_iff_mul_le hq).2 (by omega)
      have hsz_pos : ∀ b : Fin r, 1 ≤ min (B ^ h) (m - b.1 * B ^ h) := by
        intro b
        refine le_min hq ?_
        have hbr : b.1 + 1 ≤ r := Nat.succ_le_of_lt b.2
        have hmul : r * B ^ h ≤ m + B ^ h - 1 := Nat.div_mul_le_self _ _
        have h1 : b.1 * B ^ h + B ^ h ≤ r * B ^ h := by
          calc b.1 * B ^ h + B ^ h = (b.1 + 1) * B ^ h := by ring
            _ ≤ r * B ^ h := Nat.mul_le_mul_right (B ^ h) hbr
        omega
      simp only [Circuit.size_comp, Circuit.size_pi, size_oneGateFold, Circuit.mapInputs_size]
      have hsum_le : (∑ b : Fin ((m + B ^ h - 1) / B ^ h),
          (bAryFold isAnd B hB h (min (B ^ h) (m - b.1 * B ^ h)) (min_le_left _ _)).size) +
          (m + B ^ h - 1) / B ^ h ≤
          ∑ b : Fin ((m + B ^ h - 1) / B ^ h), min (B ^ h) (m - b.1 * B ^ h) := by
        calc (∑ b : Fin ((m + B ^ h - 1) / B ^ h),
              (bAryFold isAnd B hB h (min (B ^ h) (m - b.1 * B ^ h)) (min_le_left _ _)).size) +
              (m + B ^ h - 1) / B ^ h
            = ∑ b : Fin ((m + B ^ h - 1) / B ^ h),
                ((bAryFold isAnd B hB h (min (B ^ h) (m - b.1 * B ^ h))
                  (min_le_left _ _)).size + 1) := by
              rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          _ ≤ ∑ b : Fin ((m + B ^ h - 1) / B ^ h), min (B ^ h) (m - b.1 * B ^ h) :=
              sum_le_sum fun b _ => by
                have h1 := (ih (min (B ^ h) (m - b.1 * B ^ h)) (min_le_left _ _)).2 (hsz_pos b)
                have h2 := hsz_pos b
                omega
      rw [sum_min_sub_mul_eq hq rfl] at hsum_le
      omega

/-- Depth bound for `bAryFold`: `0` inputs have depth `1`, and `m ≥ 1` inputs have depth at most
`h`. -/
theorem bAryFold_depth_le (isAnd : Bool) (B : ℕ) (hB : 2 ≤ B) :
    ∀ (h m : ℕ) (hm : m ≤ B ^ h),
      (m = 0 → (bAryFold isAnd B hB h m hm).depth = 1) ∧
      (1 ≤ m → (bAryFold isAnd B hB h m hm).depth ≤ h) := by
  intro h
  induction h with
  | zero =>
    intro m hm
    simp only [bAryFold]
    split_ifs with hm0
    · exact ⟨fun _ => depth_oneGateFold isAnd m, fun h1 => by omega⟩
    · exact ⟨fun h0 => absurd h0 hm0, fun _ => (Circuit.depth_wiring _).le⟩
  | succ h ih =>
    intro m hm
    simp only [bAryFold]
    split_ifs with hle
    · exact ⟨(ih m hle).1, fun h1 => ((ih m hle).2 h1).trans (Nat.le_succ h)⟩
    · have hq : 0 < B ^ h := Nat.pow_pos (by omega)
      have hm_gt : B ^ h < m := Nat.lt_of_not_ge hle
      refine ⟨fun h0 => by omega, fun _ => ?_⟩
      set r := (m + B ^ h - 1) / B ^ h
      have hsz_pos : ∀ b : Fin r, 1 ≤ min (B ^ h) (m - b.1 * B ^ h) := by
        intro b
        refine le_min hq ?_
        have hbr : b.1 + 1 ≤ r := Nat.succ_le_of_lt b.2
        have hmul : r * B ^ h ≤ m + B ^ h - 1 := Nat.div_mul_le_self _ _
        have h1 : b.1 * B ^ h + B ^ h ≤ r * B ^ h := by
          calc b.1 * B ^ h + B ^ h = (b.1 + 1) * B ^ h := by ring
            _ ≤ r * B ^ h := Nat.mul_le_mul_right (B ^ h) hbr
        omega
      refine (Circuit.depth_comp_le _ _).trans ?_
      rw [depth_oneGateFold, Nat.add_comm 1]
      refine Nat.add_le_add_right (Circuit.depth_pi_le _ fun b => ?_) 1
      rw [circuit_depth_mapInputs]
      exact (ih (min (B ^ h) (m - b.1 * B ^ h)) (min_le_left _ _)).2 (hsz_pos b)

/-- Replacement circuit over `Unbounded.signature` with fan-in at most `B` for any operation `op`,
using depth at most `max 1 h` whenever `op.arity ≤ B ^ h`. -/
def bAryOpImpl (B h : ℕ) (hB : 2 ≤ B) :
    ∀ op : Unbounded.Op, Circuit Unbounded.signature op.arity 1
  | .not => Circuit.oneGate .not id
  | .and m =>
    if hm : m ≤ B ^ h then bAryFold true B hB h m hm
    else bAryFold true B hB m m (Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hB m))
  | .or m =>
    if hm : m ≤ B ^ h then bAryFold false B hB h m hm
    else bAryFold false B hB m m (Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hB m))

/-- `bAryOpImpl` computes every unbounded fan-in operation. -/
theorem bAryOpImpl_computes (B h : ℕ) (hB : 2 ≤ B) (op : Unbounded.Op) :
    (bAryOpImpl B h hB op).Computes Unbounded.interpretation
      (single (Unbounded.interpretation op)) := by
  cases op with
  | not =>
    intro x
    funext o
    rfl
  | and m =>
    simp only [bAryOpImpl]
    split_ifs with hm
    · exact bAryFold_computes true B hB h m hm
    · exact bAryFold_computes true B hB m m _
  | or m =>
    simp only [bAryOpImpl]
    split_ifs with hm
    · exact bAryFold_computes false B hB h m hm
    · exact bAryFold_computes false B hB m m _

/-- Every replacement circuit in `bAryOpImpl` has fan-in at most `B`. -/
theorem bAryOpImpl_fanInAtMost (B h : ℕ) (hB : 2 ≤ B) (op : Unbounded.Op) :
    (bAryOpImpl B h hB op).FanInAtMost B := by
  cases op with
  | not =>
    rw [bAryOpImpl, Circuit.fanInAtMost_oneGate]
    change 1 ≤ B
    omega
  | and m =>
    simp only [bAryOpImpl]
    split_ifs with hm
    · exact bAryFold_fanInAtMost true B hB h m hm
    · exact bAryFold_fanInAtMost true B hB m m _
  | or m =>
    simp only [bAryOpImpl]
    split_ifs with hm
    · exact bAryFold_fanInAtMost false B hB h m hm
    · exact bAryFold_fanInAtMost false B hB m m _

/-- Every replacement circuit in `bAryOpImpl` has size at most `1 + op.arity`. -/
theorem bAryOpImpl_size_le (B h : ℕ) (hB : 2 ≤ B) (op : Unbounded.Op) :
    (bAryOpImpl B h hB op).size ≤ 1 + op.arity := by
  cases op with
  | not =>
    simp only [bAryOpImpl, Circuit.size_oneGate, Unbounded.Op.arity]
    omega
  | and m =>
    simp only [bAryOpImpl, Unbounded.Op.arity]
    split_ifs with hm
    · have hs := bAryFold_size_le true B hB h m hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [hs.1 rfl]
      · exact (hs.2 hpos).trans (by omega)
    · have hs := bAryFold_size_le true B hB m m
        (Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hB m))
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [hs.1 rfl]
      · exact (hs.2 hpos).trans (by omega)
  | or m =>
    simp only [bAryOpImpl, Unbounded.Op.arity]
    split_ifs with hm
    · have hs := bAryFold_size_le false B hB h m hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [hs.1 rfl]
      · exact (hs.2 hpos).trans (by omega)
    · have hs := bAryFold_size_le false B hB m m
        (Nat.le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hB m))
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · rw [hs.1 rfl]
      · exact (hs.2 hpos).trans (by omega)

/-- Whenever `op.arity ≤ B ^ h` and `1 ≤ h`, the replacement circuit `bAryOpImpl B h hB op` has
depth at most `h`. -/
theorem bAryOpImpl_depth_le (B h : ℕ) (hB : 2 ≤ B) (hh : 1 ≤ h) (op : Unbounded.Op)
    (hop : op.arity ≤ B ^ h) : (bAryOpImpl B h hB op).depth ≤ h := by
  cases op with
  | not =>
    rw [bAryOpImpl, Circuit.depth_oneGate]
    exact hh
  | and m =>
    simp only [bAryOpImpl, Unbounded.Op.arity] at hop ⊢
    rw [dite_eq_left hop]
    have hd := bAryFold_depth_le true B hB h m hop
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [hd.1 rfl]; exact hh
    · exact hd.2 hpos
  | or m =>
    simp only [bAryOpImpl, Unbounded.Op.arity] at hop ⊢
    rw [dite_eq_left hop]
    have hd := bAryFold_depth_le false B hB h m hop
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [hd.1 rfl]; exact hh
    · exact hd.2 hpos

/-- **Balanced `B`-ary fan-in reduction**: every unbounded fan-in circuit whose gates have arity at
most `B ^ h` (`B ≥ 2`, `h ≥ 1`) has an equivalent circuit of fan-in at most `B`, gate count at most
`wireSize C`, and depth at most `h * C.depth`. -/
theorem exists_fanInAtMost_circuit {N : ℕ} (C : Circuit Unbounded.signature N 1)
    {B h : ℕ} (hB : 2 ≤ B) (hh : 1 ≤ h)
    (hmax : ∀ j : Fin C.size, (C.program.lines j).op.arity ≤ B ^ h) :
    ∃ C' : Circuit Unbounded.signature N 1,
      C'.eval Unbounded.interpretation = C.eval Unbounded.interpretation ∧
      C'.size ≤ wireSize C ∧
      C'.depth ≤ h * C.depth ∧
      C'.FanInAtMost B := by
  refine ⟨C.simulate (bAryOpImpl B h hB),
    C.eval_simulate _ (bAryOpImpl_computes B h hB), ?_, ?_,
    circuit_fanInAtMost_simulate C _ (bAryOpImpl_fanInAtMost B h hB)⟩
  · rw [Circuit.size_simulate, wireSize_eq_cost]
    exact C.program.cost_mono (bAryOpImpl_size_le B h hB)
  · refine (C.depth_simulate_le _).trans ?_
    exact circuit_depthWith_le_mul_of_lines C _ fun j =>
      bAryOpImpl_depth_le B h hB hh (C.program.lines j).op (hmax j)

end BAryTreeReduction

section MaskRestriction

variable {N : ℕ}

/-- Extend a bit string on `Fin M.card` to `Fin N` by placing `false` outside `M`. -/
def extendZero (M : Finset (Fin N)) (eM : M ≃ Fin M.card) (y : BitString M.card) : BitString N :=
  fun i => if hi : i ∈ M then y (eM ⟨i, hi⟩) else false

/-- On a coordinate `i ∈ M`, `extendZero M eM y` reads `y (eM ⟨i, hi⟩)`. -/
@[simp] theorem extendZero_of_mem {M : Finset (Fin N)} {eM : M ≃ Fin M.card}
    {y : BitString M.card} {i : Fin N} (hi : i ∈ M) :
    extendZero M eM y i = y (eM ⟨i, hi⟩) :=
  dite_eq_left hi

/-- On a coordinate `i ∉ M`, `extendZero M eM y` equals `false`. -/
@[simp] theorem extendZero_of_notMem {M : Finset (Fin N)} {eM : M ≃ Fin M.card}
    {y : BitString M.card} {i : Fin N} (hi : i ∉ M) :
    extendZero M eM y i = false :=
  dite_eq_right hi

/-- A 1-gate circuit embedding `BitString M.card` into `BitString N` via `extendZero`, using a
single nullary OR gate for `false`. -/
def maskEmbedCircuit (M : Finset (Fin N)) (eM : M ≃ Fin M.card) :
    Circuit Unbounded.signature M.card N where
  size := 1
  program := Program.gate Program.empty ⟨.or 0, Fin.elim0⟩
  outputs := fun i => if hi : i ∈ M then .input (eM ⟨i, hi⟩) else .gate 0

/-- `maskEmbedCircuit M eM` has size `1`. -/
@[simp] theorem size_maskEmbedCircuit (M : Finset (Fin N)) (eM : M ≃ Fin M.card) :
    (maskEmbedCircuit M eM).size = 1 :=
  rfl

/-- `maskEmbedCircuit M eM` computes `extendZero M eM`. -/
@[simp] theorem eval_maskEmbedCircuit (M : Finset (Fin N)) (eM : M ≃ Fin M.card)
    (y : BitString M.card) :
    (maskEmbedCircuit M eM).eval Unbounded.interpretation y = extendZero M eM y := by
  funext i
  simp only [Circuit.eval, maskEmbedCircuit, Function.comp_apply, extendZero]
  split_ifs with hi
  · rfl
  · simp only [Program.trace, Wire.elim_gate]
    change (Program.empty.gate
      ⟨Unbounded.Op.or 0, Fin.elim0⟩).eval Unbounded.interpretation y (Fin.last 0) = false
    rw [Program.eval_gate_last]
    simp [Line.eval]

/-- Every output wire of `maskEmbedCircuit M eM` has depth at most `1`. -/
theorem wireDepths_maskEmbedCircuit_outputs_le (M : Finset (Fin N)) (eM : M ≃ Fin M.card)
    (i : Fin N) :
    (maskEmbedCircuit M eM).program.wireDepths ((maskEmbedCircuit M eM).outputs i) ≤ 1 := by
  simp only [maskEmbedCircuit]
  split_ifs
  · exact Nat.zero_le 1
  · exact (Line.depth_le_add_one_iff _ _ (d := 0)).2 fun a => a.elim0

/-- Restrict a circuit `C` to inputs inside a mask `M ⊆ Fin N` by fixing all coordinates outside
`M` to `false`. -/
def restrictToMask (C : Circuit Unbounded.signature N 1) (M : Finset (Fin N))
    (eM : M ≃ Fin M.card) : Circuit Unbounded.signature M.card 1 :=
  C.comp (maskEmbedCircuit M eM)

/-- `restrictToMask C M eM` has size `1 + C.size`. -/
@[simp] theorem size_restrictToMask (C : Circuit Unbounded.signature N 1) (M : Finset (Fin N))
    (eM : M ≃ Fin M.card) : (restrictToMask C M eM).size = 1 + C.size :=
  rfl

/-- Evaluating `restrictToMask C M eM` on `y` evaluates `C` on `extendZero M eM y`. -/
@[simp] theorem eval_restrictToMask (C : Circuit Unbounded.signature N 1) (M : Finset (Fin N))
    (eM : M ≃ Fin M.card) (y : BitString M.card) :
    (restrictToMask C M eM).eval Unbounded.interpretation y =
      C.eval Unbounded.interpretation (extendZero M eM y) := by
  rw [restrictToMask, Circuit.eval_comp, eval_maskEmbedCircuit]

/-- Gate `Fin.natAdd 1 j` of `restrictToMask C M eM` evaluates gate `j` of `C` on
`extendZero M eM y`. -/
theorem eval_gate_restrictToMask (C : Circuit Unbounded.signature N 1) (M : Finset (Fin N))
    (eM : M ≃ Fin M.card) (y : BitString M.card) (j : Fin C.size) :
    (restrictToMask C M eM).program.eval Unbounded.interpretation y (Fin.natAdd 1 j) =
      C.program.eval Unbounded.interpretation (extendZero M eM y) j := by
  have h := Program.trace_append_appendedWire (maskEmbedCircuit M eM).program
    (maskEmbedCircuit M eM).outputs Unbounded.interpretation y C.program (.gate j)
  have heval : (fun i => (maskEmbedCircuit M eM).program.trace Unbounded.interpretation y
      ((maskEmbedCircuit M eM).outputs i)) = extendZero M eM y :=
    eval_maskEmbedCircuit M eM y
  rw [Program.appendedWire_gate, Program.trace_gateWire, Program.trace_gateWire,
    Program.gateFunction_apply, Program.gateFunction_apply, heval] at h
  exact h

/-- Gate `Fin.natAdd 1 j` of `restrictToMask C M eM` has depth at most `C.program.depths j + 1`. -/
theorem depths_gate_restrictToMask_le (C : Circuit Unbounded.signature N 1) (M : Finset (Fin N))
    (eM : M ≃ Fin M.card) (j : Fin C.size) :
    (restrictToMask C M eM).program.depths (Fin.natAdd 1 j) ≤ C.program.depths j + 1 := by
  have h := Program.wireDepths_append_appendedWire_le (maskEmbedCircuit M eM).program
    (maskEmbedCircuit M eM).outputs (wireDepths_maskEmbedCircuit_outputs_le M eM)
    C.program (.gate j)
  rw [Program.appendedWire_gate, Program.wireDepths_gateWire, Program.wireDepths_gateWire] at h
  exact h

/-- The constant-false function is `w`-shallow under any restriction whenever `1 ≤ w`. -/
theorem shallow_const_false {m w : ℕ} (hw : 1 ≤ w) (ρ : PartialAssignment (Fin m)) :
    Shallow w ρ (fun _ : BitString m => false) := by
  have h0 : DecisionTree.complexity (fun _ : BitString m => false) ≤ 0 :=
    DecisionTree.complexity_le_iff.2 ⟨.leaf false, fun _ => rfl, le_rfl⟩
  exact lt_of_le_of_lt h0 hw

/-- If every gate of `restrictToMask C M eM` of depth at most `C.depth + 1` is `w`-shallow under
`ρ` (with `2 ≤ w`), then for every gate `j` of `C` of depth at most `C.depth`, gate `j` and every
child wire of `j` (composed with `extendZero M eM`) are `w`-shallow under `ρ`. -/
theorem shallow_restrictToMask_gate_and_children (C : Circuit Unbounded.signature N 1)
    (M : Finset (Fin N)) (eM : M ≃ Fin M.card) {w : ℕ} (hw : 2 ≤ w)
    {ρ : PartialAssignment (Fin M.card)}
    (hgood : ∀ k : Fin (restrictToMask C M eM).size,
      (restrictToMask C M eM).program.depths k ≤ C.depth + 1 →
      Shallow w ρ fun y => (restrictToMask C M eM).program.eval Unbounded.interpretation y k)
    {j : Fin C.size} (hj : C.program.depths j ≤ C.depth) :
    Shallow w ρ (fun y => C.program.eval Unbounded.interpretation (extendZero M eM y) j) ∧
      ∀ a : Fin (C.program.lines j).op.arity,
        Shallow w ρ (fun y =>
          C.program.trace Unbounded.interpretation (extendZero M eM y)
            ((C.program.lines j).wires a)) := by
  constructor
  · have hfn : (fun y => C.program.eval Unbounded.interpretation (extendZero M eM y) j) =
        fun y => (restrictToMask C M eM).program.eval Unbounded.interpretation y (Fin.natAdd 1 j) :=
      funext fun y => (eval_gate_restrictToMask C M eM y j).symm
    rw [hfn]
    exact hgood (Fin.natAdd 1 j) ((depths_gate_restrictToMask_le C M eM j).trans (by omega))
  · intro a
    cases hw_wire : (C.program.lines j).wires a with
    | input i =>
      by_cases hi : i ∈ M
      · have hfn : (fun y => C.program.trace Unbounded.interpretation (extendZero M eM y)
            (.input i)) = fun y => y (eM ⟨i, hi⟩) := by
          funext y
          simp only [Program.trace_input, extendZero_of_mem hi]
        rw [hfn]
        exact shallow_proj hw ρ (eM ⟨i, hi⟩)
      · have hfn : (fun y => C.program.trace Unbounded.interpretation (extendZero M eM y)
            (.input i)) = fun _ => false := by
          funext y
          simp only [Program.trace_input, extendZero_of_notMem hi]
        rw [hfn]
        exact shallow_const_false (by omega) ρ
    | gate j' =>
      have hj'_lt : C.program.depths j' < C.program.depths j := by
        have hlt := C.program.wireDepths_lines_lt j a
        rwa [hw_wire, Program.wireDepths_gateWire] at hlt
      have hfn : (fun y => C.program.trace Unbounded.interpretation (extendZero M eM y)
            (.gate j')) =
          fun y => (restrictToMask C M eM).program.eval Unbounded.interpretation y
            (Fin.natAdd 1 j') :=
        funext fun y => (eval_gate_restrictToMask C M eM y j').symm
      rw [hfn]
      exact hgood (Fin.natAdd 1 j') ((depths_gate_restrictToMask_le C M eM j').trans (by omega))

end MaskRestriction

section CliqueTwo

open Cslib.Circuits.Clique

/-- The single-gate depth-1 OR circuit computing `clique n 2` (existence of an edge). -/
def cliqueTwoCircuit (n : ℕ) : Circuit Unbounded.signature (edgeCount n) 1 :=
  Circuit.oneGate (.or (edgeCount n)) id

/-- `cliqueTwoCircuit n` computes `single (clique n 2)`. -/
theorem cliqueTwoCircuit_computes (n : ℕ) :
    (cliqueTwoCircuit n).Computes Unbounded.interpretation (single (clique n 2)) := by
  intro x
  funext o
  simp only [cliqueTwoCircuit, Circuit.eval_oneGate, single_apply, id_eq,
    Unbounded.interpretation_or]
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_iff, clique]
  simp only [decide_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨((edgeEquiv n).symm i).1.toFinset, ?_, ?_⟩
    · rcases ((edgeEquiv n).symm i) with ⟨z, hz⟩
      induction z using Sym2.ind with
      | h u v =>
        have huv : u ≠ v := by simpa using hz
        simp [Sym2.toFinset_mk_eq, card_pair huv]
    · intro e he
      have heq_e : e = (edgeEquiv n).symm i := by
        rcases e with ⟨z₁, hz₁⟩
        rcases hsym : (edgeEquiv n).symm i with ⟨z₂, hz₂⟩
        rw [hsym] at he
        apply Subtype.ext
        induction z₁ using Sym2.ind with
        | h u₁ v₁ =>
          induction z₂ using Sym2.ind with
          | h u₂ v₂ =>
            have hne₁ : u₁ ≠ v₁ := by simpa using hz₁
            have hne₂ : u₂ ≠ v₂ := by simpa using hz₂
            have he' : ({u₁, v₁} : Finset (Fin n)) ⊆ {u₂, v₂} := by
              simpa [Sym2.toFinset_mk_eq] using he
            have hpair : ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂} :=
              eq_of_subset_of_card_le he' (by rw [card_pair hne₁, card_pair hne₂])
            have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := hpair ▸ mem_insert_self u₁ {v₁}
            have hv₁ : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) :=
              hpair ▸ mem_insert_of_mem (mem_singleton_self v₁)
            simp only [mem_insert, mem_singleton] at hu₁ hv₁
            rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
            · exact absurd rfl hne₁
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne₁
      rwa [heq_e, Equiv.apply_symm_apply]
  · rintro ⟨S, hScard, hS⟩
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hScard
    refine ⟨edgeEquiv n (edge huv), hS (edge huv) ?_⟩
    simp [toFinset_edge]

/-- `cliqueTwoCircuit n` has size `1`, depth `1`, and total fan-in `n.choose 2`. -/
theorem cliqueTwoCircuit_metrics (n : ℕ) :
    (cliqueTwoCircuit n).size = 1 ∧
      (cliqueTwoCircuit n).depth = 1 ∧
      totalFanIn (cliqueTwoCircuit n) = n.choose 2 := by
  refine ⟨rfl, Circuit.depth_oneGate _ _, ?_⟩
  rw [totalFanIn_eq_cost, cliqueTwoCircuit, Circuit.cost_program_oneGate, Unbounded.Op.arity,
    edgeCount_eq_choose]

/-- Singleton set containing `i` for an input wire `.input i`, and `∅` for a gate wire. -/
private def wireInputSet {N g : ℕ} : Wire N g → Finset (Fin N)
  | .input i => {i}
  | .gate _ => ∅

/-- Inputs directly read by at least one gate of a program. -/
private def directInputs {N g : ℕ} (p : Program Unbounded.signature N g) : Finset (Fin N) :=
  Finset.univ.biUnion fun j : Fin g =>
    Finset.univ.biUnion fun a : Fin (p.lines j).op.arity =>
      wireInputSet ((p.lines j).wires a)

/-- The number of inputs directly read by gates of `C` is at most `totalFanIn C`. -/
private theorem card_directInputs_le_totalFanIn {N : ℕ} (C : Circuit Unbounded.signature N 1) :
    (directInputs C.program).card ≤ totalFanIn C := by
  unfold directInputs
  refine card_biUnion_le.trans ((sum_le_sum fun _ _ => card_biUnion_le).trans ?_)
  refine sum_le_sum fun j _ => ?_
  calc ∑ a : Fin (C.program.lines j).op.arity, (wireInputSet ((C.program.lines j).wires a)).card
      ≤ ∑ _a : Fin (C.program.lines j).op.arity, 1 := by
        refine sum_le_sum fun a _ => ?_
        cases (C.program.lines j).wires a with
        | input _ => exact le_rfl
        | gate _ => exact Nat.zero_le 1
    _ = (C.program.lines j).op.arity := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Every input in the support of a gate wire is read directly by some gate of the program. -/
private theorem wireSupport_gate_subset_directInputs {N g : ℕ}
    (p : Program Unbounded.signature N g) :
    ∀ w : Wire N g, (∀ j : Fin g, w = .gate j → p.wireSupport w ⊆ directInputs p) := by
  have hall : ∀ w : Wire N g,
      match w with
      | .input _ => True
      | .gate _ => p.wireSupport w ⊆ directInputs p := by
    intro w
    refine p.wire_induction (P := fun w =>
      match w with
      | .input _ => True
      | .gate _ => p.wireSupport w ⊆ directInputs p) (fun _ => trivial) ?_ w
    intro j ih i hi
    have hsup : p.wireSupport (.gate j) =
        Finset.univ.biUnion fun a : Fin (p.lines j).op.arity =>
          p.wireSupport ((p.lines j).wires a) := by
      have hgate := p.trace_gate (supportInterpretation Unbounded.signature N)
        (fun x => ({x} : Finset (Fin N))) j
      change p.trace (supportInterpretation Unbounded.signature N)
        (fun x => ({x} : Finset (Fin N))) (.gate j) = _
      rw [hgate]
      rfl
    rw [hsup, mem_biUnion] at hi
    obtain ⟨a, _, hia⟩ := hi
    cases hw : (p.lines j).wires a with
    | input i' =>
      rw [hw, Program.wireSupport_input, mem_singleton] at hia
      subst hia
      refine mem_biUnion.2 ⟨j, mem_univ j, mem_biUnion.2 ⟨a, mem_univ a, ?_⟩⟩
      rw [hw]
      exact mem_singleton_self i
    | gate j' =>
      have hsub : p.wireSupport (.gate j') ⊆ directInputs p := by
        have := ih a
        rwa [hw] at this
      exact hsub (hw ▸ hia)
  intro w j hj
  subst hj
  exact hall (.gate j)

/-- Every unbounded fan-in circuit computing `clique n 2` on `n ≥ 3` vertices has total fan-in at
least `n.choose 2`. -/
theorem choose_two_le_totalFanIn_of_computes_clique_two {n : ℕ} (hn : 3 ≤ n)
    (C : Circuit Unbounded.signature (edgeCount n) 1)
    (hC : C.Computes Unbounded.interpretation (single (clique n 2))) :
    n.choose 2 ≤ totalFanIn C := by
  have hall_mem : ∀ i : Fin (edgeCount n), i ∈ C.inputSupport := by
    intro i
    by_contra hi
    let z : BitString (edgeCount n) := fun _ => false
    let z' : BitString (edgeCount n) := Function.update z i true
    have hagree : ∀ j ∈ (C.inputSupport : Set (Fin (edgeCount n))), z j = z' j := by
      intro j hj
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp only [z', Function.update_of_ne hne]
    have heq := congrFun (C.dependsOn_eval Unbounded.interpretation hagree) 0
    rw [hC z, hC z', single_apply, single_apply] at heq
    have hz : clique n 2 z = false := by
      rw [← Bool.not_eq_true, clique, decide_eq_true_iff]
      rintro ⟨S, hScard, hS⟩
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hScard
      have := hS (edge huv) (by simp [toFinset_edge])
      simp [z] at this
    have hz' : clique n 2 z' = true := by
      have h2 := congrFun (cliqueTwoCircuit_computes n z') 0
      rw [single_apply] at h2
      rw [← h2]
      simp only [cliqueTwoCircuit, Circuit.eval_oneGate, id_eq, Unbounded.interpretation_or,
        decide_eq_true_iff]
      exact ⟨i, by simp [z']⟩
    rw [hz, hz'] at heq
    cases heq
  have hgate_out : ∃ j : Fin C.size, C.outputs 0 = .gate j := by
    cases hout : C.outputs 0 with
    | gate j => exact ⟨j, rfl⟩
    | input i₀ =>
      have hcard_sup : C.inputSupport.card ≤ 1 := by
        have hsub : C.inputSupport ⊆ {i₀} := by
          intro i hi
          obtain ⟨o, ho⟩ := Circuit.mem_inputSupport.1 hi
          rw [Subsingleton.elim o 0, hout, Program.wireSupport_input] at ho
          exact ho
        exact (card_le_card hsub).trans (by simp)
      have hall_card : edgeCount n ≤ C.inputSupport.card := by
        calc edgeCount n = (Finset.univ : Finset (Fin (edgeCount n))).card := by
              rw [card_univ, Fintype.card_fin]
          _ ≤ C.inputSupport.card := card_le_card fun i _ => hall_mem i
      have h3 : 3 ≤ edgeCount n := by
        rw [edgeCount_eq_choose]
        exact (by decide : 3 ≤ Nat.choose 3 2).trans (Nat.choose_le_choose 2 hn)
      omega
  obtain ⟨j, hj⟩ := hgate_out
  have hsub : (Finset.univ : Finset (Fin (edgeCount n))) ⊆ directInputs C.program := by
    intro i _
    obtain ⟨o, ho⟩ := Circuit.mem_inputSupport.1 (hall_mem i)
    rw [Subsingleton.elim o 0] at ho
    exact wireSupport_gate_subset_directInputs C.program (C.outputs 0) j hj ho
  calc n.choose 2 = edgeCount n := (edgeCount_eq_choose n).symm
    _ = (Finset.univ : Finset (Fin (edgeCount n))).card := by rw [card_univ, Fintype.card_fin]
    _ ≤ (directInputs C.program).card := card_le_card hsub
    _ ≤ totalFanIn C := card_directInputs_le_totalFanIn C

end CliqueTwo

end Cslib.Circuits.Boolean.RossmanKClique
