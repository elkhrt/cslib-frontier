module

public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Uniform
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reversible Quantum Gate-Code Primitives and Clean-Ancilla Uncomputation

Pure Hadamard/Toffoli gate-code primitives (`Cslib.Quantum.GateCode`) with exact computational-basis
semantics, well-formedness, and polynomial-time generation certificates:

* Controlled-Z (`czCodes`) via `H · CNOT · H` and multi-controlled-Z (`mczBlockPlusOne`) via a
  clean-ancilla Toffoli prefix-AND ladder (`andPrefixCodes`) and uncomputation.
* Contiguous block swaps (`swapBlockCodes`), classical bit XOR initialization (`setBitsCodes`),
  and Pauli-X layers (`xLayerCodes`).
* General basis-state action of a Hadamard layer (`eval_hadamardCodes_ket_any`) on arbitrary
  computational-basis states.
* Clean-ancilla reversible XOR evaluation (`reversibleXorCodes`) compiling any De Morgan circuit
  `C` to `|u, y, 0...⟩ ↦ |u, y ⊕ C(u), 0...⟩` with exact ancilla restoration.

## Main definitions

* `CslibFrontier.Quantum.Reversible.liftGate`, `liftCodes`: lift phase-free `GateCode` lists into
  `OracleCircuit`.
* `CslibFrontier.Quantum.Reversible.czCodes`, `andPrefixCodes`, `mczBlockPlusOne`: controlled-Z
  and multi-controlled-Z circuits on a block plus a target qubit.
* `CslibFrontier.Quantum.Reversible.swapBlockCodes`, `setBitsCodes`, `xLayerCodes`: register
  movement and classical bit-flip primitives.
* `CslibFrontier.Quantum.Reversible.reversibleXorCodes`: clean-ancilla reversible XOR compilation
  of a De Morgan circuit.

## Main results

* `CslibFrontier.Quantum.Reversible.eval_czCodes_ket`,
  `CslibFrontier.Quantum.Reversible.eval_mczBlockPlusOne_ket`: exact diagonal phase action.
* `CslibFrontier.Quantum.Reversible.eval_hadamardCodes_ket_any`: exact Hadamard transform on
  arbitrary basis states.
* `CslibFrontier.Quantum.Reversible.readBit_classicalRun_reversibleXorCodes`: exact XOR output
  and clean ancilla restoration.
* Polynomial-time computability certificates for all gate-code builders.
-/

public section

namespace CslibFrontier.Quantum.Reversible

open Cslib Cslib.Quantum Cslib.Quantum.GateCode Cslib.Quantum.Reversible
open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Lifting gate codes to `OracleCircuit` and reversing classical circuits -/

/-- Lift a phase-free `GateCode` into `OracleGateCode`. -/
def liftGate (g : GateCode) : OracleGateCode :=
  OracleGateCode.gate (false, g)

/-- Lift a list of phase-free gate codes into an `OracleCircuit`. -/
def liftCodes (gs : List GateCode) : OracleCircuit :=
  gs.map liftGate

theorem toCircuit_liftCodes {a b W : ℕ}
    (H : (Fin a → Bool) → Fin b → Bool) (gs : List GateCode) :
    OracleCircuit.toCircuit W H (liftCodes gs) = Circuit.ofCodes W gs :=
  OracleCircuit.toCircuit_map_gateCode H gs

theorem wellFormed_liftCodes {a b W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed W) :
    ∀ g ∈ liftCodes gs, g.WellFormed a b W := by
  intro g hg
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
  exact hgs c hc

theorem queryCount_liftCodes (gs : List GateCode) :
    OracleCircuit.queryCount (liftCodes gs) = 0 := by
  simp [OracleCircuit.queryCount, liftCodes, liftGate, OracleGateCode.isQuery]

theorem classicalRun_reverse {W : ℕ} (gs : List GateCode) (x : Fin W → Bool) :
    classicalRun gs.reverse x = classicalUnrun gs x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons, classicalRun_append, ih, classicalRun_cons, classicalRun_nil,
      classicalUnrun_cons]

theorem isClassical_reverse {W : ℕ} {gs : List GateCode} (h : IsClassical W gs) :
    IsClassical W gs.reverse := by
  intro g hg
  exact h g (List.mem_reverse.mp hg)

theorem classicalRun_append_reverse {W : ℕ} {gs : List GateCode}
    (h : IsClassical W gs) (x : Fin W → Bool) :
    classicalRun (gs ++ gs.reverse) x = x := by
  rw [classicalRun_append, classicalRun_reverse, classicalUnrun_classicalRun h]

/-! ### 2. Controlled-Z and multi-controlled-Z on a block plus one qubit -/

/-- Controlled-Z gate on qubits `(c, t)` implemented via `H_t · CNOT(c → t) · H_t`. -/
def czCodes (c t : ℕ) : List GateCode :=
  [(true, t, []), (false, t, [c]), (true, t, [])]

theorem wellFormed_czCodes {W c t : ℕ} (hc : c < W) (ht : t < W) (hne : c ≠ t) :
    ∀ g ∈ czCodes c t, g.WellFormed W := by
  intro g hg
  simp only [czCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨ht, rfl⟩
  · exact ⟨by simp, by simp [hne.symm], by simp [ht, hc]⟩
  · exact ⟨ht, rfl⟩

theorem eval_czCodes_ket {W c t : ℕ} (hc : c < W) (ht : t < W) (hne : c ≠ t)
    (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofCodes W (czCodes c t)) (ket x) =
      (if x ⟨c, hc⟩ && x ⟨t, ht⟩ then (-1 : ℂ) else 1) • ket x := by
  obtain ⟨gH, hgH⟩ : ∃ g, toPlacedGate? W (true, t, []) = some g :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
  obtain ⟨gC, hgC⟩ : ∃ g, toPlacedGate? W (false, t, [c]) = some g :=
    Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr
      ⟨by simp, by simp [hne.symm], by simp [ht, hc]⟩)
  have hof : Circuit.ofCodes W (czCodes c t) = [gH, gC, gH] := by
    simp [Circuit.ofCodes, czCodes, hgH, hgC]
  have hC_ket : ∀ y : Fin W → Bool,
      gC.eval (ket y) = ket (Function.update y ⟨t, ht⟩ (y ⟨t, ht⟩ ^^ y ⟨c, hc⟩)) := by
    intro y
    rw [eval_toPlacedGate_ket hgC ht y]
    simp [List.getD_eq_getElem?_getD, hc]
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rfl
  have hne_fin : (⟨c, hc⟩ : Fin W) ≠ ⟨t, ht⟩ := fun h => hne (congrArg Fin.val h)
  rw [hof, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  rw [eval_toPlacedGate_hadamard_ket hgH ht x, map_sum, map_sum]
  simp_rw [map_smul, hC_ket, eval_toPlacedGate_hadamard_ket hgH ht, Finset.smul_sum, smul_smul]
  have hupd_c : ∀ b : Bool, Function.update x ⟨t, ht⟩ b ⟨c, hc⟩ = x ⟨c, hc⟩ := fun b =>
    Function.update_of_ne hne_fin b x
  have hupd_t : ∀ b : Bool, Function.update x ⟨t, ht⟩ b ⟨t, ht⟩ = b := fun b =>
    Function.update_self ⟨t, ht⟩ b x
  have hupd_upd : ∀ b d : Bool,
      Function.update (Function.update x ⟨t, ht⟩ b) ⟨t, ht⟩ d = Function.update x ⟨t, ht⟩ d :=
    fun b d => by ext j; by_cases hj : j = ⟨t, ht⟩ <;> simp [hj]
  simp_rw [hupd_c, hupd_t, hupd_upd]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have hx_self : Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩) = x := Function.update_eq_self _ _
  have hs2' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq]; exact hs2
  cases hxc : x ⟨c, hc⟩ <;> cases hxt : x ⟨t, ht⟩ <;>
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true,
      Bool.not_true, Bool.not_false, hupd_t, Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_mul]
  all_goals
    ext y
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hxt] at hx_self
    rw [hx_self]
    ring_nf
    simp only [hs2']
    ring

/-- Toffoli cascade computing the conjunction of qubits `bx, bx + 1, ..., bx + B - 1` (`B ≥ 2`)
into ancilla `anc + (B - 2)` using `B - 1` clean ancillas `anc .. anc + (B - 2)`. -/
def andPrefixCodes (bx B anc : ℕ) : List GateCode :=
  (false, anc, [bx, bx + 1]) ::
    (List.range (B - 2)).map fun j => (false, anc + j + 1, [anc + j, bx + j + 2])

theorem isClassical_andPrefixCodes {W bx B anc : ℕ} (hB : 2 ≤ B)
    (hdisj : bx + B ≤ anc) (hW : anc + (B - 1) ≤ W) :
    IsClassical W (andPrefixCodes bx B anc) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩

theorem readBit_classicalRun_andPrefixCodes_outside {W bx B anc q : ℕ} (hB : 2 ≤ B)
    (hq : q < anc ∨ anc + (B - 1) ≤ q) (x : Fin W → Bool) :
    readBit (classicalRun (andPrefixCodes bx B anc) x) q = readBit x q := by
  refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) x
  rcases List.mem_cons.mp hg with rfl | hg
  · dsimp only [target_mk]; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    dsimp only [target_mk]; omega

theorem readBit_classicalRun_andPrefixCodes_top {W bx B anc : ℕ} (hB : 2 ≤ B)
    (hdisj : bx + B ≤ anc) (hW : anc + (B - 1) ≤ W) (x : Fin W → Bool)
    (hanc : ∀ t < B - 1, readBit x (anc + t) = false) :
    readBit (classicalRun (andPrefixCodes bx B anc) x) (anc + (B - 2)) =
      (List.range B).all (fun j => readBit x (bx + j)) := by
  have hstep : ∀ k ≤ B - 2,
      let gs := (false, anc, [bx, bx + 1]) ::
        (List.range k).map fun j => (false, anc + j + 1, [anc + j, bx + j + 2])
      readBit (classicalRun gs x) (anc + k) =
        (List.range (k + 2)).all (fun j => readBit x (bx + j)) ∧
      (∀ t, k < t → t < B - 1 → readBit (classicalRun gs x) (anc + t) = false) ∧
      (∀ j < B, readBit (classicalRun gs x) (bx + j) = readBit x (bx + j)) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      rw [List.range_zero, List.map_nil, classicalRun_cons, classicalRun_nil]
      refine ⟨?_, ?_, ?_⟩
      · rw [readBit_classicalStep, hanc 0 (by omega)]
        simp [List.range_succ, show anc < W by omega]
      · intro t ht htl
        rw [readBit_classicalStep, hanc t htl]
        simp only [target_mk, controls_mk, show anc + t ≠ anc by omega, false_and,
          decide_false, Bool.false_and, Bool.xor_false]
      · intro j hj
        rw [readBit_classicalStep]
        have hne : bx + j ≠ anc := by omega
        simp [hne]
    | succ k ih =>
      obtain ⟨htop, hrem, hbx⟩ := ih (by omega)
      dsimp only
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append,
        classicalRun_append, classicalRun_cons, classicalRun_nil]
      set y := classicalRun ((false, anc, [bx, bx + 1]) ::
        (List.range k).map fun j => (false, anc + j + 1, [anc + j, bx + j + 2])) x
      refine ⟨?_, ?_, ?_⟩
      · rw [readBit_classicalStep, hrem (k + 1) (by omega) (by omega)]
        simp only [target_mk, controls_mk, show anc + (k + 1) = anc + k + 1 by omega,
          show anc + k + 1 < W by omega, and_self, decide_true, Bool.true_and, Bool.false_xor,
          List.all_cons, List.all_nil, Bool.and_true]
        rw [htop, add_assoc bx k 2, hbx (k + 2) (by omega),
          show k + 1 + 2 = (k + 2) + 1 by omega]
        rw [List.range_succ (n := k + 2), List.all_append, List.all_cons, List.all_nil,
          Bool.and_true]
      · intro t ht htl
        rw [readBit_classicalStep, hrem t (by omega) htl]
        have hne : anc + t ≠ anc + k + 1 := by omega
        simp [hne]
      · intro j hj
        rw [readBit_classicalStep, hbx j hj]
        have hne : bx + j ≠ anc + k + 1 := by omega
        simp [hne]
  have h := (hstep (B - 2) le_rfl).1
  rwa [show B - 2 + 2 = B by omega] at h

/-- Multi-controlled-Z gate on qubits `bx .. bx + B - 1` and `a` (`B ≥ 2`), using `B - 1` clean
ancillas `anc .. anc + (B - 2)` and restoring all ancillas to `|0⟩`. -/
def mczBlockPlusOne (bx B a anc : ℕ) : List GateCode :=
  andPrefixCodes bx B anc ++ czCodes (anc + (B - 2)) a ++ (andPrefixCodes bx B anc).reverse

theorem wellFormed_mczBlockPlusOne {W bx B a anc : ℕ} (hB : 2 ≤ B)
    (hdisj : bx + B ≤ anc) (ha : a < anc) (hW : anc + (B - 1) ≤ W) :
    ∀ g ∈ mczBlockPlusOne bx B a anc, g.WellFormed W := by
  have hcl := isClassical_andPrefixCodes hB hdisj hW
  have hcz := wellFormed_czCodes (W := W) (c := anc + (B - 2)) (t := a)
    (by omega) (by omega) (by omega)
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · exact (hcl g hg).2
    · exact hcz g hg
  · exact (isClassical_reverse hcl g hg).2

theorem eval_mczBlockPlusOne_ket {W bx B a anc : ℕ} (hB : 2 ≤ B)
    (hdisj : bx + B ≤ anc) (ha : a < anc) (hW : anc + (B - 1) ≤ W)
    (x : Fin W → Bool) (hanc : ∀ t < B - 1, readBit x (anc + t) = false) :
    Circuit.eval (Circuit.ofCodes W (mczBlockPlusOne bx B a anc)) (ket x) =
      (if (List.range B).all (fun j => readBit x (bx + j)) && readBit x a then (-1 : ℂ) else 1) •
        ket x := by
  have hcl := isClassical_andPrefixCodes hB hdisj hW
  unfold mczBlockPlusOne
  rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Cslib.Quantum.Circuit.eval_append,
    Cslib.Quantum.Circuit.eval_append, Circuit.eval_ofCodes_ket hcl x]
  set y := classicalRun (andPrefixCodes bx B anc) x
  have hc : anc + (B - 2) < W := by omega
  have ht : a < W := by omega
  rw [eval_czCodes_ket hc ht (by omega) y, map_smul,
    Circuit.eval_ofCodes_ket (isClassical_reverse hcl) y]
  have hun : classicalRun (andPrefixCodes bx B anc).reverse y = x := by
    rw [classicalRun_reverse, classicalUnrun_classicalRun hcl]
  rw [hun]
  have hy_top : y ⟨anc + (B - 2), hc⟩ = (List.range B).all (fun j => readBit x (bx + j)) := by
    rw [← readBit_of_lt y hc]
    exact readBit_classicalRun_andPrefixCodes_top hB hdisj hW x hanc
  have hy_a : y ⟨a, ht⟩ = readBit x a := by
    rw [← readBit_of_lt y ht]
    exact readBit_classicalRun_andPrefixCodes_outside (bx := bx) (B := B) (anc := anc) hB
      (Or.inl ha) x
  rw [hy_top, hy_a]

/-! ### 3. Block swaps, bit-string XOR initialization, and Pauli-X layers -/

/-- Swap contiguous blocks `[a, a + len)` and `[b, b + len)` qubit-by-qubit. -/
def swapBlockCodes (a b len : ℕ) : List GateCode :=
  (List.range len).flatMap fun j => swapWireCodes (a + j) (b + j)

theorem isClassical_swapBlockCodes {W a b len : ℕ} (hab : a + len ≤ b) (hW : b + len ≤ W) :
    IsClassical W (swapBlockCodes a b len) := by
  refine IsClassical.flatMap fun j hj => ?_
  have hj' := List.mem_range.mp hj
  exact isClassical_swapWireCodes (by omega) (by omega) (by omega)

theorem readBit_classicalRun_swapBlockCodes {W a b len : ℕ} (hab : a + len ≤ b)
    (hW : b + len ≤ W) (x : Fin W → Bool) (q : ℕ) :
    readBit (classicalRun (swapBlockCodes a b len) x) q =
      if a ≤ q ∧ q < a + len then readBit x (b + (q - a))
      else if b ≤ q ∧ q < b + len then readBit x (a + (q - b))
      else readBit x q := by
  induction len generalizing x q with
  | zero =>
    simp only [swapBlockCodes, List.range_zero, List.flatMap_nil, classicalRun_nil, add_zero]
    split_ifs <;> first | rfl | omega
  | succ len ih =>
    rw [swapBlockCodes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      classicalRun_append]
    change readBit (classicalRun (swapWireCodes (a + len) (b + len))
      (classicalRun (swapBlockCodes a b len) x)) q = _
    set y := classicalRun (swapBlockCodes a b len) x
    have hy : ∀ r, readBit y r =
        if a ≤ r ∧ r < a + len then readBit x (b + (r - a))
        else if b ≤ r ∧ r < b + len then readBit x (a + (r - b))
        else readBit x r := fun r => ih (by omega) (by omega) x r
    by_cases hqa : q = a + len
    · subst hqa
      rw [readBit_classicalRun_swapWireCodes (by omega) (by omega) (by omega), hy (b + len)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · by_cases hqb : q = b + len
      · subst hqb
        have hswap_symm : readBit (classicalRun (swapWireCodes (a + len) (b + len)) y) (b + len) =
            readBit y (a + len) := by
          have hne_ba : b + len ≠ a + len := by omega
          have h1 : a + len < W := by omega
          have h2 : b + len < W := by omega
          simp only [swapWireCodes, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
            target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, h1, h2, and_true,
            hne_ba, decide_true, decide_false, Bool.false_and, Bool.true_and,
            Bool.xor_false]
          cases readBit y (a + len) <;> cases readBit y (b + len) <;> rfl
        rw [hswap_symm, hy (a + len)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        congr 1; omega
      · rw [readBit_classicalRun_swapWireCodes_of_ne hqa hqb, hy q]
        have hiff1 : (a ≤ q ∧ q < a + len) ↔ (a ≤ q ∧ q < a + (len + 1)) := by omega
        have hiff2 : (b ≤ q ∧ q < b + len) ↔ (b ≤ q ∧ q < b + (len + 1)) := by omega
        simp [hiff1, hiff2]

/-- Apply NOT gates on positions `offset + j` where `bits[j] = true`. -/
def setBitsCodes (offset : ℕ) (bits : List Bool) : List GateCode :=
  bits.zipIdx.flatMap fun p => if p.1 then [(false, offset + p.2, [])] else []

theorem isClassical_setBitsCodes {W offset : ℕ} {bits : List Bool}
    (hW : offset + bits.length ≤ W) :
    IsClassical W (setBitsCodes offset bits) := by
  refine IsClassical.flatMap fun p hp => ?_
  have hp2 : p.2 < bits.length := by simpa using (List.mem_zipIdx hp).2.1
  split_ifs
  · intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp, by simp, by simp; omega⟩
  · intro g hg; simp at hg

theorem readBit_classicalRun_setBitsCodes {W offset : ℕ} {bits : List Bool}
    (hW : offset + bits.length ≤ W) (x : Fin W → Bool) (q : ℕ) :
    readBit (classicalRun (setBitsCodes offset bits) x) q =
      if offset ≤ q ∧ q < offset + bits.length then
        readBit x q ^^ bits.getD (q - offset) false
      else readBit x q := by
  induction bits using List.reverseRecOn generalizing x with
  | nil => simp [setBitsCodes]
  | append_singleton bs b ih =>
    simp only [List.length_append, List.length_singleton] at hW ⊢
    rw [setBitsCodes, List.zipIdx_append, zero_add, List.flatMap_append, classicalRun_append]
    change readBit (classicalRun ([(b, bs.length)].flatMap fun p =>
      if p.1 then [(false, offset + p.2, [])] else [])
      (classicalRun (setBitsCodes offset bs) x)) q = _
    set y := classicalRun (setBitsCodes offset bs) x
    have hy : readBit y q =
        if offset ≤ q ∧ q < offset + bs.length then
          readBit x q ^^ bs.getD (q - offset) false
        else readBit x q := ih (by omega) x
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hql : q = offset + bs.length
    · subst hql
      have hy0 : readBit y (offset + bs.length) = readBit x (offset + bs.length) := by
        rw [hy]; simp
      have hget : (bs ++ [b]).getD (offset + bs.length - offset) false = b := by
        rw [Nat.add_sub_cancel_left]
        simp [List.getD_eq_getElem?_getD]
      have hcond : offset ≤ offset + bs.length ∧ offset + bs.length < offset + (bs.length + 1) := by
        omega
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, classicalRun_nil, hy0, hcond, hget,
          Bool.xor_false, and_self]
      · simp only [↓reduceIte, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
          target_mk, controls_mk, List.all_nil, show offset + bs.length < W by omega, and_self,
          decide_true, Bool.true_and, hy0, hcond, hget]
    · have hne : ∀ c : Bool, readBit (classicalRun
          (if c then [(false, offset + bs.length, [])] else []) y) q = readBit y q := by
        intro c
        cases c
        · simp
        · simp [readBit_classicalStep, hql]
      rw [hne b, hy]
      have hiff : (offset ≤ q ∧ q < offset + bs.length) ↔
          (offset ≤ q ∧ q < offset + (bs.length + 1)) := by omega
      by_cases hq : offset ≤ q ∧ q < offset + bs.length
      · rw [ite_eq_left hq, ite_eq_left (hiff.mp hq)]
        have hlt : q - offset < bs.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      · rw [ite_eq_right hq, ite_eq_right (mt hiff.mpr hq)]

/-- Apply NOT gates to every qubit in `[offset, offset + len)`. -/
def xLayerCodes (offset len : ℕ) : List GateCode :=
  (List.range len).map fun j => (false, offset + j, [])

theorem isClassical_xLayerCodes {W offset len : ℕ} (hW : offset + len ≤ W) :
    IsClassical W (xLayerCodes offset len) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  have hj' := List.mem_range.mp hj
  exact ⟨rfl, by simp, by simp, by simp; omega⟩

theorem readBit_classicalRun_xLayerCodes {W offset len : ℕ} (hW : offset + len ≤ W)
    (x : Fin W → Bool) (q : ℕ) :
    readBit (classicalRun (xLayerCodes offset len) x) q =
      if offset ≤ q ∧ q < offset + len then !readBit x q else readBit x q := by
  induction len generalizing x with
  | zero => simp [xLayerCodes]
  | succ len ih =>
    rw [xLayerCodes, List.range_succ, List.map_append, List.map_singleton, classicalRun_append]
    change readBit (classicalRun [(false, offset + len, [])]
      (classicalRun (xLayerCodes offset len) x)) q = _
    rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep, ih (by omega) x]
    by_cases hql : q = offset + len
    · subst hql
      simp [show offset + len < W by omega]
    · have hiff : (offset ≤ q ∧ q < offset + len) ↔
          (offset ≤ q ∧ q < offset + (len + 1)) := by omega
      simp [hql, hiff]

/-! ### 4. General Hadamard layer action on arbitrary computational-basis states -/

private theorem dotProduct_snoc_bool {p : ℕ} (a b : Fin p → Bool) (x y : Bool) :
    (Fin.snoc a x ⬝ᵥ Fin.snoc b y : Bool) = ((a ⬝ᵥ b) ^^ (x && y)) := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

/-- **Hadamard layer on an arbitrary computational-basis state**:
`H^{⊗p} |X⟩ = 2^{-p/2} ∑_r (-1)^{⟨X|_{[o, o+p)}, r⟩} |glue (blockEmb o h) r X⟩`. -/
theorem eval_hadamardCodes_ket_any {W o p : ℕ} (h : o + p ≤ W) (X : Fin W → Bool) :
    Circuit.eval (Circuit.ofCodes W (hadamardCodes o p)) (ket X) =
      ∑ r : Fin p → Bool,
        ((if (X ∘ blockEmb o h) ⬝ᵥ r then (-1 : ℂ) else 1) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p) • ket (glue (blockEmb o h) r X) := by
  induction p with
  | zero =>
    have hg (r : Fin 0 → Bool) : glue (blockEmb o h) r X = X := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h => by omega
    simp [hadamardCodes, hg, dotProduct]
  | succ p ih =>
    have h' : o + p ≤ W := by omega
    have ht : o + p < W := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Cslib.Quantum.Circuit.eval_append]
    rw [show (List.range p).map (fun j => ((true, o + j, []) : GateCode)) = hadamardCodes o p
      from rfl, ih h']
    obtain ⟨g, hg⟩ : ∃ g, toPlacedGate? W (true, o + p, []) = some g :=
      Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
    have hC : Circuit.ofCodes W [(true, o + p, [])] = [g] := by
      simp [Circuit.ofCodes, hg]
    simp only [List.map_cons, List.map_nil, hC, map_sum, map_smul, Circuit.eval_cons,
      Circuit.eval_nil, eval_toPlacedGate_hadamard_ket hg ht]
    have hlast (r : Fin p → Bool) : glue (blockEmb o h') r X ⟨o + p, ht⟩ = X ⟨o + p, ht⟩ := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp)]
    have hupd (r : Fin p → Bool) (c : Bool) :
        Function.update (glue (blockEmb o h') r X) ⟨o + p, ht⟩ c =
          glue (blockEmb o h) (Fin.snoc r c) X := by
      funext i
      by_cases hi : (i : ℕ) = o + p
      · rw [show i = ⟨o + p, ht⟩ from Fin.ext hi, Function.update_self, glue_blockEmb_apply,
          dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [Function.update_of_ne (fun h => hi (congrArg Fin.val h)), glue_blockEmb_apply,
          glue_blockEmb_apply]
        by_cases hi' : o ≤ (i : ℕ) ∧ (i : ℕ) < o + p
        · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩]
          rw [show (⟨i - o, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨i - o, by omega⟩ from rfl,
            Fin.snoc_castSucc]
        · rw [dite_eq_right hi', dite_eq_right (by omega)]
    have hX_snoc : X ∘ blockEmb o h = Fin.snoc (X ∘ blockEmb o h') (X ⟨o + p, ht⟩) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Function.comp_apply, Fin.snoc_last]
        congr 1; apply Fin.ext; simp [add_comm]
      · intro j
        simp only [Function.comp_apply, Fin.snoc_castSucc]
        congr 1
    simp only [hlast, hupd, Finset.smul_sum, smul_smul]
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [Fin.snocEquiv_apply, hX_snoc, dotProduct_snoc_bool, pow_succ]
    cases ((X ∘ blockEmb o h') ⬝ᵥ c) <;> cases (X ⟨o + p, ht⟩ && r) <;> simp

/-! ### 5. Clean-ancilla reversible XOR compilation of De Morgan circuits -/

/-- Compile a De Morgan Boolean circuit `code` on `inLen` inputs into a clean-ancilla classical
reversible gate sequence that XORs `C(x)` from `[inStart, inStart + inLen)` into
`[outStart, outStart + code.2.length)` while restoring all ancillas in
`[ancStart, ancStart + inLen + code.1.length]` to `0`. -/
def reversibleXorCodes (inStart outStart ancStart inLen : ℕ)
    (code : List (Op × List ℕ) × List ℕ) : List GateCode :=
  let copyIn : List GateCode :=
    (List.range inLen).map fun j => (false, ancStart + j, [inStart + j])
  let z := inLen + code.1.length
  let fwd : List GateCode := (Reversible.codes inLen z code.1).map (GateCode.shift ancStart)
  let xorOut : List GateCode :=
    code.2.zipIdx.map fun p => (false, outStart + p.2, [ancStart + Reversible.outQubit z p.1])
  copyIn ++ fwd ++ xorOut ++ fwd.reverse ++ copyIn.reverse

theorem isClassical_reversibleXorCodes {W inStart outStart ancStart inLen : ℕ}
    {code : List (Op × List ℕ) × List ℕ}
    (hin_anc : inStart + inLen ≤ ancStart)
    (hout_anc : outStart + code.2.length ≤ ancStart)
    (hW : ancStart + inLen + code.1.length + 1 ≤ W) :
    IsClassical W (reversibleXorCodes inStart outStart ancStart inLen code) := by
  let copyIn : List GateCode :=
    (List.range inLen).map fun j => (false, ancStart + j, [inStart + j])
  let z := inLen + code.1.length
  let fwd : List GateCode := (Reversible.codes inLen z code.1).map (GateCode.shift ancStart)
  let xorOut : List GateCode :=
    code.2.zipIdx.map fun p => (false, outStart + p.2, [ancStart + Reversible.outQubit z p.1])
  have hcopy : IsClassical W copyIn := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  have hfwd : IsClassical W fwd := by
    have hbase := isClassical_codes (W := z + 1) (n := inLen) (z := z) (gates := code.1)
      le_rfl (by omega)
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hbase c hc).1, GateCode.WellFormed.shift (m := z + 1) (N := W) (o := ancStart)
      (by omega) (hbase c hc).2⟩
  have hxor : IsClassical W xorOut := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    have hp2 : p.2 < code.2.length := by simpa using (List.mem_zipIdx hp).2.1
    have ho : Reversible.outQubit z p.1 ≤ z := by unfold Reversible.outQubit; omega
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  unfold reversibleXorCodes
  exact IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨IsClassical.append.mpr
    ⟨IsClassical.append.mpr ⟨hcopy, hfwd⟩, hxor⟩, isClassical_reverse hfwd⟩,
    isClassical_reverse hcopy⟩

private theorem classicalRun_map_shift {W m o : ℕ} (h : o + m ≤ W) {gs : List GateCode}
    (hgs : IsClassical m gs) (X : Fin W → Bool) :
    classicalRun (gs.map (GateCode.shift o)) X =
      glue (blockEmb o h) (classicalRun gs (X ∘ blockEmb o h)) X := by
  have hgs_wf : ∀ g ∈ gs, g.WellFormed m := fun g hg => (hgs g hg).2
  have hsh : IsClassical W (gs.map (GateCode.shift o)) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hgs c hc).1, GateCode.WellFormed.shift h (hgs c hc).2⟩
  have hket : ket (classicalRun (gs.map (GateCode.shift o)) X) =
      ket (glue (blockEmb o h) (classicalRun gs (X ∘ blockEmb o h)) X) := by
    rw [← Circuit.eval_ofCodes_ket hsh X, Circuit.ofCodes_map_shift h hgs_wf]
    ext y
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, ← Circuit.eval_ket_apply,
      Circuit.eval_ofCodes_ket hgs, ket_apply, ket_apply]
    by_cases hagree : AgreeOff (blockEmb o h) y X
    · rw [ite_eq_left hagree]
      have hiff : y ∘ blockEmb o h = classicalRun gs (X ∘ blockEmb o h) ↔
          y = glue (blockEmb o h) (classicalRun gs (X ∘ blockEmb o h)) X := by
        constructor
        · intro heq
          rw [← glue_comp_of_agreeOff hagree, heq]
        · intro heq
          rw [heq, glue_comp]
      simp [hiff]
    · rw [ite_eq_right hagree]
      have hne : y ≠ glue (blockEmb o h) (classicalRun gs (X ∘ blockEmb o h)) X := fun heq =>
        hagree (heq ▸ agreeOff_glue _ _ _)
      simp [hne]
  by_contra hne
  have hval := congrArg (fun v : Qubits W => v.ofLp (classicalRun (gs.map (GateCode.shift o)) X))
    hket
  simp [ket_apply, hne] at hval

/-- **Clean-ancilla reversible XOR evaluation**: given a typed De Morgan circuit `C` on `inLen`
inputs and `outLen` outputs, `reversibleXorCodes` XORs `C.eval interpretation (X|_{in})` into
`[outStart, outStart + outLen)` and leaves every other qubit (including inputs and clean ancillas)
unchanged. -/
theorem readBit_classicalRun_reversibleXorCodes {W inStart outStart ancStart inLen outLen : ℕ}
    (C : Circuits.Circuit Boolean.signature inLen outLen)
    (hin_anc : inStart + inLen ≤ ancStart)
    (hout_anc : outStart + outLen ≤ ancStart)
    (hdisj : inStart + inLen ≤ outStart ∨ outStart + outLen ≤ inStart)
    (hW : ancStart + inLen + C.code.1.length + 1 ≤ W)
    (X : Fin W → Bool)
    (hanc : ∀ t ≤ inLen + C.code.1.length, readBit X (ancStart + t) = false)
    (q : ℕ) :
    readBit (classicalRun (reversibleXorCodes inStart outStart ancStart inLen C.code) X) q =
      if h : outStart ≤ q ∧ q < outStart + outLen then
        readBit X q ^^
          C.eval interpretation (fun i : Fin inLen => readBit X (inStart + i.val))
            ⟨q - outStart, by omega⟩
      else readBit X q := by
  have hclen : C.code.2.length = outLen := by simp [Circuit.code]
  let copyIn : List GateCode :=
    (List.range inLen).map fun j => (false, ancStart + j, [inStart + j])
  let z := inLen + C.code.1.length
  let fwd : List GateCode := (Reversible.codes inLen z C.code.1).map (GateCode.shift ancStart)
  let xorOut : List GateCode :=
    C.code.2.zipIdx.map fun p => (false, outStart + p.2, [ancStart + Reversible.outQubit z p.1])
  have hcopy_cl : IsClassical W copyIn := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj' := List.mem_range.mp hj
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  have hbase_cl : IsClassical (z + 1) (Reversible.codes inLen z C.code.1) :=
    isClassical_codes le_rfl (by omega)
  have hfwd_cl : IsClassical W fwd := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    exact ⟨(hbase_cl c hc).1, GateCode.WellFormed.shift (by omega) (hbase_cl c hc).2⟩
  -- Step 1: Analyze `X₁ = classicalRun copyIn X`.
  set X₁ := classicalRun copyIn X
  have hX₁ : ∀ r, readBit X₁ r =
      if ancStart ≤ r ∧ r < ancStart + inLen then readBit X (inStart + (r - ancStart))
      else readBit X r := by
    intro r
    have hlt : ∀ g ∈ copyIn, target g < W := fun g hg => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have hj' := List.mem_range.mp hj; dsimp only [target_mk]; omega
    have hnd : (copyIn.map target).Nodup := by
      rw [List.map_map]
      exact List.nodup_range.map fun a b h => by dsimp at h; omega
    have hread : ∀ g ∈ copyIn, ∀ g' ∈ copyIn, target g ∉ controls g' := by
      intro g hg g' hg'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg'
      have := List.mem_range.mp hj; have := List.mem_range.mp hj'
      simp only [target_mk, controls_mk, List.mem_cons, List.not_mem_nil, or_false]; omega
    by_cases hr : ancStart ≤ r ∧ r < ancStart + inLen
    · rw [ite_eq_left hr]
      have hmem : ((false, r, [inStart + (r - ancStart)]) : GateCode) ∈ copyIn :=
        List.mem_map.mpr ⟨r - ancStart, List.mem_range.mpr (by omega), by
          simp [Nat.add_sub_cancel' hr.1]⟩
      have h := readBit_classicalRun_of_mem hlt hnd hread X hmem
      have hr0 : readBit X r = false := by
        simpa [Nat.add_sub_cancel' hr.1] using hanc (r - ancStart) (by omega)
      simpa [hr0] using h
    · rw [ite_eq_right hr]
      refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have := List.mem_range.mp hj; dsimp only [target_mk]; omega
  -- Step 2: Analyze `X₂ = classicalRun fwd X₁`.
  set X₂ := classicalRun fwd X₁
  let inp : BitString inLen := fun i => readBit X (inStart + i.val)
  have hX₂_blk : X₂ = glue (blockEmb ancStart (by omega : ancStart + (z + 1) ≤ W))
      (classicalRun (Reversible.codes inLen z C.code.1) (X₁ ∘ blockEmb ancStart (by omega))) X₁ :=
    classicalRun_map_shift (by omega) hbase_cl X₁
  have hX₂_wire : ∀ p ≤ z,
      readBit X₂ (ancStart + p) =
        (evalCode interpretation false (List.ofFn inp) C.code.1).getD p false := by
    intro p hp
    have hX₁_block : ∀ r, readBit (X₁ ∘ blockEmb ancStart (by omega : ancStart + (z + 1) ≤ W)) r =
        (List.ofFn inp).getD r false := by
      intro r
      by_cases hr : r < z + 1
      · rw [readBit_of_lt _ hr, Function.comp_apply]
        have hblk : X₁ (blockEmb ancStart (by omega : ancStart + (z + 1) ≤ W) ⟨r, hr⟩) =
            readBit X₁ (ancStart + r) := by
          rw [readBit_of_lt X₁ (by omega : ancStart + r < W)]
          congr 1; apply Fin.ext; simp [add_comm]
        rw [hblk, hX₁]
        by_cases hri : r < inLen
        · rw [ite_eq_left (by omega)]
          simp [inp, List.getD_eq_getElem?_getD, hri]
        · rw [ite_eq_right (by omega), hanc r (by omega),
            List.getD_eq_default _ _ (by simp; omega)]
      · rw [readBit_of_le _ (not_lt.mp hr), List.getD_eq_default _ _ (by simp; omega)]
    have hcode := readBit_classicalRun_codes (W := z + 1) (n := inLen) (z := z)
      (gates := C.code.1) le_rfl (by omega) (xs := List.ofFn inp) List.length_ofFn hX₁_block p
    rw [hX₂_blk, readBit_of_lt _ (by omega : ancStart + p < W), glue_blockEmb_apply,
      dite_eq_left (by simp; omega)]
    simpa [readBit_of_lt _ (by omega : p < z + 1)] using hcode
  have hX₂_out : ∀ r, r < ancStart ∨ ancStart + (z + 1) ≤ r → readBit X₂ r = readBit X r := by
    intro r hr
    have hnot : ∀ g ∈ fwd, target g ≠ r := by
      intro g hg
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      rcases c with ⟨_ | _, t, cs⟩
      · have ht := (hbase_cl _ hc).2.2.2 t (List.mem_cons_self ..)
        dsimp only [GateCode.shift, target_mk]; omega
      · exact absurd (hbase_cl _ hc).1 (by simp)
    rw [readBit_classicalRun_of_forall_ne hnot X₁, hX₁, ite_eq_right (by omega)]
  -- Step 3: Analyze `X₃ = classicalRun xorOut X₂`.
  set X₃ := classicalRun xorOut X₂
  have hX₃ : ∀ r, readBit X₃ r =
      if h : outStart ≤ r ∧ r < outStart + outLen then
        readBit X r ^^ C.eval interpretation inp ⟨r - outStart, by omega⟩
      else readBit X₂ r := by
    intro r
    have hlt : ∀ g ∈ xorOut, target g < W := fun g hg => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      have := (List.mem_zipIdx hp).2.1; dsimp only [target_mk]; omega
    have hnd : (xorOut.map target).Nodup := by
      rw [List.map_map]
      have hsnd : C.code.2.zipIdx.map Prod.snd = List.range C.code.2.length :=
        List.ext_getElem (by simp) fun i hi _ => by simp
      have hnd_snd : (C.code.2.zipIdx.map Prod.snd).Nodup := by
        rw [hsnd]; exact List.nodup_range
      have hcomp : ((target ∘ fun p : ℕ × ℕ =>
          ((false, outStart + p.2, [ancStart + Reversible.outQubit z p.1]) : GateCode))) =
          (fun j => outStart + j) ∘ Prod.snd := rfl
      rw [hcomp, ← List.map_map]
      exact hnd_snd.map fun a b h => by omega
    have hread : ∀ g ∈ xorOut, ∀ g' ∈ xorOut, target g ∉ controls g' := by
      intro g hg g' hg'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hg'
      have := (List.mem_zipIdx hp).2.1
      simp only [target_mk, controls_mk, List.mem_cons, List.not_mem_nil, or_false]; omega
    by_cases hr : outStart ≤ r ∧ r < outStart + outLen
    · rw [dite_eq_left hr]
      have hj_lt : r - outStart < C.code.2.length := by omega
      have hmem : ((false, r, [ancStart + Reversible.outQubit z (C.code.2.getD (r - outStart) 0)]) :
          GateCode) ∈ xorOut := by
        refine List.mem_map.mpr ⟨(C.code.2[r - outStart], r - outStart),
          List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj_lt), ?_⟩
        simp [List.getD_eq_getElem?_getD, hj_lt, Nat.add_sub_cancel' hr.1]
      have h := readBit_classicalRun_of_mem hlt hnd hread X₂ hmem
      have hX₂r : readBit X₂ r = readBit X r := hX₂_out r (Or.inl (by omega))
      have hout_val : C.code.2.getD (r - outStart) 0 =
          (C.outputs ⟨r - outStart, by omega⟩).toNat := by
        simp [Circuit.code, List.getD_eq_getElem?_getD, show r - outStart < outLen by omega]
      have hout_le : (C.outputs ⟨r - outStart, by omega⟩).toNat ≤ z := by
        have hlt_o := (C.outputs ⟨r - outStart, by omega⟩).toNat_lt
        have hc1 : C.code.1.length = C.size := Circuit.length_code_fst C
        dsimp only [z]; omega
      have hwire := hX₂_wire (C.outputs ⟨r - outStart, by omega⟩).toNat hout_le
      simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hX₂r,
        hout_val, Reversible.outQubit, min_eq_right hout_le, hwire] at h
      rw [Circuit.eval_eq_evalOutput]
      exact h
    · rw [dite_eq_right hr]
      refine readBit_classicalRun_of_forall_ne (fun g hg => ?_) X₂
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      have := (List.mem_zipIdx hp).2.1; dsimp only [target_mk]; omega
  -- Step 4: Show `uncomp = fwd.reverse ++ copyIn.reverse` commutes with the diff on `outStart`!
  have hstep_comm : ∀ (gs : List GateCode),
      (∀ g ∈ gs, ∀ j < outLen, target g ≠ outStart + j ∧ outStart + j ∉ controls g) →
      ∀ (Y₁ Y₂ : Fin W → Bool),
        (∀ r, (¬(outStart ≤ r ∧ r < outStart + outLen)) → readBit Y₁ r = readBit Y₂ r) →
        ∀ r, (¬(outStart ≤ r ∧ r < outStart + outLen)) →
          readBit (classicalRun gs Y₁) r = readBit (classicalRun gs Y₂) r := by
    intro gs hgs
    induction gs with
    | nil => intro Y₁ Y₂ hY r hr; exact hY r hr
    | cons g gs ih =>
      intro Y₁ Y₂ hY r hr
      rw [classicalRun_cons, classicalRun_cons]
      refine ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _ _ (fun p hp => ?_) r hr
      rw [readBit_classicalStep, readBit_classicalStep, hY p hp]
      have hctrl : g.controls.all (readBit Y₁) = g.controls.all (readBit Y₂) := by
        have hall : ∀ (cs : List ℕ), (∀ c ∈ cs, readBit Y₁ c = readBit Y₂ c) →
            cs.all (readBit Y₁) = cs.all (readBit Y₂) := by
          intro cs hcs
          induction cs with
          | nil => rfl
          | cons c cs ihc =>
            simp [hcs c (List.mem_cons_self ..),
              ihc fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')]
        refine hall _ fun c hc => ?_
        have hnot_out : ¬(outStart ≤ c ∧ c < outStart + outLen) := by
          intro hco
          have := (hgs g (List.mem_cons_self ..) (c - outStart) (by omega)).2
          rw [Nat.add_sub_cancel' hco.1] at this
          exact this hc
        exact hY c hnot_out
      rw [hctrl]
  have huncomp_disj : ∀ g ∈ fwd.reverse ++ copyIn.reverse, ∀ j < outLen,
      target g ≠ outStart + j ∧ outStart + j ∉ controls g := by
    intro g hg j hj
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
      refine ⟨by dsimp [GateCode.shift, target_mk]; omega, fun hmem => ?_⟩
      obtain ⟨k, _, hk⟩ := List.mem_map.mp hmem
      omega
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
      have hk' := List.mem_range.mp hk
      refine ⟨by dsimp [target_mk]; omega, ?_⟩
      simp only [controls_mk, List.mem_cons, List.not_mem_nil, or_false]; omega
  unfold reversibleXorCodes
  rw [classicalRun_append, classicalRun_append, classicalRun_append, classicalRun_append]
  change readBit (classicalRun copyIn.reverse (classicalRun fwd.reverse X₃)) q = _
  rw [← classicalRun_append]
  by_cases hq : outStart ≤ q ∧ q < outStart + outLen
  · rw [dite_eq_left hq]
    have hnot : ∀ g ∈ fwd.reverse ++ copyIn.reverse, target g ≠ q := fun g hg => by
      have := (huncomp_disj g hg (q - outStart) (by omega)).1
      rwa [Nat.add_sub_cancel' hq.1] at this
    rw [readBit_classicalRun_of_forall_ne hnot X₃, hX₃ q, dite_eq_left hq]
  · rw [dite_eq_right hq]
    have heq_run := hstep_comm (fwd.reverse ++ copyIn.reverse) huncomp_disj X₃ X₂
      (fun r hr => by rw [hX₃ r, dite_eq_right hr]) q hq
    rw [heq_run, classicalRun_append, classicalRun_reverse, classicalRun_reverse,
      classicalUnrun_classicalRun hfwd_cl, classicalUnrun_classicalRun hcopy_cl]

/-! ### 6. Polynomial-time generation certificates -/

@[fun_prop]
theorem computableInPolyTime_liftGate :
    ComputableInPolyTime liftGate encGateCode encOracleGateCode := by
  unfold liftGate
  exact OracleGateCode.computableInPolyTime_gate ((const false).prod id')

@[fun_prop]
theorem computableInPolyTime_liftCodes :
    ComputableInPolyTime liftCodes (encList encGateCode) (encList encOracleGateCode) :=
  map computableInPolyTime_liftGate

@[fun_prop]
theorem computableInPolyTime_czCodes :
    ComputableInPolyTime (fun p : ℕ × ℕ => czCodes p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  unfold czCodes
  fun_prop

@[fun_prop]
theorem computableInPolyTime_andPrefixCodes :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => andPrefixCodes p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList encGateCode) := by
  unfold andPrefixCodes
  fun_prop

@[fun_prop]
theorem computableInPolyTime_mczBlockPlusOne :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => mczBlockPlusOne p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encList encGateCode) := by
  unfold mczBlockPlusOne
  fun_prop

@[fun_prop]
theorem computableInPolyTime_swapBlockCodes :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => swapBlockCodes p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) (encList encGateCode) := by
  unfold swapBlockCodes swapWireCodes
  fun_prop

@[fun_prop]
theorem computableInPolyTime_setBitsCodes :
    ComputableInPolyTime (fun p : ℕ × List Bool => setBitsCodes p.1 p.2)
      (encPair encUnary encBits) (encList encGateCode) := by
  have hzip : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.zipIdx)
      (encPair encUnary encBits) (encList (encPair encBool encUnary)) :=
    (zipIdx encBool).comp (bitsToList.comp (snd encUnary encBits))
  have hbody : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × (Bool × ℕ) =>
        if q.2.1 then [((false, q.1.1 + q.2.2, []) : GateCode)] else [])
      (encPair (encPair encUnary encBits) (encPair encBool encUnary)) (encList encGateCode) := by
    fun_prop
  exact (flatMapWithInput (encB := encGateCode)
    (f := fun (p : ℕ × List Bool) (q : Bool × ℕ) =>
      if q.1 then [((false, p.1 + q.2, []) : GateCode)] else [])
    hzip hbody).of_enc_eq fun p => by
    simp only [setBitsCodes]

@[fun_prop]
theorem computableInPolyTime_xLayerCodes :
    ComputableInPolyTime (fun p : ℕ × ℕ => xLayerCodes p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
  unfold xLayerCodes
  fun_prop

@[fun_prop]
theorem computableInPolyTime_reversibleXorCodes :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) =>
        reversibleXorCodes p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        Cslib.Circuits.Boolean.encCode)
      (encList encGateCode) := by
  have hcopy : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) =>
        (List.range p.1.2.2.2).map fun j => ((false, p.1.2.2.1 + j, [p.1.1 + j]) : GateCode))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        Cslib.Circuits.Boolean.encCode)
      (encList encGateCode) := by
    fun_prop
  have hz : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) => p.1.2.2.2 + p.2.1.length)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        Cslib.Circuits.Boolean.encCode)
      encUnary := by
    fun_prop
  have hcodes := Reversible.computableInPolyTime_codes
    (n := fun p : (ℕ × ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) => p.1.2.2.2)
    (z := fun p => p.1.2.2.2 + p.2.1.length)
    (gates := fun p => p.2.1) (by fun_prop) hz (by fun_prop)
  have hshift : ComputableInPolyTime
      (fun q : ℕ × GateCode => q.2.shift q.1)
      (encPair encUnary encGateCode) encGateCode := by
    unfold GateCode.shift
    fun_prop
  have hfwd : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) =>
        (Reversible.codes p.1.2.2.2 (p.1.2.2.2 + p.2.1.length) p.2.1).map
          (GateCode.shift p.1.2.2.1))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        Cslib.Circuits.Boolean.encCode)
      (encList encGateCode) :=
    mapWith hshift (by fun_prop) hcodes
  have hzip_out : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) => p.2.2.zipIdx)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        Cslib.Circuits.Boolean.encCode)
      (encList (encPair encNat encUnary)) :=
    (zipIdx encNat).comp ((snd _ _).comp (snd _ _))
  have hxor_body : ComputableInPolyTime
      (fun r : ((ℕ × ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ)) × (ℕ × ℕ) =>
        ((false, r.1.1.2.1 + r.2.2,
          [r.1.1.2.2.1 + min (r.1.1.2.2.2 + r.1.2.1.length) r.2.1]) : GateCode))
      (encPair (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        Cslib.Circuits.Boolean.encCode) (encPair encNat encUnary))
      encGateCode := by
    fun_prop
  have hxor : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) =>
        p.2.2.zipIdx.map fun q =>
          ((false, p.1.2.1 + q.2,
            [p.1.2.2.1 + Reversible.outQubit (p.1.2.2.2 + p.2.1.length) q.1]) : GateCode))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        Cslib.Circuits.Boolean.encCode)
      (encList encGateCode) :=
    (mapWithInput (encB := encGateCode)
      (f := fun (p : (ℕ × ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ)) (q : ℕ × ℕ) =>
        ((false, p.1.2.1 + q.2,
          [p.1.2.2.1 + min (p.1.2.2.2 + p.2.1.length) q.1]) : GateCode))
      hzip_out hxor_body).of_enc_eq fun p => by
      simp only [Reversible.outQubit]
  have hfwd_rev := listReverseWithInput hfwd
  have hcopy_rev := listReverseWithInput hcopy
  exact (listAppend' (listAppend' (listAppend' (listAppend' hcopy hfwd) hxor) hfwd_rev)
    hcopy_rev).of_enc_eq fun p => by
    simp only [reversibleXorCodes]


end CslibFrontier.Quantum.Reversible
