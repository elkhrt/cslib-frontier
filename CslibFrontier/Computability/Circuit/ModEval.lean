module

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Circuit.Encoding.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-Time Modular Evaluation of Integer Arithmetic Circuits

This module defines a canonical binary encoding for integer arithmetic circuits over
`Cslib.Circuits.arithSignature ℤ` and implements deterministic polynomial-time evaluation of such
circuits modulo an arbitrary modulus `p : ℕ`.

## Main definitions

* `CslibFrontier.Computability.Circuit.ModEval.encArithOpInt`: binary encoding of `ArithOp ℤ`.
* `CslibFrontier.Computability.Circuit.ModEval.encIntArithCircuit`: binary encoding of
  single-output integer arithmetic circuits.
* `CslibFrontier.Computability.Circuit.ModEval.intModNat`: canonical unsigned residue in `[0, p)`
  of an integer `c : ℤ` modulo `p : ℕ`.
* `CslibFrontier.Computability.Circuit.ModEval.evalArithGateMod`,
  `evalArithCodeMod`, `evalArithCircuitMod`: gate-by-gate evaluation modulo `p`.

## Main results

* `CslibFrontier.Computability.Circuit.ModEval.intModNat_zmod`: agreement of `intModNat` with
  coercion to `ZMod p`.
* `CslibFrontier.Computability.Circuit.ModEval.computableInPolyTime_intModNat`: polynomial-time
  computability of `intModNat`.
* `CslibFrontier.Computability.Circuit.ModEval.evalArithCircuitMod_zmod`: exact agreement between
  `evalArithCircuitMod` and circuit evaluation over `ZMod p`.
* `CslibFrontier.Computability.Circuit.ModEval.computableInPolyTime_evalArithCircuitMod`:
  polynomial-time computability of modular arithmetic circuit evaluation.
-/

public section

open Cslib Cslib.Circuits Turing.MultiTapeTM

namespace CslibFrontier.Computability.Circuit.ModEval

/-- Canonical binary encoding of an operation in `ArithOp ℤ`:
`add ↦ [false, false]`, `mul ↦ [false, true]`, `const c ↦ true :: encIntBin c`. -/
@[expose] def encArithOpInt : ArithOp ℤ ↪ List Bool where
  toFun
    | .add => [false, false]
    | .mul => [false, true]
    | .const c => true :: encIntBin c
  inj' a b h := by
    cases a <;> cases b
    · rfl
    · simp at h
    · simp at h
    · simp at h
    · rfl
    · simp at h
    · simp at h
    · simp at h
    · exact congrArg ArithOp.const (encIntBin.injective (List.cons.inj h).2)

/-- Canonical binary encoding of a single-output integer arithmetic circuit paired with its input
arity `k`. -/
@[expose] def encIntArithCircuit :
    (Σ k : ℕ, Circuit (arithSignature ℤ) k 1) ↪ List Bool :=
  Circuit.encCircuit encArithOpInt 1

/-- Canonical unsigned residue of an integer `c : ℤ` modulo `p : ℕ`: returns `0` if `p = 0`, and
otherwise the unique representative in `[0, p)` congruent to `c` modulo `p`. -/
def intModNat (c : ℤ) (p : ℕ) : ℕ :=
  if p = 0 then 0
  else if c < 0 then
    let r := (-c).toNat % p
    if r = 0 then 0 else p - r
  else c.toNat % p

/-- `intModNat c p < p` whenever `0 < p`. -/
theorem intModNat_lt (c : ℤ) {p : ℕ} (hp : 0 < p) : intModNat c p < p := by
  unfold intModNat
  simp only [hp.ne', ↓reduceIte]
  by_cases hneg : c < 0
  · simp only [hneg, ↓reduceIte]
    by_cases hr : (-c).toNat % p = 0
    · simp only [hr, ↓reduceIte]; exact hp
    · simp only [hr, ↓reduceIte]
      have hpos : 0 < (-c).toNat % p := Nat.pos_of_ne_zero hr
      omega
  · simp only [hneg, ↓reduceIte]
    exact Nat.mod_lt _ hp

/-- `intModNat c p ≤ p` for all `c : ℤ` and `p : ℕ`. -/
theorem intModNat_le (c : ℤ) (p : ℕ) : intModNat c p ≤ p := by
  by_cases hp : p = 0
  · simp [intModNat, hp]
  · exact (intModNat_lt c (Nat.pos_of_ne_zero hp)).le

/-- `intModNat c p` casts to `(c : ZMod p)` for every `0 < p`. -/
theorem intModNat_zmod (c : ℤ) {p : ℕ} (hp : 0 < p) :
    ((intModNat c p : ℕ) : ZMod p) = (c : ZMod p) := by
  unfold intModNat
  simp only [hp.ne', ↓reduceIte]
  by_cases hneg : c < 0
  · simp only [hneg, ↓reduceIte]
    by_cases hr : (-c).toNat % p = 0
    · simp only [hr, ↓reduceIte]
      have hpos : (0 : ℤ) ≤ -c := by omega
      have hdvd : (p : ℤ) ∣ -c := by
        have h1 : p ∣ (-c).toNat := Nat.dvd_of_mod_eq_zero hr
        have h2 : ((-c).toNat : ℤ) = -c := Int.toNat_of_nonneg hpos
        exact h2 ▸ Int.natCast_dvd_natCast.mpr h1
      have h0 : ((-c : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-c) p).mpr hdvd
      push_cast at h0 ⊢
      exact (neg_eq_zero.mp h0).symm
    · simp only [hr, ↓reduceIte]
      have hpos : (0 : ℤ) ≤ -c := by omega
      have hlt : (-c).toNat % p < p := Nat.mod_lt _ hp
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      have h2 : ((-c).toNat : ℤ) = -c := Int.toNat_of_nonneg hpos
      have h3 : (((-c).toNat : ℕ) : ZMod p) = ((-c : ℤ) : ZMod p) := by
        rw [← Int.cast_natCast, h2]
      rw [h3, Int.cast_neg, neg_neg]
  · simp only [hneg, ↓reduceIte]
    have hnn : 0 ≤ c := by omega
    rw [ZMod.natCast_mod, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]

/-- `intModNat` is computable in polynomial time on `(encIntBin, encNat)`. -/
theorem computableInPolyTime_intModNat :
    ComputableInPolyTime (fun x : ℤ × ℕ => intModNat x.1 x.2)
      (encPair encIntBin encNat) encNat := by
  let enc := encPair encIntBin encNat
  have hc : ComputableInPolyTime (fun x : ℤ × ℕ => x.1) enc encIntBin :=
    ComputableInPolyTime.fst encIntBin encNat
  have hp : ComputableInPolyTime (fun x : ℤ × ℕ => x.2) enc encNat :=
    ComputableInPolyTime.snd encIntBin encNat
  have hneg_toNat : ComputableInPolyTime (fun x : ℤ × ℕ => (-x.1).toNat) enc encNat :=
    ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_neg.comp hc)
  have hr : ComputableInPolyTime (fun x : ℤ × ℕ => (-x.1).toNat % x.2) enc encNat :=
    ComputableInPolyTime.binary_mod' hneg_toNat hp
  have hpos_mod : ComputableInPolyTime (fun x : ℤ × ℕ => x.1.toNat % x.2) enc encNat :=
    ComputableInPolyTime.binary_mod' (ComputableInPolyTime.intBin_toNat.comp hc) hp
  unfold intModNat
  exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hp (.const 0))
    (.const 0)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.intBin_lt' hc (.const 0))
      (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hr (.const 0))
        (.const 0) (ComputableInPolyTime.binary_sub' hp hr))
      hpos_mod)

/-- Evaluate a single serialized arithmetic gate modulo `p` given the earlier wire values. -/
def evalArithGateMod (p : ℕ) (vals : List ℕ) (gate : ArithOp ℤ × List ℕ) : ℕ :=
  if p = 0 then 0
  else match gate.1 with
  | .add => (vals.getD (gate.2.getD 0 0) 0 + vals.getD (gate.2.getD 1 0) 0) % p
  | .mul => (vals.getD (gate.2.getD 0 0) 0 * vals.getD (gate.2.getD 1 0) 0) % p
  | .const c => intModNat c p

/-- `evalArithGateMod p vals g ≤ p`. -/
theorem evalArithGateMod_le (p : ℕ) (vals : List ℕ) (g : ArithOp ℤ × List ℕ) :
    evalArithGateMod p vals g ≤ p := by
  unfold evalArithGateMod
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    cases g.1 with
    | add => exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le
    | mul => exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le
    | const c => exact intModNat_le c p

/-- Evaluate a serialized gate list modulo `p` starting from initial input values `xs`. -/
def evalArithCodeMod (p : ℕ) (xs : List ℕ) (gates : List (ArithOp ℤ × List ℕ)) : List ℕ :=
  gates.foldl (fun vals g => vals ++ [evalArithGateMod p vals g]) (xs.map (· % p))

/-- Evaluate a single-output integer arithmetic circuit modulo `p` on input list `xs`. -/
def evalArithCircuitMod (p : ℕ) (c : Σ k, Circuit (arithSignature ℤ) k 1) (xs : List ℕ) : ℕ :=
  (evalArithCodeMod p xs c.2.code.1).getD (c.2.code.2.getD 0 0) 0

private lemma map_evalArithCodeMod_zmod {p : ℕ} (hp : 0 < p) (xs : List ℕ)
    (gates : List (ArithOp ℤ × List ℕ))
    (hvalid : ∀ g ∈ gates, g.2.length = (arithSignature ℤ).Arity g.1) :
    (evalArithCodeMod p xs gates).map (fun n : ℕ => (n : ZMod p)) =
      evalCode (arithInterpretationWith ℤ (Int.cast : ℤ → ZMod p)) 0
        (xs.map fun n : ℕ => (n : ZMod p)) gates := by
  induction gates using List.reverseRecOn with
  | nil =>
      simp [evalArithCodeMod, evalCode, List.map_map, Function.comp_def, ZMod.natCast_mod]
  | append_singleton gates g ih =>
      have hv_prev : ∀ g' ∈ gates, g'.2.length = (arithSignature ℤ).Arity g'.1 :=
        fun g' hg' => hvalid g' (List.mem_append_left _ hg')
      have hv_g : g.2.length = (arithSignature ℤ).Arity g.1 :=
        hvalid g (List.mem_append_right _ (List.mem_singleton_self g))
      unfold evalArithCodeMod
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append, List.map_singleton]
      change (evalArithCodeMod p xs gates).map (fun n : ℕ => (n : ZMod p)) ++
          [(evalArithGateMod p (evalArithCodeMod p xs gates) g : ZMod p)] = _
      rw [evalCode_append_singleton, ← ih hv_prev]
      congr 1
      have hget : ∀ i : ℕ,
          ((evalArithCodeMod p xs gates).getD i 0 : ZMod p) =
            ((evalArithCodeMod p xs gates).map (fun n : ℕ => (n : ZMod p))).getD i 0 := by
        intro i
        by_cases hi : i < (evalArithCodeMod p xs gates).length
        · simp [List.getD_eq_getElem?_getD, hi]
        · have hle : (evalArithCodeMod p xs gates).length ≤ i := Nat.le_of_not_lt hi
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hle)]
      rcases g with ⟨op, args⟩
      dsimp only at hv_g
      cases op with
      | add =>
          have hlen : args.length = 2 := hv_g
          have h0 : 0 < args.length := by omega
          have h1 : 1 < args.length := by omega
          simp only [evalArithGateMod, hp.ne', ↓reduceIte, arithInterpretationWith,
            ZMod.natCast_mod, Nat.cast_add]
          rw [hget, hget]
          simp [List.getD_eq_getElem?_getD, h0, h1]
      | mul =>
          have hlen : args.length = 2 := hv_g
          have h0 : 0 < args.length := by omega
          have h1 : 1 < args.length := by omega
          simp only [evalArithGateMod, hp.ne', ↓reduceIte, arithInterpretationWith,
            ZMod.natCast_mod, Nat.cast_mul]
          rw [hget, hget]
          simp [List.getD_eq_getElem?_getD, h0, h1]
      | const c =>
          simp [evalArithGateMod, hp.ne', arithInterpretationWith, intModNat_zmod c hp]

/-- For `0 < p` and any `x : Fin k → ℕ`, `evalArithCircuitMod p ⟨k, C⟩ (List.ofFn x)` casts to the
ring evaluation of `C` in `ZMod p`. -/
theorem evalArithCircuitMod_zmod {p : ℕ} (hp : 0 < p) {k : ℕ}
    (C : Circuit (arithSignature ℤ) k 1) (x : Fin k → ℕ) :
    ((evalArithCircuitMod p ⟨k, C⟩ (List.ofFn x) : ℕ) : ZMod p) =
      C.eval (arithInterpretationWith ℤ (Int.cast : ℤ → ZMod p)) (fun i => (x i : ZMod p)) 0 := by
  have hvalid : ∀ g ∈ C.code.1, g.2.length = (arithSignature ℤ).Arity g.1 := by
    have his := (Circuit.isSome_ofCode_iff (σ := arithSignature ℤ) (n := k) (m := 1)
      (code := C.code)).mp (by simp)
    intro g hg
    rcases List.getElem_of_mem hg with ⟨j, hj, rfl⟩
    exact (his.1.getElem j hj).1
  have hmap := map_evalArithCodeMod_zmod hp (List.ofFn x) C.code.1 hvalid
  have hxs : (List.ofFn x).map (fun n : ℕ => (n : ZMod p)) =
      List.ofFn (fun i : Fin k => (x i : ZMod p)) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hxs] at hmap
  have hout : C.code.2.getD 0 0 = (C.outputs 0).toNat := by
    simp [Circuit.code, List.getD_eq_getElem?_getD]
  unfold evalArithCircuitMod
  rw [hout, Circuit.eval_eq_getD C _ (0 : ZMod p) _ 0, ← hmap]
  by_cases hi : (C.outputs 0).toNat < (evalArithCodeMod p (List.ofFn x) C.code.1).length
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hle : (evalArithCodeMod p (List.ofFn x) C.code.1).length ≤ (C.outputs 0).toNat :=
      Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]

private lemma computableInPolyTime_arithOp_isConst :
    ComputableInPolyTime (fun op : ArithOp ℤ => match op with | .const _ => true | _ => false)
      encArithOpInt encBool := by
  have hbits : ComputableInPolyTime (fun op : ArithOp ℤ => encArithOpInt op)
      encArithOpInt encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hhead := ComputableInPolyTime.bitsHeadDWithInput hbits (.const false)
  convert hhead using 1
  funext op
  cases op <;> simp [encArithOpInt]

private lemma computableInPolyTime_arithOp_isAdd :
    ComputableInPolyTime (fun op : ArithOp ℤ => match op with | .add => true | _ => false)
      encArithOpInt encBool := by
  have hbits : ComputableInPolyTime (fun op : ArithOp ℤ => encArithOpInt op)
      encArithOpInt encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have heq := ComputableInPolyTime.decide_eq' hbits (.const [false, false])
  convert heq using 1
  funext op
  cases op <;> simp [encArithOpInt]

private lemma computableInPolyTime_arithOp_constVal :
    ComputableInPolyTime (fun op : ArithOp ℤ => match op with | .const c => c | _ => 0)
      encArithOpInt encIntBin := by
  have hbits : ComputableInPolyTime (fun op : ArithOp ℤ => encArithOpInt op)
      encArithOpInt encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have htail : ComputableInPolyTime (fun op : ArithOp ℤ => (encArithOpInt op).tail)
      encArithOpInt encBits :=
    ComputableInPolyTime.bitsTail.comp hbits
  have hcond : ComputableInPolyTime
      (fun op : ArithOp ℤ =>
        if (match op with | .const _ => true | _ => false) = true then
          (encArithOpInt op).tail
        else encIntBin 0)
      encArithOpInt encBits :=
    ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' computableInPolyTime_arithOp_isConst (.const true))
      htail (.const (encIntBin 0))
  refine ComputableInPolyTime.of_enc_eq hcond ?_
  intro op
  cases op <;> simp [encArithOpInt]

private lemma computableInPolyTime_evalArithGateMod :
    ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => evalArithGateMod x.1.1 x.1.2 x.2)
      (encPair (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt))
      encNat := by
  let enc := encPair (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt)
  have hp : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.1.1) enc encNat :=
    (ComputableInPolyTime.fst encNat (encList encNat)).comp (ComputableInPolyTime.fst _ _)
  have hvals : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.1.2) enc (encList encNat) :=
    (ComputableInPolyTime.snd encNat (encList encNat)).comp (ComputableInPolyTime.fst _ _)
  have hop : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.2.1) enc encArithOpInt :=
    (ComputableInPolyTime.fst encArithOpInt (encList encNat)).comp (ComputableInPolyTime.snd _ _)
  have hargs : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.2.2) enc (encList encNat) :=
    (ComputableInPolyTime.snd encArithOpInt (encList encNat)).comp (ComputableInPolyTime.snd _ _)
  have hidx0 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.2.2.getD 0 0) enc encNat :=
    ComputableInPolyTime.listGetDWithInput hargs (.const 0) 0
  have hidx1 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.2.2.getD 1 0) enc encNat :=
    ComputableInPolyTime.listGetDWithInput hargs (.const 1) 0
  have hv0 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.1.2.getD (x.2.2.getD 0 0) 0) enc encNat :=
    ComputableInPolyTime.listGetD_binary 0 hvals hidx0
  have hv1 : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => x.1.2.getD (x.2.2.getD 1 0) 0) enc encNat :=
    ComputableInPolyTime.listGetD_binary 0 hvals hidx1
  have hadd := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hv0 hv1) hp
  have hmul := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hv0 hv1) hp
  have hconst := computableInPolyTime_intModNat.comp
    ((computableInPolyTime_arithOp_constVal.comp hop).prod hp)
  have hisConst := computableInPolyTime_arithOp_isConst.comp hop
  have hisAdd := computableInPolyTime_arithOp_isAdd.comp hop
  have hcomb := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hp (.const 0))
    (.const 0)
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hisConst (.const true))
      hconst
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' hisAdd (.const true))
        hadd hmul))
  convert hcomb using 1
  funext ⟨⟨p, vals⟩, ⟨op, args⟩⟩
  unfold evalArithGateMod
  by_cases hp0 : p = 0
  · simp [hp0]
  · simp only [hp0, ↓reduceIte]
    cases op <;> rfl

private lemma computableInPolyTime_evalArithCodeMod :
    ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => evalArithCodeMod x.1.1 x.1.2 x.2)
      (encPair (encPair encNat (encList encNat)) (encList (Circuit.encGate encArithOpInt)))
      (encList encNat) := by
  let enc := encPair (encPair encNat (encList encNat)) (encList (Circuit.encGate encArithOpInt))
  have hp : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => x.1.1) enc encNat :=
    (ComputableInPolyTime.fst encNat (encList encNat)).comp (ComputableInPolyTime.fst _ _)
  have hxs : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => x.1.2) enc (encList encNat) :=
    (ComputableInPolyTime.snd encNat (encList encNat)).comp (ComputableInPolyTime.fst _ _)
  have hgates : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => x.2)
      enc (encList (Circuit.encGate encArithOpInt)) :=
    ComputableInPolyTime.snd _ _
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × List (ArithOp ℤ × List ℕ) => x.1.2.map (· % x.1.1))
      enc (encList encNat) :=
    ComputableInPolyTime.mapWith
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.fst encNat encNat))
      hp hxs
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => q.1.2 ++ [evalArithGateMod q.1.1 q.1.2 q.2])
      (encPair (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt))
      (encList encNat) := by
    have hvals :=
      (ComputableInPolyTime.snd encNat (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt))
    have hsing : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × (ArithOp ℤ × List ℕ) => [evalArithGateMod q.1.1 q.1.2 q.2])
        (encPair (encPair encNat (encList encNat)) (Circuit.encGate encArithOpInt))
        (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        (computableInPolyTime_evalArithGateMod.prod (.const []))
    exact ComputableInPolyTime.listAppend' hvals hsing
  unfold evalArithCodeMod
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := Circuit.encGate encArithOpInt)
    (step := fun p state g => state ++ [evalArithGateMod p state g])
    hp hgates hinit hstep
    (growth := fun x => 2 * (encNat x.1.1).length + 2) ?_ ?_
  · exact ((PolyBounded.const 2).mul hp.polyBounded_length).add (PolyBounded.const 2)
  · intro x state g _
    rw [encList_append, List.length_append]
    have hlen_val : (encNat (evalArithGateMod x.1.1 state g)).length ≤ (encNat x.1.1).length := by
      rw [length_encNat_eq_size, length_encNat_eq_size]
      exact Nat.size_le_size (evalArithGateMod_le x.1.1 state g)
    have hsing_len : (encList encNat [evalArithGateMod x.1.1 state g]).length ≤
        2 * (encNat x.1.1).length + 2 := by
      enc_len
    omega

private lemma computableInPolyTime_evalArithCodeOut :
    ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) =>
        (evalArithCodeMod x.1.1 x.1.2 x.2.1).getD (x.2.2.getD 0 0) 0)
      (encPair (encPair encNat (encList encNat)) (Circuit.encCode encArithOpInt))
      encNat := by
  let enc := encPair (encPair encNat (encList encNat)) (Circuit.encCode encArithOpInt)
  have hpxs : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) => x.1)
      enc (encPair encNat (encList encNat)) :=
    ComputableInPolyTime.fst _ _
  have hgates : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) => x.2.1)
      enc (encList (Circuit.encGate encArithOpInt)) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have houts : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) => x.2.2)
      enc (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hfold : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) =>
        evalArithCodeMod x.1.1 x.1.2 x.2.1)
      enc (encList encNat) :=
    computableInPolyTime_evalArithCodeMod.comp (hpxs.prod hgates)
  have houtIdx : ComputableInPolyTime
      (fun x : (ℕ × List ℕ) × (List (ArithOp ℤ × List ℕ) × List ℕ) => x.2.2.getD 0 0)
      enc encNat :=
    ComputableInPolyTime.listGetDWithInput houts (.const 0) 0
  exact ComputableInPolyTime.listGetD_binary 0 hfold houtIdx

private lemma computableInPolyTime_evalArithCircuitMod_raw :
    ComputableInPolyTime
      (fun x : ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ =>
        (evalArithCodeMod x.1 x.2.2 x.2.1.2.1).getD (x.2.1.2.2.getD 0 0) 0)
      (encPair encNat
        (encPair (encPair encUnary (Circuit.encCode encArithOpInt)) (encList encNat)))
      encNat := by
  let enc := encPair encNat
    (encPair (encPair encUnary (Circuit.encCode encArithOpInt)) (encList encNat))
  have hp : ComputableInPolyTime
      (fun x : ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ => x.1) enc encNat :=
    ComputableInPolyTime.fst _ _
  have hcode : ComputableInPolyTime
      (fun x : ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ => x.2.1.2)
      enc (Circuit.encCode encArithOpInt) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hxs : ComputableInPolyTime
      (fun x : ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ => x.2.2)
      enc (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  exact computableInPolyTime_evalArithCodeOut.comp ((hp.prod hxs).prod hcode)

/-- Evaluating `evalArithCircuitMod p c xs` is computable in polynomial time in the binary lengths
of `p`, `c`, and `xs`. -/
theorem computableInPolyTime_evalArithCircuitMod :
    ComputableInPolyTime
      (fun x : ℕ × (Σ k, Circuit (arithSignature ℤ) k 1) × List ℕ =>
        evalArithCircuitMod x.1 x.2.1 x.2.2)
      (encPair encNat (encPair encIntArithCircuit (encList encNat)))
      encNat := by
  let enc := encPair encNat (encPair encIntArithCircuit (encList encNat))
  let encRaw := encPair encNat
    (encPair (encPair encUnary (Circuit.encCode encArithOpInt)) (encList encNat))
  let toRaw : ℕ × (Σ k, Circuit (arithSignature ℤ) k 1) × List ℕ →
      ℕ × (ℕ × (List (ArithOp ℤ × List ℕ) × List ℕ)) × List ℕ :=
    fun x => (x.1, (x.2.1.1, x.2.1.2.code), x.2.2)
  have henc_eq : ∀ x, enc x = encRaw (toRaw x) := fun x => by
    simp only [enc, encRaw, toRaw, encPair_apply, encIntArithCircuit, Circuit.encCircuit_apply]
  have htoRaw : ComputableInPolyTime toRaw enc encRaw :=
    ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun x => (henc_eq x).symm
  exact ComputableInPolyTime.of_enc_eq
    (computableInPolyTime_evalArithCircuitMod_raw.comp htoRaw)
    fun _ => by simp [evalArithCircuitMod, toRaw]

end CslibFrontier.Computability.Circuit.ModEval

end
