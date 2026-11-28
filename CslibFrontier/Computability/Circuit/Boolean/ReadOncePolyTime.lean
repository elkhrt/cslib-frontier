module

public import CslibFrontier.Computability.Circuit.Boolean.ReadOnceRecognition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Computability of Read-Once Formula Recognition

This module proves that the deterministic zero-backtracking read-once recognizer `isReadOnce` from
`CslibFrontier.Computability.Circuit.Boolean.ReadOnceRecognition` runs in polynomial time
(`computableInPolyTime_isReadOnce`), establishing uniform
`Turing.MultiTapeTM.ComputableInPolyTime` certificates for `maskVars`, `scatterIdx`, `checkSplit`,
`findSplit`, `extractLeftTT`, `extractRightTT`, `roStep`, and `isReadOnce`.
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Cslib Turing.MultiTapeTM

/-- `maskVars k mask` is polynomial-time from unary `k` and binary `mask`. -/
@[fun_prop]
theorem computableInPolyTime_maskVars :
    ComputableInPolyTime (fun p : ℕ × ℕ => maskVars p.1 p.2)
      (encPair encUnary encNat) (encList encUnary) := by
  unfold maskVars
  fun_prop

/-- `scatterIdx vars u` is polynomial-time from `encList encUnary` and binary `u`. -/
@[fun_prop]
theorem computableInPolyTime_scatterIdx :
    ComputableInPolyTime (fun p : List ℕ × ℕ => scatterIdx p.1 p.2)
      (encPair (encList encUnary) encNat) encNat := by
  unfold scatterIdx
  let B : List ℕ × ℕ → ℕ := fun p => (encList encUnary p.1).length + 1
  have hB : PolyBounded (fun p : List ℕ × ℕ => (encPair (encList encUnary) encNat p).length) B := by
    refine PolyBounded.of_forall_le 1 1 fun p => ?_
    simp only [B, length_encPair, pow_one, one_mul]; omega
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => if q.1.1.testBit q.2.2 then q.1.2 ||| 2 ^ q.2.1 else q.1.2)
      (encPair (encPair encNat encNat) (encPair encUnary encUnary)) encNat := by
    let encQ := encPair (encPair encNat encNat) (encPair encUnary encUnary)
    have hq1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1) encQ
        (encPair encNat encNat) := ComputableInPolyTime.fst _ _
    have hq2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2) encQ
        (encPair encUnary encUnary) := ComputableInPolyTime.snd _ _
    have htest : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1.testBit q.2.2)
        encQ encBool :=
      ComputableInPolyTime.binary_testBit hq1.fst' hq2.snd'
    have hpow : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => 2 ^ q.2.1) encQ encNat :=
      ComputableInPolyTime.binary_two_pow.comp hq2.fst'
    have hor : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2 ||| 2 ^ q.2.1)
        encQ encNat :=
      ComputableInPolyTime.binary_or.comp (hq1.snd'.prod hpow)
    exact ComputableInPolyTime.ite htest hor hq1.snd'
  refine ComputableInPolyTime.foldlWith (encA := encPair encUnary encUnary)
    (encL := encList (encPair encUnary encUnary)) (encB := encNat) (encP := encNat)
    (par := Prod.snd) (list := fun p => p.1.zipIdx) (init := fun _ => 0)
    (step := fun u acc q => if u.testBit q.2 then acc ||| 2 ^ q.1 else acc)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep hB ?_
  intro ⟨vars, u⟩ i _
  have hlt : ∀ (ps : List (ℕ × ℕ)) (init : ℕ),
      init < 2 ^ ((encList encUnary vars).length + 1) →
      (∀ q ∈ ps, q.1 < (encList encUnary vars).length + 1) →
      ps.foldl (fun acc q => if u.testBit q.2 then acc ||| 2 ^ q.1 else acc) init <
        2 ^ ((encList encUnary vars).length + 1) := by
    intro ps
    induction ps with
    | nil => intro init h _; exact h
    | cons q ps ih =>
      intro init hinit hps
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun r hr => hps r (List.mem_cons_of_mem _ hr))
      split_ifs
      · exact Nat.or_lt_two_pow hinit
          (Nat.pow_lt_pow_right (by omega) (hps q (List.mem_cons_self ..)))
      · exact hinit
  have hbound := hlt (vars.zipIdx.take i) 0 (Nat.two_pow_pos _) fun q hq => by
    have hmem := List.mem_of_mem_take hq
    have hget := List.mem_zipIdx hmem
    have hidx : q.2 < vars.length := by omega
    have hq1 : vars[q.2]'hidx = q.1 := (by simpa using hget.2.2 : q.1 = vars[q.2]'hidx).symm
    have hle := length_le_encList_of_mem encUnary (hq1 ▸ List.getElem_mem hidx)
    simp only [encUnary_apply, List.length_replicate] at hle
    omega
  simpa only [encNat_apply, Nat.size_eq_bits_len, B] using Nat.size_le.mpr hbound

/-- `checkSplit tt isAnd mask` is polynomial-time from `(tt, isAnd, mask)` (unary `mask`). -/
@[fun_prop]
theorem computableInPolyTime_checkSplit :
    ComputableInPolyTime (fun p : List Bool × Bool × ℕ => checkSplit p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encBool encUnary)) encBool := by
  let anchor : List Bool × Bool × ℕ → Option ℕ := fun p =>
    (List.range p.1.length).find? (fun x => p.1.getD x false == p.2.1)
  have hanchor : ComputableInPolyTime anchor
      (encPair encBits (encPair encBool encUnary)) (encOption encUnary) := by
    unfold anchor; fun_prop
  let checkAt : (List Bool × Bool × ℕ) × ℕ → Bool := fun q =>
    let p := q.1; let x := q.2
    let N := p.1.length
    let x₀ := (anchor p).getD 0
    let compMask := (N - 1) - p.2.2
    let xL := min N ((x &&& p.2.2) ||| (x₀ &&& compMask))
    let xR := min N ((x₀ &&& p.2.2) ||| (x &&& compMask))
    p.1.getD x false == combineOp p.2.1 (p.1.getD xL false) (p.1.getD xR false)
  have hcheckAt : ComputableInPolyTime checkAt
      (encPair (encPair encBits (encPair encBool encUnary)) encUnary) encBool := by
    unfold checkAt combineOp
    have hxL : ComputableInPolyTime
        (fun q : (List Bool × Bool × ℕ) × ℕ =>
          min q.1.1.length ((q.2 &&& q.1.2.2) ||| ((anchor q.1).getD 0 &&& (q.1.1.length - 1 -
            q.1.2.2))))
        (encPair (encPair encBits (encPair encBool encUnary)) encUnary) encUnary := by
      have ha : ComputableInPolyTime (fun q : (List Bool × Bool × ℕ) × ℕ => (anchor q.1).getD 0)
          (encPair (encPair encBits (encPair encBool encUnary)) encUnary) encUnary :=
        (ComputableInPolyTime.optionGetD encUnary).comp
          ((hanchor.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.const 0))
      fun_prop
    have hxR : ComputableInPolyTime
        (fun q : (List Bool × Bool × ℕ) × ℕ =>
          min q.1.1.length (((anchor q.1).getD 0 &&& q.1.2.2) ||| (q.2 &&& (q.1.1.length - 1 -
            q.1.2.2))))
        (encPair (encPair encBits (encPair encBool encUnary)) encUnary) encUnary := by
      have ha : ComputableInPolyTime (fun q : (List Bool × Bool × ℕ) × ℕ => (anchor q.1).getD 0)
          (encPair (encPair encBits (encPair encBool encUnary)) encUnary) encUnary :=
        (ComputableInPolyTime.optionGetD encUnary).comp
          ((hanchor.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.const 0))
      fun_prop
    fun_prop
  have hall : ComputableInPolyTime (fun p : List Bool × Bool × ℕ => (List.range p.1.length).all
      (fun x => checkAt (p, x))) (encPair encBits (encPair encBool encUnary)) encBool :=
    ComputableInPolyTime.allWithInput (by fun_prop) hcheckAt
  have heq : (fun p : List Bool × Bool × ℕ => checkSplit p.1 p.2.1 p.2.2) = fun p =>
      if p.1.length == 0 then false
      else if !(anchor p).isSome then false
      else (List.range p.1.length).all (fun x => checkAt (p, x)) := by
    funext p; unfold checkSplit checkAt
    by_cases hz : (p.1.length == 0) = true
    · simp [hz]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      change (match anchor p with
        | none => false
        | some x₀ => (List.range p.1.length).all fun x =>
          p.1.getD x false == combineOp p.2.1
            (p.1.getD (min p.1.length ((x &&& p.2.2) ||| (x₀ &&& (p.1.length - 1 - p.2.2)))) false)
            (p.1.getD (min p.1.length ((x₀ &&& p.2.2) ||| (x &&& (p.1.length - 1 - p.2.2))))
              false)) = _
      cases h : anchor p <;> simp
  rw [heq]
  have hzero : ComputableInPolyTime (fun p : List Bool × Bool × ℕ => p.1.length == 0)
      (encPair encBits (encPair encBool encUnary)) encBool := by fun_prop
  have hnone : ComputableInPolyTime (fun p : List Bool × Bool × ℕ => !(anchor p).isSome)
      (encPair encBits (encPair encBool encUnary)) encBool := by fun_prop
  exact ComputableInPolyTime.ite hzero (ComputableInPolyTime.const false)
    (ComputableInPolyTime.ite hnone (ComputableInPolyTime.const false) hall)

/-- `findSplit tt` is polynomial-time from `encBits` to `encOption (encPair encBool encUnary)`. -/
@[fun_prop]
theorem computableInPolyTime_findSplit :
    ComputableInPolyTime findSplit encBits (encOption (encPair encBool encUnary)) := by
  let findT : List Bool → Option ℕ := fun tt =>
    ((List.range (tt.length - 1)).drop 1).find? (fun m => checkSplit tt true m)
  let findF : List Bool → Option ℕ := fun tt =>
    ((List.range (tt.length - 1)).drop 1).find? (fun m => checkSplit tt false m)
  have hT : ComputableInPolyTime findT encBits (encOption encUnary) := by unfold findT; fun_prop
  have hF : ComputableInPolyTime findF encBits (encOption encUnary) := by unfold findF; fun_prop
  have heq : findSplit = fun tt =>
      if (findT tt).isSome then some (true, (findT tt).getD 0)
      else if (findF tt).isSome then some (false, (findF tt).getD 0)
      else none := by
    funext tt; unfold findSplit findT findF; dsimp only
    cases h1 : ((List.range (tt.length - 1)).drop 1).find? (fun m => checkSplit tt true m) with
    | some _ => simp
    | none =>
      cases h2 : ((List.range (tt.length - 1)).drop 1).find? (fun m => checkSplit tt false m) <;>
        simp
  rw [heq]
  have hsomeT : ComputableInPolyTime (fun tt : List Bool => some (true, (findT tt).getD 0))
      encBits (encOption (encPair encBool encUnary)) := by fun_prop
  have hsomeF : ComputableInPolyTime (fun tt : List Bool => some (false, (findF tt).getD 0))
      encBits (encOption (encPair encBool encUnary)) := by fun_prop
  exact ComputableInPolyTime.ite (by fun_prop) hsomeT
    (ComputableInPolyTime.ite (by fun_prop) hsomeF (ComputableInPolyTime.const none))

/-- `extractLeftTT` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_extractLeftTT :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ × ℕ) =>
        extractLeftTT p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encBits) (encPair encUnary encUnary))
      (encPair encUnary encBits) := by
  unfold extractLeftTT
  have hvars : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × ℕ) => maskVars p.1.1 p.2.1)
      (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) (encList encUnary) := by
    fun_prop
  have hNL : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × ℕ) => min p.1.2.length (2 ^ (maskVars p.1.1 p.2.1).length))
      (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) encUnary := by
    fun_prop
  have hbit : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × ℕ)) × ℕ =>
        q.1.1.2.getD
          (min q.1.1.2.length
            (scatterIdx (maskVars q.1.1.1 q.1.2.1) q.2 |||
              (q.1.2.2 &&& (q.1.1.2.length - 1 - q.1.2.1)))) false)
      (encPair (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) encUnary)
      encBool := by
    fun_prop
  have htt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × ℕ) =>
        (List.range (min p.1.2.length (2 ^ (maskVars p.1.1 p.2.1).length))).map fun u =>
          p.1.2.getD (min p.1.2.length
            (scatterIdx (maskVars p.1.1 p.2.1) u |||
              (p.2.2 &&& (p.1.2.length - 1 - p.2.1)))) false)
      (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) encBits :=
    ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hNL) hbit
  exact ((ComputableInPolyTime.length encUnary).comp hvars).prod htt

/-- `extractRightTT` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_extractRightTT :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × (ℕ × ℕ) =>
        extractRightTT p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encBits) (encPair encUnary encUnary))
      (encPair encUnary encBits) := by
  unfold extractRightTT
  have hvars : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × ℕ) => maskVars p.1.1 ((p.1.2.length - 1) - p.2.1))
      (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) (encList encUnary) := by
    fun_prop
  have hNR : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × ℕ) =>
        min p.1.2.length (2 ^ (maskVars p.1.1 ((p.1.2.length - 1) - p.2.1)).length))
      (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) encUnary := by
    fun_prop
  have hbit : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × ℕ)) × ℕ =>
        q.1.1.2.getD
          (min q.1.1.2.length
            ((q.1.2.2 &&& q.1.2.1) |||
              scatterIdx (maskVars q.1.1.1 ((q.1.1.2.length - 1) - q.1.2.1)) q.2)) false)
      (encPair (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) encUnary)
      encBool := by
    fun_prop
  have htt : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × ℕ) =>
        (List.range (min p.1.2.length
            (2 ^ (maskVars p.1.1 ((p.1.2.length - 1) - p.2.1)).length))).map fun v =>
          p.1.2.getD (min p.1.2.length
            ((p.2.2 &&& p.2.1) |||
              scatterIdx (maskVars p.1.1 ((p.1.2.length - 1) - p.2.1)) v)) false)
      (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) encBits :=
    ComputableInPolyTime.mapToBitsWithInput (ComputableInPolyTime.range.comp hNR) hbit
  exact ((ComputableInPolyTime.length encUnary).comp hvars).prod htt

/-- `roStep` is polynomial-time on worklist states `Bool × List (ℕ × List Bool)`. -/
@[fun_prop]
theorem computableInPolyTime_roStep :
    ComputableInPolyTime roStep
      (encPair encBool (encList (encPair encUnary encBits)))
      (encPair encBool (encList (encPair encUnary encBits))) := by
  let encSt := encPair encBool (encList (encPair encUnary encBits))
  let getItem : Bool × List (ℕ × List Bool) → ℕ × List Bool := fun s => s.2.headD (0, [])
  let getSp : Bool × List (ℕ × List Bool) → Option (Bool × ℕ) := fun s => findSplit (getItem s).2
  let getX₀ : Bool × List (ℕ × List Bool) → Option ℕ := fun s =>
    let tt := (getItem s).2
    let sp := (getSp s).getD (false, 0)
    (List.range tt.length).find? (fun x => tt.getD x false == sp.1)
  have hItem : ComputableInPolyTime getItem encSt (encPair encUnary encBits) := by
    unfold getItem encSt; fun_prop
  have hSp : ComputableInPolyTime getSp encSt (encOption (encPair encBool encUnary)) := by
    unfold getSp; exact computableInPolyTime_findSplit.comp hItem.snd'
  have hX₀ : ComputableInPolyTime getX₀ encSt (encOption encUnary) := by
    unfold getX₀
    have hspD : ComputableInPolyTime (fun s => (getSp s).getD (false, 0)) encSt
        (encPair encBool encUnary) :=
      (ComputableInPolyTime.optionGetD (encPair encBool encUnary)).comp
        (hSp.prod (ComputableInPolyTime.const (false, 0)))
    have hpred : ComputableInPolyTime
        (fun q : (Bool × List (ℕ × List Bool)) × ℕ =>
          (getItem q.1).2.getD q.2 false == ((getSp q.1).getD (false, 0)).1)
        (encPair encSt encUnary) encBool := by
      have h1 := hItem.snd'.comp (ComputableInPolyTime.fst encSt encUnary)
      have h2 := hspD.fst'.comp (ComputableInPolyTime.fst encSt encUnary)
      fun_prop
    exact ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length encBool).comp hItem.snd'))
      hpred
  have hArgs : ComputableInPolyTime
      (fun s => (getItem s, ((getSp s).getD (false, 0)).2, (getX₀ s).getD 0))
      encSt (encPair (encPair encUnary encBits) (encPair encUnary encUnary)) := by
    have hspD := (ComputableInPolyTime.optionGetD (encPair encBool encUnary)).comp
      (hSp.prod (ComputableInPolyTime.const (false, 0)))
    have hxD := (ComputableInPolyTime.optionGetD encUnary).comp
      (hX₀.prod (ComputableInPolyTime.const 0))
    exact hItem.prod (hspD.snd'.prod hxD)
  have hTail : ComputableInPolyTime (fun s : Bool × List (ℕ × List Bool) => s.2.tail)
      encSt (encList (encPair encUnary encBits)) := by unfold encSt; fun_prop
  have hBranch : ComputableInPolyTime
      (fun s => (true,
        extractLeftTT (getItem s).1 (getItem s).2 ((getSp s).getD (false,
          0)).2 ((getX₀ s).getD 0) ::
        extractRightTT (getItem s).1 (getItem s).2 ((getSp s).getD (false,
          0)).2 ((getX₀ s).getD 0) ::
        s.2.tail)) encSt encSt := by
    have hL := computableInPolyTime_extractLeftTT.comp hArgs
    have hR := computableInPolyTime_extractRightTT.comp hArgs
    have hList1 := (ComputableInPolyTime.cons (encPair encUnary encBits)).comp (hR.prod hTail)
    have hList2 := (ComputableInPolyTime.cons (encPair encUnary encBits)).comp (hL.prod hList1)
    exact (ComputableInPolyTime.const true).prod hList2
  have heq : roStep = fun s =>
      if !s.1 then (false, [])
      else if s.2.isEmpty then (true, [])
      else if decide ((getItem s).1 ≤ 1) then
        if (getItem s).2.getD 0 false != (getItem s).2.getD 1 false then (true, s.2.tail)
        else (false, [])
      else if !(getSp s).isSome then (false, [])
      else if !(getX₀ s).isSome then (false, [])
      else (true,
        extractLeftTT (getItem s).1 (getItem s).2 ((getSp s).getD (false,
          0)).2 ((getX₀ s).getD 0) ::
        extractRightTT (getItem s).1 (getItem s).2 ((getSp s).getD (false,
          0)).2 ((getX₀ s).getD 0) ::
        s.2.tail) := by
    funext s; unfold roStep; dsimp only
    by_cases h1 : (!s.1) = true
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : s.2.isEmpty = true
      · simp [h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        change (if (getItem s).1 ≤ 1 then _ else _) = _
        by_cases h3 : (getItem s).1 ≤ 1
        · rw [ite_eq_left h3, ite_eq_left (decide_eq_true h3)]
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
          change (match getSp s with | none => _ | some sp => _) = _
          cases h4 : getSp s with
          | none => simp
          | some sp =>
            simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Option.getD_some]
            have hx_eq : (List.range (getItem s).2.length).find?
                (fun x => (getItem s).2.getD x false == sp.1) = getX₀ s := by
              simp [getX₀, h4]
            rw [hx_eq]
            cases getX₀ s <;> simp [getItem]
  rw [heq]
  have hc1 : ComputableInPolyTime (fun s : Bool × List (ℕ × List Bool) => !s.1) encSt encBool := by
    unfold encSt; fun_prop
  have hc2 : ComputableInPolyTime (fun s : Bool × List (ℕ × List Bool) => s.2.isEmpty)
      encSt encBool := by unfold encSt; fun_prop
  have hc3 : ComputableInPolyTime (fun s : Bool × List (ℕ × List Bool) => decide ((getItem s).1 ≤
    1))
      encSt encBool :=
    ComputableInPolyTime.unary_le.comp (hItem.fst'.prod (ComputableInPolyTime.const 1))
  have hc4 : ComputableInPolyTime
      (fun s : Bool × List (ℕ × List Bool) =>
        (getItem s).2.getD 0 false != (getItem s).2.getD 1 false) encSt encBool := by
    have hb0 : ComputableInPolyTime (fun s => (getItem s).2.getD 0 false) encSt encBool := by
      have := hItem.snd'; fun_prop
    have hb1 : ComputableInPolyTime (fun s => (getItem s).2.getD 1 false) encSt encBool := by
      have := hItem.snd'; fun_prop
    exact hb0.bne hb1
  have hStepTail : ComputableInPolyTime (fun s => (true, s.2.tail)) encSt encSt :=
    (ComputableInPolyTime.const true).prod hTail
  have hc5 : ComputableInPolyTime (fun s => !(getSp s).isSome) encSt encBool := by fun_prop
  have hc6 : ComputableInPolyTime (fun s => !(getX₀ s).isSome) encSt encBool := by fun_prop
  exact ComputableInPolyTime.ite hc1 (ComputableInPolyTime.const (false, []))
    (ComputableInPolyTime.ite hc2 (ComputableInPolyTime.const (true, []))
      (ComputableInPolyTime.ite hc3
        (ComputableInPolyTime.ite hc4 hStepTail (ComputableInPolyTime.const (false, [])))
        (ComputableInPolyTime.ite hc5 (ComputableInPolyTime.const (false, []))
          (ComputableInPolyTime.ite hc6 (ComputableInPolyTime.const (false, [])) hBranch))))

/-- Invariant preserved by every iteration of `roStep` starting from `(true, [(k, tt)])`. -/
private def WorklistInv (k N : ℕ) (s : Bool × List (ℕ × List Bool)) : Prop :=
  (∀ p ∈ s.2, 1 ≤ p.1 ∧ p.2.length = 2 ^ p.1) ∧
  (s.2.map Prod.fst).sum ≤ k ∧
  (s.2.map fun p => p.2.length).sum ≤ N

private theorem two_pow_add_two_pow_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ a + 2 ^ b ≤ 2 ^ (a + b) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  have h1 : 1 ≤ 2 ^ a' := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b' := Nat.one_le_two_pow
  have hmul : 2 ^ a' + 2 ^ b' ≤ 2 * (2 ^ a' * 2 ^ b') := by nlinarith
  calc 2 ^ (a' + 1) + 2 ^ (b' + 1)
      = 2 * (2 ^ a' + 2 ^ b') := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    _ ≤ 2 * (2 * (2 ^ a' * 2 ^ b')) := Nat.mul_le_mul_left 2 hmul
    _ = 2 ^ (a' + 1 + (b' + 1)) := by
      rw [Nat.pow_add, Nat.pow_succ, Nat.pow_succ]; ring

private theorem worklistInv_step {k N : ℕ} {s : Bool × List (ℕ × List Bool)}
    (h : WorklistInv k N s) : WorklistInv k N (roStep s) := by
  rcases s with ⟨ok, wl⟩
  cases ok with
  | false => exact ⟨by simp [roStep], by simp [roStep], by simp [roStep]⟩
  | true =>
    cases wl with
    | nil => exact ⟨by simp [roStep], by simp [roStep], by simp [roStep]⟩
    | cons item rest =>
      rcases item with ⟨kᵢ, ttᵢ⟩
      obtain ⟨hwf, hsumK, hsumN⟩ := h
      have hkᵢ1 : 1 ≤ kᵢ := (hwf (kᵢ, ttᵢ) (List.mem_cons_self ..)).1
      have hlenᵢ : ttᵢ.length = 2 ^ kᵢ := (hwf (kᵢ, ttᵢ) (List.mem_cons_self ..)).2
      have hwf_rest : ∀ q ∈ rest, 1 ≤ q.1 ∧ q.2.length = 2 ^ q.1 := fun q hq =>
        hwf q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.sum_cons] at hsumK hsumN
      by_cases hle1 : kᵢ ≤ 1
      · simp only [roStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
          List.headD_cons, List.tail_cons, hle1]
        by_cases hne : (ttᵢ.getD 0 false != ttᵢ.getD 1 false) = true
        · simp only [hne, ↓reduceIte]; exact ⟨hwf_rest, by dsimp only; omega, by dsimp only; omega⟩
        · simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact ⟨by simp, by simp, by simp⟩
      · simp only [roStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons,
          List.headD_cons, List.tail_cons, hle1]
        cases hfs : findSplit ttᵢ with
        | none => exact ⟨by simp, by simp, by simp⟩
        | some sp =>
          rcases sp with ⟨isAnd, mask⟩
          obtain ⟨hmask1, hmask2', _⟩ := findSplit_some_spec hfs
          have hmask2 : mask < 2 ^ kᵢ - 1 := by omega
          dsimp only
          cases (List.range ttᵢ.length).find? (fun x => ttᵢ.getD x false == isAnd) with
          | none => exact ⟨by simp, by simp, by simp⟩
          | some x₀ =>
            obtain ⟨_, _, _, _, _, _, hlenLR⟩ := maskVars_props kᵢ mask (by omega)
            obtain ⟨hLpos, hRpos⟩ := maskVars_nonempty_of_proper hmask1 hmask2
            have h2L : 2 ^ (maskVars kᵢ mask).length ≤ 2 ^ kᵢ :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have h2R : 2 ^ (maskVars kᵢ ((2 ^ kᵢ - 1) - mask)).length ≤ 2 ^ kᵢ :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have h2sum : 2 ^ (maskVars kᵢ mask).length +
                2 ^ (maskVars kᵢ ((2 ^ kᵢ - 1) - mask)).length ≤ 2 ^ kᵢ := by
              calc 2 ^ (maskVars kᵢ mask).length +
                    2 ^ (maskVars kᵢ ((2 ^ kᵢ - 1) - mask)).length
                  ≤ 2 ^ ((maskVars kᵢ mask).length +
                      (maskVars kᵢ ((2 ^ kᵢ - 1) - mask)).length) :=
                    two_pow_add_two_pow_le hLpos hRpos
                _ = 2 ^ kᵢ := by rw [hlenLR]
            refine ⟨fun q hq => ?_, ?_, ?_⟩
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact ⟨hLpos, by simp [extractLeftTT, hlenᵢ, Nat.min_eq_right h2L]⟩
              · rcases List.mem_cons.mp hq with rfl | hq
                · exact ⟨by simpa [extractRightTT, hlenᵢ] using hRpos,
                    by simp [extractRightTT, hlenᵢ, Nat.min_eq_right h2R]⟩
                · exact hwf_rest q hq
            · simp only [List.map_cons, List.sum_cons, extractLeftTT, extractRightTT, hlenᵢ]; omega
            · simp only [List.map_cons, List.sum_cons, extractLeftTT, extractRightTT,
                List.length_map, List.length_range, hlenᵢ, Nat.min_eq_right h2L,
                Nat.min_eq_right h2R] at hsumN ⊢
              omega

private theorem encList_worklist_length_le (wl : List (ℕ × List Bool)) :
    (encList (encPair encUnary encBits) wl).length ≤
      4 * (wl.map Prod.fst).sum + 2 * (wl.map fun p => p.2.length).sum + 3 * wl.length := by
  induction wl with
  | nil => simp
  | cons p rest ih =>
    simp only [encList_cons, List.length_append, length_frame, length_encPair, encUnary_apply,
      List.length_replicate, encBits_apply, List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **`isReadOnce` is computable in polynomial time** under `encPair encUnary encBits → encBool`. -/
@[fun_prop]
theorem computableInPolyTime_isReadOnce :
    ComputableInPolyTime (fun p : ℕ × List Bool => isReadOnce p.1 p.2)
      (encPair encUnary encBits) encBool := by
  let encSt := encPair encBool (encList (encPair encUnary encBits))
  let guard : ℕ × List Bool → Bool := fun p =>
    decide (1 ≤ p.1) && (p.1 == Nat.clog 2 p.2.length) &&
      (2 ^ Nat.clog 2 p.2.length == p.2.length)
  have hguard_pt : ComputableInPolyTime guard (encPair encUnary encBits) encBool := by
    unfold guard
    have hpow : ComputableInPolyTime (fun p : ℕ × List Bool => 2 ^ Nat.clog 2 p.2.length)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.unary_pow_clog_const
        ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.snd _ _)) 2 2
    fun_prop
  let countFn : ℕ × List Bool → ℕ := fun p => 2 * (if guard p then p.1 else 0)
  let initFn : ℕ × List Bool → Bool × List (ℕ × List Bool) := fun p =>
    (true, [(if guard p then p.1 else 0, p.2)])
  have hcount : ComputableInPolyTime countFn (encPair encUnary encBits) encUnary := by
    unfold countFn; fun_prop
  have hinit : ComputableInPolyTime initFn (encPair encUnary encBits) encSt := by
    unfold initFn encSt; fun_prop
  let B : ℕ × List Bool → ℕ := fun p => 10 * (p.1 + p.2.length + 1)
  have hB : PolyBounded (fun p : ℕ × List Bool => (encPair encUnary encBits p).length) B := by
    refine PolyBounded.of_forall_le 10 1 fun p => ?_
    simp only [B, length_encPair, encUnary_apply, List.length_replicate, encBits_apply, pow_one]
    omega
  have hiter : ComputableInPolyTime (fun p => roStep^[countFn p] (initFn p))
      (encPair encUnary encBits) encSt := by
    refine ComputableInPolyTime.iterate hcount hinit computableInPolyTime_roStep hB ?_
    intro ⟨k, tt⟩ i hi
    by_cases hg : guard (k, tt) = true
    · have hg' := hg
      simp only [guard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hg'
      obtain ⟨⟨hk1, hklog⟩, hpow⟩ := hg'
      have hlen : tt.length = 2 ^ k := by rw [hklog, hpow]
      have hinv0 : WorklistInv k tt.length (initFn (k, tt)) := by
        refine ⟨?_, ?_, ?_⟩
        · intro p hp
          simp only [initFn, hg, ↓reduceIte, List.mem_singleton] at hp
          subst hp; exact ⟨hk1, hlen⟩
        · simp [initFn, hg]
        · simp [initFn, hg]
      have hinvi : WorklistInv k tt.length (roStep^[i] (initFn (k, tt))) := by
        clear hi
        induction i with
        | zero => exact hinv0
        | succ m ihm => rw [Function.iterate_succ_apply']; exact worklistInv_step ihm
      have hlen_wl : (roStep^[i] (initFn (k, tt))).2.length ≤ k := by
        have hle : ∀ l : List (ℕ × List Bool), (∀ p ∈ l, 1 ≤ p.1) →
            l.length ≤ (l.map Prod.fst).sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons q qs ihq =>
            intro hq
            have h1 := hq q (List.mem_cons_self ..)
            have h2 := ihq (fun r hr => hq r (List.mem_cons_of_mem _ hr))
            simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        exact (hle _ (fun p hp => (hinvi.1 p hp).1)).trans hinvi.2.1
      have h1 := encList_worklist_length_le (roStep^[i] (initFn (k, tt))).2
      have hbool_len : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
      simp only [encSt, length_encPair, hbool_len, B]
      have hsumK := hinvi.2.1
      have hsumN := hinvi.2.2
      omega
    · have hi0 : i = 0 := by simp [countFn, hg] at hi; omega
      subst hi0
      have hbool_len : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
      simp only [Function.iterate_zero_apply, initFn, hg, Bool.false_eq_true, ↓reduceIte,
        encSt, length_encPair, hbool_len, encList_cons, encList_nil, List.append_nil,
        length_frame, encUnary_apply, List.length_replicate, encBits_apply, B]
      omega
  have heq : (fun p : ℕ × List Bool => isReadOnce p.1 p.2) = fun p =>
      if guard p then
        let res := roStep^[countFn p] (initFn p)
        res.1 && res.2.isEmpty
      else false := by
    funext p; unfold isReadOnce
    by_cases h : guard p = true
    · have h' := h; dsimp only [guard] at h'
      simp only [h, h', ↓reduceIte, countFn, initFn]
    · have h' := h; dsimp only [guard] at h'
      simp only [h, h', Bool.false_eq_true, ↓reduceIte]
  rw [heq]
  have hres1 : ComputableInPolyTime (fun p => (roStep^[countFn p] (initFn p)).1)
      (encPair encUnary encBits) encBool := hiter.fst'
  have hres2 : ComputableInPolyTime (fun p => (roStep^[countFn p] (initFn p)).2.isEmpty)
      (encPair encUnary encBits) encBool :=
    (ComputableInPolyTime.listIsEmpty' (encPair encUnary encBits)).comp hiter.snd'
  exact ComputableInPolyTime.ite hguard_pt
    (ComputableInPolyTime.bool_and.comp (hres1.prod hres2))
    (ComputableInPolyTime.const false)

end CslibFrontier.Circuits.Boolean
