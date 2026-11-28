/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming.EllipsoidCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Tactic.OptionMatch
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Time Complexity of Rational Linear Programming Feasibility

This module proves that `ellipsoidDecide` (defined and verified in
`EllipsoidCore`) runs in deterministic polynomial time on multi-tape
Turing machines, establishing `LPFeasibility ∈ P LPFeasibility.encSystem` unconditionally under
standard Lean axioms.

## Main results

* `natSqrtBin_poly`: `natSqrtBin` is computable in polynomial time.
* `ellipsoidDecide_computableInPolyTime`: `ellipsoidDecide` is
  computable in polynomial time.
* `lpFeasibility_mem_P`: `LPFeasibility ∈ P LPFeasibility.encSystem`.-/

public section

namespace CslibFrontier.Computability.Complexity.Problems.LinearProgramming

open Matrix Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Mathlib.Tactic.Matrix

/-! ### Polynomial-Time Complexity of `natSqrtBin` and `ellipsoidDecide` -/

section PolyTime

attribute [local irreducible] encIntBin encNat encUnary encPair encList

private theorem encIntBin_length_le_of_abs_le {z : ℤ} {M : ℕ} (h : |z| ≤ (M : ℤ)) :
    (encIntBin z).length ≤ M.size + 1 := by
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ M := Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using h)
  exact Nat.add_le_add_right (Nat.size_le_size h1) 1

private theorem length_encList_intBin_le_bound {w : List ℤ} {r B : ℕ}
    (hlen : w.length ≤ r) (hB : ∀ z ∈ w, |z| ≤ (B : ℤ)) :
    (encList encIntBin w).length ≤ r * (2 * (B.size + 1) + 2) := by
  have h := length_encList_le encIntBin w (b := B.size + 1)
    (fun z hz => encIntBin_length_le_of_abs_le (hB z hz))
  exact h.trans (Nat.mul_le_mul hlen (by omega))

private theorem length_encIntTable_le_bound {H : List (List ℤ)} {c r B : ℕ}
    (hlen : H.length ≤ c) (hcol : ∀ row ∈ H, row.length ≤ r)
    (hB : ∀ row ∈ H, ∀ z ∈ row, |z| ≤ (B : ℤ)) :
    (encIntTable H).length ≤ c * (2 * (r * (2 * (B.size + 1) + 2)) + 2) := by
  have h := length_encList_le (encList encIntBin) H (b := r * (2 * (B.size + 1) + 2))
    (fun row hrow => length_encList_intBin_le_bound (hcol row hrow) (hB row hrow))
  exact h.trans (Nat.mul_le_mul hlen (by omega))

private theorem natSqrtStep_poly :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => natSqrtStep p.1 p.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by
  let encP := encPair encNat (encPair encNat encNat)
  have hm : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1) encP encNat := fst _ _
  have hlo : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1) encP encNat := (snd _ _).fst'
  have hhi : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2) encP encNat := (snd _ _).snd'
  have hmid : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => (p.2.1 + p.2.2) >>> 1) encP encNat :=
    binary_shiftRight.comp ((binary_add.comp (hlo.prod hhi)).prod (const 1))
  have hcond : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => decide (((p.2.1 + p.2.2) >>> 1) * ((p.2.1 + p.2.2) >>> 1) ≤ p.1))
      encP encBool :=
    binary_le.comp ((binary_mul.comp (hmid.prod hmid)).prod hm)
  have hres := hcond.ite_decide (hmid.prod hhi) (hlo.prod hmid)
  have hfeq : (fun p : ℕ × (ℕ × ℕ) =>
      if ((p.2.1 + p.2.2) >>> 1) * ((p.2.1 + p.2.2) >>> 1) ≤ p.1 then
        ((p.2.1 + p.2.2) >>> 1, p.2.2)
      else (p.2.1, (p.2.1 + p.2.2) >>> 1)) =
      fun p : ℕ × (ℕ × ℕ) => natSqrtStep p.1 p.2 := by funext p; rfl
  exact hfeq ▸ hres

private theorem natSqrtBin_states_bound (m i : ℕ) (hi : i ≤ m.size) :
    (encPair encNat encNat ((natSqrtStep m)^[i] (0, 2 ^ m.size))).length ≤
      4 * ((encNat m).length + 1) ^ 1 := by
  obtain ⟨-, -, hlt, -, hle⟩ := natSqrtBin_inv m i hi
  have h1 : (encNat ((natSqrtStep m)^[i] (0, 2 ^ m.size)).1).length ≤ m.size :=
    length_encNat_le_of_lt_two_pow (hlt.trans_le hle)
  have h2 : (encNat ((natSqrtStep m)^[i] (0, 2 ^ m.size)).2).length ≤ m.size + 1 :=
    length_encNat_le_of_le_two_pow hle
  have hsz : (encNat m).length = m.size := by rw [encNat_apply, Nat.size_eq_bits_len]
  rw [length_encPair, hsz, pow_one]
  omega

/-- `natSqrtBin` is computable in polynomial time on binary naturals `encNat`. -/
theorem natSqrtBin_poly : ComputableInPolyTime natSqrtBin encNat encNat := by
  have hiter := iterateWith (encIn := encNat) (encPar := encNat) (encState := encPair encNat encNat)
    (par := id) (count := Nat.size) (init := fun m => (0, 2 ^ m.size)) (step := natSqrtStep)
    id' binary_size ((const 0).prod (binary_two_pow.comp binary_size)) natSqrtStep_poly
    (PolyBounded.of_forall_le 4 1 fun _ => le_rfl) natSqrtBin_states_bound
  exact hiter.fst'

private theorem boxSep_states_bound (p : (ℕ × (ℤ × List ℤ))) (k : ℕ)
    (_hk : k ≤ (List.range p.1).length) :
    let step : Option (List ℤ) → ℕ → Option (List ℤ) := fun acc j =>
      match acc with
      | some a => some a
      | none =>
        let v := p.2.2.getD j 0
        if p.2.1 < v then some ((List.range p.1).map fun m => if m = j then (1 : ℤ) else 0)
        else if v < -p.2.1 then some ((List.range p.1).map fun m => if m = j then (-1 : ℤ) else 0)
        else none
    (encOption (encList encIntBin) (((List.range p.1).take k).foldl step none)).length ≤
      20 * ((encPair encUnary (encPair encIntBin (encList encIntBin)) p).length + 1) ^ 2 := by
  intro step
  set L := (encPair encUnary (encPair encIntBin (encList encIntBin)) p).length
  have hnL : p.1 ≤ L := by
    have h := length_le_encPair_left encUnary (encPair encIntBin (encList encIntBin)) p
    rwa [show (encUnary p.1).length = p.1 by simp [encUnary_apply]] at h
  have hinv : ∀ l : List ℕ, ∀ a : List ℤ, l.foldl step none = some a →
      a.length ≤ p.1 ∧ ∀ z ∈ a, |z| ≤ (1 : ℤ) := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro a h
      simp only [List.foldl_cons] at h
      dsimp only [step] at h
      split_ifs at h with h1 h2
      · rw [foldl_some_stays step (fun _ _ => rfl)] at h
        injection h with ha; subst ha
        refine ⟨by simp, fun z hz => ?_⟩
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp hz
        split_ifs <;> norm_num
      · rw [foldl_some_stays step (fun _ _ => rfl)] at h
        injection h with ha; subst ha
        refine ⟨by simp, fun z hz => ?_⟩
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp hz
        split_ifs <;> norm_num
      · exact ih a h
  cases hres : ((List.range p.1).take k).foldl step none with
  | none =>
    have h0 : (encOption (encList encIntBin) none).length ≤ 2 := by
      simp [encOption]
    nlinarith
  | some a =>
    obtain ⟨hlen, hbd⟩ := hinv _ a hres
    have ha_len : (encList encIntBin a).length ≤ L * (2 * ((1 : ℕ).size + 1) + 2) :=
      length_encList_intBin_le_bound (hlen.trans hnL) hbd
    have h1sz : (1 : ℕ).size = 1 := by decide
    rw [h1sz] at ha_len
    have hopt : (encOption (encList encIntBin) (some a)).length =
        (encList encIntBin a).length + 1 := by simp [encOption]
    rw [hopt]
    nlinarith

private theorem boxSep_poly :
    ComputableInPolyTime (fun p : ℕ × (ℤ × List ℤ) => boxSep p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encIntBin (encList encIntBin))) (encOption (encList encIntBin))
        := by
  let encP := encPair encUnary (encPair encIntBin (encList encIntBin))
  let encSt := encOption (encList encIntBin)
  let encS := encPair (encPair encP encSt) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ => p.1.1.1)
      encS encUnary := (fst _ _).fst'.fst'
  have hQ : ComputableInPolyTime (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ => p.1.1.2.1)
      encS encIntBin := (fst _ _).fst'.snd'.fst'
  have hc : ComputableInPolyTime (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ => p.1.1.2.2)
      encS (encList encIntBin) := (fst _ _).fst'.snd'.snd'
  have hacc : ComputableInPolyTime (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ => p.1.2)
      encS encSt := (fst _ _).snd'
  have hj : ComputableInPolyTime (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ => p.2)
      encS encUnary := snd _ _
  have hv : ComputableInPolyTime
      (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ => p.1.1.2.2.getD p.2 0)
      encS encIntBin := (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp (hc.prod hj)
  have hePos : ComputableInPolyTime
      (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ =>
        (List.range p.1.1.1).map fun k => if k = p.2 then (1 : ℤ) else 0)
      encS (encList encIntBin) :=
    mapWithInput (unary_range' hn)
      ((decide_eq' (snd _ _) (hj.comp (fst _ _))).ite_decide (const 1) (const 0))
  have heNeg : ComputableInPolyTime
      (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ =>
        (List.range p.1.1.1).map fun k => if k = p.2 then (-1 : ℤ) else 0)
      encS (encList encIntBin) :=
    mapWithInput (unary_range' hn)
      ((decide_eq' (snd _ _) (hj.comp (fst _ _))).ite_decide (const (-1)) (const 0))
  have hnoneBranch : ComputableInPolyTime
      (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ =>
        if p.1.1.2.1 < p.1.1.2.2.getD p.2 0 then
          some ((List.range p.1.1.1).map fun k => if k = p.2 then (1 : ℤ) else 0)
        else if p.1.1.2.2.getD p.2 0 < -p.1.1.2.1 then
          some ((List.range p.1.1.1).map fun k => if k = p.2 then (-1 : ℤ) else 0)
        else none)
      encS encSt :=
    (intBin_lt' hQ hv).ite_decide ((optionSome (encList encIntBin)).comp hePos)
      ((intBin_lt' hv (intBin_neg.comp hQ)).ite_decide
        ((optionSome (encList encIntBin)).comp heNeg) (const none))
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × (ℤ × List ℤ)) × Option (List ℤ)) × ℕ =>
        match p.1.2 with
        | some a => some a
        | none =>
          if p.1.1.2.1 < p.1.1.2.2.getD p.2 0 then
            some ((List.range p.1.1.1).map fun k => if k = p.2 then (1 : ℤ) else 0)
          else if p.1.1.2.2.getD p.2 0 < -p.1.1.2.1 then
            some ((List.range p.1.1.1).map fun k => if k = p.2 then (-1 : ℤ) else 0)
          else none)
      encS encSt := by
    option_match_to_elim
    exact ComputableInPolyTime.optionElimWithInput hacc hnoneBranch
      ((optionSome (encList encIntBin)).comp (snd encS (encList encIntBin)))
  have hres := foldlWith (encIn := encP) (encA := encUnary) (encB := encSt) (encL :=
    encList encUnary) (encP := encP) (par := id) (list :=
      fun p : ℕ × (ℤ × List ℤ) => List.range p.1)
    (init := fun _ => (none : Option (List ℤ)))
    (step := fun (par : ℕ × (ℤ × List ℤ)) acc j =>
      match acc with
      | some a => some a
      | none =>
        if par.2.1 < par.2.2.getD j 0 then
          some ((List.range par.1).map fun k => if k = j then (1 : ℤ) else 0)
        else if par.2.2.getD j 0 < -par.2.1 then
          some ((List.range par.1).map fun k => if k = j then (-1 : ℤ) else 0)
        else none)
    id' (unary_range' (fst _ _)) (const none) hstep
    (PolyBounded.of_forall_le 20 2 fun _ => le_rfl) boxSep_states_bound
  have hfeq : (fun p : ℕ × (ℤ × List ℤ) =>
      (List.range p.1).foldl (fun acc j =>
        match acc with
        | some a => some a
        | none =>
          if p.2.1 < p.2.2.getD j 0 then
            some ((List.range p.1).map fun k => if k = j then (1 : ℤ) else 0)
          else if p.2.2.getD j 0 < -p.2.1 then
            some ((List.range p.1).map fun k => if k = j then (-1 : ℤ) else 0)
          else none) none) =
      fun p : ℕ × (ℤ × List ℤ) => boxSep p.1 p.2.1 p.2.2 := by funext p; rfl
  exact hfeq ▸ hres

private theorem rowSep_states_bound
    (p : (List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) (k : ℕ)
    (_hk : k ≤ p.1.1.length) :
    let step : Option (List ℤ) → LinearInequality → Option (List ℤ) := fun acc c =>
      match acc with
      | some a => some a
      | none =>
        let dot := ListMatrix.dotProduct p.1.2 c.coeffs p.2.2.2
        if p.2.1 * (p.2.2.1 * c.bound + 1) < p.2.2.1 * dot then
          some ((List.range p.1.2).map fun j => c.coeffs.getD j 0)
        else none
    (encOption (encList encIntBin) ((p.1.1.take k).foldl step none)).length ≤
      20 * ((encPair (encPair LPFeasibility.encSystem encUnary)
        (encPair encIntBin (encPair encIntBin (encList encIntBin))) p).length + 1) ^ 2 := by
  intro step
  set L := (encPair (encPair LPFeasibility.encSystem encUnary)
    (encPair encIntBin (encPair encIntBin (encList encIntBin))) p).length
  have hCL : (LPFeasibility.encSystem p.1.1).length ≤ L :=
    (length_le_encPair_left LPFeasibility.encSystem encUnary p.1).trans
      (length_le_encPair_left _ _ p)
  have hnL : p.1.2 ≤ L := by
    have h := (length_le_encPair_right LPFeasibility.encSystem encUnary p.1).trans
      (length_le_encPair_left (encPair LPFeasibility.encSystem encUnary)
        (encPair encIntBin (encPair encIntBin (encList encIntBin))) p)
    rwa [show (encUnary p.1.2).length = p.1.2 by simp [encUnary_apply]] at h
  have hinv : ∀ l : List LinearInequality, (∀ c ∈ l, c ∈ p.1.1) → ∀ a : List ℤ,
      l.foldl step none = some a →
      a.length ≤ p.1.2 ∧ ∀ z ∈ a, |z| ≤ ((2 ^ L : ℕ) : ℤ) := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons c cs ih =>
      intro hmem a h
      simp only [List.foldl_cons] at h
      dsimp only [step] at h
      split_ifs at h with h1
      · rw [foldl_some_stays step (fun _ _ => rfl)] at h
        injection h with ha; subst ha
        refine ⟨by simp, fun z hz => ?_⟩
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz
        by_cases hj : j < c.coeffs.length
        · rw [List.getD_eq_getElem _ _ hj]
          exact (abs_entry_le_two_pow_enc (hmem c (List.mem_cons_self ..))
            (Or.inl (List.getElem_mem hj))).trans
            (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hCL))
        · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity
      · exact ih (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc')) a h
  cases hres : (p.1.1.take k).foldl step none with
  | none =>
    have h0 : (encOption (encList encIntBin) none).length ≤ 2 := by simp [encOption]
    nlinarith
  | some a =>
    obtain ⟨hlen, hbd⟩ := hinv _ (fun c hc => List.mem_of_mem_take hc) a hres
    have ha_len : (encList encIntBin a).length ≤ L * (2 * ((2 ^ L).size + 1) + 2) :=
      length_encList_intBin_le_bound (hlen.trans hnL) hbd
    have hsz : (2 ^ L).size = L + 1 := Nat.size_pow
    rw [hsz] at ha_len
    have hopt : (encOption (encList encIntBin) (some a)).length =
        (encList encIntBin a).length + 1 := by simp [encOption]
    rw [hopt]
    nlinarith

private theorem rowSep_poly :
    ComputableInPolyTime
      (fun p : (List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ)) =>
        rowSep p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair LPFeasibility.encSystem encUnary)
        (encPair encIntBin (encPair encIntBin (encList encIntBin))))
      (encOption (encList encIntBin)) := by
  let encP := encPair (encPair LPFeasibility.encSystem encUnary)
    (encPair encIntBin (encPair encIntBin (encList encIntBin)))
  let encSt := encOption (encList encIntBin)
  let encS := encPair (encPair encP encSt) encLinearInequality
  have hn : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => p.1.1.1.2) encS encUnary := (fst _ _).fst'.fst'.snd'
  have hQ : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => p.1.1.2.1) encS encIntBin := (fst _ _).fst'.snd'.fst'
  have h2e : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => p.1.1.2.2.1) encS encIntBin := (fst _ _).fst'.snd'.snd'.fst'
  have hcInt : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => p.1.1.2.2.2) encS (encList encIntBin) := (fst _ _).fst'.snd'.snd'.snd'
  have hacc : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => p.1.2) encS encSt := (fst _ _).snd'
  have hrow : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => p.2) encS encLinearInequality := snd _ _
  have hcoeffs : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => p.2.coeffs) encS (encList encIntBin) := by
    have : ComputableInPolyTime LinearInequality.coeffs encLinearInequality (encList encIntBin)
      := by
      fun_prop
    exact this.comp hrow
  have hbound : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => p.2.bound) encS encIntBin := by
    have : ComputableInPolyTime LinearInequality.bound encLinearInequality encIntBin := by
      fun_prop
    exact this.comp hrow
  have hdot : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => ListMatrix.dotProduct p.1.1.1.2 p.2.coeffs p.1.1.2.2.2)
      encS encIntBin :=
    listDotProduct.comp (hn.prod (hcoeffs.prod hcInt))
  have hlhs := intBin_mul' hQ (intBin_add' (intBin_mul' h2e hbound) (const 1))
  have hrhs := intBin_mul' h2e hdot
  have hvec : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality => (List.range p.1.1.1.2).map fun j => p.2.coeffs.getD j 0)
      encS (encList encIntBin) :=
    mapWithInput (unary_range' hn)
      ((ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp
        ((hcoeffs.comp (fst _ _)).prod (snd _ _)))
  have hnoneBranch := (intBin_lt' hlhs hrhs).ite_decide
    ((optionSome (encList encIntBin)).comp hvec) (const none)
  have hstep : ComputableInPolyTime
      (fun p : (((List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) × Option (List ℤ)) ×
        LinearInequality =>
        match p.1.2 with
        | some a => some a
        | none =>
          if p.1.1.2.1 * (p.1.1.2.2.1 * p.2.bound + 1) <
              p.1.1.2.2.1 * ListMatrix.dotProduct p.1.1.1.2 p.2.coeffs p.1.1.2.2.2 then
            some ((List.range p.1.1.1.2).map fun j => p.2.coeffs.getD j 0)
          else none)
      encS encSt := by
    option_match_to_elim
    exact ComputableInPolyTime.optionElimWithInput hacc hnoneBranch
      ((optionSome (encList encIntBin)).comp (snd encS (encList encIntBin)))
  have hres := foldlWith (encIn := encP) (encA := encLinearInequality) (encB := encSt) (encL :=
    LPFeasibility.encSystem) (encP := encP) (par := id)
    (list := fun p : (List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ)) => p.1.1)
    (init := fun _ => (none : Option (List ℤ)))
    (step := fun (par : (List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ))) acc c =>
      match acc with
      | some a => some a
      | none =>
        if par.2.1 * (par.2.2.1 * c.bound + 1) <
            par.2.2.1 * ListMatrix.dotProduct par.1.2 c.coeffs par.2.2.2 then
          some ((List.range par.1.2).map fun j => c.coeffs.getD j 0)
        else none)
    id' ((fst _ _).fst') (const none) hstep
    (PolyBounded.of_forall_le 20 2 fun _ => le_rfl) rowSep_states_bound
  have hfeq : (fun p : (List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ)) =>
      p.1.1.foldl (fun acc c =>
        match acc with
        | some a => some a
        | none =>
          if p.2.1 * (p.2.2.1 * c.bound + 1) <
              p.2.2.1 * ListMatrix.dotProduct p.1.2 c.coeffs p.2.2.2 then
            some ((List.range p.1.2).map fun j => c.coeffs.getD j 0)
          else none) none) =
      fun p : (List LinearInequality × ℕ) × (ℤ × (ℤ × List ℤ)) =>
        rowSep p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2 := by funext p; rfl
  exact hfeq ▸ hres

private theorem ellUpdate_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ =>
        ellUpdate p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encIntBin) (encPair (encList encIntBin) encIntTable))
        (encList encIntBin))
      (encPair (encList encIntBin) encIntTable) := by
  let encP := encPair (encPair (encPair encUnary encIntBin)
    (encPair (encList encIntBin) encIntTable)) (encList encIntBin)
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ => p.1.1.1) encP encUnary :=
    (fst _ _).fst'.fst'
  have hQ : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ => p.1.1.2) encP encIntBin :=
    (fst _ _).fst'.snd'
  have hc : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ => p.1.2.1)
      encP (encList encIntBin) := (fst _ _).snd'.fst'
  have hA : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ => p.1.2.2) encP encIntTable :=
    (fst _ _).snd'.snd'
  have ha : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ => p.2)
      encP (encList encIntBin) := snd _ _
  have hgInt : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ =>
        (List.range p.1.1.1).map fun i => ListMatrix.dotProduct p.1.1.1 (p.1.2.2.getD i []) p.2)
      encP (encList encIntBin) := by
    refine mapWithInput (unary_range' hn) ?_
    have hrow := (ComputableInPolyTime.listGetD (encA := encList encIntBin) []).comp
      ((hA.comp (fst _ _)).prod (snd _ _))
    exact listDotProduct.comp ((hn.comp (fst _ _)).prod (hrow.prod (ha.comp (fst _ _))))
  have hsInt : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ =>
        ListMatrix.dotProduct p.1.1.1 p.2
          ((List.range p.1.1.1).map fun i => ListMatrix.dotProduct p.1.1.1 (p.1.2.2.getD i []) p.2))
      encP encIntBin :=
    listDotProduct.comp (hn.prod (ha.prod hgInt))
  have hrInt : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ =>
        (natSqrtBin (p.1.1.2 * ListMatrix.dotProduct p.1.1.1 p.2
          ((List.range p.1.1.1).map fun i =>
            ListMatrix.dotProduct p.1.1.1 (p.1.2.2.getD i []) p.2)).natAbs : ℤ))
      encP encIntBin :=
    intBin_natCast.comp (natSqrtBin_poly.comp (intBin_natAbs.comp (intBin_mul' hQ hsInt)))
  have hn1 : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ => ((p.1.1.1 + 1 : ℕ) : ℤ))
      encP encIntBin := intBin_natCast_unary.comp (unary_add.comp (hn.prod (const 1)))
  have hc' : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ =>
        (List.range p.1.1.1).map fun i =>
          p.1.2.1.getD i 0 -
            (p.1.1.2 * ((List.range p.1.1.1).map fun i =>
              ListMatrix.dotProduct p.1.1.1 (p.1.2.2.getD i []) p.2).getD i 0).ediv
              (((p.1.1.1 + 1 : ℕ) : ℤ) *
                (natSqrtBin (p.1.1.2 * ListMatrix.dotProduct p.1.1.1 p.2
                  ((List.range p.1.1.1).map fun i =>
                    ListMatrix.dotProduct p.1.1.1 (p.1.2.2.getD i []) p.2)).natAbs : ℤ)))
      encP (encList encIntBin) := by
    refine mapWithInput (unary_range' hn) ?_
    have hci := (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp
      ((hc.comp (fst _ _)).prod (snd _ _))
    have hgi := (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp
      ((hgInt.comp (fst _ _)).prod (snd _ _))
    exact intBin_sub' hci
      (intBin_ediv' (intBin_mul' (hQ.comp (fst _ _)) hgi)
        (intBin_mul' (hn1.comp (fst _ _)) (hrInt.comp (fst _ _))))
  have hDθZ : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ =>
        ((16 * p.1.1.1 * (p.1.1.1 + 1) : ℕ) : ℤ)) encP encIntBin :=
    intBin_natCast_unary.comp
      (unary_mul.comp
        ((unary_mul.comp ((const 16).prod hn)).prod (unary_add.comp (hn.prod (const 1)))))
  have hnZ : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ => (p.1.1.1 : ℤ)) encP encIntBin :=
    intBin_natCast_unary.comp hn
  have hnZ2 : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ => (p.1.1.1 : ℤ) ^ 2)
      encP encIntBin := intBin_pow' hnZ (const 2)
  have hden := intBin_mul' (intBin_mul' (intBin_mul' hDθZ (intBin_sub' hnZ2 (const 1)))
    (intBin_add' hnZ (const 1))) hsInt
  have hcoef := intBin_mul' (intBin_add' hDθZ (const 3)) hnZ2
  have hA' : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ =>
        let gInt := (List.range p.1.1.1).map fun i =>
          ListMatrix.dotProduct p.1.1.1 (p.1.2.2.getD i []) p.2
        let sInt := ListMatrix.dotProduct p.1.1.1 p.2 gInt
        let DθZ : ℤ := ((16 * p.1.1.1 * (p.1.1.1 + 1) : ℕ) : ℤ)
        let nZ : ℤ := (p.1.1.1 : ℤ)
        let den : ℤ := DθZ * (nZ ^ 2 - 1) * (nZ + 1) * sInt
        (List.range p.1.1.1).map fun i =>
          (List.range p.1.1.1).map fun j =>
            ((DθZ + 3) * nZ ^ 2 *
              ((nZ + 1) * sInt * (p.1.2.2.getD i []).getD j 0 -
                2 * gInt.getD i 0 * gInt.getD j 0)).ediv den)
      encP encIntTable := by
    refine mapWithInput (unary_range' hn) ?_
    refine mapWithInput (unary_range' (hn.comp (fst _ _))) ?_
    let enc1 := encPair encP encUnary
    let enc2 := encPair enc1 encUnary
    have hp : ComputableInPolyTime
        (fun q : ((((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ) × ℕ) × ℕ => q.1.1) enc2 encP :=
      (fst _ _).fst'
    have hi : ComputableInPolyTime
        (fun q : ((((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ) × ℕ) × ℕ => q.1.2)
        enc2 encUnary := (fst _ _).snd'
    have hj : ComputableInPolyTime
        (fun q : ((((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ) × ℕ) × ℕ => q.2)
        enc2 encUnary := snd _ _
    have hAij : ComputableInPolyTime
        (fun q : ((((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ) × ℕ) × ℕ =>
          (q.1.1.1.2.2.getD q.1.2 []).getD q.2 0) enc2 encIntBin :=
      (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp
        (((ComputableInPolyTime.listGetD (encA := encList encIntBin) []).comp
          ((hA.comp hp).prod hi)).prod hj)
    have hgi := (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp
      ((hgInt.comp hp).prod hi)
    have hgj := (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp
      ((hgInt.comp hp).prod hj)
    have hnum := intBin_mul' (hcoef.comp hp)
      (intBin_sub' (intBin_mul' (intBin_mul' (intBin_add' (hnZ.comp hp) (const 1)) (hsInt.comp hp))
        hAij) (intBin_mul' (intBin_mul' (const 2) hgi) hgj))
    exact intBin_ediv' hnum (hden.comp hp)
  have hres := hc'.prod hA'
  have hfeq : (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ =>
      ((List.range p.1.1.1).map fun i =>
        p.1.2.1.getD i 0 -
          (p.1.1.2 * ((List.range p.1.1.1).map fun i =>
            ListMatrix.dotProduct p.1.1.1 (p.1.2.2.getD i []) p.2).getD i 0).ediv
            (((p.1.1.1 + 1 : ℕ) : ℤ) *
              (natSqrtBin (p.1.1.2 * ListMatrix.dotProduct p.1.1.1 p.2
                ((List.range p.1.1.1).map fun i =>
                  ListMatrix.dotProduct p.1.1.1 (p.1.2.2.getD i []) p.2)).natAbs : ℤ)),
       let gInt := (List.range p.1.1.1).map fun i =>
         ListMatrix.dotProduct p.1.1.1 (p.1.2.2.getD i []) p.2
       let sInt := ListMatrix.dotProduct p.1.1.1 p.2 gInt
       let DθZ : ℤ := ((16 * p.1.1.1 * (p.1.1.1 + 1) : ℕ) : ℤ)
       let nZ : ℤ := (p.1.1.1 : ℤ)
       let den : ℤ := DθZ * (nZ ^ 2 - 1) * (nZ + 1) * sInt
       (List.range p.1.1.1).map fun i =>
         (List.range p.1.1.1).map fun j =>
           ((DθZ + 3) * nZ ^ 2 *
             ((nZ + 1) * sInt * (p.1.2.2.getD i []).getD j 0 -
               2 * gInt.getD i 0 * gInt.getD j 0)).ediv den)) =
      fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ =>
        ellUpdate p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by funext p; rfl
  exact hfeq ▸ hres

private abbrev encEllParam : EllParam ↪ List Bool :=
  encPair (encPair LPFeasibility.encSystem encUnary)
    (encPair encIntBin (encPair encIntBin encIntBin))

private abbrev encEllState : EllState ↪ List Bool :=
  encPair encBool (encPair (encList encIntBin) encIntTable)

private theorem ellStep_poly :
    ComputableInPolyTime (fun p : EllParam × EllState => ellStep p.1 p.2)
      (encPair encEllParam encEllState) encEllState := by
  let encP := encPair encEllParam encEllState
  have hC : ComputableInPolyTime (fun p : EllParam × EllState => p.1.1.1)
      encP LPFeasibility.encSystem := (fst _ _).fst'.fst'
  have hn : ComputableInPolyTime (fun p : EllParam × EllState => p.1.1.2) encP encUnary :=
    (fst _ _).fst'.snd'
  have hQ : ComputableInPolyTime (fun p : EllParam × EllState => p.1.2.1) encP encIntBin :=
    (fst _ _).snd'.fst'
  have h2e : ComputableInPolyTime (fun p : EllParam × EllState => p.1.2.2.1) encP encIntBin :=
    (fst _ _).snd'.snd'.fst'
  have hQW : ComputableInPolyTime (fun p : EllParam × EllState => p.1.2.2.2) encP encIntBin :=
    (fst _ _).snd'.snd'.snd'
  have hst : ComputableInPolyTime (fun p : EllParam × EllState => p.2) encP encEllState := snd _ _
  have hfound : ComputableInPolyTime (fun p : EllParam × EllState => p.2.1) encP encBool :=
    hst.fst'
  have hcA : ComputableInPolyTime (fun p : EllParam × EllState => p.2.2)
      encP (encPair (encList encIntBin) encIntTable) := hst.snd'
  have hc : ComputableInPolyTime (fun p : EllParam × EllState => p.2.2.1)
      encP (encList encIntBin) := hcA.fst'
  have hbox := boxSep_poly.comp (hn.prod (hQW.prod hc))
  have hrow := rowSep_poly.comp ((hC.prod hn).prod (hQ.prod (h2e.prod hc)))
  have hsep : ComputableInPolyTime
      (fun p : EllParam × EllState =>
        sepOracle p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.2.1)
      encP (encOption (encList encIntBin)) := by
    simp_rw [sepOracle_eq]
    option_match_to_elim
    exact ComputableInPolyTime.optionElimWithInput hbox hrow
      ((optionSome (encList encIntBin)).comp (snd encP (encList encIntBin)))
  have hupd : ComputableInPolyTime
      (fun q : (EllParam × EllState) × List ℤ =>
        (false, ellUpdate q.1.1.1.2 q.1.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2))
      (encPair encP (encList encIntBin)) encEllState :=
    (const false).prod
      (ellUpdate_poly.comp
        ((((hn.comp (fst _ _)).prod (hQ.comp (fst _ _))).prod (hcA.comp (fst _ _))).prod (snd _ _)))
  have hbranch : ComputableInPolyTime
      (fun p : EllParam × EllState =>
        match sepOracle p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.2.1 with
        | none => (true, p.2.2)
        | some aList => (false, ellUpdate p.1.1.2 p.1.2.1 p.2.2.1 p.2.2.2 aList))
      encP encEllState := by
    option_match_to_elim
    exact ComputableInPolyTime.optionElimWithInput hsep ((const true).prod hcA) hupd
  have hres := hfound.ite' hst hbranch
  have hfeq : (fun p : EllParam × EllState =>
      if p.2.1 then p.2
      else match sepOracle p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.2.1 with
        | none => (true, p.2.2)
        | some aList => (false, ellUpdate p.1.1.2 p.1.2.1 p.2.2.1 p.2.2.2 aList)) =
      fun p : EllParam × EllState => ellStep p.1 p.2 := by
    funext p; dsimp only [ellStep_eq]; cases p.2.1 <;> rfl
  exact hfeq ▸ hres

private theorem ell_bit_size_bound (n : ℕ) :
    (2 ^ (ellPrec n + 2 * ellR0Exp n + ellN n + 1)).size ≤ 2000 * (n + 1) ^ 4 := by
  rw [Nat.size_pow]
  dsimp only [ellPrec_eq, ellN_eq, ellK_eq, ellR0Exp_eq, ellE_eq]
  have hL : 3 * (3 * n * (n + 1) * (2 * ((3 * n + 3) * (6 * n)) + 4 * n + 7)) + 4 * n + 20 +
      2 * ((3 * n + 3) * (6 * n) + n + 3) +
      3 * n * (n + 1) * (2 * ((3 * n + 3) * (6 * n)) + 4 * n + 7) + 1 + 1 =
      432 * n ^ 4 + 912 * n ^ 3 + 600 * n ^ 2 + 126 * n + 28 := by ring
  have hR : 2000 * (n + 1) ^ 4 =
      2000 * n ^ 4 + 8000 * n ^ 3 + 12000 * n ^ 2 + 8000 * n + 2000 := by ring
  omega

private theorem ell_state_poly_arith (n Bsz : ℕ) (hBsz : Bsz ≤ 2000 * (n + 1) ^ 4) :
    2 * (1 + 2 * (n * (2 * (Bsz + 1) + 2)) + 1 +
      n * (2 * (n * (2 * (Bsz + 1) + 2)) + 2)) + 1 ≤ 100000 * (n + 1) ^ 7 := by
  have hV : n * (2 * (Bsz + 1) + 2) ≤ 4500 * (n + 1) ^ 5 := by
    have h1 : n * (2 * (Bsz + 1) + 2) ≤ (n + 1) * (4004 * (n + 1) ^ 4) :=
      Nat.mul_le_mul (Nat.le_succ n) (by nlinarith [Nat.one_le_pow 4 (n + 1) (Nat.succ_pos n)])
    have h2 : (n + 1) * (4004 * (n + 1) ^ 4) = 4004 * (n + 1) ^ 5 := by ring
    omega
  have hH : n * (2 * (n * (2 * (Bsz + 1) + 2)) + 2) ≤ 9500 * (n + 1) ^ 6 := by
    have h1 : n * (2 * (n * (2 * (Bsz + 1) + 2)) + 2) ≤ (n + 1) * (9002 * (n + 1) ^ 5) :=
      Nat.mul_le_mul (Nat.le_succ n) (by nlinarith [Nat.one_le_pow 5 (n + 1) (Nat.succ_pos n)])
    have h2 : (n + 1) * (9002 * (n + 1) ^ 5) = 9002 * (n + 1) ^ 6 := by ring
    omega
  have hp6 : (n + 1) ^ 6 ≤ (n + 1) ^ 7 := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hp5 : (n + 1) ^ 5 ≤ (n + 1) ^ 7 := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hp0 : 1 ≤ (n + 1) ^ 7 := Nat.one_le_pow 7 (n + 1) (Nat.succ_pos n)
  omega

private theorem ellLoop_states_bound (C : List LinearInequality) (t : ℕ)
    (ht : t ≤ if C.isEmpty || hasNegZeroRow C then 0 else ellN (LPFeasibility.encSystem C).length) :
    let n := (LPFeasibility.encSystem C).length
    let p := ellPrec n
    let par : EllParam := ((C, n),
      (((2 ^ p : ℕ) : ℤ), (((2 ^ ellEpsExp n : ℕ) : ℤ), ((2 ^ (p + ellWExp n) : ℕ) : ℤ))))
    let diagVal : ℤ := ((2 ^ (p + 2 * ellR0Exp n) : ℕ) : ℤ)
    (encEllState ((ellStep par)^[t] (ellInit n diagVal))).length ≤
      100000 * ((LPFeasibility.encSystem C).length + 1) ^ 7 := by
  intro n p par diagVal
  by_cases hskip : (C.isEmpty || hasNegZeroRow C) = true
  · simp only [hskip, ↓reduceIte] at ht
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0
    simp only [Function.iterate_zero_apply]
    set B : ℕ := 2 ^ (p + 2 * ellR0Exp n)
    have hc_len : (encList encIntBin (ellInit n diagVal).2.1).length ≤ n * (2 * (B.size + 1) + 2) :=
      length_encList_intBin_le_bound (by simp [ellInit_eq]) fun z hz => by
        simp only [ellInit_eq, List.mem_map] at hz; obtain ⟨_, _, rfl⟩ := hz; positivity
    have hA_len : (encIntTable (ellInit n diagVal).2.2).length ≤
        n * (2 * (n * (2 * (B.size + 1) + 2)) + 2) :=
      length_encIntTable_le_bound (by simp [ellInit_eq])
        (fun row hrow => by
          simp only [ellInit_eq, List.mem_map] at hrow
          obtain ⟨_, _, rfl⟩ := hrow
          simp)
        (fun row hrow z hz => by
          simp only [ellInit_eq, List.mem_map] at hrow
          obtain ⟨i, _, rfl⟩ := hrow
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
          split_ifs <;> simp [diagVal, B])
    have hBsz : B.size ≤ 2000 * (n + 1) ^ 4 :=
      (Nat.size_le_size (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
        (ell_bit_size_bound n)
    have hb : (encBool (ellInit n diagVal).1).length = 1 := rfl
    have harith := ell_state_poly_arith n B.size hBsz
    simp only [encEllState, length_encPair, hb]
    dsimp only [n] at hc_len hA_len harith ⊢
    omega
  · simp only [Bool.or_eq_true, not_or] at hskip
    have hemp : C.isEmpty = false := Bool.eq_false_iff.mpr hskip.1
    have hzero : hasNegZeroRow C = false := Bool.eq_false_iff.mpr hskip.2
    have hC : C ≠ [] := by intro h; subst h; simp at hemp
    have htN : t ≤ ellN n := by
      have hor : (C.isEmpty || hasNegZeroRow C) = false := by simp [hemp, hzero]
      simpa [hor] using ht
    have htrace : ∀ k ≤ ellN n, EllInv C n k ((ellStep par)^[k] (ellInit n diagVal)) := by
      intro k hk
      induction k with
      | zero => exact ellInv_zero hC
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ellInv_step hC hzero
          (show m < ellN (LPFeasibility.encSystem C).length by dsimp only [n] at hk; omega)
          (ih (by omega))
    have hinv : EllInv C n t ((ellStep par)^[t] (ellInit n diagVal)) := htrace t htN
    set st := (ellStep par)^[t] (ellInit n diagVal)
    set B : ℕ := 2 ^ (p + 2 * ellR0Exp n + ellN n + 1)
    have hQpos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hc_bd : ∀ z ∈ st.2.1, |z| ≤ (B : ℤ) := fun z hz => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hjn : j < n := hinv.c_len ▸ hj
      have h1 := hinv.c_bound ⟨j, hjn⟩
      simp only [realVec_apply, List.getD_eq_getElem _ _ hj, abs_div] at h1
      rw [show |(2 : ℝ) ^ ellPrec n| = (2 : ℝ) ^ p from abs_of_pos hQpos] at h1
      have h2 : |(st.2.1[j] : ℝ)| ≤ (2 : ℝ) ^ p * (2 * (2 : ℝ) ^ (2 * ellR0Exp n + t)) := by
        rw [mul_comm]; exact (div_le_iff₀ hQpos).mp h1
      have h3 : (2 : ℝ) ^ p * (2 * (2 : ℝ) ^ (2 * ellR0Exp n + t)) ≤ (B : ℝ) := by
        dsimp only [B]; push_cast
        calc (2 : ℝ) ^ p * (2 * (2 : ℝ) ^ (2 * ellR0Exp n + t))
            = (2 : ℝ) ^ (p + 2 * ellR0Exp n + t + 1) := by
              rw [pow_add, pow_add, pow_add]; ring
          _ ≤ (2 : ℝ) ^ (p + 2 * ellR0Exp n + ellN n + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : (|st.2.1[j]| : ℝ) ≤ (B : ℝ) := by simpa using h2.trans h3
      exact_mod_cast h4
    have hA_bd : ∀ row ∈ st.2.2, ∀ z ∈ row, |z| ≤ (B : ℤ) := fun row hrow z hz => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
      have hin : i < n := hinv.A_len ▸ hi
      have hjn : j < n := by
        have hrowl := hinv.A_row_len i hin
        rw [List.getD_eq_getElem _ _ hi] at hrowl
        omega
      have h1 := ellInv_abs_entry_le hinv ⟨i, hin⟩ ⟨j, hjn⟩
      simp only [realMat_apply, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hj, abs_div] at h1
      rw [show |(2 : ℝ) ^ ellPrec n| = (2 : ℝ) ^ p from abs_of_pos hQpos] at h1
      have h2 : |(st.2.2[i][j] : ℝ)| ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * ellR0Exp n + t) := by
        rw [mul_comm]; exact (div_le_iff₀ hQpos).mp h1
      have h3 : (2 : ℝ) ^ p * (2 : ℝ) ^ (2 * ellR0Exp n + t) ≤ (B : ℝ) := by
        dsimp only [B]; push_cast
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : (|st.2.2[i][j]| : ℝ) ≤ (B : ℝ) := by simpa using h2.trans h3
      exact_mod_cast h4
    have hc_len : (encList encIntBin st.2.1).length ≤ n * (2 * (B.size + 1) + 2) :=
      length_encList_intBin_le_bound hinv.c_len.le hc_bd
    have hA_len : (encIntTable st.2.2).length ≤ n * (2 * (n * (2 * (B.size + 1) + 2)) + 2) :=
      length_encIntTable_le_bound hinv.A_len.le
        (fun row hrow => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
          have := hinv.A_row_len i (hinv.A_len ▸ hi)
          rw [List.getD_eq_getElem _ _ hi] at this; exact this.le)
        hA_bd
    have hBsz : B.size ≤ 2000 * (n + 1) ^ 4 := ell_bit_size_bound n
    have hb : (encBool st.1).length = 1 := rfl
    have harith := ell_state_poly_arith n B.size hBsz
    simp only [encEllState, length_encPair, hb]
    dsimp only [n] at hc_len hA_len harith ⊢
    omega

/-- `ellipsoidDecide` is computable in deterministic polynomial time. -/
theorem ellipsoidDecide_computableInPolyTime :
    ComputableInPolyTime ellipsoidDecide LPFeasibility.encSystem encBool := by
  have hn : ComputableInPolyTime
      (fun C : List LinearInequality => (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary :=
    (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp (of_eq fun _ => rfl)
  have hE : ComputableInPolyTime
      (fun C : List LinearInequality => ellE (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary := by
    simp_rw [ellE_eq]
    exact unary_mul.comp
      ((unary_add.comp ((unary_mul.comp ((const 3).prod hn)).prod (const 3))).prod
        (unary_mul.comp ((const 6).prod hn)))
  have hWExp : ComputableInPolyTime
      (fun C : List LinearInequality => ellWExp (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary := unary_add.comp (hE.prod (const 2))
  have hEpsExp : ComputableInPolyTime
      (fun C : List LinearInequality => ellEpsExp (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary :=
    unary_add.comp ((unary_add.comp (hE.prod hn)).prod (const 2))
  have hR0Exp : ComputableInPolyTime
      (fun C : List LinearInequality => ellR0Exp (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary :=
    unary_add.comp ((unary_add.comp (hE.prod hn)).prod (const 3))
  have hK : ComputableInPolyTime
      (fun C : List LinearInequality => ellK (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary :=
    unary_add.comp ((unary_add.comp ((unary_mul.comp ((const 2).prod hE)).prod
      (unary_mul.comp ((const 4).prod hn)))).prod (const 7))
  have hN : ComputableInPolyTime
      (fun C : List LinearInequality => ellN (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary :=
    unary_mul.comp ((unary_mul.comp ((unary_mul.comp ((const 3).prod hn)).prod
      (unary_add.comp (hn.prod (const 1))))).prod hK)
  have hp : ComputableInPolyTime
      (fun C : List LinearInequality => ellPrec (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary :=
    unary_add.comp ((unary_add.comp ((unary_mul.comp ((const 3).prod hN)).prod
      (unary_mul.comp ((const 4).prod hn)))).prod (const 20))
  have hQ : ComputableInPolyTime
      (fun C : List LinearInequality => ((2 ^ ellPrec (LPFeasibility.encSystem C).length : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin := intBin_natCast.comp (binary_two_pow.comp hp)
  have h2e : ComputableInPolyTime
      (fun C : List LinearInequality =>
        ((2 ^ ellEpsExp (LPFeasibility.encSystem C).length : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin := intBin_natCast.comp (binary_two_pow.comp hEpsExp)
  have hQW : ComputableInPolyTime
      (fun C : List LinearInequality =>
        ((2 ^ (ellPrec (LPFeasibility.encSystem C).length +
          ellWExp (LPFeasibility.encSystem C).length) : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin :=
    intBin_natCast.comp (binary_two_pow.comp (unary_add.comp (hp.prod hWExp)))
  have hdiag : ComputableInPolyTime
      (fun C : List LinearInequality =>
        ((2 ^ (ellPrec (LPFeasibility.encSystem C).length +
          2 * ellR0Exp (LPFeasibility.encSystem C).length) : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin :=
    intBin_natCast.comp
      (binary_two_pow.comp (unary_add.comp (hp.prod (unary_mul.comp ((const 2).prod hR0Exp)))))
  have hpar : ComputableInPolyTime
      (fun C : List LinearInequality =>
        ((C, (LPFeasibility.encSystem C).length),
          (((2 ^ ellPrec (LPFeasibility.encSystem C).length : ℕ) : ℤ),
           (((2 ^ ellEpsExp (LPFeasibility.encSystem C).length : ℕ) : ℤ),
            ((2 ^ (ellPrec (LPFeasibility.encSystem C).length +
              ellWExp (LPFeasibility.encSystem C).length) : ℕ) : ℤ)))))
      LPFeasibility.encSystem encEllParam :=
    (id'.prod hn).prod (hQ.prod (h2e.prod hQW))
  have hinit : ComputableInPolyTime
      (fun C : List LinearInequality =>
        ellInit (LPFeasibility.encSystem C).length
          ((2 ^ (ellPrec (LPFeasibility.encSystem C).length +
            2 * ellR0Exp (LPFeasibility.encSystem C).length) : ℕ) : ℤ))
      LPFeasibility.encSystem encEllState := by
    simp_rw [ellInit_eq]
    have hc0 : ComputableInPolyTime
        (fun C : List LinearInequality =>
          (List.range (LPFeasibility.encSystem C).length).map fun _ => (0 : ℤ))
        LPFeasibility.encSystem (encList encIntBin) :=
      mapWithInput (unary_range' hn) (const (0 : ℤ))
    have hA0 : ComputableInPolyTime
        (fun C : List LinearInequality =>
          (List.range (LPFeasibility.encSystem C).length).map fun i =>
            (List.range (LPFeasibility.encSystem C).length).map fun j =>
              if i = j then
                ((2 ^ (ellPrec (LPFeasibility.encSystem C).length +
                  2 * ellR0Exp (LPFeasibility.encSystem C).length) : ℕ) : ℤ)
              else 0)
        LPFeasibility.encSystem encIntTable := by
      refine mapWithInput (unary_range' hn) ?_
      refine mapWithInput (unary_range' (hn.comp (fst _ _))) ?_
      exact (decide_eq' ((fst _ _).snd') (snd _ _)).ite_decide
        (hdiag.comp ((fst _ _).fst')) (const 0)
    exact (const false).prod (hc0.prod hA0)
  have hemp : ComputableInPolyTime (fun C : List LinearInequality => C.isEmpty)
      LPFeasibility.encSystem encBool := by fun_prop
  have hzero : ComputableInPolyTime hasNegZeroRow LPFeasibility.encSystem encBool := by
    change ComputableInPolyTime (fun C : List LinearInequality => hasNegZeroRow C) _ _
    simp_rw [hasNegZeroRow_eq]
    refine anyWithInput id' ?_
    have hcoeffs : ComputableInPolyTime
        (fun p : List LinearInequality × LinearInequality => p.2.coeffs)
        (encPair LPFeasibility.encSystem encLinearInequality) (encList encIntBin) := by fun_prop
    have hbound : ComputableInPolyTime
        (fun p : List LinearInequality × LinearInequality => p.2.bound)
        (encPair LPFeasibility.encSystem encLinearInequality) encIntBin := by fun_prop
    exact bool_and' (allWithInput hcoeffs (intBin_isZero.comp (snd _ _)))
      (intBin_lt' hbound (const 0))
  have hskip := bool_or' hemp hzero
  have hcount : ComputableInPolyTime
      (fun C : List LinearInequality =>
        if C.isEmpty || hasNegZeroRow C then 0 else ellN (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary :=
    hskip.ite' (const 0) hN
  have hloop := (iterateWith hpar hcount hinit ellStep_poly
    (PolyBounded.of_forall_le 100000 7 fun _ => le_rfl) ellLoop_states_bound).fst'
  have hres := hemp.ite' (const true) (hzero.ite' (const false) hloop)
  have hfeq : (fun C : List LinearInequality =>
      if C.isEmpty then true
      else if hasNegZeroRow C then false
      else ((ellStep ((C, (LPFeasibility.encSystem C).length),
        (((2 ^ ellPrec (LPFeasibility.encSystem C).length : ℕ) : ℤ),
         (((2 ^ ellEpsExp (LPFeasibility.encSystem C).length : ℕ) : ℤ),
          ((2 ^ (ellPrec (LPFeasibility.encSystem C).length +
            ellWExp (LPFeasibility.encSystem C).length) : ℕ) : ℤ)))))^[
          if C.isEmpty || hasNegZeroRow C then 0 else ellN (LPFeasibility.encSystem C).length]
        (ellInit (LPFeasibility.encSystem C).length
          ((2 ^ (ellPrec (LPFeasibility.encSystem C).length +
            2 * ellR0Exp (LPFeasibility.encSystem C).length) : ℕ) : ℤ))).1) =
      ellipsoidDecide := by
    funext C
    dsimp only [ellipsoidDecide_eq]
    cases h1 : C.isEmpty <;> cases h2 : hasNegZeroRow C <;> rfl
  exact hfeq ▸ hres

end PolyTime

/-- **Rational linear-programming feasibility is in `P`** (Khachiyan's ellipsoid method):
unconditional polynomial-time membership of `Cslib.Complexity.LPFeasibility` in
`Cslib.Complexity.P` under standard Lean axioms. -/
theorem lpFeasibility_mem_P :
    LPFeasibility ∈ P LPFeasibility.encSystem :=
  ⟨ellipsoidDecide, ellipsoidDecide_computableInPolyTime,
    fun C => (ellipsoidDecide_eq_true_iff C).symm⟩

end CslibFrontier.Computability.Complexity.Problems.LinearProgramming
