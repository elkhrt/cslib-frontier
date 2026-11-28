/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Problems.Diophantine.Basis
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Tactic.OptionMatch
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Complexity of Linear Diophantine Feasibility

This module proves that `diophantineDecide` (from `Basis`)
is computable in multi-tape polynomial time, yielding the unconditional membership theorem
`IntLinearSystemFeasibility ∈ P encIntLinearSystem`.

## Main results

* `diophantineDecide_computableInPolyTime`: `diophantineDecide` is computable in polynomial time.
* `intLinearSystemFeasibility_mem_P`: `IntLinearSystemFeasibility ∈ P encIntLinearSystem`.-/

public section

namespace CslibFrontier.Computability.Complexity.Problems.Diophantine

open Cslib Cslib.LinearAlgebra Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open scoped Matrix IntTable RatTable RationalElimResult LinearSystemInput LinearSolveResult

/-! ### Encoding Length and Intermediate Size Bounds -/

private theorem encIntBin_length_of_abs_le {z : ℤ} {M : ℕ} (h : |z| ≤ (M : ℤ)) :
    (encIntBin z).length ≤ M.size + 1 := by
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ M := Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using h)
  exact Nat.add_le_add_right (Nat.size_le_size h1) 1

private theorem abs_getD_le_two_pow_encList {l : List ℤ} {i : ℕ} :
    |l.getD i 0| ≤ (2 ^ (encList encIntBin l).length : ℕ) := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]
    have hlen : (encIntBin l[i]).length ≤ (encList encIntBin l).length :=
      length_le_encList_of_mem _ (List.getElem_mem hi)
    have hlt : l[i].natAbs < 2 ^ l[i].natAbs.size := Nat.lt_size_self _
    have hsz : l[i].natAbs.size ≤ (encList encIntBin l).length := by
      rw [length_encIntBin] at hlen; omega
    have hle : l[i].natAbs ≤ 2 ^ (encList encIntBin l).length :=
      hlt.le.trans (Nat.pow_le_pow_right (by omega) hsz)
    simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr hle
  · rw [List.getD_eq_default _ _ (not_lt.mp hi), abs_zero]; positivity

private theorem abs_getD_getD_le_two_pow_encIntTable {H : List (List ℤ)} {j i : ℕ} :
    |(H.getD j []).getD i 0| ≤ (2 ^ (encIntTable H).length : ℕ) := by
  by_cases hj : j < H.length
  · rw [List.getD_eq_getElem _ _ hj]
    have hlen : (encList encIntBin H[j]).length ≤ (encIntTable H).length :=
      length_le_encList_of_mem _ (List.getElem_mem hj)
    exact abs_getD_le_two_pow_encList.trans
      (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hlen))
  · rw [List.getD_eq_default H [] (not_lt.mp hj), List.getD_nil, abs_zero]; positivity

private theorem length_encList_intBin_le_of_bound {w : List ℤ} {r B : ℕ}
    (hlen : w.length ≤ r) (hB : ∀ z ∈ w, |z| ≤ (B : ℤ)) :
    (encList encIntBin w).length ≤ r * (2 * (B.size + 1) + 2) := by
  have h := length_encList_le encIntBin w (b := B.size + 1)
    (fun z hz => encIntBin_length_of_abs_le (hB z hz))
  have h1 : w.length * (2 * (B.size + 1) + 1) ≤ r * (2 * (B.size + 1) + 2) :=
    Nat.mul_le_mul hlen (by omega)
  exact h.trans h1

private theorem length_encIntTable_le_of_bound {H : List (List ℤ)} {c r B : ℕ}
    (hlen : H.length ≤ c) (hcol : ∀ row ∈ H, row.length ≤ r)
    (hB : ∀ row ∈ H, ∀ z ∈ row, |z| ≤ (B : ℤ)) :
    (encIntTable H).length ≤ c * (2 * (r * (2 * (B.size + 1) + 2)) + 2) := by
  have h := length_encList_le (encList encIntBin) H (b := r * (2 * (B.size + 1) + 2))
    (fun row hrow => length_encList_intBin_le_of_bound (hcol row hrow) (hB row hrow))
  have h1 : H.length * (2 * (r * (2 * (B.size + 1) + 2)) + 1) ≤
      c * (2 * (r * (2 * (B.size + 1) + 2)) + 2) :=
    Nat.mul_le_mul hlen (by omega)
  exact h.trans h1

private theorem intTable_encoding_bounds (A : IntTable) :
    let L := (IntTable.enc A).length
    A.numRows ≤ L ∧ A.numCols ≤ L ∧ (encIntTable A.rows).length ≤ L := by
  intro L
  have hL : (encPair encUnary (encPair encUnary encIntTable)
      (A.numRows, A.numCols, A.rows)).length = L := by
    rw [← IntTable.enc_apply]
  have hp2 : (encPair encUnary encIntTable (A.numCols, A.rows)).length ≤ L :=
    (length_le_encPair_right encUnary _ (A.numRows, A.numCols, A.rows)).trans_eq hL
  have hr : (encUnary A.numRows).length ≤ L :=
    (length_le_encPair_left encUnary _ (A.numRows, A.numCols, A.rows)).trans_eq hL
  have hc : (encUnary A.numCols).length ≤ L :=
    (length_le_encPair_left encUnary _ (A.numCols, A.rows)).trans hp2
  have hmat : (encIntTable A.rows).length ≤ L :=
    (length_le_encPair_right encUnary _ (A.numCols, A.rows)).trans hp2
  exact ⟨by simpa only [encUnary_apply, List.length_replicate] using hr,
    by simpa only [encUnary_apply, List.length_replicate] using hc, hmat⟩

private theorem reduceStep_uncond_bound {r : ℕ} {H : List (List ℤ)} {MH Mw : ℤ}
    (hMH : 1 ≤ MH) (hMw : 1 ≤ Mw) (hH : ∀ k i, |(H.getD k []).getD i 0| ≤ MH)
    {w : List ℤ} (hw : ∀ i, |w.getD i 0| ≤ Mw) (k : ℕ) :
    (reduceStep r H w k).length = r ∧
    ∀ i, |(reduceStep r H w k).getD i 0| ≤ (1 + MH) * Mw := by
  refine ⟨linComb_length .., fun i => ?_⟩
  by_cases hi : i < r
  · dsimp only [reduceStep_eq]
    rw [linComb_getD hi]
    have hq : |((w.getD k 0).ediv ((H.getD k []).getD k 0))| ≤ Mw := by
      have h1 : (((w.getD k 0).ediv ((H.getD k []).getD k 0)).natAbs : ℤ) ≤
          ((w.getD k 0).natAbs : ℤ) :=
        Int.ofNat_le.mpr (Int.natAbs_ediv_le_natAbs _ _)
      have hk : ((w.getD k 0).natAbs : ℤ) ≤ Mw := by simpa [Int.natCast_natAbs] using hw k
      simpa [Int.natCast_natAbs] using h1.trans hk
    calc |1 * w.getD i 0 + -((w.getD k 0).ediv ((H.getD k []).getD k 0)) * (H.getD k []).getD i 0|
        ≤ |w.getD i 0| + |((w.getD k 0).ediv ((H.getD k []).getD k 0))| *
            |(H.getD k []).getD i 0| := by
          have := abs_add_le (1 * w.getD i 0)
            (-((w.getD k 0).ediv ((H.getD k []).getD k 0)) * (H.getD k []).getD i 0)
          simpa [abs_mul] using this
      _ ≤ Mw + Mw * MH := add_le_add (hw i) (mul_le_mul hq (hH k i) (abs_nonneg _) (by linarith))
      _ = (1 + MH) * Mw := by ring
  · rw [List.getD_eq_default _ _ (by rw [reduceStep_eq, linComb_length]; omega), abs_zero]
    nlinarith

private theorem reduceFrom_uncond_bound {r : ℕ} {H : List (List ℤ)} {MH Mw : ℤ}
    (hMH : 1 ≤ MH) (hMw : 1 ≤ Mw) (hH : ∀ k i, |(H.getD k []).getD i 0| ≤ MH)
    {start : ℕ} {w : List ℤ} (hw : ∀ i, |w.getD i 0| ≤ Mw) (m : ℕ) :
    let u := (((List.range (r - start)).map (· + start)).take m).foldl (reduceStep r H) w
    u.length ≤ max r w.length ∧ ∀ i, |u.getD i 0| ≤ (1 + MH) ^ m * Mw := by
  induction m with
  | zero =>
    refine ⟨le_max_right _ _, fun i => by simpa using hw i⟩
  | succ m ih =>
    by_cases hm : m < r - start
    · have htake : ((List.range (r - start)).map (· + start)).take (m + 1) =
          ((List.range (r - start)).map (· + start)).take m ++ [m + start] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hMpow : 1 ≤ (1 + MH) ^ m * Mw :=
        mul_le_mul (one_le_pow₀ (by linarith)) hMw (by linarith) (by positivity)
      obtain ⟨hl, hb⟩ := reduceStep_uncond_bound (r := r) hMH hMpow hH ih.2 (m + start)
      exact ⟨hl.le.trans (le_max_left _ _), fun i => (hb i).trans_eq (by rw [pow_succ']; ring)⟩
    · have htake : ((List.range (r - start)).map (· + start)).take (m + 1) =
          ((List.range (r - start)).map (· + start)).take m := by
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      rw [htake]
      refine ⟨ih.1, fun i => (ih.2 i).trans ?_⟩
      have hpow : (1 + MH) ^ m ≤ (1 + MH) ^ (m + 1) := by
        have h1 : (1 : ℤ) ≤ (1 + MH) ^ m := one_le_pow₀ (n := m) (by linarith)
        rw [pow_succ]; nlinarith
      exact mul_le_mul_of_nonneg_right hpow (by linarith)

/-! ### Polynomial-Time Building Blocks -/

section PolyTimeBlocks

attribute [local irreducible] encIntBin encNat encUnary encPair encList encRat

private theorem xgcdPos_poly :
    ComputableInPolyTime (fun p : ℤ × ℤ => xgcdPos p.1 p.2)
      (encPair encIntBin encIntBin) (encPair encIntBin (encPair encIntBin encIntBin)) := by
  simp_rw [xgcdPos_eq]
  have hg : ComputableInPolyTime (fun p : ℤ × ℤ => (Nat.gcd p.1.natAbs p.2.natAbs : ℤ))
      (encPair encIntBin encIntBin) encIntBin :=
    intBin_natCast.comp (binary_gcd' (by fun_prop) (by fun_prop))
  have ht0 : ComputableInPolyTime
      (fun p : ℤ × ℤ => (BinaryGcd.modInv p.2.natAbs p.1.natAbs : ℤ))
      (encPair encIntBin encIntBin) encIntBin :=
    intBin_natCast.comp (binary_modInv' (by fun_prop) (by fun_prop))
  have ht : ComputableInPolyTime
      (fun p : ℤ × ℤ =>
        if p.2 < 0 then -(BinaryGcd.modInv p.2.natAbs p.1.natAbs : ℤ)
        else (BinaryGcd.modInv p.2.natAbs p.1.natAbs : ℤ))
      (encPair encIntBin encIntBin) encIntBin :=
    (intBin_lt' (snd _ _) (const 0)).ite_decide (intBin_neg.comp ht0) ht0
  have hs : ComputableInPolyTime
      (fun p : ℤ × ℤ =>
        ((Nat.gcd p.1.natAbs p.2.natAbs : ℤ) -
          (if p.2 < 0 then -(BinaryGcd.modInv p.2.natAbs p.1.natAbs : ℤ)
           else (BinaryGcd.modInv p.2.natAbs p.1.natAbs : ℤ)) * p.2).ediv p.1)
      (encPair encIntBin encIntBin) encIntBin :=
    intBin_ediv' (intBin_sub' hg (intBin_mul' ht (snd _ _))) (fst _ _)
  exact hg.prod (hs.prod ht)

private theorem linComb_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × (ℤ × List ℤ)) × (ℤ × List ℤ)) =>
        linComb p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encUnary (encPair encIntBin (encList encIntBin)))
        (encPair encIntBin (encList encIntBin)))
      (encList encIntBin) := by
  simp_rw [linComb_eq]
  exact mapWithInput (unary_range' (by fun_prop)) (by fun_prop)

private theorem reduceStep_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ =>
        reduceStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encIntTable) (encList encIntBin)) encUnary)
      (encList encIntBin) := by
  simp_rw [reduceStep_eq]
  let encP := encPair (encPair (encPair encUnary encIntTable) (encList encIntBin)) encUnary
  have hr : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ => p.1.1.1)
      encP encUnary := (fst _ _).fst'.fst'
  have hH : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ => p.1.1.2)
      encP encIntTable := (fst _ _).fst'.snd'
  have hwlist : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ => p.1.2)
      encP (encList encIntBin) := (fst _ _).snd'
  have hk : ComputableInPolyTime (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ => p.2)
      encP encUnary := snd _ _
  have hcol : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ => p.1.1.2.getD p.2 [])
      encP (encList encIntBin) :=
    (ComputableInPolyTime.listGetD (encA := encList encIntBin) []).comp (hH.prod hk)
  have hd : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ => (p.1.1.2.getD p.2 []).getD p.2 0)
      encP encIntBin :=
    (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp (hcol.prod hk)
  have hw : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ => p.1.2.getD p.2 0)
      encP encIntBin :=
    (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp (hwlist.prod hk)
  have hq : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × List ℤ) × ℕ =>
        -((p.1.2.getD p.2 0).ediv ((p.1.1.2.getD p.2 []).getD p.2 0)))
      encP encIntBin :=
    intBin_neg.comp (intBin_ediv' hw hd)
  exact linComb_poly.comp ((hr.prod ((const (1 : ℤ)).prod hwlist)).prod (hq.prod hcol))

private theorem reduceFrom_states_bound
    (p : (ℕ × List (List ℤ)) × (ℕ × List ℤ)) (m : ℕ)
    (hm : m ≤ ((List.range (p.1.1 - p.2.1)).map (· + p.2.1)).length) :
    (encList encIntBin
      ((((List.range (p.1.1 - p.2.1)).map (· + p.2.1)).take m).foldl
        (reduceStep p.1.1 p.1.2) p.2.2)).length ≤
      100 * ((encPair (encPair encUnary encIntTable)
        (encPair encUnary (encList encIntBin)) p).length
        + 1) ^ 3 := by
  let encP := encPair (encPair encUnary encIntTable) (encPair encUnary (encList encIntBin))
  set L := (encP p).length
  have hrL : p.1.1 ≤ L := by
    have h1 := length_le_encPair_left (encPair encUnary encIntTable)
      (encPair encUnary (encList encIntBin)) p
    have h2 := length_le_encPair_left encUnary encIntTable p.1
    have h3 : p.1.1 = (encUnary p.1.1).length := by simp [encUnary_apply]
    exact h3.le.trans (h2.trans h1)
  have hHL : (encIntTable p.1.2).length ≤ L := by
    have h1 := length_le_encPair_left (encPair encUnary encIntTable)
      (encPair encUnary (encList encIntBin)) p
    have h2 := length_le_encPair_right encUnary encIntTable p.1
    exact h2.trans h1
  have hwL : (encList encIntBin p.2.2).length ≤ L := by
    have h1 := length_le_encPair_right (encPair encUnary encIntTable)
      (encPair encUnary (encList encIntBin)) p
    have h2 := length_le_encPair_right encUnary (encList encIntBin) p.2
    exact h2.trans h1
  have hwlenL : p.2.2.length ≤ L := (length_le_length_encList _ _).trans hwL
  have hmL : m ≤ L := by
    simp only [List.length_map, List.length_range] at hm; omega
  have hMH : ∀ k i, |(p.1.2.getD k []).getD i 0| ≤ (2 ^ L : ℕ) := fun k i =>
    abs_getD_getD_le_two_pow_encIntTable.trans
      (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hHL))
  have hMw : ∀ i, |p.2.2.getD i 0| ≤ (2 ^ L : ℕ) := fun i =>
    abs_getD_le_two_pow_encList.trans
      (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hwL))
  have h1pow : (1 : ℤ) ≤ (2 ^ L : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  obtain ⟨hulen, hubd⟩ := reduceFrom_uncond_bound (r := p.1.1) (start := p.2.1)
    h1pow h1pow hMH hMw m
  set u := (((List.range (p.1.1 - p.2.1)).map (· + p.2.1)).take m).foldl
    (reduceStep p.1.1 p.1.2) p.2.2
  have hulenL : u.length ≤ L := hulen.trans (max_le hrL hwlenL)
  have hBnat : ∀ z ∈ u, |z| ≤ ((2 ^ (L * (L + 2) + L) : ℕ) : ℤ) := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hi_bd := hubd i
    rw [List.getD_eq_getElem _ _ hi] at hi_bd
    refine hi_bd.trans ?_
    have h1 : (1 + ((2 ^ L : ℕ) : ℤ)) ≤ ((2 ^ (L + 1) : ℕ) : ℤ) := by
      have : 1 + 2 ^ L ≤ 2 ^ (L + 1) := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega
      exact_mod_cast this
    have h2 : (1 + ((2 ^ L : ℕ) : ℤ)) ^ m ≤ ((2 ^ (L * (L + 2)) : ℕ) : ℤ) := by
      calc (1 + ((2 ^ L : ℕ) : ℤ)) ^ m ≤ (((2 ^ (L + 1) : ℕ) : ℤ)) ^ m :=
            pow_le_pow_left₀ (by linarith) h1 m
        _ = ((2 ^ ((L + 1) * m) : ℕ) : ℤ) := by push_cast; rw [← pow_mul]
        _ ≤ ((2 ^ (L * (L + 2)) : ℕ) : ℤ) := by
            refine Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) ?_)
            nlinarith
    calc (1 + ((2 ^ L : ℕ) : ℤ)) ^ m * ((2 ^ L : ℕ) : ℤ)
        ≤ ((2 ^ (L * (L + 2)) : ℕ) : ℤ) * ((2 ^ L : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((2 ^ (L * (L + 2) + L) : ℕ) : ℤ) := by push_cast; rw [← pow_add]
  have hsz : (2 ^ (L * (L + 2) + L)).size ≤ L * (L + 3) + L + 2 := by
    rw [Nat.size_pow]; nlinarith
  refine (length_encList_intBin_le_of_bound hulenL hBnat).trans ?_
  have hbound : L * (2 * ((2 ^ (L * (L + 2) + L)).size + 1) + 2) ≤
      L * (2 * (L * (L + 3) + L + 3) + 2) := Nat.mul_le_mul_left L (by omega)
  refine hbound.trans ?_
  change L * (2 * (L * (L + 3) + L + 3) + 2) ≤ 100 * (L + 1) ^ 3
  have h1 : 2 * (L * (L + 3) + L + 3) + 2 ≤ 10 * (L + 1) ^ 2 := by nlinarith
  have h2 : L * (2 * (L * (L + 3) + L + 3) + 2) ≤ (L + 1) * (10 * (L + 1) ^ 2) :=
    Nat.mul_le_mul (Nat.le_succ L) h1
  have h3 : (L + 1) * (10 * (L + 1) ^ 2) = 10 * (L + 1) ^ 3 := by ring
  omega

private theorem reduceFrom_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (ℕ × List ℤ)) =>
        reduceFrom p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encIntTable) (encPair encUnary (encList encIntBin)))
      (encList encIntBin) := by
  let encP := encPair (encPair encUnary encIntTable) (encPair encUnary (encList encIntBin))
  have hlist : ComputableInPolyTime
      (fun p : (ℕ × List (List ℤ)) × (ℕ × List ℤ) =>
        (List.range (p.1.1 - p.2.1)).map (· + p.2.1))
      encP (encList encUnary) :=
    mapWithInput
      (unary_range' (unary_sub.comp
        (((fst (encPair encUnary encIntTable) (encPair encUnary (encList encIntBin))).fst').prod
          ((snd (encPair encUnary encIntTable) (encPair encUnary (encList encIntBin))).fst'))))
      (unary_add.comp ((snd encP encUnary).prod
        (((fst encP encUnary).snd').fst')))
  have hB : PolyBounded (fun p => (encP p).length)
      (fun p => 100 * ((encP p).length + 1) ^ 3) :=
    PolyBounded.of_forall_le 100 3 fun _ => le_rfl
  exact foldlWith (encIn := encP) (encA := encUnary) (encB := encList encIntBin)
    (encL := encList encUnary) (encP := encPair encUnary encIntTable)
    (par := fun p => p.1)
    (list := fun p => (List.range (p.1.1 - p.2.1)).map (· + p.2.1))
    (init := fun p => p.2.2) (step := fun par w k => reduceStep par.1 par.2 w k)
    (fst (encPair encUnary encIntTable) (encPair encUnary (encList encIntBin)))
    hlist
    ((snd (encPair encUnary encIntTable) (encPair encUnary (encList encIntBin))).snd')
    reduceStep_poly hB reduceFrom_states_bound

private theorem insertStep_poly :
    ComputableInPolyTime
      (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => insertStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encPair encIntTable (encList encIntBin))) encUnary)
      (encPair encIntTable (encList encIntBin)) := by
  let encP := encPair (encPair encUnary (encPair encIntTable (encList encIntBin))) encUnary
  have hr : ComputableInPolyTime (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => p.1.1)
      encP encUnary := (fst _ _).fst'
  have hH : ComputableInPolyTime (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => p.1.2.1)
      encP encIntTable := (fst _ _).snd'.fst'
  have hv : ComputableInPolyTime (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => p.1.2.2)
      encP (encList encIntBin) := (fst _ _).snd'.snd'
  have hj : ComputableInPolyTime (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => p.2)
      encP encUnary := snd _ _
  have hcol : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => p.1.2.1.getD p.2 [])
      encP (encList encIntBin) :=
    (ComputableInPolyTime.listGetD (encA := encList encIntBin) []).comp (hH.prod hj)
  have ha : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => (p.1.2.1.getD p.2 []).getD p.2 0)
      encP encIntBin :=
    (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp (hcol.prod hj)
  have hb : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => p.1.2.2.getD p.2 0)
      encP encIntBin :=
    (ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp (hv.prod hj)
  have hx : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ =>
        xgcdPos ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0))
      encP (encPair encIntBin (encPair encIntBin encIntBin)) :=
    xgcdPos_poly.comp (ha.prod hb)
  have hg := hx.fst'
  have hs := hx.snd'.fst'
  have ht := hx.snd'.snd'
  have hu1 := intBin_ediv' ha hg
  have hu2 := intBin_ediv' hb hg
  have hnewCol0 := linComb_poly.comp ((hr.prod (hs.prod hcol)).prod (ht.prod hv))
  have hnewV0 :=
    linComb_poly.comp ((hr.prod ((intBin_neg.comp hu2).prod hcol)).prod (hu1.prod hv))
  have hj1 : ComputableInPolyTime (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => p.2 + 1)
      encP encUnary := unary_add.comp (hj.prod (const 1))
  have hnewCol := reduceFrom_poly.comp ((hr.prod hH).prod (hj1.prod hnewCol0))
  have hnewV := reduceFrom_poly.comp ((hr.prod hH).prod (hj1.prod hnewV0))
  have hH' : ComputableInPolyTime
      (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ =>
        (List.range p.1.1).map fun c =>
          if c = p.2 then
            reduceFrom p.1.1 p.1.2.1 (p.2 + 1)
              (linComb p.1.1
                (xgcdPos ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)).2.1
                (p.1.2.1.getD p.2 [])
                (xgcdPos ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)).2.2 p.1.2.2)
          else p.1.2.1.getD c [])
      encP encIntTable := by
    refine mapWithInput (unary_range' hr) ?_
    exact (decide_eq' (snd encP encUnary) (hj.comp (fst encP encUnary))).ite_decide
      (hnewCol.comp (fst encP encUnary))
      ((ComputableInPolyTime.listGetD (encA := encList encIntBin) []).comp
        ((hH.comp (fst encP encUnary)).prod (snd encP encUnary)))
  have hres := (intBin_isZero.comp hb).ite_decide (hH.prod hv) (hH'.prod hnewV)
  have hfeq : (fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ =>
      if p.1.2.2.getD p.2 0 = 0 then (p.1.2.1, p.1.2.2)
      else ((List.range p.1.1).map fun c =>
        if c = p.2 then
          reduceFrom p.1.1 p.1.2.1 (p.2 + 1)
            (linComb p.1.1
              (xgcdPos ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)).2.1
              (p.1.2.1.getD p.2 [])
              (xgcdPos ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)).2.2 p.1.2.2)
        else p.1.2.1.getD c [],
        reduceFrom p.1.1 p.1.2.1 (p.2 + 1)
          (linComb p.1.1
            (-((p.1.2.2.getD p.2 0).ediv
              (xgcdPos ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)).1))
            (p.1.2.1.getD p.2 [])
            (((p.1.2.1.getD p.2 []).getD p.2 0).ediv
              (xgcdPos ((p.1.2.1.getD p.2 []).getD p.2 0) (p.1.2.2.getD p.2 0)).1)
            p.1.2.2))) =
      fun p : (ℕ × (List (List ℤ) × List ℤ)) × ℕ => insertStep p.1.1 p.1.2 p.2 := by
    funext p; rfl
  exact hfeq ▸ hres

private theorem flatInsertStep_poly :
    ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ =>
        flatInsertStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encIntTable) (encPair encIntTable (encList encIntBin)))
        encUnary)
      (encPair encIntTable (encList encIntBin)) := by
  let encP := encPair (encPair (encPair encUnary encIntTable)
    (encPair encIntTable (encList encIntBin))) encUnary
  simp_rw [flatInsertStep_eq]
  have hr : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ => p.1.1.1)
      encP encUnary := (fst _ _).fst'.fst'
  have hcols : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ => p.1.1.2)
      encP encIntTable := (fst _ _).fst'.snd'
  have hH : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ => p.1.2.1)
      encP encIntTable := (fst _ _).snd'.fst'
  have hv : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ => p.1.2.2)
      encP (encList encIntBin) := (fst _ _).snd'.snd'
  have hidx : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ => p.2)
      encP encUnary := snd _ _
  have hc : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ => p.2 / p.1.1.1)
      encP encUnary := unary_div.comp (hidx.prod hr)
  have hj : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ => p.2 % p.1.1.1)
      encP encUnary := unary_mod.comp (hidx.prod hr)
  have hv0 : ComputableInPolyTime
      (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ =>
        if p.2 % p.1.1.1 = 0 then p.1.1.2.getD (p.2 / p.1.1.1) [] else p.1.2.2)
      encP (encList encIntBin) :=
    (decide_eq' hj (const 0)).ite_decide
      ((ComputableInPolyTime.listGetD (encA := encList encIntBin) []).comp (hcols.prod hc)) hv
  have hres := insertStep_poly.comp ((hr.prod (hH.prod hv0)).prod hj)
  have hfeq : (fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ =>
      insertStep p.1.1.1
        (p.1.2.1, if p.2 % p.1.1.1 = 0 then p.1.1.2.getD (p.2 / p.1.1.1) [] else p.1.2.2)
        (p.2 % p.1.1.1)) =
      fun p : ((ℕ × List (List ℤ)) × (List (List ℤ) × List ℤ)) × ℕ =>
        flatInsertStep p.1.1.1 p.1.1.2 p.1.2 p.2 := by
    funext p; rfl
  exact hfeq ▸ hres

private theorem intTableToRatTable_poly :
    ComputableInPolyTime intTableToRatTable IntTable.enc RatTable.enc := by
  change ComputableInPolyTime (fun A : IntTable => intTableToRatTable A) _ _
  simp_rw [intTableToRatTable_eq]
  have hrows : ComputableInPolyTime
      (fun A : IntTable => A.rows.map (List.map (Int.cast : ℤ → ℚ)))
      IntTable.enc (encList (encList encRat)) :=
    mapWithInput (by fun_prop) (mapWithInput (snd _ _) (rat_intCast.comp (snd _ _)))
  fun_prop

private theorem selectIntRows_poly :
    ComputableInPolyTime (fun p : IntTable × List ℕ => selectIntRows p.1 p.2)
      (encPair IntTable.enc (encList encUnary)) IntTable.enc := by
  simp_rw [selectIntRows_eq]
  have hrows : ComputableInPolyTime
      (fun p : IntTable × List ℕ =>
        p.2.map fun row => (List.range p.1.numCols).map fun j => p.1.entry row j)
      (encPair IntTable.enc (encList encUnary)) encIntTable := by
    refine mapWithInput (snd _ _) ?_
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    exact computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop)
  fun_prop

private theorem basisDiagEntry_poly :
    ComputableInPolyTime (fun p : RatTable × ℕ => basisDiagEntry p.1 p.2)
      (encPair RatTable.enc encUnary) encIntBin := by
  simp_rw [basisDiagEntry_eq]
  option_match_to_elim
  have hej : ComputableInPolyTime
      (fun p : RatTable × ℕ =>
        (List.range p.1.numRows).map fun i => if i = p.2 then (1 : ℚ) else 0)
      (encPair RatTable.enc encUnary) (encList encRat) :=
    mapWithInput (unary_range' (by fun_prop)) (by fun_prop)
  have hsol : ComputableInPolyTime
      (fun p : RatTable × ℕ =>
        (ratSolve ⟨p.1, (List.range p.1.numRows).map fun i => if i = p.2 then 1 else 0⟩).solution)
      (encPair RatTable.enc encUnary) (encOption (encList encRat)) := by
    fun_prop
  have hprod : ComputableInPolyTime
      (fun q : (RatTable × ℕ) × List ℚ => (q.2.map fun x => (x.den : ℤ)).prod)
      (encPair (encPair RatTable.enc encUnary) (encList encRat)) encIntBin :=
    intBin_prod.comp (mapWithInput (snd _ _) (intBin_natCast.comp (rat_den.comp (snd _ _))))
  exact ComputableInPolyTime.optionElimWithInput hsol (const 1) hprod

private theorem diagBasis_poly :
    ComputableInPolyTime (fun p : ℕ × List ℤ => diagBasis p.1 p.2)
      (encPair encUnary (encList encIntBin)) encIntTable := by
  simp_rw [diagBasis_eq]
  let enc0 := encPair encUnary (encList encIntBin)
  let enc1 := encPair enc0 encUnary
  let enc2 := encPair enc1 encUnary
  refine mapWithInput (unary_range' (fst encUnary (encList encIntBin))) ?_
  refine mapWithInput (unary_range' ((fst enc0 encUnary).fst')) ?_
  have houter : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × ℕ) × ℕ => p.1.2) enc2 encUnary :=
    (fst enc1 encUnary).snd'
  have hds : ComputableInPolyTime (fun p : ((ℕ × List ℤ) × ℕ) × ℕ => p.1.1.2)
      enc2 (encList encIntBin) := (fst enc1 encUnary).fst'.snd'
  exact (decide_eq' (snd enc1 encUnary) houter).ite_decide
    ((ComputableInPolyTime.listGetD (encA := encIntBin) 1).comp (hds.prod houter)) (const 0)

private theorem intTableCols_poly :
    ComputableInPolyTime intTableCols IntTable.enc encIntTable := by
  change ComputableInPolyTime (fun AP : IntTable => intTableCols AP) _ _
  simp_rw [intTableCols_eq]
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  exact computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop)

private theorem colsToRatTable_poly :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => colsToRatTable p.1 p.2)
      (encPair encUnary encIntTable) RatTable.enc := by
  simp_rw [colsToRatTable_eq]
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List (List ℤ) =>
        (List.range p.1).map fun i =>
          (List.range p.1).map fun j => ((p.2.getD j []).getD i 0 : ℚ))
      (encPair encUnary encIntTable) (encList (encList encRat)) := by
    refine mapWithInput (unary_range' (fst _ _)) ?_
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    exact rat_intCast.comp (computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop))
  fun_prop

/-! ### Reachable-State Size Bound and Main Polytime Theorem -/

private theorem basisDiagEntry_bound_of_input (sys : IntTable × List ℤ) :
    let L := (encIntLinearSystem sys).length
    let A := sys.1
    let Arat := intTableToRatTable A
    let P := (rationalElim Arat).pivotRows
    let r := P.length
    let AP := selectIntRows A P
    let APrat := intTableToRatTable AP
    let B := stageEntryBound L (L + 1) (2 ^ ((L + 2) * L))
    r ≤ L ∧ AP.numCols ≤ L ∧
    (∀ j : Fin r, 0 ≤ basisDiagEntry APrat j.val ∧
      basisDiagEntry APrat j.val ≤ ((B ^ L : ℕ) : ℤ)) ∧
    (∀ i : Fin r, ∀ c : Fin AP.numCols, |AP.toMatrix i c| ≤ ((2 ^ L : ℕ) : ℤ)) := by
  intro L A Arat P r AP APrat B
  have hAL : (IntTable.enc A).length ≤ L :=
    length_le_encPair_left IntTable.enc (encList encIntBin) sys
  obtain ⟨hmA, hnA, hrowsA⟩ := intTable_encoding_bounds A
  have hmL : A.numRows ≤ L := hmA.trans hAL
  have hnL : A.numCols ≤ L := hnA.trans hAL
  have hrowsL : (encIntTable A.rows).length ≤ L := hrowsA.trans hAL
  have hinv := bareissElim_inv (clearDenoms_wellFormed Arat)
  have hP_lt : ∀ p ∈ P, p < A.numRows := hinv.row_lt
  have hr_le_m : r ≤ A.numRows := by
    have hsub := hinv.row_nodup.subperm fun x hx => List.mem_range.mpr (hP_lt x hx)
    exact hsub.length_le.trans_eq List.length_range
  have hrL : r ≤ L := hr_le_m.trans hmL
  have hAP_abs : ∀ i : Fin r, ∀ c : Fin AP.numCols, |AP.toMatrix i c| ≤ ((2 ^ L : ℕ) : ℤ) := by
    intro i c
    have hsel := selectIntRows_toMatrix A P hP_lt i c
    have hmat : AP.toMatrix i c = A.entry (P[i.val]) c.val := hsel
    rw [hmat]
    exact abs_getD_getD_le_two_pow_encIntTable.trans
      (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega) hrowsL))
  refine ⟨hrL, hnL, fun j => ?_, hAP_abs⟩
  set ej : List ℚ := (List.range r).map fun i => if i = j.val then (1 : ℚ) else 0
  have hAPcols : AP.numCols = A.numCols := rfl
  have hbd_sol := ratSolve_entry_bounds ⟨APrat, ej⟩ (b := L)
    (fun i c => by
      have hrat := intTableToRatTable_toMatrix AP
      have hval : (⟨APrat, ej⟩ : LinearSystemInput).matrix.toMatrix i c =
          (AP.toMatrix i c : ℚ) := by
        change (intTableToRatTable AP).toMatrix i c = (AP.toMatrix i c : ℚ)
        rw [hrat]; rfl
      rw [hval, Rat.num_intCast, Rat.den_intCast]
      have habs := hAP_abs i c
      exact ⟨Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using habs), Nat.one_le_two_pow⟩)
    (fun i => by
      dsimp only [ej]
      rw [getD_map_range _ 0 (show i.val < r from i.isLt)]
      split_ifs <;> simp [Nat.one_le_two_pow])
  dsimp only [basisDiagEntry_eq]
  rw [show (List.range APrat.numRows).map (fun i => if i = j.val then (1 : ℚ) else 0) = ej from rfl]
  cases hsol : (ratSolve ⟨APrat, ej⟩).solution with
  | none =>
    dsimp only
    exact ⟨by omega, Int.ofNat_le.mpr (Nat.one_le_pow _ _ (one_le_stageEntryBound ..))⟩
  | some y =>
    dsimp only
    have hylen : y.length = AP.numCols := (ratSolve_spec ⟨APrat, ej⟩).1 y hsol |>.1
    have hB_mono : stageEntryBound r (AP.numCols + 1) (2 ^ ((AP.numCols + 2) * L)) ≤ B := by
      have hmin : min r (AP.numCols + 1) ≤ min L (L + 1) := by omega
      have hbase : 2 ^ ((AP.numCols + 2) * L) + 1 ≤ 2 ^ ((L + 2) * L) + 1 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by rw [hAPcols]; nlinarith)) 1
      unfold stageEntryBound
      exact Nat.mul_le_mul (Nat.factorial_le (by omega))
        ((Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
    have hprod_pos : 0 ≤ (y.map fun q => (q.den : ℤ)).prod :=
      List.prod_nonneg fun d hd => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hd; exact Nat.cast_nonneg _
    have hprod_nat : (y.map Rat.den).prod ≤ B ^ L := by
      calc (y.map Rat.den).prod ≤ B ^ (y.map Rat.den).length := by
            have hle : ∀ d ∈ y.map Rat.den, d ≤ B := fun d hd => by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
              exact (hbd_sol y hsol q hq).2.trans hB_mono
            clear hbd_sol hsol hylen hprod_pos
            generalize hds : y.map Rat.den = ds at hle ⊢
            clear hds
            induction ds with
            | nil => simp
            | cons a as ih =>
              simp only [List.prod_cons, List.length_cons, pow_succ']
              exact Nat.mul_le_mul (hle a (by simp)) (ih fun d hd => hle d (by simp [hd]))
        _ ≤ B ^ L := by
            rw [List.length_map, hylen, hAPcols]
            exact Nat.pow_le_pow_right (one_le_stageEntryBound ..) hnL
    refine ⟨hprod_pos, ?_⟩
    have heq : (y.map fun q => (q.den : ℤ)).prod = ((y.map Rat.den).prod : ℤ) := by
      clear hbd_sol hsol hylen hprod_pos hprod_nat
      induction y with
      | nil => simp
      | cons q qs ih => simp [ih]
    rw [heq]
    exact_mod_cast hprod_nat

private theorem insertAllCols_states_bound (sys : IntTable × List ℤ) (k : ℕ)
    (hk :
      let P := (rationalElim (intTableToRatTable sys.1)).pivotRows
      let r := P.length
      let AP := selectIntRows sys.1 P
      k ≤ (List.range ((intTableCols AP).length * r)).length) :
    let P := (rationalElim (intTableToRatTable sys.1)).pivotRows
    let r := P.length
    let AP := selectIntRows sys.1 P
    let APrat := intTableToRatTable AP
    let Ds := (List.range r).map fun j => basisDiagEntry APrat j
    let H0 := diagBasis r Ds
    let cols := intTableCols AP
    (encPair encIntTable (encList encIntBin)
      (((List.range (cols.length * r)).take k).foldl
        (flatInsertStep r cols) (H0, []))).length ≤
      1000 * ((encIntLinearSystem sys).length + 1) ^ 7 := by
  intro P r AP APrat Ds H0 cols
  set L := (encIntLinearSystem sys).length
  set B := stageEntryBound L (L + 1) (2 ^ ((L + 2) * L))
  set maxB := B ^ L + 2 ^ L
  obtain ⟨hrL, hnL, hD_bd, hAP_abs⟩ := basisDiagEntry_bound_of_input sys
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hk0 : k = 0 := by
      have hr0' : (rationalElim (intTableToRatTable sys.1)).pivotRows.length = 0 := hr0
      simp only [hr0', mul_zero, List.length_range, Nat.le_zero] at hk
      exact hk
    subst hk0
    simp only [List.take_zero, List.foldl_nil, length_encPair]
    have hH0nil : H0 = [] := by simp [H0, diagBasis_eq, hr0]
    rw [hH0nil]
    have h1 : 1 ≤ (L + 1) ^ 7 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hnil1 : (encIntTable ([] : List (List ℤ))).length = 0 := by simp [encIntTable]
    have hnil2 : (encList encIntBin ([] : List ℤ)).length = 0 := by simp
    rw [hnil1, hnil2]; omega
  · set A := sys.1
    set Arat := intTableToRatTable A
    have helim := rationalElim_spec Arat
    have hP_lt : ∀ p ∈ P, p < A.numRows :=
      (bareissElim_inv (clearDenoms_wellFormed Arat)).row_lt
    let S : Fin r → Fin A.numRows := fun i => ⟨P[i.val], hP_lt _ (List.getElem_mem i.isLt)⟩
    have hAP_mat : APrat.toMatrix = fun i : Fin r => A.toMatrix.map (Int.cast : ℤ → ℚ) (S i) := by
      ext i j
      have h1 := intTableToRatTable_toMatrix (selectIntRows A P)
      have h2 : APrat.toMatrix i j = ((selectIntRows A P).toMatrix i j : ℚ) := by
        change (intTableToRatTable (selectIntRows A P)).toMatrix i j = _
        rw [h1]; rfl
      have h3 : (selectIntRows A P).toMatrix i j = A.toMatrix (S i) j :=
        selectIntRows_toMatrix A P hP_lt i j
      rw [h2, h3]; rfl
    have hli : LinearIndependent ℚ (fun i : Fin r => A.toMatrix.map (Int.cast : ℤ → ℚ) (S i)) := by
      have hraw := helim.2.2.2.2.2.2.2.2.1
      have hArat_eq : Arat.toMatrix = A.toMatrix.map (Int.cast : ℤ → ℚ) :=
        intTableToRatTable_toMatrix A
      rw [← hArat_eq]
      exact hraw
    have hsurj : Function.Surjective APrat.toMatrix.mulVecLin :=
      mulVecLin_surjective_of_rows_linearIndependent APrat.toMatrix (hAP_mat ▸ hli)
    let D : Fin r → ℤ := fun j => basisDiagEntry APrat j.val
    have hD_pos : ∀ j : Fin r, 0 < D j := fun j => (basisDiagEntry_spec hsurj j).1
    have hD_le : ∀ j : Fin r, D j ≤ (maxB : ℤ) := fun j =>
      (hD_bd j).2.trans (Int.ofNat_le.mpr (Nat.le_add_right _ _))
    have hH0_inv : BasisInv r D H0 := by
      have hDs_get : ∀ j : Fin r, Ds.getD j.val 1 = D j := fun j => by
        dsimp only [Ds, D]
        rw [getD_map_range _ 1 j.isLt]
      have hcol_get : ∀ j < r, H0.getD j [] =
          (List.range r).map (fun i => if i = j then Ds.getD j 1 else 0) := fun j hj => by
        dsimp only [H0, diagBasis_eq]
        rw [getD_map_range _ [] hj]
      have hentry : ∀ j < r, ∀ i < r,
          (H0.getD j []).getD i 0 = if i = j then Ds.getD j 1 else 0 :=
        fun j hj i hi => by rw [hcol_get j hj, getD_map_range _ 0 hi]
      refine ⟨by simp [H0, diagBasis_eq], fun j hj => by rw [hcol_get j hj]; simp,
        fun j hj i hij => by
          rw [hentry j hj i (hij.trans hj)]; split_ifs <;> omega,
        fun j => by
          rw [hentry j.val j.isLt j.val j.isLt]; simp only [↓reduceIte,
            hDs_get j]; exact hD_pos j,
        fun j => by
          rw [hentry j.val j.isLt j.val j.isLt]; simp only [↓reduceIte, hDs_get j]; exact le_rfl,
        fun j hj i hi hij => by
          rw [hentry j hj i hi]; split_ifs <;> omega,
        fun j i hij => by
          rw [hentry j.val j.isLt i.val i.isLt]; split_ifs with h
          · omega
          · exact hD_pos i⟩
    have hcol_len : ∀ c < cols.length, (cols.getD c []).length = r := by
      intro c hc
      simp only [cols, intTableCols_eq, List.length_map, List.length_range] at hc ⊢
      rw [getD_map_range _ [] hc]
      simp [AP, selectIntRows_eq, r]
    have hcol_bd : ∀ c < cols.length, ∀ i, |(cols.getD c []).getD i 0| ≤ (maxB : ℤ) := by
      intro c hc i
      simp only [cols, intTableCols_eq, List.length_map, List.length_range] at hc
      rw [show cols.getD c [] = (List.range r).map fun i => AP.entry i c by
        dsimp only [cols, intTableCols_eq]
        rw [getD_map_range _ [] hc]; rfl]
      by_cases hi : i < r
      · rw [getD_map_range _ 0 hi]
        exact (hAP_abs ⟨i, hi⟩ ⟨c, hc⟩).trans (Int.ofNat_le.mpr (Nat.le_add_left _ _))
      · rw [List.getD_eq_default _ _ (by simp; omega), abs_zero]; positivity
    have hk' : k ≤ cols.length * r := by simpa using hk
    have hinv := flatLoop_take_inv hr_pos hD_le (Nat.cast_nonneg _) hcol_len hcol_bd hH0_inv k hk'
    simp only [flatLoopInv_iff] at hinv
    set st := ((List.range (cols.length * r)).take k).foldl (flatInsertStep r cols) (H0, [])
    have hst1_len : (encIntTable st.1).length ≤
      L * (2 * (L * (2 * (maxB.size + 1) + 2)) + 2) := by
      refine length_encIntTable_le_of_bound (hinv.1.len.le.trans hrL) ?_ ?_
      · intro row hrow
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
        have hjr : j < r := hinv.1.len ▸ hj
        have hget := hinv.1.col_len j hjr
        rw [List.getD_eq_getElem _ _ hj] at hget
        exact hget.le.trans hrL
      · intro row hrow z hz
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
        have hbd := basisInv_entry_abs_le hinv.1 hD_le (Nat.cast_nonneg _) (j := j) (i := i)
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hi] at hbd
        exact hbd
    have hst2_len : (encList encIntBin st.2).length ≤ L * (2 * (maxB.size + 1) + 2) := by
      by_cases hmod : k % r = 0
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [st]
        · have hk1 : k = (k - 1) + 1 := by omega
          have htake : (List.range (cols.length * r)).take k =
              (List.range (cols.length * r)).take (k - 1) ++ [k - 1] := by
            rw [hk1, List.take_succ_eq_append_getElem (by simp; omega)]; simp
          have hprev := flatLoop_take_inv hr_pos hD_le (Nat.cast_nonneg _) hcol_len hcol_bd
            hH0_inv (k - 1) (by omega)
          simp only [flatLoopInv_iff] at hprev
          have hst_eq : st = flatInsertStep r cols
              (((List.range (cols.length * r)).take (k - 1)).foldl
                (flatInsertStep r cols) (H0, [])) (k - 1) := by
            dsimp only [st]; rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hst_eq]
          set stP := ((List.range (cols.length * r)).take (k - 1)).foldl
            (flatInsertStep r cols) (H0, [])
          have hc_lt : (k - 1) / r < cols.length := (Nat.div_lt_iff_lt_mul hr_pos).mpr (by omega)
          have hj_lt : (k - 1) % r < r := Nat.mod_lt _ hr_pos
          dsimp only [flatInsertStep_eq]
          set v0 := if (k - 1) % r = 0 then cols.getD ((k - 1) / r) [] else stP.2
          have hv0_len : v0.length = r := by
            dsimp only [v0]; split_ifs with h0
            · exact hcol_len _ hc_lt
            · exact (hprev.2.2 h0).1
          have hv0_zero : ∀ i < (k - 1) % r, v0.getD i 0 = 0 := fun i hi => by
            dsimp only [v0]; split_ifs with h0
            · omega
            · exact (hprev.2.2 h0).2.1 i hi
          have hv0_bd : ∀ i, |v0.getD i 0| ≤ (maxB : ℤ) := fun i => by
            dsimp only [v0]; split_ifs with h0
            · exact hcol_bd _ hc_lt i
            · exact (hprev.2.2 h0).2.2.1 i
          obtain ⟨-, hv'len, -, hv'bd, -⟩ :=
            insertStep_spec hprev.1 hD_le (Nat.cast_nonneg _) hv0_len hj_lt hv0_zero hv0_bd
          refine length_encList_intBin_le_of_bound (hv'len.le.trans hrL) fun z hz => ?_
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
          have hbi := hv'bd i
          rwa [List.getD_eq_getElem _ _ hi] at hbi
      · obtain ⟨hvlen, -, hvbd, -⟩ := hinv.2.2 hmod
        refine length_encList_intBin_le_of_bound (hvlen.le.trans hrL) fun z hz => ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
        have hbi := hvbd i
        rwa [List.getD_eq_getElem _ _ hi] at hbi
    have hBsz_ge : 2 * (L * (2 * (L * (2 * (maxB.size + 1) + 2)) + 2)) + 1 +
        L * (2 * (maxB.size + 1) + 2) ≤ 1000 * (L + 1) ^ 7 := by
      have hstage : B.size ≤ (L + 1) * ((L + 1) + ((L + 2) * L + 2)) + 2 := by
        refine (size_stageEntryBound_le L (L + 1) (2 ^ ((L + 2) * L))).trans ?_
        have hmin : min L (L + 1) = L := min_eq_left (Nat.le_succ L)
        rw [hmin]
        have hs1 : (L + 1).size ≤ L + 1 := Nat.size_le_self _
        have hs2 : (2 ^ ((L + 2) * L) + 1).size ≤ (L + 2) * L + 2 := by
          refine Nat.size_le.mpr ?_
          have h1 : 2 ^ ((L + 2) * L) + 1 ≤ 2 ^ ((L + 2) * L + 1) := by
            rw [pow_succ]; have := Nat.one_le_two_pow (n := (L + 2) * L); omega
          exact h1.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
        nlinarith
      have hmaxSz : maxB.size ≤ L * B.size + L + 3 := by
        have h1 := Nat.size_add_le (B ^ L) (2 ^ L)
        have h2 := Nat.size_pow_le B L
        have h3 : (2 ^ L).size = L + 1 := Nat.size_pow
        dsimp only [maxB]
        omega
      have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
      have hB1 : B.size ≤ 10 * (L + 1) ^ 3 := by nlinarith
      have hM1 : maxB.size + 1 ≤ 15 * (L + 1) ^ 4 := by
        have : L * B.size ≤ (L + 1) * (10 * (L + 1) ^ 3) :=
          Nat.mul_le_mul (Nat.le_succ L) hB1
        nlinarith
      have hV1 : L * (2 * (maxB.size + 1) + 2) ≤ 35 * (L + 1) ^ 5 := by
        have : L * (2 * (maxB.size + 1) + 2) ≤ (L + 1) * (32 * (L + 1) ^ 4) :=
          Nat.mul_le_mul (Nat.le_succ L) (by nlinarith [Nat.one_le_pow 4 (L + 1) hL1])
        nlinarith
      have hH1 : L * (2 * (L * (2 * (maxB.size + 1) + 2)) + 2) ≤ 75 * (L + 1) ^ 6 := by
        have : L * (2 * (L * (2 * (maxB.size + 1) + 2)) + 2) ≤
            (L + 1) * (72 * (L + 1) ^ 5) :=
          Nat.mul_le_mul (Nat.le_succ L) (by nlinarith [Nat.one_le_pow 5 (L + 1) hL1])
        nlinarith
      have hp6 : (L + 1) ^ 6 ≤ (L + 1) ^ 7 := Nat.pow_le_pow_right hL1 (by omega)
      have hp5 : (L + 1) ^ 5 ≤ (L + 1) ^ 7 := Nat.pow_le_pow_right hL1 (by omega)
      have hp0 : 1 ≤ (L + 1) ^ 7 := Nat.one_le_pow 7 (L + 1) hL1
      omega
    simp only [length_encPair]
    omega

private theorem ratElimPivotRows_poly :
    ComputableInPolyTime (fun T : RatTable => (rationalElim T).pivotRows)
      RatTable.enc (encList encUnary) := by fun_prop

private theorem ratSolveSol_poly :
    ComputableInPolyTime (fun p : RatTable × List ℚ => (ratSolve ⟨p.1, p.2⟩).solution)
      (encPair RatTable.enc (encList encRat)) (encOption (encList encRat)) := by fun_prop

private theorem insertAllCols_input_poly :
    ComputableInPolyTime
      (fun sys : IntTable × List ℤ =>
        let P := (rationalElim (intTableToRatTable sys.1)).pivotRows
        let r := P.length
        let AP := selectIntRows sys.1 P
        let APrat := intTableToRatTable AP
        let Ds := (List.range r).map fun j => basisDiagEntry APrat j
        let H0 := diagBasis r Ds
        insertAllCols r (intTableCols AP) H0)
      encIntLinearSystem encIntTable := by
  have hArat : ComputableInPolyTime (fun sys : IntTable × List ℤ => intTableToRatTable sys.1)
      encIntLinearSystem RatTable.enc :=
    intTableToRatTable_poly.comp (fst IntTable.enc (encList encIntBin))
  have hP : ComputableInPolyTime
      (fun sys : IntTable × List ℤ => (rationalElim (intTableToRatTable sys.1)).pivotRows)
      encIntLinearSystem (encList encUnary) :=
    ratElimPivotRows_poly.comp hArat
  have hr : ComputableInPolyTime
      (fun sys : IntTable × List ℤ => (rationalElim (intTableToRatTable sys.1)).pivotRows.length)
      encIntLinearSystem encUnary :=
    (ComputableInPolyTime.length (enc := encUnary) (encL := encList encUnary)).comp hP
  have hAP : ComputableInPolyTime
      (fun sys : IntTable × List ℤ =>
        selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows)
      encIntLinearSystem IntTable.enc :=
    selectIntRows_poly.comp ((fst IntTable.enc (encList encIntBin)).prod hP)
  have hAPrat : ComputableInPolyTime
      (fun sys : IntTable × List ℤ =>
        intTableToRatTable
          (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows))
      encIntLinearSystem RatTable.enc :=
    intTableToRatTable_poly.comp hAP
  have hDs : ComputableInPolyTime
      (fun sys : IntTable × List ℤ =>
        (List.range (rationalElim (intTableToRatTable sys.1)).pivotRows.length).map fun j =>
          basisDiagEntry
            (intTableToRatTable
              (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows)) j)
      encIntLinearSystem (encList encIntBin) :=
    mapWithInput (unary_range' hr)
      (basisDiagEntry_poly.comp
        ((hAPrat.comp (fst encIntLinearSystem encUnary)).prod (snd encIntLinearSystem encUnary)))
  have hH0 : ComputableInPolyTime
      (fun sys : IntTable × List ℤ =>
        diagBasis (rationalElim (intTableToRatTable sys.1)).pivotRows.length
          ((List.range (rationalElim (intTableToRatTable sys.1)).pivotRows.length).map fun j =>
            basisDiagEntry
              (intTableToRatTable
                (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows)) j))
      encIntLinearSystem encIntTable :=
    diagBasis_poly.comp (hr.prod hDs)
  have hcols : ComputableInPolyTime
      (fun sys : IntTable × List ℤ =>
        intTableCols (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows))
      encIntLinearSystem encIntTable :=
    intTableCols_poly.comp hAP
  have hlist : ComputableInPolyTime
      (fun sys : IntTable × List ℤ =>
        List.range
          ((intTableCols
            (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows)).length *
            (rationalElim (intTableToRatTable sys.1)).pivotRows.length))
      encIntLinearSystem (encList encUnary) :=
    unary_range' (unary_mul.comp
      (((ComputableInPolyTime.length (enc := encList encIntBin) (encL := encIntTable)).comp
        hcols).prod hr))
  let encSt := encPair encIntTable (encList encIntBin)
  have hBsz : PolyBounded (fun sys => (encIntLinearSystem sys).length)
      (fun sys => 1000 * ((encIntLinearSystem sys).length + 1) ^ 7) :=
    PolyBounded.of_forall_le 1000 7 fun _ => le_rfl
  exact (foldlWith (encIn := encIntLinearSystem) (encA := encUnary) (encB := encSt)
    (encL := encList encUnary) (encP := encPair encUnary encIntTable)
    (par := fun sys =>
      ((rationalElim (intTableToRatTable sys.1)).pivotRows.length,
       intTableCols (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows)))
    (list := fun sys =>
      List.range
        ((intTableCols
          (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows)).length *
          (rationalElim (intTableToRatTable sys.1)).pivotRows.length))
    (init := fun sys =>
      (diagBasis (rationalElim (intTableToRatTable sys.1)).pivotRows.length
        ((List.range (rationalElim (intTableToRatTable sys.1)).pivotRows.length).map fun j =>
          basisDiagEntry
            (intTableToRatTable
              (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows)) j),
       ([] : List ℤ)))
    (step := fun par st idx => flatInsertStep par.1 par.2 st idx)
    (hr.prod hcols) hlist (hH0.prod (const [])) flatInsertStep_poly hBsz
    insertAllCols_states_bound).fst'

/-- `diophantineDecide` is computable in polynomial time on multi-tape Turing machines. -/
theorem diophantineDecide_computableInPolyTime :
    ComputableInPolyTime diophantineDecide encIntLinearSystem encBool := by
  let AratOf : IntTable × List ℤ → RatTable := fun sys => intTableToRatTable sys.1
  let bratOf : IntTable × List ℤ → List ℚ := fun sys => sys.2.map (Int.cast : ℤ → ℚ)
  let POf : IntTable × List ℤ → List ℕ := fun sys => (rationalElim (AratOf sys)).pivotRows
  let rOf : IntTable × List ℤ → ℕ := fun sys => (POf sys).length
  let APOf : IntTable × List ℤ → IntTable := fun sys => selectIntRows sys.1 (POf sys)
  let APratOf : IntTable × List ℤ → RatTable := fun sys => intTableToRatTable (APOf sys)
  let bPOf : IntTable × List ℤ → List ℤ := fun sys => (POf sys).map fun p => sys.2.getD p 0
  let bPratOf : IntTable × List ℤ → List ℚ := fun sys => (bPOf sys).map (Int.cast : ℤ → ℚ)
  let DsOf : IntTable × List ℤ → List ℤ :=
    fun sys => (List.range (rOf sys)).map fun j => basisDiagEntry (APratOf sys) j
  let H0Of : IntTable × List ℤ → List (List ℤ) := fun sys => diagBasis (rOf sys) (DsOf sys)
  let colsOf : IntTable × List ℤ → List (List ℤ) := fun sys => intTableCols (APOf sys)
  have hArat : ComputableInPolyTime AratOf encIntLinearSystem RatTable.enc :=
    intTableToRatTable_poly.comp (fst IntTable.enc (encList encIntBin))
  have hbrat : ComputableInPolyTime bratOf encIntLinearSystem (encList encRat) :=
    mapWithInput (snd IntTable.enc (encList encIntBin))
      (rat_intCast.comp (snd encIntLinearSystem encIntBin))
  have hP : ComputableInPolyTime POf encIntLinearSystem (encList encUnary) :=
    ratElimPivotRows_poly.comp hArat
  have hr : ComputableInPolyTime rOf encIntLinearSystem encUnary :=
    (ComputableInPolyTime.length (enc := encUnary) (encL := encList encUnary)).comp hP
  have hbP : ComputableInPolyTime bPOf encIntLinearSystem (encList encIntBin) :=
    mapWithInput hP ((ComputableInPolyTime.listGetD (encA := encIntBin) 0).comp
      (((snd IntTable.enc (encList encIntBin)).comp (fst encIntLinearSystem encUnary)).prod
        (snd encIntLinearSystem encUnary)))
  have hbPrat : ComputableInPolyTime bPratOf encIntLinearSystem (encList encRat) :=
    mapWithInput hbP (rat_intCast.comp (snd encIntLinearSystem encIntBin))
  have hHfinal : ComputableInPolyTime
      (fun sys => insertAllCols (rOf sys) (colsOf sys) (H0Of sys))
      encIntLinearSystem encIntTable := insertAllCols_input_poly
  have hHrat : ComputableInPolyTime (fun sys => colsToRatTable (rOf sys)
      (insertAllCols (rOf sys) (colsOf sys) (H0Of sys))) encIntLinearSystem RatTable.enc :=
    colsToRatTable_poly.comp (hr.prod hHfinal)
  have hsol0 : ComputableInPolyTime
      (fun sys => (ratSolve ⟨AratOf sys, bratOf sys⟩).solution)
      encIntLinearSystem (encOption (encList encRat)) :=
    ratSolveSol_poly.comp (hArat.prod hbrat)
  have hsolH : ComputableInPolyTime
      (fun sys => (ratSolve ⟨colsToRatTable (rOf sys)
        (insertAllCols (rOf sys) (colsOf sys) (H0Of sys)), bPratOf sys⟩).solution)
      encIntLinearSystem (encOption (encList encRat)) :=
    ratSolveSol_poly.comp (hHrat.prod hbPrat)
  have hcheck : ComputableInPolyTime
      (fun p : (IntTable × List ℤ) × List ℚ => p.2.all fun q => decide (q.den = 1))
      (encPair encIntLinearSystem (encList encRat)) encBool :=
    allWithInput (snd encIntLinearSystem (encList encRat))
      (decide_eq' (rat_den.comp (snd (encPair encIntLinearSystem (encList encRat)) encRat))
        (const 1))
  have hinner : ComputableInPolyTime
      (fun sys =>
        if rOf sys = 0 then true
        else (ratSolve ⟨colsToRatTable (rOf sys)
            (insertAllCols (rOf sys) (colsOf sys) (H0Of sys)), bPratOf sys⟩).solution.elim
          false (fun y => y.all fun q => decide (q.den = 1)))
      encIntLinearSystem encBool :=
    (decide_eq' hr (const 0)).ite_decide (const true)
      (ComputableInPolyTime.optionElimWithInput hsolH (const false) hcheck)
  have hmain : ComputableInPolyTime
      (fun sys =>
        (ratSolve ⟨AratOf sys, bratOf sys⟩).solution.elim false (fun _ =>
          if rOf sys = 0 then true
          else (ratSolve ⟨colsToRatTable (rOf sys)
              (insertAllCols (rOf sys) (colsOf sys) (H0Of sys)), bPratOf sys⟩).solution.elim
            false (fun y => y.all fun q => decide (q.den = 1))))
      encIntLinearSystem encBool :=
    ComputableInPolyTime.optionElimWithInput hsol0 (const false)
      (hinner.comp (fst encIntLinearSystem (encList encRat)))
  have hfeq : (fun sys =>
      (ratSolve ⟨AratOf sys, bratOf sys⟩).solution.elim false (fun _ =>
        if rOf sys = 0 then true
        else (ratSolve ⟨colsToRatTable (rOf sys)
            (insertAllCols (rOf sys) (colsOf sys) (H0Of sys)), bPratOf sys⟩).solution.elim
          false (fun y => y.all fun q => decide (q.den = 1)))) = diophantineDecide := by
    funext sys
    dsimp only [diophantineDecide_eq, AratOf, bratOf, rOf, colsOf, H0Of, bPratOf]
    cases (ratSolve ⟨intTableToRatTable sys.1, sys.2.map Int.cast⟩).solution with
    | none => rfl
    | some _ =>
      dsimp only [Option.elim]
      split_ifs with hr0
      · rfl
      · cases (ratSolve ⟨colsToRatTable (rationalElim (intTableToRatTable sys.1)).pivotRows.length
          (insertAllCols (rationalElim (intTableToRatTable sys.1)).pivotRows.length
            (intTableCols (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows))
            (diagBasis (rationalElim (intTableToRatTable sys.1)).pivotRows.length
              ((List.range (rationalElim (intTableToRatTable sys.1)).pivotRows.length).map
                (basisDiagEntry (intTableToRatTable
                  (selectIntRows sys.1 (rationalElim (intTableToRatTable sys.1)).pivotRows)))))),
          ((rationalElim (intTableToRatTable sys.1)).pivotRows.map fun i => sys.2.getD i 0).map
            Int.cast⟩).solution <;> rfl
  exact hfeq ▸ hmain

end PolyTimeBlocks

/-- **Integer linear system feasibility is in `P`**: deciding whether a system of linear
Diophantine equations `A x = b` has an integer solution lies in `Cslib.Complexity.P`. -/
theorem intLinearSystemFeasibility_mem_P :
    IntLinearSystemFeasibility ∈ P encIntLinearSystem :=
  ⟨diophantineDecide, diophantineDecide_computableInPolyTime,
    fun sys => (diophantineDecide_eq_true_iff sys).symm⟩

end CslibFrontier.Computability.Complexity.Problems.Diophantine
