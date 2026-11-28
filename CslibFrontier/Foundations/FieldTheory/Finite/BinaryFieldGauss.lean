module

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldPoly

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Gauss–Jordan Linear Solver over Explicit Binary Fields

Executable Gauss–Jordan RREF solver `bfGaussSolve` over `Cslib.BinaryField b` (represented by
`b`-bit coordinate words and multiplication table `tab = Cslib.BinaryField.fieldTable b`),
together with its mathematical correctness proof (`bfGaussSolve_correct`) and polynomial-time
multi-tape Turing machine certificate (`computableInPolyTime_bfGaussSolve`).
-/

public section

namespace CslibFrontier

open Cslib Cslib.BitString Cslib.BinaryField
open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Gauss–Jordan RREF definitions and correctness (`bfGaussSolve`) -/

/-- Find the smallest row index `r` with `p ≤ r < mat.length` whose `col`-th entry is nonzero, or
`mat.length` if none exists. -/
@[expose] def bfFindPivotRow (mat : List (List (List Bool))) (p col : ℕ) : ℕ :=
  (List.range mat.length).foldl (fun best r =>
    if best < mat.length then best
    else if p ≤ r && ((mat.getD r []).getD col []).any id then r
    else best) mat.length

private theorem bfFindPivotRow_spec (mat : List (List (List Bool))) (p col : ℕ) :
    (bfFindPivotRow mat p col = mat.length ∧
      ∀ r, p ≤ r → r < mat.length → ((mat.getD r []).getD col []).any id = false) ∨
    (p ≤ bfFindPivotRow mat p col ∧ bfFindPivotRow mat p col < mat.length ∧
      ((mat.getD (bfFindPivotRow mat p col) []).getD col []).any id = true) := by
  unfold bfFindPivotRow
  have hgen : ∀ n ≤ mat.length,
      let best := (List.range n).foldl (fun best r =>
        if best < mat.length then best
        else if p ≤ r && ((mat.getD r []).getD col []).any id then r
        else best) mat.length
      (best = mat.length ∧ ∀ r, p ≤ r → r < n → ((mat.getD r []).getD col []).any id = false) ∨
      (p ≤ best ∧ best < mat.length ∧ ((mat.getD best []).getD col []).any id = true) := by
    intro n
    induction n with
    | zero =>
      intro _
      left
      exact ⟨rfl, fun r _ hr => by omega⟩
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih (by omega) with ⟨hbest, hnone⟩ | ⟨hp, hlt, hnz⟩
      · rw [hbest, ite_eq_right (lt_irrefl _)]
        by_cases hcond : p ≤ n ∧ ((mat.getD n []).getD col []).any id = true
        · have hb : (decide (p ≤ n) && ((mat.getD n []).getD col []).any id) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcond
          rw [ite_eq_left hb]
          exact Or.inr ⟨hcond.1, by omega, hcond.2⟩
        · have hb : (decide (p ≤ n) && ((mat.getD n []).getD col []).any id) = false := by
            rw [Bool.and_eq_false_iff]
            by_cases hpn : p ≤ n
            · right; exact Bool.eq_false_iff.mpr fun ht => hcond ⟨hpn, ht⟩
            · left; exact decide_eq_false hpn
          rw [hb, ite_eq_right Bool.false_ne_true]
          left
          refine ⟨rfl, fun r hpr hrn => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hrn with hlt | rfl
          · exact hnone r hpr hlt
          · exact Bool.eq_false_iff.mpr fun ht => hcond ⟨hpr, ht⟩
      · rw [ite_eq_left hlt]
        exact Or.inr ⟨hp, hlt, hnz⟩
  exact hgen mat.length le_rfl

/-- One Gauss–Jordan elimination step at column `col`. State is `(pivCols, mat)`. -/
@[expose] def bfGaussStep (b q C : ℕ) (tab : List (List (List Bool)))
    (st : List ℕ × List (List (List Bool))) (col : ℕ) :
    List ℕ × List (List (List Bool)) :=
  let p := st.1.length
  let r := bfFindPivotRow st.2 p col
  if r < st.2.length then
    let pivRowRaw := st.2.getD r []
    let inv := bfInv b q tab (pivRowRaw.getD col [])
    let pivRow := (List.range (C + 1)).map fun j =>
      fieldMul tab inv (pivRowRaw.getD j (List.replicate b false))
    let mat' := (List.range st.2.length).map fun i =>
      if i == p then pivRow
      else
        let row := if i == r then st.2.getD p [] else st.2.getD i []
        let fac := row.getD col (List.replicate b false)
        (List.range (C + 1)).map fun j =>
          listXor b [row.getD j (List.replicate b false),
            fieldMul tab fac (pivRow.getD j (List.replicate b false))]
    (st.1 ++ [col], mat')
  else st

/-- Run Gauss–Jordan RREF over columns `0 .. C - 1` and extract a solution vector of length `C`. -/
@[expose] def bfGaussSolve (b q C : ℕ) (tab : List (List (List Bool)))
    (mat : List (List (List Bool))) : List (List Bool) :=
  let res := (List.range C).foldl (bfGaussStep b q C tab) ([], mat)
  (List.range C).map fun c =>
    (List.range res.1.length).foldl (fun acc i =>
      if res.1.getD i C == c then
        (res.2.getD i []).getD C (List.replicate b false)
      else acc) (List.replicate b false)

/-- Well-formedness of an `N × (C + 1)` matrix of `b`-bit coordinate words. -/
@[expose] def IsMatShape (b N C : ℕ) (mat : List (List (List Bool))) : Prop :=
  mat.length = N ∧ ∀ row ∈ mat, row.length = C + 1 ∧ ∀ w ∈ row, w.length = b

/-- Solution predicate for an augmented matrix `[A | rhs]` of shape `N × (C + 1)` over
`BinaryField b`. -/
@[expose] def IsMatSol {b : ℕ} (hb : b ≠ 0) (C : ℕ) (mat : List (List (List Bool)))
    (v : Fin C → BinaryField b) : Prop :=
  ∀ r < mat.length,
    (∑ c : Fin C, fieldOfBits (BinaryField.basis hb) ((mat.getD r []).getD c.val []) * v c) =
      fieldOfBits (BinaryField.basis hb) ((mat.getD r []).getD C [])

theorem bfGaussStep_shape {b q C N : ℕ} {tab : List (List (List Bool))}
    (htab : tab.length = b) {st : List ℕ × List (List (List Bool))} {col : ℕ}
    (hshape : IsMatShape b N C st.2) :
    IsMatShape b N C (bfGaussStep b q C tab st col).2 := by
  unfold bfGaussStep
  dsimp only
  split_ifs with hlt
  · refine ⟨by simp [hshape.1], fun row hrow => ?_⟩
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    by_cases hip : (i == st.1.length) = true
    · rw [ite_eq_left hip]
      refine ⟨by simp, fun w hw => ?_⟩
      simp only [List.mem_map, List.mem_range] at hw
      obtain ⟨j, _, rfl⟩ := hw
      rw [length_fieldMul, htab]
    · rw [ite_eq_right hip]
      refine ⟨by simp, fun w hw => ?_⟩
      simp only [List.mem_map, List.mem_range] at hw
      obtain ⟨j, _, rfl⟩ := hw
      exact length_listXor b _
  · exact hshape

/-- Row helper: reading entry `(r, j)` of a well-shaped matrix ignores fallback. -/
private theorem mat_entry_eq {b N C : ℕ} {mat : List (List (List Bool))}
    (hshape : IsMatShape b N C mat) {r j : ℕ} (hr : r < N) (hj : j < C + 1) :
    (mat.getD r []).getD j (List.replicate b false) = (mat.getD r []).getD j [] := by
  have hr' : r < mat.length := hshape.1 ▸ hr
  have hrowLen : (mat.getD r []).length = C + 1 := by
    rw [List.getD_eq_getElem _ _ hr']
    exact (hshape.2 _ (List.getElem_mem hr')).1
  exact (List.getD_eq_getElem _ _ (hrowLen ▸ hj)).trans
    (List.getD_eq_getElem _ _ (hrowLen ▸ hj)).symm

private theorem bfGaussStep_sol_iff {b C N : ℕ} (hb : b ≠ 0)
    {st : List ℕ × List (List (List Bool))} {col : ℕ}
    (hshape : IsMatShape b N C st.2) (hcol : col < C) (hp : st.1.length ≤ N)
    (v : Fin C → BinaryField b) :
    IsMatSol hb C (bfGaussStep b (2 ^ b) C (fieldTable b) st col).2 v ↔
      IsMatSol hb C st.2 v := by
  set tab := fieldTable b
  have htab : IsMulTable (BinaryField.basis hb) tab := isMulTable_fieldTable hb
  have hshape' := bfGaussStep_shape (q := 2 ^ b) (col := col) htab.1 hshape
  unfold bfGaussStep
  dsimp only
  set p := st.1.length
  set r := bfFindPivotRow st.2 p col
  by_cases hlt : r < st.2.length
  · rw [ite_eq_left hlt]
    have hpr_spec := bfFindPivotRow_spec st.2 p col
    have ⟨hpr, hrl, hnz⟩ : p ≤ r ∧ r < st.2.length ∧
        ((st.2.getD r []).getD col []).any id = true := by
      rcases hpr_spec with ⟨heq, _⟩ | hok
      · omega
      · exact hok
    have hNlen := hshape.1
    have hpN : p < N := by omega
    have hrN : r < N := by omega
    have hval_nz : fieldOfBits (BinaryField.basis hb) ((st.2.getD r []).getD col []) ≠ 0 := by
      have hrow := hshape.2 (st.2.getD r [])
        (by rw [List.getD_eq_getElem _ _ hrl]; exact List.getElem_mem hrl)
      have hwlen : ((st.2.getD r []).getD col []).length = b := by
        rw [List.getD_eq_getElem _ _ (by omega : col < (st.2.getD r []).length)]
        exact hrow.2 _ (List.getElem_mem _)
      exact (any_id_eq_true_iff_fieldOfBits_ne_zero hb hwlen).mp hnz
    set pivRowRaw := st.2.getD r []
    set inv := bfInv b (2 ^ b) tab (pivRowRaw.getD col [])
    have hinv_val : fieldOfBits (BinaryField.basis hb) inv =
        (fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD col []))⁻¹ :=
      fieldOfBits_bfInv hb hval_nz
    have hinv_ne : fieldOfBits (BinaryField.basis hb) inv ≠ 0 := by
      rw [hinv_val]; exact inv_ne_zero hval_nz
    set pivRow := (List.range (C + 1)).map fun j =>
      fieldMul tab inv (pivRowRaw.getD j (List.replicate b false))
    have hpiv_entry : ∀ j < C + 1,
        fieldOfBits (BinaryField.basis hb) (pivRow.getD j []) =
          fieldOfBits (BinaryField.basis hb) inv *
            fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD j []) := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by simp [pivRow, hj])]
      simp only [pivRow, List.getElem_map, List.getElem_range]
      rw [fieldOfBits_fieldMul htab, mat_entry_eq hshape hrN hj]
    set mat' := (List.range st.2.length).map fun i =>
      if i == p then pivRow
      else
        let row := if i == r then st.2.getD p [] else st.2.getD i []
        let fac := row.getD col (List.replicate b false)
        (List.range (C + 1)).map fun j =>
          listXor b [row.getD j (List.replicate b false),
            fieldMul tab fac (pivRow.getD j (List.replicate b false))]
    have hmat'_len : mat'.length = N := by simp [mat', hshape.1]
    have hmat'_p : ∀ j < C + 1,
        fieldOfBits (BinaryField.basis hb) ((mat'.getD p []).getD j []) =
          fieldOfBits (BinaryField.basis hb) inv *
            fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD j []) := by
      intro j hj
      have hget : mat'.getD p [] = pivRow := by
        rw [List.getD_eq_getElem _ _ (by rw [hmat'_len]; exact hpN)]
        simp [mat']
      rw [hget, hpiv_entry j hj]
    have hmat'_ne : ∀ i < N, i ≠ p → ∀ j < C + 1,
        let src := if i = r then p else i
        fieldOfBits (BinaryField.basis hb) ((mat'.getD i []).getD j []) =
          fieldOfBits (BinaryField.basis hb) ((st.2.getD src []).getD j []) +
            fieldOfBits (BinaryField.basis hb) ((st.2.getD src []).getD col []) *
              fieldOfBits (BinaryField.basis hb) (pivRow.getD j []) := by
      intro i hi hip j hj
      have hsrcN : (if i = r then p else i) < N := by split_ifs <;> omega
      have hget : mat'.getD i [] =
          let row := if i == r then st.2.getD p [] else st.2.getD i []
          let fac := row.getD col (List.replicate b false)
          (List.range (C + 1)).map fun k =>
            listXor b [row.getD k (List.replicate b false),
              fieldMul tab fac (pivRow.getD k (List.replicate b false))] := by
        rw [List.getD_eq_getElem _ _ (by rw [hmat'_len]; exact hi)]
        simp only [mat', List.getElem_map, List.getElem_range, beq_false_of_ne hip,
          Bool.false_eq_true, ↓reduceIte]
      rw [hget, List.getD_eq_getElem _ _ (by simp [hj])]
      simp only [List.getElem_map, List.getElem_range, fieldOfBits_listXor_pair hb,
        fieldOfBits_fieldMul htab]
      have hrow_eq : (if i == r then st.2.getD p [] else st.2.getD i []) =
          st.2.getD (if i = r then p else i) [] := by
        by_cases hir : i = r <;> simp [hir]
      rw [hrow_eq, mat_entry_eq hshape hsrcN hj,
        mat_entry_eq hshape hsrcN (by omega : col < C + 1)]
      have hpiv_fb : pivRow.getD j (List.replicate b false) = pivRow.getD j [] := by
        have hplen : pivRow.length = C + 1 := by simp [pivRow]
        rw [List.getD_eq_getElem _ _ (hplen ▸ hj), List.getD_eq_getElem _ _ (hplen ▸ hj)]
      rw [hpiv_fb]
    have hpiv_eq_iff :
        ((∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRow.getD c.val []) * v c) =
          fieldOfBits (BinaryField.basis hb) (pivRow.getD C [])) ↔
        ((∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD c.val []) * v c) =
          fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD C [])) := by
      have hsum :
          (∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRow.getD c.val []) * v c) =
          fieldOfBits (BinaryField.basis hb) inv *
            ∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD c.val []) * v c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hpiv_entry c.val (by omega), mul_assoc]
      rw [hsum, hpiv_entry C (Nat.lt_succ_self C), mul_right_inj' hinv_ne]
    constructor
    · intro hsol i hi
      rw [hshape.1] at hi
      have hsol_p :
          (∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRow.getD c.val []) * v c) =
          fieldOfBits (BinaryField.basis hb) (pivRow.getD C []) := by
        have hp' := hsol p (by rw [hmat'_len]; exact hpN)
        have h1 : (∑ c : Fin C,
            fieldOfBits (BinaryField.basis hb) ((mat'.getD p []).getD c.val []) * v c) =
            ∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRow.getD c.val []) * v c :=
          Finset.sum_congr rfl fun c _ => by
            rw [hmat'_p c.val (by omega), ← hpiv_entry c.val (by omega)]
        rw [h1, hmat'_p C (Nat.lt_succ_self C), ← hpiv_entry C (Nat.lt_succ_self C)] at hp'
        exact hp'
      have hsol_r : (∑ c : Fin C,
          fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD c.val []) * v c) =
          fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD C []) := hpiv_eq_iff.mp hsol_p
      by_cases hir : i = r
      · subst hir; exact hsol_r
      · let i' := if i = p then r else i
        have hi'N : i' < N := by dsimp only [i']; split_ifs <;> omega
        have hi'p : i' ≠ p := by dsimp only [i']; split_ifs <;> omega
        have hsrc : (if i' = r then p else i') = i := by
          dsimp only [i']; by_cases hip : i = p <;> simp [hip, hir]
        have hrow := hsol i' (by rw [hmat'_len]; exact hi'N)
        have hsum' : (∑ c : Fin C,
            fieldOfBits (BinaryField.basis hb) ((mat'.getD i' []).getD c.val []) * v c) =
            (∑ c : Fin C,
              fieldOfBits (BinaryField.basis hb) ((st.2.getD i []).getD c.val []) * v c) +
            fieldOfBits (BinaryField.basis hb) ((st.2.getD i []).getD col []) *
              (∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRow.getD c.val []) * v c) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hne := hmat'_ne i' hi'N hi'p c.val (by omega)
          dsimp only at hne
          rw [hsrc] at hne
          rw [hne, add_mul, mul_assoc]
        have hrhs' := hmat'_ne i' hi'N hi'p C (Nat.lt_succ_self C)
        dsimp only at hrhs'
        rw [hsrc] at hrhs'
        rw [hsum', hrhs', hsol_p] at hrow
        exact add_right_cancel hrow
    · intro hsol i hi
      rw [hmat'_len] at hi
      have hsol_p :
          (∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRow.getD c.val []) * v c) =
          fieldOfBits (BinaryField.basis hb) (pivRow.getD C []) :=
        hpiv_eq_iff.mpr (hsol r hrl)
      by_cases hip : i = p
      · subst hip
        have h1 : (∑ c : Fin C,
            fieldOfBits (BinaryField.basis hb) ((mat'.getD p []).getD c.val []) * v c) =
            ∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRow.getD c.val []) * v c :=
          Finset.sum_congr rfl fun c _ => by
            rw [hmat'_p c.val (by omega), ← hpiv_entry c.val (by omega)]
        rw [h1, hmat'_p C (Nat.lt_succ_self C), ← hpiv_entry C (Nat.lt_succ_self C)]
        exact hsol_p
      · set src := if i = r then p else i
        have hsrcN : src < st.2.length := by
          rw [hshape.1]; dsimp only [src]; split_ifs <;> omega
        have hsum' : (∑ c : Fin C,
            fieldOfBits (BinaryField.basis hb) ((mat'.getD i []).getD c.val []) * v c) =
            (∑ c : Fin C,
              fieldOfBits (BinaryField.basis hb) ((st.2.getD src []).getD c.val []) * v c) +
            fieldOfBits (BinaryField.basis hb) ((st.2.getD src []).getD col []) *
              (∑ c : Fin C, fieldOfBits (BinaryField.basis hb) (pivRow.getD c.val []) * v c) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hne := hmat'_ne i hi hip c.val (by omega)
          dsimp only at hne
          rw [hne, add_mul, mul_assoc]
        have hrhs' := hmat'_ne i hi hip C (Nat.lt_succ_self C)
        dsimp only at hrhs'
        rw [hsum', hrhs', hsol src hsrcN, hsol_p]
  · rw [ite_eq_right hlt]

/-- RREF invariant maintained across columns `0 .. k - 1`. -/
private def IsRREF {b : ℕ} (hb : b ≠ 0) (N C k : ℕ) (pivCols : List ℕ)
    (mat : List (List (List Bool))) : Prop :=
  IsMatShape b N C mat ∧
  pivCols.length ≤ N ∧
  pivCols.Pairwise (· < ·) ∧
  (∀ c ∈ pivCols, c < k) ∧
  (∀ i (hi : i < pivCols.length),
    fieldOfBits (BinaryField.basis hb) ((mat.getD i []).getD pivCols[i] []) = 1 ∧
    ∀ r < N, r ≠ i →
      fieldOfBits (BinaryField.basis hb) ((mat.getD r []).getD pivCols[i] []) = 0) ∧
  (∀ r, pivCols.length ≤ r → r < N → ∀ c < k,
    fieldOfBits (BinaryField.basis hb) ((mat.getD r []).getD c []) = 0)

private theorem bfGaussStep_rref {b N C k : ℕ} (hb : b ≠ 0) (hk : k < C)
    {st : List ℕ × List (List (List Bool))} (hinv : IsRREF hb N C k st.1 st.2) :
    IsRREF hb N C (k + 1) (bfGaussStep b (2 ^ b) C (fieldTable b) st k).1
      (bfGaussStep b (2 ^ b) C (fieldTable b) st k).2 := by
  obtain ⟨hshape, hplen, hpw, hlt_k, hpiv, hbelow⟩ := hinv
  set tab := fieldTable b
  have htab : IsMulTable (BinaryField.basis hb) tab := isMulTable_fieldTable hb
  set p := st.1.length
  set r := bfFindPivotRow st.2 p k
  have hshape' := bfGaussStep_shape (q := 2 ^ b) (col := k) htab.1 hshape
  unfold bfGaussStep
  dsimp only
  by_cases hlt : r < st.2.length
  · rw [ite_eq_left hlt]
    have hpr_spec := bfFindPivotRow_spec st.2 p k
    have ⟨hpr, hrl, hnz⟩ : p ≤ r ∧ r < st.2.length ∧
        ((st.2.getD r []).getD k []).any id = true := by
      rcases hpr_spec with ⟨heq, _⟩ | hok
      · omega
      · exact hok
    have hNlen := hshape.1
    have hpN : p < N := by omega
    have hrN : r < N := by omega
    have hval_nz : fieldOfBits (BinaryField.basis hb) ((st.2.getD r []).getD k []) ≠ 0 := by
      have hrow := hshape.2 (st.2.getD r [])
        (by rw [List.getD_eq_getElem _ _ hrl]; exact List.getElem_mem hrl)
      have hwlen : ((st.2.getD r []).getD k []).length = b := by
        rw [List.getD_eq_getElem _ _ (by omega : k < (st.2.getD r []).length)]
        exact hrow.2 _ (List.getElem_mem _)
      exact (any_id_eq_true_iff_fieldOfBits_ne_zero hb hwlen).mp hnz
    set pivRowRaw := st.2.getD r []
    set inv := bfInv b (2 ^ b) tab (pivRowRaw.getD k [])
    have hinv_val : fieldOfBits (BinaryField.basis hb) inv =
        (fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD k []))⁻¹ :=
      fieldOfBits_bfInv hb hval_nz
    set pivRow := (List.range (C + 1)).map fun j =>
      fieldMul tab inv (pivRowRaw.getD j (List.replicate b false))
    have hpiv_entry : ∀ j < C + 1,
        fieldOfBits (BinaryField.basis hb) (pivRow.getD j []) =
          fieldOfBits (BinaryField.basis hb) inv *
            fieldOfBits (BinaryField.basis hb) (pivRowRaw.getD j []) := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by simp [pivRow, hj])]
      simp only [pivRow, List.getElem_map, List.getElem_range]
      rw [fieldOfBits_fieldMul htab, mat_entry_eq hshape hrN hj]
    have hpiv_k : fieldOfBits (BinaryField.basis hb) (pivRow.getD k []) = 1 := by
      rw [hpiv_entry k (by omega), hinv_val, inv_mul_cancel₀ hval_nz]
    have hpiv_lt : ∀ c < k, fieldOfBits (BinaryField.basis hb) (pivRow.getD c []) = 0 := by
      intro c hc
      rw [hpiv_entry c (by omega), hbelow r hpr hrN c hc, mul_zero]
    set mat' := (List.range st.2.length).map fun i =>
      if i == p then pivRow
      else
        let row := if i == r then st.2.getD p [] else st.2.getD i []
        let fac := row.getD k (List.replicate b false)
        (List.range (C + 1)).map fun j =>
          listXor b [row.getD j (List.replicate b false),
            fieldMul tab fac (pivRow.getD j (List.replicate b false))]
    have hmat'_len : mat'.length = N := by simp [mat', hshape.1]
    have hmat'_p : ∀ j < C + 1,
        fieldOfBits (BinaryField.basis hb) ((mat'.getD p []).getD j []) =
          fieldOfBits (BinaryField.basis hb) (pivRow.getD j []) := by
      intro j _
      have hget : mat'.getD p [] = pivRow := by
        rw [List.getD_eq_getElem _ _ (by rw [hmat'_len]; exact hpN)]; simp [mat']
      rw [hget]
    have hmat'_ne : ∀ i < N, i ≠ p → ∀ j < C + 1,
        let src := if i = r then p else i
        fieldOfBits (BinaryField.basis hb) ((mat'.getD i []).getD j []) =
          fieldOfBits (BinaryField.basis hb) ((st.2.getD src []).getD j []) +
            fieldOfBits (BinaryField.basis hb) ((st.2.getD src []).getD k []) *
              fieldOfBits (BinaryField.basis hb) (pivRow.getD j []) := by
      intro i hi hip j hj
      have hsrcN : (if i = r then p else i) < N := by split_ifs <;> omega
      have hget : mat'.getD i [] =
          let row := if i == r then st.2.getD p [] else st.2.getD i []
          let fac := row.getD k (List.replicate b false)
          (List.range (C + 1)).map fun j' =>
            listXor b [row.getD j' (List.replicate b false),
              fieldMul tab fac (pivRow.getD j' (List.replicate b false))] := by
        rw [List.getD_eq_getElem _ _ (by rw [hmat'_len]; exact hi)]
        simp only [mat', List.getElem_map, List.getElem_range, beq_false_of_ne hip,
          Bool.false_eq_true, ↓reduceIte]
      rw [hget, List.getD_eq_getElem _ _ (by simp [hj])]
      simp only [List.getElem_map, List.getElem_range, fieldOfBits_listXor_pair hb,
        fieldOfBits_fieldMul htab]
      have hrow_eq : (if i == r then st.2.getD p [] else st.2.getD i []) =
          st.2.getD (if i = r then p else i) [] := by
        by_cases hir : i = r <;> simp [hir]
      rw [hrow_eq, mat_entry_eq hshape hsrcN hj,
        mat_entry_eq hshape hsrcN (by omega : k < C + 1)]
      have hpiv_fb : pivRow.getD j (List.replicate b false) = pivRow.getD j [] := by
        have hplen' : pivRow.length = C + 1 := by simp [pivRow]
        rw [List.getD_eq_getElem _ _ (hplen' ▸ hj), List.getD_eq_getElem _ _ (hplen' ▸ hj)]
      rw [hpiv_fb]
    have hshape_mat' : IsMatShape b N C mat' := by
      unfold bfGaussStep at hshape'
      dsimp only at hshape'
      rw [ite_eq_left hlt] at hshape'
      exact hshape'
    refine ⟨hshape_mat', by simp; omega, ?_, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun a ha _ hb' => by
        simp only [List.mem_singleton] at hb'; subst hb'; exact hlt_k a ha⟩
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact Nat.lt_succ_of_lt (hlt_k c h1)
      · simp only [List.mem_singleton] at h2; omega
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
      · have hget_i : (st.1 ++ [k])[i] = st.1[i] := List.getElem_append_left hi_lt
        rw [hget_i]
        have hc_lt : st.1[i] < k := hlt_k _ (List.getElem_mem hi_lt)
        have hip : i ≠ p := by omega
        have hir : i ≠ r := by omega
        constructor
        · have hne := hmat'_ne i (by omega) hip st.1[i] (by omega)
          dsimp only at hne
          rw [ite_eq_right hir, hpiv_lt _ hc_lt, mul_zero, add_zero] at hne
          rw [hne]
          exact (hpiv i hi_lt).1
        · intro row hrowN hrow_ne
          by_cases hrowp : row = p
          · subst hrowp
            rw [hmat'_p _ (by omega), hpiv_lt _ hc_lt]
          · have hne := hmat'_ne row hrowN hrowp st.1[i] (by omega)
            dsimp only at hne
            rw [hpiv_lt _ hc_lt, mul_zero, add_zero] at hne
            rw [hne]
            split_ifs with hrr
            · exact (hpiv i hi_lt).2 p hpN (by omega)
            · exact (hpiv i hi_lt).2 row hrowN hrow_ne
      · have hget_p : (st.1 ++ [k])[st.1.length] = k := by simp
        rw [hget_p]
        constructor
        · rw [hmat'_p k (by omega), hpiv_k]
        · intro row hrowN hrowp
          have hne := hmat'_ne row hrowN hrowp k (by omega)
          dsimp only at hne
          rw [hpiv_k, mul_one, bf_add_self] at hne
          exact hne
    · intro row hrow_ge hrowN c hc
      simp only [List.length_append, List.length_singleton] at hrow_ge
      have hrowp : row ≠ p := by omega
      have hsrc_ge : p ≤ (if row = r then p else row) := by split_ifs <;> omega
      have hsrcN : (if row = r then p else row) < N := by split_ifs <;> omega
      have hne := hmat'_ne row hrowN hrowp c (by omega)
      dsimp only at hne
      rw [hne]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc_lt | rfl
      · rw [hpiv_lt c hc_lt, mul_zero, add_zero]
        exact hbelow _ hsrc_ge hsrcN c hc_lt
      · rw [hpiv_k, mul_one, bf_add_self]
  · rw [ite_eq_right hlt]
    have hnone : ∀ row, p ≤ row → row < N → ((st.2.getD row []).getD k []).any id = false := by
      rcases bfFindPivotRow_spec st.2 p k with ⟨_, hall⟩ | ⟨_, hrl, _⟩
      · exact fun row h1 h2 => hall row h1 (hshape.1.symm ▸ h2)
      · omega
    refine ⟨hshape, hplen, hpw, fun c hc => Nat.lt_succ_of_lt (hlt_k c hc), hpiv, ?_⟩
    intro row hrow_ge hrowN c hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc_lt | rfl
    · exact hbelow row hrow_ge hrowN c hc_lt
    · have hrow_lt : row < st.2.length := hshape.1.symm ▸ hrowN
      have hrow_shape := hshape.2 (st.2.getD row [])
        (by rw [List.getD_eq_getElem _ _ hrow_lt]; exact List.getElem_mem _)
      have hwlen : ((st.2.getD row []).getD c []).length = b := by
        rw [List.getD_eq_getElem _ _ (by omega : c < (st.2.getD row []).length)]
        exact hrow_shape.2 _ (List.getElem_mem _)
      by_contra hnz
      have htr := (any_id_eq_true_iff_fieldOfBits_ne_zero hb hwlen).mpr hnz
      rw [hnone row hrow_ge hrowN] at htr
      exact Bool.false_ne_true htr

/-- **Correctness of Gauss–Jordan solver `bfGaussSolve`**: if `mat` is a well-shaped `N × (C + 1)`
augmented matrix over `BinaryField b` for which some solution `v₀ : Fin C → BinaryField b` exists,
then `bfGaussSolve b (2 ^ b) C (fieldTable b) mat` has length `C` and encodes a solution. -/
theorem bfGaussSolve_correct {b N C : ℕ} (hb : b ≠ 0) {mat : List (List (List Bool))}
    (hshape : IsMatShape b N C mat) (hex : ∃ v₀ : Fin C → BinaryField b, IsMatSol hb C mat v₀) :
    let sol := bfGaussSolve b (2 ^ b) C (fieldTable b) mat
    sol.length = C ∧
      IsMatSol hb C mat fun c => fieldOfBits (BinaryField.basis hb) (sol.getD c.val []) := by
  set tab := fieldTable b
  have hfold : ∀ k ≤ C,
      let st := (List.range k).foldl (bfGaussStep b (2 ^ b) C tab) ([], mat)
      IsRREF hb N C k st.1 st.2 ∧
      ∀ v : Fin C → BinaryField b, IsMatSol hb C st.2 v ↔ IsMatSol hb C mat v := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨hshape, Nat.zero_le _, List.Pairwise.nil, fun _ h => by simp at h,
        fun i hi => by simp at hi, fun _ _ _ _ hc => by omega⟩, fun _ => Iff.rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hrref, hiff⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨bfGaussStep_rref hb (by omega) hrref, fun v => ?_⟩
      exact (bfGaussStep_sol_iff hb hrref.1 (by omega) hrref.2.1 v).trans (hiff v)
  obtain ⟨hrref, hiff⟩ := hfold C le_rfl
  obtain ⟨hshapeF, hplenF, hpwF, hltF, hpivF, hbelowF⟩ := hrref
  set res := (List.range C).foldl (bfGaussStep b (2 ^ b) C tab) ([], mat)
  set sol := bfGaussSolve b (2 ^ b) C tab mat
  have hsol_len : sol.length = C := by simp [sol, bfGaussSolve]
  refine ⟨hsol_len, ?_⟩
  rw [← hiff]
  classical
  have hsol_val : ∀ c : Fin C,
      fieldOfBits (BinaryField.basis hb) (sol.getD c.val []) =
        if h : ∃ i, ∃ hi : i < res.1.length, res.1[i]'hi = c.val then
          fieldOfBits (BinaryField.basis hb) ((res.2.getD (Classical.choose h) []).getD C [])
        else 0 := by
    intro c
    have hget : sol.getD c.val [] =
        (List.range res.1.length).foldl (fun acc i =>
          if res.1.getD i C == c.val then
            (res.2.getD i []).getD C (List.replicate b false)
          else acc) (List.replicate b false) := by
      rw [List.getD_eq_getElem _ _ (by rw [hsol_len]; exact c.isLt)]
      simp only [sol, bfGaussSolve, List.getElem_map, List.getElem_range]
      rfl
    rw [hget]
    have huniq : ∀ i j (hi : i < res.1.length) (hj : j < res.1.length),
        res.1[i] = res.1[j] → i = j := by
      intro i j hi hj heq
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact absurd heq (ne_of_lt (List.pairwise_iff_getElem.mp hpwF i j hi hj hij))
      · rfl
      · exact absurd heq.symm (ne_of_lt (List.pairwise_iff_getElem.mp hpwF j i hj hi hji))
    by_cases hex_i : ∃ i, ∃ hi : i < res.1.length, res.1[i]'hi = c.val
    · rw [dite_eq_left hex_i]
      have hspec := Classical.choose_spec hex_i
      have ⟨i0, hi0, hci0⟩ := hex_i
      have hchoose_eq : Classical.choose hex_i = i0 :=
        huniq _ _ hspec.1 hi0 (hspec.2.trans hci0.symm)
      rw [hchoose_eq]
      have hfold_hit : ∀ n ≤ res.1.length,
          let w := (List.range n).foldl (fun acc i =>
            if res.1.getD i C == c.val then
              (res.2.getD i []).getD C (List.replicate b false)
            else acc) (List.replicate b false)
          w = if i0 < n then (res.2.getD i0 []).getD C (List.replicate b false)
              else List.replicate b false := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          have hgetn : res.1.getD n C = res.1[n]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          rw [hgetn]
          by_cases hni : n = i0
          · subst hni
            simp only [hci0, beq_self_eq_true, ↓reduceIte, Nat.lt_succ_self]
          · have hne : res.1[n]'(by omega) ≠ c.val := fun heq =>
              hni (huniq n i0 (by omega) hi0 (heq.trans hci0.symm))
            simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : i0 < n
            · simp only [hlt, ↓reduceIte, Nat.lt_succ_of_lt hlt]
            · have : ¬ i0 < n + 1 := by omega
              simp only [hlt, this, ↓reduceIte]
      have hres := hfold_hit res.1.length le_rfl
      simp only [hi0, ↓reduceIte] at hres
      rw [hres, mat_entry_eq hshapeF (by omega : i0 < N) (Nat.lt_succ_self C)]
    · rw [dite_eq_right hex_i]
      have hfold_zero : ∀ n ≤ res.1.length,
          (List.range n).foldl (fun acc i =>
            if res.1.getD i C == c.val then
              (res.2.getD i []).getD C (List.replicate b false)
            else acc) (List.replicate b false) = List.replicate b false := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
          have hgetn : res.1.getD n C = res.1[n]'(by omega) :=
            List.getD_eq_getElem _ _ (by omega)
          rw [hgetn]
          have hne : res.1[n]'(by omega) ≠ c.val := fun heq => hex_i ⟨n, by omega, heq⟩
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      rw [hfold_zero res.1.length le_rfl, fieldOfBits_replicate_false hb]
  intro r hr
  rw [hshapeF.1] at hr
  by_cases hrp : r < res.1.length
  · set pc : Fin C := ⟨res.1[r]'hrp, hltF _ (List.getElem_mem hrp)⟩
    rw [Finset.sum_eq_single pc]
    · have hpc_one : fieldOfBits (BinaryField.basis hb) ((res.2.getD r []).getD pc.val []) = 1 :=
        (hpivF r hrp).1
      dsimp only
      rw [hpc_one, one_mul, hsol_val pc]
      have hex_pc : ∃ i, ∃ hi : i < res.1.length, res.1[i]'hi = pc.val := ⟨r, hrp, rfl⟩
      rw [dite_eq_left hex_pc]
      have hspec_pc := Classical.choose_spec hex_pc
      have hchoose_r : Classical.choose hex_pc = r := by
        rcases lt_trichotomy (Classical.choose hex_pc) r with hlt | heq | hgt
        · exact absurd hspec_pc.2
            (ne_of_lt (List.pairwise_iff_getElem.mp hpwF _ _ hspec_pc.1 hrp hlt))
        · exact heq
        · exact absurd hspec_pc.2.symm
            (ne_of_lt (List.pairwise_iff_getElem.mp hpwF _ _ hrp hspec_pc.1 hgt))
      rw [hchoose_r]
    · intro c _ hne
      dsimp only
      rw [hsol_val c]
      split_ifs with hex_c
      · have hspec_c := Classical.choose_spec hex_c
        have hchoose_ne : Classical.choose hex_c ≠ r := by
          intro heq
          apply hne
          apply Fin.ext
          have := hspec_c.2
          simp only [heq] at this
          exact this.symm
        have hz := (hpivF (Classical.choose hex_c) hspec_c.1).2 r hr (Ne.symm hchoose_ne)
        rw [hspec_c.2] at hz
        rw [hz, zero_mul]
      · exact mul_zero _
    · intro hnot; exact (hnot (Finset.mem_univ pc)).elim
  · obtain ⟨v₀, hv₀⟩ := hex
    have hv₀' := (hiff v₀).mpr hv₀ r (hshapeF.1.symm ▸ hr)
    have hzero_row : ∀ c : Fin C,
        fieldOfBits (BinaryField.basis hb) ((res.2.getD r []).getD c.val []) = 0 :=
      fun c => hbelowF r (by omega) hr c.val c.isLt
    have hrhs0 : fieldOfBits (BinaryField.basis hb) ((res.2.getD r []).getD C []) = 0 := by
      rw [← hv₀']
      exact Finset.sum_eq_zero fun c _ => by rw [hzero_row c, zero_mul]
    rw [hrhs0]
    exact Finset.sum_eq_zero fun c _ => by rw [hzero_row c, zero_mul]

/-! ### 2. Polynomial-time certificate for `bfGaussSolve` -/

private abbrev GaussPar := ((ℕ × ℕ) × ℕ) × List (List (List Bool))
private abbrev GaussSt := List ℕ × List (List (List Bool))

/-- Input tuple type for `bfGaussSolve`. -/
abbrev GaussIn :=
  ((ℕ × ℕ) × ℕ) × (List (List (List Bool)) × List (List (List Bool)))

private abbrev encGaussPar : GaussPar ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) encUnary) encTable

private abbrev encGaussSt : GaussSt ↪ List Bool :=
  encPair (encList encUnary) encTable

/-- Input encoding for `bfGaussSolve`. -/
abbrev encGaussIn : GaussIn ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encTable encTable)

private def bfFindPivotStep (q : (List (List (List Bool)) × ℕ) × ℕ) (best r : ℕ) : ℕ :=
  if best < q.1.1.length then best
  else if q.1.2 ≤ r && ((q.1.1.getD r []).getD q.2 []).any id then r
  else best

private theorem computableInPolyTime_bfFindPivotRow :
    ComputableInPolyTime
      (fun q : (List (List (List Bool)) × ℕ) × ℕ => bfFindPivotRow q.1.1 q.1.2 q.2)
      (encPair (encPair encTable encUnary) encUnary) encUnary := by
  have hstep : ComputableInPolyTime
      (fun s : (((List (List (List Bool)) × ℕ) × ℕ) × ℕ) × ℕ =>
        bfFindPivotStep s.1.1 s.1.2 s.2)
      (encPair (encPair (encPair (encPair encTable encUnary) encUnary) encUnary) encUnary)
      encUnary := by
    unfold bfFindPivotStep
    let E := encPair (encPair (encPair (encPair encTable encUnary) encUnary) encUnary) encUnary
    have hmat : ComputableInPolyTime
        (fun s : (((List (List (List Bool)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1) E encTable :=
      (fst encTable encUnary).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hp : ComputableInPolyTime
        (fun s : (((List (List (List Bool)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2) E encUnary :=
      (snd encTable encUnary).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hcol : ComputableInPolyTime
        (fun s : (((List (List (List Bool)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2) E encUnary :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hbest : ComputableInPolyTime
        (fun s : (((List (List (List Bool)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) E encUnary :=
      (snd _ _).comp (fst _ _)
    have hr : ComputableInPolyTime
        (fun s : (((List (List (List Bool)) × ℕ) × ℕ) × ℕ) × ℕ => s.2) E encUnary := snd _ _
    have hlen : ComputableInPolyTime
        (fun s : (((List (List (List Bool)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.length) E encUnary :=
      (length_list (encList encBits)).comp hmat
    have hcell : ComputableInPolyTime
        (fun s : (((List (List (List Bool)) × ℕ) × ℕ) × ℕ) × ℕ =>
          ((s.1.1.1.1.getD s.2 []).getD s.1.1.2 []).any id) E encBool := by
      have hword : ComputableInPolyTime
          (fun s : (((List (List (List Bool)) × ℕ) × ℕ) × ℕ) × ℕ =>
            (s.1.1.1.1.getD s.2 []).getD s.1.1.2 []) E encBits :=
        listGetDWithInput (listGetDWithInput hmat hr []) hcol []
      exact anyWithEncoding (encA := encBool) (encL := encBits)
        (test := fun p : Bool × Bool => p.2) (par := fun _ => false)
        (snd encBool encBool) (const false) hword
    refine (ComputableInPolyTime.ite (unary_lt' hbest hlen) hbest
      (ComputableInPolyTime.ite (bool_and' (unary_le' hp hr) hcell) hr hbest)).of_enc_eq fun s =>
      congrArg encUnary ?_
    simp only [decide_eq_true_eq]
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (par := id) (list := fun q : (List (List (List Bool)) × ℕ) × ℕ => List.range q.1.1.length)
    (init := fun q => q.1.1.length) (step := bfFindPivotStep)
    id' (by fun_prop) (by fun_prop) hstep
    (fun q _ best => best ≤ q.1.1.length)
    (fun _ => le_rfl)
    (fun q _ best r hpref hbest => by
      have hr : r < q.1.1.length := List.mem_range.mp (hpref.subset (by simp))
      unfold bfFindPivotStep
      split_ifs <;> omega)
    (size := fun q => q.1.1.length)
    (.of_forall_le 1 1 fun q => by
      have := length_le_length_encList (encList encBits) q.1.1
      simp only [encTable, length_encPair, pow_one, one_mul]; omega)
    (fun q _ best _ hbest => by
      simp only [encUnary_apply, List.length_replicate]; exact hbest)).1
  exact hfold.of_enc_eq fun _ => rfl

private def bfGaussFold (p : GaussIn) : GaussSt :=
  (List.range p.1.2).foldl (bfGaussStep p.1.1.1 p.1.1.2 p.1.2 p.2.1) ([], p.2.2)

private def bfGaussExtractStep (q : GaussIn × ℕ) (acc : List Bool) (i : ℕ) : List Bool :=
  let res := bfGaussFold q.1
  if res.1.getD i q.1.1.2 == q.2 then
    (res.2.getD i []).getD q.1.1.2 (List.replicate q.1.1.1.1 false)
  else acc

private theorem computableInPolyTime_bfGaussStep :
    ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ =>
        bfGaussStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encGaussPar encGaussSt) encUnary) encGaussSt := by
  unfold bfGaussStep
  let E := encPair (encPair encGaussPar encGaussSt) encUnary
  have hpar : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.1) E encGaussPar :=
    (fst encGaussPar encGaussSt).comp (fst _ _)
  have hst : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.2) E encGaussSt :=
    (snd encGaussPar encGaussSt).comp (fst _ _)
  have hcol : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.2) E encUnary :=
    snd _ _
  have hmeta : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.1.1) E
      (encPair (encPair encUnary encUnary) encUnary) :=
    (fst (encPair (encPair encUnary encUnary) encUnary) encTable).comp hpar
  have hbq : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.1.1.1) E
      (encPair encUnary encUnary) :=
    (fst (encPair encUnary encUnary) encUnary).comp hmeta
  have hb : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.1.1.1.1) E encUnary :=
    (fst encUnary encUnary).comp hbq
  have hC : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.1.1.2) E encUnary :=
    (snd (encPair encUnary encUnary) encUnary).comp hmeta
  have htab : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.1.2) E encTable :=
    (snd (encPair (encPair encUnary encUnary) encUnary) encTable).comp hpar
  have hpivs : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.2.1) E
      (encList encUnary) :=
    (fst (encList encUnary) encTable).comp hst
  have hmat : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.2.2) E encTable :=
    (snd (encList encUnary) encTable).comp hst
  have hpivLen : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.2.1.length) E
      encUnary :=
    (length_list encUnary).comp hpivs
  have hmatLen : ComputableInPolyTime (fun q : (GaussPar × GaussSt) × ℕ => q.1.2.2.length) E
      encUnary :=
    (length_list (encList encBits)).comp hmat
  have hzero : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ => List.replicate q.1.1.1.1.1 false) E encBits :=
    (bitsReplicate false).comp hb
  have hrangeSucc : ComputableInPolyTime (fun n : ℕ => List.range (n + 1)) encUnary
      (encList encUnary) := by
    fun_prop
  have hrangeC1 : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ => List.range (q.1.1.1.2 + 1)) E (encList encUnary) :=
    hrangeSucc.comp hC
  have hrangeMat : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ => List.range q.1.2.2.length) E (encList encUnary) :=
    range.comp hmatLen
  have hr : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ => bfFindPivotRow q.1.2.2 q.1.2.1.length q.2) E encUnary :=
    computableInPolyTime_bfFindPivotRow.comp ((hmat.prod hpivLen).prod hcol)
  have hpivRaw : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ =>
        q.1.2.2.getD (bfFindPivotRow q.1.2.2 q.1.2.1.length q.2) []) E (encList encBits) :=
    listGetDWithInput hmat hr []
  have hinv : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ =>
        bfInv q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2
          ((q.1.2.2.getD (bfFindPivotRow q.1.2.2 q.1.2.1.length q.2) []).getD q.2 [])) E encBits :=
    (computableInPolyTime_bfInv.comp
      (hbq.prod (htab.prod (listGetDWithInput hpivRaw hcol [])))).of_enc_eq fun _ => rfl
  have hpivRow : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ =>
        (List.range (q.1.1.1.2 + 1)).map fun j =>
          fieldMul q.1.1.2
            (bfInv q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2
              ((q.1.2.2.getD (bfFindPivotRow q.1.2.2 q.1.2.1.length q.2) []).getD q.2 []))
            ((q.1.2.2.getD (bfFindPivotRow q.1.2.2 q.1.2.1.length q.2) []).getD j
              (List.replicate q.1.1.1.1.1 false))) E (encList encBits) := by
    refine mapWithInput (encA := encUnary) (encB := encBits) hrangeC1 ?_
    have hraw := hpivRaw.comp (fst E encUnary)
    have hj := snd E encUnary
    have hent : ComputableInPolyTime
        (fun s : ((GaussPar × GaussSt) × ℕ) × ℕ =>
          (s.1.1.2.2.getD (bfFindPivotRow s.1.1.2.2 s.1.1.2.1.length s.1.2) []).getD s.2
            (List.replicate s.1.1.1.1.1.1 false)) (encPair E encUnary) encBits := by
      have hget := listGetDWithInput hraw hj []
      have hcond := unary_lt' hj ((length_list encBits).comp hraw)
      refine (ComputableInPolyTime.ite hcond hget (hzero.comp (fst E encUnary))).of_enc_eq fun s =>
        congrArg _ ?_
      simp only [Function.comp_apply]
      by_cases hlt : s.2 < (s.1.1.2.2.getD
          (bfFindPivotRow s.1.1.2.2 s.1.1.2.1.length s.1.2) []).length
      · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_default _ _ (by omega)
    exact computableInPolyTime_fieldMul' (htab.comp (fst E encUnary))
      (hinv.comp (fst E encUnary)) hent
  have hmat' : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ =>
        let pivRow := (List.range (q.1.1.1.2 + 1)).map fun j =>
          fieldMul q.1.1.2
            (bfInv q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2
              ((q.1.2.2.getD (bfFindPivotRow q.1.2.2 q.1.2.1.length q.2) []).getD q.2 []))
            ((q.1.2.2.getD (bfFindPivotRow q.1.2.2 q.1.2.1.length q.2) []).getD j
              (List.replicate q.1.1.1.1.1 false))
        (List.range q.1.2.2.length).map fun i =>
          if i == q.1.2.1.length then pivRow
          else
            let row := if i == bfFindPivotRow q.1.2.2 q.1.2.1.length q.2 then
              q.1.2.2.getD q.1.2.1.length [] else q.1.2.2.getD i []
            let fac := row.getD q.2 (List.replicate q.1.1.1.1.1 false)
            (List.range (q.1.1.1.2 + 1)).map fun j =>
              listXor q.1.1.1.1.1
                [row.getD j (List.replicate q.1.1.1.1.1 false),
                  fieldMul q.1.1.2 fac (pivRow.getD j (List.replicate q.1.1.1.1.1 false))])
      E encTable := by
    refine mapWithInput (encA := encUnary) (encB := encList encBits) hrangeMat ?_
    have hi := snd E encUnary
    have hfst := fst E encUnary
    have hrow : ComputableInPolyTime
        (fun s : ((GaussPar × GaussSt) × ℕ) × ℕ =>
          if s.2 == bfFindPivotRow s.1.1.2.2 s.1.1.2.1.length s.1.2 then
            s.1.1.2.2.getD s.1.1.2.1.length []
          else s.1.1.2.2.getD s.2 []) (encPair E encUnary) (encList encBits) :=
      ComputableInPolyTime.ite (beq hi (hr.comp hfst))
        (listGetDWithInput (hmat.comp hfst) (hpivLen.comp hfst) [])
        (listGetDWithInput (hmat.comp hfst) hi [])
    have hfac : ComputableInPolyTime
        (fun s : ((GaussPar × GaussSt) × ℕ) × ℕ =>
          (if s.2 == bfFindPivotRow s.1.1.2.2 s.1.1.2.1.length s.1.2 then
            s.1.1.2.2.getD s.1.1.2.1.length []
          else s.1.1.2.2.getD s.2 []).getD s.1.2 (List.replicate s.1.1.1.1.1.1 false))
        (encPair E encUnary) encBits := by
      have hcol_s := hcol.comp hfst
      have hget := listGetDWithInput hrow hcol_s []
      have hcond := unary_lt' hcol_s ((length_list encBits).comp hrow)
      refine (ComputableInPolyTime.ite hcond hget (hzero.comp hfst)).of_enc_eq fun s =>
        congrArg _ ?_
      simp only [Function.comp_apply]
      by_cases hlt : s.1.2 < (if s.2 == bfFindPivotRow s.1.1.2.2 s.1.1.2.1.length s.1.2 then
          s.1.1.2.2.getD s.1.1.2.1.length []
        else s.1.1.2.2.getD s.2 []).length
      · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_default _ _ (by omega)
    have hupd : ComputableInPolyTime
        (fun s : ((GaussPar × GaussSt) × ℕ) × ℕ =>
          let pivRow := (List.range (s.1.1.1.1.2 + 1)).map fun j =>
            fieldMul s.1.1.1.2
              (bfInv s.1.1.1.1.1.1 s.1.1.1.1.1.2 s.1.1.1.2
                ((s.1.1.2.2.getD (bfFindPivotRow s.1.1.2.2 s.1.1.2.1.length s.1.2) []).getD
                  s.1.2 []))
              ((s.1.1.2.2.getD (bfFindPivotRow s.1.1.2.2 s.1.1.2.1.length s.1.2) []).getD j
                (List.replicate s.1.1.1.1.1.1 false))
          let row := if s.2 == bfFindPivotRow s.1.1.2.2 s.1.1.2.1.length s.1.2 then
            s.1.1.2.2.getD s.1.1.2.1.length [] else s.1.1.2.2.getD s.2 []
          let fac := row.getD s.1.2 (List.replicate s.1.1.1.1.1.1 false)
          (List.range (s.1.1.1.1.2 + 1)).map fun j =>
            listXor s.1.1.1.1.1.1
              [row.getD j (List.replicate s.1.1.1.1.1.1 false),
                fieldMul s.1.1.1.2 fac (pivRow.getD j (List.replicate s.1.1.1.1.1.1 false))])
        (encPair E encUnary) (encList encBits) := by
      refine mapWithInput (encA := encUnary) (encB := encBits) (hrangeC1.comp hfst) ?_
      have hfst1 := fst (encPair E encUnary) encUnary
      have hfst2 := hfst.comp hfst1
      have hj := snd (encPair E encUnary) encUnary
      have hzero_t := hzero.comp hfst2
      have hrowj : ComputableInPolyTime
          (fun t : (((GaussPar × GaussSt) × ℕ) × ℕ) × ℕ =>
            (if t.1.2 == bfFindPivotRow t.1.1.1.2.2 t.1.1.1.2.1.length t.1.1.2 then
              t.1.1.1.2.2.getD t.1.1.1.2.1.length []
            else t.1.1.1.2.2.getD t.1.2 []).getD t.2 (List.replicate t.1.1.1.1.1.1.1 false))
          (encPair (encPair E encUnary) encUnary) encBits := by
        have hr' := hrow.comp hfst1
        have hget := listGetDWithInput hr' hj []
        have hcond := unary_lt' hj ((length_list encBits).comp hr')
        refine (ComputableInPolyTime.ite hcond hget hzero_t).of_enc_eq fun t => congrArg _ ?_
        simp only [Function.comp_apply]
        by_cases hlt : t.2 <
            (if t.1.2 == bfFindPivotRow t.1.1.1.2.2 t.1.1.1.2.1.length t.1.1.2
            then t.1.1.1.2.2.getD t.1.1.1.2.1.length []
            else t.1.1.1.2.2.getD t.1.2 []).length
        · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact List.getD_eq_default _ _ (by omega)
      have hpivj : ComputableInPolyTime
          (fun t : (((GaussPar × GaussSt) × ℕ) × ℕ) × ℕ =>
            ((List.range (t.1.1.1.1.1.2 + 1)).map fun j =>
              fieldMul t.1.1.1.1.2
                (bfInv t.1.1.1.1.1.1.1 t.1.1.1.1.1.1.2 t.1.1.1.1.2
                  ((t.1.1.1.2.2.getD (bfFindPivotRow t.1.1.1.2.2 t.1.1.1.2.1.length t.1.1.2)
                    []).getD t.1.1.2 []))
                ((t.1.1.1.2.2.getD (bfFindPivotRow t.1.1.1.2.2 t.1.1.1.2.1.length t.1.1.2)
                  []).getD j (List.replicate t.1.1.1.1.1.1.1 false))).getD t.2
              (List.replicate t.1.1.1.1.1.1.1 false))
          (encPair (encPair E encUnary) encUnary) encBits := by
        have hp' := hpivRow.comp hfst2
        have hget := listGetDWithInput hp' hj []
        have hcond := unary_lt' hj ((length_list encBits).comp hp')
        refine (ComputableInPolyTime.ite hcond hget hzero_t).of_enc_eq fun t => congrArg _ ?_
        simp only [Function.comp_apply]
        by_cases hlt : t.2 < ((List.range (t.1.1.1.1.1.2 + 1)).map fun j =>
              fieldMul t.1.1.1.1.2
                (bfInv t.1.1.1.1.1.1.1 t.1.1.1.1.1.1.2 t.1.1.1.1.2
                  ((t.1.1.1.2.2.getD (bfFindPivotRow t.1.1.1.2.2 t.1.1.1.2.1.length t.1.1.2)
                    []).getD t.1.1.2 []))
                ((t.1.1.1.2.2.getD (bfFindPivotRow t.1.1.1.2.2 t.1.1.1.2.1.length t.1.1.2)
                  []).getD j (List.replicate t.1.1.1.1.1.1.1 false))).length
        · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact List.getD_eq_default _ _ (by omega)
      have hmul := computableInPolyTime_fieldMul' (htab.comp hfst2) (hfac.comp hfst1) hpivj
      have hlist := (ComputableInPolyTime.cons encBits).comp
        (hrowj.prod ((ComputableInPolyTime.cons encBits).comp (hmul.prod (const []))))
      exact bitsXorWithInput (hb.comp hfst2) hlist
    exact ComputableInPolyTime.ite (beq hi (hpivLen.comp hfst)) (hpivRow.comp hfst) hupd
  have hcond : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ =>
        decide (bfFindPivotRow q.1.2.2 q.1.2.1.length q.2 < q.1.2.2.length)) E encBool :=
    unary_lt' hr hmatLen
  have hsnoc : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1 ++ [p.2])
      (encPair (encList encUnary) encUnary) (encList encUnary) := by
    fun_prop
  have hbranch : ComputableInPolyTime
      (fun q : (GaussPar × GaussSt) × ℕ =>
        (q.1.2.1 ++ [q.2],
          let pivRow := (List.range (q.1.1.1.2 + 1)).map fun j =>
            fieldMul q.1.1.2
              (bfInv q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2
                ((q.1.2.2.getD (bfFindPivotRow q.1.2.2 q.1.2.1.length q.2) []).getD q.2 []))
              ((q.1.2.2.getD (bfFindPivotRow q.1.2.2 q.1.2.1.length q.2) []).getD j
                (List.replicate q.1.1.1.1.1 false))
          (List.range q.1.2.2.length).map fun i =>
            if i == q.1.2.1.length then pivRow
            else
              let row := if i == bfFindPivotRow q.1.2.2 q.1.2.1.length q.2 then
                q.1.2.2.getD q.1.2.1.length [] else q.1.2.2.getD i []
              let fac := row.getD q.2 (List.replicate q.1.1.1.1.1 false)
              (List.range (q.1.1.1.2 + 1)).map fun j =>
                listXor q.1.1.1.1.1
                  [row.getD j (List.replicate q.1.1.1.1.1 false),
                    fieldMul q.1.1.2 fac (pivRow.getD j (List.replicate q.1.1.1.1.1 false))]))
      E encGaussSt :=
    (hsnoc.comp (hpivs.prod hcol)).prod hmat'
  exact (ComputableInPolyTime.ite hcond hbranch hst).of_enc_eq fun q =>
    congrArg encGaussSt (by simp only [decide_eq_true_eq])

private theorem computableInPolyTime_bfGaussFold :
    ComputableInPolyTime bfGaussFold encGaussIn encGaussSt := by
  have hfold := (foldlWith_spec (encIn := encGaussIn) (encP := encGaussPar) (encA := encUnary)
    (encL := encList encUnary) (encB := encGaussSt)
    (par := fun p : GaussIn => (p.1, p.2.1))
    (list := fun p => List.range p.1.2)
    (init := fun p => ([], p.2.2))
    (step := fun (par : GaussPar) (st : GaussSt) (col : ℕ) =>
      bfGaussStep par.1.1.1 par.1.1.2 par.1.2 par.2 st col)
    (by fun_prop) (by fun_prop) (by fun_prop) computableInPolyTime_bfGaussStep
    (fun p consumed st =>
      st.1.length ≤ consumed.length ∧
      (∀ c ∈ st.1, c < p.1.2) ∧
      st.2.length = p.2.2.length ∧
      ∀ row ∈ st.2, row.length ≤ max (p.1.2 + 1) (encTable p.2.2).length ∧
        ∀ w ∈ row, w.length ≤ max p.1.1.1 (max p.2.1.length (encTable p.2.2).length))
    (fun p => ⟨Nat.zero_le _, fun _ h => by simp at h, rfl, fun row hrow => by
      have h1 : (encList encBits row).length ≤ (encTable p.2.2).length :=
        length_enc_le_encList_of_mem (encList encBits) hrow
      have hrl : row.length ≤ (encTable p.2.2).length :=
        (length_le_length_encList encBits row).trans h1
      refine ⟨hrl.trans (le_max_right _ _), fun w hw => ?_⟩
      have hw1 : w.length ≤ (encList encBits row).length := by
        simpa only [encBits_apply] using length_enc_le_encList_of_mem encBits hw
      exact (hw1.trans h1).trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
    (fun p consumed st col hpref hinv => by
      obtain ⟨h1, h2, h3, h4⟩ := hinv
      have hcol : col < p.1.2 := List.mem_range.mp (hpref.subset (by simp))
      unfold bfGaussStep
      dsimp only
      split_ifs with hlt
      · refine ⟨by simp; omega, fun c hc => ?_, by simp [h3], fun row hrow => ?_⟩
        · rcases List.mem_append.mp hc with h | h
          · exact h2 c h
          · simp only [List.mem_singleton] at h; omega
        · simp only [List.mem_map, List.mem_range] at hrow
          obtain ⟨i, _, rfl⟩ := hrow
          by_cases hip : (i == st.1.length) = true
          · rw [ite_eq_left hip]
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [List.mem_map, List.mem_range] at hw
            obtain ⟨_, _, rfl⟩ := hw
            rw [length_fieldMul]
            exact (le_max_left _ _).trans (le_max_right _ _)
          · rw [ite_eq_right hip]
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [List.mem_map, List.mem_range] at hw
            obtain ⟨_, _, rfl⟩ := hw
            rw [length_listXor]
            exact le_max_left _ _
      · exact ⟨by simp; omega, h2, h3, h4⟩)
    (size := fun p =>
      let W := p.1.1.1 + p.2.1.length + (encTable p.2.2).length
      let R := p.1.2 + 1 + (encTable p.2.2).length
      2 * (p.1.2 * (2 * p.1.2 + 1)) +
        (1 + p.2.2.length * (2 * (R * (2 * W + 1)) + 1)))
    (by
      have hB : PolyBounded (fun p : GaussIn => (encGaussIn p).length) (fun p => p.1.1.1) :=
        .of_forall_le 1 1 fun p => by
          simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one, one_mul]
          omega
      have hC : PolyBounded (fun p : GaussIn => (encGaussIn p).length) (fun p => p.1.2) :=
        .of_forall_le 1 1 fun p => by
          simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one, one_mul]
          omega
      have hT : PolyBounded (fun p : GaussIn => (encGaussIn p).length) (fun p => p.2.1.length) :=
        .of_forall_le 1 1 fun p => by
          have := length_le_length_encList (encList encBits) p.2.1
          simp only [encTable, length_encPair, pow_one, one_mul]; omega
      have hM : PolyBounded (fun p : GaussIn => (encGaussIn p).length)
          (fun p => (encTable p.2.2).length) :=
        .of_forall_le 1 1 fun p => by
          simp only [length_encPair, pow_one, one_mul]; omega
      have hN : PolyBounded (fun p : GaussIn => (encGaussIn p).length) (fun p => p.2.2.length) :=
        .of_forall_le 1 1 fun p => by
          have := length_le_length_encList (encList encBits) p.2.2
          simp only [encTable, length_encPair, pow_one, one_mul]; omega
      have hW := (hB.add hT).add hM
      have hR := (hC.add (.const 1)).add hM
      exact ((PolyBounded.const 2).mul (hC.mul (((PolyBounded.const 2).mul hC).add
        (.const 1)))).add ((PolyBounded.const 1).add (hN.mul (((PolyBounded.const 2).mul
        (hR.mul (((PolyBounded.const 2).mul hW).add (.const 1)))).add (.const 1)))))
    (fun p consumed st hpref hinv => by
      obtain ⟨h1, h2, h3, h4⟩ := hinv
      set W := p.1.1.1 + p.2.1.length + (encTable p.2.2).length
      set R := p.1.2 + 1 + (encTable p.2.2).length
      have hclen : consumed.length ≤ p.1.2 := by
        simpa only [List.length_range] using hpref.length_le
      have hp1 : (encList encUnary st.1).length ≤ p.1.2 * (2 * p.1.2 + 1) := by
        refine (length_encList_le encUnary st.1 (fun c hc => by
          simp only [encUnary_apply, List.length_replicate]
          exact Nat.le_of_lt (h2 c hc))).trans ?_
        exact Nat.mul_le_mul_right _ (h1.trans hclen)
      have hp2 : (encTable st.2).length ≤ p.2.2.length * (2 * (R * (2 * W + 1)) + 1) := by
        refine (length_encList_le (encList encBits) st.2 (b := R * (2 * W + 1))
          (fun row hrow => ?_)).trans ?_
        · obtain ⟨hrlen, hwlen⟩ := h4 row hrow
          refine (length_encList_le encBits row (b := W) (fun w hw => ?_)).trans ?_
          · simp only [encBits_apply]
            have := hwlen w hw
            dsimp only [W]
            omega
          · exact Nat.mul_le_mul_right _ (by dsimp only [R]; omega)
        · rw [h3]
      rw [show encGaussSt st = encPair (encList encUnary) encTable (st.1, st.2) from rfl,
        length_encPair]
      dsimp only
      omega)).1
  exact hfold.of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `bfGaussSolve`. -/
theorem computableInPolyTime_bfGaussSolve :
    ComputableInPolyTime
      (fun p : GaussIn => bfGaussSolve p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      encGaussIn (encList encBits) := by
  have hfold := computableInPolyTime_bfGaussFold
  have hextractStep : ComputableInPolyTime
      (fun s : ((GaussIn × ℕ) × List Bool) × ℕ => bfGaussExtractStep s.1.1 s.1.2 s.2)
      (encPair (encPair (encPair encGaussIn encUnary) encBits) encUnary) encBits := by
    unfold bfGaussExtractStep
    have hres := hfold.comp
      ((fst encGaussIn encUnary).comp
        ((fst (encPair encGaussIn encUnary) encBits).comp
          (fst (encPair (encPair encGaussIn encUnary) encBits) encUnary)))
    have hpiv := (fst (encList encUnary) encTable).comp hres
    have hmat := (snd (encList encUnary) encTable).comp hres
    have hgetPiv : ComputableInPolyTime
        (fun s : ((GaussIn × ℕ) × List Bool) × ℕ => (bfGaussFold s.1.1.1).1.getD s.2 s.1.1.1.1.2)
        (encPair (encPair (encPair encGaussIn encUnary) encBits) encUnary) encUnary := by
      have hC : ComputableInPolyTime
          (fun s : ((GaussIn × ℕ) × List Bool) × ℕ => s.1.1.1.1.2)
          (encPair (encPair (encPair encGaussIn encUnary) encBits) encUnary) encUnary :=
        (snd (encPair encUnary encUnary) encUnary).comp
          ((fst (encPair (encPair encUnary encUnary) encUnary) (encPair encTable encTable)).comp
            ((fst encGaussIn encUnary).comp
              ((fst (encPair encGaussIn encUnary) encBits).comp
                (fst (encPair (encPair encGaussIn encUnary) encBits) encUnary))))
      have hget := listGetDWithInput hpiv (snd _ _) 0
      have hcond := unary_lt' (snd _ _) ((length_list encUnary).comp hpiv)
      refine (ComputableInPolyTime.ite hcond hget hC).of_enc_eq fun s =>
        congrArg _ ?_
      simp only [Function.comp_apply]
      by_cases hlt : s.2 < (bfGaussFold s.1.1.1).1.length
      · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_default _ _ (by omega)
    have hgetRhs : ComputableInPolyTime
        (fun s : ((GaussIn × ℕ) × List Bool) × ℕ =>
          ((bfGaussFold s.1.1.1).2.getD s.2 []).getD s.1.1.1.1.2
            (List.replicate s.1.1.1.1.1.1 false))
        (encPair (encPair (encPair encGaussIn encUnary) encBits) encUnary) encBits := by
      have hmeta : ComputableInPolyTime
          (fun s : ((GaussIn × ℕ) × List Bool) × ℕ => s.1.1.1.1)
          (encPair (encPair (encPair encGaussIn encUnary) encBits) encUnary)
          (encPair (encPair encUnary encUnary) encUnary) :=
        (fst (encPair (encPair encUnary encUnary) encUnary) (encPair encTable encTable)).comp
          ((fst encGaussIn encUnary).comp
            ((fst (encPair encGaussIn encUnary) encBits).comp
              (fst (encPair (encPair encGaussIn encUnary) encBits) encUnary)))
      have hC := (snd (encPair encUnary encUnary) encUnary).comp hmeta
      have hzero := (bitsReplicate false).comp
        ((fst encUnary encUnary).comp ((fst (encPair encUnary encUnary) encUnary).comp hmeta))
      have hrow := listGetDWithInput hmat (snd _ _) []
      have hget := listGetDWithInput hrow hC []
      have hcond := unary_lt' hC ((length_list encBits).comp hrow)
      refine (ComputableInPolyTime.ite hcond hget hzero).of_enc_eq fun s =>
        congrArg _ ?_
      simp only [Function.comp_apply]
      by_cases hlt : s.1.1.1.1.2 < ((bfGaussFold s.1.1.1).2.getD s.2 []).length
      · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_default _ _ (by omega)
    exact ComputableInPolyTime.ite (beq hgetPiv (by fun_prop)) hgetRhs (by fun_prop)
  have hres_len : ComputableInPolyTime
      (fun q : GaussIn × ℕ => List.range (bfGaussFold q.1).1.length)
      (encPair encGaussIn encUnary) (encList encUnary) :=
    range.comp ((length_list encUnary).comp
      ((fst (encList encUnary) encTable).comp (hfold.comp (fst encGaussIn encUnary))))
  have hinner := (foldlWith_spec (encIn := encPair encGaussIn encUnary)
    (encP := encPair encGaussIn encUnary) (encA := encUnary) (encL := encList encUnary)
    (encB := encBits) (par := id)
    (list := fun q : GaussIn × ℕ => List.range (bfGaussFold q.1).1.length)
    (init := fun q => List.replicate q.1.1.1.1 false)
    (step := bfGaussExtractStep)
    id' hres_len (by fun_prop) hextractStep
    (fun q _ acc => acc.length ≤ max q.1.1.1.1 (encGaussSt (bfGaussFold q.1)).length)
    (fun q => by rw [List.length_replicate]; exact le_max_left _ _)
    (fun q _ acc i _ hacc => by
      unfold bfGaussExtractStep
      simp only [id_eq]
      split_ifs
      · set res := bfGaussFold q.1
        by_cases hi : i < res.2.length
        · by_cases hC : q.1.1.2 < (res.2.getD i []).length
          · rw [List.getD_eq_getElem _ _ hC]
            have h1 : ((res.2.getD i [])[q.1.1.2]'hC).length ≤
                (encList encBits (res.2.getD i [])).length := by
              simpa only [encBits_apply] using
                length_enc_le_encList_of_mem encBits (List.getElem_mem hC)
            have h2 : (encList encBits (res.2.getD i [])).length ≤ (encTable res.2).length := by
              rw [List.getD_eq_getElem _ _ hi]
              exact length_enc_le_encList_of_mem (encList encBits) (List.getElem_mem hi)
            have h3 : (encTable res.2).length ≤ (encGaussSt res).length := by
              rw [show encGaussSt res = encPair (encList encUnary) encTable (res.1, res.2) from rfl,
                length_encPair]
              dsimp only
              omega
            exact (h1.trans (h2.trans h3)).trans (le_max_right _ _)
          · rw [List.getD_eq_default _ _ (by omega), List.length_replicate]
            exact le_max_left _ _
        · rw [List.getD_eq_default res.2 [] (by omega), List.getD_nil, List.length_replicate]
          exact le_max_left _ _
      · exact hacc)
    (size := fun q => q.1.1.1.1 + (encGaussSt (bfGaussFold q.1)).length)
    (by
      have h1 : PolyBounded (fun q : GaussIn × ℕ => (encPair encGaussIn encUnary q).length)
          (fun q => q.1.1.1.1) := .of_forall_le 1 1 fun q => by
        simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one, one_mul]
        omega
      have h2 := (hfold.comp (fst encGaussIn encUnary)).polyBounded_length
      exact h1.add h2)
    (fun q _ acc _ hacc => by
      simp only [encBits_apply]
      exact hacc.trans (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)))).1
  have hrange : ComputableInPolyTime (fun p : GaussIn => List.range p.1.2)
      encGaussIn (encList encUnary) :=
    range.comp ((snd (encPair encUnary encUnary) encUnary).comp (fst _ _))
  exact (mapWithInput (encA := encUnary) (encB := encBits) hrange hinner).of_enc_eq
    fun _ => rfl

end CslibFrontier
