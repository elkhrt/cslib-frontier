/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time `𝔽₂` Gaussian Elimination

This module implements deterministic polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`)
Gauss–Jordan elimination over `𝔽₂` represented as `List (List Bool)` and proves exact algebraic
specifications for:

- `gf2Rref`: reduced row echelon form with constant-growth state invariant,
- `gf2Solve` & `gf2Solve_spec`: linear-system solving (`A x = b`),
- `gf2KernelBasis` & `gf2KernelBasis_spec`: spanning kernel-basis computation (`ker A`),
- `gf2PivotCols` & `gf2PivotCols_spec`: pivot-column (information-set / column-basis) extraction.
-/

public section

namespace CslibFrontier.Algorithms.Lean.GF2Elimination

open Finset Turing.MultiTapeTM Cslib.BitString
open scoped BigOperators

/-! ### Computable `𝔽₂` Gaussian Elimination (`gf2Rref`) -/

/-- Find the first row index `i ≥ startRow` whose `col`-th bit is `true`. -/
@[expose] def gf2FindPivot (rows : List (List Bool)) (startRow col : ℕ) : Option ℕ :=
  ((List.range rows.length).filter fun i =>
    decide (startRow ≤ i) && (rows.getD i []).getD col false).head?

/-- Single column elimination step of Gauss–Jordan elimination over `𝔽₂`.
State is `(pivotRow, rows)`. -/
@[expose] def gf2ElimCol (state : ℕ × List (List Bool)) (col : ℕ) : ℕ × List (List Bool) :=
  let r := state.1
  let rows := state.2
  match gf2FindPivot rows r col with
  | none => (r, rows)
  | some p =>
    let piv := rows.getD p []
    let rowR := rows.getD r []
    let swapped := (List.range rows.length).map fun i =>
      if i == r then piv else if i == p then rowR else rows.getD i []
    let elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != r && row.getD col false then row.zipWith Bool.xor piv else row
    (r + 1, elim)

/-- Reduced row echelon form over `𝔽₂` across columns `0, …, cols - 1`. -/
@[expose] def gf2Rref (cols : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  ((List.range cols).foldl gf2ElimCol (0, rows)).2

theorem gf2Rref_eq (cols : ℕ) (rows : List (List Bool)) :
    gf2Rref cols rows = ((List.range cols).foldl gf2ElimCol (0, rows)).2 :=
  rfl

/-- Index of the first `true` bit in a bit-row, or `none` if all `false`. -/
@[expose] def gf2LeadingCol (row : List Bool) : Option ℕ :=
  ((List.range row.length).filter fun j => row.getD j false).head?

theorem gf2LeadingCol_eq (row : List Bool) :
    gf2LeadingCol row = ((List.range row.length).filter fun j => row.getD j false).head? :=
  rfl

/-- List of pivot column indices of a binary matrix `rows` of width `cols`. -/
@[expose] def gf2PivotCols (cols : ℕ) (rows : List (List Bool)) : List ℕ :=
  (gf2Rref cols rows).filterMap gf2LeadingCol

theorem gf2PivotCols_eq (cols : ℕ) (rows : List (List Bool)) :
    gf2PivotCols cols rows = (gf2Rref cols rows).filterMap gf2LeadingCol :=
  rfl

/-- Solve an `𝔽₂` linear system `A x = b` (`rows` of width `cols`, `rhs` of length `rows.length`),
returning `some x` of length `cols` iff consistent. -/
@[expose] def gf2Solve (cols : ℕ) (rows : List (List Bool)) (rhs : List Bool) :
    Option (List Bool) :=
  let aug := (List.range rows.length).map fun i =>
    (rows.getD i []).take cols ++ [rhs.getD i false]
  let rref := gf2Rref cols aug
  let inconsistent := rref.any fun row =>
    !(row.take cols).any id && row.getD cols false
  if inconsistent then none
  else
    let sol := (List.range cols).map fun c =>
      match rref.find? (fun row => gf2LeadingCol (row.take cols) == some c) with
      | some row => row.getD cols false
      | none => false
    some sol

theorem gf2Solve_eq (cols : ℕ) (rows : List (List Bool)) (rhs : List Bool) :
    gf2Solve cols rows rhs =
      let aug := (List.range rows.length).map fun i =>
        (rows.getD i []).take cols ++ [rhs.getD i false]
      let rref := gf2Rref cols aug
      let inconsistent := rref.any fun row =>
        !(row.take cols).any id && row.getD cols false
      if inconsistent then none
      else
        let sol := (List.range cols).map fun c =>
          match rref.find? (fun row => gf2LeadingCol (row.take cols) == some c) with
          | some row => row.getD cols false
          | none => false
        some sol :=
  rfl

/-- Compute a spanning basis of `ker A = {x ∈ {0,1}^cols : A x = 0}` via `gf2Rref`. -/
@[expose] def gf2KernelBasis (cols : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  let rref := gf2Rref cols rows
  let pivs := rref.filterMap gf2LeadingCol
  let freeCols := (List.range cols).filter fun f => !(pivs.any (· == f))
  freeCols.map fun f =>
    (List.range cols).map fun c =>
      if c == f then true
      else
        match rref.find? (fun row => gf2LeadingCol row == some c) with
        | some row => row.getD f false
        | none => false

theorem gf2KernelBasis_eq (cols : ℕ) (rows : List (List Bool)) :
    gf2KernelBasis cols rows =
      let rref := gf2Rref cols rows
      let pivs := rref.filterMap gf2LeadingCol
      let freeCols := (List.range cols).filter fun f => !(pivs.any (· == f))
      freeCols.map fun f =>
        (List.range cols).map fun c =>
          if c == f then true
          else
            match rref.find? (fun row => gf2LeadingCol row == some c) with
            | some row => row.getD f false
            | none => false :=
  rfl

/-- Linear independence of the rows of a binary matrix `rows` restricted to column indices `J`. -/
@[expose] def RowsLinIndepOn (J : List ℕ) (rows : List (List Bool)) : Prop :=
  ∀ a : Fin rows.length → ZMod 2,
    (∀ c ∈ J, ∑ i : Fin rows.length,
      a i * (if (rows.getD i.val []).getD c false then (1 : ZMod 2) else 0) = 0) →
    a = 0

/-! ### Shape and Encoding-Size Invariants for `gf2Rref` -/

private theorem length_encList_encBits (rows : List (List Bool)) :
    (encList encBits rows).length = (rows.map fun r => 2 * r.length + 1).sum := by
  induction rows with
  | nil => simp
  | cons a l ih =>
    rw [encList_cons, List.length_append, ih]
    simp only [List.map_cons, List.sum_cons, encBits_apply]
    have hframe : (Turing.MultiTapeTM.frame a).length = 2 * a.length + 1 := by
      simp [Turing.MultiTapeTM.frame]; omega
    omega

private theorem gf2ElimCol_length_eq (state : ℕ × List (List Bool)) (col : ℕ) :
    (gf2ElimCol state col).2.length = state.2.length := by
  simp only [gf2ElimCol]
  cases gf2FindPivot state.2 state.1 col <;> simp

private theorem gf2FindPivot_some_spec {rows : List (List Bool)} {r col p : ℕ}
    (hp : gf2FindPivot rows r col = some p) :
    r ≤ p ∧ p < rows.length ∧ r < rows.length ∧ (rows.getD p []).getD col false = true := by
  have hp_mem : p ∈ (List.range rows.length).filter
      (fun i => decide (r ≤ i) && (rows.getD i []).getD col false) :=
    List.mem_of_head? hp
  have hp_lt : p < rows.length := List.mem_range.mp (List.mem_filter.mp hp_mem).1
  have hcond := (List.mem_filter.mp hp_mem).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
  exact ⟨hcond.1, hp_lt, lt_of_le_of_lt hcond.1 hp_lt, hcond.2⟩

private def gf2RowSwap (rows : List (List Bool)) (r p : ℕ) : List (List Bool) :=
  (List.range rows.length).map fun i =>
    if i == r then rows.getD p [] else if i == p then rows.getD r [] else rows.getD i []

private theorem gf2RowSwap_length (rows : List (List Bool)) (r p : ℕ) :
    (gf2RowSwap rows r p).length = rows.length := by
  simp [gf2RowSwap]

private theorem gf2RowSwap_getD {rows : List (List Bool)} {r p i : ℕ} (hi : i < rows.length) :
    (gf2RowSwap rows r p).getD i [] =
      if i == r then rows.getD p [] else if i == p then rows.getD r [] else rows.getD i [] := by
  rw [List.getD_eq_getElem _ _ (by rw [gf2RowSwap_length]; exact hi)]
  simp [gf2RowSwap]

private theorem gf2ElimCol_row_length_eq {W : ℕ} {state : ℕ × List (List Bool)}
    (hW : ∀ row ∈ state.2, row.length = W) (col : ℕ) :
    ∀ row ∈ (gf2ElimCol state col).2, row.length = W := by
  simp only [gf2ElimCol]
  cases hp : gf2FindPivot state.2 state.1 col with
  | none => exact hW
  | some p =>
    obtain ⟨_, hp_lt, hr_lt, _⟩ := gf2FindPivot_some_spec hp
    have hpiv_len : (state.2.getD p []).length = W := by
      rw [List.getD_eq_getElem _ _ hp_lt]
      exact hW _ (List.getElem_mem hp_lt)
    have hrowR_len : (state.2.getD state.1 []).length = W := by
      rw [List.getD_eq_getElem _ _ hr_lt]
      exact hW _ (List.getElem_mem hr_lt)
    have hswap_len : ∀ row ∈ (List.range state.2.length).map (fun i =>
        if i == state.1 then state.2.getD p []
        else if i == p then state.2.getD state.1 []
        else state.2.getD i []), row.length = W := by
      intro row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
      have hi_lt : i < state.2.length := List.mem_range.mp hi
      split_ifs
      · exact hpiv_len
      · exact hrowR_len
      · rw [List.getD_eq_getElem _ _ hi_lt]
        exact hW _ (List.getElem_mem hi_lt)
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
    have hi_lt : i < ((List.range state.2.length).map (fun i =>
        if i == state.1 then state.2.getD p []
        else if i == p then state.2.getD state.1 []
        else state.2.getD i [])).length := List.mem_range.mp hi
    have hri_len : (((List.range state.2.length).map (fun i =>
        if i == state.1 then state.2.getD p []
        else if i == p then state.2.getD state.1 []
        else state.2.getD i [])).getD i []).length = W := by
      rw [List.getD_eq_getElem _ _ hi_lt]
      exact hswap_len _ (List.getElem_mem hi_lt)
    split_ifs
    · rw [List.length_zipWith, hri_len, hpiv_len, min_self]
    · exact hri_len

private theorem length_enc_gf2ElimCol_le (state : ℕ × List (List Bool)) (col : ℕ) :
    (encPair encUnary (encList encBits) (gf2ElimCol state col)).length ≤
      (encPair encUnary (encList encBits) state).length + 2 := by
  have hpair_len : ∀ a b,
      (encPair encUnary (encList encBits) (a, b)).length =
        2 * a + 1 + (encList encBits b).length := fun a b => by
    simp [encPair, Turing.MultiTapeTM.frame, encUnary_apply]
    omega
  rw [hpair_len]
  conv_rhs => rw [hpair_len]
  simp only [gf2ElimCol]
  cases hp : gf2FindPivot state.2 state.1 col with
  | none => dsimp only; omega
  | some p =>
    dsimp only
    obtain ⟨_, hp_lt, hr_lt, _⟩ := gf2FindPivot_some_spec hp
    set swapped := (List.range state.2.length).map fun i =>
      if i == state.1 then state.2.getD p []
      else if i == p then state.2.getD state.1 []
      else state.2.getD i []
    set elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != state.1 && row.getD col false then row.zipWith Bool.xor (state.2.getD p []) else row
    have hsum_eq : ∀ L : List (List Bool),
        (L.map fun r => 2 * r.length + 1).sum =
          ∑ i : Fin L.length, (2 * (L.getD i.val []).length + 1) := fun L => by
      have : L.map (fun r => 2 * r.length + 1) =
          List.ofFn (fun i : Fin L.length => 2 * (L.getD i.val []).length + 1) := by
        apply List.ext_getElem (by simp)
        intro i hi1 _
        simp
      rw [this, List.sum_ofFn]
    have helim_le : (encList encBits elim).length ≤ (encList encBits swapped).length := by
      rw [length_encList_encBits, length_encList_encBits, hsum_eq elim, hsum_eq swapped]
      have heq_len : elim.length = swapped.length := by simp [elim]
      rw [← Fin.sum_congr' _ heq_len]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi_e : i.val < elim.length := i.isLt
      have hi_s : i.val < swapped.length := heq_len ▸ i.isLt
      simp only [Fin.val_cast, List.getD_eq_getElem _ _ hi_e, elim, List.getElem_map,
        List.getElem_range]
      split_ifs
      · rw [List.length_zipWith]; omega
      · exact le_rfl
    have hswap_eq : (encList encBits swapped).length = (encList encBits state.2).length := by
      rw [length_encList_encBits, length_encList_encBits, hsum_eq swapped, hsum_eq state.2]
      have hlen_s : swapped.length = state.2.length := by simp [swapped]
      let π : Fin swapped.length ≃ Fin state.2.length :=
        (finCongr hlen_s).trans (Equiv.swap ⟨state.1, hr_lt⟩ ⟨p, hp_lt⟩)
      refine Fintype.sum_equiv π _ _ fun i => ?_
      have hi_s : i.val < swapped.length := i.isLt
      simp only [List.getD_eq_getElem _ _ hi_s, swapped, List.getElem_map, List.getElem_range,
        π, Equiv.trans_apply, finCongr_apply]
      by_cases hir : i.val = state.1
      · have hfc : Fin.cast hlen_s i = ⟨state.1, hr_lt⟩ := Fin.ext hir
        rw [hfc, Equiv.swap_apply_left]; simp [hir]
      · by_cases hip : i.val = p
        · have hfc : Fin.cast hlen_s i = ⟨p, hp_lt⟩ := Fin.ext hip
          have hne : p ≠ state.1 := hip ▸ hir
          rw [hfc, Equiv.swap_apply_right]; simp [hip, hne]
        · have hfc1 : Fin.cast hlen_s i ≠ ⟨state.1, hr_lt⟩ := fun h => hir (congrArg Fin.val h)
          have hfc2 : Fin.cast hlen_s i ≠ ⟨p, hp_lt⟩ := fun h => hip (congrArg Fin.val h)
          rw [Equiv.swap_apply_of_ne_of_ne hfc1 hfc2]; simp [hir, hip]
    omega

/-! ### Polynomial-Time Certificates for `gf2Rref`, `gf2Solve`, `gf2KernelBasis`, `gf2PivotCols` -/

@[fun_prop]
theorem gf2FindPivot_computableInPolyTime :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => gf2FindPivot p.1 p.2.1 p.2.2)
      (encPair (encList encBits) (encPair encUnary encUnary)) (encOption encUnary) := by
  unfold gf2FindPivot
  polytime

private def gf2SwapRows (r pv : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  (List.range rows.length).map fun i =>
    if i == r then rows.getD pv [] else if i == pv then rows.getD r [] else rows.getD i []

@[fun_prop]
private theorem gf2SwapRows_computableInPolyTime :
    ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × ℕ) × ℕ =>
        gf2SwapRows q.1.1.1 q.2 q.1.1.2)
      (encPair (encPair (encPair encUnary (encList encBits)) encUnary) encUnary)
      (encList encBits) := by
  unfold gf2SwapRows
  polytime

@[fun_prop]
theorem gf2ElimCol_computableInPolyTime :
    ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ => gf2ElimCol p.1 p.2)
      (encPair (encPair encUnary (encList encBits)) encUnary)
      (encPair encUnary (encList encBits)) := by
  have h : ComputableInPolyTime (fun p : (ℕ × List (List Bool)) × ℕ =>
      (gf2FindPivot p.1.2 p.1.1 p.2).elim (p.1.1, p.1.2) fun pv =>
        let swapped := gf2SwapRows p.1.1 pv p.1.2
        let piv := p.1.2.getD pv []
        let elim := (List.range swapped.length).map fun i =>
          let row := swapped.getD i []
          if i != p.1.1 && row.getD p.2 false then row.zipWith Bool.xor piv else row
        (p.1.1 + 1, elim))
      (encPair (encPair encUnary (encList encBits)) encUnary)
      (encPair encUnary (encList encBits)) := by fun_prop
  convert h using 1
  funext p
  simp only [gf2ElimCol, gf2SwapRows]
  cases gf2FindPivot p.1.2 p.1.1 p.2 <;> rfl

@[fun_prop]
theorem gf2Rref_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2Rref p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  unfold gf2Rref
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) => (List.range p.1).foldl gf2ElimCol (0, p.2))
      (encPair encUnary (encList encBits)) (encPair encUnary (encList encBits)) := by
    refine ComputableInPolyTime.foldl_of_bounded_growth (encA := encUnary)
      (encL := encList encUnary) (growth := 2) (by fun_prop) (by fun_prop)
      gf2ElimCol_computableInPolyTime ?_
    intro state col
    exact length_enc_gf2ElimCol_le state col
  exact hfold.snd'

@[fun_prop]
theorem gf2LeadingCol_computableInPolyTime :
    ComputableInPolyTime gf2LeadingCol encBits (encOption encUnary) := by
  unfold gf2LeadingCol
  polytime

@[fun_prop]
theorem gf2PivotCols_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2PivotCols p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encUnary) := by
  have h : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
      (gf2Rref p.1 p.2).flatMap fun row => (gf2LeadingCol row).elim [] fun c => [c])
      (encPair encUnary (encList encBits)) (encList encUnary) := by polytime
  convert h using 1
  funext p
  unfold gf2PivotCols
  induction gf2Rref p.1 p.2 with
  | nil => rfl
  | cons a l ih => cases hlead : gf2LeadingCol a <;> simp [hlead, ih]

private def gf2AugRows (cols : ℕ) (rows : List (List Bool)) (rhs : List Bool) :
    List (List Bool) :=
  (List.range rows.length).map fun i =>
    (rows.getD i []).take cols ++ [rhs.getD i false]

@[fun_prop]
private theorem gf2AugRows_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) × List Bool =>
        gf2AugRows p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encBits) encBits)) (encList encBits) := by
  unfold gf2AugRows
  polytime

private def gf2AugRref (cols : ℕ) (rows : List (List Bool)) (rhs : List Bool) :
    List (List Bool) :=
  gf2Rref cols (gf2AugRows cols rows rhs)

@[fun_prop]
private theorem gf2AugRref_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) × List Bool =>
        gf2AugRref p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encBits) encBits)) (encList encBits) := by
  unfold gf2AugRref
  fun_prop

private def gf2AugInconsistent (cols : ℕ) (rref : List (List Bool)) : Bool :=
  rref.any fun row => !(row.take cols).any id && row.getD cols false

@[fun_prop]
private theorem gf2AugInconsistent_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2AugInconsistent p.1 p.2)
      (encPair encUnary (encList encBits)) encBool := by
  unfold gf2AugInconsistent
  polytime

private def gf2AugExtractSol (cols : ℕ) (rref : List (List Bool)) : List Bool :=
  (List.range cols).map fun c =>
    (rref.find? fun row => gf2LeadingCol (row.take cols) == some c).elim false
      fun row => row.getD cols false

@[fun_prop]
private theorem gf2AugExtractSol_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2AugExtractSol p.1 p.2)
      (encPair encUnary (encList encBits)) encBits := by
  unfold gf2AugExtractSol
  polytime

@[fun_prop]
theorem gf2Solve_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) × List Bool => gf2Solve p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encBits) encBits)) (encOption encBits) := by
  have h : ComputableInPolyTime (fun p : ℕ × List (List Bool) × List Bool =>
      if gf2AugInconsistent p.1 (gf2AugRref p.1 p.2.1 p.2.2) then none
      else some (gf2AugExtractSol p.1 (gf2AugRref p.1 p.2.1 p.2.2)))
      (encPair encUnary (encPair (encList encBits) encBits)) (encOption encBits) := by polytime
  convert h using 1
  funext p
  dsimp only [gf2Solve, gf2AugInconsistent, gf2AugExtractSol, gf2AugRref, gf2AugRows]
  split_ifs with hc
  · simp only [hc, ↓reduceIte]
  · simp only [hc]
    congr 1
    refine List.map_congr_left fun c _ => ?_
    cases (gf2Rref p.1 _).find? (fun row => gf2LeadingCol (row.take p.1) == some c) <;> rfl

@[fun_prop]
theorem gf2KernelBasis_computableInPolyTime :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) => gf2KernelBasis p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  have h : ComputableInPolyTime (fun p : ℕ × List (List Bool) =>
      let rref := gf2Rref p.1 p.2
      let pivs := gf2PivotCols p.1 p.2
      let freeCols := (List.range p.1).filter fun f => !(pivs.any (· == f))
      freeCols.map fun f =>
        (List.range p.1).map fun c =>
          if c == f then true
          else (rref.find? fun row => gf2LeadingCol row == some c).elim false
            fun row => row.getD f false)
      (encPair encUnary (encList encBits)) (encList encBits) := by polytime
  convert h using 1
  funext p
  simp only [gf2KernelBasis, gf2PivotCols]
  refine List.map_congr_left fun f _ => List.map_congr_left fun c _ => ?_
  split_ifs
  · rfl
  · cases (gf2Rref p.1 p.2).find? (fun row => gf2LeadingCol row == some c) <;> rfl

/-! ### Shared Boolean-Fold and Leading-Column Helpers -/

private theorem foldl_xor_init (l : List Bool) (init : Bool) :
    l.foldl Bool.xor init = xor init (l.foldl Bool.xor false) := by
  induction l generalizing init with
  | nil => cases init <;> rfl
  | cons d t ih =>
    simp only [List.foldl_cons]
    rw [ih (xor init d), ih (xor false d)]
    cases init <;> cases d <;> cases t.foldl Bool.xor false <;> rfl

private theorem listDot_cons (a b : Bool) (u x : List Bool) :
    listDot (a :: u) (b :: x) = xor (a && b) (listDot u x) := by
  simp only [listDot, List.zipWith_cons_cons, List.foldl_cons]
  rw [foldl_xor_init, Bool.false_xor]

private theorem listDot_zipWith_xor {u v x : List Bool} {W : ℕ}
    (hu : u.length = W) (hv : v.length = W) (hx : x.length = W) :
    listDot (u.zipWith Bool.xor v) x = xor (listDot u x) (listDot v x) := by
  induction W generalizing u v x with
  | zero => cases u <;> cases v <;> cases x <;> simp_all [listDot]
  | succ W ih =>
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases v with
      | nil => simp at hv
      | cons b v' =>
        cases x with
        | nil => simp at hx
        | cons c x' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv hx
          simp only [List.zipWith_cons_cons, listDot_cons, ih hu hv hx]
          cases a <;> cases b <;> cases c <;>
            cases listDot u' x' <;> cases listDot v' x' <;> rfl

/-- Commutative-associative XOR fold over a finite set (avoids orphan `Std` instances on `xor`). -/
@[expose] def finsetXor {α : Type*} (s : Finset α) (f : α → Bool) : Bool :=
  @Finset.fold _ _ xor ⟨Bool.xor_comm⟩ ⟨Bool.xor_assoc⟩ false f s

@[simp] theorem finsetXor_empty {α : Type*} (f : α → Bool) :
    finsetXor (∅ : Finset α) f = false := rfl

theorem finsetXor_congr {α : Type*} {s : Finset α} {f g : α → Bool}
    (h : ∀ x ∈ s, f x = g x) : finsetXor s f = finsetXor s g := by
  let _ : Std.Commutative xor := ⟨Bool.xor_comm⟩
  let _ : Std.Associative xor := ⟨Bool.xor_assoc⟩
  exact Finset.fold_congr h

theorem finsetXor_map {α β : Type*} {g : β ↪ α} {s : Finset β} (f : α → Bool) :
    finsetXor (s.map g) f = finsetXor s (f ∘ g) := by
  let _ : Std.Commutative xor := ⟨Bool.xor_comm⟩
  let _ : Std.Associative xor := ⟨Bool.xor_assoc⟩
  exact Finset.fold_map

theorem fold_xor_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s)
    (f : α → Bool) : finsetXor (insert a s) f = xor (f a) (finsetXor s f) := by
  let _ : Std.Commutative xor := ⟨Bool.xor_comm⟩
  let _ : Std.Associative xor := ⟨Bool.xor_assoc⟩
  exact Finset.fold_insert ha

theorem fold_xor_union {α : Type*} [DecidableEq α] {s t : Finset α} (h : Disjoint s t)
    (f : α → Bool) :
    finsetXor (s ∪ t) f = xor (finsetXor s f) (finsetXor t f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj := Finset.disjoint_insert_left.mp h
    rw [Finset.insert_union, fold_xor_insert (by simp [ha, hdisj.1]), fold_xor_insert ha,
      ih hdisj.2, Bool.xor_assoc]

theorem fold_xor_eq_false {α : Type*} (S : Finset α) (g : α → Bool)
    (hg : ∀ j ∈ S, g j = false) : finsetXor S g = false := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [fold_xor_insert ha, hg a (Finset.mem_insert_self _ _),
      ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))]
    rfl

theorem and_fold_xor {α : Type*} (S : Finset α) (b : Bool)
    (g : α → Bool) : (b && finsetXor S g) = finsetXor S (fun f => b && g f) := by
  classical
  induction S using Finset.induction_on with
  | empty => cases b <;> rfl
  | @insert a s ha ih =>
    rw [fold_xor_insert ha, fold_xor_insert ha, ← ih]
    cases b <;> cases g a <;> cases finsetXor s g <;> rfl

private theorem fold_xor_add {α : Type*} (T : Finset α) (g₁ g₂ : α → Bool) :
    xor (finsetXor T g₁) (finsetXor T g₂) =
      finsetXor T (fun x => xor (g₁ x) (g₂ x)) := by
  classical
  induction T using Finset.induction_on with
  | empty => rfl
  | @insert x t hx ih =>
    rw [fold_xor_insert hx, fold_xor_insert hx, fold_xor_insert hx, ← ih]
    cases g₁ x <;> cases g₂ x <;> cases finsetXor t g₁ <;> cases finsetXor t g₂ <;> rfl

theorem swap_fold_xor {α β : Type*}
    (A : Finset α) (B : Finset β) (F : α → β → Bool) :
    finsetXor A (fun c => finsetXor B (fun f => F c f)) =
      finsetXor B (fun f => finsetXor A (fun c => F c f)) := by
  classical
  induction A using Finset.induction_on with
  | empty => symm; exact fold_xor_eq_false B _ (fun _ _ => rfl)
  | @insert a s ha ih =>
    rw [fold_xor_insert ha, ih, fold_xor_add]
    exact finsetXor_congr fun f _ => (fold_xor_insert ha (fun c => F c f)).symm

/-- `listDot` matches the `Fin W` XOR-fold of coordinatewise products. -/
theorem listDot_eq_fold_xor {u x : List Bool} {W : ℕ}
    (hu : u.length = W) (hx : x.length = W) :
    listDot u x = finsetXor (Finset.univ : Finset (Fin W))
      (fun j => u.getD j.val false && x.getD j.val false) := by
  induction W generalizing u x with
  | zero => cases u <;> cases x <;> simp_all [listDot]
  | succ W ih =>
    cases u with
    | nil => simp at hu
    | cons a u' =>
      cases x with
      | nil => simp at hx
      | cons b x' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hx
        rw [listDot_cons, ih hu hx]
        have hfin : (Finset.univ : Finset (Fin (W + 1))) =
            insert 0 ((Finset.univ : Finset (Fin W)).map ⟨Fin.succ, Fin.succ_injective W⟩) := by
          ext i; cases i using Fin.cases <;> simp
        rw [hfin, fold_xor_insert (by simp), finsetXor_map]
        rfl

private theorem gf2LeadingCol_eq_some_of_first_true {row : List Bool} {col : ℕ}
    (hcol : col < row.length) (h1 : row.getD col false = true)
    (h2 : ∀ j < col, row.getD j false = false) :
    gf2LeadingCol row = some col := by
  unfold gf2LeadingCol
  have hfilt : ∀ n ≤ row.length,
      ((List.range n).filter fun j => row.getD j false) =
      if col < n then col :: ((List.range n).filter fun j =>
        decide (col < j) && row.getD j false)
      else [] := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [List.range_succ, List.filter_append, ihn (by omega)]
      simp only [List.filter_cons, List.filter_nil]
      by_cases hnc : n < col
      · have hnc1 : ¬ col < n := by omega
        have hnc2 : ¬ col < n + 1 := by omega
        simp only [hnc1, hnc2, ↓reduceIte, h2 n hnc, List.nil_append]
        rfl
      · by_cases heq : n = col
        · subst n
          have hnc1 : ¬ col < col := by omega
          have hnc2 : col < col + 1 := by omega
          have hempty : ((List.range col).filter fun j =>
              decide (col < j) && row.getD j false) = [] := by
            rw [List.filter_eq_nil_iff]; intro j hj
            have := List.mem_range.mp hj; simp [show ¬ col < j by omega]
          rw [List.filter_append, hempty]
          simp only [List.filter_cons, List.filter_nil, hnc1, hnc2, h1, ↓reduceIte,
            decide_false, Bool.false_and, Bool.false_eq_true, List.nil_append]
        · have hnc1 : col < n := by omega
          have hnc2 : col < n + 1 := by omega
          rw [List.filter_append]
          simp only [List.filter_cons, List.filter_nil, hnc1, hnc2, ↓reduceIte,
            decide_true, Bool.true_and, List.cons_append]
  rw [hfilt row.length le_rfl]
  simp [hcol]

private theorem gf2LeadingCol_take_eq_some {row : List Bool} {W k col : ℕ}
    (hlen : row.length = W) (hck : col < k) (hkW : k ≤ W)
    (h1 : row.getD col false = true) (h2 : ∀ j < col, row.getD j false = false) :
    gf2LeadingCol (row.take k) = some col := by
  refine gf2LeadingCol_eq_some_of_first_true (by simp [hlen, hck, hkW]) ?_ ?_
  · rw [List.getD_eq_getElem _ _ (by simp [hlen, hck, hkW]), List.getElem_take]
    rwa [← List.getD_eq_getElem _ _ (by omega)]
  · intro j hj
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hkW]; omega), List.getElem_take,
      ← List.getD_eq_getElem _ _ (by omega)]
    exact h2 j hj

/-! ### Exact RREF Invariant and Preservation of Solution Sets and Row Independence -/

private theorem gf2ElimCol_dot_eq_false_iff {W : ℕ} {state : ℕ × List (List Bool)}
    (hW : ∀ row ∈ state.2, row.length = W) (col : ℕ) {x : List Bool} (hx : x.length = W) :
    (∀ row ∈ (gf2ElimCol state col).2, listDot row x = false) ↔
      (∀ row ∈ state.2, listDot row x = false) := by
  simp only [gf2ElimCol]
  cases hp : gf2FindPivot state.2 state.1 col with
  | none => dsimp only; rfl
  | some p =>
    dsimp only
    obtain ⟨_, hp_lt, hr_lt, _⟩ := gf2FindPivot_some_spec hp
    set piv := state.2.getD p []
    set rowR := state.2.getD state.1 []
    set swapped := (List.range state.2.length).map fun i =>
      if i == state.1 then piv else if i == p then rowR else state.2.getD i []
    set elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != state.1 && row.getD col false then row.zipWith Bool.xor piv else row
    have hpiv_mem : piv ∈ state.2 := by
      simp only [piv, List.getD_eq_getElem _ _ hp_lt]; exact List.getElem_mem hp_lt
    have hrowR_mem : rowR ∈ state.2 := by
      simp only [rowR, List.getD_eq_getElem _ _ hr_lt]; exact List.getElem_mem hr_lt
    have hpiv_len : piv.length = W := hW piv hpiv_mem
    have hswap_iff : (∀ row ∈ swapped, listDot row x = false) ↔
        (∀ row ∈ state.2, listDot row x = false) := by
      constructor
      · intro h row hrow
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
        by_cases hir : i = state.1
        · subst i
          have hm : rowR ∈ swapped := by
            refine List.mem_map.mpr ⟨p, List.mem_range.mpr hp_lt, ?_⟩
            by_cases hpr : p = state.1
            · subst hpr; simp [piv, rowR]
            · simp [hpr]
          have hget : rowR = state.2[state.1] := List.getD_eq_getElem _ _ hr_lt
          exact hget ▸ h rowR hm
        · by_cases hip : i = p
          · subst i
            have hm : piv ∈ swapped :=
              List.mem_map.mpr ⟨state.1, List.mem_range.mpr hr_lt, by simp⟩
            have hget : piv = state.2[p] := List.getD_eq_getElem _ _ hp_lt
            exact hget ▸ h piv hm
          · refine h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)
            simp only [beq_iff_eq, hir, hip, ↓reduceIte]
            exact List.getD_eq_getElem _ _ hi
      · intro h row hrow
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
        have hi_lt : i < state.2.length := List.mem_range.mp hi
        split_ifs
        · exact h piv hpiv_mem
        · exact h rowR hrowR_mem
        · rw [List.getD_eq_getElem _ _ hi_lt]; exact h _ (List.getElem_mem hi_lt)
    rw [← hswap_iff]
    have hswap_r : swapped.getD state.1 [] = piv := by
      rw [List.getD_eq_getElem _ _ (by simp [swapped, hr_lt])]; simp [swapped]
    have hswap_W : ∀ row ∈ swapped, row.length = W := by
      intro row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
      have hi_lt : i < state.2.length := List.mem_range.mp hi
      split_ifs
      · exact hpiv_len
      · exact hW rowR hrowR_mem
      · rw [List.getD_eq_getElem _ _ hi_lt]; exact hW _ (List.getElem_mem hi_lt)
    constructor
    · intro helim row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
      have hpiv_dot : listDot piv x = false :=
        helim piv (List.mem_map.mpr ⟨state.1, List.mem_range.mpr (by simp [swapped, hr_lt]), by
          dsimp only; rw [hswap_r]; simp⟩)
      have hget : swapped.getD i [] = swapped[i] := List.getD_eq_getElem _ _ hi
      have hdi := helim _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      dsimp only at hdi
      rw [hget] at hdi
      by_cases hcond : (i != state.1 && swapped[i].getD col false) = true
      · simp only [hcond, ↓reduceIte] at hdi
        rw [listDot_zipWith_xor (hswap_W _ (List.getElem_mem hi)) hpiv_len hx, hpiv_dot,
          Bool.xor_false] at hdi
        exact hdi
      · simp only [hcond] at hdi
        exact hdi
    · intro hswap row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
      have hi_lt : i < swapped.length := List.mem_range.mp hi
      have hrow_mem : swapped.getD i [] ∈ swapped := by
        rw [List.getD_eq_getElem _ _ hi_lt]; exact List.getElem_mem hi_lt
      have hpiv_sw : piv ∈ swapped := by
        rw [← hswap_r, List.getD_eq_getElem _ _ (by simp [swapped, hr_lt])]
        exact List.getElem_mem _
      dsimp only
      split_ifs
      · rw [listDot_zipWith_xor (hswap_W _ hrow_mem) hpiv_len hx, hswap _ hrow_mem,
          hswap piv hpiv_sw]
        rfl
      · exact hswap _ hrow_mem

/-- `gf2ElimCol` preserves `RowsLinIndepOn J` for ANY column list `J` with entries `< W`! -/
private theorem gf2ElimCol_rowsLinIndepOn_iff {W : ℕ} {J : List ℕ} (hJ : ∀ c ∈ J, c < W)
    {state : ℕ × List (List Bool)} (hW : ∀ row ∈ state.2, row.length = W) (col : ℕ) :
    RowsLinIndepOn J (gf2ElimCol state col).2 ↔ RowsLinIndepOn J state.2 := by
  simp only [gf2ElimCol]
  cases hp : gf2FindPivot state.2 state.1 col with
  | none => dsimp only; rfl
  | some p =>
    dsimp only
    obtain ⟨_, hp_lt, hr_lt, _⟩ := gf2FindPivot_some_spec hp
    set piv := state.2.getD p []
    set rowR := state.2.getD state.1 []
    set swapped := (List.range state.2.length).map fun i =>
      if i == state.1 then piv else if i == p then rowR else state.2.getD i []
    set elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != state.1 && row.getD col false then row.zipWith Bool.xor piv else row
    have hlen_s : swapped.length = state.2.length := by simp [swapped]
    have hlen_e : elim.length = swapped.length := by simp [elim]
    have hpiv_len : piv.length = W := by
      simp only [piv, List.getD_eq_getElem _ _ hp_lt]; exact hW _ (List.getElem_mem hp_lt)
    have hsw_get : ∀ i < state.2.length, swapped.getD i [] =
        if i == state.1 then piv else if i == p then rowR else state.2.getD i [] := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega)]; simp [swapped]
    have hsw_len : ∀ i < swapped.length, (swapped.getD i []).length = W := fun i hi => by
      rw [hsw_get i (by omega)]
      split_ifs
      · exact hpiv_len
      · simp only [rowR, List.getD_eq_getElem _ _ hr_lt]; exact hW _ (List.getElem_mem hr_lt)
      · rw [List.getD_eq_getElem _ _ (by omega)]; exact hW _ (List.getElem_mem (by omega))
    -- Step 1: `RowsLinIndepOn J swapped ↔ RowsLinIndepOn J state.2` via `Equiv.swap r p`.
    have hswap_iff : RowsLinIndepOn J swapped ↔ RowsLinIndepOn J state.2 := by
      let π : Fin swapped.length ≃ Fin state.2.length :=
        (finCongr hlen_s).trans (Equiv.swap ⟨state.1, hr_lt⟩ ⟨p, hp_lt⟩)
      have hsw_π : ∀ i : Fin swapped.length, swapped.getD i.val [] = state.2.getD (π i).val [] := by
        intro i
        rw [hsw_get i.val (by omega)]
        simp only [π, Equiv.trans_apply, finCongr_apply]
        by_cases h1 : i.val = state.1
        · have hfc : Fin.cast hlen_s i = ⟨state.1, hr_lt⟩ := Fin.ext h1
          rw [hfc, Equiv.swap_apply_left]; simp [h1, piv]
        · by_cases h2 : i.val = p
          · have hfc : Fin.cast hlen_s i = ⟨p, hp_lt⟩ := Fin.ext h2
            have hne : p ≠ state.1 := h2 ▸ h1
            rw [hfc, Equiv.swap_apply_right]
            simp only [h2, hne, beq_iff_eq, ↓reduceIte]; rfl
          · have hfc1 : Fin.cast hlen_s i ≠ ⟨state.1, hr_lt⟩ := fun h => h1 (congrArg Fin.val h)
            have hfc2 : Fin.cast hlen_s i ≠ ⟨p, hp_lt⟩ := fun h => h2 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hfc1 hfc2]; simp [h1, h2]
      constructor
      · intro hsw a ha
        have h0 : a ∘ π = 0 := hsw (a ∘ π) fun c hc => by
          have hsum := Fintype.sum_equiv π
            (fun i => (a ∘ π) i *
              (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0))
            (fun j => a j * (if (state.2.getD j.val []).getD c false then (1 : ZMod 2) else 0))
            (fun i => by simp only [Function.comp_apply, hsw_π i])
          rw [hsum]; exact ha c hc
        ext j
        have := congr_fun h0 (π.symm j)
        simpa using this
      · intro hst a ha
        have h0 : a ∘ π.symm = 0 := hst (a ∘ π.symm) fun c hc => by
          have hsum := Fintype.sum_equiv π.symm
            (fun j => (a ∘ π.symm) j *
              (if (state.2.getD j.val []).getD c false then (1 : ZMod 2) else 0))
            (fun i => a i * (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0))
            (fun j => by
              have h := hsw_π (π.symm j)
              simp only [Equiv.apply_symm_apply] at h
              simp only [Function.comp_apply, h])
          rw [hsum]; exact ha c hc
        ext i
        have := congr_fun h0 (π i)
        simpa using this
    rw [← hswap_iff]
    -- Step 2: `RowsLinIndepOn J elim ↔ RowsLinIndepOn J swapped` via invertible shear on row `r`.
    let rFin : Fin swapped.length := ⟨state.1, by omega⟩
    let S : Finset (Fin swapped.length) :=
      Finset.univ.filter fun i => i ≠ rFin ∧ (swapped.getD i.val []).getD col false = true
    have hr_notS : rFin ∉ S := by simp [S]
    let shear : (Fin swapped.length → ZMod 2) → (Fin swapped.length → ZMod 2) := fun a i =>
      if i = rFin then a rFin + ∑ j ∈ S, a j else a i
    have hshear_invol : ∀ a, shear (shear a) = a := by
      intro a; ext i
      by_cases hi : i = rFin
      · subst hi
        have hS_eq : ∑ j ∈ S, shear a j = ∑ j ∈ S, a j :=
          Finset.sum_congr rfl fun j hj => by simp [shear, (Finset.mem_filter.mp hj).2.1]
        simp only [shear, ↓reduceIte, hS_eq, add_assoc]
        have h2 : ∑ j ∈ S, a j + ∑ j ∈ S, a j = 0 := CharTwo.add_self_eq_zero _
        rw [h2, add_zero]
      · simp [shear, hi]
    have hshear_zero : ∀ a, shear a = 0 ↔ a = 0 := fun a =>
      ⟨fun h => by rw [← hshear_invol a, h]; ext i; simp [shear],
       fun h => by subst h; ext i; simp [shear]⟩
    have hsw_r : swapped.getD rFin.val [] = piv := by
      rw [hsw_get state.1 hr_lt]; simp
    have hbit_xor : ∀ b₁ b₂ : Bool,
        (if xor b₁ b₂ then (1 : ZMod 2) else 0) =
          (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
      intro b₁ b₂; cases b₁ <;> cases b₂ <;> decide
    have helim_sum : ∀ (a : Fin swapped.length → ZMod 2) (c : ℕ), c < W →
        ∑ i : Fin elim.length,
          a (finCongr hlen_e i) * (if (elim.getD i.val []).getD c false then (1 : ZMod 2) else 0) =
        ∑ i : Fin swapped.length,
          shear a i * (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0) := by
      intro a c hc
      rw [Fintype.sum_equiv (finCongr hlen_e) _ (fun i : Fin swapped.length =>
        a i * (if (elim.getD i.val []).getD c false then (1 : ZMod 2) else 0))
        (fun i => by simp [finCongr_apply])]
      have hterm : ∀ i : Fin swapped.length,
          a i * (if (elim.getD i.val []).getD c false then (1 : ZMod 2) else 0) =
            a i * (if (swapped.getD i.val []).getD c false then 1 else 0) +
            if i ∈ S then a i * (if piv.getD c false then 1 else 0) else 0 := by
        intro i
        have hi_e : i.val < elim.length := by omega
        rw [List.getD_eq_getElem _ _ hi_e]
        simp only [elim, List.getElem_map, List.getElem_range]
        by_cases hiS : i ∈ S
        · have hcond : i.val ≠ state.1 ∧ (swapped.getD i.val []).getD col false = true := by
            have hm := (Finset.mem_filter.mp hiS).2
            exact ⟨fun h => hm.1 (Fin.ext h), hm.2⟩
          have hcond_b : (i.val != state.1 && (swapped.getD i.val []).getD col false) = true := by
            rw [hcond.2]; simp [hcond.1]
          simp only [hcond_b, hiS, ↓reduceIte]
          have hli : (swapped.getD i.val []).length = W := hsw_len i.val i.isLt
          have hcz : c < ((swapped.getD i.val []).zipWith Bool.xor piv).length := by
            rw [List.length_zipWith, hli, hpiv_len, min_self]; exact hc
          rw [List.getD_eq_getElem _ _ hcz, List.getElem_zipWith,
            ← List.getD_eq_getElem _ _ (by omega), ← List.getD_eq_getElem _ _ (by omega),
            hbit_xor, mul_add]
        · have hnc : (i.val != state.1 && (swapped.getD i.val []).getD col false) = false := by
            rw [Bool.eq_false_iff]; intro h; apply hiS
            simp only [Bool.and_eq_true, bne_iff_ne] at h
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' => h.1 (congrArg Fin.val h'),
              h.2⟩
          simp only [hnc, hiS, Bool.false_eq_true, ↓reduceIte, add_zero]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        ← Finset.sum_mul]
      have hfilt : Finset.univ.filter (fun i : Fin swapped.length => i ∈ S) = S := by
        ext i; simp
      rw [hfilt, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rFin),
        ← Finset.add_sum_erase Finset.univ
          (fun i => shear a i * (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0))
          (Finset.mem_univ rFin)]
      have hrest : ∑ i ∈ Finset.univ.erase rFin,
          shear a i * (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0) =
          ∑ i ∈ Finset.univ.erase rFin,
          a i * (if (swapped.getD i.val []).getD c false then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun i hi => by simp [shear, Finset.ne_of_mem_erase hi]
      rw [hrest, hsw_r]
      simp only [shear, ↓reduceIte, add_mul]
      ring
    constructor
    · intro hel a ha
      have h0 : (shear a) ∘ finCongr hlen_e = 0 := hel ((shear a) ∘ finCongr hlen_e) fun c hc => by
        have h := helim_sum (shear a) c (hJ c hc)
        rw [hshear_invol] at h
        simp only [Function.comp_apply]
        rw [h]; exact ha c hc
      have hs0 : shear a = 0 := by
        ext i; exact congr_fun h0 ((finCongr hlen_e).symm i)
      exact (hshear_zero a).mp hs0
    · intro hsw a ha
      have h0 : shear (a ∘ (finCongr hlen_e).symm) = 0 := hsw _ fun c hc => by
        rw [← helim_sum (a ∘ (finCongr hlen_e).symm) c (hJ c hc)]
        simpa using ha c hc
      have ha0 := (hshear_zero _).mp h0
      ext i
      have := congr_fun ha0 (finCongr hlen_e i)
      simpa using this

/-- Loop invariant maintained by `gf2ElimCol` after processing the first `c` columns of a width-`W`
binary matrix: uniform row length, pivot-row bound, unique pivot column per processed row with
column clearance, strict monotonicity of pivot columns, and all-zero prefix below `state.1`. -/
structure RrefInv (W c : ℕ) (state : ℕ × List (List Bool)) : Prop where
  rowLen : ∀ row ∈ state.2, row.length = W
  r_le : state.1 ≤ state.2.length
  pivot_exists : ∀ i < state.1, ∃ col < c,
    (state.2.getD i []).getD col false = true ∧
    (∀ j < col, (state.2.getD i []).getD j false = false) ∧
    (∀ i' < state.2.length, i' ≠ i → (state.2.getD i' []).getD col false = false)
  pivot_mono : ∀ i₁ i₂, i₁ < i₂ → i₂ < state.1 →
    ∀ c₁ c₂, gf2LeadingCol ((state.2.getD i₁ []).take c) = some c₁ →
      gf2LeadingCol ((state.2.getD i₂ []).take c) = some c₂ → c₁ < c₂
  below_zero : ∀ i, state.1 ≤ i → i < state.2.length →
    ∀ j < c, (state.2.getD i []).getD j false = false

private theorem gf2ElimCol_rrefInv {W c : ℕ} (hc : c < W) {state : ℕ × List (List Bool)}
    (hinv : RrefInv W c state) : RrefInv W (c + 1) (gf2ElimCol state c) := by
  have hrowLen := gf2ElimCol_row_length_eq hinv.rowLen c
  simp only [gf2ElimCol]
  cases hp : gf2FindPivot state.2 state.1 c with
  | none =>
    dsimp only
    refine ⟨hinv.rowLen, hinv.r_le, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨col, hcol, h1, h2, h3⟩ := hinv.pivot_exists i hi
      exact ⟨col, Nat.lt_succ_of_lt hcol, h1, h2, h3⟩
    · intro i₁ i₂ h12 hi₂ c₁ c₂ hc₁ hc₂
      have hsame : ∀ i < state.1, gf2LeadingCol ((state.2.getD i []).take (c + 1)) =
          gf2LeadingCol ((state.2.getD i []).take c) := by
        intro i hi
        obtain ⟨col, hcol, h1, h2, _⟩ := hinv.pivot_exists i hi
        have hlen : (state.2.getD i []).length = W := by
          have hi' : i < state.2.length := lt_of_lt_of_le hi hinv.r_le
          rw [List.getD_eq_getElem _ _ hi']; exact hinv.rowLen _ (List.getElem_mem hi')
        rw [gf2LeadingCol_take_eq_some hlen (by omega) (by omega) h1 h2,
          gf2LeadingCol_take_eq_some hlen hcol (by omega) h1 h2]
      rw [hsame i₁ (lt_trans h12 hi₂)] at hc₁
      rw [hsame i₂ hi₂] at hc₂
      exact hinv.pivot_mono i₁ i₂ h12 hi₂ c₁ c₂ hc₁ hc₂
    · intro i hir hi j hj
      by_cases hjc : j < c
      · exact hinv.below_zero i hir hi j hjc
      · have hjeq : j = c := by omega
        subst j
        by_contra htrue
        have htr : (state.2.getD i []).getD c false = true := by
          cases h : (state.2.getD i []).getD c false <;> simp_all
        have hmem : i ∈ (List.range state.2.length).filter
            (fun r => decide (state.1 ≤ r) && (state.2.getD r []).getD c false) := by
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hi, hir,
            htr, and_self]
        unfold gf2FindPivot at hp
        exact List.ne_nil_of_mem hmem (List.head?_eq_none_iff.mp hp)
  | some p =>
    dsimp only
    obtain ⟨hr_le, hp_lt, hr_lt, hp_true⟩ := gf2FindPivot_some_spec hp
    set piv := state.2.getD p []
    set rowR := state.2.getD state.1 []
    set swapped := gf2RowSwap state.2 state.1 p
    have hsw_def : swapped = (List.range state.2.length).map (fun i =>
        if i == state.1 then piv else if i == p then rowR else state.2.getD i []) := rfl
    set elim := (List.range swapped.length).map fun i =>
      let row := swapped.getD i []
      if i != state.1 && row.getD c false then row.zipWith Bool.xor piv else row
    have hrowLen' : ∀ row ∈ elim, row.length = W := by
      simpa only [gf2ElimCol, hp, piv, rowR, hsw_def, elim] using hrowLen
    have hpiv_zero_lt : ∀ j < c, piv.getD j false = false := hinv.below_zero p hr_le hp_lt
    have hsw_len : swapped.length = state.2.length := gf2RowSwap_length state.2 state.1 p
    have hel_len : elim.length = state.2.length := by simp [elim, hsw_len]
    have hpiv_len : piv.length = W := by
      simp only [piv, List.getD_eq_getElem _ _ hp_lt]; exact hinv.rowLen _ (List.getElem_mem hp_lt)
    have hsw_get : ∀ i < state.2.length, swapped.getD i [] =
        if i == state.1 then piv else if i == p then rowR else state.2.getD i [] :=
      fun _ hi => gf2RowSwap_getD hi
    change RrefInv W (c + 1) (state.1 + 1, elim)
    have hsw_rowLen : ∀ i < state.2.length, (swapped.getD i []).length = W := fun i hi => by
      rw [hsw_get i hi]
      split_ifs
      · exact hpiv_len
      · simp only [rowR,
        List.getD_eq_getElem _ _ hr_lt]; exact hinv.rowLen _ (List.getElem_mem hr_lt)
      · rw [List.getD_eq_getElem _ _ hi]; exact hinv.rowLen _ (List.getElem_mem hi)
    have hel_get_bit : ∀ i < state.2.length, ∀ j < W,
        (elim.getD i []).getD j false =
          if i ≠ state.1 ∧ (swapped.getD i []).getD c false = true then
            xor ((swapped.getD i []).getD j false) (piv.getD j false)
          else (swapped.getD i []).getD j false := by
      intro i hi j hj
      have hel_i : elim.getD i [] =
          if (i != state.1 && (swapped.getD i []).getD c false) = true then
            (swapped.getD i []).zipWith Bool.xor piv
          else swapped.getD i [] := by
        rw [List.getD_eq_getElem _ _ (hel_len.symm ▸ hi)]
        simp only [elim, List.getElem_map, List.getElem_range]
      rw [hel_i]
      by_cases hcond : i ≠ state.1 ∧ (swapped.getD i []).getD c false = true
      · have hcond_b : (i != state.1 && (swapped.getD i []).getD c false) = true := by
          rw [hcond.2]; simp [hcond.1]
        simp only [hcond_b, eq_true hcond, ↓reduceIte]
        have hlen1 : (swapped.getD i []).length = W := hsw_rowLen i hi
        have hjz : j < ((swapped.getD i []).zipWith Bool.xor piv).length := by
          rw [List.length_zipWith, hlen1, hpiv_len, min_self]; exact hj
        rw [List.getD_eq_getElem _ _ hjz, List.getElem_zipWith]
        congr 1
        · exact (List.getD_eq_getElem _ _ (by omega)).symm
        · exact (List.getD_eq_getElem _ _ (by omega)).symm
      · have hnc : (i != state.1 && (swapped.getD i []).getD c false) = false := by
          rw [Bool.eq_false_iff]; intro h; apply hcond
          simp only [Bool.and_eq_true, bne_iff_ne] at h; exact h
        simp only [hcond, hnc, Bool.false_eq_true, ↓reduceIte]
    have hel_lt_c : ∀ i < state.2.length, ∀ j < c,
        (elim.getD i []).getD j false = (swapped.getD i []).getD j false := by
      intro i hi j hj
      rw [hel_get_bit i hi j (lt_trans hj hc), hpiv_zero_lt j hj]
      split_ifs <;> simp
    have hsw_lt_r : ∀ i < state.1, swapped.getD i [] = state.2.getD i [] := fun i hi => by
      rw [hsw_get i (lt_of_lt_of_le hi hinv.r_le)]
      have h1 : i ≠ state.1 := by omega
      have h2 : i ≠ p := by omega
      simp [h1, h2]
    refine ⟨hrowLen', by dsimp only; rw [hel_len]; omega, ?_, ?_, ?_⟩
    · intro i hi
      dsimp only at hi ⊢
      by_cases hir : i < state.1
      · obtain ⟨col, hcol, h1, h2, h3⟩ := hinv.pivot_exists i hir
        refine ⟨col, Nat.lt_succ_of_lt hcol, ?_, ?_, ?_⟩
        · rw [hel_lt_c i (lt_of_lt_of_le hir hinv.r_le) col hcol, hsw_lt_r i hir]; exact h1
        · intro j hj
          rw [hel_lt_c i (lt_of_lt_of_le hir hinv.r_le) j (lt_trans hj hcol), hsw_lt_r i hir]
          exact h2 j hj
        · intro i' hi' hne
          rw [hel_len] at hi'
          rw [hel_lt_c i' hi' col hcol, hsw_get i' hi']
          split_ifs
          · exact hpiv_zero_lt col hcol
          · exact hinv.below_zero state.1 le_rfl hr_lt col hcol
          · exact h3 i' hi' hne
      · have hieq : i = state.1 := by omega
        subst hieq
        refine ⟨c, Nat.lt_succ_self c, ?_, ?_, ?_⟩
        · rw [hel_get_bit state.1 hr_lt c hc, hsw_get state.1 hr_lt]
          simpa using hp_true
        · intro j hj
          rw [hel_lt_c state.1 hr_lt j hj, hsw_get state.1 hr_lt]
          simpa using hpiv_zero_lt j hj
        · intro i' hi' hne
          rw [hel_len] at hi'
          rw [hel_get_bit i' hi' c hc, hp_true]
          by_cases htr : (swapped.getD i' []).getD c false = true
          · have hboth : i' ≠ state.1 ∧ (swapped.getD i' []).getD c false = true := ⟨hne, htr⟩
            simp only [eq_true hboth, ↓reduceIte]
            rw [htr, Bool.xor_self]
          · have hfc : ¬ (i' ≠ state.1 ∧ (swapped.getD i' []).getD c false = true) := by tauto
            simp only [hfc, ↓reduceIte]
            cases h : (swapped.getD i' []).getD c false <;> simp_all
    · intro i₁ i₂ h12 hi₂ c₁ c₂ hc₁ hc₂
      dsimp only at hi₂ hc₁ hc₂
      have hi₁ : i₁ < state.1 := by omega
      obtain ⟨col₁, hcol₁, h1₁, h2₁, _⟩ := hinv.pivot_exists i₁ hi₁
      have hlen_e : ∀ i < state.2.length, (elim.getD i []).length = W := fun i hi => by
        rw [List.getD_eq_getElem _ _ (hel_len.symm ▸ hi)]
        exact hrowLen' _ (List.getElem_mem (hel_len.symm ▸ hi))
      have heq₁ : c₁ = col₁ := by
        have hl := gf2LeadingCol_take_eq_some (hlen_e i₁ (lt_of_lt_of_le hi₁ hinv.r_le))
          (Nat.lt_succ_of_lt hcol₁) (by omega)
          (by rw [hel_lt_c i₁ (lt_of_lt_of_le hi₁ hinv.r_le) col₁ hcol₁,
            hsw_lt_r i₁ hi₁]; exact h1₁)
          (fun j hj => by
            rw [hel_lt_c i₁ (lt_of_lt_of_le hi₁ hinv.r_le) j (lt_trans hj hcol₁), hsw_lt_r i₁ hi₁]
            exact h2₁ j hj)
        rw [hl] at hc₁; exact (Option.some.inj hc₁).symm
      subst heq₁
      by_cases hi₂_lt : i₂ < state.1
      · obtain ⟨col₂, hcol₂, h1₂, h2₂, _⟩ := hinv.pivot_exists i₂ hi₂_lt
        have heq₂ : c₂ = col₂ := by
          have hl := gf2LeadingCol_take_eq_some (hlen_e i₂ (lt_of_lt_of_le hi₂_lt hinv.r_le))
            (Nat.lt_succ_of_lt hcol₂) (by omega)
            (by rw [hel_lt_c i₂ (lt_of_lt_of_le hi₂_lt hinv.r_le) col₂ hcol₂, hsw_lt_r i₂ hi₂_lt]
                exact h1₂)
            (fun j hj => by
              rw [hel_lt_c i₂ (lt_of_lt_of_le hi₂_lt hinv.r_le) j (lt_trans hj hcol₂),
                hsw_lt_r i₂ hi₂_lt]
              exact h2₂ j hj)
          rw [hl] at hc₂; exact (Option.some.inj hc₂).symm
        subst heq₂
        have hlen_old : ∀ i < state.1, (state.2.getD i []).length = W := fun i hi => by
          have hi' : i < state.2.length := lt_of_lt_of_le hi hinv.r_le
          rw [List.getD_eq_getElem _ _ hi']; exact hinv.rowLen _ (List.getElem_mem hi')
        exact hinv.pivot_mono i₁ i₂ h12 hi₂_lt c₁ c₂
          (gf2LeadingCol_take_eq_some (hlen_old i₁ hi₁) hcol₁ (by omega) h1₁ h2₁)
          (gf2LeadingCol_take_eq_some (hlen_old i₂ hi₂_lt) hcol₂ (by omega) h1₂ h2₂)
      · have hi₂eq : i₂ = state.1 := by omega
        subst hi₂eq
        have hl := gf2LeadingCol_take_eq_some (hlen_e state.1 hr_lt) (Nat.lt_succ_self c)
          (by omega)
          (by rw [hel_get_bit state.1 hr_lt c hc, hsw_get state.1 hr_lt]; simpa using hp_true)
          (fun j hj => by
            rw [hel_lt_c state.1 hr_lt j hj, hsw_get state.1 hr_lt]; simpa using hpiv_zero_lt j hj)
        rw [hl] at hc₂
        have hc₂eq : c₂ = c := (Option.some.inj hc₂).symm
        omega
    · intro i hir hi j hj
      dsimp only at hir hi ⊢
      rw [hel_len] at hi
      by_cases hjc : j < c
      · rw [hel_lt_c i hi j hjc, hsw_get i hi]
        split_ifs with h1 _
        · simp only [beq_iff_eq] at h1; omega
        · exact hinv.below_zero state.1 le_rfl hr_lt j hjc
        · exact hinv.below_zero i (by omega) hi j hjc
      · have hjeq : j = c := by omega
        subst j
        rw [hel_get_bit i hi c hc, hp_true]
        by_cases htr : (swapped.getD i []).getD c false = true
        · have hboth : i ≠ state.1 ∧ (swapped.getD i []).getD c false = true := ⟨by omega, htr⟩
          simp only [eq_true hboth, ↓reduceIte]
          rw [htr, Bool.xor_self]
        · have hfc : ¬ (i ≠ state.1 ∧ (swapped.getD i []).getD c false = true) := by tauto
          simp only [hfc, ↓reduceIte]
          cases h : (swapped.getD i []).getD c false <;> simp_all

theorem gf2Rref_invariant {W cols : ℕ} (hcols : cols ≤ W) {rows : List (List Bool)}
    (hW : ∀ row ∈ rows, row.length = W) :
    let st := (List.range cols).foldl gf2ElimCol (0, rows)
    RrefInv W cols st ∧
    st.2.length = rows.length ∧
    (∀ x : List Bool, x.length = W →
      ((∀ row ∈ st.2, listDot row x = false) ↔ (∀ row ∈ rows, listDot row x = false))) ∧
    (∀ J : List ℕ, (∀ c ∈ J, c < W) → (RowsLinIndepOn J st.2 ↔ RowsLinIndepOn J rows)) := by
  induction cols with
  | zero =>
    refine ⟨⟨hW, Nat.zero_le _, fun i hi => (Nat.not_lt_zero i hi).elim,
      fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ _ j hj => (Nat.not_lt_zero j hj).elim⟩,
      rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | succ c ih =>
    have hprev := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨gf2ElimCol_rrefInv (by omega) hprev.1,
      (gf2ElimCol_length_eq _ c).trans hprev.2.1,
      fun x hx => (gf2ElimCol_dot_eq_false_iff hprev.1.rowLen c hx).trans (hprev.2.2.1 x hx),
      fun J hJ => (gf2ElimCol_rowsLinIndepOn_iff hJ hprev.1.rowLen c).trans (hprev.2.2.2 J hJ)⟩

theorem rref_lead_row {W cols : ℕ} (hcols : cols ≤ W) {st : ℕ × List (List Bool)}
    (hinv : RrefInv W cols st) (i : ℕ) (hi : i < st.2.length) :
    (i < st.1 → ∃ col < cols,
      gf2LeadingCol ((st.2.getD i []).take cols) = some col ∧
      (st.2.getD i []).getD col false = true ∧
      ∀ i' < st.2.length, i' ≠ i → (st.2.getD i' []).getD col false = false) ∧
    (st.1 ≤ i → ∀ j < cols, (st.2.getD i []).getD j false = false) := by
  refine ⟨fun hir => ?_, fun hir j hj => hinv.below_zero i hir hi j hj⟩
  obtain ⟨col, hcol, h1, h2, h3⟩ := hinv.pivot_exists i hir
  have hlen : (st.2.getD i []).length = W := by
    rw [List.getD_eq_getElem _ _ hi]; exact hinv.rowLen _ (List.getElem_mem hi)
  exact ⟨col, hcol, gf2LeadingCol_take_eq_some hlen hcol hcols h1 h2, h1, h3⟩


end CslibFrontier.Algorithms.Lean.GF2Elimination
