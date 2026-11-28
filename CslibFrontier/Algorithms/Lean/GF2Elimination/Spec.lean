/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.GF2Elimination.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Algebraic Specifications for Polynomial-Time `𝔽₂` Gaussian Elimination

This module proves exact specifications for `gf2Solve`, `gf2KernelBasis`, and `gf2PivotCols`
from `CslibFrontier.Algorithms.Lean.GF2Elimination.Basic`.
-/

public section

namespace CslibFrontier.Algorithms.Lean.GF2Elimination

open Finset Cslib.BitString
open scoped BigOperators

/-! ### Exact Specifications: `gf2Solve_spec`, `gf2KernelBasis_spec`, `gf2PivotCols_spec` -/

/-- **Exact correctness of `gf2Solve`**: on any rectangular binary matrix `rows` (width `cols`)
and right-hand side `rhs`, `gf2Solve cols rows rhs` returns `some x` (`x.length = cols`)
satisfying `∀ i < rows.length, listDot (rows.getD i []) x = rhs.getD i false` iff consistent. -/
theorem gf2Solve_spec {cols : ℕ} {rows : List (List Bool)} {rhs : List Bool}
    (hW : ∀ row ∈ rows, row.length = cols) :
    (∀ x, gf2Solve cols rows rhs = some x →
      x.length = cols ∧ ∀ i < rows.length, listDot (rows.getD i []) x = rhs.getD i false) ∧
    (gf2Solve cols rows rhs = none →
      ∀ x : List Bool, x.length = cols →
        ∃ i < rows.length, listDot (rows.getD i []) x ≠ rhs.getD i false) := by
  set aug := (List.range rows.length).map fun i => (rows.getD i []).take cols ++ [rhs.getD i false]
  have haug_W : ∀ row ∈ aug, row.length = cols + 1 := by
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
    have hi_lt : i < rows.length := List.mem_range.mp hi
    have hri : (rows.getD i []).length = cols := by
      rw [List.getD_eq_getElem _ _ hi_lt]; exact hW _ (List.getElem_mem hi_lt)
    rw [List.length_append, List.length_take, hri, min_self]
    rfl
  have hinv := gf2Rref_invariant (W := cols + 1) (cols := cols) (by omega) haug_W
  set st := (List.range cols).foldl gf2ElimCol (0, aug)
  set rref := st.2
  have haug_dot : ∀ (r x : List Bool) (b : Bool), r.length = cols → x.length = cols →
      (listDot (r ++ [b]) (x ++ [true]) = false ↔ listDot r x = b) := by
    intro r x b hr hx
    have h1 : listDot (r ++ [b]) (x ++ [true]) = xor (listDot r x) b := by
      rw [listDot_eq_fold_xor (W := cols + 1) (by simp [hr]) (by simp [hx]),
        listDot_eq_fold_xor (W := cols) hr hx]
      have hfin : (Finset.univ : Finset (Fin (cols + 1))) =
          insert (Fin.last cols) ((Finset.univ : Finset (Fin cols)).map
            ⟨Fin.castSucc, Fin.castSucc_injective cols⟩) := by
        ext i; cases i using Fin.lastCases <;> simp
      rw [hfin, fold_xor_insert (by simp), finsetXor_map]
      dsimp only [Function.comp_def, Function.Embedding.coeFn_mk, Fin.val_castSucc]
      have hlast : ((r ++ [b]).getD cols false && (x ++ [true]).getD cols false) = b := by
        rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getD_eq_getElem _ _ (by simp [hx]),
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp [hr, hx]
      have hrest : finsetXor (Finset.univ : Finset (Fin cols))
          (fun j => (r ++ [b]).getD j.val false && (x ++ [true]).getD j.val false) =
          finsetXor (Finset.univ : Finset (Fin cols))
          (fun j => r.getD j.val false && x.getD j.val false) := by
        refine finsetXor_congr fun j _ => ?_
        rw [List.getD_eq_getElem _ _ (by simp [hr]),
          List.getD_eq_getElem _ _ (by simp [hx]),
          List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
          List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      rw [Fin.val_last, hlast, hrest, Bool.xor_comm]
    rw [h1]; cases listDot r x <;> cases b <;> decide
  have hsol_iff : ∀ x : List Bool, x.length = cols →
      ((∀ row ∈ rref, listDot row (x ++ [true]) = false) ↔
        ∀ i < rows.length, listDot (rows.getD i []) x = rhs.getD i false) := by
    intro x hx
    rw [hinv.2.2.1 (x ++ [true]) (by simp [hx])]
    constructor
    · intro h i hi
      have hri : (rows.getD i []).length = cols := by
        rw [List.getD_eq_getElem _ _ hi]; exact hW _ (List.getElem_mem hi)
      have hd := h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
      rw [List.take_of_length_le hri.le] at hd
      exact (haug_dot _ x _ hri hx).mp hd
    · intro h row hrow
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
      have hi_lt : i < rows.length := List.mem_range.mp hi
      have hri : (rows.getD i []).length = cols := by
        rw [List.getD_eq_getElem _ _ hi_lt]; exact hW _ (List.getElem_mem hi_lt)
      rw [List.take_of_length_le hri.le]
      exact (haug_dot _ x _ hri hx).mpr (h i hi_lt)
  have hlead_row := fun i hi => rref_lead_row (by omega : cols ≤ cols + 1) hinv.1 i hi
  simp only [gf2Solve_eq]
  set cond := rref.any (fun row => !(row.take cols).any id && row.getD cols false)
  change (∀ x, (if cond then none else some _) = some x → _) ∧
    ((if cond then none else some _) = none → _)
  by_cases hinc : cond = true
  · simp only [hinc, ↓reduceIte]
    refine ⟨fun _ h => (nomatch h), fun _ x hx => ?_⟩
    by_contra hall
    push Not at hall
    have hrref_ok := (hsol_iff x hx).mpr hall
    obtain ⟨row, hrow_mem, hrow_bad⟩ := List.any_eq_true.mp hinc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hrow_bad
    have hrow_len : row.length = cols + 1 := hinv.1.rowLen row hrow_mem
    have hrow_zero : ∀ j < cols, row.getD j false = false := by
      intro j hj
      have hnf := hrow_bad.1 _ (List.getElem_mem (l := row.take cols) (n :=
        j) (by simp [hrow_len, hj]))
      simp only [id_eq, Bool.not_eq_true] at hnf
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa using hnf
    have hdot := hrref_ok row hrow_mem
    rw [listDot_eq_fold_xor (W := cols + 1) hrow_len (by simp [hx])] at hdot
    have hfin : (Finset.univ : Finset (Fin (cols + 1))) =
        insert (Fin.last cols) ((Finset.univ : Finset (Fin cols)).map
          ⟨Fin.castSucc, Fin.castSucc_injective cols⟩) := by
      ext i; cases i using Fin.lastCases <;> simp
    rw [hfin, fold_xor_insert (by simp), finsetXor_map] at hdot
    dsimp only [Function.comp_def, Function.Embedding.coeFn_mk, Fin.val_castSucc] at hdot
    have hfold0 : finsetXor (Finset.univ : Finset (Fin cols))
        (fun j => row.getD j.val false && (x ++ [true]).getD j.val false) = false :=
      fold_xor_eq_false _ _ fun j _ => by rw [hrow_zero j.val j.isLt]; rfl
    have hlast : (row.getD cols false && (x ++ [true]).getD cols false) = true := by
      rw [hrow_bad.2, List.getD_eq_getElem _ _ (by simp [hx]),
        List.getElem_append_right (by omega)]
      simp [hx]
    rw [Fin.val_last, hlast, hfold0] at hdot
    simp at hdot
  · have hincF : cond = false := Bool.eq_false_iff.mpr hinc
    simp only [hincF, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun x hx_eq => ?_, fun h => (nomatch h)⟩
    injection hx_eq with hx_def
    subst hx_def
    have hx_len : ((List.range cols).map fun c =>
        match rref.find? (fun row => gf2LeadingCol (row.take cols) == some c) with
        | some row => row.getD cols false
        | none => false).length = cols := by simp
    refine ⟨hx_len, (hsol_iff _ hx_len).mp fun row hrow_mem => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow_mem
    set x := (List.range cols).map fun c =>
      match rref.find? (fun row => gf2LeadingCol (row.take cols) == some c) with
      | some row => row.getD cols false
      | none => false
    have hrow_len : rref[i].length = cols + 1 := hinv.1.rowLen _ (List.getElem_mem hi)
    rw [listDot_eq_fold_xor (W := cols + 1) hrow_len (by simp [hx_len])]
    have hfin : (Finset.univ : Finset (Fin (cols + 1))) =
        insert (Fin.last cols) ((Finset.univ : Finset (Fin cols)).map
          ⟨Fin.castSucc, Fin.castSucc_injective cols⟩) := by
      ext j; cases j using Fin.lastCases <;> simp
    rw [hfin, fold_xor_insert (by simp), finsetXor_map]
    dsimp only [Function.comp_def, Function.Embedding.coeFn_mk, Fin.val_castSucc]
    have hlast_x : (x ++ [true]).getD cols false = true := by
      rw [List.getD_eq_getElem _ _ (by simp [hx_len]), List.getElem_append_right (by omega)]
      simp [hx_len]
    by_cases hir : i < st.1
    · obtain ⟨col, hcol, hlead_i, hbit_i, hcol_uniq⟩ := (hlead_row i hi).1 hir
      have hfind_col : rref.find? (fun row => gf2LeadingCol (row.take cols) == some col) =
          some rref[i] := by
        have hpred_i : (gf2LeadingCol (rref[i].take cols) == some col) = true := by
          rw [List.getD_eq_getElem _ _ hi] at hlead_i
          simpa using hlead_i
        cases hf : rref.find? (fun row => gf2LeadingCol (row.take cols) == some col) with
        | none => exact ((List.find?_eq_none.mp hf rref[i] (List.getElem_mem hi)) hpred_i).elim
        | some r0 =>
          obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
          have hl : gf2LeadingCol (rref[i'].take cols) = some col := by
            simpa using List.find?_some hf
          have hi'_eq : i' = i := by
            by_contra hne
            have hzero := hcol_uniq i' hi' hne
            rw [gf2LeadingCol_eq] at hl
            have hcond := (List.mem_filter.mp (List.mem_of_head? hl)).2
            have hri'_len : rref[i'].length = cols + 1 := hinv.1.rowLen _ (List.getElem_mem hi')
            have hget : (rref[i'].take cols).getD col false =
                (rref.getD i' []).getD col false := by
              rw [List.getD_eq_getElem _ _ (by simp [hri'_len, hcol]),
                List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by omega),
                List.getElem_take]
            rw [hget, hzero] at hcond; cases hcond
          subst hi'_eq; rfl
      have hx_col : (x ++ [true]).getD col false = rref[i].getD cols false := by
        rw [List.getD_eq_getElem _ _ (by simp [hx_len]; omega),
          List.getElem_append_left (by omega)]
        simp [x, hfind_col]
      have hother_zero : ∀ j : Fin cols, j.val ≠ col →
          (rref[i].getD j.val false && (x ++ [true]).getD j.val false) = false := by
        intro j hjne
        have hxj : (x ++ [true]).getD j.val false =
            x[j.val]'(by rw [hx_len]; exact j.isLt) := by
          rw [List.getD_eq_getElem _ _ (by simp [hx_len]), List.getElem_append_left (by omega)]
        rw [hxj]
        simp only [x, List.getElem_map, List.getElem_range]
        cases hf : rref.find? (fun row => gf2LeadingCol (row.take cols) == some j.val) with
        | none => simp
        | some r0 =>
          obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
          have hl : gf2LeadingCol (rref[i'].take cols) = some j.val := by
            simpa using List.find?_some hf
          have hi'r : i' < st.1 := by
            by_contra hge; push Not at hge
            have hzero := (hlead_row i' hi').2 hge
            rw [gf2LeadingCol_eq] at hl
            have hcond := (List.mem_filter.mp (List.mem_of_head? hl)).2
            have hri'_len : rref[i'].length = cols + 1 := hinv.1.rowLen _ (List.getElem_mem hi')
            have hget : (rref[i'].take cols).getD j.val false =
                (rref.getD i' []).getD j.val false := by
              rw [List.getD_eq_getElem _ _ (by simp [hri'_len, j.isLt]),
                List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by omega),
                List.getElem_take]
            rw [hget, hzero j.val j.isLt] at hcond; cases hcond
          obtain ⟨col', _, hlead', _, huniq'⟩ := (hlead_row i' hi').1 hi'r
          have hjeq : j.val = col' := by
            rw [List.getD_eq_getElem _ _ hi'] at hlead'
            rw [hlead'] at hl; exact (Option.some.inj hl).symm
          have hi'ne : i ≠ i' := by
            intro heq; subst heq
            rw [List.getD_eq_getElem _ _ hi] at hlead_i
            rw [hlead_i] at hl; exact hjne (Option.some.inj hl).symm
          have hri0 : (rref.getD i []).getD j.val false = false := by
            rw [hjeq]; exact huniq' i hi hi'ne
          rw [List.getD_eq_getElem _ _ hi] at hri0
          rw [hri0]; rfl
      have hfold_single : finsetXor (Finset.univ : Finset (Fin cols))
          (fun j => rref[i].getD j.val false && (x ++ [true]).getD j.val false) =
          rref[i].getD cols false := by
        rw [← Finset.insert_erase (Finset.mem_univ (⟨col, hcol⟩ : Fin cols)),
          fold_xor_insert (Finset.notMem_erase _ _)]
        rw [fold_xor_eq_false _ _ (fun j hj => hother_zero j (fun h =>
          (Finset.ne_of_mem_erase hj) (Fin.ext h))), Bool.xor_false]
        rw [List.getD_eq_getElem _ _ hi] at hbit_i
        rw [hbit_i, hx_col]; rfl
      rw [Fin.val_last, hlast_x, hfold_single, Bool.and_true, Bool.xor_self]
    · have hir' : st.1 ≤ i := by omega
      have hzero_c : ∀ j < cols, rref[i].getD j false = false := fun j hj => by
        have h := (hlead_row i hi).2 hir' j hj
        rwa [List.getD_eq_getElem _ _ hi] at h
      have hlast0 : rref[i].getD cols false = false := by
        have hnot_bad : (!(rref[i].take cols).any id && rref[i].getD cols false) = false :=
          Bool.eq_false_iff.mpr
            (List.any_eq_false.mp (Bool.eq_false_iff.mpr hinc) rref[i] (List.getElem_mem hi))
        have hall_false : (rref[i].take cols).any id = false := by
          rw [List.any_eq_false]
          intro b hb
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
          have hjc : j < cols := by simp [hrow_len] at hj; omega
          have hget := hzero_c j hjc
          rw [List.getD_eq_getElem _ _ (by omega)] at hget
          simp [hget]
        rw [hall_false] at hnot_bad
        simpa using hnot_bad
      rw [Fin.val_last, hlast0, hlast_x, Bool.false_and, Bool.false_xor]
      exact fold_xor_eq_false _ _ (fun j _ => by rw [hzero_c j.val j.isLt]; rfl)

/-- **Exact spanning correctness of `gf2KernelBasis`**: on any rectangular binary matrix `rows`
of width `cols`, every basis vector lies in `ker rows`, and any `u` orthogonal to all basis
vectors is orthogonal to all of `ker rows`. -/
theorem gf2KernelBasis_spec {cols : ℕ} {rows : List (List Bool)}
    (hW : ∀ row ∈ rows, row.length = cols) :
    (∀ v ∈ gf2KernelBasis cols rows,
      v.length = cols ∧ ∀ row ∈ rows, listDot row v = false) ∧
    (∀ u : List Bool, u.length = cols →
      (∀ v ∈ gf2KernelBasis cols rows, listDot u v = false) →
      ∀ w : List Bool, w.length = cols →
        (∀ row ∈ rows, listDot row w = false) → listDot u w = false) := by
  have hinv := gf2Rref_invariant (W := cols) (cols := cols) le_rfl hW
  set st := (List.range cols).foldl gf2ElimCol (0, rows)
  set rref := st.2
  have htake_eq : ∀ i (hi : i < rref.length), (rref.getD i []).take cols = rref.getD i [] := by
    intro i hi
    have hlen : (rref.getD i []).length = cols := by
      rw [List.getD_eq_getElem _ _ hi]; exact hinv.1.rowLen _ (List.getElem_mem hi)
    exact List.take_of_length_le hlen.le
  have hlead_row : ∀ i < rref.length,
      (i < st.1 → ∃ col < cols,
        gf2LeadingCol (rref.getD i []) = some col ∧
        (rref.getD i []).getD col false = true ∧
        ∀ i' < rref.length, i' ≠ i → (rref.getD i' []).getD col false = false) ∧
      (st.1 ≤ i → ∀ j < cols, (rref.getD i []).getD j false = false) := fun i hi => by
    have h := rref_lead_row le_rfl hinv.1 i hi
    rwa [htake_eq i hi] at h
  have hfind_piv : ∀ i (hir : i < st.1) (col : ℕ),
      gf2LeadingCol (rref[i]'(lt_of_lt_of_le hir hinv.1.r_le)) = some col →
      rref.find? (fun row => gf2LeadingCol row == some col) =
        some (rref[i]'(lt_of_lt_of_le hir hinv.1.r_le)) := by
    intro i hi col hlead
    have hi_lt : i < rref.length := lt_of_lt_of_le hi hinv.1.r_le
    obtain ⟨col', _, hlead', _, huniq'⟩ := (hlead_row i hi_lt).1 hi
    rw [List.getD_eq_getElem _ _ hi_lt] at hlead'
    have hceq : col = col' := by rw [hlead'] at hlead; exact (Option.some.inj hlead).symm
    subst hceq
    cases hf : rref.find? (fun row => gf2LeadingCol row == some col) with
    | none =>
      exact ((List.find?_eq_none.mp hf rref[i] (List.getElem_mem hi_lt)) (by simp [hlead])).elim
    | some r0 =>
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
      have hl' : gf2LeadingCol rref[i'] = some col := by simpa using List.find?_some hf
      have hi'_eq : i' = i := by
        by_contra hne
        have h0 := huniq' i' hi' hne
        rw [gf2LeadingCol_eq] at hl'
        have hcd := (List.mem_filter.mp (List.mem_of_head? hl')).2
        rw [List.getD_eq_getElem _ _ hi'] at h0; rw [h0] at hcd; cases hcd
      subst hi'_eq; rfl
  have hfree_find : ∀ f < cols,
      (!(rref.filterMap gf2LeadingCol).any (· == f)) = true ↔
        rref.find? (fun row => gf2LeadingCol row == some f) = none := by
    intro f _
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_filterMap, List.find?_eq_none,
      beq_iff_eq]
    constructor
    · intro h row hrow hlead; exact h f ⟨row, hrow, hlead⟩ rfl
    · intro h c ⟨row, hrow, hlead⟩ hcf; subst hcf; exact h row hrow hlead
  let mkVec : ℕ → List Bool := fun f =>
    (List.range cols).map fun c =>
      if c == f then true
      else match rref.find? (fun row => gf2LeadingCol row == some c) with
        | some row => row.getD f false
        | none => false
  have hpart1 : ∀ v ∈ gf2KernelBasis cols rows,
      v.length = cols ∧ ∀ row ∈ rows, listDot row v = false := by
    intro v hv
    simp only [gf2KernelBasis_eq, List.mem_map, List.mem_filter, List.mem_range] at hv
    obtain ⟨f, ⟨hf_lt, hf_free⟩, rfl⟩ := hv
    have hv_len : (mkVec f).length = cols := by simp [mkVec]
    refine ⟨hv_len, (hinv.2.2.1 (mkVec f) hv_len).mp fun row hrow => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    have hri_len : rref[i].length = cols := hinv.1.rowLen _ (List.getElem_mem hi)
    rw [listDot_eq_fold_xor hri_len hv_len]
    by_cases hir : i < st.1
    · obtain ⟨col, hcol, hlead, hbit, _⟩ := (hlead_row i hi).1 hir
      rw [List.getD_eq_getElem _ _ hi] at hlead hbit
      have hf_ne_col : f ≠ col := by
        intro heq; subst heq
        have hnone := (hfree_find f hf_lt).mp hf_free
        have hsome := hfind_piv i hir f hlead
        rw [hnone] at hsome; cases hsome
      have hvf_get : ∀ c : Fin cols, (mkVec f).getD c.val false =
          if c.val = f then true
          else match rref.find? (fun row => gf2LeadingCol row == some c.val) with
            | some r0 => r0.getD f false
            | none => false := fun c => by
        rw [List.getD_eq_getElem _ _ (by simp [mkVec, c.isLt])]; simp [mkVec]
      have hother : ∀ c : Fin cols, c.val ≠ col → c.val ≠ f →
          (rref[i].getD c.val false && (mkVec f).getD c.val false) = false := by
        intro c hc1 hc2
        rw [hvf_get c]
        simp only [hc2, ↓reduceIte]
        cases hfc : rref.find? (fun row => gf2LeadingCol row == some c.val) with
        | none => simp
        | some r0 =>
          obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hfc)
          have hl' : gf2LeadingCol rref[i'] = some c.val := by simpa using List.find?_some hfc
          have hi'r : i' < st.1 := by
            by_contra hge; push Not at hge
            have hz := (hlead_row i' hi').2 hge c.val c.isLt
            rw [gf2LeadingCol_eq] at hl'
            have hcd := (List.mem_filter.mp (List.mem_of_head? hl')).2
            rw [List.getD_eq_getElem _ _ hi'] at hz; rw [hz] at hcd; cases hcd
          obtain ⟨col', _, hlead', _, huniq'⟩ := (hlead_row i' hi').1 hi'r
          rw [List.getD_eq_getElem _ _ hi'] at hlead'
          have hceq : c.val = col' := by rw [hlead'] at hl'; exact (Option.some.inj hl').symm
          have hi'ne : i ≠ i' := by
            intro heq; subst heq; rw [hlead] at hl'; exact hc1 (Option.some.inj hl').symm
          have h0 := huniq' i hi hi'ne
          rw [List.getD_eq_getElem _ _ hi, ← hceq] at h0; rw [h0]; rfl
      have hcol_term : (rref[i].getD col false && (mkVec f).getD col false) =
          rref[i].getD f false := by
        rw [hbit, Bool.true_and, hvf_get ⟨col, hcol⟩]
        simp only [hf_ne_col.symm, ↓reduceIte, hfind_piv i hir col hlead]
      have hf_term : (rref[i].getD f false && (mkVec f).getD f false) = rref[i].getD f false := by
        rw [hvf_get ⟨f, hf_lt⟩]
        simp only [↓reduceIte, Bool.and_true]
      have hsplit : (Finset.univ : Finset (Fin cols)) =
          insert ⟨col, hcol⟩ (insert ⟨f, hf_lt⟩
            (((Finset.univ : Finset (Fin cols)).erase ⟨col, hcol⟩).erase ⟨f, hf_lt⟩)) := by
        ext c
        by_cases h1 : c = ⟨col, hcol⟩
        · subst h1; simp
        · by_cases h2 : c = ⟨f, hf_lt⟩
          · subst h2; simp
          · simp [h1, h2]
      have hnot1 : (⟨col, hcol⟩ : Fin cols) ∉ insert (⟨f, hf_lt⟩ : Fin cols)
          (((Finset.univ : Finset (Fin cols)).erase ⟨col, hcol⟩).erase ⟨f, hf_lt⟩) := by
        simp [Fin.ext_iff, hf_ne_col.symm]
      rw [hsplit, fold_xor_insert hnot1, fold_xor_insert (Finset.notMem_erase _ _),
        fold_xor_eq_false _ _ (fun c hc => hother c
          (fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)) (Fin.ext h))
          (fun h => (Finset.ne_of_mem_erase hc) (Fin.ext h))),
        hcol_term, hf_term, Bool.xor_false, Bool.xor_self]
    · exact fold_xor_eq_false _ _ fun c _ => by
        have hz := (hlead_row i hi).2 (by omega) c.val c.isLt
        rw [List.getD_eq_getElem _ _ hi] at hz; rw [hz]; rfl
  refine ⟨hpart1, fun u hu hbasis w hw hw_ker => ?_⟩
  have hw_rref := (hinv.2.2.1 w hw).mpr hw_ker
  let freeFin : Finset (Fin cols) := Finset.univ.filter fun f =>
    !(rref.filterMap gf2LeadingCol).any (· == f.val)
  have hw_coord : ∀ c : Fin cols,
      w.getD c.val false =
        finsetXor freeFin (fun f => w.getD f.val false && (mkVec f.val).getD c.val false) := by
    intro c
    by_cases hcf : c ∈ freeFin
    · rw [← Finset.insert_erase hcf, fold_xor_insert (Finset.notMem_erase _ _)]
      have hself : (mkVec c.val).getD c.val false = true := by
        rw [List.getD_eq_getElem _ _ (by simp [mkVec, c.isLt])]; simp [mkVec]
      have hrest0 := fold_xor_eq_false (freeFin.erase c)
        (fun f => w.getD f.val false && (mkVec f.val).getD c.val false) fun f hf => by
          have hfc : f ≠ c := Finset.ne_of_mem_erase hf
          have hnone := (hfree_find c.val c.isLt).mp (Finset.mem_filter.mp hcf).2
          have hmk0 : (mkVec f.val).getD c.val false = false := by
            rw [List.getD_eq_getElem _ _ (by simp [mkVec, c.isLt])]
            simp [mkVec, Fin.val_ne_of_ne hfc.symm, hnone]
          rw [hmk0, Bool.and_false]
      rw [hself, Bool.and_true, hrest0, Bool.xor_false]
    · have hnotfree : ¬ (!(rref.filterMap gf2LeadingCol).any (· == c.val)) = true := by
        simpa [freeFin] using hcf
      have hsome : ∃ r0, rref.find? (fun row => gf2LeadingCol row == some c.val) = some r0 := by
        cases hf : rref.find? (fun row => gf2LeadingCol row == some c.val) with
        | none => exact (hnotfree ((hfree_find c.val c.isLt).mpr hf)).elim
        | some r0 => exact ⟨r0, rfl⟩
      obtain ⟨r0, hr0⟩ := hsome
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hr0)
      have hl : gf2LeadingCol rref[i] = some c.val := by simpa using List.find?_some hr0
      have hir : i < st.1 := by
        by_contra hge; push Not at hge
        have hz := (hlead_row i hi).2 hge c.val c.isLt
        rw [gf2LeadingCol_eq] at hl
        have hcd := (List.mem_filter.mp (List.mem_of_head? hl)).2
        rw [List.getD_eq_getElem _ _ hi] at hz; rw [hz] at hcd; cases hcd
      obtain ⟨col, _, hlead, hbit, _⟩ := (hlead_row i hi).1 hir
      rw [List.getD_eq_getElem _ _ hi] at hlead hbit
      have hceq : c.val = col := by rw [hlead] at hl; exact (Option.some.inj hl).symm
      have hdot := hw_rref rref[i] (List.getElem_mem hi)
      rw [listDot_eq_fold_xor (hinv.1.rowLen _ (List.getElem_mem hi)) hw,
        ← Finset.insert_erase (Finset.mem_univ c),
          fold_xor_insert (Finset.notMem_erase _ _)] at hdot
      have hri_c : rref[i].getD c.val false = true := by rwa [hceq]
      rw [hri_c, Bool.true_and] at hdot
      have hnonfree_zero : ∀ j : Fin cols, j ≠ c → j ∉ freeFin →
          (rref[i].getD j.val false && w.getD j.val false) = false := by
        intro j hjne hjnf
        have hsome_j : ∃ r1, rref.find? (fun row => gf2LeadingCol row == some j.val) = some r1 := by
          cases hf : rref.find? (fun row => gf2LeadingCol row == some j.val) with
          | none =>
            exact (hjnf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hfree_find j.val j.isLt).mpr hf⟩)).elim
          | some r1 => exact ⟨r1, rfl⟩
        obtain ⟨r1, hr1⟩ := hsome_j
        obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hr1)
        have hl' : gf2LeadingCol rref[i'] = some j.val := by simpa using List.find?_some hr1
        have hi'r : i' < st.1 := by
          by_contra hge; push Not at hge
          have hz := (hlead_row i' hi').2 hge j.val j.isLt
          rw [gf2LeadingCol_eq] at hl'
          have hcd := (List.mem_filter.mp (List.mem_of_head? hl')).2
          rw [List.getD_eq_getElem _ _ hi'] at hz; rw [hz] at hcd; cases hcd
        obtain ⟨col', _, hlead', _, huniq'⟩ := (hlead_row i' hi').1 hi'r
        rw [List.getD_eq_getElem _ _ hi'] at hlead'
        have hjeq : j.val = col' := by rw [hlead'] at hl'; exact (Option.some.inj hl').symm
        have hi'ne : i ≠ i' := by
          intro heq; subst heq; rw [hlead] at hl'
          exact hjne (Fin.ext (by have := Option.some.inj hl'; omega))
        have hz := huniq' i hi hi'ne
        rw [List.getD_eq_getElem _ _ hi, ← hjeq] at hz; rw [hz]; rfl
      have hsub : freeFin ⊆ (Finset.univ : Finset (Fin cols)).erase c := fun f hf =>
        Finset.mem_erase.mpr ⟨fun h => hcf (h ▸ hf), Finset.mem_univ _⟩
      have hfold_restrict : finsetXor ((Finset.univ : Finset (Fin cols)).erase c)
          (fun j => rref[i].getD j.val false && w.getD j.val false) =
          finsetXor freeFin (fun f => rref[i].getD f.val false && w.getD f.val false) := by
        rw [← Finset.union_sdiff_of_subset hsub, fold_xor_union Finset.disjoint_sdiff,
          fold_xor_eq_false _ _ (fun j hj => hnonfree_zero j
            (Finset.ne_of_mem_erase (Finset.mem_sdiff.mp hj).1) (Finset.mem_sdiff.mp hj).2),
          Bool.xor_false]
      rw [hfold_restrict] at hdot
      have hEq_xor : w.getD c.val false =
          finsetXor freeFin (fun f => rref[i].getD f.val false && w.getD f.val false) := by
        cases h1 : w.getD c.val false <;>
          cases h2 : finsetXor freeFin
            (fun f => rref[i].getD f.val false && w.getD f.val false) <;>
          simp_all
      rw [hEq_xor]
      refine finsetXor_congr fun f hf => ?_
      have hfc : c.val ≠ f.val := fun h => hcf (Fin.ext h ▸ hf)
      have hmk : (mkVec f.val).getD c.val false = rref[i].getD f.val false := by
        rw [List.getD_eq_getElem _ _ (by simp [mkVec, c.isLt])]
        simp [mkVec, hfc, hr0]
      rw [hmk, Bool.and_comm]
  rw [listDot_eq_fold_xor hu hw]
  have hcomm : finsetXor (Finset.univ : Finset (Fin cols))
      (fun c => u.getD c.val false && w.getD c.val false) =
      finsetXor freeFin (fun f => w.getD f.val false && listDot u (mkVec f.val)) := by
    have hpt : ∀ c : Fin cols,
        (u.getD c.val false && w.getD c.val false) =
          finsetXor freeFin (fun f =>
            u.getD c.val false && (w.getD f.val false && (mkVec f.val).getD c.val false)) := by
      intro c; rw [hw_coord c, and_fold_xor]
    simp_rw [hpt]
    rw [swap_fold_xor]
    refine finsetXor_congr fun f _ => ?_
    rw [listDot_eq_fold_xor hu (by simp [mkVec] : (mkVec f.val).length = cols), and_fold_xor]
    refine finsetXor_congr fun c _ => ?_
    cases u.getD c.val false <;> cases w.getD f.val false <;>
      cases (mkVec f.val).getD c.val false <;> rfl
  rw [hcomm]
  refine fold_xor_eq_false freeFin _ fun f hf => ?_
  have hv_mem : mkVec f.val ∈ gf2KernelBasis cols rows := by
    simp only [gf2KernelBasis_eq, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨f.val, ⟨f.isLt, (Finset.mem_filter.mp hf).2⟩, rfl⟩
  rw [hbasis _ hv_mem, Bool.and_false]

/-- **Exact specification of `gf2PivotCols`**: whenever a rectangular binary matrix `rows` of width
`cols` has linearly independent rows (`RowsLinIndepOn (List.range cols) rows`), the pivot-column
list `pivs = gf2PivotCols cols rows` has length `rows.length`, no duplicates, all entries `< cols`,
and `rows` restricted to `pivs` remains linearly independent (`RowsLinIndepOn pivs rows`)! -/
theorem gf2PivotCols_spec {cols : ℕ} {rows : List (List Bool)}
    (hW : ∀ row ∈ rows, row.length = cols) (hli : RowsLinIndepOn (List.range cols) rows) :
    let pivs := gf2PivotCols cols rows
    pivs.length = rows.length ∧
    pivs.Nodup ∧
    (∀ c ∈ pivs, c < cols) ∧
    RowsLinIndepOn pivs rows := by
  have hinv := gf2Rref_invariant (W := cols) (cols := cols) le_rfl hW
  set st := (List.range cols).foldl gf2ElimCol (0, rows)
  set rref := st.2
  have hrref_len : rref.length = rows.length := hinv.2.1
  have hli_rref : RowsLinIndepOn (List.range cols) rref :=
    (hinv.2.2.2 (List.range cols) fun c hc => List.mem_range.mp hc).mpr hli
  -- First show `st.1 = rref.length` (no zero rows in `rref`!).
  have hr_eq : st.1 = rref.length := by
    apply le_antisymm hinv.1.r_le
    by_contra hlt
    push Not at hlt
    let e : Fin rref.length → ZMod 2 := Pi.single ⟨st.1, hlt⟩ 1
    have he0 : e = 0 := hli_rref e fun c hc => by
      have hc_lt : c < cols := List.mem_range.mp hc
      have hzero := hinv.1.below_zero st.1 le_rfl hlt c hc_lt
      rw [Finset.sum_eq_single ⟨st.1, hlt⟩]
      · dsimp only [e]
        rw [Pi.single_eq_same, one_mul]
        change (if (st.2.getD st.1 []).getD c false then (1 : ZMod 2) else 0) = 0
        rw [hzero]
        rfl
      · intro i _ hi; simp [e, Pi.single_eq_of_ne hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h1 := congr_fun he0 ⟨st.1, hlt⟩
    simp [e] at h1
  -- Every row `i < rref.length` has a unique pivot column `pivFn i < cols`.
  have htake_eq : ∀ i (hi : i < rref.length), (rref.getD i []).take cols = rref.getD i [] := by
    intro i hi
    have hlen : (rref.getD i []).length = cols := by
      rw [List.getD_eq_getElem _ _ hi]; exact hinv.1.rowLen _ (List.getElem_mem hi)
    exact List.take_of_length_le hlen.le
  have hpiv_row : ∀ i : Fin rref.length, ∃ col < cols,
      gf2LeadingCol rref[i.val] = some col ∧
      rref[i.val].getD col false = true ∧
      ∀ i' : Fin rref.length, i' ≠ i → rref[i'.val].getD col false = false := by
    intro i
    have hi_r : i.val < st.1 := by omega
    have h := (rref_lead_row le_rfl hinv.1 i.val i.isLt).1 hi_r
    rw [htake_eq i.val i.isLt, List.getD_eq_getElem _ _ i.isLt] at h
    obtain ⟨col, hcol, hlead, hbit, huniq⟩ := h
    refine ⟨col, hcol, hlead, hbit, fun i' hne => ?_⟩
    have hu := huniq i'.val i'.isLt (fun h => hne (Fin.ext h))
    rwa [List.getD_eq_getElem _ _ i'.isLt] at hu
  choose pivFn hpiv_lt hpiv_lead hpiv_bit hpiv_zero using hpiv_row
  -- Show `gf2PivotCols cols rows = (List.finRange rref.length).map pivFn`!
  have hpivs_eq : gf2PivotCols cols rows = (List.finRange rref.length).map pivFn := by
    rw [gf2PivotCols_eq, gf2Rref_eq]
    change rref.filterMap gf2LeadingCol = (List.finRange rref.length).map pivFn
    have hfm : rref = (List.finRange rref.length).map (fun i => rref[i.val]) := by
      apply List.ext_getElem (by simp)
      intro i hi1 _; simp
    conv_lhs => rw [hfm]
    rw [List.filterMap_map]
    have hcomp : gf2LeadingCol ∘ (fun i : Fin rref.length => rref[i.val]) =
        Option.some ∘ pivFn := by
      funext i; exact hpiv_lead i
    rw [hcomp, ← List.filterMap_map, List.filterMap_some]
  have hpiv_inj : Function.Injective pivFn := by
    intro i₁ i₂ heq
    by_contra hne
    have h1 := hpiv_bit i₁
    have h0 := hpiv_zero i₂ i₁ hne
    rw [← heq] at h0
    rw [h0] at h1; cases h1
  have hpivs_lt : ∀ c ∈ gf2PivotCols cols rows, c < cols := by
    rw [hpivs_eq]
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact hpiv_lt i
  refine ⟨?_, ?_, hpivs_lt, ?_⟩
  · rw [hpivs_eq, List.length_map, List.length_finRange, hrref_len]
  · rw [hpivs_eq]
    exact (List.nodup_finRange rref.length).map hpiv_inj
  · rw [← hinv.2.2.2 _ hpivs_lt]
    intro a ha
    ext i
    have hmem : pivFn i ∈ gf2PivotCols cols rows := by
      rw [hpivs_eq]; exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hsum := ha (pivFn i) hmem
    rw [Finset.sum_eq_single i] at hsum
    · rw [List.getD_eq_getElem _ _ i.isLt, hpiv_bit i] at hsum
      simpa using hsum
    · intro i' _ hne
      rw [List.getD_eq_getElem _ _ i'.isLt, hpiv_zero i i' hne]
      simp
    · intro h; exact (h (Finset.mem_univ _)).elim

end CslibFrontier.Algorithms.Lean.GF2Elimination
