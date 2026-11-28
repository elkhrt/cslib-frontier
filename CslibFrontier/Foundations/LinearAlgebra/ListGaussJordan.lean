module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Constructive Field Linear Algebra on List-Encoded Matrices

This module provides constructive list-based implementations and exact algebraic specifications
over any field `E` for Gauss–Jordan reduced row echelon form (`gaussJordan`), nullspace basis
extraction (`kernelBasis`), row-space basis completion (`extendToBasis`), two-sided matrix
inversion (`invertMatrix`), matrix transposition (`matTranspose`), matrix multiplication
(`matMulList`), and full-row-rank right inversion (`rightInverse`).

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.matGet`,
  `CslibFrontier.Foundations.LinearAlgebra.listToMatrix`,
  `CslibFrontier.Foundations.LinearAlgebra.matrixToList`,
  `CslibFrontier.Foundations.LinearAlgebra.MatDims`: conversions and dimension invariants for
  list-encoded matrices.
* `CslibFrontier.Foundations.LinearAlgebra.gaussJordan`: Gauss–Jordan reduced row echelon form
  elimination over a field `E`.
* `CslibFrontier.Foundations.LinearAlgebra.kernelBasis`: constructive basis of the nullspace
  `{x | A *ᵥ x = 0}`.
* `CslibFrontier.Foundations.LinearAlgebra.extendToBasis`: completion of a row space to an
  invertible square matrix whose top rows form a basis of the row space.
* `CslibFrontier.Foundations.LinearAlgebra.invertMatrix` and
  `CslibFrontier.Foundations.LinearAlgebra.rightInverse`: constructive two-sided and right matrix
  inversion.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.gaussJordan_spec`: row-operation invariance and RREF
  structure of `gaussJordan`.
* `CslibFrontier.Foundations.LinearAlgebra.kernelBasis_spec`: exact basis specification for the
  kernel of a list-encoded matrix.
* `CslibFrontier.Foundations.LinearAlgebra.extendToBasis_spec`: invertibility and row-space basis
  specification for `extendToBasis`.
* `CslibFrontier.Foundations.LinearAlgebra.invertMatrix_spec`: exact two-sided inverse
  specification for nonsingular matrices.
* `CslibFrontier.Foundations.LinearAlgebra.rightInverse_spec`: exact right-inverse specification
  under surjectivity.
-/

public section

open scoped BigOperators Matrix

namespace CslibFrontier.Foundations.LinearAlgebra

/-! ### 1. List-Encoded Matrix Primitives and Gauss–Jordan RREF -/

section MatrixEncoding

/-- Read entry `(i, j)` of a list-encoded matrix, defaulting to `0`. -/
@[expose] def matGet {E : Type*} [Zero E] (M : List (List E)) (i j : ℕ) : E :=
  (M.getD i []).getD j 0

/-- Convert a `List (List E)` to an `m × n` matrix via `matGet`. -/
@[expose]
def listToMatrix {E : Type*} [Zero E] (m n : ℕ) (M : List (List E)) : Matrix (Fin m) (Fin n) E :=
  Matrix.of fun i j => matGet M i.val j.val

/-- Convert an `m × n` matrix to `List (List E)`. -/
@[expose] def matrixToList {E : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) E) : List (List E) :=
  List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => A i j

/-- Dimension predicate for a rectangular `m × w` list-encoded matrix. -/
@[expose] def MatDims {E : Type*} (m w : ℕ) (M : List (List E)) : Prop :=
  M.length = m ∧ ∀ r ∈ M, r.length = w

private theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem getD_of_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

private theorem matGet_of_lt {E : Type*} [Zero E] (M : List (List E)) {i j : ℕ}
    (hi : i < M.length) (hj : j < (M[i]'hi).length) :
    matGet M i j = (M[i]'hi)[j]'hj := by
  rw [matGet, getD_of_lt M [] hi, getD_of_lt (M[i]'hi) 0 hj]

private theorem list_sum_map_range {E : Type*} [AddCommMonoid E] (n : ℕ) (f : ℕ → E) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem listToMatrix_matrixToList {E : Type*} [Zero E] {m n : ℕ} (A : Matrix (Fin m) (Fin n) E) :
    listToMatrix m n (matrixToList A) = A := by
  ext i j
  simp only [listToMatrix, Matrix.of_apply, matrixToList]
  rw [matGet_of_lt _ (by simp [i.isLt]) (by simp [j.isLt])]
  simp

theorem matDims_matrixToList {E : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) E) :
    MatDims m n (matrixToList A) := by
  refine ⟨by simp [matrixToList], fun r hr => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  simp

/-- Scale a row by a scalar `s : E`. -/
@[expose] def vecScale {E : Type*} [Mul E] (s : E) (u : List E) : List E :=
  u.map (s * ·)

/-- Compute `u - s • v` entrywise (same length as `u` when `u.length = v.length`). -/
@[expose] def vecSubScale {E : Type*} [Ring E] (s : E) (u v : List E) : List E :=
  (u.zip v).map fun p => p.1 - s * p.2

/-- Swap elements at indices `i` and `j` of a list (if in bounds, else unchanged). -/
@[expose] def listSwap {α : Type*} (l : List α) (i j : ℕ) : List α :=
  l.zipIdx.map fun p =>
    if p.2 = i then l.getD j p.1
    else if p.2 = j then l.getD i p.1
    else p.1

theorem length_listSwap {α : Type*} (l : List α) (i j : ℕ) :
    (listSwap l i j).length = l.length := by
  simp [listSwap]

theorem getD_listSwap {α : Type*} (d : α) (l : List α) {i j k : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hk : k < l.length) :
    (listSwap l i j).getD k d =
      if k = i then l.getD j d else if k = j then l.getD i d else l.getD k d := by
  have hk' : k < (listSwap l i j).length := by rw [length_listSwap]; exact hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  simp only [listSwap, List.getElem_map, List.getElem_zipIdx, zero_add]
  split_ifs
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- Single Gauss–Jordan column step: state is `(pivRows, rows)` where `pivRows` lists the pivot
column index for each already-placed pivot row `0, 1, ..., pivRows.length - 1`. -/
@[expose] def gjStep {E : Type*} [Field E] [DecidableEq E]
    (st : List ℕ × List (List E)) (col : ℕ) : List ℕ × List (List E) :=
  let pivCols := st.1
  let rows := st.2
  let pRow := pivCols.length
  let cand := (rows.zipIdx).find? fun p => decide (pRow ≤ p.2 ∧ p.1.getD col 0 ≠ 0)
  match cand with
  | none => (pivCols, rows)
  | some p =>
    let swapped := listSwap rows pRow p.2
    let piv := swapped.getD pRow []
    let invVal := (piv.getD col 0)⁻¹
    let normPiv := vecScale invVal piv
    let newRows := swapped.zipIdx.map fun q =>
      if q.2 = pRow then normPiv
      else vecSubScale (q.1.getD col 0) q.1 normPiv
    (pivCols ++ [col], newRows)

/-- Run Gauss–Jordan elimination across columns `0, 1, ..., n - 1`. -/
@[expose] def gaussJordan {E : Type*} [Field E] [DecidableEq E] (n : ℕ) (rows : List (List E)) :
    List ℕ × List (List E) :=
  (List.range n).foldl gjStep ([], rows)

/-- Predicate asserting that `(pivCols, rows)` is in partial RREF across columns `< k` for an
`m × w` matrix. -/
def IsPartialRREF {E : Type*} [Field E] (m w k : ℕ) (pivCols : List ℕ) (rows : List (List E)) :
    Prop :=
  MatDims m w rows ∧
  pivCols.length ≤ m ∧
  pivCols.Pairwise (· < ·) ∧
  (∀ c ∈ pivCols, c < k) ∧
  (∀ r : ℕ, (hr : r < pivCols.length) →
    matGet rows r (pivCols[r]) = 1 ∧
    (∀ r' : ℕ, r' < m → r' ≠ r → matGet rows r' (pivCols[r]) = 0) ∧
    (∀ c : ℕ, c < pivCols[r] → matGet rows r c = 0)) ∧
  (∀ r : ℕ, pivCols.length ≤ r → r < m → ∀ c : ℕ, c < k → matGet rows r c = 0)

/-- One step of `gjStep` preserves `MatDims`, produces an invertible left row-operation matrix `L`,
and advances `IsPartialRREF` from column `col` to `col + 1`. -/
theorem gjStep_spec {E : Type*} [Field E] [DecidableEq E] {m w col : ℕ}
    {pivCols : List ℕ} {rows : List (List E)}
    (hcol : col < w) (hR : IsPartialRREF m w col pivCols rows) :
    let st' := gjStep (pivCols, rows) col
    IsPartialRREF m w (col + 1) st'.1 st'.2 ∧
      ∃ L : Matrix (Fin m) (Fin m) E, IsUnit L.det ∧
        listToMatrix m w st'.2 = L * listToMatrix m w rows := by
  obtain ⟨⟨hmlen, hwlen⟩, hplen, hpair, hplt, hpiv_props, hzero_below⟩ := hR
  dsimp only [gjStep]
  cases hfind : (rows.zipIdx).find? (fun p => decide (pivCols.length ≤ p.2 ∧
    p.1.getD col 0 ≠ 0)) with
  | none =>
    -- No nonzero entry in column `col` at rows `≥ pivCols.length`.
    have hcol_zero : ∀ r : ℕ, pivCols.length ≤ r → r < m → matGet rows r col = 0 := by
      intro r hr hrm
      have hmem : (rows[r]'(hmlen.symm ▸ hrm), r) ∈ rows.zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨r, by simp [hmlen, hrm], by simp⟩
      have hf := List.find?_eq_none.mp hfind _ hmem
      simp only [decide_eq_true_eq, not_and, not_not] at hf
      have hval := hf hr
      simpa [matGet, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hmlen.symm ▸ hrm)] using hval
    refine ⟨⟨⟨hmlen, hwlen⟩, hplen, hpair, fun c hc => (hplt c hc).trans (Nat.lt_succ_self _),
      hpiv_props, fun r hr hrm c hc => ?_⟩, 1, by simp, by simp⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hlt | rfl
    · exact hzero_below r hr hrm c hlt
    · exact hcol_zero r hr hrm
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hfind
    have hp_cond : pivCols.length ≤ p.2 ∧ p.1.getD col 0 ≠ 0 := by
      simpa using List.find?_some hfind
    obtain ⟨hp_ge, hp_nz⟩ := hp_cond
    -- Extract `p.2 < m` and `p.1 = rows[p.2]`.
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_mem
    simp only [List.length_zipIdx] at hidx_lt
    simp only [List.getElem_zipIdx, zero_add] at hidx_eq
    have hp2_eq : p.2 = idx := congrArg Prod.snd hidx_eq |>.symm
    have hp1_eq : p.1 = rows[idx]'hidx_lt := congrArg Prod.fst hidx_eq |>.symm
    have hp2_lt : p.2 < m := by omega
    have hpRow_lt : pivCols.length < m := by omega
    set pRow := pivCols.length
    set swapped := listSwap rows pRow p.2
    have hswap_len : swapped.length = m := by rw [length_listSwap, hmlen]
    have hswap_rowlen : ∀ r ∈ swapped, r.length = w := by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
      have hkm : k < m := hswap_len ▸ hk
      have hget := getD_listSwap [] rows (hmlen.symm ▸ hpRow_lt) (hmlen.symm ▸ hp2_lt)
        (hmlen.symm ▸ hkm)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hget
      rw [hget]
      split_ifs
      · exact hwlen _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmlen.symm ▸ hp2_lt),
            Option.getD_some]
          exact List.getElem_mem _)
      · exact hwlen _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmlen.symm ▸ hpRow_lt),
            Option.getD_some]
          exact List.getElem_mem _)
      · exact hwlen _ (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hmlen.symm ▸ hkm),
            Option.getD_some]
          exact List.getElem_mem _)
    -- Helper: `matGet swapped r c` is obtained by swapping rows `pRow` and `p.2`.
    let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨pRow, hpRow_lt⟩ ⟨p.2, hp2_lt⟩
    have hswap_mat : ∀ r : Fin m, ∀ c : ℕ, matGet swapped r.val c = matGet rows (σ r).val c := by
      intro r c
      have hrl : r.val < rows.length := by rw [hmlen]; exact r.isLt
      have hget := getD_listSwap [] rows (by rw [hmlen]; exact hpRow_lt)
        (by rw [hmlen]; exact hp2_lt) hrl
      simp only [matGet, swapped, hget]
      by_cases h1 : r.val = pRow
      · have hr : r = ⟨pRow, hpRow_lt⟩ := Fin.ext h1
        rw [hr]; simp only [↓reduceIte, σ, Equiv.swap_apply_left]
      · by_cases h2 : r.val = p.2
        · have hr : r = ⟨p.2, hp2_lt⟩ := Fin.ext h2
          have hne_p : p.2 ≠ pRow := fun h => h1 (h2.trans h)
          rw [hr]; simp only [hne_p, ↓reduceIte, σ, Equiv.swap_apply_right]
        · have hne1 : r ≠ ⟨pRow, hpRow_lt⟩ := fun h => h1 (congrArg Fin.val h)
          have hne2 : r ≠ ⟨p.2, hp2_lt⟩ := fun h => h2 (congrArg Fin.val h)
          simp only [h1, h2, ↓reduceIte, σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    set piv := swapped.getD pRow []
    have hpiv_len : piv.length = w := by
      rw [show piv = swapped.getD pRow [] from rfl,
        getD_of_lt swapped [] (by rw [hswap_len]; exact hpRow_lt)]
      exact hswap_rowlen _ (List.getElem_mem _)
    have hpiv_nz : piv.getD col 0 ≠ 0 := by
      have h1 : piv.getD col 0 = matGet swapped pRow col := rfl
      rw [h1, hswap_mat ⟨pRow, hpRow_lt⟩ col, Equiv.swap_apply_left]
      have h2 : matGet rows p.2 col = p.1.getD col 0 := by
        simp [matGet, hp1_eq, hp2_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
      rwa [h2]
    set invVal := (piv.getD col 0)⁻¹
    set normPiv := vecScale invVal piv
    have hnorm_len : normPiv.length = w := by simp [normPiv, vecScale, hpiv_len]
    have hnorm_get : ∀ c : ℕ, c < w → normPiv.getD c 0 = invVal * matGet swapped pRow c := by
      intro c hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hnorm_len.symm ▸ hc),
        Option.getD_some]
      simp only [normPiv, vecScale, List.getElem_map]
      congr 1
      rw [matGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hpiv_len.symm ▸ hc),
        Option.getD_some]
    set newRows := swapped.zipIdx.map fun q =>
      if q.2 = pRow then normPiv else vecSubScale (q.1.getD col 0) q.1 normPiv
    have hnew_len : newRows.length = m := by simp [newRows, hswap_len]
    have hnew_rowlen : ∀ r ∈ newRows, r.length = w := by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      obtain ⟨k, hk, hkq⟩ := List.mem_iff_getElem.mp hq
      simp only [List.length_zipIdx] at hk
      simp only [List.getElem_zipIdx, zero_add] at hkq
      have hq1_len : q.1.length = w := by
        rw [← congrArg Prod.fst hkq]
        exact hswap_rowlen _ (List.getElem_mem _)
      split_ifs
      · exact hnorm_len
      · simp [vecSubScale, hq1_len, hnorm_len]
    have hnew_mat : ∀ r : Fin m, ∀ c : ℕ, c < w →
        matGet newRows r.val c =
          if r.val = pRow then invVal * matGet swapped pRow c
          else matGet swapped r.val c -
            matGet swapped r.val col * (invVal * matGet swapped pRow c) := by
      intro r c hc
      have hrm : r.val < newRows.length := hnew_len.symm ▸ r.isLt
      have hrw : (newRows[r.val]'hrm).length = w := hnew_rowlen _ (List.getElem_mem _)
      simp only [matGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrm, Option.getD_some]
      simp only [newRows, List.getElem_map, List.getElem_zipIdx, zero_add]
      split_ifs with hr
      · rw [← List.getD_eq_getElem?_getD]
        exact hnorm_get c hc
      · have hsw_r_lt : r.val < swapped.length := by rw [hswap_len]; exact r.isLt
        have hsw_r_len : (swapped[r.val]'hsw_r_lt).length = w :=
          hswap_rowlen _ (List.getElem_mem _)
        have hlen_sub : (vecSubScale ((swapped[r.val]'hsw_r_lt).getD col 0)
            (swapped[r.val]'hsw_r_lt) normPiv).length = w := by
          simp [vecSubScale, hsw_r_len, hnorm_len]
        rw [List.getElem?_eq_getElem (by rw [hlen_sub]; exact hc), Option.getD_some]
        have hnorm_c : normPiv[c]'(by rw [hnorm_len]; exact hc) =
          invVal * matGet swapped pRow c := by
          rw [← getD_of_lt normPiv 0 (by rw [hnorm_len]; exact hc)]
          exact hnorm_get c hc
        have hsw_c : (swapped[r.val]'hsw_r_lt)[c]'(by rw [hsw_r_len]; exact hc) =
            matGet swapped r.val c := by
          rw [matGet, getD_of_lt swapped [] hsw_r_lt,
            getD_of_lt (swapped[r.val]'hsw_r_lt) 0 (by rw [hsw_r_len]; exact hc)]
        have hsw_col : (swapped[r.val]'hsw_r_lt).getD col 0 = matGet swapped r.val col := by
          rw [matGet, getD_of_lt swapped [] hsw_r_lt]
        simp only [vecSubScale, List.getElem_map, List.getElem_zip, hnorm_c, hsw_c, hsw_col,
          matGet, List.getD_eq_getElem?_getD]
    -- Build the invertible left row-operation matrix `L = E_elim * E_scale * E_perm`!
    let E_perm : Matrix (Fin m) (Fin m) E := Matrix.of fun i j => if σ i = j then 1 else 0
    let E_scale : Matrix (Fin m) (Fin m) E :=
      Matrix.diagonal fun i => if i.val = pRow then invVal else 1
    let E_elim : Matrix (Fin m) (Fin m) E :=
      Matrix.of fun i j =>
        if i = j then 1
        else if j.val = pRow then -matGet swapped i.val col
        else 0
    let L : Matrix (Fin m) (Fin m) E := E_elim * (E_scale * E_perm)
    have hL_mul : listToMatrix m w newRows = L * listToMatrix m w rows := by
      have hperm_mul : listToMatrix m w swapped = E_perm * listToMatrix m w rows := by
        ext i j
        simp only [listToMatrix, Matrix.of_apply, Matrix.mul_apply, E_perm, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact hswap_mat i j.val
      have hscale_elim : listToMatrix m w newRows =
        E_elim * (E_scale * listToMatrix m w swapped) := by
        ext i j
        have hES : ∀ k : Fin m, (E_scale * listToMatrix m w swapped) k j =
            (if k.val = pRow then invVal else 1) * matGet swapped k.val j.val := by
          intro k
          simp [E_scale, Matrix.diagonal_mul, listToMatrix]
        rw [listToMatrix, Matrix.of_apply, hnew_mat i j.val j.isLt, Matrix.mul_apply]
        by_cases hi : i.val = pRow
        · simp only [hi, ↓reduceIte]
          have hsum : ∑ k : Fin m, E_elim i k * (E_scale * listToMatrix m w swapped) k j =
              (E_scale * listToMatrix m w swapped) i j := by
            rw [Finset.sum_eq_single i]
            · simp [E_elim]
            · intro k _ hki
              have hne : k.val ≠ pRow := fun hk => hki (Fin.ext (hk.trans hi.symm))
              simp [E_elim, Ne.symm hki, hne]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hsum, hES i]
          simp only [hi, ↓reduceIte]
        · simp only [hi, ↓reduceIte]
          let pFin : Fin m := ⟨pRow, hpRow_lt⟩
          have hip : i ≠ pFin := fun h => hi (congrArg Fin.val h)
          have hsum : ∑ k : Fin m, E_elim i k * (E_scale * listToMatrix m w swapped) k j =
              (E_scale * listToMatrix m w swapped) i j +
              (-matGet swapped i.val col) * (E_scale * listToMatrix m w swapped) pFin j := by
            rw [← Finset.sum_subset (Finset.subset_univ {i, pFin}) (fun k _ hk => ?_),
              Finset.sum_pair hip]
            · simp [E_elim, hip, pFin]
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              have hne : k.val ≠ pRow := fun h => hk.2 (Fin.ext h)
              simp [E_elim, Ne.symm hk.1, hne]
          rw [hsum, hES i, hES pFin]
          simp only [hi, ↓reduceIte, one_mul, pFin]
          ring
      rw [hscale_elim, hperm_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have hL_det : IsUnit L.det := by
      have h1 : IsUnit E_perm.det := by
        have hinv : E_perm * E_perm = 1 := by
          ext i j
          simp only [Matrix.mul_apply, E_perm, Matrix.of_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
          rw [Equiv.swap_apply_self]
        have hd := congrArg Matrix.det hinv
        rw [Matrix.det_mul, Matrix.det_one] at hd
        exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd)
      have h2 : IsUnit E_scale.det := by
        rw [Matrix.det_diagonal]
        refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
        split_ifs
        · exact inv_ne_zero hpiv_nz
        · exact one_ne_zero
      have h3 : IsUnit E_elim.det := by
        let E_elim_inv : Matrix (Fin m) (Fin m) E :=
          Matrix.of fun i j =>
            if i = j then 1 else if j.val = pRow then matGet swapped i.val col else 0
        have hmul : E_elim * E_elim_inv = 1 := by
          ext i j
          let pFin : Fin m := ⟨pRow, hpRow_lt⟩
          rw [Matrix.mul_apply, Matrix.one_apply]
          by_cases hi : i = pFin
          · subst hi
            rw [Finset.sum_eq_single pFin]
            · by_cases hj : pFin = j
              · subst hj; simp [E_elim, E_elim_inv]
              · have hne : j.val ≠ pRow := fun h => hj (Fin.ext h.symm)
                simp [E_elim, E_elim_inv, hj, hne]
            · intro k _ hkp
              have hne : k.val ≠ pRow := fun h => hkp (Fin.ext h)
              simp [E_elim, Ne.symm hkp, hne]
            · intro h; exact absurd (Finset.mem_univ pFin) h
          · rw [← Finset.sum_subset (Finset.subset_univ {i, pFin}) (fun k _ hk => ?_),
              Finset.sum_pair hi]
            · by_cases hij : i = j
              · subst hij
                have hne : i.val ≠ pRow := fun h => hi (Fin.ext h)
                simp [E_elim, E_elim_inv, hi, Ne.symm hi, hne, pFin]
              · by_cases hjp : j = pFin
                · subst hjp; simp [E_elim, E_elim_inv, hi, pFin]
                · have hne : j.val ≠ pRow := fun h => hjp (Fin.ext h)
                  simp [E_elim, E_elim_inv, hi, hij, Ne.symm hjp, hne, pFin]
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              have hne : k.val ≠ pRow := fun h => hk.2 (Fin.ext h)
              simp [E_elim, Ne.symm hk.1, hne]
        have hd := congrArg Matrix.det hmul
        rw [Matrix.det_mul, Matrix.det_one] at hd
        exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd)
      rw [Matrix.det_mul, Matrix.det_mul]
      exact h3.mul (h2.mul h1)
    -- Now verify `IsPartialRREF m w (col + 1) (pivCols ++ [col]) newRows`!
    have hsw_zero_below : ∀ r : ℕ, pRow ≤ r → r < m → ∀ c : ℕ, c < col →
      matGet swapped r c = 0 := by
      intro r hr hrm c hc
      rw [hswap_mat ⟨r, hrm⟩ c]
      have hge : pRow ≤ (σ ⟨r, hrm⟩).val := by
        by_cases h1 : r = pRow
        · have : (⟨r, hrm⟩ : Fin m) = ⟨pRow, hpRow_lt⟩ := Fin.ext h1
          rw [this, Equiv.swap_apply_left]; exact hp_ge
        · by_cases h2 : r = p.2
          · have : (⟨r, hrm⟩ : Fin m) = ⟨p.2, hp2_lt⟩ := Fin.ext h2
            rw [this, Equiv.swap_apply_right]
          · have hne1 : (⟨r, hrm⟩ : Fin m) ≠ ⟨pRow, hpRow_lt⟩ := fun h => h1 (congrArg Fin.val h)
            have hne2 : (⟨r, hrm⟩ : Fin m) ≠ ⟨p.2, hp2_lt⟩ := fun h => h2 (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; exact hr
      exact hzero_below _ hge (σ ⟨r, hrm⟩).isLt c hc
    have hsw_above : ∀ r : ℕ, r < pRow → ∀ c : ℕ, matGet swapped r c = matGet rows r c := by
      intro r hr c
      have hrm : r < m := hr.trans hpRow_lt
      rw [hswap_mat ⟨r, hrm⟩ c]
      have hne1 : (⟨r, hrm⟩ : Fin m) ≠ ⟨pRow, hpRow_lt⟩ := fun h => by
        have hv : r = pRow := congrArg Fin.val h
        omega
      have hne2 : (⟨r, hrm⟩ : Fin m) ≠ ⟨p.2, hp2_lt⟩ := fun h => by
        have hv : r = p.2 := congrArg Fin.val h
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    refine ⟨⟨⟨hnew_len, hnew_rowlen⟩, by simp; omega, ?_, ?_, ?_, ?_⟩, L, hL_det, hL_mul⟩
    · rw [List.pairwise_append]
      exact ⟨hpair, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact hplt a ha⟩
    · intro c hc
      rcases List.mem_append.mp hc with hc' | hc'
      · exact (hplt c hc').trans (Nat.lt_succ_self _)
      · rw [List.mem_singleton.mp hc']; exact Nat.lt_succ_self _
    · intro r hr
      simp only [List.length_append, List.length_singleton] at hr
      by_cases hrold : r < pRow
      · have hget_p : (pivCols ++ [col])[r] = pivCols[r] := List.getElem_append_left hrold
        have hpc_lt : pivCols[r] < col := hplt _ (List.getElem_mem _)
        have hpc_w : pivCols[r] < w := hpc_lt.trans hcol
        have hp_sw0 : matGet swapped pRow (pivCols[r]) = 0 :=
          hsw_zero_below pRow le_rfl hpRow_lt _ hpc_lt
        rw [hget_p]
        refine ⟨?_, ?_, ?_⟩
        · rw [hnew_mat ⟨r, hrold.trans hpRow_lt⟩ _ hpc_w]
          simp only [Nat.ne_of_lt hrold, ↓reduceIte, hp_sw0, mul_zero, sub_zero, hsw_above r hrold]
          exact (hpiv_props r hrold).1
        · intro r' hr'm hr'ne
          rw [hnew_mat ⟨r', hr'm⟩ _ hpc_w]
          split_ifs with hr'p
          · rw [hp_sw0, mul_zero]
          · rw [hp_sw0, mul_zero, mul_zero, sub_zero]
            by_cases hr'old : r' < pRow
            · rw [hsw_above r' hr'old]; exact (hpiv_props r hrold).2.1 r' hr'm hr'ne
            · exact hsw_zero_below r' (Nat.le_of_not_lt hr'old) hr'm _ hpc_lt
        · intro c hc
          have hcw : c < w := (hc.trans hpc_lt).trans hcol
          rw [hnew_mat ⟨r, hrold.trans hpRow_lt⟩ c hcw]
          simp only [Nat.ne_of_lt hrold, ↓reduceIte,
            hsw_zero_below pRow le_rfl hpRow_lt c (hc.trans hpc_lt), mul_zero, sub_zero,
            hsw_above r hrold]
          exact (hpiv_props r hrold).2.2 c hc
      · have hr_eq : r = pRow := by omega
        subst hr_eq
        have hget_p : (pivCols ++ [col])[pRow] = col := by simp [pRow]
        rw [hget_p]
        refine ⟨?_, ?_, ?_⟩
        · rw [hnew_mat ⟨pRow, hpRow_lt⟩ col hcol]
          simp only [↓reduceIte]
          exact inv_mul_cancel₀ hpiv_nz
        · intro r' hr'm hr'ne
          rw [hnew_mat ⟨r', hr'm⟩ col hcol]
          simp only [hr'ne, ↓reduceIte]
          have h1 : invVal * matGet swapped pRow col = 1 := inv_mul_cancel₀ hpiv_nz
          rw [h1, mul_one, sub_self]
        · intro c hc
          rw [hnew_mat ⟨pRow, hpRow_lt⟩ c (hc.trans hcol)]
          simp only [↓reduceIte, hsw_zero_below pRow le_rfl hpRow_lt c hc, mul_zero]
    · intro r hr hrm c hc
      simp only [List.length_append, List.length_singleton] at hr
      rw [hnew_mat ⟨r, hrm⟩ c (hc.trans_le (by omega : col + 1 ≤ w))]
      have hne_rp : r ≠ pRow := by omega
      simp only [hne_rp, ↓reduceIte]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc) with hlt | hceq
      · rw [hsw_zero_below r (by omega) hrm c hlt, hsw_zero_below pRow le_rfl hpRow_lt c hlt]
        ring
      · rw [hceq]
        have h1 : invVal * matGet swapped pRow col = 1 := inv_mul_cancel₀ hpiv_nz
        rw [h1, mul_one, sub_self]

/-- Full Gauss–Jordan specification across columns `0..n-1`. -/
theorem gaussJordan_spec {E : Type*} [Field E] [DecidableEq E] {m w n : ℕ} (hn : n ≤ w)
    {rows : List (List E)} (hdim : MatDims m w rows) :
    let res := gaussJordan n rows
    IsPartialRREF m w n res.1 res.2 ∧
      ∃ L : Matrix (Fin m) (Fin m) E, IsUnit L.det ∧
        listToMatrix m w res.2 = L * listToMatrix m w rows := by
  induction n with
  | zero =>
    refine ⟨⟨hdim, Nat.zero_le m, List.Pairwise.nil, by simp [gaussJordan],
      fun r hr => by simp [gaussJordan] at hr,
      fun _ _ _ c hc => by omega⟩, 1, by simp, by simp [gaussJordan, Matrix.one_mul]⟩
  | succ k ih =>
    have hk : k ≤ w := by omega
    obtain ⟨hR, L₁, hL₁det, hL₁mul⟩ := ih hk
    have hfold : gaussJordan (k + 1) rows = gjStep (gaussJordan k rows) k := by
      simp [gaussJordan, List.range_succ]
    rw [hfold]
    obtain ⟨hR', L₂, hL₂det, hL₂mul⟩ := gjStep_spec (by omega : k < w) hR
    refine ⟨hR', L₂ * L₁, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact hL₂det.mul hL₁det
    · rw [hL₂mul, hL₁mul, Matrix.mul_assoc]

/-! ### 2. Derived Linear Algebra Routines: `kernelBasis`, `extendToBasis`, `invertMatrix` -/

/-- Find the row index of a pivot column `c` in `pivCols`, if any. -/
@[expose] def pivotRowOf (pivCols : List ℕ) (c : ℕ) : Option ℕ :=
  (pivCols.zipIdx.find? fun p => decide (p.1 = c)).map Prod.snd

/-- Construct a basis of the kernel `{x : Fin n → E | A *ᵥ x = 0}` from Gauss–Jordan RREF. -/
@[expose] def kernelBasis {E : Type*} [Field E] [DecidableEq E] (n : ℕ) (rows : List (List E)) :
    List (List E) :=
  let res := gaussJordan n rows
  let pivCols := res.1
  let rref := res.2
  let freeCols := (List.range n).filter fun f => !pivCols.contains f
  freeCols.map fun f =>
    (List.range n).map fun j =>
      if j = f then 1
      else match pivotRowOf pivCols j with
        | some r => -(matGet rref r f)
        | none => 0

/-- Exact specification of `kernelBasis`: every returned vector has length `n`, lies in `ker A`,
the vectors are linearly independent, and they span `ker A`! -/
theorem kernelBasis_spec {E : Type*} [Field E] [DecidableEq E] {m n : ℕ}
    {rows : List (List E)} (hdim : MatDims m n rows) :
    let K := kernelBasis n rows
    let A := listToMatrix m n rows
    (∀ w ∈ K, w.length = n) ∧
    (∀ w ∈ K, A *ᵥ (fun j : Fin n => w.getD j.val 0) = 0) ∧
    LinearIndependent E (fun (idx : Fin K.length) (j : Fin n) => (K.get idx).getD j.val 0) ∧
    ∀ x : Fin n → E, A *ᵥ x = 0 →
      ∃ c : Fin K.length →
        E, ∀ j : Fin n, x j = ∑ idx : Fin K.length, c idx * (K.get idx).getD j.val 0 := by
  obtain ⟨hR, L, hLdet, hLmul⟩ := gaussJordan_spec (n := n) le_rfl hdim
  obtain ⟨⟨hrm, hrw⟩, hplen, hpair, hplt, hpiv_props, hzero_below⟩ := hR
  set res := gaussJordan n rows
  set pivCols := res.1
  set rref := res.2
  set freeCols := (List.range n).filter fun f => !pivCols.contains f
  have hpiv_nodup : pivCols.Nodup := hpair.imp fun h => ne_of_lt h
  have hpivRow_some : ∀ (j r : ℕ), pivotRowOf pivCols j = some r ↔
      ∃ hr : r < pivCols.length, pivCols[r] = j := by
    intro j r
    unfold pivotRowOf
    constructor
    · intro h
      obtain ⟨p, hp_find, rfl⟩ := Option.map_eq_some_iff.mp h
      have hp_mem := List.mem_of_find?_eq_some hp_find
      have hp_eq : p.1 = j := by simpa using List.find?_some hp_find
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_mem
      simp only [List.length_zipIdx] at hidx_lt
      simp only [List.getElem_zipIdx, zero_add] at hidx_eq
      have h1 : p.1 = pivCols[idx]'hidx_lt := (congrArg Prod.fst hidx_eq).symm
      have h2 : p.2 = idx := (congrArg Prod.snd hidx_eq).symm
      refine ⟨h2 ▸ hidx_lt, ?_⟩
      simpa [h2, ← h1] using hp_eq
    · rintro ⟨hr, heq⟩
      cases hfind : pivCols.zipIdx.find? (fun p => decide (p.1 = j)) with
      | none =>
        exfalso
        have hmem : (pivCols[r], r) ∈ pivCols.zipIdx := by
          rw [List.mem_iff_getElem]; exact ⟨r, by simp [hr], by simp⟩
        have hf := List.find?_eq_none.mp hfind _ hmem
        simp [heq] at hf
      | some p =>
        simp only [Option.map_some, Option.some.injEq]
        have hp_mem := List.mem_of_find?_eq_some hfind
        have hp_eq : p.1 = j := by simpa using List.find?_some hfind
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp_mem
        simp only [List.length_zipIdx] at hidx_lt
        simp only [List.getElem_zipIdx, zero_add] at hidx_eq
        have h1 : p.1 = pivCols[idx]'hidx_lt := (congrArg Prod.fst hidx_eq).symm
        have h2 : p.2 = idx := (congrArg Prod.snd hidx_eq).symm
        have hidx_eq_r : idx = r :=
          (List.Nodup.getElem_inj_iff hpiv_nodup).mp (by rw [← h1, hp_eq, heq])
        exact h2.trans hidx_eq_r
  have hpivRow_none : ∀ j : ℕ, pivotRowOf pivCols j = none ↔ j ∉ pivCols := by
    intro j
    constructor
    · intro h hmem
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
      have hs := (hpivRow_some j r).mpr ⟨hr, hget⟩
      rw [h] at hs; cases hs
    · intro hnmem
      cases h : pivotRowOf pivCols j with
      | none => rfl
      | some r =>
        obtain ⟨hr, hget⟩ := (hpivRow_some j r).mp h
        exact absurd (hget ▸ List.getElem_mem hr) hnmem
  -- Helper: the `j`-th entry of the basis vector attached to free column `f`.
  let vecOf (f : ℕ) : List E :=
    (List.range n).map fun j =>
      if j = f then 1
      else match pivotRowOf pivCols j with
        | some r => -(matGet rref r f)
        | none => 0
  have hvec_len : ∀ f, (vecOf f).length = n := fun f => by simp [vecOf]
  have hvec_get : ∀ f (j : Fin n), (vecOf f).getD j.val 0 =
      if j.val = f then 1
      else match pivotRowOf pivCols j.val with
        | some r => -(matGet rref r f)
        | none => 0 := by
    intro f j
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hvec_len]; exact j.isLt),
      Option.getD_some]
    simp [vecOf]
  have hfree_not_piv : ∀ f ∈ freeCols, f < n ∧ f ∉ pivCols := by
    intro f hf
    simp only [freeCols, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hf
    exact ⟨hf.1, fun hmem => by rw [List.contains_iff_mem.mpr hmem] at hf; cases hf.2⟩
  -- Invertibility of `L`: `A *ᵥ x = 0 ↔ listToMatrix m n rref *ᵥ x = 0`.
  have hker_iff : ∀ x : Fin n → E,
      listToMatrix m n rows *ᵥ x = 0 ↔ listToMatrix m n rref *ᵥ x = 0 := by
    intro x
    rw [hLmul, ← Matrix.mulVec_mulVec]
    constructor
    · intro hx; rw [hx, Matrix.mulVec_zero]
    · intro hLx
      have hLinv := congrArg (L⁻¹ *ᵥ ·) hLx
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hLdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hLinv
      exact hLinv
  -- For any `f ∈ freeCols`, `vecOf f ∈ ker R = ker A`.
  have hvec_ker : ∀ f ∈ freeCols,
    listToMatrix m n rref *ᵥ (fun j : Fin n => (vecOf f).getD j.val 0) = 0 := by
    intro f hf
    obtain ⟨hfn, hf_not_piv⟩ := hfree_not_piv f hf
    ext i
    simp only [Matrix.mulVec, dotProduct, listToMatrix, Matrix.of_apply, Pi.zero_apply]
    by_cases hi : i.val < pivCols.length
    · -- Row `i` has `1` at `pivCols[i]`, `0` at all other pivot columns, and `vecOf f` is nonzero
      -- only at `f` and pivot columns!
      let pf : Fin n := ⟨pivCols[i.val], hplt _ (List.getElem_mem hi)⟩
      let ff : Fin n := ⟨f, hfn⟩
      have hne_pf_ff : pf ≠ ff := fun h => by
        have hEq : pivCols[i.val] = f := congrArg Fin.val h
        exact hf_not_piv (hEq ▸ List.getElem_mem hi)
      rw [← Finset.sum_subset (Finset.subset_univ {pf, ff}) (fun j _ hj => ?_),
        Finset.sum_pair hne_pf_ff]
      · have h1 : (vecOf f).getD pf.val 0 = -(matGet rref i.val f) := by
          have hne_pf : pf.val ≠ f := fun h => hne_pf_ff (Fin.ext h)
          rw [hvec_get f pf]
          simp only [hne_pf, ↓reduceIte, (hpivRow_some pf.val i.val).mpr ⟨hi, rfl⟩]
        have h2 : (vecOf f).getD ff.val 0 = 1 := by rw [hvec_get f ff]; simp only [ff, ↓reduceIte]
        rw [h1, h2, (hpiv_props i.val hi).1]
        ring
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hne_jf : j.val ≠ f := fun h => hj.2 (Fin.ext h)
        rw [hvec_get f j]
        simp only [hne_jf, ↓reduceIte]
        cases hpj : pivotRowOf pivCols j.val with
        | none => simp
        | some r =>
          obtain ⟨hr, hget⟩ := (hpivRow_some j.val r).mp hpj
          have hri : r ≠ i.val := fun h => by
            subst h
            exact hj.1 (Fin.ext hget.symm)
          have h0 := (hpiv_props r hr).2.1 i.val i.isLt (Ne.symm hri)
          rw [hget] at h0
          rw [h0, zero_mul]
    · -- Row `i ≥ pivCols.length` is identically zero!
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hzero_below i.val (Nat.le_of_not_lt hi) i.isLt j.val j.isLt, zero_mul]
  have hK_eq : kernelBasis n rows = freeCols.map vecOf := rfl
  have hK_len : (kernelBasis n rows).length = freeCols.length := by
    rw [hK_eq, List.length_map]
  have hk_eq : ∀ k : Fin (kernelBasis n rows).length,
      (kernelBasis n rows).get k = vecOf (freeCols[k.val]'(hK_len ▸ k.isLt)) := fun k => by
    simp only [List.get_eq_getElem, hK_eq, List.getElem_map]
  have hfree_nodup : freeCols.Nodup := (List.nodup_range).filter _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hw
    exact hvec_len f
  · intro w hw
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hw
    exact (hker_iff _).mpr (hvec_ker f hf)
  · -- Linear independence: evaluate at free column `freeCols[idx]`!
    refine Fintype.linearIndependent_iff.mpr fun g hg idx => ?_
    let f : ℕ := freeCols[idx.val]'(hK_len ▸ idx.isLt)
    have hf_mem : f ∈ freeCols := List.getElem_mem _
    obtain ⟨hfn, hf_not_piv⟩ := hfree_not_piv f hf_mem
    have hval := congrFun hg ⟨f, hfn⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    have hget_idx : ∀ k : Fin (kernelBasis n rows).length,
        ((kernelBasis n rows).get k).getD f 0 = if k = idx then 1 else 0 := by
      intro k
      rw [hk_eq k, hvec_get _ ⟨f, hfn⟩]
      by_cases hki : k = idx
      · subst hki; simp [f]
      · have hne : f ≠ freeCols[k.val]'(hK_len ▸ k.isLt) := fun h =>
          hki (Fin.ext ((List.Nodup.getElem_inj_iff hfree_nodup).mp h.symm))
        simp only [hne, ↓reduceIte, (hpivRow_none f).mpr hf_not_piv, hki]
    simp_rw [hget_idx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      at hval
    exact hval
  · -- Spanning: take `c idx = x (freeCols[idx])`!
    intro x hx
    have hRx : listToMatrix m n rref *ᵥ x = 0 := (hker_iff x).mp hx
    let c : Fin (kernelBasis n rows).length → E := fun idx =>
      x ⟨freeCols[idx.val]'(hK_len ▸ idx.isLt),
        (hfree_not_piv _ (List.getElem_mem _)).1⟩
    refine ⟨c, fun j => ?_⟩
    let y : Fin n → E := fun j =>
      x j - ∑ idx : Fin (kernelBasis n rows).length,
        c idx * ((kernelBasis n rows).get idx).getD j.val 0
    have hy_free : ∀ f ∈ freeCols, ∀ hfn : f < n, y ⟨f, hfn⟩ = 0 := by
      intro f hf hfn
      obtain ⟨idx0, hidx0_lt, hidx0_eq⟩ := List.mem_iff_getElem.mp hf
      let idx : Fin (kernelBasis n rows).length := ⟨idx0, hK_len.symm ▸ hidx0_lt⟩
      have hf_not_piv := (hfree_not_piv f hf).2
      have hterm : ∀ k : Fin (kernelBasis n rows).length,
          ((kernelBasis n rows).get k).getD f 0 = if k = idx then 1 else 0 := by
        intro k
        rw [hk_eq k, hvec_get _ ⟨f, hfn⟩]
        by_cases hki : k = idx
        · subst hki; simp [idx, hidx0_eq]
        · have hne : f ≠ freeCols[k.val]'(hK_len ▸ k.isLt) := fun h =>
            hki (Fin.ext ((List.Nodup.getElem_inj_iff hfree_nodup).mp (hidx0_eq.trans h)).symm)
          simp only [hne, ↓reduceIte, (hpivRow_none f).mpr hf_not_piv, hki]
      simp only [y, hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, c, idx, hidx0_eq, sub_self]
    have hy_ker : listToMatrix m n rref *ᵥ y = 0 := by
      have hy_vec : y = x - ∑ idx : Fin (kernelBasis n rows).length,
          c idx • (fun j : Fin n => ((kernelBasis n rows).get idx).getD j.val 0) := by
        ext k; simp [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy_vec, Matrix.mulVec_sub, hRx, zero_sub, neg_eq_zero, Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun idx _ => ?_
      rw [Matrix.mulVec_smul, hk_eq idx, hvec_ker _ (List.getElem_mem _), smul_zero]
    -- Now check `y j = 0`!
    have hyj : y j = 0 := by
      by_cases hjp : j.val ∈ pivCols
      · obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hjp
        have hrow := congrFun hy_ker ⟨r, hr.trans_le hplen⟩
        simp only [Matrix.mulVec, dotProduct, listToMatrix, Matrix.of_apply, Pi.zero_apply] at hrow
        rw [Finset.sum_eq_single j] at hrow
        · rw [← hget, (hpiv_props r hr).1, one_mul] at hrow; exact hrow
        · intro k _ hkj
          by_cases hkp : k.val ∈ pivCols
          · obtain ⟨r', hr', hget'⟩ := List.mem_iff_getElem.mp hkp
            have hrr' : r ≠ r' := fun h => by
              subst h
              exact hkj (Fin.ext (hget'.symm.trans hget))
            have h0 := (hpiv_props r' hr').2.1 r (hr.trans_le hplen) hrr'
            rw [hget'] at h0; rw [h0, zero_mul]
          · have hkfree : k.val ∈ freeCols := by
              simp [freeCols, List.mem_filter, List.mem_range, k.isLt, hkp]
            rw [hy_free k.val hkfree k.isLt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      · have hjfree : j.val ∈ freeCols := by
          simp [freeCols, List.mem_filter, List.mem_range, j.isLt, hjp]
        exact hy_free j.val hjfree j.isLt
    exact sub_eq_zero.mp hyj

/-- Identity matrix of size `D × D` encoded as `List (List E)`. -/
@[expose] def identityMatList (E : Type*) [Zero E] [One E] (D : ℕ) : List (List E) :=
  (List.range D).map fun i => (List.range D).map fun j => if i = j then 1 else 0

theorem matDims_identityMatList (E : Type*) [Zero E] [One E] (D : ℕ) :
    MatDims D D (identityMatList E D) := by
  refine ⟨by simp [identityMatList], fun r hr => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  simp

theorem listToMatrix_identityMatList (E : Type*) [Zero E] [One E] (D : ℕ) :
    listToMatrix D D (identityMatList E D) = 1 := by
  ext i j
  simp only [listToMatrix, Matrix.of_apply, identityMatList, Matrix.one_apply]
  rw [matGet_of_lt _ (by simp [i.isLt]) (by simp [j.isLt])]
  simp [Fin.ext_iff]

/-- Extend the row space of a list of vectors of length `D` to a `D × D` invertible matrix `C`
whose top `r` rows are the nonzero RREF rows of `rows` (hence a basis of `rowSpan rows`), and
whose remaining `D - r` rows are standard basis vectors on the non-pivot columns.
Returns `(r, C)`. -/
@[expose] def extendToBasis {E : Type*} [Field E] [DecidableEq E] (D : ℕ) (rows : List (List E)) :
    ℕ × List (List E) :=
  let res := gaussJordan D rows
  let pivCols := res.1
  let r := pivCols.length
  let topRows := res.2.take r
  let freeCols := (List.range D).filter fun f => !pivCols.contains f
  let botRows := freeCols.map fun f => (List.range D).map fun j => if j = f then (1 : E) else 0
  (r, topRows ++ botRows)

/-- Exact specification of `extendToBasis D rows`: `r ≤ D`, `C` has dims `D × D`, `IsUnit C.det`,
every top row (`i < r`) is an `E`-linear combination of `rows`, and every row of `rows` is an
`E`-linear combination of the top `r` rows of `C`. -/
theorem extendToBasis_spec {E : Type*} [Field E] [DecidableEq E] {m D : ℕ}
    {rows : List (List E)} (hdim : MatDims m D rows) :
    let out := extendToBasis D rows
    let r := out.1
    let C := listToMatrix D D out.2
    r ≤ D ∧ MatDims D D out.2 ∧ IsUnit C.det ∧
    (∀ i : Fin D, i.val < r → ∃ coeff : Fin m → E,
      ∀ j : Fin D, C i j = ∑ k : Fin m, coeff k * matGet rows k.val j.val) ∧
    (∀ k : Fin m, ∃ coeff : Fin D → E,
      (∀ i : Fin D, r ≤ i.val → coeff i = 0) ∧
      ∀ j : Fin D, matGet rows k.val j.val = ∑ i : Fin D, coeff i * C i j) := by
  obtain ⟨hR, L, hLdet, hLmul⟩ := gaussJordan_spec (n := D) le_rfl hdim
  obtain ⟨⟨hrm, hrw⟩, hplen, hpair, hplt, hpiv_props, hzero_below⟩ := hR
  set res := gaussJordan D rows
  set pivCols := res.1
  set rref := res.2
  set r := pivCols.length
  set freeCols := (List.range D).filter fun f => !pivCols.contains f
  set topRows := rref.take r
  set botRows : List (List E) :=
    freeCols.map fun f => (List.range D).map fun j => if j = f then (1 : E) else 0
  have hpiv_nodup : pivCols.Nodup := hpair.imp fun h => ne_of_lt h
  have hr_le_D : r ≤ D := by
    have hsub : pivCols.toFinset ⊆ Finset.range D := fun c hc =>
      Finset.mem_range.mpr (hplt c (List.mem_toFinset.mp hc))
    have h1 : pivCols.toFinset.card ≤ D := by simpa using Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hpiv_nodup] at h1
  have hfree_len : freeCols.length = D - r := by
    have hpart : ((List.range D).filter fun f => pivCols.contains f).length +
        freeCols.length = D := by
      simpa [freeCols] using length_filter_add_not (List.range D) (fun f => pivCols.contains f)
    have hp_len : ((List.range D).filter fun f => pivCols.contains f).length = r := by
      have hnd : ((List.range D).filter fun f => pivCols.contains f).Nodup :=
        List.nodup_range.filter _
      rw [← List.toFinset_card_of_nodup hnd, show r = pivCols.length from rfl,
        ← List.toFinset_card_of_nodup hpiv_nodup]
      congr 1
      ext c
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.contains_iff_mem]
      exact ⟨fun h => h.2, fun hc => ⟨hplt c hc, hc⟩⟩
    omega
  have htop_len : topRows.length = r := List.length_take_of_le (hrm.symm ▸ hplen)
  have hbot_len : botRows.length = D - r := by simp [botRows, hfree_len]
  have hC_len : (topRows ++ botRows).length = D := by simp [htop_len, hbot_len]; omega
  have hC_rowlen : ∀ row ∈ topRows ++ botRows, row.length = D := by
    intro row hrow
    rcases List.mem_append.mp hrow with h1 | h2
    · exact hrw row (List.mem_of_mem_take h1)
    · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h2; simp
  have hC_top : ∀ i : Fin D, i.val < r → ∀ j : Fin D,
      matGet (topRows ++ botRows) i.val j.val = matGet rref i.val j.val := by
    intro i hi j
    have h1 : (topRows ++ botRows)[i.val]'(by rw [hC_len]; exact i.isLt) =
        rref[i.val]'(by rw [hrm]; exact hi.trans_le hplen) := by
      rw [List.getElem_append_left (by rw [htop_len]; exact hi)]
      simp [topRows]
    rw [matGet, matGet, getD_of_lt (topRows ++ botRows) [] (by rw [hC_len]; exact i.isLt),
      getD_of_lt rref [] (by rw [hrm]; exact hi.trans_le hplen), h1]
  have hC_bot : ∀ (i : Fin D) (hi : r ≤ i.val) (j : Fin D),
      matGet (topRows ++ botRows) i.val j.val =
        if j.val = freeCols[i.val - r]'(by
          have := i.isLt; rw [hfree_len]; omega) then 1 else 0 := by
    intro i hi j
    have hiD : i.val < D := i.isLt
    have hge : topRows.length ≤ i.val := by rw [htop_len]; exact hi
    have h1 : (topRows ++ botRows)[i.val]'(by rw [hC_len]; exact i.isLt) =
        botRows[i.val - r]'(by rw [hbot_len]; omega) := by
      rw [List.getElem_append_right hge]
      simp [htop_len]
    rw [matGet, getD_of_lt (topRows ++ botRows) [] (by rw [hC_len]; exact i.isLt), h1]
    simp only [botRows, List.getElem_map]
    rw [getD_of_lt _ 0 (by simp [j.isLt]), List.getElem_map, List.getElem_range]
  -- Invertibility of `C`: show `v ᵥ* C = 0 → v = 0`.
  have hC_det : IsUnit (listToMatrix D D (topRows ++ botRows)).det := by
    have hfree_not_piv : ∀ f ∈ freeCols, f < D ∧ f ∉ pivCols := by
      intro f hf
      simp only [freeCols, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hf
      exact ⟨hf.1, fun hmem => by rw [List.contains_iff_mem.mpr hmem] at hf; cases hf.2⟩
    have hfree_nodup : freeCols.Nodup := List.nodup_range.filter _
    have hker : ∀ v : Fin D → E, v ᵥ* listToMatrix D D (topRows ++ botRows) = 0 → v = 0 := by
      intro v hv
      have hv_top : ∀ i : Fin D, i.val < r → v i = 0 := by
        intro i hi
        let pj : Fin D := ⟨pivCols[i.val], hplt _ (List.getElem_mem hi)⟩
        have hcol := congrFun hv pj
        simp only [Matrix.vecMul, dotProduct, listToMatrix, Matrix.of_apply, Pi.zero_apply] at hcol
        rw [Finset.sum_eq_single i] at hcol
        · rw [hC_top i hi pj, (hpiv_props i.val hi).1, mul_one] at hcol
          exact hcol
        · intro k _ hki
          by_cases hkr : k.val < r
          · rw [hC_top k hkr pj,
              (hpiv_props i.val hi).2.1 k.val (hkr.trans_le hplen) (fun h => hki (Fin.ext h)),
              mul_zero]
          · rw [hC_bot k (Nat.le_of_not_lt hkr) pj]
            have hne : pivCols[i.val] ≠ freeCols[k.val - r]'(by rw [hfree_len]; omega) := fun h =>
              (hfree_not_piv _ (List.getElem_mem _)).2 (h ▸ List.getElem_mem hi)
            simp only [pj, hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      ext i
      by_cases hi : i.val < r
      · exact hv_top i hi
      · let f := freeCols[i.val - r]'(by rw [hfree_len]; omega)
        have hfn : f < D := (hfree_not_piv f (List.getElem_mem _)).1
        have hcol := congrFun hv ⟨f, hfn⟩
        simp only [Matrix.vecMul, dotProduct, listToMatrix, Matrix.of_apply, Pi.zero_apply] at hcol
        rw [Finset.sum_eq_single i] at hcol
        · rw [hC_bot i (Nat.le_of_not_lt hi) ⟨f, hfn⟩] at hcol
          simp only [f, ↓reduceIte, mul_one] at hcol
          exact hcol
        · intro k _ hki
          by_cases hkr : k.val < r
          · rw [hv_top k hkr, zero_mul]
          · rw [hC_bot k (Nat.le_of_not_lt hkr) ⟨f, hfn⟩]
            have hne : f ≠ freeCols[k.val - r]'(by rw [hfree_len]; omega) := fun h =>
              hki (Fin.ext (by
                have hidx := (List.Nodup.getElem_inj_iff hfree_nodup).mp h
                omega))
            simp only [hne, ↓reduceIte, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
    refine isUnit_iff_ne_zero.mpr fun hdet0 => ?_
    have hdetT : (listToMatrix D D (topRows ++ botRows)).transpose.det = 0 := by
      rw [Matrix.det_transpose, hdet0]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    exact hv_ne (hker v (by simpa [Matrix.mulVec_transpose] using hv0))
  have hout1 : (extendToBasis D rows).1 = r := rfl
  have hout2 : (extendToBasis D rows).2 = topRows ++ botRows := rfl
  dsimp only
  rw [hout1, hout2]
  refine ⟨hr_le_D, ⟨hC_len, hC_rowlen⟩, hC_det, ?_, ?_⟩
  · intro i hi
    refine ⟨fun k => L ⟨i.val, hi.trans_le hplen⟩ k, fun j => ?_⟩
    simp only [listToMatrix, Matrix.of_apply, hC_top i hi j]
    have hmul := congrFun (congrFun hLmul ⟨i.val, hi.trans_le hplen⟩) j
    simpa [listToMatrix, Matrix.mul_apply] using hmul
  · intro k
    let Linv := L⁻¹
    have hrows_eq : listToMatrix m D rows = Linv * listToMatrix m D rref := by
      rw [hLmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hLdet, Matrix.one_mul]
    refine ⟨fun i => if hi : i.val < r then Linv k ⟨i.val, hi.trans_le hplen⟩ else 0,
      fun i hi => by simp [Nat.not_lt.mpr hi], fun j => ?_⟩
    have hkj := congrFun (congrFun hrows_eq k) j
    simp only [listToMatrix, Matrix.of_apply, Matrix.mul_apply] at hkj ⊢
    rw [hkj]
    have hsplit_m : ∑ i : Fin m, Linv k i * matGet rref i.val j.val =
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => i.val < r),
          Linv k i * matGet rref i.val j.val := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      rw [hzero_below i.val hi i.isLt j.val j.isLt, mul_zero]
    rw [hsplit_m]
    have hsplit_D : ∑ i : Fin D,
        (if hi : i.val < r then Linv k ⟨i.val, hi.trans_le hplen⟩ else 0) *
          matGet (topRows ++ botRows) i.val j.val =
        ∑ i ∈ (Finset.univ : Finset (Fin D)).filter (fun i => i.val < r),
          (if hi : i.val < r then Linv k ⟨i.val, hi.trans_le hplen⟩ else 0) *
            matGet (topRows ++ botRows) i.val j.val := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      simp [Nat.not_lt.mpr hi]
    rw [hsplit_D]
    refine Finset.sum_bij
      (fun (i : Fin m) (hi : i ∈ Finset.univ.filter fun i : Fin m => i.val < r) =>
        (⟨i.val, (Finset.mem_filter.mp hi).2.trans_le hr_le_D⟩ : Fin D)) ?_ ?_ ?_ ?_
    · intro i hi; simp [(Finset.mem_filter.mp hi).2]
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext (congrArg (Fin.val : Fin D → ℕ) hEq : i₁.val = i₂.val)
    · intro i hi
      have hir : i.val < r := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.val, hir.trans_le hplen⟩, by simp [hir], rfl⟩
    · intro i hi
      have hir : i.val < r := (Finset.mem_filter.mp hi).2
      simp only [hir, ↓reduceDIte]
      rw [hC_top ⟨i.val, hir.trans_le hr_le_D⟩ hir j]

/-- Invert a `D × D` matrix via Gauss–Jordan elimination on `[M | I_D]`. -/
@[expose] def invertMatrix {E : Type*} [Field E] [DecidableEq E] (D : ℕ) (M : List (List E)) :
    List (List E) :=
  let aug := M.zipWith (· ++ ·) (identityMatList E D)
  let rref := (gaussJordan D aug).2
  rref.map fun row => row.drop D

/-- Exact specification of `invertMatrix`: when `M` is an invertible `D × D` matrix,
`invertMatrix D M` has dims `D × D` and is its two-sided inverse. -/
theorem invertMatrix_spec {E : Type*} [Field E] [DecidableEq E] {D : ℕ}
    {M : List (List E)} (hdim : MatDims D D M) (hunit : IsUnit (listToMatrix D D M).det) :
    MatDims D D (invertMatrix D M) ∧
    listToMatrix D D M * listToMatrix D D (invertMatrix D M) = 1 ∧
    listToMatrix D D (invertMatrix D M) * listToMatrix D D M = 1 := by
  let aug := M.zipWith (· ++ ·) (identityMatList E D)
  have haug_dim : MatDims D (D + D) aug := by
    have hId := matDims_identityMatList E D
    refine ⟨by simp [aug, hdim.1, hId.1], fun row hrow => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrow
    simp only [aug, List.length_zipWith, hdim.1, hId.1, min_self] at hk
    simp only [aug, List.getElem_zipWith, List.length_append]
    rw [hdim.2 _ (List.getElem_mem _), hId.2 _ (List.getElem_mem _)]
  obtain ⟨hR, L, hLdet, hLmul⟩ := gaussJordan_spec (n := D) (Nat.le_add_right D D) haug_dim
  obtain ⟨⟨hrm, hrw⟩, hplen, hpair, hplt, hpiv_props, hzero_below⟩ := hR
  set res := gaussJordan D aug
  -- Extract left and right `D × D` blocks of `aug` and `res.2`.
  have hleft_aug : ∀ i j : Fin D, matGet aug i.val j.val = matGet M i.val j.val := by
    intro i j
    have hMi_lt : i.val < M.length := by rw [hdim.1]; exact i.isLt
    have hMi : (M[i.val]'hMi_lt).length = D := hdim.2 _ (List.getElem_mem _)
    have haug_lt : i.val < aug.length := by rw [haug_dim.1]; exact i.isLt
    rw [matGet, matGet, getD_of_lt aug [] haug_lt, getD_of_lt M [] hMi_lt]
    simp only [aug, List.getElem_zipWith]
    rw [getD_of_lt _ 0 (by rw [List.length_append, hMi]; omega),
      List.getElem_append_left (by rw [hMi]; exact j.isLt),
      getD_of_lt _ 0 (by rw [hMi]; exact j.isLt)]
  have hright_aug : ∀ i j : Fin D,
      matGet aug i.val (D + j.val) = (1 : Matrix (Fin D) (Fin D) E) i j := by
    intro i j
    have hId := matDims_identityMatList E D
    have hMi_lt : i.val < M.length := by rw [hdim.1]; exact i.isLt
    have hMi : (M[i.val]'hMi_lt).length = D := hdim.2 _ (List.getElem_mem _)
    have hId_lt : i.val < (identityMatList E D).length := by rw [hId.1]; exact i.isLt
    have hId_r : ((identityMatList E D)[i.val]'hId_lt).length = D := hId.2 _ (List.getElem_mem _)
    have haug_lt : i.val < aug.length := by rw [haug_dim.1]; exact i.isLt
    have hIdj := congrFun (congrFun (listToMatrix_identityMatList E D) i) j
    simp only [listToMatrix, Matrix.of_apply] at hIdj
    rw [← hIdj, matGet, matGet, getD_of_lt aug [] haug_lt, getD_of_lt _ [] hId_lt]
    simp only [aug, List.getElem_zipWith]
    rw [getD_of_lt _ 0 (by rw [List.length_append, hMi, hId_r]; omega),
      List.getElem_append_right (by rw [hMi]; omega),
      getD_of_lt _ 0 (by rw [hId_r]; exact j.isLt)]
    simp [hMi]
  have hleft_mul : (Matrix.of fun i j : Fin D => matGet res.2 i.val j.val) =
      L * listToMatrix D D M := by
    ext i j
    have hij := congrFun (congrFun hLmul i) ⟨j.val, j.isLt.trans_le (Nat.le_add_right D D)⟩
    simp only [listToMatrix, Matrix.of_apply, Matrix.mul_apply] at hij ⊢
    rw [hij]
    refine Finset.sum_congr rfl fun k _ => by rw [hleft_aug k j]
  have hright_mul : listToMatrix D D (invertMatrix D M) = L := by
    ext i j
    have hij := congrFun (congrFun hLmul i) ⟨D + j.val, by omega⟩
    simp only [listToMatrix, Matrix.of_apply, Matrix.mul_apply] at hij
    have hget_inv : matGet (invertMatrix D M) i.val j.val = matGet res.2 i.val (D + j.val) := by
      have hri_lt : i.val < res.2.length := by rw [hrm]; exact i.isLt
      have hri : (res.2[i.val]'hri_lt).length = D + D := hrw _ (List.getElem_mem _)
      have hinv_lt : i.val < (invertMatrix D M).length := by
        simp only [invertMatrix, List.length_map]; exact hri_lt
      rw [matGet, matGet, getD_of_lt (invertMatrix D M) [] hinv_lt, getD_of_lt res.2 [] hri_lt]
      simp only [invertMatrix, List.getElem_map]
      rw [getD_of_lt _ 0 (by rw [List.length_drop, hri]; omega), List.getElem_drop,
        getD_of_lt _ 0 (by rw [hri]; omega)]
    simp only [listToMatrix, Matrix.of_apply, hget_inv, hij]
    calc ∑ k : Fin D, L i k * matGet aug k.val (D + j.val)
        = ∑ k : Fin D, L i k * (1 : Matrix (Fin D) (Fin D) E) k j :=
          Finset.sum_congr rfl fun k _ => by rw [hright_aug k j]
      _ = L i j := by simp [Matrix.one_apply]
  have hplen_eq : res.1.length = D := by
    by_contra hne
    have hlt : res.1.length < D := lt_of_le_of_ne hplen hne
    have hrow0 : ∀ j : Fin D, (L * listToMatrix D D M) ⟨res.1.length, hlt⟩ j = 0 := by
      intro j
      rw [← hleft_mul, Matrix.of_apply]
      exact hzero_below res.1.length le_rfl hlt j.val j.isLt
    have hdet0 : (L * listToMatrix D D M).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero ⟨res.1.length, hlt⟩ hrow0
    have hdet_u : IsUnit (L * listToMatrix D D M).det := by
      rw [Matrix.det_mul]; exact hLdet.mul hunit
    exact hdet_u.ne_zero hdet0
  have hpiv_id : ∀ i : ℕ, (hi : i < D) → res.1[i]'(hplen_eq.symm ▸ hi) = i := by
    have hge : ∀ i : ℕ, (hi : i < res.1.length) → i ≤ res.1[i] := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have hlt := List.pairwise_iff_getElem.mp hpair i (i + 1) (by omega) hi (Nat.lt_succ_self i)
        have := ih (by omega)
        omega
    have hle : ∀ i : ℕ, (hi : i < D) → res.1[i]'(hplen_eq.symm ▸ hi) ≤ i := by
      intro i hi
      have hback : ∀ d : ℕ, (hd : d < D) → res.1[D - 1 - d]'(by omega) ≤ D - 1 - d := by
        intro d
        induction d with
        | zero =>
          intro hd
          have := hplt _ (List.getElem_mem (by omega : D - 1 - 0 < res.1.length))
          omega
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have hlt := List.pairwise_iff_getElem.mp hpair (D - 1 - (d + 1)) (D - 1 - d)
            (by omega) (by omega) (by omega)
          omega
      have := hback (D - 1 - i) (by omega)
      have hidx : D - 1 - (D - 1 - i) = i := by omega
      simpa [hidx] using this
    intro i hi
    exact le_antisymm (hle i hi) (hge i (hplen_eq.symm ▸ hi))
  have hLM : L * listToMatrix D D M = 1 := by
    rw [← hleft_mul]
    ext i j
    simp only [Matrix.of_apply, Matrix.one_apply]
    have hpi := hpiv_id j.val j.isLt
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have h1 := (hpiv_props i.val (hplen_eq.symm ▸ i.isLt)).1
      simpa [hpi] using h1
    · simp only [hij, ↓reduceIte]
      have h0 := (hpiv_props j.val (hplen_eq.symm ▸ j.isLt)).2.1 i.val i.isLt
        (fun h => hij (Fin.ext h))
      simpa [hpi] using h0
  have hML : listToMatrix D D M * L = 1 := mul_eq_one_comm.mp hLM
  have hdim_inv : MatDims D D (invertMatrix D M) := by
    refine ⟨by simp [invertMatrix, res, aug, hrm], fun row hrow => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    simp [hrw r hr]
  rw [hright_mul]
  exact ⟨hdim_inv, hML, hLM⟩

/-- Transpose a `k × D` list-encoded matrix to a `D × k` list-encoded matrix. -/
@[expose] def matTranspose {E : Type*} [Zero E] (k D : ℕ) (M : List (List E)) : List (List E) :=
  (List.range D).map fun j => (List.range k).map fun i => matGet M i j

/-- Compute a `D × k` right inverse `R` (`M * R = 1`) of a full-row-rank `k × D` matrix `M`
by running Gauss–Jordan on `[Mᵀ | I_D]` across columns `0..k-1`, taking the first `k` rows of the
right half, and transposing. -/
@[expose] def rightInverse {E : Type*} [Field E] [DecidableEq E] (k D : ℕ) (M : List (List E)) :
    List (List E) :=
  let MT := matTranspose k D M
  let aug := MT.zipWith (· ++ ·) (identityMatList E D)
  let rref := (gaussJordan k aug).2
  let RT := (rref.take k).map fun row => row.drop k
  matTranspose k D RT

/-- Exact specification of `rightInverse`: whenever `M` (`k × D`) has surjective multiplication
`M *ᵥ ·`, `rightInverse k D M` has dims `D × k` and satisfies `M * R = 1`. -/
theorem rightInverse_spec {E : Type*} [Field E] [DecidableEq E] {k D : ℕ}
    {M : List (List E)}
    (hsurj : Function.Surjective (listToMatrix k D M *ᵥ ·)) :
    MatDims D k (rightInverse k D M) ∧
    listToMatrix k D M * listToMatrix D k (rightInverse k D M) = 1 := by
  let MT := matTranspose k D M
  have hMT_dim : MatDims D k MT := by
    refine ⟨by simp [MT, matTranspose], fun row hrow => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrow; simp
  have hMT_mat : listToMatrix D k MT = (listToMatrix k D M).transpose := by
    ext j i
    simp only [listToMatrix, Matrix.of_apply, Matrix.transpose_apply, MT, matTranspose]
    rw [matGet_of_lt _ (by simp [j.isLt]) (by simp [i.isLt])]
    simp
  let aug := MT.zipWith (· ++ ·) (identityMatList E D)
  have haug_dim : MatDims D (k + D) aug := by
    have hId := matDims_identityMatList E D
    refine ⟨by simp [aug, hMT_dim.1, hId.1], fun row hrow => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    simp only [aug, List.length_zipWith, hMT_dim.1, hId.1, min_self] at hi
    simp only [aug, List.getElem_zipWith, List.length_append]
    rw [hMT_dim.2 _ (List.getElem_mem _), hId.2 _ (List.getElem_mem _)]
  obtain ⟨hR, L, hLdet, hLmul⟩ := gaussJordan_spec (n := k) (Nat.le_add_right k D) haug_dim
  obtain ⟨⟨hrm, hrw⟩, hplen, hpair, hplt, hpiv_props, hzero_below⟩ := hR
  set res := gaussJordan k aug
  have hleft_aug : ∀ i : Fin D, ∀ j : Fin k, matGet aug i.val j.val = matGet MT i.val j.val := by
    intro i j
    have hMTi_lt : i.val < MT.length := by rw [hMT_dim.1]; exact i.isLt
    have hMTi : (MT[i.val]'hMTi_lt).length = k := hMT_dim.2 _ (List.getElem_mem _)
    have haug_lt : i.val < aug.length := by rw [haug_dim.1]; exact i.isLt
    rw [matGet, matGet, getD_of_lt aug [] haug_lt, getD_of_lt MT [] hMTi_lt]
    simp only [aug, List.getElem_zipWith]
    rw [getD_of_lt _ 0 (by rw [List.length_append, hMTi]; omega),
      List.getElem_append_left (by rw [hMTi]; exact j.isLt),
      getD_of_lt _ 0 (by rw [hMTi]; exact j.isLt)]
  have hright_aug : ∀ i j : Fin D, matGet aug i.val (k + j.val) =
    (1 : Matrix (Fin D) (Fin D) E) i j := by
    intro i j
    have hId := matDims_identityMatList E D
    have hMTi_lt : i.val < MT.length := by rw [hMT_dim.1]; exact i.isLt
    have hMTi : (MT[i.val]'hMTi_lt).length = k := hMT_dim.2 _ (List.getElem_mem _)
    have hId_lt : i.val < (identityMatList E D).length := by rw [hId.1]; exact i.isLt
    have hId_r : ((identityMatList E D)[i.val]'hId_lt).length = D := hId.2 _ (List.getElem_mem _)
    have haug_lt : i.val < aug.length := by rw [haug_dim.1]; exact i.isLt
    have hIdj := congrFun (congrFun (listToMatrix_identityMatList E D) i) j
    simp only [listToMatrix, Matrix.of_apply] at hIdj
    rw [← hIdj, matGet, matGet, getD_of_lt aug [] haug_lt, getD_of_lt _ [] hId_lt]
    simp only [aug, List.getElem_zipWith]
    rw [getD_of_lt _ 0 (by rw [List.length_append, hMTi, hId_r]; omega),
      List.getElem_append_right (by rw [hMTi]; omega),
      getD_of_lt _ 0 (by rw [hId_r]; exact j.isLt)]
    simp [hMTi]
  have hleft_mul : (Matrix.of fun (i : Fin D) (j : Fin k) => matGet res.2 i.val j.val) =
      L * (listToMatrix k D M).transpose := by
    rw [← hMT_mat]
    ext i j
    have hij := congrFun (congrFun hLmul i) ⟨j.val, j.isLt.trans_le (Nat.le_add_right k D)⟩
    simp only [listToMatrix, Matrix.of_apply, Matrix.mul_apply] at hij ⊢
    rw [hij]
    refine Finset.sum_congr rfl fun t _ => by rw [hleft_aug t j]
  have hright_mul : ∀ i j : Fin D, matGet res.2 i.val (k + j.val) = L i j := by
    intro i j
    have hij := congrFun (congrFun hLmul i) ⟨k + j.val, by omega⟩
    simp only [listToMatrix, Matrix.of_apply, Matrix.mul_apply] at hij
    rw [hij]
    calc ∑ t : Fin D, L i t * matGet aug t.val (k + j.val)
        = ∑ t : Fin D, L i t * (1 : Matrix (Fin D) (Fin D) E) t j :=
          Finset.sum_congr rfl fun t _ => by rw [hright_aug t j]
      _ = L i j := by simp [Matrix.one_apply]
  have hMT_inj : ∀ v : Fin k → E, (listToMatrix k D M).transpose *ᵥ v = 0 → v = 0 := by
    intro v hv
    ext i
    obtain ⟨w, hw⟩ := hsurj (Pi.single i 1)
    have hw' : listToMatrix k D M *ᵥ w = Pi.single i 1 := hw
    have hdot : v ⬝ᵥ (listToMatrix k D M *ᵥ w) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hv, zero_dotProduct]
    rw [hw'] at hdot
    simpa [dotProduct, Pi.single_apply] using hdot
  have hplen_le_k : res.1.length ≤ k := by
    have hnd : res.1.Nodup := hpair.imp fun h => ne_of_lt h
    have hsub : res.1.toFinset ⊆ Finset.range k := fun c hc =>
      Finset.mem_range.mpr (hplt c (List.mem_toFinset.mp hc))
    have h1 := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnd, Finset.card_range] at h1
  have hplen_eq : res.1.length = k := by
    by_contra hne
    have hlt : res.1.length < k := lt_of_le_of_ne hplen_le_k hne
    have hex_f : ∃ f : ℕ, f < k ∧ f ∉ res.1 := by
      by_contra hall
      push Not at hall
      have hsub : Finset.range k ⊆ res.1.toFinset := fun c hc =>
        List.mem_toFinset.mpr (hall c (Finset.mem_range.mp hc))
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_range, List.toFinset_card_of_nodup (hpair.imp fun h => ne_of_lt h)] at h1
      omega
    obtain ⟨f, hfk, hf_not⟩ := hex_f
    let v : Fin k → E := fun j =>
      if j.val = f then 1
      else match pivotRowOf res.1 j.val with
        | some r => -(matGet res.2 r f)
        | none => 0
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨f, hfk⟩
      simp [v] at this
    have hv_ker : (L * (listToMatrix k D M).transpose) *ᵥ v = 0 := by
      rw [← hleft_mul]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      by_cases hi : i.val < res.1.length
      · let pf : Fin k := ⟨res.1[i.val], hplt _ (List.getElem_mem hi)⟩
        let ff : Fin k := ⟨f, hfk⟩
        have hne_pf_ff : pf ≠ ff := fun h => by
          have hEq : res.1[i.val] = f := congrArg Fin.val h
          exact hf_not (hEq ▸ List.getElem_mem hi)
        have hpiv_nd : res.1.Nodup := hpair.imp fun h => ne_of_lt h
        have hpr_iff : ∀ j r, pivotRowOf res.1 j = some r ↔
          ∃ hr : r < res.1.length, res.1[r] = j := by
          intro j r
          unfold pivotRowOf
          constructor
          · intro h
            obtain ⟨p, hpf, rfl⟩ := Option.map_eq_some_iff.mp h
            have hpeq : p.1 = j := by simpa using List.find?_some hpf
            obtain ⟨idx, hlt', heq'⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hpf)
            simp only [List.length_zipIdx] at hlt'
            simp only [List.getElem_zipIdx, zero_add] at heq'
            have h1 : p.1 = res.1[idx]'hlt' := (congrArg Prod.fst heq').symm
            have h2 : p.2 = idx := (congrArg Prod.snd heq').symm
            refine ⟨h2 ▸ hlt', ?_⟩
            simpa [h2, ← h1] using hpeq
          · rintro ⟨hr, heq⟩
            cases hf' : res.1.zipIdx.find? (fun p => decide (p.1 = j)) with
            | none =>
              exfalso
              have hmem : (res.1[r], r) ∈ res.1.zipIdx := by
                rw [List.mem_iff_getElem]; exact ⟨r, by simp [hr], by simp⟩
              have := List.find?_eq_none.mp hf' _ hmem; simp [heq] at this
            | some p =>
              simp only [Option.map_some, Option.some.injEq]
              have hpeq : p.1 = j := by simpa using List.find?_some hf'
              obtain ⟨idx, hlt', heq'⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf')
              simp only [List.length_zipIdx] at hlt'
              simp only [List.getElem_zipIdx, zero_add] at heq'
              have h1 : p.1 = res.1[idx]'hlt' := (congrArg Prod.fst heq').symm
              have h2 : p.2 = idx := (congrArg Prod.snd heq').symm
              exact h2.trans ((List.Nodup.getElem_inj_iff hpiv_nd).mp (by rw [← h1, hpeq, heq]))
        rw [← Finset.sum_subset (Finset.subset_univ {pf, ff}) (fun j _ hj => ?_),
          Finset.sum_pair hne_pf_ff]
        · have h1 : v pf = -(matGet res.2 i.val f) := by
            have hne_pf : pf.val ≠ f := fun h => hne_pf_ff (Fin.ext h)
            simp only [v, hne_pf, ↓reduceIte, (hpr_iff pf.val i.val).mpr ⟨hi, rfl⟩]
          have h2 : v ff = 1 := by simp [v, ff]
          rw [h1, h2, (hpiv_props i.val hi).1]; ring
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have hne_jf : j.val ≠ f := fun h => hj.2 (Fin.ext h)
          simp only [v, hne_jf, ↓reduceIte]
          cases hpj : pivotRowOf res.1 j.val with
          | none => simp only [mul_zero]
          | some r =>
            obtain ⟨hr, hget⟩ := (hpr_iff j.val r).mp hpj
            have hri : r ≠ i.val := fun h => by
              subst h
              exact hj.1 (Fin.ext hget.symm)
            have h0 := (hpiv_props r hr).2.1 i.val i.isLt (Ne.symm hri)
            rw [hget] at h0; rw [h0, zero_mul]
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [hzero_below i.val (Nat.le_of_not_lt hi) i.isLt j.val j.isLt, zero_mul]
    rw [← Matrix.mulVec_mulVec] at hv_ker
    have hMTv : (listToMatrix k D M).transpose *ᵥ v = 0 := by
      have h1 := congrArg (L⁻¹ *ᵥ ·) hv_ker
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L hLdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    exact hv_ne (hMT_inj v hMTv)
  have hk_le_D : k ≤ D := hplen_eq ▸ hplen
  have hpiv_id : ∀ i : ℕ, (hi : i < k) → res.1[i]'(hplen_eq.symm ▸ hi) = i := by
    have hge : ∀ i : ℕ, (hi : i < res.1.length) → i ≤ res.1[i] := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have hlt := List.pairwise_iff_getElem.mp hpair i (i + 1) (by omega) hi (Nat.lt_succ_self i)
        have := ih (by omega); omega
    have hle : ∀ i : ℕ, (hi : i < k) → res.1[i]'(hplen_eq.symm ▸ hi) ≤ i := by
      intro i hi
      have hback : ∀ d : ℕ, (hd : d < k) → res.1[k - 1 - d]'(by omega) ≤ k - 1 - d := by
        intro d
        induction d with
        | zero =>
          intro hd
          have := hplt _ (List.getElem_mem (by omega : k - 1 - 0 < res.1.length))
          omega
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have hlt := List.pairwise_iff_getElem.mp hpair (k - 1 - (d + 1)) (k - 1 - d)
            (by omega) (by omega) (by omega)
          omega
      have := hback (k - 1 - i) (by omega)
      have hidx : k - 1 - (k - 1 - i) = i := by omega
      simpa [hidx] using this
    intro i hi
    exact le_antisymm (hle i hi) (hge i (hplen_eq.symm ▸ hi))
  have hdim_R : MatDims D k (rightInverse k D M) := by
    refine ⟨by simp [rightInverse, matTranspose], fun row hrow => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrow; simp
  refine ⟨hdim_R, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, listToMatrix, Matrix.of_apply]
  have hR_entry : ∀ (t : Fin D) (j : Fin k),
      matGet (rightInverse k D M) t.val j.val = L ⟨j.val, j.isLt.trans_le hk_le_D⟩ t := by
    intro t j
    let RT := (res.2.take k).map fun row => row.drop k
    have hRT_len : RT.length = k := by simp [RT, hrm, hk_le_D]
    have hj_lt : j.val < D := j.isLt.trans_le hk_le_D
    have h1 : matGet (rightInverse k D M) t.val j.val = matGet RT j.val t.val := by
      have hr_eq : rightInverse k D M = matTranspose k D RT := rfl
      rw [hr_eq, matTranspose]
      rw [matGet_of_lt _ (by simp [t.isLt]) (by simp [j.isLt])]
      simp
    rw [h1, ← hright_mul ⟨j.val, hj_lt⟩ t]
    have hres_lt : j.val < res.2.length := by rw [hrm]; exact hj_lt
    have hres_row : (res.2[j.val]'hres_lt).length = k + D := hrw _ (List.getElem_mem _)
    rw [matGet, matGet, getD_of_lt RT [] (by rw [hRT_len]; exact j.isLt),
      getD_of_lt res.2 [] hres_lt]
    simp only [RT, List.getElem_map, List.getElem_take]
    rw [getD_of_lt _ 0 (by rw [List.length_drop, hres_row]; omega), List.getElem_drop,
      getD_of_lt _ 0 (by rw [hres_row]; omega)]
  calc ∑ t : Fin D, matGet M i.val t.val * matGet (rightInverse k D M) t.val j.val
      = ∑ t : Fin D, L ⟨j.val, j.isLt.trans_le hk_le_D⟩ t *
          (listToMatrix k D M).transpose t i := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hR_entry t j, mul_comm]; rfl
    _ = (L * (listToMatrix k D M).transpose) ⟨j.val, j.isLt.trans_le hk_le_D⟩ i := rfl
    _ = matGet res.2 j.val i.val := by rw [← hleft_mul, Matrix.of_apply]
    _ = if i = j then 1 else 0 := by
        have hpi := hpiv_id i.val i.isLt
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          simpa [hpi] using (hpiv_props i.val (hplen_eq.symm ▸ i.isLt)).1
        · simp only [hij, ↓reduceIte]
          have h0 := (hpiv_props i.val (hplen_eq.symm ▸ i.isLt)).2.1 j.val
            (j.isLt.trans_le hk_le_D) (fun h => hij (Fin.ext h.symm))
          simpa [hpi] using h0

end MatrixEncoding

end CslibFrontier.Foundations.LinearAlgebra
