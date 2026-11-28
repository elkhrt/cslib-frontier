/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Diophantine Decider and Modulo-`D` Lattice Basis Correctness

This module defines the linear Diophantine feasibility problem `IntLinearSystemFeasibility`
(`A x = b` over `ℤ`), its executable modulo-`D` lower-triangular Hermite-style decider
`diophantineDecide`, and proves exact algebraic correctness (`diophantineDecide_eq_true_iff`).
The polynomial-time complexity certificate (`intLinearSystemFeasibility_mem_P`) is proved in
`PolyTime`.

## Main definitions

* `IntLinearSystemFeasibility`: integer systems `(A, b)` admitting `x : Fin A.numCols → ℤ`
  with `A.toMatrix *ᵥ x = b`.
* `encIntLinearSystem`: multi-tape binary encoding `encPair IntTable.enc (encList encIntBin)`.
* `xgcdPos`, `linComb`, `reduceStep`, `reduceFrom`, `insertStep`, `flatInsertStep`,
  `insertAllCols`, `diophantineDecide`: executable lattice-basis decider.

## Main results

* `diophantineDecide_eq_true_iff`: `diophantineDecide` decides `IntLinearSystemFeasibility`
  (using `getD_map_range` for indexed list lookups).-/

public section

namespace CslibFrontier.Computability.Complexity.Problems.Diophantine

open Cslib Cslib.LinearAlgebra Cslib.Complexity Turing.MultiTapeTM
open scoped Matrix IntTable RatTable RationalElimResult LinearSystemInput LinearSolveResult

/-- In-bounds `getD` lookup on `(List.range n).map f`. -/
theorem getD_map_range {α : Type*} {n i : ℕ} (f : ℕ → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-- Binary encoding of an integer linear system `(A, b)`. -/
abbrev encIntLinearSystem : (IntTable × List ℤ) ↪ List Bool :=
  encPair IntTable.enc (encList encIntBin)

/-- **Integer linear system feasibility** (linear Diophantine equations): pairs `(A, b)` such that
`A.toMatrix *ᵥ x = b` has an integer solution `x : Fin A.numCols → ℤ` (missing entries of `b` read
as `0`). -/
@[expose] def IntLinearSystemFeasibility : Set (IntTable × List ℤ) :=
  { sys | ∃ x : Fin sys.1.numCols → ℤ,
      sys.1.toMatrix *ᵥ x = fun i : Fin sys.1.numRows => sys.2.getD i.val 0 }

/-! ### Extended GCD via `BinaryGcd.modInv` -/

section XGcd

/-- Extended Euclidean coefficients `(g, s, t)` for `a > 0` and any `b : ℤ`:
`g = gcd(|a|, |b|) > 0`, `s * a + t * b = g`, `|t| < a`, and `|s| ≤ |b| + 1`. -/
@[expose] def xgcdPos (a b : ℤ) : ℤ × (ℤ × ℤ) :=
  let g : ℤ := (Nat.gcd a.natAbs b.natAbs : ℤ)
  let t0 : ℤ := (BinaryGcd.modInv b.natAbs a.natAbs : ℤ)
  let t : ℤ := if b < 0 then -t0 else t0
  let s : ℤ := (g - t * b).ediv a
  (g, (s, t))

private theorem xgcdPos_spec {a : ℤ} (ha : 0 < a) (b : ℤ) :
    let res := xgcdPos a b
    let g := res.1
    let s := res.2.1
    let t := res.2.2
    0 < g ∧ g ≤ a ∧ g ∣ a ∧ g ∣ b ∧ s * a + t * b = g ∧
      |t| < a ∧ |s| ≤ |b| + 1 := by
  dsimp only [xgcdPos]
  set gN := Nat.gcd a.natAbs b.natAbs
  set tN := BinaryGcd.modInv b.natAbs a.natAbs
  have haN : 0 < a.natAbs := Int.natAbs_pos.mpr ha.ne'
  have hgPos : 0 < gN := Nat.gcd_pos_of_pos_left b.natAbs haN
  have hgLe : gN ≤ a.natAbs := Nat.gcd_le_left b.natAbs haN
  have htLt : tN < a.natAbs := BinaryGcd.modInv_lt haN
  have hmod : b.natAbs * tN ≡ gN [MOD a.natAbs] := BinaryGcd.mul_modInv_modEq_gcd b.natAbs haN
  have haEq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha.le
  have htb : (if b < 0 then -(tN : ℤ) else (tN : ℤ)) * b = ((b.natAbs * tN : ℕ) : ℤ) := by
    split_ifs with hb
    · push_cast; rw [abs_of_neg hb]; ring
    · push_cast; rw [abs_of_nonneg (not_lt.mp hb)]; ring
  have hdvd : a ∣ ((gN : ℤ) - (if b < 0 then -(tN : ℤ) else (tN : ℤ)) * b) := by
    rw [htb, ← haEq]
    have hZ : ((b.natAbs * tN : ℕ) : ℤ) ≡ (gN : ℤ) [ZMOD (a.natAbs : ℤ)] :=
      Int.natCast_modEq_iff.mpr hmod
    exact Int.modEq_iff_dvd.mp hZ
  have hbez : ((gN : ℤ) - (if b < 0 then -(tN : ℤ) else (tN : ℤ)) * b).ediv a * a +
      (if b < 0 then -(tN : ℤ) else (tN : ℤ)) * b = (gN : ℤ) := by
    have heq : ((gN : ℤ) - (if b < 0 then -(tN : ℤ) else (tN : ℤ)) * b).ediv a * a =
        (gN : ℤ) - (if b < 0 then -(tN : ℤ) else (tN : ℤ)) * b := Int.ediv_mul_cancel hdvd
    linarith
  have habs_t : |(if b < 0 then -(tN : ℤ) else (tN : ℤ))| < a := by
    rw [← haEq]
    split_ifs
    · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast htLt
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast htLt
  have habs_t_le : |(if b < 0 then -(tN : ℤ) else (tN : ℤ))| ≤ a - 1 := by omega
  have habs_s : |((gN : ℤ) - (if b < 0 then -(tN : ℤ) else (tN : ℤ)) * b).ediv a| ≤ |b| + 1 := by
    set s := ((gN : ℤ) - (if b < 0 then -(tN : ℤ) else (tN : ℤ)) * b).ediv a
    set t := if b < 0 then -(tN : ℤ) else (tN : ℤ)
    have hmul : |s| * a ≤ (|b| + 1) * a := by
      have h1 : |s| * a = |s * a| := by rw [abs_mul, abs_of_pos ha]
      have h2 : s * a = (gN : ℤ) - t * b := by linarith
      have h3 : |(gN : ℤ) - t * b| ≤ (gN : ℤ) + |t| * |b| := by
        calc |(gN : ℤ) - t * b| ≤ |(gN : ℤ)| + |t * b| := abs_sub _ _
          _ = (gN : ℤ) + |t| * |b| := by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul]
      have hgle : (gN : ℤ) ≤ a := by rw [← haEq]; exact_mod_cast hgLe
      have hprod : |t| * |b| ≤ (a - 1) * |b| := mul_le_mul_of_nonneg_right habs_t_le (abs_nonneg b)
      rw [h1, h2]
      nlinarith [abs_nonneg b]
    exact le_of_mul_le_mul_right hmul ha
  refine ⟨by exact_mod_cast hgPos, by rw [← haEq]; exact_mod_cast hgLe, ?_, ?_, hbez,
    habs_t, habs_s⟩
  · rw [← haEq]; exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  · exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)

end XGcd

/-! ### List Vector & Lower-Triangular Basis Primitives -/

section LatticeOps

/-- View a `List ℤ` as a vector in `Fin r → ℤ`, padding missing entries with `0`. -/
@[expose] def vecOfList (r : ℕ) (v : List ℤ) : Fin r → ℤ :=
  fun i => v.getD i.val 0

/-- Linear combination `α • u + β • v` of length-`r` integer lists. -/
@[expose] def linComb (r : ℕ) (α : ℤ) (u : List ℤ) (β : ℤ) (v : List ℤ) : List ℤ :=
  (List.range r).map fun i => α * u.getD i 0 + β * v.getD i 0

/-- Length of `linComb r α u β v` is `r`. -/
theorem linComb_length (r : ℕ) (α : ℤ) (u : List ℤ) (β : ℤ) (v : List ℤ) :
    (linComb r α u β v).length = r := by
  simp [linComb]

/-- In-bounds entry lookup for `linComb`. -/
theorem linComb_getD {r i : ℕ} (hi : i < r) (α : ℤ) (u : List ℤ) (β : ℤ) (v : List ℤ) :
    (linComb r α u β v).getD i 0 = α * u.getD i 0 + β * v.getD i 0 := by
  unfold linComb
  exact getD_map_range _ 0 hi

private theorem vecOfList_linComb (r : ℕ) (α : ℤ) (u : List ℤ) (β : ℤ) (v : List ℤ) :
    vecOfList r (linComb r α u β v) = α • vecOfList r u + β • vecOfList r v := by
  ext i
  dsimp only [vecOfList, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact linComb_getD i.isLt α u β v

/-- Reduce `w` against column `k` of `H` (`w ← w - (w[k] / H[k][k]) • H[k]`). -/
@[expose] def reduceStep (r : ℕ) (H : List (List ℤ)) (w : List ℤ) (k : ℕ) : List ℤ :=
  let col := H.getD k []
  let d := col.getD k 0
  let q := (w.getD k 0).ediv d
  linComb r 1 w (-q) col

/-- Reduce `w` sequentially against columns `start, start + 1, …, r - 1` of `H`. -/
@[expose] def reduceFrom (r : ℕ) (H : List (List ℤ)) (start : ℕ) (w : List ℤ) : List ℤ :=
  ((List.range (r - start)).map (· + start)).foldl (reduceStep r H) w

/-- One column-insertion step at coordinate `j`: combine column `j` of `H` with `v` via
`xgcdPos` to zero out `v[j]`, then reduce both resulting vectors against columns `j + 1..r - 1`. -/
@[expose] def insertStep (r : ℕ) (st : List (List ℤ) × List ℤ) (j : ℕ) :
    List (List ℤ) × List ℤ :=
  let H := st.1
  let v := st.2
  let col := H.getD j []
  let a := col.getD j 0
  let b := v.getD j 0
  if b = 0 then (H, v)
  else
    let x := xgcdPos a b
    let g := x.1
    let s := x.2.1
    let t := x.2.2
    let u1 := a.ediv g
    let u2 := b.ediv g
    let newCol0 := linComb r s col t v
    let newV0 := linComb r (-u2) col u1 v
    let newCol := reduceFrom r H (j + 1) newCol0
    let newV := reduceFrom r H (j + 1) newV0
    let H' := (List.range r).map fun c => if c = j then newCol else H.getD c []
    (H', newV)

/-- One flattened step of inserting `cols` into `H` at flattened index `stepIdx = c * r + j`:
loads `cols[c]` when `j = 0`, then runs `insertStep r _ j`. -/
@[expose] def flatInsertStep (r : ℕ) (cols : List (List ℤ)) (st : List (List ℤ) × List ℤ)
    (stepIdx : ℕ) : List (List ℤ) × List ℤ :=
  let c := stepIdx / r
  let j := stepIdx % r
  let v0 := if j = 0 then cols.getD c [] else st.2
  insertStep r (st.1, v0) j

/-- Insert all columns `cols` into the `r × r` lower-triangular basis `H0` via a single flattened
fold of length `cols.length * r`. -/
@[expose] def insertAllCols (r : ℕ) (cols : List (List ℤ)) (H0 : List (List ℤ)) :
    List (List ℤ) :=
  ((List.range (cols.length * r)).foldl (flatInsertStep r cols) (H0, [])).1

/-- Build the initial `r × r` diagonal basis `diag(D_0, …, D_{r-1})` as a list of `r` columns. -/
@[expose] def diagBasis (r : ℕ) (Ds : List ℤ) : List (List ℤ) :=
  (List.range r).map fun j =>
    (List.range r).map fun i => if i = j then Ds.getD j 1 else 0

/-- Convert an `IntTable` into a `RatTable` preserving dimensions and entries. -/
@[expose] def intTableToRatTable (A : IntTable) : RatTable :=
  ⟨A.numRows, A.numCols, A.rows.map (List.map (Int.cast : ℤ → ℚ))⟩

/-- Extract the subtable of rows listed in `P` (length `P.length`, `A.numCols` columns). -/
@[expose] def selectIntRows (A : IntTable) (P : List ℕ) : IntTable :=
  ⟨P.length, A.numCols, P.map fun p => (List.range A.numCols).map fun j => A.entry p j⟩

/-- Compute a positive integer denominator multiplier `D_j` from `ratSolve` on `(A_P_rat, e_j)` so
that `D_j • e_j ∈ colSpan_ℤ(A_P)`. -/
@[expose] def basisDiagEntry (APrat : RatTable) (j : ℕ) : ℤ :=
  let ej : List ℚ := (List.range APrat.numRows).map fun i => if i = j then (1 : ℚ) else 0
  match (ratSolve ⟨APrat, ej⟩).solution with
  | none => 1
  | some y => (y.map fun q => (q.den : ℤ)).prod

/-- Transpose a column-major `r × r` integer basis `H` into a row-major `RatTable`. -/
@[expose] def colsToRatTable (r : ℕ) (H : List (List ℤ)) : RatTable :=
  ⟨r, r, (List.range r).map fun i => (List.range r).map fun j => ((H.getD j []).getD i 0 : ℚ)⟩

/-- Extract the `j`-th column of `AP` (as a `List ℤ` of length `AP.numRows`). -/
@[expose] def intTableCols (AP : IntTable) : List (List ℤ) :=
  (List.range AP.numCols).map fun j => (List.range AP.numRows).map fun i => AP.entry i j

/-- Executable polynomial-time decider for `IntLinearSystemFeasibility`. -/
@[expose] def diophantineDecide (sys : IntTable × List ℤ) : Bool :=
  let A := sys.1
  let b := sys.2
  let Arat := intTableToRatTable A
  let brat := b.map (Int.cast : ℤ → ℚ)
  match (ratSolve ⟨Arat, brat⟩).solution with
  | none => false
  | some _ =>
    let elim := rationalElim Arat
    let P := elim.pivotRows
    let r := P.length
    if r = 0 then true
    else
      let AP := selectIntRows A P
      let APrat := intTableToRatTable AP
      let bP := P.map fun p => b.getD p 0
      let bPrat := bP.map (Int.cast : ℤ → ℚ)
      let Ds := (List.range r).map fun j => basisDiagEntry APrat j
      let H0 := diagBasis r Ds
      let Hfinal := insertAllCols r (intTableCols AP) H0
      let Hrat := colsToRatTable r Hfinal
      match (ratSolve ⟨Hrat, bPrat⟩).solution with
      | none => false
      | some y => y.all fun q => decide (q.den = 1)

theorem mem_intLinearSystemFeasibility_iff {sys : IntTable × List ℤ} :
    sys ∈ IntLinearSystemFeasibility ↔
      ∃ x : Fin sys.1.numCols → ℤ,
        sys.1.toMatrix *ᵥ x = fun i : Fin sys.1.numRows => sys.2.getD i.val 0 := Iff.rfl

theorem xgcdPos_eq (a b : ℤ) :
    xgcdPos a b =
      let g : ℤ := (Nat.gcd a.natAbs b.natAbs : ℤ)
      let t0 : ℤ := (BinaryGcd.modInv b.natAbs a.natAbs : ℤ)
      let t : ℤ := if b < 0 then -t0 else t0
      let s : ℤ := (g - t * b).ediv a
      (g, (s, t)) := rfl

theorem linComb_eq (r : ℕ) (α : ℤ) (u : List ℤ) (β : ℤ) (v : List ℤ) :
    linComb r α u β v = (List.range r).map fun i => α * u.getD i 0 + β * v.getD i 0 := rfl

theorem reduceStep_eq (r : ℕ) (H : List (List ℤ)) (w : List ℤ) (k : ℕ) :
    reduceStep r H w k =
      let col := H.getD k []
      let d := col.getD k 0
      let q := (w.getD k 0).ediv d
      linComb r 1 w (-q) col := rfl

theorem flatInsertStep_eq (r : ℕ) (cols : List (List ℤ)) (st : List (List ℤ) × List ℤ)
    (stepIdx : ℕ) :
    flatInsertStep r cols st stepIdx =
      let c := stepIdx / r
      let j := stepIdx % r
      let v0 := if j = 0 then cols.getD c [] else st.2
      insertStep r (st.1, v0) j := rfl

theorem diagBasis_eq (r : ℕ) (Ds : List ℤ) :
    diagBasis r Ds = (List.range r).map fun j =>
      (List.range r).map fun i => if i = j then Ds.getD j 1 else 0 := rfl

theorem intTableToRatTable_eq (A : IntTable) :
    intTableToRatTable A = ⟨A.numRows, A.numCols, A.rows.map (List.map (Int.cast : ℤ → ℚ))⟩ := rfl

theorem selectIntRows_eq (A : IntTable) (P : List ℕ) :
    selectIntRows A P =
      ⟨P.length, A.numCols, P.map fun p => (List.range A.numCols).map fun j => A.entry p j⟩ := rfl

theorem basisDiagEntry_eq (APrat : RatTable) (j : ℕ) :
    basisDiagEntry APrat j =
      let ej : List ℚ := (List.range APrat.numRows).map fun i => if i = j then (1 : ℚ) else 0
      match (ratSolve ⟨APrat, ej⟩).solution with
      | none => 1
      | some y => (y.map fun q => (q.den : ℤ)).prod := rfl

theorem colsToRatTable_eq (r : ℕ) (H : List (List ℤ)) :
    colsToRatTable r H =
      ⟨r, r, (List.range r).map fun i =>
        (List.range r).map fun j => ((H.getD j []).getD i 0 : ℚ)⟩ := rfl

theorem intTableCols_eq (AP : IntTable) :
    intTableCols AP =
      (List.range AP.numCols).map fun j => (List.range AP.numRows).map fun i => AP.entry i j := rfl

theorem diophantineDecide_eq (sys : IntTable × List ℤ) :
    diophantineDecide sys =
      let A := sys.1
      let b := sys.2
      let Arat := intTableToRatTable A
      let brat := b.map (Int.cast : ℤ → ℚ)
      match (ratSolve ⟨Arat, brat⟩).solution with
      | none => false
      | some _ =>
        let elim := rationalElim Arat
        let P := elim.pivotRows
        let r := P.length
        if r = 0 then true
        else
          let AP := selectIntRows A P
          let APrat := intTableToRatTable AP
          let bP := P.map fun p => b.getD p 0
          let bPrat := bP.map (Int.cast : ℤ → ℚ)
          let Ds := (List.range r).map fun j => basisDiagEntry APrat j
          let H0 := diagBasis r Ds
          let Hfinal := insertAllCols r (intTableCols AP) H0
          let Hrat := colsToRatTable r Hfinal
          match (ratSolve ⟨Hrat, bPrat⟩).solution with
          | none => false
          | some y => y.all fun q => decide (q.den = 1) := rfl

end LatticeOps

/-! ### Correctness Invariants for Modulo-`D` Lower-Triangular Basis Insertion -/

section BasisCorrectness

/-- Structural invariant for a column-major `r × r` lower-triangular basis `H` with diagonal
bounded by `D : Fin r → ℤ`. -/
structure BasisInv (r : ℕ) (D : Fin r → ℤ) (H : List (List ℤ)) : Prop where
  /-- `H` has `r` columns. -/
  len : H.length = r
  /-- Every column of `H` has length `r`. -/
  col_len : ∀ j < r, (H.getD j []).length = r
  /-- Strictly upper-triangular entries vanish. -/
  upper_zero : ∀ j < r, ∀ i < j, (H.getD j []).getD i 0 = 0
  /-- Diagonal entries are positive. -/
  diag_pos : ∀ j : Fin r, 0 < (H.getD j.val []).getD j.val 0
  /-- Diagonal entries are bounded above by `D`. -/
  diag_le : ∀ j : Fin r, (H.getD j.val []).getD j.val 0 ≤ D j
  /-- Subdiagonal entries are nonnegative. -/
  sub_nonneg : ∀ j < r, ∀ i < r, j < i → 0 ≤ (H.getD j []).getD i 0
  /-- Subdiagonal entries are strictly below `D i`. -/
  sub_lt : ∀ j : Fin r, ∀ i : Fin r, j.val < i.val → (H.getD j.val []).getD i.val 0 < D i

/-- Every entry of a `BasisInv` basis is bounded in magnitude by any uniform bound on `D`. -/
theorem basisInv_entry_abs_le {r : ℕ} {D : Fin r → ℤ} {H : List (List ℤ)}
    (hH : BasisInv r D H) {Dmax : ℤ} (hDmax : ∀ i : Fin r, D i ≤ Dmax) (hD0 : 0 ≤ Dmax)
    {j i : ℕ} : |((H.getD j []).getD i 0)| ≤ Dmax := by
  by_cases hj : j < r
  · by_cases hi : i < r
    · rcases lt_trichotomy i j with hij | rfl | hij
      · rw [hH.upper_zero j hj i hij, abs_zero]; exact hD0
      · have hp := hH.diag_pos ⟨i, hi⟩
        have hl := hH.diag_le ⟨i, hi⟩
        rw [abs_of_pos hp]; exact hl.trans (hDmax ⟨i, hi⟩)
      · have hn := hH.sub_nonneg j hj i hi hij
        have hl := hH.sub_lt ⟨j, hj⟩ ⟨i, hi⟩ hij
        rw [abs_of_nonneg hn]; exact hl.le.trans (hDmax ⟨i, hi⟩)
    · rw [List.getD_eq_default (H.getD j []) 0 (by rw [hH.col_len j hj]; omega), abs_zero]
      exact hD0
  · rw [List.getD_eq_default H [] (by rw [hH.len]; omega), List.getD_nil, abs_zero]
    exact hD0

/-- Column span of `H` as a `ℤ`-submodule of `Fin r → ℤ`. -/
def colSpan (r : ℕ) (H : List (List ℤ)) : Submodule ℤ (Fin r → ℤ) :=
  Submodule.span ℤ (Set.range fun j : Fin r => vecOfList r (H.getD j.val []))

/-- Span of columns `k ≥ start` of `H` in `Fin r → ℤ`. -/
private def colSpanFrom (r : ℕ) (H : List (List ℤ)) (start : ℕ) : Submodule ℤ (Fin r → ℤ) :=
  Submodule.span ℤ { u | ∃ k : Fin r, start ≤ k.val ∧ u = vecOfList r (H.getD k.val []) }

private theorem colSpanFrom_le_colSpan (r : ℕ) (H : List (List ℤ)) (start : ℕ) :
    colSpanFrom r H start ≤ colSpan r H := by
  refine Submodule.span_le.mpr ?_
  rintro u ⟨k, -, rfl⟩
  exact Submodule.subset_span ⟨k, rfl⟩

private theorem vecOfList_mem_colSpanFrom {r : ℕ} {H : List (List ℤ)} {start k : ℕ}
    (hsk : start ≤ k) (hk : k < r) :
    vecOfList r (H.getD k []) ∈ colSpanFrom r H start :=
  Submodule.subset_span ⟨⟨k, hk⟩, hsk, rfl⟩

private theorem reduceStep_spec {r : ℕ} {D : Fin r → ℤ} {H : List (List ℤ)} (hH : BasisInv r D H)
    {start k : ℕ} (hsk : start ≤ k) (hk : k < r) {w : List ℤ} :
    let w' := reduceStep r H w k
    w'.length = r ∧
    (∀ i < k, w'.getD i 0 = w.getD i 0) ∧
    0 ≤ w'.getD k 0 ∧ w'.getD k 0 < (H.getD k []).getD k 0 ∧
    vecOfList r w' - vecOfList r w ∈ colSpanFrom r H start := by
  dsimp only [reduceStep]
  set col := H.getD k []
  set d := col.getD k 0
  set q := (w.getD k 0).ediv d
  have hd : 0 < d := hH.diag_pos ⟨k, hk⟩
  have hrem : 1 * w.getD k 0 + -q * d = w.getD k 0 % d := by
    have hmod : w.getD k 0 % d = w.getD k 0 - d * q := Int.emod_def (w.getD k 0) d
    linarith
  refine ⟨linComb_length .., fun i hik => ?_, ?_, ?_, ?_⟩
  · rw [linComb_getD (hik.trans hk), hH.upper_zero k hk i hik]
    ring
  · rw [linComb_getD hk, hrem]
    exact Int.emod_nonneg _ hd.ne'
  · rw [linComb_getD hk, hrem]
    exact Int.emod_lt_of_pos _ hd
  · rw [vecOfList_linComb, one_smul, add_sub_cancel_left]
    exact Submodule.smul_mem _ (-q) (vecOfList_mem_colSpanFrom hsk hk)

private theorem reduceFrom_foldl_correct {r : ℕ} {D : Fin r → ℤ} {H : List (List ℤ)}
    (hH : BasisInv r D H) {start : ℕ} (hstart : start ≤ r) {w : List ℤ} (hwlen : w.length = r)
    (m : ℕ) (hm : m ≤ r - start) :
    let u := (((List.range (r - start)).map (· + start)).take m).foldl (reduceStep r H) w
    u.length = r ∧
    (∀ i < start, u.getD i 0 = w.getD i 0) ∧
    (∀ i, start ≤ i → i < start + m →
      0 ≤ u.getD i 0 ∧ u.getD i 0 < (H.getD i []).getD i 0) ∧
    vecOfList r u - vecOfList r w ∈ colSpanFrom r H start := by
  induction m with
  | zero =>
    refine ⟨hwlen, fun _ _ => rfl, fun _ h1 h2 => by omega, by simp⟩
  | succ m ih =>
    have hm_lt : m < r - start := by omega
    have htake : ((List.range (r - start)).map (· + start)).take (m + 1) =
        ((List.range (r - start)).map (· + start)).take m ++ [m + start] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    obtain ⟨hulen, hupre, hured, huspan⟩ := ih (by omega)
    set u := (((List.range (r - start)).map (· + start)).take m).foldl (reduceStep r H) w
    have hk : m + start < r := by omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := reduceStep_spec hH (start := start) (by omega) hk (w := u)
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨h1, fun i hi => (h2 i (by omega)).trans (hupre i hi), fun i hi1 hi2 => ?_, ?_⟩
    · by_cases him : i < start + m
      · rw [h2 i (by omega)]; exact hured i hi1 him
      · have hieq : i = m + start := by omega
        subst hieq; exact ⟨h3, h4⟩
    · have hsub : vecOfList r (reduceStep r H u (m + start)) - vecOfList r w =
          (vecOfList r (reduceStep r H u (m + start)) - vecOfList r u) +
            (vecOfList r u - vecOfList r w) := by abel
      rw [hsub]
      exact Submodule.add_mem _ h5 huspan

private theorem reduceFrom_spec {r : ℕ} {D : Fin r → ℤ} {H : List (List ℤ)}
    (hH : BasisInv r D H) {start : ℕ} (hstart : start ≤ r) {w : List ℤ} (hwlen : w.length = r) :
    let u := reduceFrom r H start w
    u.length = r ∧
    (∀ i < start, u.getD i 0 = w.getD i 0) ∧
    (∀ i, start ≤ i → i < r → 0 ≤ u.getD i 0 ∧ u.getD i 0 < (H.getD i []).getD i 0) ∧
    vecOfList r u - vecOfList r w ∈ colSpanFrom r H start := by
  have hinv := reduceFrom_foldl_correct hH hstart hwlen (r - start) le_rfl
  rw [show ((List.range (r - start)).map (· + start)).take (r - start) =
      (List.range (r - start)).map (· + start) by
    rw [List.take_of_length_le]; simp] at hinv
  exact ⟨hinv.1, hinv.2.1, fun i h1 h2 => hinv.2.2.1 i h1 (by omega), hinv.2.2.2⟩

/-- One column-insertion step preserves `BasisInv`, zeroes coordinate `j` of `v`, preserves the
uniform bound `B0`, and preserves the joint `ℤ`-span of `H` and `v`. -/
theorem insertStep_spec {r : ℕ} {D : Fin r → ℤ} {H : List (List ℤ)} {v : List ℤ} {j : ℕ}
    {B0 : ℤ} (hH : BasisInv r D H) (hDle : ∀ i : Fin r, D i ≤ B0) (hB0 : 0 ≤ B0)
    (hvlen : v.length = r) (hj : j < r) (hvzero : ∀ i < j, v.getD i 0 = 0)
    (hvB : ∀ i, |v.getD i 0| ≤ B0) :
    let st' := insertStep r (H, v) j
    BasisInv r D st'.1 ∧ st'.2.length = r ∧
    (∀ i ≤ j, st'.2.getD i 0 = 0) ∧
    (∀ i, |st'.2.getD i 0| ≤ B0) ∧
    (colSpan r st'.1 ⊔ Submodule.span ℤ {vecOfList r st'.2} =
      colSpan r H ⊔ Submodule.span ℤ {vecOfList r v}) := by
  dsimp only [insertStep]
  set col := H.getD j []
  set a := col.getD j 0
  set b := v.getD j 0
  split_ifs with hb
  · refine ⟨hH, hvlen, fun i hi => ?_, hvB, rfl⟩
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact hvzero i hlt
    · exact hb
  · have ha : 0 < a := hH.diag_pos ⟨j, hj⟩
    obtain ⟨hgPos, hgLe, hga, hgb, hbez, -, -⟩ := xgcdPos_spec ha b
    set x := xgcdPos a b
    set g := x.1
    set s := x.2.1
    set t := x.2.2
    set u1 := a.ediv g
    set u2 := b.ediv g
    set newCol0 := linComb r s col t v
    set newV0 := linComb r (-u2) col u1 v
    set newCol := reduceFrom r H (j + 1) newCol0
    set newV := reduceFrom r H (j + 1) newV0
    set H' := (List.range r).map fun c => if c = j then newCol else H.getD c []
    have hu1g : u1 * g = a := Int.ediv_mul_cancel hga
    have hu2g : u2 * g = b := Int.ediv_mul_cancel hgb
    have hdet : s * u1 + t * u2 = 1 := by
      have hmul : (s * u1 + t * u2) * g = 1 * g := by
        calc (s * u1 + t * u2) * g = s * (u1 * g) + t * (u2 * g) := by ring
          _ = s * a + t * b := by rw [hu1g, hu2g]
          _ = g := hbez
          _ = 1 * g := (one_mul g).symm
      exact mul_right_cancel₀ hgPos.ne' hmul
    obtain ⟨hC_len, hC_pre, hC_red, hC_span⟩ :=
      reduceFrom_spec hH (start := j + 1) (by omega) (linComb_length r s col t v)
    obtain ⟨hV_len, hV_pre, hV_red, hV_span⟩ :=
      reduceFrom_spec hH (start := j + 1) (by omega) (linComb_length r (-u2) col u1 v)
    have hH'_get : ∀ c < r, H'.getD c [] = if c = j then newCol else H.getD c [] := by
      intro c hc; exact getD_map_range _ [] hc
    have hH'_inv : BasisInv r D H' := by
      refine ⟨by simp [H'], fun c hc => ?_, fun c hc i hic => ?_, fun c => ?_, fun c => ?_,
        fun c hc i hi hci => ?_, fun c i hci => ?_⟩
      · rw [hH'_get c hc]; split_ifs; exacts [hC_len, hH.col_len c hc]
      · rw [hH'_get c hc]
        split_ifs with hcj
        · subst hcj
          rw [hC_pre i (by omega), linComb_getD (by omega), hH.upper_zero c hc i hic, hvzero i hic]
          ring
        · exact hH.upper_zero c hc i hic
      · rw [hH'_get c.val c.isLt]
        split_ifs with hcj
        · subst hcj
          rw [hC_pre c.val (by omega), linComb_getD c.isLt]
          exact hbez ▸ hgPos
        · exact hH.diag_pos c
      · rw [hH'_get c.val c.isLt]
        split_ifs with hcj
        · subst hcj
          rw [hC_pre c.val (by omega), linComb_getD c.isLt]
          exact (hbez ▸ hgLe).trans (hH.diag_le c)
        · exact hH.diag_le c
      · rw [hH'_get c hc]
        split_ifs with hcj
        · subst hcj; exact (hC_red i (by omega) hi).1
        · exact hH.sub_nonneg c hc i hi hci
      · rw [hH'_get c.val c.isLt]
        split_ifs with hcj
        · subst hcj
          exact (hC_red i.val (by omega) i.isLt).2.trans_le (hH.diag_le i)
        · exact hH.sub_lt c i hci
    have hV_zero : ∀ i ≤ j, newV.getD i 0 = 0 := by
      intro i hi
      rw [hV_pre i (by omega), linComb_getD (by omega)]
      rcases lt_or_eq_of_le hi with hlt | rfl
      · rw [hH.upper_zero j hj i hlt, hvzero i hlt]; ring
      · change -u2 * a + u1 * b = 0
        rw [← hu1g, ← hu2g]; ring
    have hV_bd : ∀ i, |newV.getD i 0| ≤ B0 := by
      intro i
      by_cases hi : i < r
      · by_cases hij : i ≤ j
        · rw [hV_zero i hij, abs_zero]; exact hB0
        · obtain ⟨h0, hlt⟩ := hV_red i (by omega) hi
          rw [abs_of_nonneg h0]
          exact hlt.le.trans ((hH.diag_le ⟨i, hi⟩).trans (hDle ⟨i, hi⟩))
      · rw [List.getD_eq_default _ _ (by rw [hV_len]; omega), abs_zero]; exact hB0
    have hFrom_le_H' : colSpanFrom r H (j + 1) ≤ colSpan r H' := by
      refine Submodule.span_le.mpr ?_
      rintro u ⟨k, hjk, rfl⟩
      have hne : k.val ≠ j := by omega
      have heq : H'.getD k.val [] = H.getD k.val [] := by
        rw [hH'_get k.val k.isLt]; simp only [hne, ↓reduceIte]
      exact Submodule.subset_span ⟨k, congrArg (vecOfList r) heq⟩
    have hFrom_le_H : colSpanFrom r H (j + 1) ≤ colSpan r H := colSpanFrom_le_colSpan r H (j + 1)
    have hspan_eq : colSpan r H' ⊔ Submodule.span ℤ {vecOfList r newV} =
        colSpan r H ⊔ Submodule.span ℤ {vecOfList r v} := by
      set L := colSpan r H' ⊔ Submodule.span ℤ {vecOfList r newV}
      set R := colSpan r H ⊔ Submodule.span ℤ {vecOfList r v}
      have hwj_R : vecOfList r col ∈ R :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      have hv_R : vecOfList r v ∈ R :=
        Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hc0_R : vecOfList r newCol0 ∈ R := by
        rw [vecOfList_linComb]
        exact Submodule.add_mem _ (Submodule.smul_mem _ s hwj_R) (Submodule.smul_mem _ t hv_R)
      have hv0_R : vecOfList r newV0 ∈ R := by
        rw [vecOfList_linComb]
        exact Submodule.add_mem _ (Submodule.smul_mem _ (-u2) hwj_R) (Submodule.smul_mem _ u1 hv_R)
      have hc1_R : vecOfList r newCol ∈ R := by
        have h1 : vecOfList r newCol - vecOfList r newCol0 ∈ R :=
          Submodule.mem_sup_left (hFrom_le_H hC_span)
        have h2 := Submodule.add_mem _ h1 hc0_R
        rwa [sub_add_cancel] at h2
      have hv1_R : vecOfList r newV ∈ R := by
        have h1 : vecOfList r newV - vecOfList r newV0 ∈ R :=
          Submodule.mem_sup_left (hFrom_le_H hV_span)
        have h2 := Submodule.add_mem _ h1 hv0_R
        rwa [sub_add_cancel] at h2
      have hLR : L ≤ R := by
        refine sup_le ?_ (Submodule.span_le.mpr (by simpa using hv1_R))
        refine Submodule.span_le.mpr ?_
        rintro u ⟨c, rfl⟩
        dsimp only
        rw [hH'_get c.val c.isLt]
        split_ifs with hcj
        · exact hc1_R
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨c, rfl⟩)
      have hc1_L : vecOfList r newCol ∈ L := by
        refine Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hj⟩, ?_⟩)
        dsimp only
        rw [hH'_get j hj]; simp only [↓reduceIte]
      have hv1_L : vecOfList r newV ∈ L := Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hc0_L : vecOfList r newCol0 ∈ L := by
        have h1 : vecOfList r newCol - vecOfList r newCol0 ∈ L :=
          Submodule.mem_sup_left (hFrom_le_H' hC_span)
        have h2 := Submodule.sub_mem _ hc1_L h1
        rwa [sub_sub_cancel] at h2
      have hv0_L : vecOfList r newV0 ∈ L := by
        have h1 : vecOfList r newV - vecOfList r newV0 ∈ L :=
          Submodule.mem_sup_left (hFrom_le_H' hV_span)
        have h2 := Submodule.sub_mem _ hv1_L h1
        rwa [sub_sub_cancel] at h2
      have hwj_L : vecOfList r col ∈ L := by
        have hlin : u1 • vecOfList r newCol0 - t • vecOfList r newV0 = vecOfList r col := by
          ext i
          dsimp only [newCol0, newV0]
          simp only [vecOfList_linComb, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc u1 * (s * vecOfList r col i + t * vecOfList r v i) -
                t * (-u2 * vecOfList r col i + u1 * vecOfList r v i)
              = (s * u1 + t * u2) * vecOfList r col i := by ring
            _ = vecOfList r col i := by rw [hdet, one_mul]
        rw [← hlin]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ u1 hc0_L) (Submodule.smul_mem _ t hv0_L)
      have hv_L : vecOfList r v ∈ L := by
        have hlin : u2 • vecOfList r newCol0 + s • vecOfList r newV0 = vecOfList r v := by
          ext i
          dsimp only [newCol0, newV0]
          simp only [vecOfList_linComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc u2 * (s * vecOfList r col i + t * vecOfList r v i) +
                s * (-u2 * vecOfList r col i + u1 * vecOfList r v i)
              = (s * u1 + t * u2) * vecOfList r v i := by ring
            _ = vecOfList r v i := by rw [hdet, one_mul]
        rw [← hlin]
        exact Submodule.add_mem _ (Submodule.smul_mem _ u2 hc0_L) (Submodule.smul_mem _ s hv0_L)
      have hRL : R ≤ L := by
        refine sup_le ?_ (Submodule.span_le.mpr (by simpa using hv_L))
        refine Submodule.span_le.mpr ?_
        rintro u ⟨c, rfl⟩
        by_cases hcj : c.val = j
        · dsimp only; rw [hcj]; exact hwj_L
        · refine Submodule.mem_sup_left (Submodule.subset_span ⟨c, ?_⟩)
          dsimp only
          rw [hH'_get c.val c.isLt]; simp only [hcj, ↓reduceIte]
      exact le_antisymm hLR hRL
    exact ⟨hH'_inv, hV_len, hV_zero, hV_bd, hspan_eq⟩

/-- Prefix invariant for the flattened loop `insertAllCols r cols H0` after `k ≤ cols.length * r`
steps. -/
@[expose] def flatLoopInv (r : ℕ) (D : Fin r → ℤ) (B0 : ℤ) (cols : List (List ℤ))
    (H0 : List (List ℤ)) (k : ℕ) (st : List (List ℤ) × List ℤ) : Prop :=
  let c := k / r
  let j := k % r
  BasisInv r D st.1 ∧
  (j = 0 →
    colSpan r st.1 =
      colSpan r H0 ⊔ Submodule.span ℤ { u | ∃ t < c, u = vecOfList r (cols.getD t []) }) ∧
  (j ≠ 0 →
    st.2.length = r ∧
    (∀ i < j, st.2.getD i 0 = 0) ∧
    (∀ i, |st.2.getD i 0| ≤ B0) ∧
    colSpan r st.1 ⊔ Submodule.span ℤ {vecOfList r st.2} =
      colSpan r H0 ⊔ Submodule.span ℤ { u | ∃ t ≤ c, u = vecOfList r (cols.getD t []) })

theorem flatLoopInv_iff {r : ℕ} {D : Fin r → ℤ} {B0 : ℤ} {cols : List (List ℤ)}
    {H0 : List (List ℤ)} {k : ℕ} {st : List (List ℤ) × List ℤ} :
    flatLoopInv r D B0 cols H0 k st ↔
      BasisInv r D st.1 ∧
      (k % r = 0 →
        colSpan r st.1 =
          colSpan r H0 ⊔ Submodule.span ℤ { u | ∃ t < k / r, u = vecOfList r (cols.getD t []) }) ∧
      (k % r ≠ 0 →
        st.2.length = r ∧ (∀ i < k % r, st.2.getD i 0 = 0) ∧ (∀ i, |st.2.getD i 0| ≤ B0) ∧
        colSpan r st.1 ⊔ Submodule.span ℤ {vecOfList r st.2} =
          colSpan r H0 ⊔ Submodule.span ℤ { u | ∃ t ≤ k / r, u = vecOfList r (cols.getD t []) }) :=
  Iff.rfl

private theorem flatLoopInv_step {r : ℕ} (hr : 0 < r) {D : Fin r → ℤ} {B0 : ℤ}
    (hDle : ∀ i : Fin r, D i ≤ B0) (hB0 : 0 ≤ B0)
    {cols : List (List ℤ)} (hcol_len : ∀ c < cols.length, (cols.getD c []).length = r)
    (hcol_bd : ∀ c < cols.length, ∀ i, |(cols.getD c []).getD i 0| ≤ B0)
    {H0 : List (List ℤ)} {k : ℕ} (hk : k < cols.length * r) {st : List (List ℤ) × List ℤ}
    (hinv : flatLoopInv r D B0 cols H0 k st) :
    flatLoopInv r D B0 cols H0 (k + 1) (flatInsertStep r cols st k) := by
  have hc_lt : k / r < cols.length := (Nat.div_lt_iff_lt_mul hr).mpr hk
  have hj_lt : k % r < r := Nat.mod_lt k hr
  obtain ⟨hH, h0, hnz⟩ := hinv
  dsimp only [flatInsertStep]
  set c := k / r
  set j := k % r
  set v0 := if j = 0 then cols.getD c [] else st.2
  have hv0_len : v0.length = r := by
    dsimp only [v0]; split_ifs with hj0
    · exact hcol_len c hc_lt
    · exact (hnz hj0).1
  have hv0_zero : ∀ i < j, v0.getD i 0 = 0 := by
    intro i hij
    dsimp only [v0]; split_ifs with hj0
    · omega
    · exact (hnz hj0).2.1 i hij
  have hv0_bd : ∀ i, |v0.getD i 0| ≤ B0 := by
    intro i
    dsimp only [v0]; split_ifs with hj0
    · exact hcol_bd c hc_lt i
    · exact (hnz hj0).2.2.1 i
  have hspan_pre : colSpan r st.1 ⊔ Submodule.span ℤ {vecOfList r v0} =
      colSpan r H0 ⊔ Submodule.span ℤ { u | ∃ t ≤ c, u = vecOfList r (cols.getD t []) } := by
    dsimp only [v0]; split_ifs with hj0
    · rw [h0 hj0, sup_assoc]
      congr 1
      rw [← Submodule.span_union]
      congr 1; ext u
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (⟨t, ht, rfl⟩ | rfl)
        · exact ⟨t, Nat.le_of_lt ht, rfl⟩
        · exact ⟨c, le_rfl, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        rcases lt_or_eq_of_le ht with hlt | rfl
        · exact Or.inl ⟨t, hlt, rfl⟩
        · exact Or.inr rfl
    · exact (hnz hj0).2.2.2
  obtain ⟨hH', hv'len, hv'zero, hv'bd, hspan'⟩ :=
    insertStep_spec hH hDle hB0 hv0_len hj_lt hv0_zero hv0_bd
  have hdiv_mod : r * c + j = k := Nat.div_add_mod k r
  refine ⟨hH', fun hmod0 => ?_, fun hmodnz => ?_⟩
  · have hjr : j + 1 = r := by
      have h1 : j + 1 ≤ r := by omega
      rcases lt_or_eq_of_le h1 with hlt | heq
      · have hmod := Nat.mod_eq_of_lt hlt
        have : (k + 1) % r = j + 1 := by
          rw [show k + 1 = r * c + (j + 1) by omega, Nat.mul_add_mod, hmod]
        omega
      · exact heq
    have hcnext : (k + 1) / r = c + 1 := by
      have hkr : k + 1 = (c + 1) * r := by nlinarith
      rw [hkr, Nat.mul_div_cancel _ hr]
    have hv'0 : vecOfList r (insertStep r (st.1, v0) j).2 = 0 := by
      ext i; exact hv'zero i.val (by omega)
    rw [hv'0, Submodule.span_singleton_eq_bot.mpr rfl, sup_bot_eq] at hspan'
    rw [hspan', hspan_pre, hcnext]
    congr 2; ext u; simp only [Set.mem_ofPred_eq, Nat.lt_succ_iff]
  · have hjlt' : j + 1 < r := by
      by_contra hge
      have hjr : j + 1 = r := by omega
      have hkr : k + 1 = (c + 1) * r := by nlinarith
      exact hmodnz (by rw [hkr, Nat.mul_mod_left])
    have hcnext : (k + 1) / r = c := by
      have hkr : k + 1 = r * c + (j + 1) := by omega
      rw [hkr, Nat.mul_add_div hr, Nat.div_eq_of_lt hjlt', add_zero]
    have hjnext : (k + 1) % r = j + 1 := by
      have hkr : k + 1 = r * c + (j + 1) := by omega
      rw [hkr, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt']
    rw [hcnext, hjnext]
    exact ⟨hv'len, fun i hi => hv'zero i (by omega), hv'bd, hspan'.trans hspan_pre⟩

/-- Prefix invariant holds at every step `k ≤ cols.length * r` of `insertAllCols`. -/
theorem flatLoop_take_inv {r : ℕ} (hr : 0 < r) {D : Fin r → ℤ} {B0 : ℤ}
    (hDle : ∀ i : Fin r, D i ≤ B0) (hB0 : 0 ≤ B0)
    {cols : List (List ℤ)} (hcol_len : ∀ c < cols.length, (cols.getD c []).length = r)
    (hcol_bd : ∀ c < cols.length, ∀ i, |(cols.getD c []).getD i 0| ≤ B0)
    {H0 : List (List ℤ)} (hH0 : BasisInv r D H0) (k : ℕ) (hk : k ≤ cols.length * r) :
    flatLoopInv r D B0 cols H0 k
      (((List.range (cols.length * r)).take k).foldl (flatInsertStep r cols) (H0, [])) := by
  induction k with
  | zero =>
    refine ⟨hH0, fun _ => ?_, fun h => absurd rfl h⟩
    simp
  | succ k ih =>
    have htake : (List.range (cols.length * r)).take (k + 1) =
        (List.range (cols.length * r)).take k ++ [k] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact flatLoopInv_step hr hDle hB0 hcol_len hcol_bd (by omega) (ih (by omega))

private theorem insertAllCols_spec {r : ℕ} (hr : 0 < r) {D : Fin r → ℤ} {B0 : ℤ}
    (hDle : ∀ i : Fin r, D i ≤ B0) (hB0 : 0 ≤ B0)
    {cols : List (List ℤ)} (hcol_len : ∀ c < cols.length, (cols.getD c []).length = r)
    (hcol_bd : ∀ c < cols.length, ∀ i, |(cols.getD c []).getD i 0| ≤ B0)
    {H0 : List (List ℤ)} (hH0 : BasisInv r D H0) :
    BasisInv r D (insertAllCols r cols H0) ∧
    colSpan r (insertAllCols r cols H0) =
      colSpan r H0 ⊔
        Submodule.span ℤ { u | ∃ c < cols.length, u = vecOfList r (cols.getD c []) } := by
  have hinv := flatLoop_take_inv hr hDle hB0 hcol_len hcol_bd hH0 (cols.length * r) le_rfl
  rw [show (List.range (cols.length * r)).take (cols.length * r) =
      List.range (cols.length * r) by rw [List.take_of_length_le]; simp] at hinv
  have hmod : cols.length * r % r = 0 := Nat.mul_mod_left cols.length r
  have hdiv : cols.length * r / r = cols.length := Nat.mul_div_cancel _ hr
  refine ⟨hinv.1, ?_⟩
  have h0 := hinv.2.1 hmod
  rwa [hdiv] at h0

end BasisCorrectness

/-! ### Algebraic Correctness of `diophantineDecide` -/

section Correctness

/-- Casting an `IntTable` via `intTableToRatTable` maps its matrix entrywise by `Int.cast`. -/
theorem intTableToRatTable_toMatrix (A : IntTable) :
    (intTableToRatTable A).toMatrix = A.toMatrix.map (Int.cast : ℤ → ℚ) := by
  ext i j
  change RowTable.entry (intTableToRatTable A) i.val j.val =
    ((RowTable.entry A i.val j.val : ℤ) : ℚ)
  dsimp only [intTableToRatTable, RowTable.entry]
  have hrow : (A.rows.map (List.map (Int.cast : ℤ → ℚ))).getD i.val [] =
      (A.rows.getD i.val []).map (Int.cast : ℤ → ℚ) := by
    by_cases hi : i.val < A.rows.length
    · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
        List.map_nil]
  rw [hrow]
  by_cases hj : j.val < (A.rows.getD i.val []).length
  · have hj' : j.val < ((A.rows.getD i.val []).map (Int.cast : ℤ → ℚ)).length := by
      rw [List.length_map]; exact hj
    rw [List.getD_eq_getElem _ _ hj', List.getElem_map, List.getD_eq_getElem _ _ hj]
  · have hj' : ((A.rows.getD i.val []).map (Int.cast : ℤ → ℚ)).length ≤ j.val := by
      rw [List.length_map]; omega
    rw [List.getD_eq_default _ _ hj', List.getD_eq_default _ _ (by omega), Int.cast_zero]

private theorem map_intCast_getD (b : List ℤ) (i : ℕ) :
    (b.map (Int.cast : ℤ → ℚ)).getD i 0 = (b.getD i 0 : ℚ) := by
  by_cases hi : i < b.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
      Int.cast_zero]

/-- Matrix entries of `selectIntRows A P` are the rows of `A` indexed by `P`. -/
theorem selectIntRows_toMatrix (A : IntTable) (P : List ℕ)
    (hP : ∀ p ∈ P, p < A.numRows) (k : Fin P.length) (j : Fin A.numCols) :
    (selectIntRows A P).toMatrix k j = A.toMatrix ⟨P[k.val], hP _ (List.getElem_mem k.isLt)⟩ j := by
  change RowTable.entry (selectIntRows A P) k.val j.val = RowTable.entry A P[k.val] j.val
  dsimp only [selectIntRows, RowTable.entry]
  rw [List.getD_eq_getElem (l := P.map _) _ (by simp [k.isLt]), List.getElem_map,
    getD_map_range _ 0 j.isLt]

private theorem mulVec_eq_of_pivotRows {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (S : Fin r → Fin m)
    (hspan : Submodule.span ℚ (Set.range fun k : Fin r => A.map (Int.cast : ℤ → ℚ) (S k)) =
      Submodule.span ℚ (Set.range (A.map (Int.cast : ℤ → ℚ))))
    (hrat : ∃ x₀ : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x₀ = fun i => (b i : ℚ))
    (x : Fin n → ℤ) (hsub : ∀ k : Fin r, (A *ᵥ x) (S k) = b (S k)) :
    A *ᵥ x = b := by
  obtain ⟨x₀, hx₀⟩ := hrat
  let z : Fin n → ℚ := fun j => (x j : ℚ) - x₀ j
  let kerZ : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v | v ⬝ᵥ z = 0 }
      add_mem' := fun {u v} hu hv => by
        change (u + v) ⬝ᵥ z = 0
        change u ⬝ᵥ z = 0 at hu; change v ⬝ᵥ z = 0 at hv
        rw [add_dotProduct, hu, hv, add_zero]
      zero_mem' := by change (0 : Fin n → ℚ) ⬝ᵥ z = 0; simp
      smul_mem' := fun c {v} hv => by
        change (c • v) ⬝ᵥ z = 0
        change v ⬝ᵥ z = 0 at hv
        rw [smul_dotProduct, hv, smul_zero] }
  have hsub_ker : Submodule.span ℚ (Set.range fun k : Fin r => A.map (Int.cast : ℤ → ℚ) (S k)) ≤
      kerZ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change A.map (Int.cast : ℤ → ℚ) (S k) ⬝ᵥ z = 0
    have h1 : A.map (Int.cast : ℤ → ℚ) (S k) ⬝ᵥ (fun j => (x j : ℚ)) = (b (S k) : ℚ) := by
      have hk := congrArg (Int.cast : ℤ → ℚ) (hsub k)
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hk
    have h2 : A.map (Int.cast : ℤ → ℚ) (S k) ⬝ᵥ x₀ = (b (S k) : ℚ) := congrFun hx₀ (S k)
    change A.map (Int.cast : ℤ → ℚ) (S k) ⬝ᵥ ((fun j => (x j : ℚ)) - x₀) = 0
    rw [dotProduct_sub, h1, h2, sub_self]
  rw [hspan] at hsub_ker
  funext i
  have hi_ker : A.map (Int.cast : ℤ → ℚ) i ∈ kerZ := hsub_ker (Submodule.subset_span ⟨i, rfl⟩)
  change A.map (Int.cast : ℤ → ℚ) i ⬝ᵥ ((fun j => (x j : ℚ)) - x₀) = 0 at hi_ker
  rw [dotProduct_sub, sub_eq_zero] at hi_ker
  have h2 : A.map (Int.cast : ℤ → ℚ) i ⬝ᵥ x₀ = (b i : ℚ) := congrFun hx₀ i
  apply Int.cast_injective (α := ℚ)
  simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hi_ker.trans h2

/-- A rational matrix with linearly independent rows induces a surjective `mulVecLin`. -/
theorem mulVecLin_surjective_of_rows_linearIndependent {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) ℚ) (hli : LinearIndependent ℚ M) :
    Function.Surjective M.mulVecLin := by
  have hker : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hsum : ∑ i : Fin r, v i • M i = 0 := by
      ext j
      have hj := congrFun hv j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Pi.zero_apply] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    have h0 := Fintype.linearIndependent_iff.mp hli v hsum
    exact funext h0
  have hrankT : Mᵀ.rank = r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker),
      Module.finrank_fin_fun]
  have hrank : M.rank = r := by rw [← Matrix.rank_transpose, hrankT]
  have htop : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← Matrix.rank, hrank, Module.finrank_fin_fun])
  exact LinearMap.range_eq_top.mp htop

/-- For a full-row-rank `AP`, `basisDiagEntry (intTableToRatTable AP) j` is positive and yields a
positive integer multiple of `e_j` inside the integer column span of `AP`. -/
theorem basisDiagEntry_spec {AP : IntTable}
    (hsurj : Function.Surjective (intTableToRatTable AP).toMatrix.mulVecLin)
    (j : Fin AP.numRows) :
    0 < basisDiagEntry (intTableToRatTable AP) j.val ∧
    ∃ x : Fin AP.numCols → ℤ,
      AP.toMatrix *ᵥ x = basisDiagEntry (intTableToRatTable AP) j.val • Pi.single j 1 := by
  set APrat := intTableToRatTable AP
  set ej : List ℚ := (List.range AP.numRows).map fun i => if i = j.val then (1 : ℚ) else 0
  have hej_vec : (fun i : Fin AP.numRows => ej.getD i.val 0) = Pi.single j (1 : ℚ) := by
    ext i
    dsimp only [ej]
    rw [getD_map_range _ 0 i.isLt]
    simp only [Pi.single_apply, Fin.ext_iff]
  obtain ⟨y0, hy0⟩ := hsurj (Pi.single j 1)
  have hy0' : APrat.toMatrix *ᵥ y0 = fun i : Fin AP.numRows => ej.getD i.val 0 := by
    rw [hej_vec]; exact hy0
  have hspec := ratSolve_spec ⟨APrat, ej⟩
  dsimp only at hspec
  cases hsol : (ratSolve ⟨APrat, ej⟩).solution with
  | none =>
    exact False.elim ((hspec.2.mp hsol) ⟨y0, hy0'⟩)
  | some y =>
    obtain ⟨hylen, hy_eq⟩ := hspec.1 y hsol
    have hD_eq : basisDiagEntry APrat j.val = (y.map fun q => (q.den : ℤ)).prod := by
      change (match (ratSolve ⟨APrat, ej⟩).solution with
        | none => (1 : ℤ)
        | some y => (y.map fun q : ℚ => (q.den : ℤ)).prod) = _
      rw [hsol]
    rw [hD_eq]
    have hD_pos : 0 < (y.map fun q => (q.den : ℤ)).prod := by
      refine List.prod_pos ?_
      intro d hd
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hd
      exact_mod_cast q.pos
    refine ⟨hD_pos, ?_⟩
    set D : ℤ := (y.map fun q => (q.den : ℤ)).prod
    have hdvd : ∀ k : Fin AP.numCols, ((y.getD k.val 0).den : ℤ) ∣ D := fun k => by
      have hk : k.val < y.length := hylen.symm ▸ k.isLt
      rw [List.getD_eq_getElem _ _ hk]
      exact List.dvd_prod (List.mem_map.mpr ⟨y[k.val], List.getElem_mem hk, rfl⟩)
    let x : Fin AP.numCols → ℤ := fun k =>
      (y.getD k.val 0).num * (D.ediv ((y.getD k.val 0).den : ℤ))
    refine ⟨x, ?_⟩
    have hx_cast : ∀ k : Fin AP.numCols, (x k : ℚ) = (D : ℚ) * y.getD k.val 0 := fun k => by
      set q := y.getD k.val 0
      have hdiv : (D.ediv (q.den : ℤ)) * (q.den : ℤ) = D := Int.ediv_mul_cancel (hdvd k)
      have hq : (q.num : ℚ) = q * (q.den : ℚ) := by
        calc (q.num : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) :=
              (div_mul_cancel₀ (q.num : ℚ) (Nat.cast_ne_zero.mpr q.pos.ne')).symm
          _ = q * (q.den : ℚ) := by rw [Rat.num_div_den]
      have hdivQ : ((D.ediv (q.den : ℤ) : ℤ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by exact_mod_cast hdiv
      dsimp only [x]
      push_cast
      rw [hq]
      linear_combination q * hdivQ
    funext i
    apply Int.cast_injective (α := ℚ)
    have hi : ((AP.toMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ fun k => y.getD k.val 0) i =
        Pi.single (M := fun _ : Fin AP.numRows => ℚ) j 1 i := by
      have h1 := congrFun hy_eq i
      have h2 : APrat.toMatrix = AP.toMatrix.map (Int.cast : ℤ → ℚ) :=
        intTableToRatTable_toMatrix AP
      rw [h2] at h1
      rwa [congrFun hej_vec i] at h1
    have hmul : ((AP.toMatrix *ᵥ x) i : ℚ) =
        (D : ℚ) * (Pi.single (M := fun _ : Fin AP.numRows => ℚ) j 1 i) := by
      calc ((AP.toMatrix *ᵥ x) i : ℚ)
          = ∑ k : Fin AP.numCols, (AP.toMatrix i k : ℚ) * (x k : ℚ) := by
            simp [Matrix.mulVec, dotProduct]
        _ = ∑ k : Fin AP.numCols, (AP.toMatrix i k : ℚ) * ((D : ℚ) * y.getD k.val 0) :=
            Finset.sum_congr rfl fun k _ => by rw [hx_cast k]
        _ = (D : ℚ) * ∑ k : Fin AP.numCols, (AP.toMatrix i k : ℚ) * y.getD k.val 0 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = (D : ℚ) * (Pi.single (M := fun _ : Fin AP.numRows => ℚ) j 1 i) := by
            simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using congrArg ((D : ℚ) * ·) hi
    rw [hmul]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, Int.cast_mul]
    split_ifs <;> simp

private theorem colsToRatTable_toMatrix_apply (r : ℕ) (H : List (List ℤ)) (i j : Fin r) :
    (colsToRatTable r H).toMatrix i j = ((H.getD j.val []).getD i.val 0 : ℚ) := by
  change RowTable.entry (colsToRatTable r H) i.val j.val = ((H.getD j.val []).getD i.val 0 : ℚ)
  dsimp only [colsToRatTable, RowTable.entry]
  rw [getD_map_range _ [] i.isLt, getD_map_range _ 0 j.isLt]

private theorem colsToRatTable_mulVec_injective {r : ℕ} {D : Fin r → ℤ} {H : List (List ℤ)}
    (hH : BasisInv r D H) :
    Function.Injective (colsToRatTable r H).toMatrix.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have hzero : ∀ k : ℕ, (hk : k < r) → z ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hrow : (∑ j : Fin r, ((H.getD j.val []).getD k 0 : ℚ) * z j) = 0 := by
        have h1 := congrFun hz ⟨k, hk⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
        refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans h1
        exact congrArg (· * z j) (colsToRatTable_toMatrix_apply r H ⟨k, hk⟩ j)
      have hterm : ∀ j : Fin r,
          ((H.getD j.val []).getD k 0 : ℚ) * z j =
            if j = ⟨k, hk⟩ then ((H.getD k []).getD k 0 : ℚ) * z ⟨k, hk⟩ else 0 := fun j => by
        rcases lt_trichotomy j.val k with hjk | hjk | hjk
        · have hne : j ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hzj : z j = 0 := ih j.val hjk j.isLt
          simp only [hne, ↓reduceIte, hzj, mul_zero]
        · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hj; simp only [↓reduceIte]; rfl
        · have hne : j ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp only [hne, ↓reduceIte, hH.upper_zero j.val j.isLt k hjk, Int.cast_zero, zero_mul]
      have hsum : (∑ j : Fin r, ((H.getD j.val []).getD k 0 : ℚ) * z j) =
          ((H.getD k []).getD k 0 : ℚ) * z ⟨k, hk⟩ := by
        calc (∑ j : Fin r, ((H.getD j.val []).getD k 0 : ℚ) * z j)
            = ∑ j : Fin r, if j = ⟨k, hk⟩ then ((H.getD k []).getD k 0 : ℚ) * z ⟨k, hk⟩ else 0 :=
              Finset.sum_congr rfl fun j _ => hterm j
          _ = ((H.getD k []).getD k 0 : ℚ) * z ⟨k, hk⟩ := by
              rw [Finset.sum_ite_eq' Finset.univ (⟨k, hk⟩ : Fin r)]
              simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsum] at hrow
      have hdiag : ((H.getD k []).getD k 0 : ℚ) ≠ 0 := by
        exact_mod_cast (hH.diag_pos ⟨k, hk⟩).ne'
      exact (mul_eq_zero.mp hrow).resolve_left hdiag
  exact funext fun k => hzero k.val k.isLt

private theorem mem_colSpan_iff_exists_mulVec {r : ℕ} (H : List (List ℤ)) (v : Fin r → ℤ) :
    v ∈ colSpan r H ↔
      ∃ z : Fin (colsToRatTable r H).numCols → ℤ,
        (colsToRatTable r H).toMatrix *ᵥ (fun j => (z j : ℚ)) =
          fun i : Fin (colsToRatTable r H).numRows =>
            (v (Fin.cast (show (colsToRatTable r H).numRows = r from rfl) i) : ℚ) := by
  have hnum : (colsToRatTable r H).numCols = r := rfl
  rw [colSpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun j => z (Fin.cast hnum j), ?_⟩
    funext i
    let i' : Fin r := Fin.cast (show (colsToRatTable r H).numRows = r from rfl) i
    have hi := congrFun hz i'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecOfList] at hi
    change (∑ j : Fin r, (colsToRatTable r H).toMatrix i' j * (z j : ℚ)) = (v i' : ℚ)
    rw [← hi]; push_cast
    exact Finset.sum_congr rfl fun j _ => by
      rw [colsToRatTable_toMatrix_apply r H i' j, mul_comm]
  · rintro ⟨z, hz⟩
    refine ⟨fun j => z (Fin.cast hnum.symm j), ?_⟩
    funext i
    have hi : (∑ j : Fin r, (colsToRatTable r H).toMatrix i j * (z (Fin.cast hnum.symm j) : ℚ)) =
        (v i : ℚ) := congrFun hz ⟨i.val, i.isLt⟩
    apply Int.cast_injective (α := ℚ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecOfList]
    push_cast
    rw [← hi]
    exact Finset.sum_congr rfl fun j _ => by
      rw [colsToRatTable_toMatrix_apply r H i j, mul_comm]

private theorem exists_mulVec_iff_mem_cols_span (AP : IntTable) (v : Fin AP.numRows → ℤ) :
    (∃ x : Fin AP.numCols → ℤ, AP.toMatrix *ᵥ x = v) ↔
      v ∈ Submodule.span ℤ
        { u | ∃ c < (intTableCols AP).length,
            u = vecOfList AP.numRows ((intTableCols AP).getD c []) } := by
  have hset : { u : Fin AP.numRows → ℤ | ∃ c < (intTableCols AP).length,
      u = vecOfList AP.numRows ((intTableCols AP).getD c []) } =
      Set.range (fun c : Fin AP.numCols => fun i : Fin AP.numRows => AP.toMatrix i c) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_range, intTableCols, List.length_map,
      List.length_range]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨⟨c, hc⟩, ?_⟩
      funext i
      dsimp only [vecOfList]
      rw [getD_map_range _ [] hc, getD_map_range _ 0 i.isLt, RowTable.toMatrix_apply]
    · rintro ⟨c, rfl⟩
      refine ⟨c.val, c.isLt, ?_⟩
      funext i
      dsimp only [vecOfList]
      rw [getD_map_range _ [] c.isLt, getD_map_range _ 0 i.isLt, RowTable.toMatrix_apply]
  rw [hset, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, funext fun i => by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hx i⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, funext fun i => by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hx i⟩

private theorem abs_entry_le_sum_abs (T : IntTable) (i : Fin T.numRows) (c : Fin T.numCols) :
    |T.entry i.val c.val| ≤ ∑ c' : Fin T.numCols, ∑ i' : Fin T.numRows, |T.toMatrix i' c'| := by
  rw [← RowTable.toMatrix_apply (T := T) i c]
  have h1 : |T.toMatrix i c| ≤ ∑ i' : Fin T.numRows, |T.toMatrix i' c| :=
    Finset.single_le_sum (f := fun i' => |T.toMatrix i' c|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  have h2 : ∑ i' : Fin T.numRows, |T.toMatrix i' c| ≤
      ∑ c' : Fin T.numCols, ∑ i' : Fin T.numRows, |T.toMatrix i' c'| :=
    Finset.single_le_sum (f := fun c' => ∑ i' : Fin T.numRows, |T.toMatrix i' c'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c)
  exact h1.trans h2

/-- Correctness of `diophantineDecide`: it returns `true` iff `(A, b)` has an integer solution. -/
theorem diophantineDecide_eq_true_iff (sys : IntTable × List ℤ) :
    diophantineDecide sys = true ↔ sys ∈ IntLinearSystemFeasibility := by
  rcases sys with ⟨A, b⟩
  dsimp only [diophantineDecide, IntLinearSystemFeasibility]
  set Arat := intTableToRatTable A
  set brat := b.map (Int.cast : ℤ → ℚ)
  have hsolve0 := ratSolve_spec ⟨Arat, brat⟩
  dsimp only at hsolve0
  cases hsol0 : (ratSolve ⟨Arat, brat⟩).solution with
  | none =>
    simp only [Bool.false_eq_true, false_iff, Set.mem_ofPred_eq]
    intro ⟨x, hx⟩
    refine (hsolve0.2.mp hsol0) ⟨fun j => (x j : ℚ), ?_⟩
    funext i
    rw [intTableToRatTable_toMatrix, map_intCast_getD]
    have hi := congrArg (Int.cast : ℤ → ℚ) (congrFun hx i)
    change (∑ j : Fin A.numCols, (A.toMatrix i j : ℚ) * (x j : ℚ)) = (b.getD i.val 0 : ℚ)
    simpa [Matrix.mulVec, dotProduct] using hi
  | some x0 =>
    have hrat_ex : ∃ y : Fin A.numCols → ℚ,
        A.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ y = fun i => (b.getD i.val 0 : ℚ) := by
      refine ⟨fun j => x0.getD j.val 0, ?_⟩
      have h := (hsolve0.1 x0 hsol0).2
      rw [intTableToRatTable_toMatrix] at h
      funext i
      have hi := congrFun h i
      rwa [map_intCast_getD] at hi
    set elim := rationalElim Arat
    set P := elim.pivotRows
    set r := P.length
    have helim := rationalElim_spec Arat
    have hP_lt : ∀ p ∈ P, p < A.numRows :=
      (bareissElim_inv (clearDenoms_wellFormed Arat)).row_lt
    let S : Fin r → Fin A.numRows := fun k => ⟨P[k.val], hP_lt _ (List.getElem_mem k.isLt)⟩
    have hArat : Arat.toMatrix = A.toMatrix.map (Int.cast : ℤ → ℚ) :=
      intTableToRatTable_toMatrix A
    have hspan_rows :
        Submodule.span ℚ (Set.range fun k : Fin r => A.toMatrix.map (Int.cast : ℤ → ℚ) (S k)) =
        Submodule.span ℚ (Set.range (A.toMatrix.map (Int.cast : ℤ → ℚ))) := by
      rw [← hArat]
      exact helim.2.2.2.2.2.2.2.2.2.1
    split_ifs with hr0
    · simp only [true_iff, Set.mem_ofPred_eq]
      refine ⟨0, mulVec_eq_of_pivotRows A.toMatrix (fun i => b.getD i.val 0) S hspan_rows
        hrat_ex 0 fun k => ?_⟩
      exact absurd k.isLt (by omega)
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      set AP := selectIntRows A P
      set APrat := intTableToRatTable AP
      set bP := P.map fun p => b.getD p 0
      set bPrat := bP.map (Int.cast : ℤ → ℚ)
      set Ds := (List.range r).map fun j => basisDiagEntry APrat j
      set H0 := diagBasis r Ds
      set cols := intTableCols AP
      set Hfinal := insertAllCols r cols H0
      set Hrat := colsToRatTable r Hfinal
      have hAP_mat : APrat.toMatrix = fun k : Fin r => A.toMatrix.map (Int.cast : ℤ → ℚ) (S k) := by
        ext k j
        rw [intTableToRatTable_toMatrix]
        change (AP.toMatrix ⟨k.val, k.isLt⟩ ⟨j.val, j.isLt⟩ : ℚ) =
          (A.toMatrix (S ⟨k.val, k.isLt⟩) ⟨j.val, j.isLt⟩ : ℚ)
        exact congrArg (Int.cast : ℤ →
          ℚ) (selectIntRows_toMatrix A P hP_lt ⟨k.val, k.isLt⟩ ⟨j.val, j.isLt⟩)
      have hli : LinearIndependent ℚ APrat.toMatrix := by
        rw [hAP_mat, ← hArat]
        exact helim.2.2.2.2.2.2.2.2.1
      have hsurj : Function.Surjective APrat.toMatrix.mulVecLin :=
        mulVecLin_surjective_of_rows_linearIndependent APrat.toMatrix hli
      let D : Fin r → ℤ := fun j => basisDiagEntry APrat j.val
      have hD_spec : ∀ j : Fin r, 0 < D j ∧ ∃ x : Fin A.numCols → ℤ,
          AP.toMatrix *ᵥ x = D j • Pi.single j 1 :=
        fun j => basisDiagEntry_spec hsurj j
      have hDs_get : ∀ j : Fin r, Ds.getD j.val 1 = D j := fun j => by
        dsimp only [Ds, D]; exact getD_map_range _ 1 j.isLt
      have hH0_inv : BasisInv r D H0 := by
        refine ⟨by simp [H0, diagBasis], fun j hj => by
            dsimp only [H0, diagBasis]; rw [getD_map_range _ [] hj]; simp,
          fun j hj i hij => by
            dsimp only [H0, diagBasis]
            rw [getD_map_range _ [] hj, getD_map_range _ 0 (hij.trans hj)]
            simp [Nat.ne_of_lt hij],
          fun j => by
            dsimp only [H0, diagBasis]
            rw [getD_map_range _ [] j.isLt, getD_map_range _ 0 j.isLt]
            simp only [↓reduceIte, hDs_get j]; exact (hD_spec j).1,
          fun j => by
            dsimp only [H0, diagBasis]
            rw [getD_map_range _ [] j.isLt, getD_map_range _ 0 j.isLt]
            simp only [↓reduceIte, hDs_get j, le_refl],
          fun j hj i hi hij => by
            dsimp only [H0, diagBasis]
            rw [getD_map_range _ [] hj, getD_map_range _ 0 hi]
            simp [Nat.ne_of_gt hij],
          fun j i hij => by
            dsimp only [H0, diagBasis]
            rw [getD_map_range _ [] j.isLt, getD_map_range _ 0 i.isLt]
            simp [Nat.ne_of_gt hij, (hD_spec i).1]⟩
      let B0 : ℤ := (∑ j : Fin r, D j) +
        ∑ c : Fin AP.numCols, ∑ i : Fin AP.numRows, |AP.toMatrix i c|
      have hD_le_B0 : ∀ j : Fin r, D j ≤ B0 := fun j => by
        have h1 : D j ≤ ∑ k : Fin r, D k :=
          Finset.single_le_sum (fun k _ => (hD_spec k).1.le) (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ c : Fin AP.numCols, ∑ i : Fin AP.numRows, |AP.toMatrix i c| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hB0_nonneg : 0 ≤ B0 := (hD_spec ⟨0, hr_pos⟩).1.le.trans (hD_le_B0 ⟨0, hr_pos⟩)
      have hAP_rows : AP.numRows = r := rfl
      have hcol_len : ∀ c < cols.length, (cols.getD c []).length = r := fun c hc => by
        have hc' : c < AP.numCols := by
          simpa only [cols, intTableCols, List.length_map, List.length_range] using hc
        have hget : cols.getD c [] = (List.range AP.numRows).map fun i => AP.entry i c :=
          getD_map_range _ [] hc'
        rw [hget, List.length_map, List.length_range]; exact hAP_rows
      have hcol_bd : ∀ c < cols.length, ∀ i, |(cols.getD c []).getD i 0| ≤ B0 := fun c hc i => by
        have hc' : c < AP.numCols := by
          simpa only [cols, intTableCols, List.length_map, List.length_range] using hc
        have hget : cols.getD c [] = (List.range AP.numRows).map fun i => AP.entry i c :=
          getD_map_range _ [] hc'
        rw [hget]
        by_cases hi : i < AP.numRows
        · rw [getD_map_range _ 0 hi]
          have h1 : 0 ≤ ∑ k : Fin r, D k := Finset.sum_nonneg fun k _ => (hD_spec k).1.le
          have h2 : |AP.entry i c| ≤
              ∑ c' : Fin AP.numCols, ∑ i' : Fin AP.numRows, |AP.toMatrix i' c'| :=
            abs_entry_le_sum_abs AP ⟨i, hi⟩ ⟨c, hc'⟩
          dsimp only [B0]; linarith
        · rw [List.getD_eq_default _ _ (by rw [List.length_map, List.length_range]; omega),
          abs_zero]
          exact hB0_nonneg
      obtain ⟨hHf_inv, hHf_span⟩ :=
        insertAllCols_spec hr_pos hD_le_B0 hB0_nonneg hcol_len hcol_bd hH0_inv
      have hH0_le_cols : colSpan r H0 ≤ Submodule.span ℤ
          { u | ∃ c < cols.length, u = vecOfList r (cols.getD c []) } := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        have hcol_eq : vecOfList r (H0.getD j.val []) = D j • Pi.single j 1 := by
          ext i
          dsimp only [vecOfList, H0, diagBasis]
          rw [getD_map_range _ [] j.isLt, getD_map_range _ 0 i.isLt, hDs_get j]
          simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, Fin.ext_iff]
          split_ifs <;> simp
        dsimp only; rw [hcol_eq]
        exact (exists_mulVec_iff_mem_cols_span AP _).mp (hD_spec j).2
      have hspan_AP : colSpan r Hfinal = Submodule.span ℤ
          { u | ∃ c < cols.length, u = vecOfList r (cols.getD c []) } := by
        rw [hHf_span, sup_eq_right.mpr hH0_le_cols]
      have hHrat_inj : Function.Injective Hrat.toMatrix.mulVecLin :=
        colsToRatTable_mulVec_injective hHf_inv
      have hHrat_surj : Function.Surjective Hrat.toMatrix.mulVecLin :=
        LinearMap.injective_iff_surjective.mp hHrat_inj
      have hsolveH := ratSolve_spec ⟨Hrat, bPrat⟩
      dsimp only at hsolveH
      have hHrows : Hrat.numRows = r := rfl
      have hbP_vec : (fun i : Fin Hrat.numRows => bPrat.getD i.val 0) =
          fun i : Fin Hrat.numRows => (b.getD (S (Fin.cast hHrows i)).val 0 : ℚ) := by
        ext i
        rw [map_intCast_getD]
        dsimp only [bP, S]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact i.isLt), List.getElem_map]
        rfl
      cases hsolH : (ratSolve ⟨Hrat, bPrat⟩).solution with
      | none =>
        obtain ⟨y0, hy0⟩ := hHrat_surj (fun i : Fin r => bPrat.getD i.val 0)
        exact False.elim ((hsolveH.2.mp hsolH) ⟨y0, hy0⟩)
      | some y =>
        obtain ⟨hylen, hy_eq⟩ := hsolveH.1 y hsolH
        have hylen_r : y.length = r := hylen
        rw [hbP_vec] at hy_eq
        simp only [List.all_eq_true, decide_eq_true_eq, Set.mem_ofPred_eq]
        constructor
        · intro hall
          let z : Fin Hrat.numCols → ℤ := fun j => (y.getD j.val 0).num
          have hz_eq : (fun j : Fin Hrat.numCols => (z j : ℚ)) =
              fun j : Fin Hrat.numCols => y.getD j.val 0 := by
            funext j
            have hj : j.val < y.length := hylen_r.symm ▸ j.isLt
            have hden1 : (y.getD j.val 0).den = 1 := by
              rw [List.getD_eq_getElem _ _ hj]
              exact hall _ (List.getElem_mem hj)
            have hq := Rat.num_div_den (y.getD j.val 0)
            rw [hden1] at hq
            simpa [z] using hq
          have hbP_in_H : (fun i : Fin r => b.getD (S i).val 0) ∈ colSpan r Hfinal :=
            (mem_colSpan_iff_exists_mulVec Hfinal _).mpr ⟨z, by rw [hz_eq]; exact hy_eq⟩
          rw [hspan_AP] at hbP_in_H
          obtain ⟨x, hxAP⟩ := (exists_mulVec_iff_mem_cols_span AP _).mpr hbP_in_H
          refine ⟨x, mulVec_eq_of_pivotRows A.toMatrix (fun i => b.getD i.val 0) S hspan_rows
            hrat_ex x fun k => ?_⟩
          have hk := congrFun hxAP k
          simp only [Matrix.mulVec, dotProduct] at hk ⊢
          rw [← hk]
          exact Finset.sum_congr rfl fun j _ =>
            congrArg (· * x j) (selectIntRows_toMatrix A P hP_lt k j).symm
        · rintro ⟨x, hx⟩
          have hxAP : AP.toMatrix *ᵥ x = fun i : Fin r => b.getD (S i).val 0 := by
            funext k
            have hk := congrFun hx (S k)
            simp only [Matrix.mulVec, dotProduct] at hk ⊢
            rw [← hk]
            exact Finset.sum_congr rfl fun j _ =>
              congrArg (· * x j) (selectIntRows_toMatrix A P hP_lt k j)
          have hbP_in : (fun i : Fin r => b.getD (S i).val 0) ∈ colSpan r Hfinal := by
            rw [hspan_AP]
            exact (exists_mulVec_iff_mem_cols_span AP _).mp ⟨x, hxAP⟩
          obtain ⟨z, hz⟩ := (mem_colSpan_iff_exists_mulVec Hfinal _).mp hbP_in
          have hyz : (fun j : Fin Hrat.numCols => y.getD j.val 0) =
              fun j : Fin Hrat.numCols => (z j : ℚ) :=
            hHrat_inj (by change Hrat.toMatrix *ᵥ _ = Hrat.toMatrix *ᵥ _; rw [hy_eq, hz])
          intro q hq
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          have hjr : j < r := hylen_r ▸ hj
          have hqj : y[j] = (z ⟨j, hjr⟩ : ℚ) := by
            have h1 := congrFun hyz ⟨j, hjr⟩
            rwa [List.getD_eq_getElem _ _ hj] at h1
          rw [hqj, Rat.den_intCast]

end Correctness

end CslibFrontier.Computability.Complexity.Problems.Diophantine
