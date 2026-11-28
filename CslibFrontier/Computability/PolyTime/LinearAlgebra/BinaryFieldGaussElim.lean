module

public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary-Field Arithmetic and Gaussian Elimination

This module implements polynomial-time fixed-width coordinate arithmetic (`bfZero`, `bfOne`,
`bfAdd`, `bfIsZero`, Frobenius inversion `bfInv`) and reduced row echelon form (RREF) Gaussian
elimination (`bfRref`), right-kernel basis extraction (`bfKernelBasis`), and affine linear system
solving (`bfSolveAffine`) over finite binary extension fields `Cslib.BinaryField w`, proving both
exact algebraic correctness and multi-tape Turing-machine polynomial-time certificates.

## Main definitions

* `CslibFrontier.Computability.PolyTime.LinearAlgebra.bfZero`, `bfOne`, `bfAdd`, `bfIsZero`,
  `bfInv`: fixed-width `Cslib.BinaryField w` coordinate arithmetic on bit lists.
* `CslibFrontier.Computability.PolyTime.LinearAlgebra.bfRref`: RREF Gaussian elimination over
  `Cslib.BinaryField w`.
* `CslibFrontier.Computability.PolyTime.LinearAlgebra.bfKernelBasis`: linearly independent basis
  of `{x | A x = 0}`.
* `CslibFrontier.Computability.PolyTime.LinearAlgebra.bfSolveAffine`: particular solution and
  right-kernel basis for `A x = b`.

## Main results

* `CslibFrontier.Computability.PolyTime.LinearAlgebra.fieldOfBits_bfInv`: Frobenius inversion
  correctness in `Cslib.BinaryField w`.
* `CslibFrontier.Computability.PolyTime.LinearAlgebra.bfKernelBasis_spec`,
  `CslibFrontier.Computability.PolyTime.LinearAlgebra.bfSolveAffine_spec`: soundness, linear
  independence, and completeness of the computed kernel basis and affine solution set.
* `CslibFrontier.Computability.PolyTime.LinearAlgebra.computableInPolyTime_bfInv`,
  `computableInPolyTime_bfRref`, `computableInPolyTime_bfKernelBasis`,
  `computableInPolyTime_bfSolveAffine`: multi-tape polynomial-time certificates.
-/

public section

namespace CslibFrontier.Computability.PolyTime.LinearAlgebra

open Cslib Cslib.BinaryField Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Fixed-width binary-field word arithmetic -/

/-- The `w`-bit all-zero word representing `0` in `BinaryField w`. -/
def bfZero (w : ℕ) : List Bool :=
  List.replicate w false

/-- The `w`-bit word representing `1` in the power basis (`[true, false, ..., false]`). -/
def bfOne (w : ℕ) : List Bool :=
  (List.range w).map fun i => decide (i = 0)

/-- Coordinatewise XOR addition of two `w`-bit words. -/
def bfAdd (w : ℕ) (a b : List Bool) : List Bool :=
  (List.range w).map fun i => a.getD i false ^^ b.getD i false

/-- Zero test on the first `w` bits of a word. -/
def bfIsZero (w : ℕ) (a : List Bool) : Bool :=
  !((List.range w).any fun i => a.getD i false)

/-- One squaring-and-multiply step for Frobenius inversion `a ↦ a ^ (2^w - 2)`. -/
def bfInvStep (tab : List (List (List Bool))) (st : List Bool × List Bool) :
    List Bool × List Bool :=
  (fieldMul tab st.1 (fieldMul tab st.2 st.2), fieldMul tab st.2 st.2)

/-- Multiplicative inverse in `BinaryField w` using `a⁻¹ = a ^ (2^w - 2) = ∏_{j=1}^{w-1} a^(2^j)`
(returning `0` on `0`). -/
def bfInv (tab : List (List (List Bool))) (a : List Bool) : List Bool :=
  if bfIsZero tab.length a then bfZero tab.length
  else ((bfInvStep tab)^[tab.length - 1] (bfOne tab.length, a)).1

theorem length_bfZero (w : ℕ) : (bfZero w).length = w := by
  simp [bfZero]

theorem length_bfOne (w : ℕ) : (bfOne w).length = w := by
  simp [bfOne]

theorem length_bfAdd (w : ℕ) (a b : List Bool) : (bfAdd w a b).length = w := by
  simp [bfAdd]

theorem length_bfInv (tab : List (List (List Bool))) (a : List Bool) :
    (bfInv tab a).length = tab.length := by
  unfold bfInv
  split_ifs
  · exact length_bfZero _
  · rcases Nat.eq_zero_or_pos (tab.length - 1) with h0 | hpos
    · rw [h0]
      exact length_bfOne _
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk, Function.iterate_succ_apply']
      exact length_fieldMul _ _ _

theorem fieldOfBits_bfZero {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (B : Module.Basis (Fin w) (ZMod 2) F) :
    fieldOfBits B (bfZero w) = 0 := by
  apply B.repr.injective
  ext u
  simp [repr_fieldOfBits, bfZero, List.getD_eq_getElem?_getD, bitEquiv_symm_false]

theorem fieldOfBits_bfOne {w : ℕ} (hw : w ≠ 0) :
    fieldOfBits (BinaryField.basis hw) (bfOne w) = 1 := by
  rw [← fieldOfBits_one hw]
  apply (BinaryField.basis hw).repr.injective
  ext u
  rw [repr_fieldOfBits, repr_fieldOfBits]
  congr 1
  simp only [bfOne, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range u.isLt,
    Option.map_some, Option.getD_some]
  rcases Nat.eq_zero_or_pos (u : ℕ) with hu | hu
  · simp [hu]
  · simp [hu.ne']

theorem fieldOfBits_bfAdd {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (B : Module.Basis (Fin w) (ZMod 2) F) (a b : List Bool) :
    fieldOfBits B (bfAdd w a b) = fieldOfBits B a + fieldOfBits B b := by
  apply B.repr.injective
  ext u
  rw [map_add, Finsupp.add_apply, repr_fieldOfBits, repr_fieldOfBits, repr_fieldOfBits]
  have hget : (bfAdd w a b).getD u false = (a.getD u false ^^ b.getD u false) := by
    simp [bfAdd, List.getD_eq_getElem?_getD, u.isLt]
  rw [hget]
  cases a.getD u false <;> cases b.getD u false <;> decide

theorem bfIsZero_eq_true_iff {F : Type*} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (B : Module.Basis (Fin w) (ZMod 2) F) (a : List Bool) :
    bfIsZero w a = true ↔ fieldOfBits B a = 0 := by
  constructor
  · intro h
    simp only [bfIsZero, Bool.not_eq_true', List.any_eq_false, List.mem_range] at h
    apply B.repr.injective
    ext u
    rw [repr_fieldOfBits, map_zero, Finsupp.zero_apply]
    have hu : a.getD u false = false := Bool.eq_false_iff.mpr (h u u.isLt)
    rw [hu, bitEquiv_symm_false]
  · intro h
    simp only [bfIsZero, Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro i hi htrue
    have hrep := congrArg (fun x => B.repr x ⟨i, hi⟩) h
    rw [repr_fieldOfBits, map_zero, Finsupp.zero_apply, htrue] at hrep
    exact absurd hrep (by decide)

theorem fieldOfBits_bfInv {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) (a : List Bool) :
    fieldOfBits (BinaryField.basis hw) (bfInv tab a) =
      (fieldOfBits (BinaryField.basis hw) a)⁻¹ := by
  unfold bfInv
  rw [htab.1]
  by_cases hz : bfIsZero w a = true
  · rw [ite_eq_left hz, fieldOfBits_bfZero, (bfIsZero_eq_true_iff (BinaryField.basis hw) a).mp hz,
      inv_zero]
  · rw [ite_eq_right hz]
    have hne : fieldOfBits (BinaryField.basis hw) a ≠ 0 := fun h0 =>
      hz ((bfIsZero_eq_true_iff (BinaryField.basis hw) a).mpr h0)
    set x := fieldOfBits (BinaryField.basis hw) a
    have hiter : ∀ k : ℕ,
        fieldOfBits (BinaryField.basis hw) ((bfInvStep tab)^[k] (bfOne w, a)).1 =
          x ^ (2 ^ (k + 1) - 2) ∧
        fieldOfBits (BinaryField.basis hw) ((bfInvStep tab)^[k] (bfOne w, a)).2 =
          x ^ (2 ^ k) := by
      intro k
      induction k with
      | zero => simp [x, fieldOfBits_bfOne hw]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        dsimp only [bfInvStep]
        rw [fieldOfBits_fieldMul htab, fieldOfBits_fieldMul htab, ih.1, ih.2]
        constructor
        · rw [← pow_add, ← pow_add]
          congr 1
          have h2 : 2 ≤ 2 ^ (k + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ k + 2 ^ k := by
            rw [pow_succ, pow_succ]; ring
          omega
        · rw [← pow_add]
          congr 1
          rw [pow_succ]; ring
    have hfin := (hiter (w - 1)).1
    have hw1 : w - 1 + 1 = w := by omega
    rw [hw1] at hfin
    rw [hfin]
    have hcard : Fintype.card (BinaryField w) = 2 ^ w := BinaryField.card hw
    have hpow1 : x ^ (2 ^ w - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one x hne
    have hmul : x * x ^ (2 ^ w - 2) = 1 := by
      have hge : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [← pow_succ', show 2 ^ w - 2 + 1 = 2 ^ w - 1 by omega]
      exact hpow1
    exact eq_inv_of_mul_eq_one_right hmul

/-! ### 2. Polynomial-time certificates for binary-field operations -/

@[fun_prop]
theorem computableInPolyTime_bfZero :
    ComputableInPolyTime bfZero encUnary encBits := by
  unfold bfZero
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfOne :
    ComputableInPolyTime bfOne encUnary encBits := by
  unfold bfOne
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfAdd :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => bfAdd p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  unfold bfAdd
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfAdd' {α : Type} {enc : α ↪ List Bool}
    {w : α → ℕ} {a b : α → List Bool}
    (hw : ComputableInPolyTime w enc encUnary)
    (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => bfAdd (w x) (a x) (b x)) enc encBits :=
  computableInPolyTime_bfAdd.comp (hw.prod (ha.prod hb))

@[fun_prop]
theorem computableInPolyTime_bfIsZero :
    ComputableInPolyTime (fun p : ℕ × List Bool => bfIsZero p.1 p.2)
      (encPair encUnary encBits) encBool := by
  unfold bfIsZero
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfIsZero' {α : Type} {enc : α ↪ List Bool}
    {w : α → ℕ} {a : α → List Bool}
    (hw : ComputableInPolyTime w enc encUnary)
    (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x => bfIsZero (w x) (a x)) enc encBool :=
  computableInPolyTime_bfIsZero.comp (hw.prod ha)

@[fun_prop]
theorem computableInPolyTime_bfInv :
    ComputableInPolyTime (fun p : List (List (List Bool)) × List Bool => bfInv p.1 p.2)
      (encPair encTable encBits) encBits := by
  have hstep : ComputableInPolyTime
      (fun q : List (List (List Bool)) × (List Bool × List Bool) => bfInvStep q.1 q.2)
      (encPair encTable (encPair encBits encBits)) (encPair encBits encBits) := by
    unfold bfInvStep
    fun_prop
  have hiter := (iterateWith_spec
    (encIn := encPair encTable encBits)
    (encPar := encTable)
    (encState := encPair encBits encBits)
    (par := Prod.fst)
    (count := fun p => p.1.length - 1)
    (init := fun p => (bfOne p.1.length, p.2))
    (step := bfInvStep)
    (fst encTable encBits)
    (by fun_prop)
    (by fun_prop)
    hstep
    (fun p _ st => st.1.length ≤ p.1.length ∧ st.2.length ≤ max p.1.length p.2.length)
    (fun p => ⟨by simp [length_bfOne], le_max_right _ _⟩)
    (fun p _ _ _ _ => ⟨by simp [bfInvStep, length_fieldMul],
      by simp [bfInvStep, length_fieldMul]⟩)
    (size := fun p => 3 * p.1.length + p.2.length + 1)
    (by
      have hlen : ComputableInPolyTime
          (fun p : List (List (List Bool)) × List Bool => 3 * p.1.length + p.2.length + 1)
          (encPair encTable encBits) encUnary := by fun_prop
      exact hlen.polyBounded)
    (fun p _ st _ h => by
      simp only [length_encPair, encBits_apply]
      omega)).1
  have hfst := hiter.fst'
  have hcond : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool => bfIsZero p.1.length p.2)
      (encPair encTable encBits) encBool := by fun_prop
  have hz : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List Bool => bfZero p.1.length)
      (encPair encTable encBits) encBits := by fun_prop
  simpa only [bfInv] using hcond.ite hz hfst

@[fun_prop]
theorem computableInPolyTime_bfInv' {α : Type} {enc : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {a : α → List Bool}
    (htab : ComputableInPolyTime tab enc encTable)
    (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x => bfInv (tab x) (a x)) enc encBits :=
  computableInPolyTime_bfInv.comp (htab.prod ha)

/-! ### 1. RREF Gaussian elimination, kernel basis, and affine solver -/

/-- Encoding for a matrix of `w`-bit binary-field words (`nrows × ncols`). -/
abbrev encMatrix : List (List (List Bool)) ↪ List Bool :=
  encList (encList encBits)

/-- Encoding for the RREF fold state `(pivRow, pivCols, rows)`. -/
abbrev encRrefState : (ℕ × List ℕ × List (List (List Bool))) ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) encMatrix)

/-- Swap rows `i` and `j` of a list-of-rows matrix. -/
def bfSwapRows (rows : List (List (List Bool))) (i j : ℕ) : List (List (List Bool)) :=
  (List.range rows.length).map fun r =>
    if r == i then rows.getD j []
    else if r == j then rows.getD i []
    else rows.getD r []

/-- Scale row `pivRow` so entry `(pivRow, c)` becomes `1` and eliminate column `c` from all
other rows. -/
def bfElimPivot (tab : List (List (List Bool))) (ncols pivRow c : ℕ)
    (swapped : List (List (List Bool))) : List (List (List Bool)) :=
  let invPiv := bfInv tab ((swapped.getD pivRow []).getD c [])
  let scaledPiv : List (List Bool) :=
    (List.range ncols).map fun j =>
      fieldMul tab invPiv ((swapped.getD pivRow []).getD j [])
  (List.range swapped.length).map fun r =>
    if r == pivRow then scaledPiv
    else
      (List.range ncols).map fun j =>
        bfAdd tab.length ((swapped.getD r []).getD j [])
          (fieldMul tab ((swapped.getD r []).getD c []) (scaledPiv.getD j []))

/-- One pivot-elimination step on column `c` of a `nrows × ncols` binary-field matrix. -/
def bfRrefStep (tab : List (List (List Bool))) (ncols : ℕ)
    (st : ℕ × List ℕ × List (List (List Bool))) (c : ℕ) :
    ℕ × List ℕ × List (List (List Bool)) :=
  let optP := ((List.range st.2.2.length).drop st.1).find? fun r =>
    !bfIsZero tab.length ((st.2.2.getD r []).getD c [])
  if optP.isSome then
    (st.1 + 1, st.2.1 ++ [c], bfElimPivot tab ncols st.1 c (bfSwapRows st.2.2 st.1 (optP.getD 0)))
  else st

/-- Run RREF Gaussian elimination across the first `elimCols` columns of an
`nrows × ncols` matrix. -/
def bfRref (tab : List (List (List Bool))) (ncols elimCols : ℕ)
    (rows : List (List (List Bool))) : ℕ × List ℕ × List (List (List Bool)) :=
  (List.range elimCols).foldl (bfRrefStep tab ncols) (0, [], rows)

/-- Build the canonical kernel basis vector attached to a free column `f < elimCols`. -/
def bfKernelVec (w elimCols : ℕ) (pivCols : List ℕ) (rrefRows : List (List (List Bool)))
    (f : ℕ) : List (List Bool) :=
  (List.range elimCols).map fun j =>
    if j == f then bfOne w
    else if pivCols.idxOf j < pivCols.length then (rrefRows.getD (pivCols.idxOf j) []).getD f []
    else bfZero w

/-- Compute a linearly independent basis of the right kernel `{x | A x = 0}` for an
`nrows × ncols` binary-field matrix `rows`. -/
def bfKernelBasis (tab : List (List (List Bool))) (ncols : ℕ)
    (rows : List (List (List Bool))) : List (List (List Bool)) :=
  let st := bfRref tab ncols ncols rows
  ((List.range ncols).filter fun f => !(st.2.1.any fun pc => pc == f)).map
    (bfKernelVec tab.length ncols st.2.1 st.2.2)

/-- Extract a particular solution `x₀` from an RREF-reduced augmented matrix `[A | b]`
of width `ncols + 1`. -/
def bfParticularSol (w ncols : ℕ) (pivCols : List ℕ) (rrefRows : List (List (List Bool))) :
    List (List Bool) :=
  (List.range ncols).map fun j =>
    if pivCols.idxOf j < pivCols.length then (rrefRows.getD (pivCols.idxOf j) []).getD ncols []
    else bfZero w

/-- Solve an affine system `A x = b` over `BinaryField w` given the `nrows × (ncols + 1)`
augmented matrix `augRows = [A | b]`. Returns `(x₀, basis)` where `basis` is a basis of `ker A`
and `x₀` satisfies `A x₀ = b` whenever the system is consistent. -/
def bfSolveAffine (tab : List (List (List Bool))) (ncols : ℕ)
    (augRows : List (List (List Bool))) : List (List Bool) × List (List (List Bool)) :=
  let st := bfRref tab (ncols + 1) ncols augRows
  (bfParticularSol tab.length ncols st.2.1 st.2.2,
    ((List.range ncols).filter fun f => !(st.2.1.any fun pc => pc == f)).map
      (bfKernelVec tab.length ncols st.2.1 st.2.2))

/-! ### 2. Algebraic soundness of RREF, kernel basis, and affine solver -/

/-- Interpret entry `(r, j)` of a bit-word matrix as an element of `BinaryField w`. -/
noncomputable def matEntry {w : ℕ} (hw : w ≠ 0) (rows : List (List (List Bool))) (r j : ℕ) :
    BinaryField w :=
  fieldOfBits (BinaryField.basis hw) ((rows.getD r []).getD j [])

/-- Interpret entry `j` of a bit-word vector as an element of `BinaryField w`. -/
noncomputable def vecEntry {w : ℕ} (hw : w ≠ 0) (v : List (List Bool)) (j : ℕ) :
    BinaryField w :=
  fieldOfBits (BinaryField.basis hw) (v.getD j [])

/-- Matrix-vector product `(rows *ᵥ x)_r = ∑_{j < ncols} rows[r, j] * x j`. -/
noncomputable def matRowDot {w : ℕ} (hw : w ≠ 0) (rows : List (List (List Bool))) (ncols r : ℕ)
    (x : Fin ncols → BinaryField w) : BinaryField w :=
  ∑ j : Fin ncols, matEntry hw rows r j.val * x j

theorem matEntry_eq {w : ℕ} (hw : w ≠ 0) (rows : List (List (List Bool))) (r j : ℕ) :
    matEntry hw rows r j = fieldOfBits (BinaryField.basis hw) ((rows.getD r []).getD j []) := by
  rfl

theorem vecEntry_eq {w : ℕ} (hw : w ≠ 0) (v : List (List Bool)) (j : ℕ) :
    vecEntry hw v j = fieldOfBits (BinaryField.basis hw) (v.getD j []) := by
  rfl

theorem matRowDot_eq {w : ℕ} (hw : w ≠ 0) (rows : List (List (List Bool))) (ncols r : ℕ)
    (x : Fin ncols → BinaryField w) :
    matRowDot hw rows ncols r x = ∑ j : Fin ncols, matEntry hw rows r j.val * x j := by
  rfl

/-- Structural and algebraic RREF invariant after processing columns `0 .. c - 1`. -/
private structure RrefInv {w : ℕ} (hw : w ≠ 0) (ncols : ℕ)
    (rows₀ : List (List (List Bool))) (c : ℕ)
    (st : ℕ × List ℕ × List (List (List Bool))) : Prop where
  rows_len : st.2.2.length = rows₀.length
  row_len : ∀ row ∈ st.2.2, row.length = ncols
  entry_len : ∀ row ∈ st.2.2, ∀ e ∈ row, e.length = w
  piv_len : st.2.1.length = st.1
  piv_le_rows : st.1 ≤ rows₀.length
  piv_lt : ∀ pc ∈ st.2.1, pc < c
  piv_nodup : st.2.1.Nodup
  piv_unit : ∀ k < st.1,
    matEntry hw st.2.2 k (st.2.1.getD k 0) = 1 ∧
    ∀ r < rows₀.length, r ≠ k → matEntry hw st.2.2 r (st.2.1.getD k 0) = 0
  lower_zero : ∀ r, st.1 ≤ r → r < rows₀.length → ∀ j < c, matEntry hw st.2.2 r j = 0
  sol_equiv : ∀ x : Fin ncols → BinaryField w,
    (∀ r < rows₀.length, matRowDot hw st.2.2 ncols r x = 0) ↔
    (∀ r < rows₀.length, matRowDot hw rows₀ ncols r x = 0)

private theorem rrefInv_zero {w : ℕ} (hw : w ≠ 0) (ncols : ℕ)
    (rows₀ : List (List (List Bool)))
    (hrow : ∀ row ∈ rows₀, row.length = ncols)
    (hentry : ∀ row ∈ rows₀, ∀ e ∈ row, e.length = w) :
    RrefInv hw ncols rows₀ 0 (0, [], rows₀) where
  rows_len := rfl
  row_len := hrow
  entry_len := hentry
  piv_len := rfl
  piv_le_rows := Nat.zero_le _
  piv_lt := fun _ h => by simp at h
  piv_nodup := List.nodup_nil
  piv_unit := fun _ hk => by omega
  lower_zero := fun _ _ _ _ hj => by omega
  sol_equiv := fun _ => Iff.rfl

private theorem matEntry_of_map_range {w : ℕ} (hw : w ≠ 0) {nrows : ℕ}
    (f : ℕ → List (List Bool)) (r j : ℕ) (hr : r < nrows) :
    matEntry hw ((List.range nrows).map f) r j =
      fieldOfBits (BinaryField.basis hw) ((f r).getD j []) := by
  unfold matEntry
  have hget : ((List.range nrows).map f).getD r [] = f r := by
    simp [List.getD_eq_getElem?_getD, hr]
  rw [hget]

private theorem rrefInv_step {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) (ncols : ℕ)
    (rows₀ : List (List (List Bool))) {c : ℕ} (hc : c < ncols)
    {st : ℕ × List ℕ × List (List (List Bool))} (hinv : RrefInv hw ncols rows₀ c st) :
    RrefInv hw ncols rows₀ (c + 1) (bfRrefStep tab ncols st c) := by
  rcases st with ⟨pivRow, pivCols, rows⟩
  have hnrows : rows.length = rows₀.length := hinv.rows_len
  have hpiv_len : pivCols.length = pivRow := hinv.piv_len
  have hpiv_le : pivRow ≤ rows₀.length := hinv.piv_le_rows
  cases hopt : ((List.range rows.length).drop pivRow).find?
      (fun r => !bfIsZero tab.length ((rows.getD r []).getD c [])) with
  | none =>
    have hstep_eq : bfRrefStep tab ncols (pivRow, pivCols, rows) c = (pivRow, pivCols, rows) := by
      unfold bfRrefStep
      dsimp only
      rw [hopt]
      rfl
    rw [hstep_eq]
    have hcol_zero : ∀ r, pivRow ≤ r → r < rows.length → matEntry hw rows r c = 0 := by
      intro r hr1 hr2
      have hmem : r ∈ (List.range rows.length).drop pivRow := by
        rw [List.mem_iff_getElem]
        refine ⟨r - pivRow, by simp; omega, ?_⟩
        simp [Nat.add_sub_cancel' hr1]
      have hfalse := List.find?_eq_none.mp hopt r hmem
      simp only [htab.1, Bool.not_eq_true'] at hfalse
      have htrue : bfIsZero w ((rows.getD r []).getD c []) = true := by
        cases h : bfIsZero w ((rows.getD r []).getD c []) <;> simp_all
      exact (bfIsZero_eq_true_iff (BinaryField.basis hw) _).mp htrue
    exact
      { rows_len := hinv.rows_len
        row_len := hinv.row_len
        entry_len := hinv.entry_len
        piv_len := hinv.piv_len
        piv_le_rows := hinv.piv_le_rows
        piv_lt := fun pc hpc => Nat.lt_succ_of_lt (hinv.piv_lt pc hpc)
        piv_nodup := hinv.piv_nodup
        piv_unit := hinv.piv_unit
        lower_zero := fun r hr1 hr2 j hj => by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hinv.lower_zero r hr1 hr2 j hlt
          · exact hcol_zero r hr1 (hnrows ▸ hr2)
        sol_equiv := hinv.sol_equiv }
  | some p =>
    have hp_spec := List.find?_some hopt
    have hp_mem : p ∈ (List.range rows.length).drop pivRow := List.mem_of_find?_eq_some hopt
    have hp_bounds : pivRow ≤ p ∧ p < rows.length := by
      rw [List.mem_iff_getElem] at hp_mem
      obtain ⟨idx, hidx, hval⟩ := hp_mem
      simp only [List.length_drop, List.length_range] at hidx
      simp only [List.getElem_drop, List.getElem_range] at hval
      omega
    have hpiv_lt : pivRow < rows.length := lt_of_le_of_lt hp_bounds.1 hp_bounds.2
    have hp_nz : matEntry hw rows p c ≠ 0 := by
      intro h0
      have htrue := (bfIsZero_eq_true_iff (BinaryField.basis hw) _).mpr h0
      rw [htab.1, htrue] at hp_spec
      simp at hp_spec
    let swapped := bfSwapRows rows pivRow p
    let newRows := bfElimPivot tab ncols pivRow c swapped
    have hstep_eq :
        bfRrefStep tab ncols (pivRow, pivCols, rows) c = (pivRow + 1, pivCols ++ [c], newRows) := by
      unfold bfRrefStep
      dsimp only
      rw [hopt]
      rfl
    rw [hstep_eq]
    have hswapped_len : swapped.length = rows.length := by simp [swapped, bfSwapRows]
    have hswapped_row : ∀ r < rows.length,
        swapped.getD r [] =
          if r = pivRow then rows.getD p []
          else if r = p then rows.getD pivRow []
          else rows.getD r [] := by
      intro r hr
      simp [swapped, bfSwapRows, List.getD_eq_getElem?_getD, hr]
    have hswapped_entry : ∀ r < rows.length, ∀ j,
        matEntry hw swapped r j =
          if r = pivRow then matEntry hw rows p j
          else if r = p then matEntry hw rows pivRow j
          else matEntry hw rows r j := by
      intro r hr j
      unfold matEntry
      rw [hswapped_row r hr]
      split_ifs <;> rfl
    let invPiv := bfInv tab ((swapped.getD pivRow []).getD c [])
    let scaledPiv : List (List Bool) :=
      (List.range ncols).map fun j =>
        fieldMul tab invPiv ((swapped.getD pivRow []).getD j [])
    have hinvPiv_eq : fieldOfBits (BinaryField.basis hw) invPiv = (matEntry hw rows p c)⁻¹ := by
      rw [fieldOfBits_bfInv hw htab]
      congr 1
      simpa [matEntry] using hswapped_entry pivRow hpiv_lt c
    have hscaled_entry : ∀ j < ncols,
        fieldOfBits (BinaryField.basis hw) (scaledPiv.getD j []) =
          (matEntry hw rows p c)⁻¹ * matEntry hw rows p j := by
      intro j hj
      have hget : scaledPiv.getD j [] =
          fieldMul tab invPiv ((swapped.getD pivRow []).getD j []) := by
        simp [scaledPiv, List.getD_eq_getElem?_getD, hj]
      rw [hget, fieldOfBits_fieldMul htab, hinvPiv_eq]
      congr 1
      simpa [matEntry] using hswapped_entry pivRow hpiv_lt j
    have hnew_entry : ∀ r < rows.length, ∀ j < ncols,
        matEntry hw newRows r j =
          if r = pivRow then (matEntry hw rows p c)⁻¹ * matEntry hw rows p j
          else matEntry hw swapped r j +
            matEntry hw swapped r c * ((matEntry hw rows p c)⁻¹ * matEntry hw rows p j) := by
      intro r hr j hj
      have hnr : newRows = (List.range swapped.length).map fun r =>
          if r == pivRow then scaledPiv
          else
            (List.range ncols).map fun j =>
              bfAdd tab.length ((swapped.getD r []).getD j [])
                (fieldMul tab ((swapped.getD r []).getD c []) (scaledPiv.getD j [])) := rfl
      rw [hnr, matEntry_of_map_range hw _ r j (hswapped_len ▸ hr)]
      by_cases hrp : r = pivRow
      · simp only [hrp, beq_self_eq_true, ↓reduceIte]
        exact hscaled_entry j hj
      · simp only [beq_iff_eq, hrp, ↓reduceIte]
        have hget : ((List.range ncols).map fun j =>
            bfAdd tab.length ((swapped.getD r []).getD j [])
              (fieldMul tab ((swapped.getD r []).getD c []) (scaledPiv.getD j []))).getD j [] =
            bfAdd tab.length ((swapped.getD r []).getD j [])
              (fieldMul tab ((swapped.getD r []).getD c []) (scaledPiv.getD j [])) := by
          simp [List.getD_eq_getElem?_getD, hj]
        rw [hget, htab.1, fieldOfBits_bfAdd, fieldOfBits_fieldMul htab, hscaled_entry j hj]
        rfl
    have hnew_rows_len : newRows.length = rows₀.length := by
      simp [newRows, bfElimPivot, hswapped_len, hnrows]
    have hnew_row_len : ∀ row ∈ newRows, row.length = ncols := by
      intro row hrow
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
      split_ifs <;> simp
    have hnew_entry_len : ∀ row ∈ newRows, ∀ e ∈ row, e.length = w := by
      intro row hrow e he
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
      split_ifs at he
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
        rw [length_fieldMul, htab.1]
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
        rw [length_bfAdd, htab.1]
    have hp_lt_c : ∀ j < c, matEntry hw rows p j = 0 :=
      fun j hj => hinv.lower_zero p hp_bounds.1 (hnrows ▸ hp_bounds.2) j hj
    have hpiv_lt_c : ∀ j < c, matEntry hw rows pivRow j = 0 :=
      fun j hj => hinv.lower_zero pivRow le_rfl (hnrows ▸ hpiv_lt) j hj
    have hsol_swapped : ∀ x : Fin ncols → BinaryField w,
        (∀ r < rows.length, matRowDot hw swapped ncols r x = 0) ↔
        (∀ r < rows.length, matRowDot hw rows ncols r x = 0) := by
      intro x
      have hdot : ∀ r < rows.length, matRowDot hw swapped ncols r x =
          if r = pivRow then matRowDot hw rows ncols p x
          else if r = p then matRowDot hw rows ncols pivRow x
          else matRowDot hw rows ncols r x := by
        intro r hr
        unfold matRowDot
        split_ifs with h1 h2
        · exact Finset.sum_congr rfl fun j _ => by rw [hswapped_entry r hr j.val, ite_eq_left h1]
        · exact Finset.sum_congr rfl fun j _ => by
            rw [hswapped_entry r hr j.val, ite_eq_right h1, ite_eq_left h2]
        · exact Finset.sum_congr rfl fun j _ => by
            rw [hswapped_entry r hr j.val, ite_eq_right h1, ite_eq_right h2]
      constructor
      · intro h r hr
        by_cases h1 : r = pivRow
        · subst r
          have := h p hp_bounds.2
          rw [hdot p hp_bounds.2] at this
          by_cases hpeq : p = pivRow
          · rw [← hpeq]; simpa [hpeq] using this
          · simpa [hpeq] using this
        · by_cases h2 : r = p
          · subst r
            have := h pivRow hpiv_lt
            simpa [hdot pivRow hpiv_lt] using this
          · have := h r hr
            simpa [hdot r hr, h1, h2] using this
      · intro h r hr
        rw [hdot r hr]
        split_ifs
        · exact h p hp_bounds.2
        · exact h pivRow hpiv_lt
        · exact h r hr
    have hsol_new : ∀ x : Fin ncols → BinaryField w,
        (∀ r < rows.length, matRowDot hw newRows ncols r x = 0) ↔
        (∀ r < rows.length, matRowDot hw swapped ncols r x = 0) := by
      intro x
      have hdot_piv : matRowDot hw newRows ncols pivRow x =
          (matEntry hw rows p c)⁻¹ * matRowDot hw swapped ncols pivRow x := by
        unfold matRowDot
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hnew_entry pivRow hpiv_lt j.val j.isLt, ite_eq_left rfl,
          hswapped_entry pivRow hpiv_lt j.val, ite_eq_left rfl, mul_assoc]
      have hdot_other : ∀ r < rows.length, r ≠ pivRow →
          matRowDot hw newRows ncols r x =
            matRowDot hw swapped ncols r x +
            matEntry hw swapped r c * matRowDot hw newRows ncols pivRow x := by
        intro r hr hne
        rw [hdot_piv]
        unfold matRowDot
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hnew_entry r hr j.val j.isLt, ite_eq_right hne,
          hswapped_entry pivRow hpiv_lt j.val, ite_eq_left rfl]
        ring
      constructor
      · intro h r hr
        have hpiv0 : matRowDot hw newRows ncols pivRow x = 0 := h pivRow hpiv_lt
        by_cases h1 : r = pivRow
        · subst h1
          rw [hdot_piv] at hpiv0
          exact (mul_eq_zero.mp hpiv0).resolve_left (inv_ne_zero hp_nz)
        · have hr0 := h r hr
          rw [hdot_other r hr h1, hpiv0, mul_zero, add_zero] at hr0
          exact hr0
      · intro h r hr
        have hpiv0 : matRowDot hw newRows ncols pivRow x = 0 := by
          rw [hdot_piv, h pivRow hpiv_lt, mul_zero]
        by_cases h1 : r = pivRow
        · exact h1 ▸ hpiv0
        · rw [hdot_other r hr h1, h r hr, hpiv0, mul_zero, add_zero]
    refine
      { rows_len := hnew_rows_len
        row_len := hnew_row_len
        entry_len := hnew_entry_len
        piv_len := by simp [hpiv_len]
        piv_le_rows := by omega
        piv_lt := fun pc hpc => by
          simp only [List.mem_append, List.mem_singleton] at hpc
          rcases hpc with hpc | rfl
          · exact Nat.lt_succ_of_lt (hinv.piv_lt pc hpc)
          · omega
        piv_nodup := by
          rw [List.nodup_append]
          refine ⟨hinv.piv_nodup, List.nodup_singleton c, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb
          exact (hinv.piv_lt a ha).ne
        piv_unit := fun k hk => ?_
        lower_zero := fun r hr1 hr2 j hj => ?_
        sol_equiv := fun x => by
          rw [← hinv.sol_equiv x, ← hnrows, hsol_new x, hsol_swapped x] }
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · have hk' : k < pivCols.length := by omega
        have hget_pc : (pivCols ++ [c]).getD k 0 = pivCols.getD k 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left hk']
        rw [hget_pc]
        set pc := pivCols.getD k 0
        have hpc_mem : pc ∈ pivCols := by
          rw [show pc = pivCols[k] by simp [pc, List.getD_eq_getElem?_getD, hk']]
          exact List.getElem_mem hk'
        have hpc_lt_c : pc < c := hinv.piv_lt pc hpc_mem
        have hpc_lt_ncols : pc < ncols := lt_trans hpc_lt_c hc
        have hunit := hinv.piv_unit k hlt
        have hp_pc0 : matEntry hw rows p pc = 0 := hp_lt_c pc hpc_lt_c
        constructor
        · rw [hnew_entry k (lt_trans hlt hpiv_lt) pc hpc_lt_ncols, ite_eq_right hlt.ne, hp_pc0,
            mul_zero, mul_zero, add_zero, hswapped_entry k (lt_trans hlt hpiv_lt) pc,
            ite_eq_right hlt.ne, ite_eq_right (by omega : k ≠ p)]
          exact hunit.1
        · intro r hr hne
          rw [hnew_entry r (hnrows ▸ hr) pc hpc_lt_ncols]
          by_cases hrp : r = pivRow
          · rw [ite_eq_left hrp, hp_pc0, mul_zero]
          · rw [ite_eq_right hrp, hp_pc0, mul_zero, mul_zero, add_zero,
              hswapped_entry r (hnrows ▸ hr) pc, ite_eq_right hrp]
            split_ifs
            · exact hpiv_lt_c pc hpc_lt_c
            · exact hunit.2 r hr hne
      · have hget_c : (pivCols ++ [c]).getD k 0 = c := by
          rw [List.getD_eq_getElem _ _ (by simp [hpiv_len]),
            List.getElem_append_right (by omega)]
          simp [hpiv_len]
        rw [hget_c]
        constructor
        · rw [hnew_entry k hpiv_lt c hc, ite_eq_left rfl, inv_mul_cancel₀ hp_nz]
        · intro r hr hne
          rw [hnew_entry r (hnrows ▸ hr) c hc, ite_eq_right hne, inv_mul_cancel₀ hp_nz, mul_one,
            CharTwo.add_self_eq_zero]
    · have hr_lt : r < rows.length := hnrows ▸ hr2
      have hne_piv : r ≠ pivRow := by omega
      have hj_lt : j < ncols := lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hc
      rw [hnew_entry r hr_lt j hj_lt, ite_eq_right hne_piv]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · rw [hp_lt_c j hlt, mul_zero, mul_zero, add_zero, hswapped_entry r hr_lt j,
          ite_eq_right hne_piv]
        split_ifs
        · exact hpiv_lt_c j hlt
        · exact hinv.lower_zero r (by omega) hr2 j hlt
      · rw [inv_mul_cancel₀ hp_nz, mul_one, CharTwo.add_self_eq_zero]

private theorem rrefInv_bfRref {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) {ncols elimCols : ℕ}
    (helim : elimCols ≤ ncols) (rows₀ : List (List (List Bool)))
    (hrow : ∀ row ∈ rows₀, row.length = ncols)
    (hentry : ∀ row ∈ rows₀, ∀ e ∈ row, e.length = w) :
    RrefInv hw ncols rows₀ elimCols (bfRref tab ncols elimCols rows₀) := by
  unfold bfRref
  induction elimCols with
  | zero => exact rrefInv_zero hw ncols rows₀ hrow hentry
  | succ c ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact rrefInv_step hw htab ncols rows₀ (by omega) (ih (by omega))

/-- Shared algebraic kernel-basis characterization for any RREF state eliminating the first
`elimCols` columns of an `nrows × totalCols` matrix (`elimCols ≤ totalCols`). -/
private theorem rref_kernel_spec {w : ℕ} (hw : w ≠ 0) {totalCols elimCols : ℕ}
    (helim : elimCols ≤ totalCols) {rows : List (List (List Bool))}
    {pivRow : ℕ} {pivCols : List ℕ} {rrefRows : List (List (List Bool))}
    (hinv : RrefInv hw totalCols rows elimCols (pivRow, pivCols, rrefRows)) :
    let freeCols := (List.range elimCols).filter fun f => !(pivCols.any fun pc => pc == f)
    let basis := freeCols.map (bfKernelVec w elimCols pivCols rrefRows)
    (∀ v ∈ basis, v.length = elimCols ∧ ∀ e ∈ v, e.length = w) ∧
    (∀ v ∈ basis, ∀ r < rows.length,
      (∑ j : Fin elimCols, matEntry hw rows r j.val * vecEntry hw v j.val) = 0) ∧
    LinearIndependent (BinaryField w)
      (fun (i : Fin basis.length) (j : Fin elimCols) => vecEntry hw (basis.getD i.val []) j.val) ∧
    (∀ x : Fin elimCols → BinaryField w,
      (∀ r < rows.length, (∑ j : Fin elimCols, matEntry hw rows r j.val * x j) = 0) →
      ∃ c : Fin basis.length → BinaryField w,
        x = fun j => ∑ i : Fin basis.length, c i * vecEntry hw (basis.getD i.val []) j.val) := by
  have hrlen : rrefRows.length = rows.length := hinv.rows_len
  have hpiv_len : pivCols.length = pivRow := hinv.piv_len
  have hpiv_le : pivRow ≤ rows.length := hinv.piv_le_rows
  set freeCols := (List.range elimCols).filter fun f => !(pivCols.any fun pc => pc == f)
  set basis := freeCols.map (bfKernelVec w elimCols pivCols rrefRows)
  have hfree_mem : ∀ f, f ∈ freeCols ↔ f < elimCols ∧ f ∉ pivCols := by
    intro f
    simp only [freeCols, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun hf => h2 f hf rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun pc hpc heq => h2 (heq ▸ hpc)⟩
  have hfree_nodup : freeCols.Nodup := (List.nodup_range).filter _
  have hbasis_len : basis.length = freeCols.length := List.length_map ..
  let pad0 (x : Fin elimCols → BinaryField w) : Fin totalCols → BinaryField w :=
    fun j => if hj : j.val < elimCols then x ⟨j.val, hj⟩ else 0
  have hdot_pad : ∀ rows_m (x : Fin elimCols → BinaryField w) (r : ℕ),
      matRowDot hw rows_m totalCols r (pad0 x) =
        ∑ j : Fin elimCols, matEntry hw rows_m r j.val * x j := by
    intro rows_m x r
    unfold matRowDot
    have hsplit : (∑ j : Fin totalCols, matEntry hw rows_m r j.val * pad0 x j) =
        ∑ j ∈ Finset.univ.image (Fin.castLE helim),
          matEntry hw rows_m r j.val * pad0 x j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hnot : ¬ j.val < elimCols := fun hlt =>
        hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [pad0, hnot]
    rw [hsplit, Finset.sum_image (fun _ _ _ _ h => Fin.castLE_injective helim h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [pad0, j.isLt]
  have hvec_entry : ∀ f ∈ freeCols, ∀ j : Fin elimCols,
      vecEntry hw (bfKernelVec w elimCols pivCols rrefRows f) j.val =
        if j.val = f then 1
        else if j.val ∈ pivCols then
          matEntry hw rrefRows (pivCols.idxOf j.val) f
        else 0 := by
    intro f _ j
    unfold vecEntry
    have hget : (bfKernelVec w elimCols pivCols rrefRows f).getD j.val [] =
        if j.val == f then bfOne w
        else if pivCols.idxOf j.val < pivCols.length then
          (rrefRows.getD (pivCols.idxOf j.val) []).getD f []
        else bfZero w := by
      simp [bfKernelVec, List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]
    by_cases hjf : j.val = f
    · simp [hjf, fieldOfBits_bfOne hw]
    · simp only [beq_iff_eq, hjf, ↓reduceIte]
      by_cases hjp : j.val ∈ pivCols
      · have hlt : pivCols.idxOf j.val < pivCols.length := List.idxOf_lt_length_iff.mpr hjp
        simp [hlt, hjp, matEntry]
      · have hge : ¬ pivCols.idxOf j.val < pivCols.length :=
          fun hlt => hjp (List.idxOf_lt_length_iff.mp hlt)
        simp [hjp, fieldOfBits_bfZero]
  have hvec_ker : ∀ f ∈ freeCols, ∀ r < rows.length,
      (∑ j : Fin elimCols,
        matEntry hw rows r j.val *
          vecEntry hw (bfKernelVec w elimCols pivCols rrefRows f) j.val) = 0 := by
    intro f hf
    suffices h : ∀ r < rows.length,
        matRowDot hw rows totalCols r
          (pad0 fun j => vecEntry hw (bfKernelVec w elimCols pivCols rrefRows f) j.val) = 0 by
      intro r hr
      simpa [hdot_pad] using h r hr
    rw [← hinv.sol_equiv]
    intro r hr
    dsimp only
    refine (hdot_pad rrefRows
      (fun j => vecEntry hw (bfKernelVec w elimCols pivCols rrefRows f) j.val) r).trans ?_
    by_cases hrp : pivRow ≤ r
    · exact Finset.sum_eq_zero fun j _ => by
        rw [hinv.lower_zero r hrp hr j.val j.isLt, zero_mul]
    · push Not at hrp
      have hr_lt_piv : r < pivCols.length := by omega
      set pcr := pivCols.getD r 0
      have hpcr_eq : pcr = pivCols[r] := by simp [pcr, List.getD_eq_getElem?_getD, hr_lt_piv]
      have hpcr_mem : pcr ∈ pivCols := hpcr_eq ▸ List.getElem_mem hr_lt_piv
      have hpcr_lt : pcr < elimCols := hinv.piv_lt pcr hpcr_mem
      have hf_lt : f < elimCols := ((hfree_mem f).mp hf).1
      have hf_not : f ∉ pivCols := ((hfree_mem f).mp hf).2
      have hne_fp : (⟨pcr, hpcr_lt⟩ : Fin elimCols) ≠ ⟨f, hf_lt⟩ := fun heq => by
        have hval : pcr = f := congrArg Fin.val heq
        exact hf_not (hval ▸ hpcr_mem)
      have hterm : ∀ j : Fin elimCols,
          matEntry hw rrefRows r j.val *
            vecEntry hw (bfKernelVec w elimCols pivCols rrefRows f) j.val =
          if j = ⟨pcr, hpcr_lt⟩ then matEntry hw rrefRows r f
          else if j = ⟨f, hf_lt⟩ then matEntry hw rrefRows r f
          else 0 := by
        intro j
        rw [hvec_entry f hf j]
        by_cases hjf : j.val = f
        · have hj_eq : j = ⟨f, hf_lt⟩ := Fin.ext hjf
          rw [ite_eq_left hjf, mul_one, ite_eq_right (by rw [hj_eq]; exact hne_fp.symm),
            ite_eq_left hj_eq, hjf]
        · rw [ite_eq_right hjf]
          by_cases hjp : j.val ∈ pivCols
          · rw [ite_eq_left hjp]
            set idx := pivCols.idxOf j.val
            have hidx_lt : idx < pivCols.length := List.idxOf_lt_length_iff.mpr hjp
            have hidx_piv : idx < pivRow := by omega
            have hidx_val : pivCols.getD idx 0 = j.val := by
              simp [idx, List.getD_eq_getElem?_getD, hidx_lt]
            by_cases hidx_r : idx = r
            · have hj_eq : j = ⟨pcr, hpcr_lt⟩ := Fin.ext (by rw [← hidx_val, hidx_r])
              have hjv : j.val = pcr := congrArg Fin.val hj_eq
              rw [ite_eq_left hj_eq, hidx_r, hjv, (hinv.piv_unit r hrp).1, one_mul]
            · have hj_ne_p : j ≠ ⟨pcr, hpcr_lt⟩ := by
                intro heq
                have hjval : j.val = pivCols[r] := by
                  rw [← hpcr_eq]; exact congrArg Fin.val heq
                have hidx_eq : idx = r := by
                  have h1 : pivCols.idxOf j.val = pivCols.idxOf pivCols[r] := by rw [hjval]
                  exact h1.trans (hinv.piv_nodup.idxOf_getElem r hr_lt_piv)
                exact hidx_r hidx_eq
              have hj_ne_f : j ≠ ⟨f, hf_lt⟩ := fun heq => hjf (congrArg Fin.val heq)
              rw [ite_eq_right hj_ne_p, ite_eq_right hj_ne_f]
              have hzero := (hinv.piv_unit idx hidx_piv).2 r hr (Ne.symm hidx_r)
              rw [hidx_val] at hzero
              rw [hzero, zero_mul]
          · rw [ite_eq_right hjp, mul_zero]
            have hj_ne_p : j ≠ ⟨pcr, hpcr_lt⟩ := fun heq =>
              hjp (by rw [congrArg Fin.val heq]; exact hpcr_mem)
            have hj_ne_f : j ≠ ⟨f, hf_lt⟩ := fun heq => hjf (congrArg Fin.val heq)
            rw [ite_eq_right hj_ne_p, ite_eq_right hj_ne_f]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨pcr, hpcr_lt⟩), ite_eq_left rfl]
      have hrest :
          (∑ j ∈ (Finset.univ : Finset (Fin elimCols)).erase ⟨pcr, hpcr_lt⟩,
            if j = ⟨pcr, hpcr_lt⟩ then matEntry hw rrefRows r f
            else if j = ⟨f, hf_lt⟩ then matEntry hw rrefRows r f else 0) =
          matEntry hw rrefRows r f := by
        refine (Finset.sum_congr rfl fun j hj => by
          rw [ite_eq_right (Finset.mem_erase.mp hj).1]).trans ?_
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_erase.mpr ⟨hne_fp.symm, Finset.mem_univ _⟩)]
      rw [hrest, CharTwo.add_self_eq_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
    refine ⟨by simp [bfKernelVec], fun e he => ?_⟩
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    split_ifs with h1 h2
    · exact length_bfOne w
    · have hr_lt : pivCols.idxOf j < rrefRows.length := by omega
      have hrow_mem : rrefRows.getD (pivCols.idxOf j) [] ∈ rrefRows := by
        rw [List.getD_eq_getElem _ _ hr_lt]; exact List.getElem_mem hr_lt
      have hf_lt : f < (rrefRows.getD (pivCols.idxOf j) []).length := by
        rw [hinv.row_len _ hrow_mem]
        exact lt_of_lt_of_le ((hfree_mem f).mp hf).1 helim
      rw [List.getD_eq_getElem _ _ hf_lt]
      exact hinv.entry_len _ hrow_mem _ (List.getElem_mem hf_lt)
    · exact length_bfZero w
  · intro v hv r hr
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
    exact hvec_ker f hf r hr
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi_lt : i.val < freeCols.length := by simpa [basis] using i.isLt
    set f := freeCols[i.val]
    have hf_mem : f ∈ freeCols := List.getElem_mem hi_lt
    have hf_lt : f < elimCols := ((hfree_mem f).mp hf_mem).1
    have hf_not : f ∉ pivCols := ((hfree_mem f).mp hf_mem).2
    have hcoord := congrFun hc ⟨f, hf_lt⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
    have hsingle : ∀ i' : Fin basis.length,
        c i' * vecEntry hw (basis.getD i'.val []) f = if i' = i then c i else 0 := by
      intro i'
      have hi'_lt : i'.val < freeCols.length := by simpa [basis] using i'.isLt
      have hget_b : basis.getD i'.val [] =
          bfKernelVec w elimCols pivCols rrefRows freeCols[i'.val] := by
        rw [List.getD_eq_getElem _ _ i'.isLt]
        exact List.getElem_map ..
      rw [hget_b, hvec_entry freeCols[i'.val] (List.getElem_mem hi'_lt) ⟨f, hf_lt⟩]
      by_cases hii : i' = i
      · subst hii
        rw [ite_eq_left rfl, mul_one, ite_eq_left rfl]
      · have hne : f ≠ freeCols[i'.val] := fun heq =>
          hii (Fin.ext ((List.Nodup.getElem_inj_iff hfree_nodup).mp heq).symm)
        rw [ite_eq_right hne, ite_eq_right hf_not, mul_zero, ite_eq_right hii]
    rw [Finset.sum_congr rfl fun i' _ => hsingle i', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _)] at hcoord
    exact hcoord
  · intro x hx
    let c : Fin basis.length → BinaryField w := fun i =>
      let f := freeCols[i.val]'(by have := i.isLt; omega)
      x ⟨f, ((hfree_mem f).mp (List.getElem_mem (by have := i.isLt; omega))).1⟩
    refine ⟨c, ?_⟩
    let y : Fin elimCols → BinaryField w := fun j =>
      x j + ∑ i : Fin basis.length, c i * vecEntry hw (basis.getD i.val []) j.val
    have hy_ker : ∀ r < rows.length,
        (∑ j : Fin elimCols, matEntry hw rrefRows r j.val * y j) = 0 := by
      suffices h : ∀ r < rows.length, matRowDot hw rrefRows totalCols r (pad0 y) = 0 by
        intro r hr
        simpa [hdot_pad] using h r hr
      rw [hinv.sol_equiv]
      intro r hr
      rw [hdot_pad]
      simp only [y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hx r hr, zero_add, Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hfactor :
          (∑ j : Fin elimCols,
            matEntry hw rows r j.val * (c i * vecEntry hw (basis.getD i.val []) j.val)) =
          c i * ∑ j : Fin elimCols,
            matEntry hw rows r j.val * vecEntry hw (basis.getD i.val []) j.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor, List.getD_eq_getElem _ _ i.isLt]
      obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp (List.getElem_mem i.isLt)
      rw [← hfeq, hvec_ker f hf r hr, mul_zero]
    have hy_free : ∀ j : Fin elimCols, j.val ∉ pivCols → y j = 0 := by
      intro j hjp
      have hjf : j.val ∈ freeCols := (hfree_mem j.val).mpr ⟨j.isLt, hjp⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hjf
      let i₀ : Fin basis.length := ⟨idx, by omega⟩
      have hsum :
          (∑ i : Fin basis.length, c i * vecEntry hw (basis.getD i.val []) j.val) = x j := by
        have hterm : ∀ i : Fin basis.length,
            c i * vecEntry hw (basis.getD i.val []) j.val = if i = i₀ then x j else 0 := by
          intro i
          have hi_lt : i.val < freeCols.length := by have := i.isLt; omega
          have hget_b : basis.getD i.val [] =
              bfKernelVec w elimCols pivCols rrefRows freeCols[i.val] := by
            rw [List.getD_eq_getElem _ _ i.isLt]
            exact List.getElem_map ..
          rw [hget_b, hvec_entry freeCols[i.val] (List.getElem_mem hi_lt) j]
          by_cases hii : i = i₀
          · subst hii
            simp only [i₀, hidx_eq, ↓reduceIte, mul_one, c]
          · have hne : j.val ≠ freeCols[i.val] := fun heq =>
              hii (Fin.ext ((List.Nodup.getElem_inj_iff hfree_nodup).mp (hidx_eq.trans heq)).symm)
            rw [ite_eq_right hne, ite_eq_right hjp, mul_zero, ite_eq_right hii]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      dsimp only [y]
      rw [hsum, CharTwo.add_self_eq_zero]
    have hy_zero : ∀ j : Fin elimCols, y j = 0 := by
      intro j
      by_cases hjp : j.val ∈ pivCols
      · set k := pivCols.idxOf j.val
        have hk_lt : k < pivCols.length := List.idxOf_lt_length_iff.mpr hjp
        have hk_piv : k < pivRow := by omega
        have hk_rows : k < rows.length := lt_of_lt_of_le hk_piv hpiv_le
        have hdot := hy_ker k hk_rows
        have hterm : ∀ j' : Fin elimCols,
            matEntry hw rrefRows k j'.val * y j' = if j' = j then y j else 0 := by
          intro j'
          by_cases hj'p : j'.val ∈ pivCols
          · set k' := pivCols.idxOf j'.val
            have hk'_lt : k' < pivCols.length := List.idxOf_lt_length_iff.mpr hj'p
            have hk'_piv : k' < pivRow := by omega
            have hk'_val : pivCols.getD k' 0 = j'.val := by
              simp [k', List.getD_eq_getElem?_getD, hk'_lt]
            by_cases hkk : k' = k
            · have hj'eq : j' = j := Fin.ext (by
                rw [← hk'_val, hkk, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hk_lt, Option.getD_some,
                  List.getElem_idxOf hk_lt])
              subst hj'eq
              have hk_val : pivCols.getD k 0 = j'.val := by
                simp [k, List.getD_eq_getElem?_getD, hk_lt]
              have h1 := (hinv.piv_unit k hk_piv).1
              rw [hk_val] at h1
              rw [ite_eq_left rfl, h1, one_mul]
            · have hj'ne : j' ≠ j := fun heq => hkk (by subst heq; rfl)
              have h0 := (hinv.piv_unit k' hk'_piv).2 k hk_rows (Ne.symm hkk)
              rw [hk'_val] at h0
              rw [ite_eq_right hj'ne, h0, zero_mul]
          · have hj'ne : j' ≠ j := fun heq => hj'p (heq ▸ hjp)
            rw [ite_eq_right hj'ne, hy_free j' hj'p, mul_zero]
        simp_rw [hterm] at hdot
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hdot
        exact hdot
      · exact hy_free j hjp
    funext j
    exact CharTwo.add_eq_zero.mp (hy_zero j)

/-- Exact algebraic specification of `bfKernelBasis`: every returned vector lies in the kernel
of `rows`, the returned vectors are linearly independent over `BinaryField w`, and they span
the entire kernel `{x | rows *ᵥ x = 0}`. -/
theorem bfKernelBasis_spec {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) {ncols : ℕ}
    (rows : List (List (List Bool)))
    (hrow : ∀ row ∈ rows, row.length = ncols)
    (hentry : ∀ row ∈ rows, ∀ e ∈ row, e.length = w) :
    let basis := bfKernelBasis tab ncols rows
    (∀ v ∈ basis, v.length = ncols ∧ ∀ e ∈ v, e.length = w) ∧
    (∀ v ∈ basis, ∀ r < rows.length,
      matRowDot hw rows ncols r (fun j => vecEntry hw v j.val) = 0) ∧
    LinearIndependent (BinaryField w)
      (fun (i : Fin basis.length) (j : Fin ncols) => vecEntry hw (basis.getD i.val []) j.val) ∧
    (∀ x : Fin ncols → BinaryField w,
      (∀ r < rows.length, matRowDot hw rows ncols r x = 0) →
      ∃ c : Fin basis.length → BinaryField w,
        x = fun j => ∑ i : Fin basis.length, c i * vecEntry hw (basis.getD i.val []) j.val) := by
  have hinv := rrefInv_bfRref hw htab le_rfl rows hrow hentry
  dsimp only [bfKernelBasis]
  rw [htab.1]
  rcases hst : bfRref tab ncols ncols rows with ⟨pivRow, pivCols, rrefRows⟩
  rw [hst] at hinv
  exact rref_kernel_spec hw le_rfl hinv

/-- Exact algebraic specification of `bfSolveAffine`: given an `nrows × (ncols + 1)` augmented
matrix `[A | b]`, `bfSolveAffine tab ncols augRows` returns `(x₀, basis)` where `basis` is a
linearly independent basis of `ker A`, and every `x` satisfying `A *ᵥ x = b` lies in
`x₀ + span(basis)`. -/
theorem bfSolveAffine_spec {w : ℕ} (hw : w ≠ 0) {tab : List (List (List Bool))}
    (htab : IsMulTable (BinaryField.basis hw) tab) {ncols : ℕ}
    (augRows : List (List (List Bool)))
    (hrow : ∀ row ∈ augRows, row.length = ncols + 1)
    (hentry : ∀ row ∈ augRows, ∀ e ∈ row, e.length = w) :
    let res := bfSolveAffine tab ncols augRows
    let x₀ := res.1
    let basis := res.2
    x₀.length = ncols ∧
    (∀ e ∈ x₀, e.length = w) ∧
    (∀ v ∈ basis, v.length = ncols ∧ ∀ e ∈ v, e.length = w) ∧
    (∀ v ∈ basis, ∀ r < augRows.length,
      (∑ j : Fin ncols, matEntry hw augRows r j.val * vecEntry hw v j.val) = 0) ∧
    LinearIndependent (BinaryField w)
      (fun (i : Fin basis.length) (j : Fin ncols) => vecEntry hw (basis.getD i.val []) j.val) ∧
    (∀ x : Fin ncols → BinaryField w,
      (∀ r < augRows.length,
        (∑ j : Fin ncols, matEntry hw augRows r j.val * x j) =
          matEntry hw augRows r ncols) →
      (∀ r < augRows.length,
        (∑ j : Fin ncols, matEntry hw augRows r j.val * vecEntry hw x₀ j.val) =
          matEntry hw augRows r ncols) ∧
      ∃ c : Fin basis.length → BinaryField w,
        x = fun j =>
          vecEntry hw x₀ j.val +
            ∑ i : Fin basis.length, c i * vecEntry hw (basis.getD i.val []) j.val) := by
  have hinv := rrefInv_bfRref hw htab (Nat.le_succ ncols) augRows hrow hentry
  dsimp only [bfSolveAffine]
  rw [htab.1]
  rcases hst : bfRref tab (ncols + 1) ncols augRows with ⟨pivRow, pivCols, rrefRows⟩
  rw [hst] at hinv
  have hrlen : rrefRows.length = augRows.length := hinv.rows_len
  have hpiv_len : pivCols.length = pivRow := hinv.piv_len
  have hpiv_le : pivRow ≤ augRows.length := hinv.piv_le_rows
  obtain ⟨hk_len, hk_ker, hk_li, hk_span⟩ := rref_kernel_spec hw (Nat.le_succ ncols) hinv
  have hdot_lift : ∀ rows_m (x : Fin ncols → BinaryField w) (b : BinaryField w) (r : ℕ),
      matRowDot hw rows_m (ncols + 1) r (Fin.snoc x b) =
        (∑ j : Fin ncols, matEntry hw rows_m r j.val * x j) +
          matEntry hw rows_m r ncols * b := by
    intro rows_m x b r
    unfold matRowDot
    rw [Fin.sum_univ_castSucc]
    simp
  have hx₀_entry : ∀ j : Fin ncols,
      vecEntry hw (bfParticularSol w ncols pivCols rrefRows) j.val =
        if j.val ∈ pivCols then matEntry hw rrefRows (pivCols.idxOf j.val) ncols else 0 := by
    intro j
    unfold vecEntry
    have hget : (bfParticularSol w ncols pivCols rrefRows).getD j.val [] =
        if pivCols.idxOf j.val < pivCols.length then
          (rrefRows.getD (pivCols.idxOf j.val) []).getD ncols []
        else bfZero w := by
      simp [bfParticularSol, List.getD_eq_getElem?_getD, j.isLt]
    rw [hget]
    by_cases hjp : j.val ∈ pivCols
    · have hlt : pivCols.idxOf j.val < pivCols.length := List.idxOf_lt_length_iff.mpr hjp
      simp [hlt, hjp, matEntry]
    · simp [hjp, fieldOfBits_bfZero]
  refine ⟨by simp [bfParticularSol], ?_, hk_len, hk_ker, hk_li, ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    split_ifs with hlt
    · dsimp only at hlt
      have hr_lt : pivCols.idxOf j < rrefRows.length := by omega
      have hrow_mem : rrefRows.getD (pivCols.idxOf j) [] ∈ rrefRows := by
        rw [List.getD_eq_getElem _ _ hr_lt]; exact List.getElem_mem hr_lt
      have hnc_lt : ncols < (rrefRows.getD (pivCols.idxOf j) []).length := by
        rw [hinv.row_len _ hrow_mem]; omega
      rw [List.getD_eq_getElem _ _ hnc_lt]
      exact hinv.entry_len _ hrow_mem _ (List.getElem_mem hnc_lt)
    · exact length_bfZero w
  · intro x hx
    have hx_lift : ∀ r < augRows.length,
        matRowDot hw rrefRows (ncols + 1) r (Fin.snoc x 1) = 0 := by
      rw [hinv.sol_equiv]
      intro r hr
      rw [hdot_lift, mul_one, hx r hr, CharTwo.add_self_eq_zero]
    have hx₀_sol : ∀ r < augRows.length,
        (∑ j : Fin ncols,
          matEntry hw augRows r j.val *
            vecEntry hw (bfParticularSol w ncols pivCols rrefRows) j.val) =
          matEntry hw augRows r ncols := by
      suffices h : ∀ r < augRows.length,
          matRowDot hw augRows (ncols + 1) r
            (Fin.snoc (fun j => vecEntry hw (bfParticularSol w ncols pivCols rrefRows) j.val) 1) =
          0 by
        intro r hr
        have := h r hr
        rw [hdot_lift, mul_one] at this
        exact CharTwo.add_eq_zero.mp this
      rw [← hinv.sol_equiv]
      intro r hr
      rw [hdot_lift, mul_one]
      by_cases hrp : pivRow ≤ r
      · have hsum0 : (∑ j : Fin ncols,
            matEntry hw rrefRows r j.val *
              vecEntry hw (bfParticularSol w ncols pivCols rrefRows) j.val) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [hinv.lower_zero r hrp hr j.val j.isLt, zero_mul]
        have hrhs0 : matEntry hw rrefRows r ncols = 0 := by
          have hx_r := hx_lift r hr
          rw [hdot_lift, mul_one] at hx_r
          have hsum_x0 : (∑ j : Fin ncols, matEntry hw rrefRows r j.val * x j) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              rw [hinv.lower_zero r hrp hr j.val j.isLt, zero_mul]
          rw [hsum_x0, zero_add] at hx_r
          exact hx_r
        rw [hsum0, hrhs0, add_zero]
      · push Not at hrp
        have hr_lt_piv : r < pivCols.length := by omega
        set pcr := pivCols.getD r 0
        have hpcr_eq : pcr = pivCols[r] := by simp [pcr, List.getD_eq_getElem?_getD, hr_lt_piv]
        have hpcr_mem : pcr ∈ pivCols := hpcr_eq ▸ List.getElem_mem hr_lt_piv
        have hpcr_lt : pcr < ncols := hinv.piv_lt pcr hpcr_mem
        have hterm : ∀ j : Fin ncols,
            matEntry hw rrefRows r j.val *
              vecEntry hw (bfParticularSol w ncols pivCols rrefRows) j.val =
            if j = ⟨pcr, hpcr_lt⟩ then matEntry hw rrefRows r ncols else 0 := by
          intro j
          rw [hx₀_entry j]
          by_cases hjp : j.val ∈ pivCols
          · rw [ite_eq_left hjp]
            set k := pivCols.idxOf j.val
            have hk_lt : k < pivCols.length := List.idxOf_lt_length_iff.mpr hjp
            have hk_piv : k < pivRow := by omega
            have hk_val : pivCols.getD k 0 = j.val := by
              simp [k, List.getD_eq_getElem?_getD, hk_lt]
            by_cases hkr : k = r
            · have hj_eq : j = ⟨pcr, hpcr_lt⟩ := Fin.ext (by rw [← hk_val, hkr])
              rw [ite_eq_left hj_eq, hkr, show j.val = pcr from congrArg Fin.val hj_eq,
                (hinv.piv_unit r hrp).1, one_mul]
            · have hj_ne : j ≠ ⟨pcr, hpcr_lt⟩ := by
                intro heq
                have hjval : j.val = pivCols[r] := by rw [← hpcr_eq]; exact congrArg Fin.val heq
                have hkeq : k = r :=
                  (show pivCols.idxOf j.val = pivCols.idxOf pivCols[r] by rw [hjval]).trans
                    (hinv.piv_nodup.idxOf_getElem r hr_lt_piv)
                exact hkr hkeq
              have h0 := (hinv.piv_unit k hk_piv).2 r hr (Ne.symm hkr)
              rw [hk_val] at h0
              rw [ite_eq_right hj_ne, h0, zero_mul]
          · rw [ite_eq_right hjp, mul_zero]
            have hj_ne : j ≠ ⟨pcr, hpcr_lt⟩ := fun heq =>
              hjp (by rw [congrArg Fin.val heq]; exact hpcr_mem)
            rw [ite_eq_right hj_ne]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), CharTwo.add_self_eq_zero]
    refine ⟨hx₀_sol, ?_⟩
    have hdiff_ker : ∀ r < augRows.length,
        (∑ j : Fin ncols, matEntry hw augRows r j.val *
          (x j + vecEntry hw (bfParticularSol w ncols pivCols rrefRows) j.val)) = 0 := by
      intro r hr
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hx r hr, hx₀_sol r hr, CharTwo.add_self_eq_zero]
    obtain ⟨c, hc⟩ := hk_span
      (fun j => x j + vecEntry hw (bfParticularSol w ncols pivCols rrefRows) j.val) hdiff_ker
    refine ⟨c, funext fun j => ?_⟩
    have hj := congrFun hc j
    have hadd := congrArg
      (fun t => t + vecEntry hw (bfParticularSol w ncols pivCols rrefRows) j.val) hj
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, add_comm] at hadd
    exact hadd

/-! ### 3. Polynomial-time certificates for Gaussian elimination -/

private theorem length_encList_le_of_forall {α : Type*} (enc : α ↪ List Bool)
    (l : List α) (B : ℕ) (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    have ha := hB a (List.mem_cons_self ..)
    have hl := ih fun x hx => hB x (List.mem_cons_of_mem _ hx)
    omega

@[fun_prop]
theorem computableInPolyTime_bfSwapRows :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ × ℕ => bfSwapRows p.1 p.2.1 p.2.2)
      (encPair encMatrix (encPair encUnary encUnary)) encMatrix := by
  unfold bfSwapRows
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfElimPivot :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ × ℕ × ℕ × List (List (List Bool)) =>
        bfElimPivot p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encTable (encPair encUnary (encPair encUnary (encPair encUnary encMatrix))))
      encMatrix := by
  unfold bfElimPivot
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfRrefStep :
    ComputableInPolyTime
      (fun q : ((List (List (List Bool)) × ℕ) ×
          (ℕ × List ℕ × List (List (List Bool)))) × ℕ =>
        bfRrefStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encTable encUnary) encRrefState) encUnary)
      encRrefState := by
  unfold bfRrefStep
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfRref :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ × ℕ × List (List (List Bool)) =>
        bfRref p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encTable (encPair encUnary (encPair encUnary encMatrix)))
      encRrefState := by
  let encIn := encPair encTable (encPair encUnary (encPair encUnary encMatrix))
  let encP := encPair encTable encUnary
  let inv : (List (List (List Bool)) × ℕ × ℕ × List (List (List Bool))) →
      List ℕ → (ℕ × List ℕ × List (List (List Bool))) → Prop :=
    fun p _ st =>
      st.2.2.length = p.2.2.2.length ∧
      st.1 ≤ p.2.2.2.length ∧
      st.2.1.length = st.1 ∧
      (∀ pc ∈ st.2.1, pc ≤ p.2.2.1) ∧
      (∀ row ∈ st.2.2, row.length ≤ max p.2.1 (encMatrix p.2.2.2).length) ∧
      (∀ row ∈ st.2.2, ∀ e ∈ row, e.length ≤ max p.1.length (encMatrix p.2.2.2).length)
  have hbase : ∀ p, inv p [] (0, [], p.2.2.2) := by
    intro p
    refine ⟨rfl, Nat.zero_le _, rfl, fun _ h => by simp at h, ?_, ?_⟩
    · intro row hrow
      have h1 : (encList encBits row).length ≤ (encMatrix p.2.2.2).length :=
        (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hrow)).trans
          (sum_length_le_length_encList (encList encBits) p.2.2.2)
      exact le_trans ((length_le_length_encList encBits row).trans h1) (le_max_right _ _)
    · intro row hrow e he
      have h1 : (encList encBits row).length ≤ (encMatrix p.2.2.2).length :=
        (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hrow)).trans
          (sum_length_le_length_encList (encList encBits) p.2.2.2)
      have h2 : e.length ≤ (encList encBits row).length :=
        (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem he)).trans
          (sum_length_le_length_encList encBits row)
      exact le_trans (h2.trans h1) (le_max_right _ _)
  have hpres : ∀ p consumed st c,
      consumed ++ [c] <+: List.range p.2.2.1 →
      inv p consumed st → inv p (consumed ++ [c]) (bfRrefStep p.1 p.2.1 st c) := by
    intro p _ st c hpref hst
    have hc_lt : c < p.2.2.1 := List.mem_range.mp (hpref.subset (by simp))
    unfold bfRrefStep
    dsimp only
    split_ifs with hsome
    · obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp hsome
      have hr₀_mem : r₀ ∈ (List.range st.2.2.length).drop st.1 := List.mem_of_find?_eq_some hr₀
      have hpiv_lt : st.1 < st.2.2.length := by
        rw [List.mem_iff_getElem] at hr₀_mem
        obtain ⟨idx, hidx, _⟩ := hr₀_mem
        simp only [List.length_drop, List.length_range] at hidx
        omega
      refine ⟨by simp [bfElimPivot, bfSwapRows, hst.1], by omega, by simp [hst.2.2.1], ?_, ?_, ?_⟩
      · intro pc hpc
        simp only [List.mem_append, List.mem_singleton] at hpc
        rcases hpc with hpc | rfl
        · exact hst.2.2.2.1 pc hpc
        · omega
      · intro row hrow
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
        split_ifs <;> simp
      · intro row hrow e he
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
        split_ifs at he
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
          rw [length_fieldMul]
          exact le_max_left _ _
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
          rw [length_bfAdd]
          exact le_max_left _ _
    · exact hst
  let sizeFn : (List (List (List Bool)) × ℕ × ℕ × List (List (List Bool))) → ℕ :=
    fun p => 30 * ((encIn p).length + 1) ^ 3
  have hsize : PolyBounded (fun p => (encIn p).length) sizeFn :=
    PolyBounded.of_forall_le 30 3 fun _ => le_rfl
  have hbound : ∀ p consumed st, consumed <+: List.range p.2.2.1 → inv p consumed st →
      (encRrefState st).length ≤ sizeFn p := by
    intro p _ st _ hst
    rcases st with ⟨pivRow, pivCols, rows⟩
    rcases hst with ⟨hrlen, hpiv_le, hpclen, hpcle, hrowle, hentle⟩
    dsimp only at hrlen hpiv_le hpclen hpcle hrowle hentle
    set L := (encIn p).length
    have hL_parts :
        p.1.length ≤ L ∧ p.2.1 ≤ L ∧ p.2.2.1 ≤ L ∧ (encMatrix p.2.2.2).length ≤ L ∧
        p.2.2.2.length ≤ L := by
      have h1 : p.1.length ≤ (encTable p.1).length := length_le_length_encList _ _
      have h2 : p.2.2.2.length ≤ (encMatrix p.2.2.2).length := length_le_length_encList _ _
      have hL_eq : L =
          2 * (encTable p.1).length + 1 +
          (2 * p.2.1 + 1 + (2 * p.2.2.1 + 1 + (encMatrix p.2.2.2).length)) := by
        simp [L, encIn, length_encPair, encUnary_apply]
      omega
    have hpc_enc : (encList encUnary pivCols).length ≤ L * (2 * L + 1) := by
      have h1 := length_encList_le_of_forall encUnary pivCols L (fun pc hpc => by
        have := hpcle pc hpc
        simp only [encUnary_apply, List.length_replicate]
        omega)
      exact h1.trans (Nat.mul_le_mul_right _ (by omega))
    have hrow_enc : ∀ row ∈ rows, (encList encBits row).length ≤ L * (2 * L + 1) := by
      intro row hrow
      have h1 := length_encList_le_of_forall encBits row L (fun e he => by
        have := hentle row hrow e he
        simp only [encBits_apply]
        omega)
      have hrl : row.length ≤ L := by have := hrowle row hrow; omega
      exact h1.trans (Nat.mul_le_mul_right _ hrl)
    have hmat_enc : (encMatrix rows).length ≤ L * (2 * (L * (2 * L + 1)) + 1) := by
      have h1 := length_encList_le_of_forall (encList encBits) rows (L * (2 * L + 1)) hrow_enc
      exact h1.trans (Nat.mul_le_mul_right _ (by omega))
    simp only [encRrefState, length_encPair, encUnary_apply, List.length_replicate]
    dsimp only [sizeFn]
    change 2 * pivRow + 1 + (2 * (encList encUnary pivCols).length + 1 + (encMatrix rows).length) ≤
      30 * (L + 1) ^ 3
    nlinarith
  have hfold := (foldlWith_spec
    (encIn := encPair encTable (encPair encUnary (encPair encUnary encMatrix)))
    (encP := encPair encTable encUnary) (encA := encUnary) (encB := encRrefState)
    (encL := encList encUnary)
    (par := fun p => (p.1, p.2.1))
    (list := fun p => List.range p.2.2.1)
    (init := fun p => (0, [], p.2.2.2))
    (step := fun pa st c => bfRrefStep pa.1 pa.2 st c)
    (by fun_prop)
    (by fun_prop)
    (by fun_prop)
    computableInPolyTime_bfRrefStep
    inv hbase hpres hsize hbound).1
  exact hfold

@[fun_prop]
theorem computableInPolyTime_bfRref' {α : Type} {enc : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {ncols elimCols : α → ℕ}
    {rows : α → List (List (List Bool))}
    (htab : ComputableInPolyTime tab enc encTable)
    (hncols : ComputableInPolyTime ncols enc encUnary)
    (helim : ComputableInPolyTime elimCols enc encUnary)
    (hrows : ComputableInPolyTime rows enc encMatrix) :
    ComputableInPolyTime (fun x => bfRref (tab x) (ncols x) (elimCols x) (rows x))
      enc encRrefState :=
  computableInPolyTime_bfRref.comp (htab.prod (hncols.prod (helim.prod hrows)))

@[fun_prop]
theorem computableInPolyTime_bfKernelVec :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℕ × List (List (List Bool)) × ℕ =>
        bfKernelVec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary)
        (encPair encMatrix encUnary))))
      (encList encBits) := by
  unfold bfKernelVec
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfKernelBasis :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ × List (List (List Bool)) =>
        bfKernelBasis p.1 p.2.1 p.2.2)
      (encPair encTable (encPair encUnary encMatrix))
      (encList (encList encBits)) := by
  unfold bfKernelBasis
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfParticularSol :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × List ℕ × List (List (List Bool)) =>
        bfParticularSol p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair (encList encUnary) encMatrix)))
      (encList encBits) := by
  unfold bfParticularSol
  fun_prop

@[fun_prop]
theorem computableInPolyTime_bfSolveAffine :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × ℕ × List (List (List Bool)) =>
        bfSolveAffine p.1 p.2.1 p.2.2)
      (encPair encTable (encPair encUnary encMatrix))
      (encPair (encList encBits) (encList (encList encBits))) := by
  unfold bfSolveAffine
  fun_prop


end CslibFrontier.Computability.PolyTime.LinearAlgebra
