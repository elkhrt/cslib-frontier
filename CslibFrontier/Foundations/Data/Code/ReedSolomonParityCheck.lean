module

public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Reed–Solomon Vandermonde Parity-Check Matrices in Polynomial Time

This module defines the `r × m` Vandermonde parity-check matrix over `ZMod q` with evaluation
points `0, 1, …, m - 1`, proves its distance lower bound for prime `q > m` (every nonzero vector of
Hamming weight at most `r` has nonzero syndrome), and constructs a corresponding integer `IntTable`
computable in deterministic polynomial time in `(log q, m, r)` on a multi-tape Turing machine.

## Main definitions

* `CslibFrontier.Code.rsParityCheckMatrix`: the `r × m` Vandermonde matrix over `ZMod q`.
* `CslibFrontier.Code.rsParityCheckTable`, `CslibFrontier.Code.rsParityCheckTableSafe`: integer
  table builders with entries in `{0, …, q - 1}`.

## Main results

* `CslibFrontier.Code.rsParityCheck_mulVec_ne_zero`: every nonzero vector of Hamming weight at most
  `r` has nonzero syndrome when `q` is prime and `m < q`.
* `CslibFrontier.Code.computableInPolyTime_rsParityCheckTableSafe`: multi-tape polynomial-time
  computability of `rsParityCheckTableSafe` on binary `q` and unary `(m, r)`.
-/

public section

namespace CslibFrontier.Code

open Cslib Cslib.LinearAlgebra Finset Matrix Polynomial Turing.MultiTapeTM
open scoped BigOperators

/-- The `r × m` Vandermonde parity-check matrix over `ZMod q` with evaluation points
`0, 1, …, m - 1`. -/
def rsParityCheckMatrix (q m r : ℕ) : Matrix (Fin r) (Fin m) (ZMod q) :=
  Matrix.of fun i j => ((j : ℕ) : ZMod q) ^ (i : ℕ)

/-- Every nonzero vector `u : Fin m → ZMod q` with Hamming weight `≤ r` has nonzero syndrome under
`rsParityCheckMatrix q m r` whenever `q` is prime and `m < q`. -/
theorem rsParityCheck_mulVec_ne_zero {q m r : ℕ} [Fact (Nat.Prime q)]
    (hmq : m < q) {u : Fin m → ZMod q} (hu : u ≠ 0) (hwt : hammingNorm u ≤ r) :
    (rsParityCheckMatrix q m r).mulVec u ≠ 0 := by
  intro hzero
  let S : Finset (Fin m) := Finset.univ.filter fun j => u j ≠ 0
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hu
  have hj₀_mem : j₀ ∈ S := Finset.mem_filter.2 ⟨mem_univ j₀, hj₀⟩
  let P : Polynomial (ZMod q) :=
    ∏ k ∈ S.erase j₀, (Polynomial.X - Polynomial.C ((k : ℕ) : ZMod q))
  have hdeg : P.natDegree < r := by
    have h1 : P.natDegree ≤ ∑ k ∈ S.erase j₀,
        (Polynomial.X - Polynomial.C ((k : ℕ) : ZMod q)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    have h2 : ∑ k ∈ S.erase j₀,
        (Polynomial.X - Polynomial.C ((k : ℕ) : ZMod q)).natDegree = (S.erase j₀).card := by
      simp_rw [Polynomial.natDegree_X_sub_C]; simp
    have hcard : (S.erase j₀).card + 1 = S.card :=
      Nat.sub_add_cancel (Finset.card_pos.2 ⟨j₀, hj₀_mem⟩) ▸
        by rw [Finset.card_erase_of_mem hj₀_mem]
    have hS : S.card ≤ r := hwt
    omega
  have hsum_zero : ∑ j : Fin m, P.eval ((j : ℕ) : ZMod q) * u j = 0 := by
    have heval : ∀ j : Fin m, P.eval ((j : ℕ) : ZMod q) =
        ∑ i : Fin r, P.coeff (i : ℕ) * ((j : ℕ) : ZMod q) ^ (i : ℕ) := by
      intro j
      rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    simp_rw [heval, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hrow := congrFun hzero i
    simp only [rsParityCheckMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply] at hrow
    calc ∑ j : Fin m, P.coeff (i : ℕ) * ((j : ℕ) : ZMod q) ^ (i : ℕ) * u j
        = P.coeff (i : ℕ) * ∑ j : Fin m, ((j : ℕ) : ZMod q) ^ (i : ℕ) * u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hrow, mul_zero]
  have hsum_single : ∑ j : Fin m, P.eval ((j : ℕ) : ZMod q) * u j =
      P.eval ((j₀ : ℕ) : ZMod q) * u j₀ := by
    refine Finset.sum_eq_single j₀ (fun j _ hj => ?_) (fun h => absurd (mem_univ j₀) h)
    by_cases huj : u j = 0
    · simp [huj]
    · have hj_mem : j ∈ S.erase j₀ :=
        Finset.mem_erase.2 ⟨hj, Finset.mem_filter.2 ⟨mem_univ j, huj⟩⟩
      have hP0 : P.eval ((j : ℕ) : ZMod q) = 0 := by
        simp only [P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hj_mem (by simp)
      simp [hP0]
  rw [hsum_single] at hsum_zero
  have hP_ne : P.eval ((j₀ : ℕ) : ZMod q) ≠ 0 := by
    simp only [P, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun k hk => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    refine sub_ne_zero.2 fun heq => ?_
    have hlt₁ : (j₀ : ℕ) < q := j₀.isLt.trans hmq
    have hlt₂ : (k : ℕ) < q := k.isLt.trans hmq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    exact (Finset.mem_erase.1 hk).1 (Fin.ext hval.symm)
  exact mul_ne_zero hP_ne hj₀ hsum_zero

/-- Iterative modular exponentiation `(a ^ e) % q` via `e` multiplications modulo `q`. -/
def modPowIter (q a e : ℕ) : ℕ :=
  (List.range e).foldl (fun acc _ => (acc * a) % q) (1 % q)

/-- `modPowIter q a e` computes `(a ^ e) % q`. -/
theorem modPowIter_eq (q a e : ℕ) : modPowIter q a e = a ^ e % q := by
  induction e with
  | zero => simp [modPowIter]
  | succ e ih =>
    unfold modPowIter at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, pow_succ,
      Nat.mod_mul_mod]

/-- Executable integer table builder for `rsParityCheckMatrix q m r`, with entries in
`{0, …, q - 1}`. -/
@[expose] def rsParityCheckTable (q m r : ℕ) : IntTable :=
  ⟨r, m, tabulateTable r m fun i j => ((modPowIter q j i : ℕ) : ℤ)⟩

/-- `rsParityCheckTable q m r` is always well-formed. -/
theorem rsParityCheckTable_wellFormed (q m r : ℕ) : (rsParityCheckTable q m r).WellFormed :=
  isTableShape_tabulateTable r m _

/-- Modulo `q`, `rsParityCheckTable q m r` equals `rsParityCheckMatrix q m r`. -/
theorem rsParityCheckTable_cast_zmod (q m r : ℕ) (i : Fin r) (j : Fin m) :
    (((rsParityCheckTable q m r).toMatrix i j : ℤ) : ZMod q) =
      rsParityCheckMatrix q m r i j := by
  change (((rsParityCheckTable q m r).entry i.val j.val : ℤ) : ZMod q) =
    ((j : ℕ) : ZMod q) ^ (i : ℕ)
  dsimp only [rsParityCheckTable, RowTable.entry]
  have h := rowEntry_tabulateTable_of_lt (fun a b => ((modPowIter q b a : ℕ) : ℤ)) i.isLt j.isLt
  simp only [rowEntry] at h
  rw [h, Int.cast_natCast, modPowIter_eq, ZMod.natCast_mod, Nat.cast_pow]

/-- Every entry of `rsParityCheckTable q m r` lies in `[0, q)` when `0 < q`. -/
theorem rsParityCheckTable_entry_lt {q : ℕ} (hq : 0 < q) (m r : ℕ) (i : Fin r) (j : Fin m) :
    0 ≤ (rsParityCheckTable q m r).toMatrix i j ∧
      (rsParityCheckTable q m r).toMatrix i j < q := by
  change 0 ≤ (rsParityCheckTable q m r).entry i.val j.val ∧
    (rsParityCheckTable q m r).entry i.val j.val < q
  dsimp only [rsParityCheckTable, RowTable.entry]
  have h := rowEntry_tabulateTable_of_lt (fun a b => ((modPowIter q b a : ℕ) : ℤ)) i.isLt j.isLt
  simp only [rowEntry] at h
  rw [h, modPowIter_eq]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt _ hq⟩

/-- Safe modular exponentiation guarded at `q = 0` for total polynomial-time computation. -/
def modPowIterSafe (q a e : ℕ) : ℕ :=
  if q = 0 then 0 else modPowIter q a e

/-- `modPowIterSafe` agrees with `modPowIter` for all positive moduli `q > 0`. -/
theorem modPowIterSafe_eq_of_pos {q : ℕ} (hq : 0 < q) (a e : ℕ) :
    modPowIterSafe q a e = modPowIter q a e := by
  simp [modPowIterSafe, hq.ne']

/-- Polynomial-time computability of `modPowIterSafe` on binary `(q, a)` and unary `e`. -/
theorem computableInPolyTime_modPowIterSafe :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => modPowIterSafe x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encNat) encUnary) encNat := by
  open Turing.MultiTapeTM.ComputableInPolyTime in
  let encIn := encPair (encPair encNat encNat) encUnary
  have hq : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1) encIn encNat := by fun_prop
  have ha : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2) encIn encNat := by fun_prop
  have he : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.2) encIn encUnary := by fun_prop
  have hstep : ComputableInPolyTime
      (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        if y.1.1.1.1 = 0 then 0 else (y.1.2 * y.1.1.1.2) % y.1.1.1.1)
      (encPair (encPair encIn encNat) encUnary) encNat := by
    have hcond : ComputableInPolyTime
        (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => decide (y.1.1.1.1 = 0))
        (encPair (encPair encIn encNat) encUnary) encBool :=
      decide_eq' (hq.comp ((fst _ _).comp (fst _ _))) (const 0)
    have hmul : ComputableInPolyTime
        (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => y.1.2 * y.1.1.1.2)
        (encPair (encPair encIn encNat) encUnary) encNat :=
      binary_mul.comp (((snd _ _).comp (fst _ _)).prod (ha.comp ((fst _ _).comp (fst _ _))))
    have hmod : ComputableInPolyTime
        (fun y : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => (y.1.2 * y.1.1.1.2) % y.1.1.1.1)
        (encPair (encPair encIn encNat) encUnary) encNat :=
      binary_mod' hmul (hq.comp ((fst _ _).comp (fst _ _)))
    exact ite_decide hcond (const 0) hmod
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ℕ => if x.1.1 = 0 then 0 else 1 % x.1.1) encIn encNat := by
    have hcond : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => decide (x.1.1 = 0))
        encIn encBool := decide_eq' hq (const 0)
    exact ite_decide hcond (const 0) (binary_mod' (const 1) hq)
  have hgrowth : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => (encNat x.1.1).length)
      encIn encUnary := (encoding_length encNat).comp hq
  have hfold := foldlWithInput_of_bounded_growth
    (encIn := encIn) (encA := encUnary) (encL := encList encUnary) (encB := encNat)
    (list := fun x => List.range x.2)
    (init := fun x => if x.1.1 = 0 then 0 else 1 % x.1.1)
    (step := fun x acc _ => if x.1.1 = 0 then 0 else (acc * x.1.2) % x.1.1)
    hinit ⟨unary_range' he, hstep, inferInstance, inferInstance⟩
    (growth := fun x => (encNat x.1.1).length) ⟨hgrowth.polyBounded, fun x acc _ _ => by
      by_cases hx0 : x.1.1 = 0
      · simp [hx0, encNat_apply]
      · simp only [hx0, ↓reduceIte, encNat_apply]
        rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact (Nat.size_le_size (Nat.mod_lt _ (Nat.pos_of_ne_zero hx0)).le).trans
          (Nat.le_add_left _ _)⟩
  refine hfold.of_enc_eq fun x => congrArg encNat ?_
  by_cases hx0 : x.1.1 = 0
  · simp only [modPowIterSafe, hx0, ↓reduceIte]
    clear hfold hgrowth hinit hstep hq ha he
    induction x.2 with
    | zero => rfl
    | succ e ih => rw [List.range_succ, List.foldl_append, ih]; rfl
  · simp only [modPowIterSafe, modPowIter, hx0, ↓reduceIte]

/-- Safe polynomial-time table builder agreeing with `rsParityCheckTable` for all `q > 0`. -/
def rsParityCheckTableSafe (q m r : ℕ) : IntTable :=
  ⟨r, m, tabulateTable r m fun i j => ((modPowIterSafe q j i : ℕ) : ℤ)⟩

@[simp]
theorem rsParityCheckTableSafe_numRows (q m r : ℕ) :
    (rsParityCheckTableSafe q m r).numRows = r := by
  simp [rsParityCheckTableSafe]

@[simp]
theorem rsParityCheckTableSafe_numCols (q m r : ℕ) :
    (rsParityCheckTableSafe q m r).numCols = m := by
  simp [rsParityCheckTableSafe]

/-- `rsParityCheckTableSafe` agrees with `rsParityCheckTable` whenever `0 < q`. -/
theorem rsParityCheckTableSafe_eq {q : ℕ} (hq : 0 < q) (m r : ℕ) :
    rsParityCheckTableSafe q m r = rsParityCheckTable q m r := by
  simp [rsParityCheckTableSafe, rsParityCheckTable, modPowIterSafe_eq_of_pos hq]

/-- Given binary `q` and unary `(m, r)`, `rsParityCheckTableSafe q m r` is computable in
deterministic polynomial time `poly(m, r, log q)`. -/
theorem computableInPolyTime_rsParityCheckTableSafe :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ => rsParityCheckTableSafe x.1 x.2.1 x.2.2)
      (encPair encNat (encPair encUnary encUnary)) IntTable.enc := by
  open Turing.MultiTapeTM.ComputableInPolyTime in
  open scoped IntTable in
  let encIn := encPair encNat (encPair encUnary encUnary)
  have hq : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => x.1) encIn encNat := by fun_prop
  have hm : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => x.2.1) encIn encUnary := by fun_prop
  have hr : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => x.2.2) encIn encUnary := by fun_prop
  have hentry : ComputableInPolyTime
      (fun p : TableIndex (ℕ × ℕ × ℕ) => ((modPowIterSafe p.ctx.1 p.col p.row : ℕ) : ℤ))
      (encPair (encPair encIn encUnary) encUnary) encIntBin := by
    have hval : ComputableInPolyTime
        (fun p : TableIndex (ℕ × ℕ × ℕ) => modPowIterSafe p.ctx.1 p.col p.row)
        (encPair (encPair encIn encUnary) encUnary) encNat :=
      computableInPolyTime_modPowIterSafe.comp
        (((hq.comp ((fst _ _).comp (fst _ _))).prod
          (unary_to_binary.comp (snd _ _))).prod
          ((snd _ _).comp (fst _ _)))
    exact intBin_natCast.comp hval
  have htab : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ =>
        tabulateTable x.2.2 x.2.1 fun i j => ((modPowIterSafe x.1 j i : ℕ) : ℤ))
      encIn encIntTable :=
    computableInPolyTime_tabulateTable hr hm hentry
  unfold rsParityCheckTableSafe
  fun_prop

end CslibFrontier.Code
