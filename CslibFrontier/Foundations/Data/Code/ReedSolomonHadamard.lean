/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List.Dot
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit Polynomial-Time Systematic Reed–Solomon–Hadamard Binary Code

This module constructs an explicit, polynomial-time computable systematic binary linear
error-correcting code `rsHadamardEncode k : List Bool → List Bool` of message length `k`,
block length `codeBlockLen k = k + 4 ^ (Nat.log 2 (max k 1) + 3) = O(k ^ 2)`, and relative
minimum Hamming distance strictly greater than `1 / 8`.

The construction concatenates an outer Reed–Solomon evaluation code over the binary extension
field `BinaryField (Nat.log 2 (max k 1) + 3)` with the inner binary Hadamard code and prepends
the message bits systematically.

## Main definitions

* `CslibFrontier.Code.ReedSolomonHadamard.codeFieldDeg`, `codeNonSysLen`, `codeBlockLen`:
  explicit code parameters for message length `k`.
* `CslibFrontier.Code.ReedSolomonHadamard.fieldPow`: iterative binary-field exponentiation
  via `Cslib.BinaryField.fieldMul`.
* `CslibFrontier.Code.ReedSolomonHadamard.rsHadamardMatrix`: explicit `codeNonSysLen k × k`
  parity-generator matrix over `Bool`.
* `CslibFrontier.Code.ReedSolomonHadamard.rsHadamardEncode`, `rsHadamardEncodeFn`: systematic
  binary linear encoder `y ↦ y ++ (G · y)`.

## Main results

* `CslibFrontier.Code.ReedSolomonHadamard.eight_mul_hammingDist_rsHadamardEncode_gt`: any two
  distinct `k`-bit messages map to codewords at Hamming distance strictly exceeding
  `codeBlockLen k / 8`.
* `CslibFrontier.Code.ReedSolomonHadamard.minDist_range_rsHadamardEncodeFn_gt`: the minimum
  distance `Cslib.Code.minDist (Set.range (rsHadamardEncodeFn k))` strictly exceeds
  `codeBlockLen k / 8`.
* `CslibFrontier.Code.ReedSolomonHadamard.computableInPolyTime_codeBlockLen`,
  `computableInPolyTime_rsHadamardMatrix`, `computableInPolyTime_rsHadamardEncode`:
  polynomial-time computability in unary message length `k`.
-/

public section

namespace CslibFrontier.Code.ReedSolomonHadamard

open Cslib Cslib.BinaryField Cslib.BitString Cslib.Code Turing.MultiTapeTM Polynomial Finset

attribute [local irreducible] ComputableInPolyTime

/-! ### Code Parameters -/

/-- Binary field extension degree `b = ⌊log₂(max k 1)⌋ + 3` for message length `k`. -/
def codeFieldDeg (k : ℕ) : ℕ :=
  Nat.log 2 (max k 1) + 3

/-- Number of non-systematic parity bits `2 ^ b * 2 ^ b`. -/
def codeNonSysLen (k : ℕ) : ℕ :=
  2 ^ codeFieldDeg k * 2 ^ codeFieldDeg k

/-- Total block length `k + 2 ^ b * 2 ^ b` of the systematic RS–Hadamard code. -/
def codeBlockLen (k : ℕ) : ℕ :=
  k + codeNonSysLen k

theorem codeFieldDeg_eq (k : ℕ) : codeFieldDeg k = Nat.log 2 (max k 1) + 3 := by
  rw [codeFieldDeg]

theorem codeNonSysLen_eq (k : ℕ) :
    codeNonSysLen k = 2 ^ codeFieldDeg k * 2 ^ codeFieldDeg k := by
  rw [codeNonSysLen]

theorem codeBlockLen_eq (k : ℕ) : codeBlockLen k = k + codeNonSysLen k := by
  rw [codeBlockLen]

theorem three_le_codeFieldDeg (k : ℕ) : 3 ≤ codeFieldDeg k := by
  unfold codeFieldDeg; omega

theorem codeFieldDeg_ne_zero (k : ℕ) : codeFieldDeg k ≠ 0 := by
  have := three_le_codeFieldDeg k; omega

theorem four_mul_max_lt_two_pow_codeFieldDeg (k : ℕ) :
    4 * max k 1 < 2 ^ codeFieldDeg k := by
  have h1 : max k 1 < 2 ^ (Nat.log 2 (max k 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (max k 1)
  have h2 : 2 ^ codeFieldDeg k = 4 * 2 ^ (Nat.log 2 (max k 1) + 1) := by
    unfold codeFieldDeg
    rw [show Nat.log 2 (max k 1) + 3 = (Nat.log 2 (max k 1) + 1) + 2 by omega, pow_add]
    ring
  omega

theorem two_pow_codeFieldDeg_le_eight_mul_max (k : ℕ) :
    2 ^ codeFieldDeg k ≤ 8 * max k 1 := by
  have hpos : max k 1 ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 (max k 1) ≤ max k 1 := Nat.pow_log_le_self 2 hpos
  have h2 : 2 ^ codeFieldDeg k = 8 * 2 ^ Nat.log 2 (max k 1) := by
    unfold codeFieldDeg
    rw [pow_add]
    ring
  omega

theorem eight_le_two_pow_codeFieldDeg (k : ℕ) : 8 ≤ 2 ^ codeFieldDeg k := by
  calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ codeFieldDeg k := Nat.pow_le_pow_right (by norm_num) (three_le_codeFieldDeg k)

theorem sixty_four_le_codeBlockLen (k : ℕ) : 64 ≤ codeBlockLen k := by
  have h8 := eight_le_two_pow_codeFieldDeg k
  unfold codeBlockLen codeNonSysLen
  nlinarith

theorem codeBlockLen_lt_two_mul_nonSysLen (k : ℕ) :
    codeBlockLen k < 2 * codeNonSysLen k := by
  have hk : k < 2 ^ codeFieldDeg k := by
    have h4 := four_mul_max_lt_two_pow_codeFieldDeg k
    omega
  have h8 := eight_le_two_pow_codeFieldDeg k
  unfold codeBlockLen codeNonSysLen
  nlinarith

/-! ### Explicit Generator Matrix and Systematic Encoder -/

/-- Compute `u ^ j` in coordinates using multiplication table `tab`, starting from `[true]`. -/
def fieldPow (tab : List (List (List Bool))) (u : List Bool) (j : ℕ) : List Bool :=
  (List.range j).foldl (fun acc _ => fieldMul tab acc u) [true]

theorem fieldOfBits_fieldPow {w : ℕ} (hw : w ≠ 0) (u : List Bool) (j : ℕ) :
    fieldOfBits (BinaryField.basis hw) (fieldPow (fieldTable w) u j) =
      (fieldOfBits (BinaryField.basis hw) u) ^ j := by
  unfold fieldPow
  rw [fieldOfBits_foldl_fieldMul (isMulTable_fieldTable hw), fieldOfBits_one hw, one_mul,
    List.map_const', List.prod_replicate, List.length_range]

/-- Explicit `codeNonSysLen k × k` generator matrix of the non-systematic RS–Hadamard part. -/
def rsHadamardMatrix (k : ℕ) : List (List Bool) :=
  let b := codeFieldDeg k
  let tab := fieldTable b
  (BitString.enumList b).flatMap fun u =>
    (BitString.enumList b).map fun a =>
      (List.range k).map fun j => listDot a (fieldPow tab u j)

theorem length_rsHadamardMatrix (k : ℕ) :
    (rsHadamardMatrix k).length = codeNonSysLen k := by
  unfold rsHadamardMatrix codeNonSysLen
  simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

theorem length_mem_rsHadamardMatrix {k : ℕ} {row : List Bool} (hrow : row ∈ rsHadamardMatrix k) :
    row.length = k := by
  unfold rsHadamardMatrix at hrow
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hrow
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
  simp

/-- Pad or truncate `y` to exactly `k` bits. -/
def padBits (k : ℕ) (y : List Bool) : List Bool :=
  (List.range k).map fun j => y.getD j false

@[simp]
theorem length_padBits (k : ℕ) (y : List Bool) : (padBits k y).length = k := by
  simp [padBits]

theorem padBits_of_length {k : ℕ} {y : List Bool} (hy : y.length = k) : padBits k y = y := by
  refine List.ext_getElem (by simp [hy]) fun i hi₁ hi₂ => ?_
  simp [padBits, List.getElem?_eq_getElem hi₂]

/-- Systematic RS–Hadamard encoding of a bit list `y` (of length `k`): `y ++ (G · y)`. -/
def rsHadamardEncode (k : ℕ) (y : List Bool) : List Bool :=
  let yPad := padBits k y
  yPad ++ (rsHadamardMatrix k).map fun row => listDot row yPad

theorem length_rsHadamardEncode (k : ℕ) (y : List Bool) :
    (rsHadamardEncode k y).length = codeBlockLen k := by
  simp [rsHadamardEncode, codeBlockLen, length_rsHadamardMatrix]

/-- Functional view of the systematic RS–Hadamard encoder on `Fin k → Bool`. -/
def rsHadamardEncodeFn (k : ℕ) (y : Fin k → Bool) : Fin (codeBlockLen k) → Bool :=
  fun i => (rsHadamardEncode k (List.ofFn y)).getD i.val false

theorem rsHadamardEncode_getD_prefix (k : ℕ) (y : List Bool) {i : ℕ} (hi : i < k) :
    (rsHadamardEncode k y).getD i false = y.getD i false := by
  unfold rsHadamardEncode
  rw [List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_left (by simp [hi])]
  simp [padBits]

theorem rsHadamardEncode_getD_parity (k : ℕ) (y : List Bool) {r : ℕ} (hr : r < codeNonSysLen k) :
    (rsHadamardEncode k y).getD (k + r) false =
      listDot ((rsHadamardMatrix k).getD r []) (padBits k y) := by
  unfold rsHadamardEncode
  have hr' : r < (rsHadamardMatrix k).length := by rw [length_rsHadamardMatrix]; exact hr
  rw [List.getD_append_right _ _ _ _ (by simp), length_padBits, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp [hr']), List.getElem_map, ← List.getD_eq_getElem _ [] hr']

/-! ### Minimum Distance Proof (`> 1 / 8` Relative Distance) -/

/-- Outer Reed–Solomon polynomial for binary message `y : Fin k → Bool` over
`BinaryField (codeFieldDeg k)`. -/
private noncomputable def rsPoly {k : ℕ} (y : Fin k → Bool) :
    Polynomial (BinaryField (codeFieldDeg k)) :=
  ∑ j : Fin k, if y j then X ^ j.val else 0

private theorem rsPoly_degree_lt {k : ℕ} (y : Fin k → Bool) :
    (rsPoly y).degree < (k : WithBot ℕ) := by
  unfold rsPoly
  refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j _ => ?_
  split_ifs
  · rw [Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr j.isLt
  · simp [WithBot.bot_lt_coe]

private theorem rsPoly_injective {k : ℕ} : Function.Injective (rsPoly (k := k)) := by
  intro y₁ y₂ h
  funext j
  have hc := congrArg (Polynomial.lcoeff (BinaryField (codeFieldDeg k)) j.val) h
  simp only [rsPoly, map_sum, Polynomial.lcoeff_apply] at hc
  have hsingle : ∀ y : Fin k → Bool,
      (∑ i : Fin k, (if y i then
        (X : Polynomial (BinaryField (codeFieldDeg k))) ^ i.val else 0).coeff j.val) =
        if y j then (1 : BinaryField (codeFieldDeg k)) else 0 := by
    intro y
    rw [Finset.sum_eq_single j]
    · split_ifs <;> simp [Polynomial.coeff_X_pow]
    · intro i _ hij
      have hne : j.val ≠ i.val := fun h' => hij (Fin.ext h'.symm)
      split_ifs <;> simp [Polynomial.coeff_X_pow, hne]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  rw [hsingle y₁, hsingle y₂] at hc
  cases hy1 : y₁ j <;> cases hy2 : y₂ j <;> simp_all

private theorem hadamardCode_finset_sum {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (f : κ → ι → Bool) (a : ι → Bool) :
    hadamardCode (∑ j ∈ s, f j) a = ∑ j ∈ s, hadamardCode (f j) a := by
  classical
  induction s using Finset.induction with
  | empty => simp [hadamardCode, dotProduct]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, hadamardCode_add_left, ih]
    rfl

private theorem listDot_row_eq_hadamard {k : ℕ} (y : Fin k → Bool)
    (u a : BitString (codeFieldDeg k)) :
    let hb := codeFieldDeg_ne_zero k
    let tab := fieldTable (codeFieldDeg k)
    let row := (List.range k).map fun j => listDot (List.ofFn a) (fieldPow tab (List.ofFn u) j)
    listDot row (List.ofFn y) =
      hadamardCode
        (BinaryField.equivBits hb ((rsPoly y).eval ((BinaryField.equivBits hb).symm u))) a := by
  intro hb tab row
  have hrow_eq : row = List.ofFn fun j : Fin k =>
      listDot (List.ofFn a) (fieldPow tab (List.ofFn u) j.val) := by
    refine List.ext_getElem (by simp [row]) fun i hi₁ hi₂ => by simp [row]
  rw [hrow_eq, listDot_ofFn]
  have heval : (rsPoly y).eval ((BinaryField.equivBits hb).symm u) =
      ∑ j : Fin k, if y j then ((BinaryField.equivBits hb).symm u) ^ j.val else 0 := by
    unfold rsPoly
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [heval, map_sum, hadamardCode_finset_sum]
  have hterm : ∀ j : Fin k,
      listDot (List.ofFn a) (fieldPow tab (List.ofFn u) j.val) =
        hadamardCode (BinaryField.equivBits hb (((BinaryField.equivBits hb).symm u) ^ j.val))
          a := by
    intro j
    have hpow := fieldOfBits_fieldPow hb (List.ofFn u) j.val
    rw [fieldOfBits_ofFn hb u] at hpow
    have hbits : ∀ t : Fin (codeFieldDeg k),
        (fieldPow tab (List.ofFn u) j.val).getD t.val false =
          BinaryField.equivBits hb (((BinaryField.equivBits hb).symm u) ^ j.val) t := by
      intro t
      rw [← hpow, equivBits_fieldOfBits hb]
    have hpow_case : (fieldPow tab (List.ofFn u) j.val).length = codeFieldDeg k ∨
        fieldPow tab (List.ofFn u) j.val = [true] := by
      cases hj : j.val with
      | zero => exact Or.inr (by simp [fieldPow])
      | succ j' =>
        left
        unfold fieldPow
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, length_fieldMul]
        exact (isMulTable_fieldTable hb).1
    have hdot_getD : ∀ (w : List Bool), (w.length = codeFieldDeg k ∨ w = [true]) →
        listDot (List.ofFn a) w = a ⬝ᵥ (fun t : Fin (codeFieldDeg k) => w.getD t.val false) := by
      intro w hw
      rcases hw with hlen | rfl
      · have hw' : w = List.ofFn (fun t : Fin (codeFieldDeg k) => w.getD t.val false) := by
          refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
          simp [List.getElem?_eq_getElem hi₁]
        conv_lhs => rw [hw']
        exact listDot_ofFn a _
      · have hpos : 0 < codeFieldDeg k := Nat.pos_of_ne_zero hb
        have h1 : listDot (List.ofFn a) [true] = a ⟨0, hpos⟩ := by
          unfold listDot
          cases hl : List.ofFn a with
          | nil =>
            have := congrArg List.length hl
            simp at this
            omega
          | cons b bs =>
            have hb0 : b = a ⟨0, hpos⟩ := by
              have h := congrArg (fun l => l.getD 0 false) hl
              rw [List.getD_eq_getElem (List.ofFn a) false (by simp [hpos]),
                List.getElem_ofFn] at h
              simpa using h.symm
            simp [hb0]
        rw [h1]
        have hdot1 : a ⬝ᵥ (fun t : Fin (codeFieldDeg k) => ([true] : List Bool).getD t.val false) =
            a ⟨0, hpos⟩ := by
          unfold dotProduct
          rw [Finset.sum_eq_single ⟨0, hpos⟩]
          · simp only [List.getD_cons_zero]
            cases a ⟨0, hpos⟩ <;> rfl
          · intro t _ ht
            have ht0 : t.val ≠ 0 := fun h => ht (Fin.ext h)
            cases htv : t.val with
            | zero => exact absurd htv ht0
            | succ m =>
              dsimp only
              rw [htv]
              simp only [List.getD_cons_succ, List.getD_nil]
              cases a t <;> rfl
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        exact hdot1.symm
    rw [hdot_getD _ hpow_case]
    have hfun : (fun t : Fin (codeFieldDeg k) =>
        (fieldPow tab (List.ofFn u) j.val).getD t.val false) =
        BinaryField.equivBits hb (((BinaryField.equivBits hb).symm u) ^ j.val) :=
      funext hbits
    rw [hfun, hadamardCode_comm, hadamardCode_apply]
  unfold dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [hterm j]
  cases y j with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, map_zero, hadamardCode, dotProduct, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero]
    change _ * (0 : Bool) = 0
    exact mul_zero _
  | true =>
    simp only [↓reduceIte]
    change _ * (1 : Bool) = _
    exact mul_one _

/-- Reading the `(uIdx, aIdx)` parity bit of `rsHadamardEncode k (List.ofFn y)` recovers the
corresponding Reed–Solomon–Hadamard bit. -/
private theorem rsHadamardEncode_parity_bit {k : ℕ} (y : Fin k → Bool)
    (uIdx aIdx : Fin (2 ^ codeFieldDeg k)) :
    let hb := codeFieldDeg_ne_zero k
    let u := (BitString.equivFin (codeFieldDeg k)).symm uIdx
    let a := (BitString.equivFin (codeFieldDeg k)).symm aIdx
    let pos : ℕ := k + (uIdx.val * 2 ^ codeFieldDeg k + aIdx.val)
    (rsHadamardEncode k (List.ofFn y)).getD pos false =
      hadamardCode
        (BinaryField.equivBits hb ((rsPoly y).eval ((BinaryField.equivBits hb).symm u))) a := by
  intro hb u a pos
  have h1 : uIdx.val * 2 ^ codeFieldDeg k + aIdx.val <
      2 ^ codeFieldDeg k * 2 ^ codeFieldDeg k := by
    have hu := uIdx.isLt
    have ha := aIdx.isLt
    have : (uIdx.val + 1) * 2 ^ codeFieldDeg k ≤ 2 ^ codeFieldDeg k * 2 ^ codeFieldDeg k :=
      Nat.mul_le_mul_right _ hu
    nlinarith
  have hrow_at : (rsHadamardMatrix k).getD (uIdx.val * 2 ^ codeFieldDeg k + aIdx.val) [] =
      (List.range k).map fun j =>
        listDot (List.ofFn a) (fieldPow (fieldTable (codeFieldDeg k)) (List.ofFn u) j) := by
    let tab := fieldTable (codeFieldDeg k)
    let rowFn : List Bool → List Bool → List Bool :=
      fun uL aL => (List.range k).map fun j => listDot aL (fieldPow tab uL j)
    let blockFn : List Bool → List (List Bool) :=
      fun uL => (BitString.enumList (codeFieldDeg k)).map (rowFn uL)
    have hidx : ∀ (xs : List (List Bool)) (ui ai : ℕ),
        ui < xs.length → ai < 2 ^ codeFieldDeg k →
        (xs.flatMap blockFn).getD (ui * 2 ^ codeFieldDeg k + ai) [] =
          (blockFn (xs.getD ui [])).getD ai [] := by
      intro xs
      induction xs with
      | nil => intro ui _ hui; simp at hui
      | cons x xs ih =>
        intro ui ai hui hai
        cases ui with
        | zero =>
          simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
          rw [List.getD_append _ _ _ _ (by simp [blockFn, hai])]
        | succ ui' =>
          simp only [List.flatMap_cons, List.getD_cons_succ]
          have hblen : (blockFn x).length = 2 ^ codeFieldDeg k := by simp [blockFn]
          have hge : (blockFn x).length ≤ (ui' + 1) * 2 ^ codeFieldDeg k + ai := by
            rw [hblen, Nat.succ_mul]; omega
          rw [List.getD_append_right _ _ _ _ hge]
          have hsub' : (ui' + 1) * 2 ^ codeFieldDeg k + ai - (blockFn x).length =
              ui' * 2 ^ codeFieldDeg k + ai := by
            rw [hblen, Nat.succ_mul]; omega
          rw [hsub']
          exact ih ui' ai (Nat.lt_of_succ_lt_succ hui) hai
    have hmat : rsHadamardMatrix k = (BitString.enumList (codeFieldDeg k)).flatMap blockFn := rfl
    rw [hmat, hidx (BitString.enumList (codeFieldDeg k)) uIdx.val aIdx.val
      (by simp [uIdx.isLt]) aIdx.isLt]
    have hu_eq : (BitString.enumList (codeFieldDeg k)).getD uIdx.val [] = List.ofFn u := by
      rw [List.getD_eq_getElem _ _ (by simp [uIdx.isLt])]
      simp [BitString.enumList_eq_ofFn, u]
    rw [hu_eq]
    simp only [blockFn]
    rw [List.getD_eq_getElem _ _ (by simp [aIdx.isLt]), List.getElem_map]
    have ha_elem : (BitString.enumList (codeFieldDeg k))[aIdx.val]'(by simp [aIdx.isLt]) =
        List.ofFn a := by
      simp [BitString.enumList_eq_ofFn, a]
    rw [ha_elem]
  have henc : rsHadamardEncode k (List.ofFn y) =
      List.ofFn y ++ (rsHadamardMatrix k).map fun row => listDot row (List.ofFn y) := by
    simp [rsHadamardEncode, padBits_of_length List.length_ofFn]
  rw [henc, List.getD_append_right _ _ _ _ (by simp [pos])]
  have hsub : pos - (List.ofFn y).length = uIdx.val * 2 ^ codeFieldDeg k + aIdx.val := by
    simp [pos]
  rw [hsub]
  have hidx_lt : uIdx.val * 2 ^ codeFieldDeg k + aIdx.val < (rsHadamardMatrix k).length := by
    rw [length_rsHadamardMatrix]; exact h1
  rw [List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map]
  have hget : (rsHadamardMatrix k)[uIdx.val * 2 ^ codeFieldDeg k + aIdx.val]'hidx_lt =
      (rsHadamardMatrix k).getD (uIdx.val * 2 ^ codeFieldDeg k + aIdx.val) [] :=
    (List.getD_eq_getElem _ _ hidx_lt).symm
  rw [hget, hrow_at]
  exact listDot_row_eq_hadamard y u a

/-- **Relative minimum distance `> 1 / 8`**: any two distinct `k`-bit messages encode to
codewords of `rsHadamardEncodeFn k` at Hamming distance strictly greater than
`codeBlockLen k / 8`. -/
theorem eight_mul_hammingDist_rsHadamardEncode_gt {k : ℕ} {y₁ y₂ : Fin k → Bool}
    (hne : y₁ ≠ y₂) :
    codeBlockLen k < 8 * hammingDist (rsHadamardEncodeFn k y₁) (rsHadamardEncodeFn k y₂) := by
  let b := codeFieldDeg k
  have hb : b ≠ 0 := codeFieldDeg_ne_zero k
  let F := BinaryField b
  let w₁ : F → F := fun x => (rsPoly y₁).eval x
  let w₂ : F → F := fun x => (rsPoly y₂).eval x
  have hcardF : Fintype.card F = 2 ^ b := by
    rw [Fintype.card_congr (BinaryField.equivBits hb).toEquiv, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hw1 : w₁ ∈ reedSolomon (id : F → F) k := eval_mem_reedSolomon id (rsPoly_degree_lt y₁)
  have hw2 : w₂ ∈ reedSolomon (id : F → F) k := eval_mem_reedSolomon id (rsPoly_degree_lt y₂)
  have hwne : w₁ ≠ w₂ := by
    intro heq
    have hpne : rsPoly y₁ - rsPoly y₂ ≠ 0 := sub_ne_zero.mpr (rsPoly_injective.ne hne)
    have hdeg : (rsPoly y₁ - rsPoly y₂).natDegree < k := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hpne]
      exact (Polynomial.degree_sub_le _ _).trans_lt
        (max_lt (rsPoly_degree_lt y₁) (rsPoly_degree_lt y₂))
    have hzeros := card_filter_eval_eq_zero_le (α := id) Function.injective_id hpne
    have hall : #{x : F | (rsPoly y₁ - rsPoly y₂).eval x = 0} = Fintype.card F := by
      have : ({x : F | (rsPoly y₁ - rsPoly y₂).eval x = 0} : Finset F) = Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Polynomial.eval_sub,
          sub_eq_zero, iff_true]
        exact congrFun heq x
      rw [this, Finset.card_univ]
    dsimp only [id] at hzeros
    rw [hall, hcardF] at hzeros
    have h4 : 4 * max k 1 < 2 ^ b := four_mul_max_lt_two_pow_codeFieldDeg k
    omega
  have houter : 2 ^ b - k + 1 ≤ hammingDist w₁ w₂ := by
    have hsub := le_hammingNorm_of_mem_reedSolomon (α := id) Function.injective_id
      (Submodule.sub_mem _ hw1 hw2) (sub_ne_zero.mpr hwne)
    rw [hcardF] at hsub
    rw [hammingDist_comm, hammingDist_eq_hammingNorm]
    simpa [sub_eq_neg_add] using hsub
  have houter_half : 2 ^ b < 2 * hammingDist w₁ w₂ := by
    have h4 : 4 * max k 1 < 2 ^ b := four_mul_max_lt_two_pow_codeFieldDeg k
    omega
  -- Map `(uIdx, aIdx)` into the parity slice of `Fin (codeBlockLen k)`.
  let embed : Fin (2 ^ b) × Fin (2 ^ b) → Fin (codeBlockLen k) := fun p =>
    ⟨k + (p.1.val * 2 ^ b + p.2.val), by
      unfold codeBlockLen codeNonSysLen
      have hu := p.1.isLt; have ha := p.2.isLt
      have : (p.1.val + 1) * 2 ^ b ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hu
      change k + (p.1.val * 2 ^ b + p.2.val) < k + 2 ^ b * 2 ^ b
      nlinarith⟩
  have hembed_inj : Function.Injective embed := by
    intro p₁ p₂ h
    have hval := congrArg Fin.val h
    simp only [embed] at hval
    have heq : p₁.1.val * 2 ^ b + p₁.2.val = p₂.1.val * 2 ^ b + p₂.2.val := by omega
    have hdiv := congrArg (· / 2 ^ b) heq
    have hmod := congrArg (· % 2 ^ b) heq
    have hpos : 0 < 2 ^ b := by positivity
    rw [mul_comm p₁.1.val, mul_comm p₂.1.val] at hdiv hmod
    rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt p₁.2.isLt, Nat.div_eq_of_lt p₂.2.isLt, add_zero, add_zero] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt p₁.2.isLt, Nat.mod_eq_of_lt p₂.2.isLt] at hmod
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  let diffPairs : Finset (Fin (2 ^ b) × Fin (2 ^ b)) :=
    Finset.univ.filter fun p =>
      rsHadamardEncodeFn k y₁ (embed p) ≠ rsHadamardEncodeFn k y₂ (embed p)
  have hle_dist : diffPairs.card ≤
      hammingDist (rsHadamardEncodeFn k y₁) (rsHadamardEncodeFn k y₂) := by
    rw [hammingDist, ← Finset.card_image_of_injective diffPairs hembed_inj]
    refine Finset.card_le_card fun idx hidx => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hidx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  -- Express `2 * diffPairs.card` via `two_mul_hammingDist_hadamardCode`.
  have hpair_card : 2 * diffPairs.card = 2 ^ b * hammingDist w₁ w₂ := by
    have hsum1 : diffPairs.card =
        ∑ uIdx : Fin (2 ^ b),
          hammingDist
            (hadamardCode (BinaryField.equivBits hb (w₁ ((BinaryField.equivBits hb).symm
              ((BitString.equivFin b).symm uIdx)))))
            (hadamardCode (BinaryField.equivBits hb (w₂ ((BinaryField.equivBits hb).symm
              ((BitString.equivFin b).symm uIdx))))) := by
      have hcard_prod : diffPairs.card =
          ∑ uIdx : Fin (2 ^ b),
            (Finset.univ.filter fun aIdx : Fin (2 ^ b) =>
              rsHadamardEncodeFn k y₁ (embed (uIdx, aIdx)) ≠
                rsHadamardEncodeFn k y₂ (embed (uIdx, aIdx))).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => ?_) (fun p₁ _ p₂ _ h => ?_)
          (fun q hq => ?_)
        · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩
        · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
          exact Prod.ext h1 (eq_of_heq h2)
        · refine ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩, rfl⟩
      rw [hcard_prod]
      refine Finset.sum_congr rfl fun uIdx _ => ?_
      rw [hammingDist]
      refine Finset.card_bij (fun aIdx _ => (BitString.equivFin b).symm aIdx)
        (fun aIdx ha => ?_) (fun _ _ _ _ h => (BitString.equivFin b).symm.injective h)
        (fun a ha => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        simpa only [rsHadamardEncodeFn, embed, rsHadamardEncode_parity_bit, w₁, w₂, b] using ha
      · refine ⟨BitString.equivFin b a, ?_, (BitString.equivFin b).symm_apply_apply a⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        simpa only [rsHadamardEncodeFn, embed, rsHadamardEncode_parity_bit, w₁, w₂, b,
          Equiv.symm_apply_apply] using ha
    rw [hsum1, Finset.mul_sum]
    have hterm : ∀ uIdx : Fin (2 ^ b),
        2 * hammingDist
            (hadamardCode (BinaryField.equivBits hb (w₁ ((BinaryField.equivBits hb).symm
              ((BitString.equivFin b).symm uIdx)))))
            (hadamardCode (BinaryField.equivBits hb (w₂ ((BinaryField.equivBits hb).symm
              ((BitString.equivFin b).symm uIdx))))) =
          if w₁ ((BinaryField.equivBits hb).symm ((BitString.equivFin b).symm uIdx)) ≠
              w₂ ((BinaryField.equivBits hb).symm ((BitString.equivFin b).symm uIdx))
          then 2 ^ b else 0 := by
      intro uIdx
      split_ifs with hne_u
      · have hne_bits :
            BinaryField.equivBits hb (w₁ ((BinaryField.equivBits hb).symm
              ((BitString.equivFin b).symm uIdx))) ≠
            BinaryField.equivBits hb (w₂ ((BinaryField.equivBits hb).symm
              ((BitString.equivFin b).symm uIdx))) :=
          (BinaryField.equivBits hb).injective.ne hne_u
        simpa [Fintype.card_fin] using two_mul_hammingDist_hadamardCode hne_bits
      · push Not at hne_u
        rw [hne_u, hammingDist_self, mul_zero]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm _ (2 ^ b)]
    congr 1
    rw [hammingDist]
    let eF : Fin (2 ^ b) ≃ F :=
      (BitString.equivFin b).symm.trans (BinaryField.equivBits hb).symm.toEquiv
    refine Finset.card_bij (fun uIdx _ => eF uIdx) (fun uIdx hu => ?_)
      (fun _ _ _ _ h => eF.injective h) (fun x hx => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · refine ⟨eF.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eF.apply_symm_apply x⟩
      simpa [eF] using (Finset.mem_filter.mp hx).2
  have h4 : codeNonSysLen k < 4 * diffPairs.card := by
    unfold codeNonSysLen
    have : 4 * diffPairs.card = 2 ^ b * (2 * hammingDist w₁ w₂) := by linarith
    rw [this]
    exact Nat.mul_lt_mul_of_pos_left houter_half (by positivity)
  have h2 := codeBlockLen_lt_two_mul_nonSysLen k
  omega


/-- Minimum Hamming distance of the systematic RS–Hadamard code exceeds
`codeBlockLen k / 8`. -/
theorem minDist_range_rsHadamardEncodeFn_gt (k : ℕ) :
    ((codeBlockLen k / 8 : ℕ) : ℕ∞) < Cslib.Code.minDist (Set.range (rsHadamardEncodeFn k)) := by
  rw [Cslib.Code.natCast_lt_minDist_iff]
  rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hne
  have hy : y₁ ≠ y₂ := fun h => hne (congrArg (rsHadamardEncodeFn k) h)
  have hgt := eight_mul_hammingDist_rsHadamardEncode_gt hy
  omega

/-! ### Polynomial-Time Computability of `rsHadamardMatrix` and `rsHadamardEncode` -/

/-- `codeFieldDeg k = Nat.log 2 (max k 1) + 3` is polynomial-time in unary `k`. -/
@[fun_prop]
theorem computableInPolyTime_codeFieldDeg :
    ComputableInPolyTime codeFieldDeg encUnary encUnary := by
  have hmax : ComputableInPolyTime (fun k : ℕ => max k 1) encUnary encUnary := by
    have heq : (fun k : ℕ => max k 1) = fun k => if decide (k = 0) = true then 1 else k := by
      funext k
      cases k <;> simp
    rw [heq]
    have hdec : ComputableInPolyTime (fun k : ℕ => decide (k = 0)) encUnary encBool :=
      ComputableInPolyTime.id'.decide_eq' (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.ite hdec (ComputableInPolyTime.const 1) ComputableInPolyTime.id'
  have hlog : ComputableInPolyTime (fun k : ℕ => Nat.log 2 (max k 1)) encUnary encUnary :=
    ComputableInPolyTime.unary_log_two.comp hmax
  unfold codeFieldDeg
  exact ComputableInPolyTime.unary_add.comp (hlog.prod (ComputableInPolyTime.const 3))

/-- `2 ^ (codeFieldDeg k + 1)` is polynomial-time in unary `k`. -/
@[fun_prop]
theorem computableInPolyTime_twoPow_codeFieldDeg_succ :
    ComputableInPolyTime (fun k : ℕ => 2 ^ (codeFieldDeg k + 1)) encUnary encUnary := by
  have hcount : ComputableInPolyTime (fun k : ℕ => codeFieldDeg k + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_succ.comp computableInPolyTime_codeFieldDeg
  have hstep : ComputableInPolyTime (fun x : ℕ => x + x) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (ComputableInPolyTime.id'.prod ComputableInPolyTime.id')
  have hpow_iter : ∀ i : ℕ, ((fun x : ℕ => x + x)^[i] 1) = 2 ^ i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ, mul_two]
  have hiter : ComputableInPolyTime
      (fun k : ℕ => (fun x : ℕ => x + x)^[codeFieldDeg k + 1] 1) encUnary encUnary :=
    ComputableInPolyTime.iterate (encState := encUnary)
      (count := fun k => codeFieldDeg k + 1) (init := fun _ => 1) (step := fun x => x + x)
      hcount (ComputableInPolyTime.const 1) hstep
      (bound := fun k => 16 * (k + 1))
      (PolyBounded.of_forall_le 16 1 fun k => by simp [encUnary_apply])
      (fun k i hi => by
        rw [hpow_iter i, encUnary_apply, List.length_replicate]
        have hpow : 2 ^ i ≤ 2 ^ (codeFieldDeg k + 1) := Nat.pow_le_pow_right (by norm_num) hi
        have h8 := two_pow_codeFieldDeg_le_eight_mul_max k
        rw [pow_succ] at hpow
        omega)
  have heq : (fun k : ℕ => (fun x : ℕ => x + x)^[codeFieldDeg k + 1] 1) =
      fun k => 2 ^ (codeFieldDeg k + 1) := funext fun k => hpow_iter (codeFieldDeg k + 1)
  rwa [← heq]

/-- `fieldTable (codeFieldDeg k)` is polynomial-time in unary `k`. -/
private theorem computableInPolyTime_fieldTable_codeFieldDeg :
    ComputableInPolyTime (fun k : ℕ => fieldTable (codeFieldDeg k)) encUnary encTable := by
  unfold fieldTable modulusBits
  have hcode : ComputableInPolyTime
      (fun k : ℕ => leastIrreducibleCode (2 ^ (codeFieldDeg k + 1)) (codeFieldDeg k))
      encUnary encUnary :=
    computableInPolyTime_leastIrreducibleCode.comp
      (computableInPolyTime_twoPow_codeFieldDeg_succ.prod computableInPolyTime_codeFieldDeg)
  exact computableInPolyTime_powerMulTable.comp (computableInPolyTime_bits_unary.comp hcode)

/-- `fieldPow tab u j` is polynomial-time in `(tab, u, j)` with `j` in unary. -/
private theorem computableInPolyTime_fieldPow :
    ComputableInPolyTime (fun p : (List (List (List Bool)) × List Bool) × ℕ =>
      fieldPow p.1.1 p.1.2 p.2)
      (encPair (encPair encTable encBits) encUnary) encBits := by
  let encP := encPair encTable encBits
  let encIn := encPair encP encUnary
  have hlist : ComputableInPolyTime (fun p : (List (List (List Bool)) × List Bool) × ℕ =>
      List.range p.2) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encP encUnary)
  have hinit : ComputableInPolyTime (fun _ : (List (List (List Bool)) × List Bool) × ℕ =>
      [true]) encIn encBits :=
    ComputableInPolyTime.const [true]
  have hstep : ComputableInPolyTime
      (fun q : ((List (List (List Bool)) × List Bool) × List Bool) × ℕ =>
        fieldMul q.1.1.1 q.1.2 q.1.1.2)
      (encPair (encPair encP encBits) encUnary) encBits := by
    have hp := ComputableInPolyTime.fst encP encBits |>.comp
      (ComputableInPolyTime.fst (encPair encP encBits) encUnary)
    have htab := (ComputableInPolyTime.fst encTable encBits).comp hp
    have hu := (ComputableInPolyTime.snd encTable encBits).comp hp
    have hacc := (ComputableInPolyTime.snd encP encBits).comp
      (ComputableInPolyTime.fst (encPair encP encBits) encUnary)
    exact computableInPolyTime_fieldMul' htab hacc hu
  have hfold := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encP) (encA := encUnary) (encL := encList encUnary) (encB := encBits)
    (par := Prod.fst) (list := fun p => List.range p.2) (init := fun _ => [true])
    (step := fun par acc _ => fieldMul par.1 acc par.2)
    (ComputableInPolyTime.fst encP encUnary) hlist hinit hstep
    (fun p _ state => state.length ≤ p.1.1.length + 1)
    (fun _ => by simp)
    (fun p _ _ _ _ _ => by rw [length_fieldMul]; omega)
    (size := fun p => (encIn p).length + 1)
    (PolyBounded.of_forall_le 1 1 fun p => by simp)
    (fun p _ state _ h => by
      have htab_le : p.1.1.length ≤ (encIn p).length := by
        have h1 : p.1.1.length ≤ (encTable p.1.1).length :=
          length_le_length_encList (encList encBits) p.1.1
        have h2 : (encTable p.1.1).length ≤ (encP p.1).length := by
          simp only [encP, length_encPair]; omega
        have h3 : (encP p.1).length ≤ (encIn p).length := by
          simp only [encIn, length_encPair]; omega
        omega
      simpa [encBits] using h.trans (Nat.add_le_add_right htab_le 1))
  exact hfold.1

private theorem computableInPolyTime_fieldPow' {α : Type} {encIn : α ↪ List Bool}
    {tab : α → List (List (List Bool))} {u : α → List Bool} {j : α → ℕ}
    (htab : ComputableInPolyTime tab encIn encTable)
    (hu : ComputableInPolyTime u encIn encBits)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => fieldPow (tab x) (u x) (j x)) encIn encBits :=
  computableInPolyTime_fieldPow.comp ((htab.prod hu).prod hj)

/-- Polynomial-time computability of the RS–Hadamard parity-generator matrix `rsHadamardMatrix k`
in unary `k`. -/
@[fun_prop]
theorem computableInPolyTime_rsHadamardMatrix :
    ComputableInPolyTime rsHadamardMatrix encUnary (encList encBits) := by
  have henum : ComputableInPolyTime (fun k : ℕ => BitString.enumList (codeFieldDeg k))
      encUnary (encList encBits) := by
    refine ComputableInPolyTime.bitsEnumList_of_polyBounded computableInPolyTime_codeFieldDeg ?_
    exact PolyBounded.of_forall_le 8 1 fun k => by
      have h8 := two_pow_codeFieldDeg_le_eight_mul_max k
      simp only [encUnary_apply, List.length_replicate, pow_one]
      omega
  -- Compute `(k, u, a) ↦ row` in poly-time.
  let encKU := encPair encUnary encBits
  let encKUA := encPair encKU encBits
  have hrow : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
      (List.range p.1.1).map fun j =>
        listDot p.2 (fieldPow (fieldTable (codeFieldDeg p.1.1)) p.1.2 j))
      encKUA encBits := by
    have hk : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) encKUA encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst encKU encBits)
    have hrange : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => List.range p.1.1)
        encKUA (encList encUnary) := ComputableInPolyTime.range.comp hk
    have hbit : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × ℕ =>
          listDot q.1.2 (fieldPow (fieldTable (codeFieldDeg q.1.1.1)) q.1.1.2 q.2))
        (encPair encKUA encUnary) encBool := by
      have hp : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ => q.1)
          (encPair encKUA encUnary) encKUA := ComputableInPolyTime.fst encKUA encUnary
      have hk' : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ => q.1.1.1)
          (encPair encKUA encUnary) encUnary := hk.comp hp
      have hu' : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ => q.1.1.2)
          (encPair encKUA encUnary) encBits :=
        ((ComputableInPolyTime.snd encUnary encBits).comp
          (ComputableInPolyTime.fst encKU encBits)).comp hp
      have ha' : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ => q.1.2)
          (encPair encKUA encUnary) encBits :=
        (ComputableInPolyTime.snd encKU encBits).comp hp
      have hj' : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × ℕ => q.2)
          (encPair encKUA encUnary) encUnary := ComputableInPolyTime.snd encKUA encUnary
      have htab' : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × ℕ => fieldTable (codeFieldDeg q.1.1.1))
          (encPair encKUA encUnary) encTable :=
        computableInPolyTime_fieldTable_codeFieldDeg.comp hk'
      exact ComputableInPolyTime.bitsListDot ha' (computableInPolyTime_fieldPow' htab' hu' hj')
    exact ComputableInPolyTime.mapToBitsWithInput
      (f := fun (p : (ℕ × List Bool) × List Bool) (j : ℕ) =>
        listDot p.2 (fieldPow (fieldTable (codeFieldDeg p.1.1)) p.1.2 j))
      hrange hbit
  have hblock : ComputableInPolyTime (fun p : ℕ × List Bool =>
      (BitString.enumList (codeFieldDeg p.1)).map fun a =>
        (List.range p.1).map fun j =>
          listDot a (fieldPow (fieldTable (codeFieldDeg p.1)) p.2 j))
      encKU (encList encBits) := by
    have henum' := henum.comp (ComputableInPolyTime.fst encUnary encBits)
    exact ComputableInPolyTime.mapWithInput
      (f := fun (p : ℕ × List Bool) (a : List Bool) =>
        (List.range p.1).map fun j =>
          listDot a (fieldPow (fieldTable (codeFieldDeg p.1)) p.2 j))
      henum' hrow
  unfold rsHadamardMatrix
  exact ComputableInPolyTime.flatMapWithInput henum hblock

/-- Polynomial-time computability of `padBits k y` in `(k, y)` with `k` in unary. -/
@[fun_prop]
theorem computableInPolyTime_padBits :
    ComputableInPolyTime (fun p : ℕ × List Bool => padBits p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold padBits
  have hrange : ComputableInPolyTime (fun p : ℕ × List Bool => List.range p.1)
      (encPair encUnary encBits) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encBits)
  have hget : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.2.getD q.2 false)
      (encPair (encPair encUnary encBits) encUnary) encBool := by
    have hy := (ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encUnary)
    have hj := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
    exact (ComputableInPolyTime.bitsGetD false).comp (hy.prod hj)
  exact ComputableInPolyTime.mapToBitsWithInput
    (f := fun (p : ℕ × List Bool) (j : ℕ) => p.2.getD j false) hrange hget

/-- Polynomial-time computability of the systematic RS–Hadamard encoder `rsHadamardEncode k y`
in `(k, y)` with `k` in unary. -/
@[fun_prop]
theorem computableInPolyTime_rsHadamardEncode :
    ComputableInPolyTime (fun p : ℕ × List Bool => rsHadamardEncode p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold rsHadamardEncode
  have hmat := computableInPolyTime_rsHadamardMatrix.comp
    (ComputableInPolyTime.fst encUnary encBits)
  have hdot : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => listDot q.2 (padBits q.1.1 q.1.2))
      (encPair (encPair encUnary encBits) encBits) encBool :=
    ComputableInPolyTime.bitsListDot
      (ComputableInPolyTime.snd (encPair encUnary encBits) encBits)
      (computableInPolyTime_padBits.comp
        (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
  have hpar := ComputableInPolyTime.mapToBitsWithInput
    (f := fun (p : ℕ × List Bool) (row : List Bool) => listDot row (padBits p.1 p.2)) hmat hdot
  exact ComputableInPolyTime.bitsAppend computableInPolyTime_padBits hpar

end CslibFrontier.Code.ReedSolomonHadamard
