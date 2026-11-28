module

public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.Polynomial.Div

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
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Field Inversion and Polynomial Arithmetic over Explicit Binary Fields

Executable bit-level routines and polynomial-time Turing machine certificates over
`Cslib.BinaryField b` (represented by `b`-bit coordinate words and multiplication table
`tab = Cslib.BinaryField.fieldTable b`, with unary field-size bound `q = 2 ^ b`):

* `bfInv`: multiplicative inversion in `BinaryField b` by exhaustive scan over `0 .. q - 1`.
* `bfPolyEval`: Horner polynomial evaluation over `BinaryField b`.
* `bfPolyDivMonic`: Euclidean polynomial quotient `Q /ₘ E` by a monic polynomial `E`.
-/

public section

namespace CslibFrontier

open Cslib Cslib.BitString Cslib.BinaryField Polynomial
open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Coordinate-word bridge for `BinaryField b` -/

/-- Element-length bound inside an `encList` encoding. -/
theorem length_enc_le_encList_of_mem {α : Type} (enc : α ↪ List Bool) {l : List α} {x : α}
    (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Characteristic-two self-cancellation in `BinaryField b`. -/
theorem bf_add_self {b : ℕ} (x : BinaryField b) : x + x = 0 := by
  have h2 : (2 : BinaryField b) = 0 := CharP.cast_eq_zero (BinaryField b) 2
  calc x + x = (2 : BinaryField b) * x := (two_mul x).symm
    _ = 0 * x := by rw [h2]
    _ = 0 := zero_mul x

/-- In characteristic two, subtraction coincides with addition. -/
theorem bf_sub_eq_add {b : ℕ} (x y : BinaryField b) : x - y = x + y := by
  apply eq_of_sub_eq_zero
  calc x - y - (x + y) = (x - x) - (y + y) := by ring
    _ = 0 - 0 := by rw [sub_self, bf_add_self]
    _ = 0 := sub_self 0

/-- Equality of `b`-bit words is equivalent to equality of their `BinaryField b` values. -/
theorem fieldOfBits_inj_of_length {b : ℕ} (hb : b ≠ 0) {u v : List Bool}
    (hu : u.length = b) (hv : v.length = b)
    (heq : fieldOfBits (BinaryField.basis hb) u = fieldOfBits (BinaryField.basis hb) v) :
    u = v := by
  apply List.ext_getElem (hu.trans hv.symm)
  intro i hi1 hi2
  have hlt : i < b := by omega
  have h1 := congrArg (fun x => BinaryField.equivBits hb x ⟨i, hlt⟩) heq
  rw [equivBits_fieldOfBits hb u ⟨i, hlt⟩, equivBits_fieldOfBits hb v ⟨i, hlt⟩,
    List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at h1
  exact h1

/-- `lowBits b k` represents `equivFin.symm ⟨k, hk⟩` in `BinaryField b`. -/
theorem equivFin_fieldOfBits_lowBits {b k : ℕ} (hb : b ≠ 0) (hk : k < 2 ^ b) :
    BinaryField.equivFin hb (fieldOfBits (BinaryField.basis hb) (lowBits b k)) = ⟨k, hk⟩ := by
  rw [lowBits_eq_ofFn, fieldOfBits_ofFn hb]
  change BitString.equivFin b ((BinaryField.equivBits hb)
    ((BinaryField.equivBits hb).symm fun i : Fin b => k.testBit i.val)) = ⟨k, hk⟩
  rw [AddEquiv.apply_symm_apply]
  have hsym : (fun i : Fin b => k.testBit i.val) = (BitString.equivFin b).symm ⟨k, hk⟩ := by
    funext i
    exact (BitString.equivFin_symm_apply ⟨k, hk⟩ i).symm
  rw [hsym, Equiv.apply_symm_apply]

/-- Every element of `BinaryField b` is represented by `lowBits b k` for a unique `k < 2 ^ b`. -/
theorem exists_lowBits_fieldOfBits_eq {b : ℕ} (hb : b ≠ 0) (x : BinaryField b) :
    ∃ k < 2 ^ b, fieldOfBits (BinaryField.basis hb) (lowBits b k) = x := by
  refine ⟨(BinaryField.equivFin hb x).val, (BinaryField.equivFin hb x).isLt, ?_⟩
  apply (BinaryField.equivFin hb).injective
  rw [equivFin_fieldOfBits_lowBits hb (BinaryField.equivFin hb x).isLt]

/-- `lowBits b 1` represents `1 : BinaryField b` when `b ≠ 0`. -/
theorem fieldOfBits_lowBits_one {b : ℕ} (hb : b ≠ 0) :
    fieldOfBits (BinaryField.basis hb) (lowBits b 1) = 1 := by
  rw [← fieldOfBits_one hb]
  apply (BinaryField.equivBits hb).injective
  funext j
  rw [equivBits_fieldOfBits hb, equivBits_fieldOfBits hb]
  rw [List.getD_eq_getElem _ _ (by rw [length_lowBits]; exact j.isLt)]
  simp only [lowBits, List.getElem_map, List.getElem_range]
  cases h0 : j.val with
  | zero => simp
  | succ m =>
    have hgt : (1 : ℕ) < 2 ^ (m + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos m)
      omega
    have ht : Nat.testBit 1 (m + 1) = false := Nat.testBit_lt_two_pow hgt
    rw [ht]
    simp

/-- `List.replicate b false` represents `0 : BinaryField b`. -/
theorem fieldOfBits_replicate_false {b : ℕ} (hb : b ≠ 0) :
    fieldOfBits (BinaryField.basis hb) (List.replicate b false) = 0 := by
  apply (BinaryField.equivBits hb).injective
  funext j
  rw [equivBits_fieldOfBits hb, map_zero, Pi.zero_apply]
  rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_replicate]
  rfl

/-- Length of `listXor b words` is always `b`. -/
theorem length_listXor (b : ℕ) (words : List (List Bool)) :
    (listXor b words).length = b := by
  simp [listXor]

/-- `listXor b [u, v]` adds coordinate words in `BinaryField b`. -/
theorem fieldOfBits_listXor_pair {b : ℕ} (hb : b ≠ 0) (u v : List Bool) :
    fieldOfBits (BinaryField.basis hb) (listXor b [u, v]) =
      fieldOfBits (BinaryField.basis hb) u + fieldOfBits (BinaryField.basis hb) v := by
  rw [fieldOfBits_listXor]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- A `b`-bit word represents a nonzero element of `BinaryField b` iff `w.any id = true`. -/
theorem any_id_eq_true_iff_fieldOfBits_ne_zero {b : ℕ} (hb : b ≠ 0) {w : List Bool}
    (hw : w.length = b) :
    w.any id = true ↔ fieldOfBits (BinaryField.basis hb) w ≠ 0 := by
  constructor
  · intro h hz
    rw [List.any_eq_true] at h
    obtain ⟨x, hx, hxt⟩ := h
    simp only [id_eq] at hxt
    subst hxt
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
    have h0 := congrArg (fun y => BinaryField.equivBits hb y ⟨i, hw ▸ hi⟩) hz
    rw [equivBits_fieldOfBits hb, map_zero, Pi.zero_apply,
      List.getD_eq_getElem _ _ hi, hget] at h0
    simp at h0
  · intro hne
    by_contra hfalse
    have hall : ∀ x ∈ w, x = false := by
      intro x hx
      cases x with
      | false => rfl
      | true => exact (hfalse (List.any_eq_true.mpr ⟨true, hx, rfl⟩)).elim
    apply hne
    apply (BinaryField.equivBits hb).injective
    funext j
    rw [equivBits_fieldOfBits hb, map_zero, Pi.zero_apply,
      List.getD_eq_getElem _ _ (hw ▸ j.isLt)]
    exact hall _ (List.getElem_mem _)

/-! ### 2. Field inversion by bounded scan (`bfInv`) -/

/-- Step function for `bfInv`. -/
@[expose] def bfInvStep (p : (ℕ × ℕ) × (List (List (List Bool)) × List Bool))
    (acc : List Bool) (k : ℕ) : List Bool :=
  let cand := lowBits p.1.1 k
  if fieldMul p.2.1 p.2.2 cand == lowBits p.1.1 1 then cand else acc

/-- Multiplicative inverse of `u` in `BinaryField b` by scanning `0 .. q - 1` (use `q = 2 ^ b`).
Returns `List.replicate b false` if no inverse is found (e.g. `u = 0`). -/
@[expose] def bfInv (b q : ℕ) (tab : List (List (List Bool))) (u : List Bool) : List Bool :=
  (List.range q).foldl (bfInvStep ((b, q), (tab, u))) (List.replicate b false)

theorem length_bfInv (b q : ℕ) (tab : List (List (List Bool))) (u : List Bool) :
    (bfInv b q tab u).length = b := by
  unfold bfInv
  suffices ∀ (l : List ℕ) (acc : List Bool), acc.length = b →
      (l.foldl (bfInvStep ((b, q), (tab, u))) acc).length = b from
    this (List.range q) (List.replicate b false) (List.length_replicate ..)
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons k ks ih =>
    intro acc hacc
    simp only [List.foldl_cons, bfInvStep]
    apply ih
    split_ifs
    · exact length_lowBits b k
    · exact hacc

theorem fieldOfBits_bfInv {b : ℕ} (hb : b ≠ 0) {u : List Bool}
    (hu : fieldOfBits (BinaryField.basis hb) u ≠ 0) :
    fieldOfBits (BinaryField.basis hb) (bfInv b (2 ^ b) (fieldTable b) u) =
      (fieldOfBits (BinaryField.basis hb) u)⁻¹ := by
  set tab := fieldTable b
  have htab : IsMulTable (BinaryField.basis hb) tab := isMulTable_fieldTable hb
  set x : BinaryField b := fieldOfBits (BinaryField.basis hb) u
  obtain ⟨k0, hk0, hval_k0⟩ := exists_lowBits_fieldOfBits_eq hb x⁻¹
  have hmatch_k0 : (fieldMul tab u (lowBits b k0) == lowBits b 1) = true := by
    rw [beq_iff_eq]
    apply fieldOfBits_inj_of_length hb
    · rw [length_fieldMul, htab.1]
    · exact length_lowBits b 1
    · rw [fieldOfBits_fieldMul htab, hval_k0, mul_inv_cancel₀ hu, fieldOfBits_lowBits_one hb]
  have hstep_pres : ∀ (l : List ℕ) (acc : List Bool),
      (fieldOfBits (BinaryField.basis hb) acc = x⁻¹ ∨ k0 ∈ l) →
      fieldOfBits (BinaryField.basis hb)
        (l.foldl (bfInvStep ((b, 2 ^ b), (tab, u))) acc) = x⁻¹ := by
    intro l
    induction l with
    | nil =>
      intro acc h
      rcases h with hacc | hmem
      · exact hacc
      · simp at hmem
    | cons k ks ih =>
      intro acc h
      simp only [List.foldl_cons, bfInvStep]
      apply ih
      by_cases htest : (fieldMul tab u (lowBits b k) == lowBits b 1) = true
      · left
        simp only [htest, ↓reduceIte]
        have hmul := congrArg (fieldOfBits (BinaryField.basis hb)) (beq_iff_eq.mp htest)
        rw [fieldOfBits_fieldMul htab, fieldOfBits_lowBits_one hb] at hmul
        exact eq_inv_of_mul_eq_one_right hmul
      · simp only [htest, Bool.false_eq_true, ↓reduceIte]
        rcases h with hacc | hmem
        · exact Or.inl hacc
        · rcases List.mem_cons.mp hmem with rfl | hks
          · exact (htest hmatch_k0).elim
          · exact Or.inr hks
  exact hstep_pres (List.range (2 ^ b)) (List.replicate b false)
    (Or.inr (List.mem_range.mpr hk0))

private theorem computableInPolyTime_bfInvStep :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) × List Bool) × ℕ =>
        bfInvStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary encUnary) (encPair encTable encBits)) encBits)
        encUnary)
      encBits := by
  let E := encPair (encPair (encPair (encPair encUnary encUnary) (encPair encTable encBits))
    encBits) encUnary
  have hb : ComputableInPolyTime (fun q => q.1.1.1.1) E encUnary :=
    (fst encUnary encUnary).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have htab : ComputableInPolyTime (fun q => q.1.1.2.1) E encTable :=
    (fst encTable encBits).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hu : ComputableInPolyTime (fun q => q.1.1.2.2) E encBits :=
    (snd encTable encBits).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hacc : ComputableInPolyTime (fun q => q.1.2) E encBits :=
    (snd _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun q => q.2) E encUnary := snd _ _
  have hcand : ComputableInPolyTime (fun q => lowBits q.1.1.1.1 q.2) E encBits :=
    bitsLow hb (unary_to_binary.comp hk)
  have hone : ComputableInPolyTime (fun q => lowBits q.1.1.1.1 1) E encBits :=
    bitsLow hb (const 1)
  have hmul := computableInPolyTime_fieldMul' htab hu hcand
  exact ComputableInPolyTime.ite (beq hmul hone) hcand hacc

theorem computableInPolyTime_bfInv :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List (List (List Bool)) × List Bool) =>
        bfInv p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encTable encBits)) encBits := by
  let E := encPair (encPair encUnary encUnary) (encPair encTable encBits)
  have hlist : ComputableInPolyTime (fun p => List.range p.1.2) E (encList encUnary) :=
    range.comp ((snd encUnary encUnary).comp (fst _ _))
  have hinit : ComputableInPolyTime (fun p => List.replicate p.1.1 false) E encBits :=
    (bitsReplicate false).comp ((fst encUnary encUnary).comp (fst _ _))
  have hfold := (foldlWith_spec (encIn := E) (encP := E) (encA := encUnary)
    (encL := encList encUnary) (encB := encBits)
    (par := id) (list := fun p => List.range p.1.2)
    (init := fun p => List.replicate p.1.1 false)
    (step := bfInvStep)
    id' hlist hinit computableInPolyTime_bfInvStep
    (fun p _ acc => acc.length = p.1.1)
    (fun p => List.length_replicate ..)
    (fun p _ acc k _ hacc => by
      dsimp only [bfInvStep]
      split_ifs
      · exact length_lowBits p.1.1 k
      · exact hacc)
    (size := fun p => p.1.1)
    (.of_forall_le 1 1 fun p => by
      simp only [E, length_encPair, encUnary_apply, List.length_replicate, pow_one]; omega)
    (fun p _ acc _ hacc => by simp only [encBits_apply]; omega)).1
  exact hfold.of_enc_eq fun _ => rfl

/-! ### 3. Polynomial evaluation and division by a monic polynomial -/

/-- Step function for Horner polynomial evaluation `bfPolyEval`. -/
@[expose] def bfPolyEvalStep (par : (ℕ × List (List (List Bool))) × List Bool)
    (acc c : List Bool) : List Bool :=
  listXor par.1.1 [c, fieldMul par.1.2 acc par.2]

/-- Horner evaluation of a polynomial with coefficients `coeffs` (constant term first) at `u`. -/
@[expose] def bfPolyEval (b : ℕ) (tab : List (List (List Bool)))
    (coeffs : List (List Bool)) (u : List Bool) : List Bool :=
  coeffs.reverse.foldl (bfPolyEvalStep ((b, tab), u)) (List.replicate b false)

theorem length_bfPolyEval (b : ℕ) (tab : List (List (List Bool)))
    (coeffs : List (List Bool)) (u : List Bool) :
    (bfPolyEval b tab coeffs u).length = b := by
  unfold bfPolyEval
  suffices ∀ (l : List (List Bool)) (acc : List Bool), acc.length = b →
      (l.foldl (bfPolyEvalStep ((b, tab), u)) acc).length = b from
    this coeffs.reverse (List.replicate b false) (List.length_replicate ..)
  intro l
  induction l with
  | nil => intro acc hacc; exact hacc
  | cons c cs ih =>
    intro acc _
    simp only [List.foldl_cons, bfPolyEvalStep]
    exact ih _ (length_listXor b _)

/-- Polynomial in `(BinaryField b)[X]` whose coefficients (constant term first) are `coeffs`. -/
noncomputable def bfPolyOfWords {b : ℕ} (hb : b ≠ 0) : List (List Bool) → (BinaryField b)[X]
  | [] => 0
  | c :: cs => C (fieldOfBits (BinaryField.basis hb) c) + X * bfPolyOfWords hb cs

theorem coeff_bfPolyOfWords {b : ℕ} (hb : b ≠ 0) (coeffs : List (List Bool)) (i : ℕ) :
    (bfPolyOfWords hb coeffs).coeff i =
      if h : i < coeffs.length then fieldOfBits (BinaryField.basis hb) coeffs[i] else 0 := by
  induction coeffs generalizing i with
  | nil => simp [bfPolyOfWords]
  | cons c cs ih =>
    cases i with
    | zero =>
      simp only [bfPolyOfWords, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero,
        List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    | succ i =>
      simp only [bfPolyOfWords, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]

theorem degree_bfPolyOfWords_lt {b : ℕ} (hb : b ≠ 0) (coeffs : List (List Bool)) :
    (bfPolyOfWords hb coeffs).degree < coeffs.length := by
  induction coeffs with
  | nil => simp [bfPolyOfWords]
  | cons c cs ih =>
    simp only [bfPolyOfWords, List.length_cons]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _)
    · rcases eq_or_ne (bfPolyOfWords hb cs) 0 with h0 | hne
      · rw [h0, mul_zero, degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [degree_mul, degree_X, degree_eq_natDegree hne, add_comm 1]
        rw [degree_eq_natDegree hne] at ih
        exact_mod_cast Nat.succ_lt_succ (WithBot.coe_lt_coe.mp ih)

theorem fieldOfBits_bfPolyEval {b : ℕ} (hb : b ≠ 0)
    (coeffs : List (List Bool)) (u : List Bool) :
    fieldOfBits (BinaryField.basis hb) (bfPolyEval b (fieldTable b) coeffs u) =
      (bfPolyOfWords hb coeffs).eval (fieldOfBits (BinaryField.basis hb) u) := by
  have htab : IsMulTable (BinaryField.basis hb) (fieldTable b) := isMulTable_fieldTable hb
  unfold bfPolyEval
  induction coeffs with
  | nil => simp [bfPolyOfWords, fieldOfBits_replicate_false hb]
  | cons c cs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [bfPolyEvalStep]
    rw [fieldOfBits_listXor_pair hb, fieldOfBits_fieldMul htab, ih]
    simp only [bfPolyOfWords, eval_add, eval_C, eval_mul, eval_X, mul_comm]

private theorem computableInPolyTime_bfPolyEvalStep :
    ComputableInPolyTime
      (fun q : (((ℕ × List (List (List Bool))) × List Bool) × List Bool) × List Bool =>
        bfPolyEvalStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair (encPair encUnary encTable) encBits) encBits) encBits)
      encBits := by
  let E := encPair (encPair (encPair (encPair encUnary encTable) encBits) encBits) encBits
  have hb : ComputableInPolyTime (fun q => q.1.1.1.1) E encUnary :=
    (fst encUnary encTable).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have htab : ComputableInPolyTime (fun q => q.1.1.1.2) E encTable :=
    (snd encUnary encTable).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have hu : ComputableInPolyTime (fun q => q.1.1.2) E encBits :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hacc : ComputableInPolyTime (fun q => q.1.2) E encBits := (snd _ _).comp (fst _ _)
  have hc : ComputableInPolyTime (fun q => q.2) E encBits := snd _ _
  have hmul := computableInPolyTime_fieldMul' htab hacc hu
  have h1 := (ComputableInPolyTime.cons encBits).comp (hmul.prod (const []))
  have hlist := (ComputableInPolyTime.cons encBits).comp (hc.prod h1)
  exact bitsXorWithInput hb hlist

theorem computableInPolyTime_bfPolyEval :
    ComputableInPolyTime
      (fun p : (ℕ × List (List (List Bool))) × (List (List Bool) × List Bool) =>
        bfPolyEval p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encTable) (encPair (encList encBits) encBits)) encBits := by
  let E := encPair (encPair encUnary encTable) (encPair (encList encBits) encBits)
  let EP := encPair (encPair encUnary encTable) encBits
  have hpar : ComputableInPolyTime (fun p => (p.1, p.2.2)) E EP :=
    (fst _ _).prod ((snd _ _).comp (snd _ _))
  have hlist : ComputableInPolyTime (fun p => p.2.1.reverse) E (encList encBits) :=
    (listReverse encBits).comp ((fst _ _).comp (snd _ _))
  have hinit : ComputableInPolyTime (fun p => List.replicate p.1.1 false) E encBits :=
    (bitsReplicate false).comp ((fst encUnary encTable).comp (fst _ _))
  have hfold := (foldlWith_spec (encIn := E) (encP := EP) (encA := encBits)
    (encL := encList encBits) (encB := encBits)
    (par := fun p => (p.1, p.2.2)) (list := fun p => p.2.1.reverse)
    (init := fun p => List.replicate p.1.1 false)
    (step := bfPolyEvalStep)
    hpar hlist hinit computableInPolyTime_bfPolyEvalStep
    (fun p _ acc => acc.length = p.1.1)
    (fun p => List.length_replicate ..)
    (fun p _ _ _ _ _ => length_listXor p.1.1 _)
    (size := fun p => p.1.1)
    (.of_forall_le 1 1 fun p => by
      simp only [E, length_encPair, encUnary_apply, List.length_replicate, pow_one]; omega)
    (fun p _ acc _ hacc => by simp only [encBits_apply]; omega)).1
  exact hfold.of_enc_eq fun _ => rfl

/-- One step of monic polynomial long division at quotient index `j` (descending from `K - 1` to
`0`). -/
@[expose] def bfPolyDivStep (b e : ℕ) (tab : List (List (List Bool)))
    (eCoeffs : List (List Bool)) (st : List (List Bool) × List (List Bool)) (j : ℕ) :
    List (List Bool) × List (List Bool) :=
  let pj := st.2.getD (e + j) (List.replicate b false)
  let rem' := (List.range st.2.length).map fun idx =>
    if idx == e + j then List.replicate b false
    else if j ≤ idx && idx < e + j then
      listXor b [st.2.getD idx (List.replicate b false),
        fieldMul tab pj (eCoeffs.getD (idx - j) (List.replicate b false))]
    else st.2.getD idx (List.replicate b false)
  (pj :: st.1, rem')

/-- Monic polynomial division `Q /ₘ E` where `qCoeffs` has length `e + K` and `eCoeffs` has length
`e` (representing the monic polynomial `X ^ e + bfPolyOfWords eCoeffs`). Returns the `K` quotient
coefficients in increasing-degree order. -/
@[expose] def bfPolyDivMonic (b e K : ℕ) (tab : List (List (List Bool)))
    (qCoeffs eCoeffs : List (List Bool)) : List (List Bool) :=
  ((List.range K).reverse.foldl (bfPolyDivStep b e tab eCoeffs) ([], qCoeffs)).1

theorem length_bfPolyDivMonic (b e K : ℕ) (tab : List (List (List Bool)))
    (qCoeffs eCoeffs : List (List Bool)) :
    (bfPolyDivMonic b e K tab qCoeffs eCoeffs).length = K := by
  unfold bfPolyDivMonic
  suffices ∀ (l : List ℕ) (st : List (List Bool) × List (List Bool)),
      ((l.foldl (bfPolyDivStep b e tab eCoeffs) st).1).length = st.1.length + l.length by
    simpa [List.length_reverse, List.length_range] using this (List.range K).reverse ([], qCoeffs)
  intro l
  induction l with
  | nil => intro st; simp
  | cons j js ih =>
    intro st
    simp only [List.foldl_cons, ih, bfPolyDivStep, List.length_cons]
    omega

/-- Helper: `bfPolyOfWords` of `eCoeffs` plus `X ^ e`. -/
@[expose] noncomputable def monicOfLow {b : ℕ} (hb : b ≠ 0) (e : ℕ) (eCoeffs : List (List Bool)) :
    (BinaryField b)[X] :=
  X ^ e + bfPolyOfWords hb eCoeffs

theorem monic_monicOfLow {b : ℕ} (hb : b ≠ 0) {e : ℕ} {eCoeffs : List (List Bool)}
    (he : eCoeffs.length = e) :
    (monicOfLow hb e eCoeffs).Monic := by
  have hdeg : (bfPolyOfWords hb eCoeffs).degree < (X ^ e : (BinaryField b)[X]).degree := by
    rw [degree_X_pow]
    exact he ▸ degree_bfPolyOfWords_lt hb eCoeffs
  exact (monic_X_pow e).add_of_left hdeg

theorem natDegree_monicOfLow {b : ℕ} (hb : b ≠ 0) {e : ℕ} {eCoeffs : List (List Bool)}
    (he : eCoeffs.length = e) :
    (monicOfLow hb e eCoeffs).natDegree = e := by
  have hdeg : (bfPolyOfWords hb eCoeffs).degree < (X ^ e : (BinaryField b)[X]).degree := by
    rw [degree_X_pow]
    exact he ▸ degree_bfPolyOfWords_lt hb eCoeffs
  rw [monicOfLow, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]

/-- Correctness of `bfPolyDivMonic`: returns the exact coefficient list of `Q /ₘ E`. -/
theorem bfPolyOfWords_bfPolyDivMonic {b e K : ℕ} (hb : b ≠ 0)
    {qCoeffs eCoeffs : List (List Bool)}
    (hqLen : qCoeffs.length = e + K) (heLen : eCoeffs.length = e) :
    bfPolyOfWords hb (bfPolyDivMonic b e K (fieldTable b) qCoeffs eCoeffs) =
      bfPolyOfWords hb qCoeffs /ₘ monicOfLow hb e eCoeffs := by
  set tab := fieldTable b
  have htab : IsMulTable (BinaryField.basis hb) tab := isMulTable_fieldTable hb
  set E : (BinaryField b)[X] := monicOfLow hb e eCoeffs
  set Q : (BinaryField b)[X] := bfPolyOfWords hb qCoeffs
  have hEmonic : E.Monic := monic_monicOfLow hb heLen
  have hEdeg : E.natDegree = e := natDegree_monicOfLow hb heLen
  let L := (List.range K).reverse
  have hinv : ∀ m ≤ K,
      let st := (L.take m).foldl (bfPolyDivStep b e tab eCoeffs) ([], qCoeffs)
      st.2.length = e + K ∧ st.1.length = m ∧
      Q = X ^ (K - m) * bfPolyOfWords hb st.1 * E + bfPolyOfWords hb st.2 ∧
      ∀ idx, e + (K - m) ≤ idx → (bfPolyOfWords hb st.2).coeff idx = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil, Nat.sub_zero, bfPolyOfWords, mul_zero, zero_mul,
        zero_add, List.length_nil, hqLen, true_and]
      refine ⟨rfl, fun idx hidx => ?_⟩
      rw [coeff_bfPolyOfWords, dite_eq_right (by omega)]
    | succ m ih =>
      intro hm
      obtain ⟨hremLen, hq1Len, hQeq, hremZero⟩ := ih (by omega)
      have hLm : m < L.length := by simp only [L, List.length_reverse, List.length_range]; omega
      have hLget : L[m]'hLm = K - 1 - m := by
        simp only [L, List.getElem_reverse, List.length_range, List.getElem_range]
      have htake : L.take (m + 1) = L.take m ++ [K - 1 - m] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hLm, Option.toList_some, hLget]
      set st := (L.take m).foldl (bfPolyDivStep b e tab eCoeffs) ([], qCoeffs)
      set j := K - 1 - m
      have hj_eq : K - m = j + 1 := by omega
      have hj_sub : K - (m + 1) = j := by omega
      change let st' := ((L.take (m + 1)).foldl (bfPolyDivStep b e tab eCoeffs) ([], qCoeffs)); _
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [bfPolyDivStep]
      set pj := st.2.getD (e + j) (List.replicate b false)
      set rem' := (List.range st.2.length).map fun idx =>
        if idx == e + j then List.replicate b false
        else if j ≤ idx && idx < e + j then
          listXor b [st.2.getD idx (List.replicate b false),
            fieldMul tab pj (eCoeffs.getD (idx - j) (List.replicate b false))]
        else st.2.getD idx (List.replicate b false)
      have hrem'Len : rem'.length = e + K := by
        simp only [rem', List.length_map, List.length_range, hremLen]
      have hrem'_rel : bfPolyOfWords hb rem' =
          bfPolyOfWords hb st.2 +
            C (fieldOfBits (BinaryField.basis hb) pj) * X ^ j * E := by
        ext idx
        rw [coeff_add, coeff_bfPolyOfWords, coeff_bfPolyOfWords]
        have hEcoeff : (C (fieldOfBits (BinaryField.basis hb) pj) * X ^ j * E).coeff idx =
            if idx = e + j then fieldOfBits (BinaryField.basis hb) pj
            else if j ≤ idx ∧ idx < e + j then
              fieldOfBits (BinaryField.basis hb) pj *
                fieldOfBits (BinaryField.basis hb) (eCoeffs.getD (idx - j) (List.replicate b false))
            else 0 := by
          rw [mul_assoc, coeff_C_mul,
            show X ^ j * E = X ^ (e + j) + X ^ j * bfPolyOfWords hb eCoeffs
              by simp only [E, monicOfLow, mul_add, ← pow_add, add_comm j e]]
          rw [coeff_add, coeff_X_pow, coeff_X_pow_mul']
          by_cases h1 : idx = e + j
          · subst h1
            have hlt : ¬ e + j - j < eCoeffs.length := by omega
            rw [ite_eq_left rfl, ite_eq_left (by omega), coeff_bfPolyOfWords, dite_eq_right hlt,
              add_zero, mul_one, ite_eq_left rfl]
          · rw [ite_eq_right h1, zero_add, ite_eq_right h1]
            by_cases h2 : j ≤ idx ∧ idx < e + j
            · rw [ite_eq_left h2.1, ite_eq_left h2, coeff_bfPolyOfWords,
                dite_eq_left (by omega : idx - j < eCoeffs.length),
                List.getD_eq_getElem _ _ (by omega : idx - j < eCoeffs.length)]
            · rw [ite_eq_right h2]
              by_cases hle : j ≤ idx
              · rw [ite_eq_left hle, coeff_bfPolyOfWords, dite_eq_right (by omega), mul_zero]
              · rw [ite_eq_right hle, mul_zero]
        rw [hEcoeff]
        by_cases hlt : idx < e + K
        · rw [dite_eq_left (hrem'Len ▸ hlt), dite_eq_left (hremLen ▸ hlt)]
          have hget : rem'[idx]'(hrem'Len ▸ hlt) =
              if idx == e + j then List.replicate b false
              else if j ≤ idx && idx < e + j then
                listXor b [st.2.getD idx (List.replicate b false),
                  fieldMul tab pj (eCoeffs.getD (idx - j) (List.replicate b false))]
              else st.2.getD idx (List.replicate b false) := by
            simp only [rem', List.getElem_map, List.getElem_range]
          rw [hget]
          by_cases h1 : idx = e + j
          · subst h1
            simp only [beq_self_eq_true, ↓reduceIte, fieldOfBits_replicate_false hb]
            have hpj : fieldOfBits (BinaryField.basis hb) pj =
                fieldOfBits (BinaryField.basis hb) (st.2[e + j]'(hremLen ▸ hlt)) := by
              simp only [pj, List.getD_eq_getElem _ _ (hremLen ▸ hlt)]
            rw [hpj, bf_add_self]
          · have hb1 : (idx == e + j) = false := beq_false_of_ne h1
            rw [hb1, ite_eq_right Bool.false_ne_true, ite_eq_right h1]
            by_cases h2 : j ≤ idx ∧ idx < e + j
            · have hb2 : (decide (j ≤ idx) && decide (idx < e + j)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h2
              rw [hb2, ite_eq_left rfl, ite_eq_left h2, fieldOfBits_listXor_pair hb,
                fieldOfBits_fieldMul htab, List.getD_eq_getElem _ _ (hremLen ▸ hlt)]
            · have hb2 : (decide (j ≤ idx) && decide (idx < e + j)) = false := by
                rw [Bool.and_eq_false_iff]; by_cases ha : j ≤ idx
                · right; exact decide_eq_false (fun hc => h2 ⟨ha, hc⟩)
                · left; exact decide_eq_false ha
              rw [hb2, ite_eq_right Bool.false_ne_true, ite_eq_right h2, add_zero,
                List.getD_eq_getElem _ _ (hremLen ▸ hlt)]
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), add_zero]
      refine ⟨hrem'Len, by rw [List.length_cons, hq1Len], ?_, ?_⟩
      · rw [hj_sub, hrem'_rel, hQeq, hj_eq]
        have hself : C (fieldOfBits (BinaryField.basis hb) pj) * X ^ j * E +
            C (fieldOfBits (BinaryField.basis hb) pj) * X ^ j * E = 0 := by
          ext idx
          rw [coeff_add, coeff_zero, bf_add_self]
        calc X ^ (j + 1) * bfPolyOfWords hb st.1 * E + bfPolyOfWords hb st.2
            = X ^ (j + 1) * bfPolyOfWords hb st.1 * E + bfPolyOfWords hb st.2 + 0 :=
                (add_zero _).symm
          _ = X ^ (j + 1) * bfPolyOfWords hb st.1 * E + bfPolyOfWords hb st.2 +
                (C (fieldOfBits (BinaryField.basis hb) pj) * X ^ j * E +
                  C (fieldOfBits (BinaryField.basis hb) pj) * X ^ j * E) := by rw [hself]
          _ = X ^ j * (C (fieldOfBits (BinaryField.basis hb) pj) +
                X * bfPolyOfWords hb st.1) * E +
                (bfPolyOfWords hb st.2 +
                  C (fieldOfBits (BinaryField.basis hb) pj) * X ^ j * E) := by
                rw [pow_succ]; ring
          _ = X ^ j * bfPolyOfWords hb (pj :: st.1) * E +
                (bfPolyOfWords hb st.2 +
                  C (fieldOfBits (BinaryField.basis hb) pj) * X ^ j * E) := rfl
      · intro idx hidx
        rw [coeff_bfPolyOfWords]
        by_cases hlt : idx < e + K
        · rw [dite_eq_left (hrem'Len ▸ hlt)]
          have hget : rem'[idx]'(hrem'Len ▸ hlt) =
              if idx == e + j then List.replicate b false
              else if j ≤ idx && idx < e + j then
                listXor b [st.2.getD idx (List.replicate b false),
                  fieldMul tab pj (eCoeffs.getD (idx - j) (List.replicate b false))]
              else st.2.getD idx (List.replicate b false) := by
            simp only [rem', List.getElem_map, List.getElem_range]
          rw [hget]
          by_cases h1 : idx = e + j
          · simp only [h1, beq_self_eq_true, ↓reduceIte, fieldOfBits_replicate_false hb]
          · have hb1 : (idx == e + j) = false := beq_false_of_ne h1
            have hb2 : (decide (j ≤ idx) && decide (idx < e + j)) = false := by
              rw [Bool.and_eq_false_iff]; right; exact decide_eq_false (by omega)
            rw [hb1, ite_eq_right Bool.false_ne_true, hb2, ite_eq_right Bool.false_ne_true,
              List.getD_eq_getElem _ _ (hremLen ▸ hlt)]
            have hz := hremZero idx (by omega)
            rw [coeff_bfPolyOfWords, dite_eq_left (hremLen ▸ hlt)] at hz
            exact hz
        · rw [dite_eq_right (by omega)]
  obtain ⟨-, -, hQeq, hremZero⟩ := hinv K le_rfl
  have htakeK : L.take K = L := List.take_of_length_le (by simp [L])
  rw [htakeK] at hQeq hremZero
  rw [Nat.sub_self, pow_zero, one_mul] at hQeq
  set st := L.foldl (bfPolyDivStep b e tab eCoeffs) ([], qCoeffs)
  have hRdeg : (bfPolyOfWords hb st.2).degree < E.degree := by
    rw [Polynomial.degree_eq_natDegree hEmonic.ne_zero, hEdeg]
    refine (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm => ?_
    exact hremZero m (by omega)
  have hdiv : Q /ₘ E = bfPolyOfWords hb st.1 + bfPolyOfWords hb st.2 /ₘ E := by
    rw [hQeq, Polynomial.add_divByMonic, mul_comm _ E,
      Polynomial.mul_divByMonic_cancel_left _ hEmonic]
  rw [hdiv, (Polynomial.divByMonic_eq_zero_iff hEmonic).mpr hRdeg, add_zero]
  rfl

private abbrev DivPar := ((ℕ × ℕ) × ℕ) × (List (List (List Bool)) × List (List Bool))
private abbrev DivSt := List (List Bool) × List (List Bool)

private def encDivPar : DivPar ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encTable (encList encBits))

private def encDivSt : DivSt ↪ List Bool :=
  encPair (encList encBits) (encList encBits)

private def bfPolyDivStepPar (par : DivPar) (st : DivSt) (j : ℕ) : DivSt :=
  bfPolyDivStep par.1.1.1 par.1.1.2 par.2.1 par.2.2 st j

private theorem computableInPolyTime_bfPolyDivStepPar :
    ComputableInPolyTime (fun q : (DivPar × DivSt) × ℕ => bfPolyDivStepPar q.1.1 q.1.2 q.2)
      (encPair (encPair encDivPar encDivSt) encUnary) encDivSt := by
  let E := encPair (encPair encDivPar encDivSt) encUnary
  have hb : ComputableInPolyTime (fun q : (DivPar × DivSt) × ℕ => q.1.1.1.1.1) E encUnary :=
    (fst encUnary encUnary).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have he : ComputableInPolyTime (fun q : (DivPar × DivSt) × ℕ => q.1.1.1.1.2) E encUnary :=
    (snd encUnary encUnary).comp ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
  have htab : ComputableInPolyTime (fun q : (DivPar × DivSt) × ℕ => q.1.1.2.1) E encTable :=
    (fst encTable (encList encBits)).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have heC : ComputableInPolyTime (fun q : (DivPar × DivSt) × ℕ => q.1.1.2.2) E (encList encBits) :=
    (snd encTable (encList encBits)).comp ((snd _ _).comp ((fst _ _).comp (fst _ _)))
  have hq1 : ComputableInPolyTime (fun q : (DivPar × DivSt) × ℕ => q.1.2.1) E (encList encBits) :=
    (fst (encList encBits) (encList encBits)).comp ((snd _ _).comp (fst _ _))
  have hrem : ComputableInPolyTime (fun q : (DivPar × DivSt) × ℕ => q.1.2.2) E (encList encBits) :=
    (snd (encList encBits) (encList encBits)).comp ((snd _ _).comp (fst _ _))
  have hj : ComputableInPolyTime (fun q : (DivPar × DivSt) × ℕ => q.2) E encUnary := snd _ _
  have hej : ComputableInPolyTime (fun q : (DivPar × DivSt) × ℕ => q.1.1.1.1.2 + q.2) E encUnary :=
    unary_add.comp (he.prod hj)
  have hzero : ComputableInPolyTime
      (fun q : (DivPar × DivSt) × ℕ => List.replicate q.1.1.1.1.1 false) E encBits :=
    (bitsReplicate false).comp hb
  have hpj : ComputableInPolyTime
      (fun q : (DivPar × DivSt) × ℕ =>
        q.1.2.2.getD (q.1.1.1.1.2 + q.2) (List.replicate q.1.1.1.1.1 false)) E encBits := by
    have hget := listGetDWithInput hrem hej []
    have hcond := unary_lt' hej ((length_list encBits).comp hrem)
    refine (ComputableInPolyTime.ite hcond hget hzero).of_enc_eq fun q => congrArg encBits ?_
    simp only [Function.comp_apply]
    by_cases hlt : q.1.1.1.1.2 + q.2 < q.1.2.2.length
    · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact List.getD_eq_default _ _ (by omega)
  have hrem' : ComputableInPolyTime
      (fun q : (DivPar × DivSt) × ℕ =>
        (List.range q.1.2.2.length).map fun idx =>
          let pj := q.1.2.2.getD (q.1.1.1.1.2 + q.2) (List.replicate q.1.1.1.1.1 false)
          if idx == q.1.1.1.1.2 + q.2 then List.replicate q.1.1.1.1.1 false
          else if q.2 ≤ idx && idx < q.1.1.1.1.2 + q.2 then
            listXor q.1.1.1.1.1
              [q.1.2.2.getD idx (List.replicate q.1.1.1.1.1 false),
                fieldMul q.1.1.2.1 pj
                  (q.1.1.2.2.getD (idx - q.2) (List.replicate q.1.1.1.1.1 false))]
          else q.1.2.2.getD idx (List.replicate q.1.1.1.1.1 false)) E (encList encBits) := by
    refine mapWithInput (encA := encUnary) (encB := encBits)
      (range.comp ((length_list encBits).comp hrem)) ?_
    let E2 := encPair E encUnary
    have hidx : ComputableInPolyTime (fun r : ((DivPar × DivSt) × ℕ) × ℕ => r.2) E2 encUnary :=
      snd E encUnary
    have hrem2 := hrem.comp (fst E encUnary)
    have heC2 := heC.comp (fst E encUnary)
    have hzero2 := hzero.comp (fst E encUnary)
    have hj2 := hj.comp (fst E encUnary)
    have hej2 := hej.comp (fst E encUnary)
    have hgetIdx : ComputableInPolyTime
        (fun r : ((DivPar × DivSt) × ℕ) × ℕ =>
          r.1.1.2.2.getD r.2 (List.replicate r.1.1.1.1.1.1 false)) E2 encBits := by
      have hget := listGetDWithInput hrem2 hidx []
      have hcond := unary_lt' hidx ((length_list encBits).comp hrem2)
      refine (ComputableInPolyTime.ite hcond hget hzero2).of_enc_eq fun r => congrArg encBits ?_
      simp only [Function.comp_apply]
      by_cases hlt : r.2 < r.1.1.2.2.length
      · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_default _ _ (by omega)
    have hsub := unary_sub.comp (hidx.prod hj2)
    have hgetE : ComputableInPolyTime
        (fun r : ((DivPar × DivSt) × ℕ) × ℕ =>
          r.1.1.1.2.2.getD (r.2 - r.1.2) (List.replicate r.1.1.1.1.1.1 false)) E2 encBits := by
      have hget := listGetDWithInput heC2 hsub []
      have hcond := unary_lt' hsub ((length_list encBits).comp heC2)
      refine (ComputableInPolyTime.ite hcond hget hzero2).of_enc_eq fun r => congrArg encBits ?_
      simp only [Function.comp_apply]
      by_cases hlt : r.2 - r.1.2 < r.1.1.1.2.2.length
      · simp only [hlt, decide_true, ↓reduceIte, List.getD_eq_getElem _ _ hlt]
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.getD_eq_default _ _ (by omega)
    have hmul := computableInPolyTime_fieldMul' (htab.comp (fst E encUnary))
      (hpj.comp (fst E encUnary)) hgetE
    have h1 := (ComputableInPolyTime.cons encBits).comp (hmul.prod (const []))
    have hpairL := (ComputableInPolyTime.cons encBits).comp (hgetIdx.prod h1)
    have hxor := bitsXorWithInput (hb.comp (fst E encUnary)) hpairL
    exact ComputableInPolyTime.ite (beq hidx hej2) hzero2
      (ComputableInPolyTime.ite (bool_and' (unary_le' hj2 hidx) (unary_lt' hidx hej2))
        hxor hgetIdx)
  exact ((ComputableInPolyTime.cons encBits).comp (hpj.prod hq1)).prod hrem'

theorem computableInPolyTime_bfPolyDivMonic :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × (List (List (List Bool)) × List (List Bool) × List (List Bool)) =>
        bfPolyDivMonic p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair encTable (encPair (encList encBits) (encList encBits))))
      (encList encBits) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encPair encTable (encPair (encList encBits) (encList encBits)))
  have hpar : ComputableInPolyTime (fun p => (p.1, (p.2.1, p.2.2.2))) encIn encDivPar :=
    (fst _ _).prod (((fst _ _).comp (snd _ _)).prod ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have hlist : ComputableInPolyTime
      (fun p => (List.range p.1.2).reverse) encIn (encList encUnary) :=
    (listReverse encUnary).comp (range.comp ((snd _ _).comp (fst _ _)))
  have hinit : ComputableInPolyTime (fun p => ([], p.2.2.1)) encIn encDivSt :=
    (const []).prod ((fst _ _).comp ((snd _ _).comp (snd _ _)))
  have hfold := (foldlWith_spec (encIn := encIn) (encP := encDivPar) (encA := encUnary)
    (encL := encList encUnary) (encB := encDivSt)
    (par := fun p => (p.1, (p.2.1, p.2.2.2)))
    (list := fun p => (List.range p.1.2).reverse)
    (init := fun p => ([], p.2.2.1))
    (step := bfPolyDivStepPar)
    hpar hlist hinit computableInPolyTime_bfPolyDivStepPar
    (fun p consumed st =>
      st.1.length = consumed.length ∧
      st.2.length = p.2.2.1.length ∧
      (∀ w ∈ st.1, w.length ≤ max p.1.1.1 (encList encBits p.2.2.1).length) ∧
      (∀ w ∈ st.2, w.length ≤ max p.1.1.1 (encList encBits p.2.2.1).length))
    (fun p => ⟨rfl, rfl, fun _ h => by simp at h, fun w hw => by
      have h1 : w.length ≤ (encList encBits p.2.2.1).length := by
        simpa only [encBits_apply] using length_enc_le_encList_of_mem encBits hw
      exact h1.trans (le_max_right _ _)⟩)
    (fun p consumed st j _ hinv => by
      obtain ⟨h1, h2, h3, h4⟩ := hinv
      refine ⟨by simp [bfPolyDivStepPar, bfPolyDivStep, h1],
        by simp [bfPolyDivStepPar, bfPolyDivStep, h2], ?_, ?_⟩
      · intro w hw
        dsimp only [bfPolyDivStepPar, bfPolyDivStep] at hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · by_cases hlt : p.1.1.2 + j < st.2.length
          · rw [List.getD_eq_getElem _ _ hlt]; exact h4 _ (List.getElem_mem hlt)
          · rw [List.getD_eq_default _ _ (by omega), List.length_replicate]; exact le_max_left _ _
        · exact h3 w hmem
      · intro w hw
        simp only [bfPolyDivStepPar, bfPolyDivStep, List.mem_map, List.mem_range] at hw
        obtain ⟨idx, hidx, rfl⟩ := hw
        split_ifs
        · rw [List.length_replicate]; exact le_max_left _ _
        · rw [length_listXor]; exact le_max_left _ _
        · rw [List.getD_eq_getElem _ _ hidx]; exact h4 _ (List.getElem_mem hidx))
    (size := fun p =>
      2 * (p.1.2 * (2 * (p.1.1.1 + (encList encBits p.2.2.1).length) + 1)) +
      (1 + p.2.2.1.length * (2 * (p.1.1.1 + (encList encBits p.2.2.1).length) + 1)))
    (by
      have hB : PolyBounded (fun p => (encIn p).length)
          (fun p => p.1.1.1 + (encList encBits p.2.2.1).length) :=
        PolyBounded.of_forall_le 2 1 fun p => by
          simp only [encIn, length_encPair, encUnary_apply, List.length_replicate, pow_one]; omega
      have hK : PolyBounded (fun p => (encIn p).length) (fun p => p.1.2) :=
        PolyBounded.of_forall_le 1 1 fun p => by
          simp only [encIn, length_encPair, encUnary_apply, List.length_replicate, pow_one]; omega
      have hQ : PolyBounded (fun p => (encIn p).length) (fun p => p.2.2.1.length) :=
        PolyBounded.of_forall_le 1 1 fun p => by
          have := length_le_length_encList encBits p.2.2.1
          simp only [encIn, length_encPair, pow_one]; omega
      exact ((PolyBounded.const 2).mul (hK.mul (((PolyBounded.const 2).mul hB).add
        (.const 1)))).add ((PolyBounded.const 1).add (hQ.mul (((PolyBounded.const 2).mul hB).add
        (.const 1)))))
    (fun p consumed st hpref hinv => by
      obtain ⟨h1, h2, h3, h4⟩ := hinv
      have hclen : consumed.length ≤ p.1.2 := by
        simpa only [List.length_reverse, List.length_range] using hpref.length_le
      have hb1 : (encList encBits st.1).length ≤
          p.1.2 * (2 * (p.1.1.1 + (encList encBits p.2.2.1).length) + 1) := by
        refine (length_encList_le encBits st.1
          (fun w hw => (h3 w hw).trans (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)))).trans
          ?_
        rw [h1]
        exact Nat.mul_le_mul_right _ hclen
      have hb2 : (encList encBits st.2).length ≤
          p.2.2.1.length * (2 * (p.1.1.1 + (encList encBits p.2.2.1).length) + 1) := by
        refine (length_encList_le encBits st.2
          (fun w hw => (h4 w hw).trans (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)))).trans
          ?_
        rw [h2]
      rw [show encDivSt st = encPair (encList encBits) (encList encBits) (st.1, st.2) from rfl,
        length_encPair]
      dsimp only
      omega)).1
  exact ((fst (encList encBits) (encList encBits)).comp hfold).of_enc_eq fun _ => rfl

end CslibFrontier
