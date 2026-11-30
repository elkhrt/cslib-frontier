/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Combinatorics.Colex
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Shift-and-subtract enumeration of constant-weight bit strings

This module formalizes a recursive shift-and-subtract enumeration algorithm that generates every
`(a + b)`-bit natural number of Hamming weight `b` (`shiftSubtractCodes a b`) and every bit string
in `Cslib.BitString.weightLayer (a + b) b` (`shiftSubtractBitStrings a b`) without duplicates.

Starting from `2 ^ b - 1` (`a` leading zeros followed by `b` ones), mutual recursion alternates
left bit-shifts (`p <<< 1` with subtraction mask `v ← (v <<< 1) + 1`, bounded by `a` shifts) and
mask subtractions (`p - v` with `v ← v <<< 1`, bounded by `b - 1` subtractions). Tracking the
operation word `w : List Bool` gives the exact arithmetic invariant
`p + binaryValue w = 2 ^ (b + w.count true) - 1`, from which soundness, non-duplication,
completeness, exact length `(a + b).choose b`, and complement swap permutation symmetry follow.

## Main definitions

* `Cslib.BitString.shiftTrace`, `Cslib.BitString.subtractTrace`: mutually recursive shift and
  subtraction list generators.
* `Cslib.BitString.shiftSubtractCodes`: list of `(a + b)`-bit natural numbers generated from
  `2 ^ b - 1`.
* `Cslib.BitString.shiftSubtractBitStrings`: decoded `List (BitString (a + b))` enumerating
  `Cslib.BitString.weightLayer (a + b) b`.

## Main results

* `Cslib.BitString.lt_two_pow_and_bitIndices_of_mem_shiftSubtractCodes`: every generated integer
  is below `2 ^ (a + b)` and has `b` set bits.
* `Cslib.BitString.nodup_shiftSubtractCodes`: no integer is emitted twice.
* `Cslib.BitString.mem_shiftSubtractCodes_iff`: for `0 < b`, an integer is emitted iff it lies
  below `2 ^ (a + b)` with `b` set bits.
* `Cslib.BitString.length_shiftSubtractCodes`: exact output length `(a + b).choose b`.
* `Cslib.BitString.mem_shiftSubtractBitStrings_iff`,
  `Cslib.BitString.nodup_shiftSubtractBitStrings`,
  `Cslib.BitString.length_shiftSubtractBitStrings`: exact enumeration of
  `Cslib.BitString.weightLayer (a + b) b`.
* `Cslib.BitString.shiftSubtractCodes_xor_perm`: bitwise complement maps `shiftSubtractCodes a b`
  to a permutation of `shiftSubtractCodes b a`.
-/

public section

namespace Cslib.BitString

open Finset

private def wordCode (b : ℕ) (w : List Bool) : ℕ :=
  2 ^ (b + w.count true) - 1 - binaryValue w

private theorem card_equivBitIndices (n : ℕ) :
    (Finset.equivBitIndices n).card = n.bitIndices.length := by
  have hsub : Finset.equivBitIndices n = n.bitIndices.toFinset := by
    apply Finset.equivBitIndices.symm.injective
    rw [Finset.equivBitIndices.symm_apply_apply]
    change n = ∑ i ∈ n.bitIndices.toFinset, 2 ^ i
    exact (Finset.sum_toFinset_bitIndices_two_pow n).symm
  rw [hsub, List.toFinset_card_of_nodup n.bitIndices_nodup]

private theorem mem_equivBitIndices_iff {n k : ℕ} :
    k ∈ Finset.equivBitIndices n ↔ n.testBit k = true := by
  rw [Finset.equivBitIndices_apply, List.mem_toFinset, Nat.mem_bitIndices]

private theorem equivBitIndices_subset_range_of_lt {w n : ℕ} (hn : n < 2 ^ w) :
    Finset.equivBitIndices n ⊆ Finset.range w := by
  intro k hk
  rw [Finset.mem_range]
  by_contra hnk
  have hlt : n < 2 ^ k :=
    hn.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_of_not_lt hnk))
  have hfalse : n.testBit k = false := Nat.testBit_lt_two_pow hlt
  have htrue : n.testBit k = true := mem_equivBitIndices_iff.mp hk
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

private theorem weight_equivFin_symm {w n : ℕ} (hn : n < 2 ^ w) :
    weight ((equivFin w).symm ⟨n, hn⟩) = n.bitIndices.length := by
  rw [weight, ← card_equivBitIndices n]
  refine Finset.card_nbij (fun i : Fin w => i.val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      equivFin_symm_apply] at hi
    exact mem_equivBitIndices_iff.mpr hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro k hk
    have hkr : k < w := Finset.mem_range.mp (equivBitIndices_subset_range_of_lt hn hk)
    refine ⟨⟨k, hkr⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, equivFin_symm_apply]
    exact mem_equivBitIndices_iff.mp hk

mutual
  /-- Mutually recursive bit-shift phase of the constant-weight enumeration algorithm. -/
  @[expose] def shiftTrace (a b p v i j : ℕ) : List ℕ :=
    if i < a then
      let p' := p <<< 1
      let i' := i + 1
      let v' := (v <<< 1) + 1
      p' :: (subtractTrace a b p' v' i' j ++ shiftTrace a b p' v' i' j)
    else []
  termination_by (a - i) + (b - 1 - j)

  /-- Mutually recursive subtraction phase of the constant-weight enumeration algorithm. -/
  @[expose] def subtractTrace (a b p v i j : ℕ) : List ℕ :=
    if j < b - 1 then
      let p' := p - v
      let j' := j + 1
      let v' := v <<< 1
      p' :: (shiftTrace a b p' v' i j' ++ subtractTrace a b p' v' i j')
    else []
  termination_by (a - i) + (b - 1 - j)
end

/-- Complete list of `(a + b)`-bit natural numbers of Hamming weight `b` generated from `2 ^ b - 1`
via recursive shifts and subtractions. -/
@[expose] def shiftSubtractCodes (a b : ℕ) : List ℕ :=
  (2 ^ b - 1) :: shiftTrace a b (2 ^ b - 1) 0 0 0

mutual
  private def shiftWords (a b : ℕ) (w : List Bool) (i j : ℕ) : List (List Bool) :=
    if i < a then
      let w' := w ++ [true]
      w' :: (subtractWords a b w' (i + 1) j ++ shiftWords a b w' (i + 1) j)
    else []
  termination_by (a - i) + (b - 1 - j)

  private def subtractWords (a b : ℕ) (w : List Bool) (i j : ℕ) : List (List Bool) :=
    if j < b - 1 then
      let w' := w ++ [false]
      w' :: (shiftWords a b w' i (j + 1) ++ subtractWords a b w' i (j + 1))
    else []
  termination_by (a - i) + (b - 1 - j)
end

private theorem count_false_add_count_true (l : List Bool) :
    l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.count_cons, List.count_cons, List.length_cons]
    cases b
    · change l.count false + 1 + (l.count true + 0) = l.length + 1
      omega
    · change l.count false + 0 + (l.count true + 1) = l.length + 1
      omega

private theorem shiftTrace_and_subtractTrace_eq_map (a b : ℕ) (hb : 0 < b) :
    ∀ n p v i j w, (a - i) + (b - 1 - j) = n →
      i ≤ a → j ≤ b - 1 → w.count true = i → w.count false = j →
      v = binaryValue w → p + v = 2 ^ (b + i) - 1 →
      shiftTrace a b p v i j = (shiftWords a b w i j).map (wordCode b) ∧
      subtractTrace a b p v i j = (subtractWords a b w i j).map (wordCode b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p v i j w hlen hia hjb hct hcf hv hpv
    constructor
    · by_cases hi : i < a
      · rw [shiftTrace, shiftWords]
        simp only [hi, ↓reduceIte]
        have hlen_w' : (w ++ [true]).count true = i + 1 := by
          rw [List.count_append]
          simp [hct]
        have hcf_w' : (w ++ [true]).count false = j := by
          rw [List.count_append]
          simp [hcf]
        have hv' : (v <<< 1) + 1 = binaryValue (w ++ [true]) := by
          rw [binaryValue_snoc, Nat.shiftLeft_eq, pow_one, hv]
          simp [Bool.toNat_true, Nat.mul_comm]
        have hp'v' : (p <<< 1) + ((v <<< 1) + 1) = 2 ^ (b + (i + 1)) - 1 := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_one]
          have hpow : 2 ^ (b + (i + 1)) = 2 * 2 ^ (b + i) := by
            rw [← Nat.add_assoc, Nat.pow_succ']
          have hpos : 1 ≤ 2 ^ (b + i) := Nat.one_le_two_pow
          omega
        have hp'_eq : p <<< 1 = wordCode b (w ++ [true]) := by
          rw [wordCode, hlen_w', ← hv']
          omega
        have hsub := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
          (p <<< 1) ((v <<< 1) + 1) (i + 1) j (w ++ [true]) rfl (by omega) hjb hlen_w' hcf_w'
          hv' hp'v').2
        have hsh := (ih ((a - (i + 1)) + (b - 1 - j)) (by omega)
          (p <<< 1) ((v <<< 1) + 1) (i + 1) j (w ++ [true]) rfl (by omega) hjb hlen_w' hcf_w'
          hv' hp'v').1
        rw [hsub, hsh]
        simp only [List.map_cons, List.map_append, hp'_eq]
      · rw [shiftTrace, shiftWords]
        simp only [hi, ↓reduceIte, List.map_nil]
    · by_cases hj : j < b - 1
      · rw [subtractTrace, subtractWords]
        simp only [hj, ↓reduceIte]
        have hwlen : w.length ≤ b + i - 2 := by
          have := count_false_add_count_true w
          omega
        have hvlt : binaryValue w < 2 ^ (b + i - 2) :=
          (binaryValue_lt_two_pow w).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hwlen)
        have hpow_bi : 2 ^ (b + i) = 4 * 2 ^ (b + i - 2) := by
          have hb2 : 2 ≤ b + i := by omega
          calc
            2 ^ (b + i) = 2 ^ (b + i - 2 + 2) := by congr 1; omega
            _ = 4 * 2 ^ (b + i - 2) := by rw [Nat.pow_add]; ring
        have hvp : v ≤ p := by
          rw [hv]
          omega
        have hlen_w' : (w ++ [false]).count true = i := by
          rw [List.count_append]
          simp [hct]
        have hcf_w' : (w ++ [false]).count false = j + 1 := by
          rw [List.count_append]
          simp [hcf]
        have hv' : v <<< 1 = binaryValue (w ++ [false]) := by
          rw [binaryValue_snoc, Nat.shiftLeft_eq, pow_one, hv]
          simp [Bool.toNat_false, Nat.mul_comm]
        have hp'v' : (p - v) + (v <<< 1) = 2 ^ (b + i) - 1 := by
          rw [Nat.shiftLeft_eq, pow_one]
          omega
        have hp'_eq : p - v = wordCode b (w ++ [false]) := by
          rw [wordCode, hlen_w', ← hv']
          omega
        have hsh := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
          (p - v) (v <<< 1) i (j + 1) (w ++ [false]) rfl hia (by omega) hlen_w' hcf_w'
          hv' hp'v').1
        have hsub := (ih ((a - i) + (b - 1 - (j + 1))) (by omega)
          (p - v) (v <<< 1) i (j + 1) (w ++ [false]) rfl hia (by omega) hlen_w' hcf_w'
          hv' hp'v').2
        rw [hsh, hsub]
        simp only [List.map_cons, List.map_append, hp'_eq]
      · rw [subtractTrace, subtractWords]
        simp only [hj, ↓reduceIte, List.map_nil]

private theorem shiftTrace_root_eq_map (a b : ℕ) (hb : 0 < b) :
    shiftTrace a b (2 ^ b - 1) 0 0 0 = (shiftWords a b [] 0 0).map (wordCode b) :=
  (shiftTrace_and_subtractTrace_eq_map a b hb _ (2 ^ b - 1) 0 0 0 [] rfl
    (Nat.zero_le a) (Nat.zero_le _) rfl rfl rfl (by simp)).1

private theorem mem_shiftWords_and_subtractWords (a b : ℕ) :
    ∀ n w i j, (a - i) + (b - 1 - j) = n →
      (∀ u, u ∈ shiftWords a b w i j ↔
        ∃ s, u = w ++ s ∧ s ≠ [] ∧ s.head? = some true ∧
          s.count true ≤ a - i ∧ s.count false ≤ b - 1 - j) ∧
      (∀ u, u ∈ subtractWords a b w i j ↔
        ∃ s, u = w ++ s ∧ s ≠ [] ∧ s.head? = some false ∧
          s.count true ≤ a - i ∧ s.count false ≤ b - 1 - j) ∧
      (shiftWords a b w i j).Nodup ∧ (subtractWords a b w i j).Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w i j hlen
    have ih_shift : i < a →
        (∀ u, u ∈ subtractWords a b (w ++ [true]) (i + 1) j ↔
          ∃ s, u = (w ++ [true]) ++ s ∧ s ≠ [] ∧ s.head? = some false ∧
            s.count true ≤ a - (i + 1) ∧ s.count false ≤ b - 1 - j) ∧
        (∀ u, u ∈ shiftWords a b (w ++ [true]) (i + 1) j ↔
          ∃ s, u = (w ++ [true]) ++ s ∧ s ≠ [] ∧ s.head? = some true ∧
            s.count true ≤ a - (i + 1) ∧ s.count false ≤ b - 1 - j) ∧
        (subtractWords a b (w ++ [true]) (i + 1) j).Nodup ∧
        (shiftWords a b (w ++ [true]) (i + 1) j).Nodup := by
      intro hi
      obtain ⟨hsh, hsub, hnd_sh, hnd_sub⟩ :=
        ih ((a - (i + 1)) + (b - 1 - j)) (by omega) (w ++ [true]) (i + 1) j rfl
      exact ⟨hsub, hsh, hnd_sub, hnd_sh⟩
    have ih_sub : j < b - 1 →
        (∀ u, u ∈ shiftWords a b (w ++ [false]) i (j + 1) ↔
          ∃ s, u = (w ++ [false]) ++ s ∧ s ≠ [] ∧ s.head? = some true ∧
            s.count true ≤ a - i ∧ s.count false ≤ b - 1 - (j + 1)) ∧
        (∀ u, u ∈ subtractWords a b (w ++ [false]) i (j + 1) ↔
          ∃ s, u = (w ++ [false]) ++ s ∧ s ≠ [] ∧ s.head? = some false ∧
            s.count true ≤ a - i ∧ s.count false ≤ b - 1 - (j + 1)) ∧
        (shiftWords a b (w ++ [false]) i (j + 1)).Nodup ∧
        (subtractWords a b (w ++ [false]) i (j + 1)).Nodup := by
      intro hj
      obtain ⟨hsh, hsub, hnd_sh, hnd_sub⟩ :=
        ih ((a - i) + (b - 1 - (j + 1))) (by omega) (w ++ [false]) i (j + 1) rfl
      exact ⟨hsh, hsub, hnd_sh, hnd_sub⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      by_cases hi : i < a
      · obtain ⟨hsub, hsh, _, _⟩ := ih_shift hi
        rw [shiftWords]
        simp only [hi, ↓reduceIte, List.mem_cons, List.mem_append, hsub, hsh]
        constructor
        · rintro (rfl | ⟨s, rfl, hne, hhd, hct, hcf⟩ | ⟨s, rfl, hne, hhd, hct, hcf⟩)
          · refine ⟨[true], rfl, by simp, rfl, by simp; omega, by simp⟩
          · refine ⟨true :: s, by simp, by simp, rfl, ?_, ?_⟩
            · rw [List.count_cons]; change s.count true + 1 ≤ a - i; omega
            · rw [List.count_cons]; change s.count false + 0 ≤ b - 1 - j; omega
          · refine ⟨true :: s, by simp, by simp, rfl, ?_, ?_⟩
            · rw [List.count_cons]; change s.count true + 1 ≤ a - i; omega
            · rw [List.count_cons]; change s.count false + 0 ≤ b - 1 - j; omega
        · rintro ⟨s, rfl, hne, hhd, hct, hcf⟩
          rcases s with _ | ⟨c, t⟩
          · exact absurd rfl hne
          · simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            rcases t with _ | ⟨d, t'⟩
            · left; rfl
            · cases d
              · right; left
                refine ⟨false :: t', by simp, by simp, rfl, ?_, ?_⟩
                · rw [List.count_cons] at hct
                  change (false :: t').count true + 1 ≤ a - i at hct
                  omega
                · rw [List.count_cons] at hcf
                  change (false :: t').count false + 0 ≤ b - 1 - j at hcf
                  omega
              · right; right
                refine ⟨true :: t', by simp, by simp, rfl, ?_, ?_⟩
                · rw [List.count_cons] at hct
                  change (true :: t').count true + 1 ≤ a - i at hct
                  omega
                · rw [List.count_cons] at hcf
                  change (true :: t').count false + 0 ≤ b - 1 - j at hcf
                  omega
      · rw [shiftWords]
        simp only [hi, ↓reduceIte, List.not_mem_nil, false_iff, not_exists, not_and]
        intro s _ hne hhd hct _
        rcases s with _ | ⟨c, t⟩
        · exact hne rfl
        · simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          rw [List.count_cons] at hct
          change t.count true + 1 ≤ a - i at hct
          omega
    · intro u
      by_cases hj : j < b - 1
      · obtain ⟨hsh, hsub, _, _⟩ := ih_sub hj
        rw [subtractWords]
        simp only [hj, ↓reduceIte, List.mem_cons, List.mem_append, hsh, hsub]
        constructor
        · rintro (rfl | ⟨s, rfl, hne, hhd, hct, hcf⟩ | ⟨s, rfl, hne, hhd, hct, hcf⟩)
          · refine ⟨[false], rfl, by simp, rfl, by simp, by simp; omega⟩
          · refine ⟨false :: s, by simp, by simp, rfl, ?_, ?_⟩
            · rw [List.count_cons]; change s.count true + 0 ≤ a - i; omega
            · rw [List.count_cons]; change s.count false + 1 ≤ b - 1 - j; omega
          · refine ⟨false :: s, by simp, by simp, rfl, ?_, ?_⟩
            · rw [List.count_cons]; change s.count true + 0 ≤ a - i; omega
            · rw [List.count_cons]; change s.count false + 1 ≤ b - 1 - j; omega
        · rintro ⟨s, rfl, hne, hhd, hct, hcf⟩
          rcases s with _ | ⟨c, t⟩
          · exact absurd rfl hne
          · simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            rcases t with _ | ⟨d, t'⟩
            · left; rfl
            · cases d
              · right; right
                refine ⟨false :: t', by simp, by simp, rfl, ?_, ?_⟩
                · rw [List.count_cons] at hct
                  change (false :: t').count true + 0 ≤ a - i at hct
                  omega
                · rw [List.count_cons] at hcf
                  change (false :: t').count false + 1 ≤ b - 1 - j at hcf
                  omega
              · right; left
                refine ⟨true :: t', by simp, by simp, rfl, ?_, ?_⟩
                · rw [List.count_cons] at hct
                  change (true :: t').count true + 0 ≤ a - i at hct
                  omega
                · rw [List.count_cons] at hcf
                  change (true :: t').count false + 1 ≤ b - 1 - j at hcf
                  omega
      · rw [subtractWords]
        simp only [hj, ↓reduceIte, List.not_mem_nil, false_iff, not_exists, not_and]
        intro s _ hne hhd _ hcf
        rcases s with _ | ⟨c, t⟩
        · exact hne rfl
        · simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          rw [List.count_cons] at hcf
          change t.count false + 1 ≤ b - 1 - j at hcf
          omega
    · by_cases hi : i < a
      · obtain ⟨hsub, hsh, hnd_sub, hnd_sh⟩ := ih_shift hi
        rw [shiftWords]
        simp only [hi, ↓reduceIte, List.nodup_cons, List.mem_append, List.nodup_append]
        refine ⟨?_, hnd_sub, hnd_sh, ?_⟩
        · rintro (h | h)
          · obtain ⟨s, heq, hne, _⟩ := (hsub _).mp h
            have hl := congrArg List.length heq
            simp only [List.length_append] at hl
            rcases s with _ | _
            · exact hne rfl
            · simp at hl
          · obtain ⟨s, heq, hne, _⟩ := (hsh _).mp h
            have hl := congrArg List.length heq
            simp only [List.length_append] at hl
            rcases s with _ | _
            · exact hne rfl
            · simp at hl
        · intro u₁ hu₁ u₂ hu₂ heq
          obtain ⟨s₁, heq₁, hne₁, hhd₁, _⟩ := (hsub u₁).mp hu₁
          obtain ⟨s₂, heq₂, hne₂, hhd₂, _⟩ := (hsh u₂).mp hu₂
          have hs := List.append_cancel_left (heq₁.symm.trans (heq.trans heq₂))
          rcases s₁ with _ | ⟨c₁, _⟩ <;> rcases s₂ with _ | ⟨c₂, _⟩
          · exact hne₁ rfl
          · exact hne₁ rfl
          · exact hne₂ rfl
          · simp only [List.cons.injEq, List.head?_cons, Option.some.injEq] at hs hhd₁ hhd₂
            rw [hhd₁, hhd₂] at hs
            exact Bool.false_ne_true hs.1
      · rw [shiftWords]
        simp [hi]
    · by_cases hj : j < b - 1
      · obtain ⟨hsh, hsub, hnd_sh, hnd_sub⟩ := ih_sub hj
        rw [subtractWords]
        simp only [hj, ↓reduceIte, List.nodup_cons, List.mem_append, List.nodup_append]
        refine ⟨?_, hnd_sh, hnd_sub, ?_⟩
        · rintro (h | h)
          · obtain ⟨s, heq, hne, _⟩ := (hsh _).mp h
            have hl := congrArg List.length heq
            simp only [List.length_append] at hl
            rcases s with _ | _
            · exact hne rfl
            · simp at hl
          · obtain ⟨s, heq, hne, _⟩ := (hsub _).mp h
            have hl := congrArg List.length heq
            simp only [List.length_append] at hl
            rcases s with _ | _
            · exact hne rfl
            · simp at hl
        · intro u₁ hu₁ u₂ hu₂ heq
          obtain ⟨s₁, heq₁, hne₁, hhd₁, _⟩ := (hsh u₁).mp hu₁
          obtain ⟨s₂, heq₂, hne₂, hhd₂, _⟩ := (hsub u₂).mp hu₂
          have hs := List.append_cancel_left (heq₁.symm.trans (heq.trans heq₂))
          rcases s₁ with _ | ⟨c₁, _⟩ <;> rcases s₂ with _ | ⟨c₂, _⟩
          · exact hne₁ rfl
          · exact hne₁ rfl
          · exact hne₂ rfl
          · simp only [List.cons.injEq, List.head?_cons, Option.some.injEq] at hs hhd₁ hhd₂
            rw [hhd₁, hhd₂] at hs
            exact Bool.false_ne_true hs.1.symm
      · rw [subtractWords]
        simp [hj]

private theorem mem_shiftWords_root_iff {a b : ℕ} {w : List Bool} :
    w ∈ shiftWords a b [] 0 0 ↔
      w ≠ [] ∧ w.head? = some true ∧ w.count true ≤ a ∧ w.count false ≤ b - 1 := by
  have h := (mem_shiftWords_and_subtractWords a b _ [] 0 0 rfl).1 w
  simp only [Nat.sub_zero, List.nil_append, exists_eq_left'] at h
  exact h

private theorem nodup_shiftWords_root (a b : ℕ) : (shiftWords a b [] 0 0).Nodup :=
  (mem_shiftWords_and_subtractWords a b _ [] 0 0 rfl).2.2.1

private theorem binaryValue_foldl_eq (l : List Bool) (init : ℕ) :
    l.foldl (fun acc bit => 2 * acc + bit.toNat) init = init * 2 ^ l.length + binaryValue l := by
  induction l generalizing init with
  | nil => simp [binaryValue]
  | cons c l ih =>
    rw [List.foldl_cons, ih]
    conv_rhs =>
      rw [binaryValue, List.foldl_cons, show 2 * 0 + c.toNat = c.toNat from by omega, ih]
    rw [List.length_cons, pow_succ]
    ring

private theorem binaryValue_cons (c : Bool) (l : List Bool) :
    binaryValue (c :: l) = c.toNat * 2 ^ l.length + binaryValue l := by
  rw [binaryValue, List.foldl_cons, show 2 * 0 + c.toNat = c.toNat from by omega,
    binaryValue_foldl_eq]

private theorem two_pow_le_binaryValue_of_head_true {w : List Bool} (hw : w.head? = some true) :
    2 ^ (w.length - 1) ≤ binaryValue w := by
  rcases w with _ | ⟨c, t⟩
  · simp at hw
  · simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    rw [binaryValue_cons, Bool.toNat_true, one_mul, List.length_cons, Nat.add_sub_cancel]
    exact Nat.le_add_right _ _

private theorem head_true_of_two_pow_le_binaryValue {w : List Bool} (hne : w ≠ [])
    (hle : 2 ^ (w.length - 1) ≤ binaryValue w) : w.head? = some true := by
  rcases w with _ | ⟨c, t⟩
  · exact absurd rfl hne
  · cases c
    · exfalso
      rw [binaryValue_cons, Bool.toNat_false, zero_mul, zero_add, List.length_cons,
        Nat.add_sub_cancel] at hle
      exact (Nat.not_lt_of_ge hle) (binaryValue_lt_two_pow t)
    · rfl

private theorem bitIndices_length_binaryValue (w : List Bool) :
    (binaryValue w).bitIndices.length = w.count true := by
  induction w using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton w c ih =>
    rw [binaryValue_snoc, List.count_append]
    cases c
    · simp only [Bool.toNat_false, Nat.add_zero, List.count_cons, List.count_nil]
      rw [Nat.bitIndices_two_mul, List.length_map, ih]
      change w.count true = w.count true + 0
      rfl
    · simp only [Bool.toNat_true, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte]
      rw [Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map, ih]

private theorem sum_two_pow_fin (n : ℕ) : ∑ i : Fin n, 2 ^ (i : ℕ) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.pow_succ']
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private theorem val_equivFin_not_add (n : ℕ) (x : BitString n) :
    (equivFin n (fun i => !x i) : ℕ) + (equivFin n x : ℕ) = 2 ^ n - 1 := by
  rw [val_equivFin_eq_sum, val_equivFin_eq_sum, ← Finset.sum_add_distrib, ← sum_two_pow_fin n]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp

private theorem bitIndices_length_complement {n x : ℕ} (hx : x < 2 ^ n) :
    (2 ^ n - 1 - x).bitIndices.length = n - x.bitIndices.length := by
  have hcompl : 2 ^ n - 1 - x < 2 ^ n := by omega
  let bx : BitString n := (equivFin n).symm ⟨x, hx⟩
  have hval_x : (equivFin n bx : ℕ) = x := by simp [bx]
  have hnot := val_equivFin_not_add n bx
  rw [hval_x] at hnot
  have hbx_not : (equivFin n (fun i => !bx i) : ℕ) = 2 ^ n - 1 - x := by omega
  have hsymm : (equivFin n).symm ⟨2 ^ n - 1 - x, hcompl⟩ = fun i => !bx i := by
    apply (equivFin n).injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext hbx_not.symm
  rw [← weight_equivFin_symm hcompl, hsymm, weight_not, Fintype.card_fin,
    weight_equivFin_symm hx]

private theorem wordCode_bounds {a b : ℕ} (_hb : 0 < b) {w : List Bool}
    (hct1 : 1 ≤ w.count true) (hct2 : w.count true ≤ a)
    (hcf : w.count false ≤ b - 1) :
    2 ^ (b + w.count true - 1) ≤ wordCode b w ∧ wordCode b w < 2 ^ (b + w.count true) ∧
      wordCode b w < 2 ^ (a + b) := by
  have hwlen : w.length ≤ b + w.count true - 1 := by
    have := count_false_add_count_true w
    omega
  have hv_lt : binaryValue w < 2 ^ (b + w.count true - 1) :=
    (binaryValue_lt_two_pow w).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le hwlen)
  have hpow : 2 ^ (b + w.count true) = 2 * 2 ^ (b + w.count true - 1) := by
    have hbi : 1 ≤ b + w.count true := by omega
    calc
      2 ^ (b + w.count true) = 2 ^ (b + w.count true - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (b + w.count true - 1) := by rw [Nat.pow_succ']
  have hle : 2 ^ (b + w.count true - 1) ≤ wordCode b w := by
    rw [wordCode]
    omega
  have hlt1 : wordCode b w < 2 ^ (b + w.count true) := by
    rw [wordCode]
    have hpos : 1 ≤ 2 ^ (b + w.count true) := Nat.one_le_two_pow
    omega
  have hlt2 : wordCode b w < 2 ^ (a + b) :=
    hlt1.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le (by omega))
  exact ⟨hle, hlt1, hlt2⟩

private theorem wordCode_injOn_shiftWords (a b : ℕ) (hb : 0 < b) :
    ∀ w₁ ∈ shiftWords a b [] 0 0, ∀ w₂ ∈ shiftWords a b [] 0 0,
      wordCode b w₁ = wordCode b w₂ → w₁ = w₂ := by
  intro w₁ hw₁ w₂ hw₂ heq
  obtain ⟨hne₁, hhd₁, hct₁, hcf₁⟩ := mem_shiftWords_root_iff.mp hw₁
  obtain ⟨hne₂, hhd₂, hct₂, hcf₂⟩ := mem_shiftWords_root_iff.mp hw₂
  have hc1 : 1 ≤ w₁.count true := by
    rcases w₁ with _ | ⟨c, t⟩
    · exact absurd rfl hne₁
    · simp only [List.head?_cons, Option.some.injEq] at hhd₁
      subst hhd₁
      rw [List.count_cons]
      change t.count true + 1 ≥ 1
      omega
  have hc2 : 1 ≤ w₂.count true := by
    rcases w₂ with _ | ⟨c, t⟩
    · exact absurd rfl hne₂
    · simp only [List.head?_cons, Option.some.injEq] at hhd₂
      subst hhd₂
      rw [List.count_cons]
      change t.count true + 1 ≥ 1
      omega
  have hb₁ := wordCode_bounds hb hc1 hct₁ hcf₁
  have hb₂ := wordCode_bounds hb hc2 hct₂ hcf₂
  have hi_eq : w₁.count true = w₂.count true := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (b + w₁.count true) ≤ 2 ^ (b + w₂.count true - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      omega
    · have hpow : 2 ^ (b + w₂.count true) ≤ 2 ^ (b + w₁.count true - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      omega
  have hv₁_lt : binaryValue w₁ < 2 ^ (b + w₂.count true) := by
    rw [← hi_eq]
    exact (binaryValue_lt_two_pow w₁).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le
      (by have := count_false_add_count_true w₁; omega))
  have hv₂_lt : binaryValue w₂ < 2 ^ (b + w₂.count true) :=
    (binaryValue_lt_two_pow w₂).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le
      (by have := count_false_add_count_true w₂; omega))
  have hv_eq : binaryValue w₁ = binaryValue w₂ := by
    rw [wordCode, wordCode, hi_eq] at heq
    have hpos : 1 ≤ 2 ^ (b + w₂.count true) := Nat.one_le_two_pow
    omega
  have hlen_eq : w₁.length = w₂.length := by
    have hl1 := two_pow_le_binaryValue_of_head_true hhd₁
    have hl2 := two_pow_le_binaryValue_of_head_true hhd₂
    have hu1 := binaryValue_lt_two_pow w₁
    have hu2 := binaryValue_lt_two_pow w₂
    by_contra hne_len
    rcases Nat.lt_or_gt_of_ne hne_len with hlt | hgt
    · have hpow : 2 ^ w₁.length ≤ 2 ^ (w₂.length - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      omega
    · have hpow : 2 ^ w₂.length ≤ 2 ^ (w₁.length - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      omega
  exact binaryValue_injective_of_length_eq hlen_eq hv_eq

/-- Every integer emitted by `shiftSubtractCodes a b` lies below `2 ^ (a + b)` and has `b` set
bits. -/
theorem lt_two_pow_and_bitIndices_of_mem_shiftSubtractCodes {a b x : ℕ} (hb : 0 < b)
    (hx : x ∈ shiftSubtractCodes a b) : x < 2 ^ (a + b) ∧ x.bitIndices.length = b := by
  rw [shiftSubtractCodes, List.mem_cons, shiftTrace_root_eq_map a b hb, List.mem_map] at hx
  rcases hx with rfl | ⟨w, hw, rfl⟩
  · refine ⟨?_, ?_⟩
    · have hpow : 2 ^ b ≤ 2 ^ (a + b) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_add_left b a)
      have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    · simpa using bitIndices_length_complement (n := b) (x := 0) (Nat.two_pow_pos b)
  · obtain ⟨hne, hhd, hct, hcf⟩ := mem_shiftWords_root_iff.mp hw
    have hc1 : 1 ≤ w.count true := by
      rcases w with _ | ⟨c, t⟩
      · exact absurd rfl hne
      · simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rw [List.count_cons]
        change t.count true + 1 ≥ 1
        omega
    have hbounds := wordCode_bounds hb hc1 hct hcf
    have hv_lt : binaryValue w < 2 ^ (b + w.count true) :=
      (binaryValue_lt_two_pow w).trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le
        (by have := count_false_add_count_true w; omega))
    refine ⟨hbounds.2.2, ?_⟩
    rw [wordCode, bitIndices_length_complement hv_lt, bitIndices_length_binaryValue]
    omega

/-- `shiftSubtractCodes a b` contains no duplicate natural numbers when `0 < b`. -/
theorem nodup_shiftSubtractCodes (a b : ℕ) (hb : 0 < b) : (shiftSubtractCodes a b).Nodup := by
  rw [shiftSubtractCodes, List.nodup_cons, shiftTrace_root_eq_map a b hb]
  refine ⟨?_, (nodup_shiftWords_root a b).map_on (wordCode_injOn_shiftWords a b hb)⟩
  rw [List.mem_map]
  rintro ⟨w, hw, heq⟩
  obtain ⟨hne, hhd, hct, hcf⟩ := mem_shiftWords_root_iff.mp hw
  have hc1 : 1 ≤ w.count true := by
    rcases w with _ | ⟨c, t⟩
    · exact absurd rfl hne
    · simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      rw [List.count_cons]
      change t.count true + 1 ≥ 1
      omega
  have hle := (wordCode_bounds hb hc1 hct hcf).1
  have hpow : 2 ^ b ≤ 2 ^ (b + w.count true - 1) :=
    Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  omega

private theorem eq_two_pow_sub_one_of_lt {b x : ℕ} (hxb : x < 2 ^ b)
    (hcnt : x.bitIndices.length = b) : x = 2 ^ b - 1 := by
  let y : BitString b := (equivFin b).symm ⟨x, hxb⟩
  have hwt : weight y = b := by
    simpa [y, hcnt] using weight_equivFin_symm hxb
  have hsub : Finset.univ.filter (fun i : Fin b => y i = true) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact hwt.ge
  have hy_true : y = fun _ => true := by
    ext i
    have hi : i ∈ Finset.univ.filter (fun j : Fin b => y j = true) := by
      rw [hsub]
      exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  have hzero : (equivFin b (fun _ => false) : ℕ) = 0 := val_equivFin_false b
  have hnot := val_equivFin_not_add b (fun _ => false)
  simp only [Bool.not_false, hzero, Nat.add_zero] at hnot
  have hval : (equivFin b y : ℕ) = x := by simp [y]
  rw [← hval, hy_true, hnot]

/-- When `0 < b`, `x ∈ shiftSubtractCodes a b` iff `x < 2 ^ (a + b)` and `x.bitIndices.length = b`.
-/
theorem mem_shiftSubtractCodes_iff {a b x : ℕ} (hb : 0 < b) :
    x ∈ shiftSubtractCodes a b ↔ x < 2 ^ (a + b) ∧ x.bitIndices.length = b := by
  refine ⟨lt_two_pow_and_bitIndices_of_mem_shiftSubtractCodes hb, ?_⟩
  rintro ⟨hxlt, hxcnt⟩
  rw [shiftSubtractCodes, List.mem_cons, shiftTrace_root_eq_map a b hb, List.mem_map]
  by_cases hxb : x < 2 ^ b
  · left
    exact eq_two_pow_sub_one_of_lt hxb hxcnt
  · right
    have hxpos : 0 < x := by
      have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    have hlog_lo : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hxpos.ne'
    have hlog_hi : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two x
    set s := Nat.log 2 x + 1
    have hbs : b < s := by
      by_contra hle
      have hpow : 2 ^ s ≤ 2 ^ b := Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.le_of_not_lt hle)
      omega
    have hsab : s ≤ a + b := by
      by_contra hgt
      have hpow : 2 ^ (a + b) ≤ 2 ^ (s - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      have hlo' : 2 ^ (s - 1) ≤ x := by
        rw [show s - 1 = Nat.log 2 x by omega]
        exact hlog_lo
      omega
    set i := s - b
    have hi_le : i ≤ a := by omega
    have hbi : b + i = s := by omega
    set v := 2 ^ (b + i) - 1 - x
    have hv_lt : v < 2 ^ (b + i - 1) := by
      have hpow : 2 ^ (b + i) = 2 * 2 ^ (b + i - 1) := by
        calc
          2 ^ (b + i) = 2 ^ (b + i - 1 + 1) := by congr 1; omega
          _ = 2 * 2 ^ (b + i - 1) := by rw [Nat.pow_succ']
      have hle_x : 2 ^ (b + i - 1) ≤ x := by
        rw [show b + i - 1 = Nat.log 2 x by omega]
        exact hlog_lo
      have hpos_bi : 1 ≤ 2 ^ (b + i - 1) := Nat.one_le_two_pow
      omega
    have hx_bi : x < 2 ^ (b + i) := by simpa [hbi] using hlog_hi
    have hv_cnt : v.bitIndices.length = i := by
      rw [show v = 2 ^ (b + i) - 1 - x from rfl, bitIndices_length_complement hx_bi, hxcnt]
      omega
    have hv_pos : 0 < v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      rw [hvz, Nat.bitIndices_zero, List.length_nil] at hv_cnt
      omega
    have hv_lo : 2 ^ Nat.log 2 v ≤ v := Nat.pow_log_le_self 2 hv_pos.ne'
    have hv_hi : v < 2 ^ (Nat.log 2 v + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two v
    set L := Nat.log 2 v + 1
    have hL_le : L ≤ b + i - 1 := by
      by_contra hgt
      have hpow : 2 ^ (b + i - 1) ≤ 2 ^ (L - 1) :=
        Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      have hv_lo' : 2 ^ (L - 1) ≤ v := by simpa [L] using hv_lo
      omega
    set w := binaryWord L v
    have hw_len : w.length = L := length_binaryWord hv_hi
    have hw_val : binaryValue w = v := binaryValue_binaryWord L v
    have hw_ne : w ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hw_len
      omega
    have hw_hd : w.head? = some true :=
      head_true_of_two_pow_le_binaryValue hw_ne (by
        rw [hw_val, hw_len]
        simpa [L] using hv_lo)
    have hw_ct : w.count true = i := by
      rw [← bitIndices_length_binaryValue, hw_val, hv_cnt]
    have hw_cf : w.count false ≤ b - 1 := by
      have := count_false_add_count_true w
      omega
    refine ⟨w, mem_shiftWords_root_iff.mpr ⟨hw_ne, hw_hd, by omega, hw_cf⟩, ?_⟩
    rw [wordCode, hw_ct, hw_val]
    omega

/-- `shiftSubtractCodes a b` has exact length `(a + b).choose b` when `0 < b`. -/
theorem length_shiftSubtractCodes {a b : ℕ} (hb : 0 < b) :
    (shiftSubtractCodes a b).length = (a + b).choose b := by
  have hset : (shiftSubtractCodes a b).toFinset =
      (weightLayer (a + b) b).image (fun x => (equivFin (a + b) x : ℕ)) := by
    ext n
    rw [List.mem_toFinset, mem_shiftSubtractCodes_iff hb, Finset.mem_image]
    constructor
    · intro hn
      refine ⟨(equivFin (a + b)).symm ⟨n, hn.1⟩, ?_, by simp⟩
      rw [mem_weightLayer, weight_equivFin_symm hn.1]
      exact hn.2
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(equivFin (a + b) x).isLt, ?_⟩
      have hwt := weight_equivFin_symm (equivFin (a + b) x).isLt
      simpa [Fin.eta, Equiv.symm_apply_apply, mem_weightLayer.mp hx] using hwt.symm
  rw [← List.toFinset_card_of_nodup (nodup_shiftSubtractCodes a b hb), hset,
    Finset.card_image_of_injective]
  · exact card_weightLayer (a + b) b
  · intro x y h
    exact (equivFin (a + b)).injective (Fin.ext h)

/-- `BitString (a + b)` enumeration obtained by decoding `shiftSubtractCodes a b`. -/
@[expose] def shiftSubtractBitStrings (a b : ℕ) : List (BitString (a + b)) :=
  (shiftSubtractCodes a b).map fun n =>
    (equivFin (a + b)).symm ⟨n % 2 ^ (a + b), Nat.mod_lt n (Nat.two_pow_pos _)⟩

/-- `shiftSubtractBitStrings a b` contains no duplicates when `0 < b`. -/
theorem nodup_shiftSubtractBitStrings (a b : ℕ) (hb : 0 < b) :
    (shiftSubtractBitStrings a b).Nodup := by
  rw [shiftSubtractBitStrings]
  refine (nodup_shiftSubtractCodes a b hb).map_on fun n hn m hm heq => ?_
  have hn_lt := (lt_two_pow_and_bitIndices_of_mem_shiftSubtractCodes hb hn).1
  have hm_lt := (lt_two_pow_and_bitIndices_of_mem_shiftSubtractCodes hb hm).1
  have hfin := congrArg (fun x => (equivFin (a + b) x : ℕ)) heq
  simpa [Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt hm_lt] using hfin

/-- When `0 < b`, `shiftSubtractBitStrings a b` enumerates `Cslib.BitString.weightLayer (a + b) b`
exactly. -/
theorem mem_shiftSubtractBitStrings_iff {a b : ℕ} (hb : 0 < b) {x : BitString (a + b)} :
    x ∈ shiftSubtractBitStrings a b ↔ x ∈ weightLayer (a + b) b := by
  rw [shiftSubtractBitStrings, List.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hval := lt_two_pow_and_bitIndices_of_mem_shiftSubtractCodes hb hn
    rw [mem_weightLayer, weight_equivFin_symm]
    simpa [Nat.mod_eq_of_lt hval.1] using hval.2
  · intro hx
    refine ⟨(equivFin (a + b) x : ℕ),
      (mem_shiftSubtractCodes_iff hb).mpr ⟨(equivFin (a + b) x).isLt, ?_⟩, ?_⟩
    · have hwt := weight_equivFin_symm (equivFin (a + b) x).isLt
      simpa [Fin.eta, Equiv.symm_apply_apply, mem_weightLayer.mp hx] using hwt.symm
    · simp [Nat.mod_eq_of_lt (equivFin (a + b) x).isLt]

/-- `shiftSubtractBitStrings a b` has length `(a + b).choose b` when `0 < b`. -/
theorem length_shiftSubtractBitStrings {a b : ℕ} (hb : 0 < b) :
    (shiftSubtractBitStrings a b).length = (a + b).choose b := by
  rw [shiftSubtractBitStrings, List.length_map, length_shiftSubtractCodes hb]

private theorem xor_two_pow_sub_one_eq_sub {n x : ℕ} (hx : x < 2 ^ n) :
    x ^^^ (2 ^ n - 1) = 2 ^ n - 1 - x := by
  let bx : BitString n := (equivFin n).symm ⟨x, hx⟩
  let ones : BitString n := fun _ => true
  have hsum : bx + ones = fun i => !bx i := by
    ext i
    rw [Pi.add_apply]
    cases bx i <;> rfl
  have hval_bx : (equivFin n bx : ℕ) = x := by simp [bx]
  have hval_ones : (equivFin n ones : ℕ) = 2 ^ n - 1 := by
    have hnot := val_equivFin_not_add n (fun _ => false)
    have hzero : (equivFin n (fun _ => false) : ℕ) = 0 := val_equivFin_false n
    simpa [ones, hzero] using hnot
  have hadd := val_equivFin_add bx ones
  rw [hval_bx, hval_ones, hsum] at hadd
  have hnot := val_equivFin_not_add n bx
  rw [hval_bx] at hnot
  omega

/-- Bitwise complement with mask `2 ^ (a + b) - 1` maps `shiftSubtractCodes a b` to a permutation
of `shiftSubtractCodes b a`. -/
theorem shiftSubtractCodes_xor_perm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ((shiftSubtractCodes a b).map (· ^^^ (2 ^ (a + b) - 1))).Perm (shiftSubtractCodes b a) := by
  have hnd1 : ((shiftSubtractCodes a b).map (· ^^^ (2 ^ (a + b) - 1))).Nodup := by
    refine (nodup_shiftSubtractCodes a b hb).map_on fun x _ y _ hxy => ?_
    have hxor := congrArg (· ^^^ (2 ^ (a + b) - 1)) hxy
    simpa [Nat.xor_assoc] using hxor
  have hnd2 : (shiftSubtractCodes b a).Nodup := nodup_shiftSubtractCodes b a ha
  have hmem : ∀ z, z ∈ (shiftSubtractCodes a b).map (· ^^^ (2 ^ (a + b) - 1)) ↔
      z ∈ shiftSubtractCodes b a := by
    intro z
    rw [List.mem_map, mem_shiftSubtractCodes_iff ha]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx_lt, hx_cnt⟩ := (mem_shiftSubtractCodes_iff hb).mp hx
      rw [xor_two_pow_sub_one_eq_sub hx_lt, bitIndices_length_complement hx_lt]
      refine ⟨?_, by omega⟩
      have hpow : 2 ^ (b + a) = 2 ^ (a + b) := by rw [Nat.add_comm]
      omega
    · rintro ⟨hz_lt, hz_cnt⟩
      have hz_lt' : z < 2 ^ (a + b) := by simpa [Nat.add_comm] using hz_lt
      refine ⟨z ^^^ (2 ^ (a + b) - 1), ?_, by simp [Nat.xor_assoc]⟩
      rw [mem_shiftSubtractCodes_iff hb, xor_two_pow_sub_one_eq_sub hz_lt',
        bitIndices_length_complement hz_lt']
      exact ⟨by omega, by omega⟩
  rw [List.perm_iff_count]
  intro z
  by_cases hz : z ∈ shiftSubtractCodes b a
  · rw [List.count_eq_one_of_mem hnd1 ((hmem z).mpr hz), List.count_eq_one_of_mem hnd2 hz]
  · rw [List.count_eq_zero.mpr (mt (hmem z).mp hz), List.count_eq_zero.mpr hz]

end Cslib.BitString
