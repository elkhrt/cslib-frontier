/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.UniformlySparse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oblivious Simulation of Symmetric Alternation via Uniformly-Sparse Extensions

This module proves that any language in `S₂TIME[t]` admitting a `t`-uniformly-sparse extension
belongs to `O₂TIME[t²]`, using length-encoded certificate budgets and two single-pass streaming
folds, together with the polynomial collapse `S₂P` to `O₂P` and the exponential equivalence
`S₂E = O₂E`, all under standard Lean axioms.

## Main results

* `CslibFrontier.Complexity.O2TIME_sq_of_S2TIME_of_uniformlySparseExtension`: if `L ∈ S₂TIME[t]` has
  a `t`-uniformly-sparse extension, then `L ∈ O₂TIME[t²]`.
* `CslibFrontier.Complexity.O2P_of_S2P_of_uniformlySparseExtension`: if `L ∈ S₂P` has a uniformly-
  sparse extension, then `L ∈ O₂P`.
* `CslibFrontier.Complexity.S2E_eq_O2E`: `S₂E = O₂E`.
-/

namespace CslibFrontier.Complexity

open Cslib Cslib.Complexity Filter Turing Turing.MultiTapeTM

public section

/-! ### Length-encoded `(B, L₀)` decoding in linear time -/

private def decodeBT : Transducer Bool (Fin 7) where
  q₀ := 0
  step q _ := match q with
    | 0 => (1, [])
    | 1 => (2, [])
    | 2 => (3, [])
    | 3 => (4, [])
    | 4 => (5, [])
    | 5 => (6, [])
    | 6 => (5, [false])
  final _ := [true]
  length_step_le q _ := by fin_cases q <;> simp
  length_final_le _ := by simp

private lemma decodeBT_run_nil (q : Fin 7) : decodeBT.run q [] = [true] := by
  rw [Transducer.run_nil]; rfl

private lemma decodeBT_run_five (u : List Bool) :
    decodeBT.run 5 u = List.replicate (u.length / 2) false ++ [true] ∧
    decodeBT.run 6 u = List.replicate ((u.length + 1) / 2) false ++ [true] := by
  induction u with
  | nil =>
    exact ⟨decodeBT_run_nil 5, decodeBT_run_nil 6⟩
  | cons b u ih =>
    rcases ih with ⟨ih5, ih6⟩
    constructor
    · rw [Transducer.run_cons]
      have hst : decodeBT.step 5 b = (6, []) := rfl
      rw [hst, List.nil_append, ih6]
      simp [List.length_cons]
    · rw [Transducer.run_cons]
      have hst : decodeBT.step 6 b = (5, [false]) := rfl
      rw [hst, List.singleton_append, ih5]
      have hdiv : (u.length + 1 + 1) / 2 = u.length / 2 + 1 := by omega
      simp [List.length_cons, hdiv, List.replicate_succ]

private lemma decodeBT_run_zero (u : List Bool) :
    decodeBT.run 0 u = List.replicate ((u.length - 5) / 2) false ++ [true] := by
  have hs : ∀ (b : Bool), decodeBT.step 0 b = (1, []) ∧ decodeBT.step 1 b = (2, []) ∧
      decodeBT.step 2 b = (3, []) ∧ decodeBT.step 3 b = (4, []) ∧ decodeBT.step 4 b = (5, []) :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases u with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest⟩⟩⟩⟩⟩
  · exact decodeBT_run_nil 0
  · simp [Transducer.run_cons, decodeBT]
  · simp [Transducer.run_cons, decodeBT]
  · simp [Transducer.run_cons, decodeBT]
  · simp [Transducer.run_cons, decodeBT]
  · simp only [Transducer.run_cons, hs, List.nil_append, (decodeBT_run_five rest).1,
      List.length_cons]
    congr 2

private lemma encNat_two_pow (r : ℕ) : encNat (2 ^ r) = List.replicate r false ++ [true] := by
  induction r with
  | zero => simp [encNat_apply]
  | succ r ih =>
    simp only [encNat_apply, pow_succ', List.replicate_succ, List.cons_append] at ih ⊢
    rw [Nat.bit0_bits (2 ^ r) (by positivity), ih]

private lemma length_bits_eq_log_add_one : ∀ m : ℕ, 0 < m → m.bits.length = Nat.log 2 m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk : 0 < k := by omega
      have hbits : (2 * k).bits = false :: k.bits := Nat.bit0_bits k hk.ne'
      have hlog : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
        rw [mul_comm]; exact Nat.log_mul_base (by decide) hk.ne'
      rw [hbits, List.length_cons, ih k (by omega) hk, hlog]
    · have hbits : (2 * k + 1).bits = true :: k.bits := Nat.bit1_bits k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hlog : Nat.log 2 (2 * k + 1) = Nat.log 2 k + 1 := by
          rw [Nat.log_eq_iff (by norm_num)]
          have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk.ne'
          have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
          rw [pow_succ', pow_succ']
          omega
        rw [hbits, List.length_cons, ih k (by omega) hk, hlog]

private def decodeB (w : List Bool) : ℕ :=
  2 ^ (((encNat w.length).length - 5) / 2)

private def decodeL0 (w : List Bool) : ℕ :=
  (stripTrailingFalse (encNat w.length).dropLast).foldr Nat.bit 0

private lemma one_le_decodeB (w : List Bool) : 1 ≤ decodeB w :=
  Nat.one_le_two_pow

private lemma decodeB_sq_le (w : List Bool) : decodeB w ^ 2 ≤ w.length + 1 := by
  unfold decodeB
  set L := (encNat w.length).length
  set r := (L - 5) / 2
  by_cases hL : L ≤ 5
  · have hr : r = 0 := by omega
    rw [hr]; simp
  · have hpos : 0 < w.length := by
      rcases hlen : w.length with _ | m
      · simp [L, hlen, encNat_apply] at hL
      · omega
    have hbits_len : L = Nat.log 2 w.length + 1 :=
      length_bits_eq_log_add_one w.length hpos
    have h2pow : 2 ^ (L - 1) ≤ w.length := by
      rw [hbits_len, Nat.add_sub_cancel]
      exact Nat.pow_log_le_self 2 hpos.ne'
    have hexp : 2 * r ≤ L - 1 := by omega
    calc (2 ^ r) ^ 2 = 2 ^ (2 * r) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ w.length := h2pow
      _ ≤ w.length + 1 := Nat.le_succ _

private lemma decodeL0_le (w : List Bool) : decodeL0 w ≤ w.length := by
  have hstrip : ∀ u : List Bool, (stripTrailingFalse u).foldr Nat.bit 0 = u.foldr Nat.bit 0 := by
    intro u
    rw [stripTrailingFalse_eq_bits_foldr, Nat.foldr_bit_bits]
  have hdrop : ∀ u : List Bool, u.dropLast.foldr Nat.bit 0 ≤ u.foldr Nat.bit 0 := by
    intro u
    induction u with
    | nil => simp
    | cons b u ih =>
      cases u with
      | nil => simp
      | cons c u =>
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c u)]
        simp only [List.foldr_cons] at ih ⊢
        cases b <;> simp <;> omega
  calc decodeL0 w = (encNat w.length).dropLast.foldr Nat.bit 0 := hstrip _
    _ ≤ (encNat w.length).foldr Nat.bit 0 := hdrop _
    _ = w.length := by simp [encNat_apply, Nat.foldr_bit_bits]

private lemma bits_two_pow_add {m a : ℕ} (ha : a < 2 ^ m) :
    (2 ^ m + a).bits = a.bits ++ List.replicate (m - a.bits.length) false ++ [true] := by
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ m ih =>
    rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
    · have hk : k < 2 ^ m := by rw [pow_succ'] at ha; omega
      have h2m : 2 ^ (m + 1) + 2 * k = 2 * (2 ^ m + k) := by rw [pow_succ']; ring
      rw [h2m, Nat.bit0_bits _ (by positivity), ih hk]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [List.replicate_succ]
      · have hkb : (2 * k).bits = false :: k.bits := Nat.bit0_bits k hkpos.ne'
        have hlen : k.bits.length ≤ m := by
          rw [length_bits_eq_log_add_one k hkpos]
          have := Nat.log_lt_of_lt_pow hkpos.ne' hk; omega
        rw [hkb, List.length_cons, List.cons_append, List.cons_append]
        have hsub : m + 1 - (k.bits.length + 1) = m - k.bits.length := by omega
        rw [hsub]
    · have hk : k < 2 ^ m := by rw [pow_succ'] at ha; omega
      have h2m : 2 ^ (m + 1) + (2 * k + 1) = 2 * (2 ^ m + k) + 1 := by rw [pow_succ']; ring
      rw [h2m, Nat.bit1_bits, ih hk, Nat.bit1_bits, List.length_cons, List.cons_append,
        List.cons_append]
      have hlen : k.bits.length ≤ m := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · rw [length_bits_eq_log_add_one k hkpos]
          have := Nat.log_lt_of_lt_pow hkpos.ne' hk; omega
      have hsub : m + 1 - (k.bits.length + 1) = m - k.bits.length := by omega
      rw [hsub]

private lemma decodeBL0_exact {k L₀ : ℕ} {w : List Bool} (hk : 1 ≤ k) (hL₀ : L₀ < 2 ^ k)
    (hw : w.length = 2 ^ (2 * k + 4) + L₀) :
    decodeB w = 2 ^ k ∧ decodeL0 w = L₀ := by
  have hlt : L₀ < 2 ^ (2 * k + 4) :=
    hL₀.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hbits : encNat w.length =
      L₀.bits ++ List.replicate (2 * k + 4 - L₀.bits.length) false ++ [true] := by
    rw [encNat_apply, hw, bits_two_pow_add hlt]
  have hlen_L0 : L₀.bits.length ≤ 2 * k + 4 := by
    rcases L₀ with _ | m
    · simp
    · rw [length_bits_eq_log_add_one (m + 1) (Nat.succ_pos m)]
      have := Nat.log_lt_of_lt_pow (by omega : m + 1 ≠ 0) hlt
      omega
  have hlen_enc : (encNat w.length).length = 2 * k + 5 := by
    rw [hbits]
    simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega
  constructor
  · simp only [decodeB, hlen_enc]
    have : (2 * k + 5 - 5) / 2 = k := by omega
    rw [this]
  · simp only [decodeL0, hbits, List.dropLast_concat]
    rw [stripTrailingFalse_eq_bits_foldr, Nat.foldr_bit_bits]
    have hfold_rep : ∀ (u : List Bool) (r : ℕ),
        (u ++ List.replicate r false).foldr Nat.bit 0 = u.foldr Nat.bit 0 := by
      intro u r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [List.replicate_succ', ← List.append_assoc, List.foldr_append]
        simp only [List.foldr_cons, List.foldr_nil, Nat.bit_false, mul_zero]
        exact ih
    rw [hfold_rep, Nat.foldr_bit_bits]

private theorem computableInO_decodeB :
    ComputableInO decodeB encBits encNat List.length List.length := by
  have hT : ComputableInO (fun m : ℕ => 2 ^ (((encNat m).length - 5) / 2)) encNat encNat
      (fun m => (encNat m).length) (fun m => (encNat m).length) :=
    ComputableInO.of_bounds
      (decodeBT.computableInTimeAndSpace fun m => by
        rw [encNat_two_pow]
        change _ = decodeBT.run 0 (encNat m)
        rw [decodeBT_run_zero]) 8
      (fun m => by simp; omega) (fun _ => Nat.zero_le _)
      (fun m => by
        rw [encNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
        omega)
  refine (hT.comp ComputableInO.lengthNat).mono 4 (fun w => ?_) (fun w => ?_) <;>
    · have := Universal.length_encNat_le w.length; omega

private lemma dropLast_eq_rev_tail_rev (l : List Bool) : l.dropLast = l.reverse.tail.reverse := by
  rw [List.tail_reverse, List.reverse_reverse]

private theorem computableInO_decodeL0 :
    ComputableInO decodeL0 encBits encNat List.length List.length := by
  have hrev : ComputableInO List.reverse encBits encBits List.length List.length :=
    ComputableInO.of_bounds ComputableInTimeAndSpace.reverse_bits 4
      (fun _ => by omega) (fun _ => Nat.zero_le _) (fun l => by simp; omega)
  have htail : ComputableInO (List.tail (α := Bool)) encBits encBits List.length List.length :=
    ComputableInO.of_linear (ComputableInDegree.of_tail fun _ => rfl)
  have hdropLast : ComputableInO (List.dropLast (α := Bool)) encBits encBits
      List.length List.length := by
    have h1 := (hrev.comp (htail.comp hrev)).of_enc_eq (g := List.dropLast) (encC := encBits)
      fun l => by simp only [Function.comp_apply, encBits_apply, dropLast_eq_rev_tail_rev]
    refine h1.mono 4 (fun l => ?_) (fun l => ?_) <;>
      · simp only [Function.comp_apply, List.length_reverse]
        have : l.reverse.tail.length ≤ l.reverse.length := by cases l.reverse <;> simp
        simp only [List.length_reverse] at this; omega
  have hstrip : ComputableInO
      (fun m : ℕ => (stripTrailingFalse (encNat m).dropLast).foldr Nat.bit 0)
      encNat encNat (fun m => (encNat m).length) (fun m => (encNat m).length) := by
    have h1 := (computableInO_stripTrailingFalse.comp hdropLast).of_encIn_eq (encD := encNat)
      (fun m => encNat m) (fun _ => rfl)
    refine (h1.of_enc_eq
      (g := fun m : ℕ => (stripTrailingFalse (encNat m).dropLast).foldr Nat.bit 0)
      (encC := encNat) fun m => by
        simp only [Function.comp_apply, encBits_apply, encNat_apply,
          stripTrailingFalse_eq_bits_foldr, Nat.foldr_bit_bits]).mono 4
      (fun m => by simp only [Function.comp_apply, List.length_dropLast]; omega)
      (fun m => by simp only [Function.comp_apply, List.length_dropLast]; omega)
  refine (hstrip.comp ComputableInO.lengthNat).mono 4 (fun w => ?_) (fun w => ?_) <;>
    · have := Universal.length_encNat_le w.length; omega

/-! ### Streaming Pass 1 (table lookup) and Pass 2 (adversary scan) -/

private lemma sum_getElem_length_le_encList (l : List (List Bool)) :
    ∑ j ∈ Finset.range l.length, l[j]!.length ≤ (encList encBits l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', encList_cons, List.length_append, length_frame]
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, encBits_apply]
    omega

private abbrev LookupState := (List Bool × ℕ) × (Bool × List Bool)

private abbrev encLookupState : LookupState ↪ List Bool :=
  encPair (encPair encBits encNat) (encPair encBool encBits)

private def lookupStep (p : LookupState × List Bool) : LookupState :=
  if p.1.2.1 then p.1
  else if decide (extractFirstFramed p.2 = p.1.1.1) &&
      decide ((dropFirstFramed p.2).length = p.1.1.2) then
    (p.1.1, (true, dropFirstFramed p.2))
  else p.1

private lemma lookupStep_fst (st : LookupState) (e : List Bool) :
    (lookupStep (st, e)).1 = st.1 := by
  unfold lookupStep
  split_ifs <;> rfl

private lemma lookupFold_spec (x : List Bool) (L₀ : ℕ) (entries : List (List Bool)) :
    let res := (entries.foldl (fun s e => lookupStep (s, e)) ((x, L₀), (false, []))).2
    (res.1 = true → res.2.length = L₀ ∧
      ∃ e ∈ entries, extractFirstFramed e = x ∧ dropFirstFramed e = res.2) ∧
    (∀ e ∈ entries, extractFirstFramed e = x → (dropFirstFramed e).length = L₀ → res.1 = true) := by
  have hgen : ∀ (es : List (List Bool)) (st : LookupState),
      st.1 = (x, L₀) →
      (st.2.1 = true → st.2.2.length = L₀) →
      let st' := es.foldl (fun s e => lookupStep (s, e)) st
      st'.1 = (x, L₀) ∧
      (st.2.1 = true → st' = st) ∧
      (st'.2.1 = true → st'.2.2.length = L₀ ∧
        (st.2.1 = true ∨ ∃ e ∈ es, extractFirstFramed e = x ∧ dropFirstFramed e = st'.2.2)) ∧
      (∀ e ∈ es, extractFirstFramed e = x → (dropFirstFramed e).length = L₀ → st'.2.1 = true) := by
    intro es
    induction es with
    | nil =>
      intro st h1 hlen
      exact ⟨h1, fun _ => rfl, fun ht => ⟨hlen ht, Or.inl ht⟩, fun _ he => nomatch he⟩
    | cons e es ih =>
      intro st h1 hlen
      have hstep1 : (lookupStep (st, e)).1 = (x, L₀) := by rw [lookupStep_fst, h1]
      have hstepLen : (lookupStep (st, e)).2.1 = true → (lookupStep (st, e)).2.2.length = L₀ := by
        unfold lookupStep
        split_ifs with ha hb
        · exact hlen
        · intro _; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; rw [hb.2, h1]
        · exact hlen
      obtain ⟨hA, hB, hC, hD⟩ := ih (lookupStep (st, e)) hstep1 hstepLen
      refine ⟨hA, fun ht => ?_, fun ht => ?_, fun e' he' hux hvx => ?_⟩
      · have hstEq : lookupStep (st, e) = st := by simp [lookupStep, ht]
        simp only [List.foldl_cons]
        have hB' := hB (by rw [hstEq]; exact ht)
        rw [hstEq] at hB' ⊢
        exact hB'
      · obtain ⟨hL, hOr⟩ := hC ht
        refine ⟨hL, ?_⟩
        rcases hOr with hst2 | ⟨e', he', hu', hv'⟩
        · unfold lookupStep at hst2
          split_ifs at hst2 with ha hb
          · exact Or.inl ha
          · have ha' : st.2.1 ≠ true := ha
            have hstEq : lookupStep (st, e) = (st.1, (true, dropFirstFramed e)) := by
              simp [lookupStep, ha', hb]
            have hkeep := hB (by simp [hstEq])
            simp only [List.foldl_cons]
            rw [hkeep, hstEq]
            simp only [Bool.and_eq_true, decide_eq_true_eq, h1] at hb
            exact Or.inr ⟨e, List.mem_cons_self .., hb.1, rfl⟩
          · exact Or.inl hst2
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', hu', hv'⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · by_cases ha : st.2.1 = true
          · have hstEq : lookupStep (st, e') = st := by simp [lookupStep, ha]
            have hkeep := hB (by rw [hstEq]; exact ha)
            simp only [List.foldl_cons]
            rw [hkeep, hstEq]; exact ha
          · have hb : (decide (extractFirstFramed e' = st.1.1) &&
                decide ((dropFirstFramed e').length = st.1.2)) = true := by
              simp [h1, hux, hvx]
            have hstEq : lookupStep (st, e') = (st.1, (true, dropFirstFramed e')) := by
              simp [lookupStep, ha, hb]
            have hkeep := hB (by simp [hstEq])
            simp only [List.foldl_cons]
            rw [hkeep, hstEq]
        · exact hD e' he' hux hvx
  obtain ⟨_, _, hC, hD⟩ := hgen entries ((x, L₀), (false, [])) rfl (fun h => Bool.noConfusion h)
  refine ⟨fun ht => ?_, hD⟩
  obtain ⟨hL, hOr⟩ := hC ht
  rcases hOr with hbad | hex
  · exact Bool.noConfusion hbad
  · exact ⟨hL, hex⟩

private theorem computableInO_lookupStep :
    ComputableInO lookupStep (encPair encLookupState encBits) encLookupState
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) := by
  have hst := ComputableInO.fst encLookupState encBits
  have he := ComputableInO.snd encLookupState encBits
  have hfnd : ComputableInO (fun p : LookupState × List Bool => p.1.2.1)
      (encPair encLookupState encBits) encBool
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (((ComputableInO.fst encBool encBits).comp_linear
      (ComputableInO.snd (encPair encBits encNat) (encPair encBool encBits))).comp_linear
        hst).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hst1 : ComputableInO (fun p : LookupState × List Bool => p.1.1)
      (encPair encLookupState encBits) (encPair encBits encNat)
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    ((ComputableInO.fst (encPair encBits encNat) (encPair encBool encBits)).comp_linear hst).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hx := (ComputableInO.fst encBits encNat).comp_linear hst1
  have hL0 := (ComputableInO.snd encBits encNat).comp_linear hst1
  have hu : ComputableInO (fun p : LookupState × List Bool => extractFirstFramed p.2)
      (encPair encLookupState encBits) encBits
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (computableInO_extractFirstFramed.comp he).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hv : ComputableInO (fun p : LookupState × List Bool => dropFirstFramed p.2)
      (encPair encLookupState encBits) encBits
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (computableInO_dropFirstFramed.comp he).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have heqU : ComputableInO (fun p : LookupState × List Bool =>
      decide (extractFirstFramed p.2 = p.1.1.1))
      (encPair encLookupState encBits) encBool
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (computableInO_eqWords_linear.comp (hu.prod hx)).mono 6
      (fun p => by
        have h1 := length_extractFirstFramed_le p.2
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega)
      (fun p => by
        have h1 := length_extractFirstFramed_le p.2
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega)
  have heqV : ComputableInO (fun p : LookupState × List Bool =>
      decide ((dropFirstFramed p.2).length = p.1.1.2))
      (encPair encLookupState encBits) encBool
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    ((computableInO_eq_linear encNat).comp ((ComputableInO.lengthNat.comp hv).prod hL0)).mono 8
      (fun p => by
        have h1 := length_dropFirstFramed_le p.2
        have h2 := Universal.length_encNat_le (dropFirstFramed p.2).length
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega)
      (fun p => by
        have h1 := length_dropFirstFramed_le p.2
        have h2 := Universal.length_encNat_le (dropFirstFramed p.2).length
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega)
  have hand : ComputableInO (fun b : Bool × Bool => b.1 && b.2) (encPair encBool encBool) encBool
      (fun b => (encPair encBool encBool b).length) (fun b => (encPair encBool encBool b).length) :=
    ComputableInO.of_linear (ComputableInDegree.of_finite (fun b : Bool × Bool => b.1 && b.2))
  have hcond : ComputableInO
      (fun p : LookupState × List Bool =>
        decide (extractFirstFramed p.2 = p.1.1.1) &&
          decide ((dropFirstFramed p.2).length = p.1.1.2))
      (encPair encLookupState encBits) encBool
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (hand.comp_linear (heqU.prod heqV)).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hnew : ComputableInO
      (fun p : LookupState × List Bool => (p.1.1, (true, dropFirstFramed p.2)))
      (encPair encLookupState encBits) encLookupState
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (hst1.prod ((ComputableInO.constZero true).prod hv)).mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hst' : ComputableInO (fun p : LookupState × List Bool => p.1)
      (encPair encLookupState encBits) encLookupState
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    hst.mono 4
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
      (fun p => by simp only [length_encPair, encBits_apply]; omega)
  have hinner : ComputableInO
      (fun p : LookupState × List Bool =>
        if (decide (extractFirstFramed p.2 = p.1.1.1) &&
            decide ((dropFirstFramed p.2).length = p.1.1.2)) = true
        then (p.1.1, (true, dropFirstFramed p.2)) else p.1)
      (encPair encLookupState encBits) encLookupState
      (fun p => (encLookupState p.1).length + p.2.length)
      (fun p => (encLookupState p.1).length + p.2.length) :=
    (hcond.ite hnew hst').mono 4 (fun _ => by split_ifs <;> omega)
      (fun _ => by split_ifs <;> omega)
  refine (hfnd.ite hst' hinner).mono 4
    (fun _ => by split_ifs <;> omega) (fun _ => by split_ifs <;> omega)

private theorem computableInO_lookupTable :
    ComputableInO (fun p : (List Bool × ℕ) × List (List Bool) =>
        (p.2.foldl (fun s e => lookupStep (s, e)) (p.1, (false, []))).2)
      (encPair (encPair encBits encNat) (encList encBits)) (encPair encBool encBits)
      (fun p => (encPair (encPair encBits encNat) (encList encBits) p).length +
        (p.2.length + 1) * (p.1.1.length + p.1.2 + 1))
      (fun p => (encPair (encPair encBits encNat) (encList encBits) p).length +
        p.1.1.length + p.1.2 + 1) := by
  let g : LookupState × List (List Bool) → Bool × List Bool :=
    fun q => (q.2.foldl (fun s e => lookupStep (s, e)) q.1).2
  have hinit : ComputableInO
      (fun p : (List Bool × ℕ) × List (List Bool) => ((p.1, (false, [])), p.2))
      (encPair (encPair encBits encNat) (encList encBits))
      (encPair encLookupState (encList encBits))
      (fun p => (encPair (encPair encBits encNat) (encList encBits) p).length)
      (fun p => (encPair (encPair encBits encNat) (encList encBits) p).length) := by
    have hp1 := ComputableInO.fst (encPair encBits encNat) (encList encBits)
    have hp2 := ComputableInO.snd (encPair encBits encNat) (encList encBits)
    have hc0 := ComputableInO.constZero
      (encIn := encPair (encPair encBits encNat) (encList encBits))
      (encMid := encPair encBool encBits) (false, ([] : List Bool))
    exact ((hp1.prod hc0).prod hp2).mono 4 (fun _ => by omega) (fun _ => by omega)
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO computableInO_lookupStep
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ := Internal.NormalForm.inO
    (ComputableInO.constZero (encIn := encPair encLookupState encBits) (encMid := encUnit) ())
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ := Internal.NormalForm.inO
    (ComputableInO.snd (encPair encBits encNat) (encPair encBool encBits))
  let S := fun (q : LookupState × List (List Bool)) =>
    4 * q.1.1.1.length + 4 * (encNat q.1.1.2).length + 2 * max q.1.1.2 q.1.2.2.length + 12
  have hst_bound : ∀ (q : LookupState × List (List Bool)) (j : ℕ),
      (encLookupState (streamState q.1 lookupStep q.2 j)).length ≤ S q := by
    intro q j
    have haux : ∀ (l : List (List Bool)) (s : LookupState),
        (l.foldl (fun a e => lookupStep (a, e)) s).1 = s.1 ∧
        (l.foldl (fun a e => lookupStep (a, e)) s).2.2.length ≤ max s.1.2 s.2.2.length := by
      intro l
      induction l with
      | nil => intro s; exact ⟨rfl, le_max_right _ _⟩
      | cons e l ihl =>
        intro s
        have hs1 : (lookupStep (s, e)).1 = s.1 := lookupStep_fst s e
        have hs2 : (lookupStep (s, e)).2.2.length ≤ max s.1.2 s.2.2.length := by
          unfold lookupStep
          split_ifs with h1 h2
          · exact le_max_right _ _
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
            rw [h2.2]; exact le_max_left _ _
          · exact le_max_right _ _
        obtain ⟨hA, hB⟩ := ihl (lookupStep (s, e))
        refine ⟨hA.trans hs1, hB.trans ?_⟩
        rw [hs1]; exact max_le (le_max_left _ _) hs2
    obtain ⟨hA, hB⟩ := haux (q.2.take j) q.1
    rw [streamState]
    simp only [encLookupState, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
      hA, S]
    omega
  let D := cN + cE + cF + 4
  obtain ⟨c, ⟨kC, SC, hfinC, tmC, htmC⟩⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := g) (encIn := encPair encLookupState (encList encBits))
    (encOut := encPair encBool encBits) (encA := encBits) (encS := encLookupState)
    (encE := encUnit) (encF := encPair encBool encBits)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame a) (fun a => frame_ne_nil a)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader a rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun q => by
      have hemit : ∀ (s : LookupState) (l : List (List Bool)),
          streamEmit lookupStep (fun _ => encUnit ()) s l = [] := by
        intro s l
        induction l generalizing s with
        | nil => rfl
        | cons e l ihl => exact ihl _
      rw [hemit, List.nil_append]
      simp only [g, streamState, List.take_length])
    (roundCost := fun q j => 4 * D * (S q + q.2[j]!.length + 1))
    (sMax := fun q => 4 * D * (S q + (encList encBits q.2).length + 1))
    (lMax := fun q => S q + (encList encBits q.2).length)
    (fun q j hj => by
      have h0 := hst_bound q j
      have h1 := hst_bound q (j + 1)
      have hpair : (encPair encLookupState encBits
          (streamState q.1 lookupStep q.2 j, q.2[j])).length =
          2 * (encLookupState (streamState q.1 lookupStep q.2 j)).length + 1 + q.2[j].length := by
        simp [encBits_apply]
      have hget : q.2[j]! = q.2[j] := by simp [hj]
      rw [hget, hpair]
      simp only [encBits_apply, D]
      nlinarith)
    (fun q j hj => by
      have h0 := hst_bound q j
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha
      simp only [D]
      nlinarith)
    (fun q j _ => (hst_bound q j).trans (Nat.le_add_right _ _))
    (fun q j hj => by
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha ⊢
      omega)
  have hfoldO : ComputableInO g (encPair encLookupState (encList encBits))
      (encPair encBool encBits)
      (fun q => (encPair encLookupState (encList encBits) q).length +
        (q.2.length + 1) * (S q + 1))
      (fun q => (encPair encLookupState (encList encBits) q).length + S q + 1) := by
    refine ComputableInO.of_bounds
      ⟨kC, SC, hfinC, tmC, fun q => (htmC q).computesInTimeAndSpace⟩
      (c * (12 * D + 10) + 1) (fun q => ?_) (fun q => ?_) (fun q => ?_)
    · have hstF := hst_bound q q.2.length
      have hlist : (encList encBits q.2).length ≤
          (encPair encLookupState (encList encBits) q).length := by simp
      have hsum : ∑ j ∈ Finset.range q.2.length, 4 * D * (S q + q.2[j]!.length + 1) ≤
          4 * D * (q.2.length * (S q + 1) + (encList encBits q.2).length) := by
        rw [← Finset.mul_sum]
        refine Nat.mul_le_mul_left (4 * D) ?_
        calc ∑ j ∈ Finset.range q.2.length, (S q + q.2[j]!.length + 1)
            = (∑ _ ∈ Finset.range q.2.length, (S q + 1)) +
              (∑ j ∈ Finset.range q.2.length, q.2[j]!.length) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun _ _ => by omega
          _ ≤ q.2.length * (S q + 1) + (encList encBits q.2).length := by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
                exact Nat.add_le_add_left (sum_getElem_length_le_encList q.2) _
      set E := (encPair encLookupState (encList encBits) q).length
      set ProdTerm := (q.2.length + 1) * (S q + 1)
      have hSqP : S q ≤ ProdTerm := by dsimp [ProdTerm]; nlinarith
      have hqP : q.2.length * (S q + 1) ≤ ProdTerm := by dsimp [ProdTerm]; nlinarith
      have hcf : cF * ((encLookupState (streamState q.1 lookupStep q.2 q.2.length)).length + 1) ≤
          D * (S q + 1) := by
        have : cF ≤ D := by dsimp [D]; omega
        exact Nat.mul_le_mul this (Nat.add_le_add_right hstF 1)
      have hinner : cF * ((encLookupState (streamState q.1 lookupStep q.2
          q.2.length)).length + 1) + E +
          (∑ j ∈ Finset.range q.2.length, 4 * D * (S q + q.2[j]!.length + 1)) +
          (S q + (encList encBits q.2).length) + 1 ≤ (12 * D + 10) * (E + ProdTerm + 1) := by
        nlinarith
      have hmul := Nat.mul_le_mul_left c hinner
      rw [← Nat.mul_assoc] at hmul
      exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · have hstF := hst_bound q q.2.length
      have hlist : (encList encBits q.2).length ≤
          (encPair encLookupState (encList encBits) q).length := by simp
      set E := (encPair encLookupState (encList encBits) q).length
      have hcf : cF * ((encLookupState (streamState q.1 lookupStep q.2 q.2.length)).length + 1) ≤
          D * (S q + 1) := by
        have : cF ≤ D := by dsimp [D]; omega
        exact Nat.mul_le_mul this (Nat.add_le_add_right hstF 1)
      have hinner : cF * ((encLookupState (streamState q.1 lookupStep q.2
          q.2.length)).length + 1) + 4 * D * (S q + (encList encBits q.2).length + 1) +
          (S q + (encList encBits q.2).length) + 1 ≤ (12 * D + 10) * (E + S q + 1 + 1) := by
        nlinarith
      have hmul := Nat.mul_le_mul_left c hinner
      rw [← Nat.mul_assoc] at hmul
      exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · have hstF := hst_bound q q.2.length
      have hout : (encPair encBool encBits (g q)).length ≤
          (encLookupState (streamState q.1 lookupStep q.2 q.2.length)).length := by
        simp [g, streamState, encLookupState]
      have h1 : S q ≤ (c * (12 * D + 10) + 1) *
          ((encPair encLookupState (encList encBits) q).length + S q + 1 + 1) :=
        (by omega : S q ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      omega
  refine (hfoldO.comp hinit).mono 32 (fun p => ?_) (fun p => ?_)
  · simp only [S, encLookupState, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton, List.length_nil, Nat.max_zero]
    have hL := Universal.length_encNat_le p.1.2
    have hS_le : 4 * p.1.1.length + 4 * (encNat p.1.2).length + 2 * p.1.2 + 12 + 1 ≤
        16 * (p.1.1.length + p.1.2 + 1) := by omega
    have hmul : (p.2.length + 1) *
        (4 * p.1.1.length + 4 * (encNat p.1.2).length + 2 * p.1.2 + 12 + 1) ≤
        16 * ((p.2.length + 1) * (p.1.1.length + p.1.2 + 1)) := by
      calc _ ≤ (p.2.length + 1) * (16 * (p.1.1.length + p.1.2 + 1)) :=
            Nat.mul_le_mul_left _ hS_le
        _ = _ := by ring
    omega
  · simp only [S, encLookupState, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton, List.length_nil, Nat.max_zero]
    have hL := Universal.length_encNat_le p.1.2
    omega

private abbrev CheckState := (List Bool × List Bool) × (ℕ × Bool)

private abbrev encCheckState : CheckState ↪ List Bool :=
  encPair (encPair encBits encBits) (encPair encNat encBool)

private def checkStep (P : List Bool × List Bool × List Bool → Bool)
    (p : CheckState × List Bool) : CheckState :=
  if p.1.2.2 && decide (p.2.length = p.1.2.1) then (p.1.1, (p.1.2.1, P (p.1.1.1, p.1.1.2, p.2)))
  else p.1

private lemma checkStep_const (P : List Bool × List Bool × List Bool → Bool)
    (st : CheckState) (z : List Bool) :
    (checkStep P (st, z)).1 = st.1 ∧ (checkStep P (st, z)).2.1 = st.2.1 := by
  unfold checkStep
  split_ifs <;> exact ⟨rfl, rfl⟩

private lemma checkFold_eq_true_iff (P : List Bool × List Bool × List Bool → Bool)
    (x y : List Bool) (L₀ : ℕ) (zs : List (List Bool)) :
    (zs.foldl (fun s z => checkStep P (s, z)) ((x, y), (L₀, true))).2.2 = true ↔
      ∀ z ∈ zs, z.length = L₀ → P (x, y, z) = true := by
  have hgen : ∀ (l : List (List Bool)) (b : Bool),
      (l.foldl (fun s z => checkStep P (s, z)) ((x, y), (L₀, b))).2.2 = true ↔
        (b = true ∧ ∀ z ∈ l, z.length = L₀ → P (x, y, z) = true) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons z l ih =>
      intro b
      rw [List.foldl_cons]
      by_cases hb : b = true
      · subst hb
        by_cases hz : z.length = L₀
        · have hst : checkStep P (((x, y), (L₀, true)), z) = ((x, y), (L₀, P (x, y, z))) := by
            simp [checkStep, hz]
          rw [hst, ih]
          constructor
          · rintro ⟨hPz, hall⟩
            refine ⟨rfl, fun z' hz' hlen => ?_⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact hPz
            · exact hall z' hz' hlen
          · rintro ⟨_, hall⟩
            exact ⟨hall z (List.mem_cons_self ..) hz,
              fun z' hz' hlen => hall z' (List.mem_cons_of_mem _ hz') hlen⟩
        · have hst : checkStep P (((x, y), (L₀, true)), z) = ((x, y), (L₀, true)) := by
            simp [checkStep, hz]
          rw [hst, ih]
          constructor
          · rintro ⟨_, hall⟩
            refine ⟨rfl, fun z' hz' hlen => ?_⟩
            rcases List.mem_cons.mp hz' with rfl | hz'
            · exact absurd hlen hz
            · exact hall z' hz' hlen
          · rintro ⟨_, hall⟩
            exact ⟨rfl, fun z' hz' hlen => hall z' (List.mem_cons_of_mem _ hz') hlen⟩
      · have hbf : b = false := Bool.eq_false_iff.mpr hb
        subst hbf
        have hst : checkStep P (((x, y), (L₀, false)), z) = ((x, y), (L₀, false)) := by
          simp [checkStep]
        rw [hst, ih]
        simp
  simpa using hgen zs true

private theorem computableInO_checkAllZ {t : ℕ → ℕ}
    {P : List Bool × List Bool × List Bool → Bool}
    (hP : ComputableInO P encTripleBits encBool
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)) :
    ComputableInO
      (fun q : ((List Bool × List Bool) × ℕ) × List (List Bool) =>
        (q.2.foldl (fun s z => checkStep P (s, z)) (q.1.1, (q.1.2, true))).2.2)
      (encPair (encPair (encPair encBits encBits) encNat) (encList encBits)) encBool
      (fun q => (encPair (encPair (encPair encBits encBits) encNat) (encList encBits) q).length +
        (q.2.length + 1) * (q.1.1.1.length + t q.1.1.1.length + q.1.1.2.length + q.1.2 + 1))
      (fun q => (encPair (encPair (encPair encBits encBits) encNat) (encList encBits) q).length +
        t q.1.1.1.length + q.1.2 + 1) := by
  have hstepO : ComputableInO (checkStep P) (encPair encCheckState encBits) encCheckState
      (fun p => (encCheckState p.1).length + t p.1.1.1.length + p.2.length)
      (fun p => (encCheckState p.1).length + t p.1.1.1.length + p.2.length) := by
    have hst := ComputableInO.fst encCheckState encBits
    have hz := ComputableInO.snd encCheckState encBits
    have hxy :=
      (ComputableInO.fst (encPair encBits encBits) (encPair encNat encBool)).comp_linear hst
    have hLb :=
      (ComputableInO.snd (encPair encBits encBits) (encPair encNat encBool)).comp_linear hst
    have hx := (ComputableInO.fst encBits encBits).comp_linear hxy
    have hy := (ComputableInO.snd encBits encBits).comp_linear hxy
    have hL0 := (ComputableInO.fst encNat encBool).comp_linear hLb
    have hok := (ComputableInO.snd encNat encBool).comp_linear hLb
    have hlenEq := (computableInO_eq_linear encNat).comp
      ((ComputableInO.lengthNat.comp hz).prod hL0)
    have hcond : ComputableInO
        (fun p : CheckState × List Bool => p.1.2.2 && decide (p.2.length = p.1.2.1))
        (encPair encCheckState encBits) encBool
        (fun p => (encCheckState p.1).length + p.2.length)
        (fun p => (encCheckState p.1).length + p.2.length) := by
      refine (ComputableInO.and' hok hlenEq).mono 16 (fun p => ?_) (fun p => ?_) <;>
        · have := Universal.length_encNat_le p.2.length
          simp only [Function.comp_apply, encCheckState, length_encPair, encBits_apply]; omega
    have htrip := hx.prod (hy.prod hz)
    have hP_call := hP.comp htrip
    have hnew := hxy.prod (hL0.prod hP_call)
    refine (hcond.ite hnew hst).mono 16 (fun p => ?_) (fun p => ?_) <;>
      · simp only [Function.comp_apply, encCheckState, length_encPair, encBits_apply]
        split_ifs <;> omega
  obtain ⟨cN, ⟨kN, SN, _, tmN, htmN⟩, -⟩ := Internal.NormalForm.inO hstepO
  obtain ⟨cE, ⟨kE, SE, _, tmE, htmE⟩, -⟩ := Internal.NormalForm.inO
    (ComputableInO.constZero (encIn := encPair encCheckState encBits) (encMid := encUnit) ())
  obtain ⟨cF, ⟨kF, SF, _, tmF, htmF⟩, -⟩ := Internal.NormalForm.inO
    ((ComputableInO.snd encNat encBool).comp_linear
      (ComputableInO.snd (encPair encBits encBits) (encPair encNat encBool)))
  have hst_len : ∀ (q : CheckState × List (List Bool)) (j : ℕ),
      (encCheckState (streamState q.1 (checkStep P) q.2 j)).length =
        (encCheckState q.1).length := by
    intro q j
    have haux : ∀ (l : List (List Bool)) (s : CheckState),
        (l.foldl (fun a z => checkStep P (a, z)) s).1 = s.1 ∧
        (l.foldl (fun a z => checkStep P (a, z)) s).2.1 = s.2.1 := by
      intro l
      induction l with
      | nil => intro s; exact ⟨rfl, rfl⟩
      | cons z l ihl =>
        intro s
        obtain ⟨h1, h2⟩ := checkStep_const P s z
        obtain ⟨hA, hB⟩ := ihl (checkStep P (s, z))
        exact ⟨hA.trans h1, hB.trans h2⟩
    obtain ⟨hA, hB⟩ := haux (q.2.take j) q.1
    rw [streamState]
    simp only [encCheckState, length_encPair, encBits_apply, encBool_apply, List.length_singleton,
      hA, hB]
  have hst_x : ∀ (q : CheckState × List (List Bool)) (j : ℕ),
      (streamState q.1 (checkStep P) q.2 j).1.1 = q.1.1.1 := by
    intro q j
    have haux : ∀ (l : List (List Bool)) (s : CheckState),
        (l.foldl (fun a z => checkStep P (a, z)) s).1 = s.1 := by
      intro l
      induction l with
      | nil => intro s; rfl
      | cons z l ihl => intro s; exact (ihl _).trans (checkStep_const P s z).1
    exact congrArg Prod.fst (haux (q.2.take j) q.1)
  let g : CheckState × List (List Bool) → Bool :=
    fun q => (q.2.foldl (fun s z => checkStep P (s, z)) q.1).2.2
  let D := cN + cE + cF + 4
  obtain ⟨c, ⟨kC, SC, hfinC, tmC, htmC⟩⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := g) (encIn := encPair encCheckState (encList encBits)) (encOut := encBool)
    (encA := encBits) (encS := encCheckState) (encE := encUnit) (encF := encBool)
    Internal.NativeCompiler.frameValueReader
    (fun a => frame a) (fun a => frame_ne_nil a)
    (fun a rest => Internal.NativeCompiler.read_frameValueReader a rest)
    Prod.fst Prod.snd (fun _ => rfl)
    ⟨kN, SN, inferInstance, tmN, htmN⟩
    ⟨kE, SE, inferInstance, tmE, htmE⟩
    ⟨kF, SF, inferInstance, tmF, htmF⟩
    (fun q => by
      have hemit : ∀ (s : CheckState) (l : List (List Bool)),
          streamEmit (checkStep P) (fun _ => encUnit ()) s l = [] := by
        intro s l
        induction l generalizing s with
        | nil => rfl
        | cons z l ihl => exact ihl _
      rw [hemit, List.nil_append]
      simp only [g, streamState, List.take_length, Function.comp_apply])
    (roundCost := fun q j =>
      4 * D * ((encCheckState q.1).length + t q.1.1.1.length + q.2[j]!.length + 1))
    (sMax := fun q =>
      4 * D * ((encCheckState q.1).length + t q.1.1.1.length + (encList encBits q.2).length + 1))
    (lMax := fun q => (encCheckState q.1).length + (encList encBits q.2).length)
    (fun q j hj => by
      have h0 := hst_len q j
      have h1 := hst_len q (j + 1)
      have hx0 := hst_x q j
      have hpair : (encPair encCheckState encBits
          (streamState q.1 (checkStep P) q.2 j, q.2[j])).length =
          2 * (encCheckState (streamState q.1 (checkStep P) q.2 j)).length + 1 + q.2[j].length := by
        simp [encBits_apply]
      have hget : q.2[j]! = q.2[j] := by simp [hj]
      rw [hget, hpair, h0, h1, hx0]
      simp only [encBits_apply, D]
      nlinarith)
    (fun q j hj => by
      have h0 := hst_len q j
      have hx0 := hst_x q j
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha
      rw [h0, hx0]
      simp only [D]
      nlinarith)
    (fun q j _ => by rw [hst_len q j]; exact Nat.le_add_right _ _)
    (fun q j hj => by
      have ha := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [encBits_apply] at ha ⊢
      omega)
  have hfoldO : ComputableInO g (encPair encCheckState (encList encBits)) encBool
      (fun q => (encPair encCheckState (encList encBits) q).length +
        (q.2.length + 1) * ((encCheckState q.1).length + t q.1.1.1.length + 1))
      (fun q => (encPair encCheckState (encList encBits) q).length + t q.1.1.1.length + 1) := by
    refine ComputableInO.of_bounds
      ⟨kC, SC, hfinC, tmC, fun q => (htmC q).computesInTimeAndSpace⟩
      (c * (12 * D + 10) + 1) (fun q => ?_) (fun q => ?_) (fun q => ?_)
    · have hstF := hst_len q q.2.length
      have hlist : (encList encBits q.2).length ≤
          (encPair encCheckState (encList encBits) q).length := by simp
      have hst_le : (encCheckState q.1).length ≤
          (encPair encCheckState (encList encBits) q).length := by
        have := length_encPair (enc₁ := encCheckState) (enc₂ := encList encBits) q; omega
      have hsum : ∑ j ∈ Finset.range q.2.length,
            4 * D * ((encCheckState q.1).length + t q.1.1.1.length + q.2[j]!.length + 1) ≤
          4 * D * (q.2.length * ((encCheckState q.1).length + t q.1.1.1.length + 1) +
            (encList encBits q.2).length) := by
        rw [← Finset.mul_sum]
        refine Nat.mul_le_mul_left (4 * D) ?_
        calc ∑ j ∈ Finset.range q.2.length,
              ((encCheckState q.1).length + t q.1.1.1.length + q.2[j]!.length + 1)
            = (∑ _ ∈ Finset.range q.2.length,
                ((encCheckState q.1).length + t q.1.1.1.length + 1)) +
              (∑ j ∈ Finset.range q.2.length, q.2[j]!.length) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun _ _ => by omega
          _ ≤ q.2.length * ((encCheckState q.1).length + t q.1.1.1.length + 1) +
              (encList encBits q.2).length := by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
                exact Nat.add_le_add_left (sum_getElem_length_le_encList q.2) _
      set E := (encPair encCheckState (encList encBits) q).length
      set ProdTerm := (q.2.length + 1) * ((encCheckState q.1).length + t q.1.1.1.length + 1)
      have hqP : q.2.length * ((encCheckState q.1).length + t q.1.1.1.length + 1) ≤ ProdTerm := by
        dsimp [ProdTerm]; nlinarith
      have hcf : cF * ((encCheckState (streamState q.1 (checkStep P) q.2
          q.2.length)).length + 1) ≤ D * (E + 1) := by
        rw [hstF]
        exact Nat.mul_le_mul (by dsimp [D]; omega) (Nat.add_le_add_right hst_le 1)
      have hinner : cF * ((encCheckState (streamState q.1 (checkStep P) q.2
          q.2.length)).length + 1) + E + (∑ j ∈ Finset.range q.2.length,
            4 * D * ((encCheckState q.1).length + t q.1.1.1.length + q.2[j]!.length + 1)) +
          ((encCheckState q.1).length + (encList encBits q.2).length) + 1 ≤
          (12 * D + 10) * (E + ProdTerm + 1) := by nlinarith
      have hmul := Nat.mul_le_mul_left c hinner
      rw [← Nat.mul_assoc] at hmul
      exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · have hstF := hst_len q q.2.length
      have hlist : (encList encBits q.2).length ≤
          (encPair encCheckState (encList encBits) q).length := by simp
      have hst_le : (encCheckState q.1).length ≤
          (encPair encCheckState (encList encBits) q).length := by
        have := length_encPair (enc₁ := encCheckState) (enc₂ := encList encBits) q; omega
      set E := (encPair encCheckState (encList encBits) q).length
      have hcf : cF * ((encCheckState (streamState q.1 (checkStep P) q.2
          q.2.length)).length + 1) ≤ D * (E + 1) := by
        rw [hstF]
        exact Nat.mul_le_mul (by dsimp [D]; omega) (Nat.add_le_add_right hst_le 1)
      have hinner : cF * ((encCheckState (streamState q.1 (checkStep P) q.2
          q.2.length)).length + 1) +
          4 * D * ((encCheckState q.1).length + t q.1.1.1.length +
            (encList encBits q.2).length + 1) +
          ((encCheckState q.1).length + (encList encBits q.2).length) + 1 ≤
          (12 * D + 10) * (E + t q.1.1.1.length + 1 + 1) := by nlinarith
      have hmul := Nat.mul_le_mul_left c hinner
      rw [← Nat.mul_assoc] at hmul
      exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · simp only [encBool_apply, List.length_singleton]
      exact (by omega : 1 ≤ (encPair encCheckState (encList encBits) q).length +
          t q.1.1.1.length + 1 + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  let encInC := encPair (encPair (encPair encBits encBits) encNat) (encList encBits)
  have hinit : ComputableInO
      (fun q : ((List Bool × List Bool) × ℕ) × List (List Bool) => ((q.1.1, (q.1.2, true)), q.2))
      encInC (encPair encCheckState (encList encBits))
      (fun q => (encInC q).length) (fun q => (encInC q).length) := by
    have hq1 := ComputableInO.fst (encPair (encPair encBits encBits) encNat) (encList encBits)
    have hq2 := ComputableInO.snd (encPair (encPair encBits encBits) encNat) (encList encBits)
    have hxy := (ComputableInO.fst (encPair encBits encBits) encNat).comp_linear hq1
    have hL0 := (ComputableInO.snd (encPair encBits encBits) encNat).comp_linear hq1
    have ht0 := ComputableInO.constZero (encIn := encInC) (encMid := encBool) true
    exact ((hxy.prod (hL0.prod ht0)).prod hq2).mono 4
      (fun _ => by dsimp only [encInC]; omega) (fun _ => by dsimp only [encInC]; omega)
  refine (hfoldO.comp hinit).mono 32 (fun q => ?_) (fun q => ?_)
  · simp only [encInC, encCheckState, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton]
    have hL := Universal.length_encNat_le q.1.2
    have h1 : 2 * (2 * q.1.1.1.length + 1 + q.1.1.2.length) + 1 +
        (2 * (encNat q.1.2).length + 1 + 1) + t q.1.1.1.length + 1 ≤
        8 * (q.1.1.1.length + t q.1.1.1.length + q.1.1.2.length + q.1.2 + 1) := by omega
    have hmul : (q.2.length + 1) * (2 * (2 * q.1.1.1.length + 1 + q.1.1.2.length) + 1 +
        (2 * (encNat q.1.2).length + 1 + 1) + t q.1.1.1.length + 1) ≤
        8 * ((q.2.length + 1) *
          (q.1.1.1.length + t q.1.1.1.length + q.1.1.2.length + q.1.2 + 1)) := by
      calc _ ≤ (q.2.length + 1) *
            (8 * (q.1.1.1.length + t q.1.1.1.length + q.1.1.2.length + q.1.2 + 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    omega
  · simp only [encInC, encCheckState, length_encPair, encBits_apply, encBool_apply,
      List.length_singleton]
    omega

/-! ### Oblivious simulation of `S₂TIME[t]` with a `t`-uniformly-sparse extension -/

private lemma length_encList_bits_le (l : List (List Bool)) (M : ℕ)
    (hM : ∀ w ∈ l, w.length ≤ M) :
    (encList encBits l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
    have ha : a.length ≤ M := hM a (List.mem_cons_self ..)
    have hl := ih fun w hw => hM w (List.mem_cons_of_mem _ hw)
    have : (l.length + 1) * (2 * M + 1) = l.length * (2 * M + 1) + (2 * M + 1) := by ring
    omega

private lemma amgm_prod_bound {B T Y C₀ x L₀ a : ℕ}
    (hBsq : B * B ≤ Y + 1) (hx : x ≤ C₀ * T + C₀) (hLB : L₀ < B) (ha : a ≤ 2) :
    (B + 1) * (x + a * T + a * L₀ + 1) ≤
      (C₀ + 6) * (x + Y + 3 * T ^ 2 + 5) := by
  have hBleY : B ≤ Y + 1 := (Nat.le_mul_self B).trans hBsq
  have hAMGM : B * (T + 1) ≤ Y + 2 * T ^ 2 + 3 := by
    have h1 : B * (T + 1) ≤ B * B + (T + 1) * (T + 1) := by
      rcases le_total B (T + 1) with h | h
      · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
      · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _)
    nlinarith
  have h1 : x + a * T + a * L₀ + 1 ≤ (C₀ + 2) * (T + 1) + 2 * B := by nlinarith
  have h2 : (B + 1) * (x + a * T + a * L₀ + 1) ≤ (B + 1) * ((C₀ + 2) * (T + 1) + 2 * B) :=
    Nat.mul_le_mul_left _ h1
  have h3 : (B + 1) * ((C₀ + 2) * (T + 1) + 2 * B) =
      (C₀ + 2) * (B * (T + 1)) + (C₀ + 2) * (T + 1) + 2 * (B * B) + 2 * B := by ring
  have ht_le : T ≤ T ^ 2 := by nlinarith
  have hmulA : (C₀ + 2) * (B * (T + 1)) ≤ (C₀ + 2) * (Y + 2 * T ^ 2 + 3) :=
    Nat.mul_le_mul_left _ hAMGM
  have hmulB : (C₀ + 2) * (T + 1) ≤ (C₀ + 2) * (T ^ 2 + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

private def o2HeaderOk (F : List Bool → Bool) (q : List Bool × List Bool × List Bool) : Bool :=
  F q.1 && decide (q.2.1.length = q.2.2.length) && decide (decodeL0 q.2.1 < decodeB q.2.1)

private def o2TruncY (q : List Bool × List Bool × List Bool) : List (List Bool) :=
  (parseFramedList (extractFirstFramed q.2.1)).take (decodeB q.2.1)

private def o2TruncZ (q : List Bool × List Bool × List Bool) : List (List Bool) :=
  (parseFramedList (extractFirstFramed q.2.2)).take (decodeB q.2.1)

private def o2LookupRes (q : List Bool × List Bool × List Bool) : Bool × List Bool :=
  ((o2TruncY q).foldl (fun s e => lookupStep (s, e)) ((q.1, decodeL0 q.2.1), (false, []))).2

private def o2SimVerifier (F : List Bool → Bool) (P : List Bool × List Bool × List Bool → Bool)
    (q : List Bool × List Bool × List Bool) : Bool :=
  if o2HeaderOk F q then
    let res := o2LookupRes q
    if res.1 then
      ((o2TruncZ q).foldl (fun s z => checkStep P (s, z))
        ((q.1, res.2), (decodeL0 q.2.1, true))).2.2
    else false
  else false

private theorem computableInO_natLt_linear :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 < p.2)) (encPair encNat encNat) encBool
      (fun p => (encNat p.1).length + (encNat p.2).length)
      (fun p => (encNat p.1).length + (encNat p.2).length) := by
  have hswap := (ComputableInO.snd encNat encNat).prod (ComputableInO.fst encNat encNat)
  have hnotle := ComputableInO.not' (computableInO_natLe_linear.comp hswap)
  refine (ComputableInO.of_enc_eq hnotle (g := fun p : ℕ × ℕ => decide (p.1 < p.2))
    (encC := encBool) fun p => by
      by_cases h : p.1 < p.2 <;> simp [h, Nat.not_le_of_lt, Nat.le_of_not_lt]).mono 8
    (fun p => by simp only [length_encPair]; omega)
    (fun p => by simp only [length_encPair]; omega)

private theorem computableInO_o2SimVerifier {t : ℕ → ℕ} {L' : Language Bool}
    {P : List Bool × List Bool × List Bool → Bool} {C₀ : ℕ}
    (hC₀ : ∀ x : List Bool, x ∈ L' → x.length ≤ C₀ * t x.length + C₀)
    (hF_O : ComputableInO (indicator (L' : Set (List Bool))) encBits encBool
      (fun x => t (encBits x).length) (fun x => t (encBits x).length))
    (hP : ComputableInO P encTripleBits encBool
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)
      (fun p => p.1.length + t p.1.length + p.2.1.length + p.2.2.length)) :
    ComputableInO (o2SimVerifier (indicator (L' : Set (List Bool))) P) encTripleBits encBool
      (fun q => q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length) := by
  let F : List Bool → Bool := indicator (L' : Set (List Bool))
  have hx := ComputableInO.fst encBits (encPair encBits encBits)
  have hyz := ComputableInO.snd encBits (encPair encBits encBits)
  have hy := (ComputableInO.fst encBits encBits).comp_linear hyz
  have hz := (ComputableInO.snd encBits encBits).comp_linear hyz
  have hB : ComputableInO (fun q : List Bool × List Bool × List Bool => decodeB q.2.1)
      encTripleBits encNat
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine (computableInO_decodeB.comp hy).mono 4 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply]; omega
  have hL0 : ComputableInO (fun q : List Bool × List Bool × List Bool => decodeL0 q.2.1)
      encTripleBits encNat
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine (computableInO_decodeL0.comp hy).mono 4 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply]; omega
  have hFx : ComputableInO (fun q : List Bool × List Bool × List Bool => F q.1)
      encTripleBits encBool
      (fun q => q.1.length + t q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + t q.1.length + q.2.1.length + q.2.2.length) := by
    refine (hF_O.comp hx).mono 4 (fun q => ?_) (fun q => ?_) <;>
      · simp only [length_encPair, encBits_apply]; omega
  have hlenYZ : ComputableInO
      (fun q : List Bool × List Bool × List Bool => decide (q.2.1.length = q.2.2.length))
      encTripleBits encBool
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine ((computableInO_eq_linear encNat).comp
      ((ComputableInO.lengthNat.comp hy).prod (ComputableInO.lengthNat.comp hz))).mono 8
      (fun q => ?_) (fun q => ?_) <;>
      · have h1 := Universal.length_encNat_le q.2.1.length
        have h2 := Universal.length_encNat_le q.2.2.length
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega
  have hltLB : ComputableInO
      (fun q : List Bool × List Bool × List Bool => decide (decodeL0 q.2.1 < decodeB q.2.1))
      encTripleBits encBool
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine (computableInO_natLt_linear.comp (hL0.prod hB)).mono 8 (fun q => ?_) (fun q => ?_) <;>
      · have h1 := Universal.length_encNat_le (decodeL0 q.2.1)
        have h2 := Universal.length_encNat_le (decodeB q.2.1)
        have h3 := decodeL0_le q.2.1
        have h4 : decodeB q.2.1 ≤ q.2.1.length + 1 :=
          (Nat.le_mul_self (decodeB q.2.1)).trans (by simpa [sq] using decodeB_sq_le q.2.1)
        dsimp only; omega
  have hhdr : ComputableInO (o2HeaderOk F) encTripleBits encBool
      (fun q => q.1.length + t q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + t q.1.length + q.2.1.length + q.2.2.length) :=
    (ComputableInO.and' (ComputableInO.and' hFx hlenYZ) hltLB).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hparseY : ComputableInO
      (fun q : List Bool × List Bool × List Bool => parseFramedList (extractFirstFramed q.2.1))
      encTripleBits (encList encBits) (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine ((computableInO_parseFramedList.comp computableInO_extractFirstFramed).comp hy).mono 8
      (fun q => ?_) (fun q => ?_) <;>
      · have := length_extractFirstFramed_le q.2.1
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega
  have hparseZ : ComputableInO
      (fun q : List Bool × List Bool × List Bool => parseFramedList (extractFirstFramed q.2.2))
      encTripleBits (encList encBits) (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) := by
    refine ((computableInO_parseFramedList.comp computableInO_extractFirstFramed).comp hz).mono 8
      (fun q => ?_) (fun q => ?_) <;>
      · have := length_extractFirstFramed_le q.2.2
        simp only [Function.comp_apply, length_encPair, encBits_apply]; omega
  have hBlogB : ∀ w : List Bool, decodeB w * ((encNat (decodeB w)).length + 1) ≤
      2 * (w.length + 1) := fun w => by
    have hsq : decodeB w * decodeB w ≤ w.length + 1 := by simpa [sq] using decodeB_sq_le w
    have hlen := Universal.length_encNat_le (decodeB w)
    have h1 := one_le_decodeB w
    nlinarith
  have htrunc_bd : ∀ (w1 w2 : List Bool),
      (encPair encNat (encList encBits)
        (decodeB w1, parseFramedList (extractFirstFramed w2))).length +
        decodeB w1 * ((encNat (decodeB w1)).length + 1) ≤ 8 * (w1.length + w2.length + 1) := by
    intro w1 w2
    have h1 := length_encList_parseFramedList_le (extractFirstFramed w2)
    have h2 := length_extractFirstFramed_le w2
    have h3 := hBlogB w1
    have h4 := Universal.length_encNat_le (decodeB w1)
    have h5 : decodeB w1 ≤ w1.length + 1 :=
      (Nat.le_mul_self _).trans (by simpa [sq] using decodeB_sq_le w1)
    simp only [length_encPair]; omega
  have htruncY : ComputableInO o2TruncY encTripleBits (encList encBits)
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) :=
    (computableInO_takeFramedList.comp (hB.prod hparseY)).mono 32
      (fun q => by have := htrunc_bd q.2.1 q.2.1; dsimp only; omega)
      (fun q => by have := htrunc_bd q.2.1 q.2.1; omega)
  have htruncZ : ComputableInO o2TruncZ encTripleBits (encList encBits)
      (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) :=
    (computableInO_takeFramedList.comp (hB.prod hparseZ)).mono 32
      (fun q => by have := htrunc_bd q.2.1 q.2.2; dsimp only; omega)
      (fun q => by have := htrunc_bd q.2.1 q.2.2; omega)
  have hx_lin : ComputableInO (fun q : List Bool × List Bool × List Bool => q.1)
      encTripleBits encBits (fun q => q.1.length + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + q.2.1.length + q.2.2.length) :=
    hx.mono 4 (fun q => by simp only [length_encPair, encBits_apply]; omega)
      (fun q => by simp only [length_encPair, encBits_apply]; omega)
  have hlookup : ComputableInO o2LookupRes encTripleBits (encPair encBool encBits)
      (fun q => q.1.length + q.2.1.length + q.2.2.length +
        (decodeB q.2.1 + 1) * (q.1.length + decodeL0 q.2.1 + 1))
      (fun q => q.1.length + q.2.1.length + q.2.2.length + decodeL0 q.2.1 + 1) := by
    have hencT : ∀ q : List Bool × List Bool × List Bool,
        (encList encBits (o2TruncY q)).length ≤ q.2.1.length + 2 := fun q =>
      (length_encList_take_le encBits _ _).trans ((length_encList_parseFramedList_le _).trans
        (Nat.add_le_add_right (length_extractFirstFramed_le q.2.1) 2))
    refine (computableInO_lookupTable.comp ((hx_lin.prod hL0).prod htruncY)).mono 16
      (fun q => ?_) (fun q => ?_)
    · simp only [length_encPair, encBits_apply]
      have hmul : ((o2TruncY q).length + 1) * (q.1.length + decodeL0 q.2.1 + 1) ≤
          (decodeB q.2.1 + 1) * (q.1.length + decodeL0 q.2.1 + 1) :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right (List.length_take_le _ _) 1)
      have := hencT q; have := Universal.length_encNat_le (decodeL0 q.2.1)
      have := decodeL0_le q.2.1; omega
    · simp only [length_encPair, encBits_apply]
      have := hencT q; have := Universal.length_encNat_le (decodeL0 q.2.1)
      have := decodeL0_le q.2.1; omega
  have hlookupFst := (ComputableInO.fst encBool encBits).comp_linear hlookup
  have hlookupSnd := (ComputableInO.snd encBool encBits).comp_linear hlookup
  have hcheckAll := (computableInO_checkAllZ hP).comp
    (((hx_lin.prod hlookupSnd).prod hL0).prod htruncZ)
  have hinner := hlookupFst.ite hcheckAll (ComputableInO.constZero false)
  have hV_ite := hhdr.ite hinner (ComputableInO.constZero false)
  let K : ℕ := 64 * (C₀ + 6) + 128
  have hAux : ∀ q : List Bool × List Bool × List Bool,
      t q.1.length ≤ t q.1.length ^ 2 ∧ decodeL0 q.2.1 ≤ q.2.1.length ∧
      (encNat (decodeL0 q.2.1)).length ≤ decodeL0 q.2.1 ∧
      (encList encBits (o2TruncZ q)).length ≤ q.2.2.length + 2 := fun q =>
    ⟨by nlinarith, decodeL0_le q.2.1, Universal.length_encNat_le _,
      (length_encList_take_le encBits _ _).trans
        ((length_encList_parseFramedList_le _).trans
          (Nat.add_le_add_right (length_extractFirstFramed_le q.2.2) 2))⟩
  refine hV_ite.mono K (fun q => ?_) (fun q => ?_)
  · simp only [Function.comp_apply, length_encPair, encBits_apply]
    obtain ⟨ht_le, hLleY, hLn, hencTZ⟩ := hAux q
    set S := q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length
    have hKlin : 64 * (S + 1) ≤ K * (S + 1) :=
      Nat.mul_le_mul_right _ (by dsimp [K]; omega)
    have hKprod : 3 * ((C₀ + 6) * (q.1.length + q.2.1.length + 3 * t q.1.length ^ 2 + 5)) +
        64 * (S + 1) ≤ K * (S + 1) := by
      have h1 : q.1.length + q.2.1.length + 3 * t q.1.length ^ 2 + 5 ≤ 5 * (S + 1) := by
        dsimp only [S]; omega
      have h2 : (C₀ + 6) * (q.1.length + q.2.1.length + 3 * t q.1.length ^ 2 + 5) ≤
          (C₀ + 6) * (5 * (S + 1)) := Nat.mul_le_mul_left _ h1
      have h3 : (15 * (C₀ + 6) + 64) * (S + 1) ≤ K * (S + 1) :=
        Nat.mul_le_mul_right _ (by dsimp [K]; omega)
      nlinarith
    by_cases hh : o2HeaderOk F q = true
    · simp only [hh, ↓reduceIte]
      have hh' := hh
      simp only [o2HeaderOk, Bool.and_eq_true, decide_eq_true_eq] at hh'
      have hxL' : q.1 ∈ L' := by
        have hF1 : indicator (L' : Set (List Bool)) q.1 = true := hh'.1.1
        simp only [indicator, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at hF1
        exact hF1
      have hBsq : decodeB q.2.1 * decodeB q.2.1 ≤ q.2.1.length + 1 := by
        simpa [sq] using decodeB_sq_le q.2.1
      have hprod1' : (decodeB q.2.1 + 1) * (q.1.length + decodeL0 q.2.1 + 1) ≤
          (C₀ + 6) * (q.1.length + q.2.1.length + 3 * t q.1.length ^ 2 + 5) :=
        (Nat.mul_le_mul_left _ (by omega)).trans
          (amgm_prod_bound hBsq (hC₀ q.1 hxL') hh'.2 (by decide : 1 ≤ 2))
      split_ifs with hf
      · have hresLen : (o2LookupRes q).2.length = decodeL0 q.2.1 :=
          ((lookupFold_spec q.1 (decodeL0 q.2.1) (o2TruncY q)).1 hf).1
        have hlenTZ : (o2TruncZ q).length ≤ decodeB q.2.1 := List.length_take_le _ _
        have hprod2' : ((o2TruncZ q).length + 1) *
            (q.1.length + t q.1.length + (o2LookupRes q).2.length + decodeL0 q.2.1 + 1) ≤
            (C₀ + 6) * (q.1.length + q.2.1.length + 3 * t q.1.length ^ 2 + 5) := by
          rw [hresLen]
          exact (Nat.mul_le_mul (Nat.add_le_add_right hlenTZ 1) (by omega)).trans
            (amgm_prod_bound hBsq (hC₀ q.1 hxL') hh'.2 (le_rfl : 2 ≤ 2))
        rw [hresLen] at hprod2' ⊢; omega
      · omega
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [Function.comp_apply, length_encPair, encBits_apply]
    obtain ⟨ht_le, hLleY, hLn, hencTZ⟩ := hAux q
    have hKlin : 64 * (q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length + 1) ≤
        K * (q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length + 1) :=
      Nat.mul_le_mul_right _ (by dsimp [K]; omega)
    split_ifs with hh hf
    · have hresLen : (o2LookupRes q).2.length = decodeL0 q.2.1 :=
        ((lookupFold_spec q.1 (decodeL0 q.2.1) (o2TruncY q)).1 hf).1
      rw [hresLen]; omega
    · omega
    · omega

/-- **Oblivious simulation under a uniformly-sparse extension**: if `L ∈ S₂TIME[t]` and `L`
admits a `t`-uniformly-sparse extension `L' ∈ DTIME[t] ∩ SparseTime[t]`, then `L ∈ O₂TIME[t²]`. -/
theorem O2TIME_sq_of_S2TIME_of_uniformlySparseExtension {t : ℕ → ℕ} {L : Language Bool}
    (hL : L ∈ S2TIME t) (hext : HasUniformlySparseExtensionTime t L) :
    L ∈ O2TIME (fun n => t n ^ 2) := by
  classical
  obtain ⟨ℓ, cℓ, P, hℓ, hP, hY_S2, hZ_S2⟩ := mem_S2TIME_iff.mp hL
  obtain ⟨L', hsub, hL'_U⟩ := hext
  obtain ⟨hL'_D, hL'_S⟩ := mem_UniformlySparseTime_iff.mp hL'_U
  obtain ⟨Cs, hCs⟩ := mem_SparseTime_iff.mp hL'_S
  obtain ⟨C₀, hC₀⟩ := exists_length_le_of_mem_DTIME_of_sparse hL'_U
  have hF_O := computableInO_indicator_of_mem_DTIME (A := (L' : Set (List Bool))) hL'_D
  let F : List Bool → Bool := indicator (L' : Set (List Bool))
  have hV_O : ComputableInO (o2SimVerifier F P) encTripleBits encBool
      (fun q => q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length)
      (fun q => q.1.length + t q.1.length ^ 2 + q.2.1.length + q.2.2.length) :=
    computableInO_o2SimVerifier hC₀ hF_O hP
  let kLen : ℕ → ℕ := fun n =>
    max 1 (Nat.clog 2 (max (max n (ℓ n)) ({w : List Bool | w ∈ L' ∧ w.length = n}.ncard) + 2))
  let ℓ' : ℕ → ℕ := fun n =>
    if {w : List Bool | w ∈ L' ∧ w.length = n}.Nonempty then 2 ^ (2 * kLen n + 4) + ℓ n else 32
  let M_all : ℕ := C₀ + cℓ + Cs + 4
  refine mem_O2TIME_iff.mpr
    ⟨ℓ', 256 * M_all ^ 2 + cℓ + 64, o2SimVerifier F P, fun n => ?_, hV_O, fun n => ?_⟩
  · dsimp only [ℓ']
    split_ifs with hne
    · obtain ⟨x₀, hx₀L', hx₀len⟩ := hne
      have hn_bd : n ≤ C₀ * t n + C₀ := by simpa [hx₀len] using hC₀ x₀ hx₀L'
      have hℓ_bd : ℓ n ≤ cℓ * t n + cℓ := hℓ n
      have hcard_bd : {w : List Bool | w ∈ L' ∧ w.length = n}.ncard ≤ Cs * t n + Cs := hCs n
      set R := max (max n (ℓ n)) ({w : List Bool | w ∈ L' ∧ w.length = n}.ncard) + 2
      have hR_le : R ≤ M_all * (t n + 1) := by
        have : max (max n (ℓ n)) ({w : List Bool | w ∈ L' ∧ w.length = n}.ncard) ≤
            (C₀ + cℓ + Cs) * (t n + 1) := by apply max_le (max_le _ _) _ <;> nlinarith
        dsimp only [R, M_all]; nlinarith
      have h2k : 2 ^ kLen n ≤ 2 * R := by
        have h1 : 1 ≤ Nat.clog 2 R := Nat.clog_pos (by decide) (by dsimp [R]; omega)
        have hkEq : kLen n = Nat.clog 2 R := max_eq_right h1
        rw [hkEq]
        have hprev : 2 ^ (Nat.clog 2 R - 1) < R := by
          by_contra hge
          have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (not_lt.mp hge)
          omega
        have hpow : 2 ^ Nat.clog 2 R = 2 * 2 ^ (Nat.clog 2 R - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h1]
        omega
      have h2k_bd : 2 ^ kLen n ≤ 2 * M_all * (t n + 1) :=
        h2k.trans ((Nat.mul_le_mul_left 2 hR_le).trans_eq (by ring))
      have h4 : 2 ^ (2 * kLen n + 4) = 16 * (2 ^ kLen n) ^ 2 := by
        rw [pow_add, mul_comm 2 (kLen n), pow_mul]; norm_num; ring
      have hsq : (2 ^ kLen n) ^ 2 ≤ 4 * M_all ^ 2 * (t n + 1) ^ 2 :=
        (Nat.pow_le_pow_left h2k_bd 2).trans_eq (by ring)
      have htn_sq : (t n + 1) ^ 2 ≤ 2 * t n ^ 2 + 2 := by nlinarith
      have ht_le : t n ≤ t n ^ 2 := by nlinarith
      nlinarith
    · omega
  · by_cases hne : {w : List Bool | w ∈ L' ∧ w.length = n}.Nonempty
    · have hfinS : {w : List Bool | w ∈ L' ∧ w.length = n}.Finite :=
        (BitString.wordsOfLength n).finite_toSet.subset fun _ hw =>
          BitString.mem_wordsOfLength.mpr hw.2
      let xs : List (List Bool) := hfinS.toFinset.toList
      have hxs_mem : ∀ u, u ∈ xs ↔ u ∈ L' ∧ u.length = n := fun u => by
        simp [xs, hfinS.mem_toFinset]
      have hxs_len : xs.length = {w : List Bool | w ∈ L' ∧ w.length = n}.ncard := by
        simp only [xs, Finset.length_toList, Set.ncard_def, hfinS.encard_eq_coe_toFinset_card,
          ENat.toNat_natCast]
      set k := kLen n
      set B := 2 ^ k
      have hk1 : 1 ≤ k := le_max_left 1 _
      have hB_gt : max (max n (ℓ n)) xs.length + 2 ≤ B := by
        rw [hxs_len]
        have hle := Nat.le_pow_clog (by decide : 1 < 2)
          (max (max n (ℓ n)) ({w : List Bool | w ∈ L' ∧ w.length = n}.ncard) + 2)
        exact hle.trans (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))
      have hnB : n < B := by omega
      have hℓB : ℓ n < B := by omega
      have hxsB : xs.length < B := by omega
      have hℓ'_eq : ℓ' n = 2 ^ (2 * k + 4) + ℓ n := by simp [ℓ', hne, k]
      let yWit : List Bool → List Bool := fun u =>
        if h : u ∈ L then (hY_S2 u h).choose else List.replicate (ℓ u.length) false
      have hyWit_len : ∀ u, (yWit u).length = ℓ u.length := fun u => by
        by_cases h : u ∈ L
        · simp only [yWit, dite_eq_left h]; exact (hY_S2 u h).choose_spec.1
        · simp only [yWit, dite_eq_right h, List.length_replicate]
      let zWit : List Bool → List Bool := fun u =>
        if h : u ∉ L then (hZ_S2 u h).choose else List.replicate (ℓ u.length) false
      have hzWit_len : ∀ u, (zWit u).length = ℓ u.length := fun u => by
        by_cases h : u ∉ L
        · simp only [zWit, dite_eq_left h]; exact (hZ_S2 u h).choose_spec.1
        · simp only [zWit, dite_eq_right h, List.length_replicate]
      let tableY : List (List Bool) := xs.map fun u => encPair encBits encBits (u, yWit u)
      let listZ : List (List Bool) := xs.map zWit
      let rawY := frame (encList encBits tableY)
      let rawZ := frame (encList encBits listZ)
      have h4 : 2 ^ (2 * k + 4) = 16 * (B * B) := by
        dsimp only [B]; rw [pow_add, mul_comm 2 k, pow_mul]; norm_num; ring
      have hB1 : 1 ≤ B := Nat.one_le_two_pow
      have hrawY_le : rawY.length ≤ ℓ' n := by
        have htable : (encList encBits tableY).length ≤ xs.length * (2 * (3 * B) + 1) := by
          rw [show xs.length = tableY.length from (List.length_map ..).symm]
          refine length_encList_bits_le tableY (3 * B) fun e he => ?_
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
          have hu_len : u.length = n := (hxs_mem u).mp hu |>.2
          simp only [length_encPair, encBits_apply, hyWit_len, hu_len]; omega
        rw [hℓ'_eq, h4, show rawY.length = 2 * (encList encBits tableY).length + 1 from
          length_frame _]
        nlinarith
      have hrawZ_le : rawZ.length ≤ ℓ' n := by
        have hlist : (encList encBits listZ).length ≤ xs.length * (2 * B + 1) := by
          rw [show xs.length = listZ.length from (List.length_map ..).symm]
          refine length_encList_bits_le listZ B fun z hz => ?_
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          have hu_len : u.length = n := (hxs_mem u).mp hu |>.2
          rw [hzWit_len, hu_len]; omega
        rw [hℓ'_eq, h4, show rawZ.length = 2 * (encList encBits listZ).length + 1 from
          length_frame _]
        nlinarith
      let Ystar := rawY ++ List.replicate (ℓ' n - rawY.length) false
      let Zstar := rawZ ++ List.replicate (ℓ' n - rawZ.length) false
      have hYstar_len : Ystar.length = ℓ' n := by
        simp only [Ystar, List.length_append, List.length_replicate]; omega
      have hZstar_len : Zstar.length = ℓ' n := by
        simp only [Zstar, List.length_append, List.length_replicate]; omega
      have hdecYstar : decodeB Ystar = B ∧ decodeL0 Ystar = ℓ n :=
        decodeBL0_exact hk1 hℓB (hYstar_len.trans hℓ'_eq)
      refine ⟨Ystar, Zstar, hYstar_len, hZstar_len, ?_, ?_⟩
      · intro x hx hxL z hz
        have hxL' : x ∈ L' := hsub hxL
        have hFx : F x = true := by
          change (if x ∈ (L' : Set (List Bool)) then true else false) = true
          exact ite_eq_left hxL'
        have hhdr : o2HeaderOk F (x, Ystar, z) = true := by
          simp only [o2HeaderOk, hFx, hYstar_len, hz, decide_true, hdecYstar.1, hdecYstar.2, hℓB,
            Bool.and_self]
        have htrY : o2TruncY (x, Ystar, z) = tableY := by
          simp only [o2TruncY, hdecYstar.1, Ystar, rawY, extractFirstFramed_frame_append,
            parseFramedList_encList]
          exact List.take_of_length_le (by simp [tableY]; omega)
        have hspecL := lookupFold_spec x (decodeL0 Ystar) (o2TruncY (x, Ystar, z))
        have hx_xs : x ∈ xs := (hxs_mem x).mpr ⟨hxL', hx⟩
        have he_mem : encPair encBits encBits (x, yWit x) ∈ o2TruncY (x, Ystar, z) := by
          rw [htrY]; exact List.mem_map.mpr ⟨x, hx_xs, rfl⟩
        have hfnd : (o2LookupRes (x, Ystar, z)).1 = true :=
          hspecL.2 _ he_mem (by simp [encPair_apply, extractFirstFramed_frame_append])
            (by simp [encPair_apply, dropFirstFramed_frame_append, hyWit_len, hx, hdecYstar.2])
        obtain ⟨_, e, he, hux, hvy⟩ := hspecL.1 hfnd
        rw [htrY] at he
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp he
        have hux' : u = x := by
          simpa [encPair_apply, extractFirstFramed_frame_append] using hux
        subst hux'
        have hres2 : (o2LookupRes (u, Ystar, z)).2 = yWit u := by
          unfold o2LookupRes
          simpa [encPair_apply, dropFirstFramed_frame_append] using hvy.symm
        simp only [o2SimVerifier, hhdr, ↓reduceIte, hfnd]
        rw [hres2, checkFold_eq_true_iff]
        intro w _ hw
        rw [hdecYstar.2, ← hx] at hw
        have hyEq : yWit u = (hY_S2 u hxL).choose := by simp [yWit, hxL]
        rw [hyEq]
        exact (hY_S2 u hxL).choose_spec.2 w hw
      · intro x hx hxnotL y hy
        by_cases hhdr : o2HeaderOk F (x, y, Zstar) = true
        · have hhdr' := hhdr
          simp only [o2HeaderOk, Bool.and_eq_true, decide_eq_true_eq] at hhdr'
          have hxL' : x ∈ L' := by
            have hF1 : indicator (L' : Set (List Bool)) x = true := hhdr'.1.1
            simp only [indicator, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at hF1
            exact hF1
          have hdecY : decodeB y = B ∧ decodeL0 y = ℓ n :=
            decodeBL0_exact hk1 hℓB (hy.trans hℓ'_eq)
          simp only [o2SimVerifier, hhdr, ↓reduceIte]
          by_cases hfnd : (o2LookupRes (x, y, Zstar)).1 = true
          · simp only [hfnd, ↓reduceIte]
            have hresLen : (o2LookupRes (x, y, Zstar)).2.length = ℓ x.length := by
              unfold o2LookupRes
              have h1 := ((lookupFold_spec x (decodeL0 y) (o2TruncY (x, y, Zstar))).1 hfnd).1
              rw [h1, hdecY.2, hx]
            have htrZ : o2TruncZ (x, y, Zstar) = listZ := by
              simp only [o2TruncZ, hdecY.1, Zstar, rawZ, extractFirstFramed_frame_append,
                parseFramedList_encList]
              exact List.take_of_length_le (by simp [listZ]; omega)
            rw [Bool.eq_false_iff, ne_eq, checkFold_eq_true_iff]
            intro hall
            have hx_xs : x ∈ xs := (hxs_mem x).mpr ⟨hxL', hx⟩
            have hz_mem : zWit x ∈ o2TruncZ (x, y, Zstar) := by
              rw [htrZ]; exact List.mem_map.mpr ⟨x, hx_xs, rfl⟩
            have hPt := hall (zWit x) hz_mem (by rw [hzWit_len, hx, hdecY.2])
            have hzEq : zWit x = (hZ_S2 x hxnotL).choose := by simp [zWit, hxnotL]
            have hPf := (hZ_S2 x hxnotL).choose_spec.2 (o2LookupRes (x, y, Zstar)).2 hresLen
            rw [← hzEq, hPt] at hPf
            exact Bool.noConfusion hPf
          · simp [hfnd]
        · simp [o2SimVerifier, hhdr]
    · refine ⟨List.replicate 32 false, List.replicate 32 false,
        by simp [ℓ', hne], by simp [ℓ', hne], ?_, ?_⟩
      · intro x hx hxL _ _
        exact absurd ⟨x, hsub hxL, hx⟩ hne
      · intro x hx _ y _
        have hxnotL' : x ∉ L' := fun h => hne ⟨x, h, hx⟩
        have hFx : F x = false := by
          change (if x ∈ (L' : Set (List Bool)) then true else false) = false
          exact ite_eq_right hxnotL'
        simp [o2SimVerifier, o2HeaderOk, hFx]

/-- **`S₂P` with a uniformly-sparse extension collapses to `O₂P`**. -/
theorem O2P_of_S2P_of_uniformlySparseExtension {L : Language Bool}
    (hL : L ∈ S2P) (hext : HasUniformlySparseExtension L) : L ∈ O2P := by
  obtain ⟨k₁, hk₁⟩ := mem_S2P_iff.mp hL
  obtain ⟨k₂, hk₂⟩ := hasUniformlySparseExtension_iff_exists_poly.mp hext
  let k := max k₁ k₂
  have hpow : ∀ a n, a ≤ k → n ^ a ≤ 1 * n ^ k + 1 := fun a n ha => by
    rcases n with _ | m
    · rcases a with _ | a <;> simp
    · have := Nat.pow_le_pow_right (by omega : 0 < m + 1) ha; omega
  have hS2 : L ∈ S2TIME (fun n => n ^ k) :=
    S2TIME_mono_of_le_mul_add (C := 1) (fun n => hpow k₁ n (le_max_left k₁ k₂)) hk₁
  have hExt : HasUniformlySparseExtensionTime (fun n => n ^ k) L :=
    hk₂.mono_of_le_mul_add (C := 1) fun n => hpow k₂ n (le_max_right k₁ k₂)
  refine mem_O2P_iff.mpr ⟨2 * k, O2TIME_mono (fun n => ?_)
    (O2TIME_sq_of_S2TIME_of_uniformlySparseExtension hS2 hExt)⟩
  rw [← pow_mul, mul_comm k 2]

/-- **`S₂E = O₂E`**: symmetric and oblivious-symmetric linear-exponential time coincide. -/
theorem S2E_eq_O2E : S2E = O2E := by
  refine Set.Subset.antisymm ?_ O2E_subset_S2E
  intro L hL
  obtain ⟨k, hk⟩ := mem_S2E_iff.mp hL
  let m := max k 1
  have hm1 : 1 ≤ m := le_max_right k 1
  have hS2 : L ∈ S2TIME (fun n => 2 ^ (m * n)) :=
    S2TIME_mono (fun n => Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right n (le_max_left k 1))) hk
  have hExt : HasUniformlySparseExtensionTime (fun n => 2 ^ (m * n)) L :=
    (hasUniformlySparseExtensionTime_two_pow L).mono_of_le_mul_add (C := 1) fun n => by
      have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_mul_of_pos_left n hm1)
      omega
  refine mem_O2E_iff.mpr ⟨2 * m, O2TIME_mono (fun n => ?_)
    (O2TIME_sq_of_S2TIME_of_uniformlySparseExtension hS2 hExt)⟩
  rw [← pow_mul]
  exact le_of_eq (congrArg (2 ^ ·) (by ring))

end

end CslibFrontier.Complexity
