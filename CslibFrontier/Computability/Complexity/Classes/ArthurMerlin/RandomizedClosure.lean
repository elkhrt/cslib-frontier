/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PerfectCompleteness
public import CslibFrontier.Computability.Complexity.Classes.BPP.RandomizedReduction
public import CslibFrontier.Computability.Complexity.Classes.Operators

import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.WordCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closure of `AM` under bounded-error randomized reductions and `BP·AM = AM`

Applying the bounded-error operator `Cslib.Complexity.BPOp` to `AM` yields `AM` itself
(`Cslib.Complexity.BPOp_AM`): given a bounded-error decider over a language `L' ∈ AM`, amplifying
the inner `AM` verifier to error exponent `4` (soundness and completeness error at most `1 / 16` via
`Cslib.Complexity.mem_AM_iff_forall_errorExponent`) produces a combined Arthur–Merlin verifier with
completeness at least `(2 / 3) * (15 / 16) = 5 / 8` and soundness error at most
`1 / 3 + (2 / 3) * (1 / 16) = 3 / 8`. Taking a parallel majority vote over `128 = 2 * 8 ^ 2`
independent copies (`Cslib.Complexity.arthurMerlinRepeat` and
`Cslib.BitString.five_mul_card_filter_card_filter_block_le`) restores the standard `2 / 3` vs.
`1 / 3` thresholds.

As an immediate consequence, both `AM` and `AMOne` are closed under bounded-error randomized
polynomial-time reductions (`Cslib.Complexity.BPReducible.mem_AM`,
`Cslib.Complexity.BPReducible.mem_AMOne`).

## Main results

* `Cslib.Complexity.BPOp_AM`: `BP·AM = AM` for every instance encoding.
* `Cslib.Complexity.BPReducible.mem_AM`: if `A` reduces to `B` under a randomized polynomial-time
  reduction and `B ∈ AM`, then `A ∈ AM`.
* `Cslib.Complexity.BPReducible.mem_AMOne`: closure of `AMOne` under randomized polynomial-time
  reductions.
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

private theorem two_mul_two_pow_le_three_mul_card_repeat64_of_five_eighths {m : ℕ}
    (g : BitString m → Prop) [DecidablePred g]
    (hg : 5 * 2 ^ m ≤ 8 * #{s : BitString m | g s}) :
    2 * 2 ^ (2 * 64 * m) ≤
      3 * #{x : BitString (2 * 64 * m) | 64 < #{i : Fin (2 * 64) | g (BitString.block x i)}} := by
  have hadv : 2 * 2 ^ m ≤ 8 * (2 * #{s : BitString m | g s} - 2 ^ m) := by omega
  have h5 := BitString.five_mul_card_filter_card_filter_block_le (q := 8) g hadv
  have h5' : 5 * #{x : BitString (2 * 64 * m) |
      #{i : Fin (2 * 64) | g (BitString.block x i)} ≤ 64} ≤ 2 ^ (2 * 64 * m) := by
    convert h5 using 2
  have hsum :
      #{x : BitString (2 * 64 * m) | 64 < #{i : Fin (2 * 64) | g (BitString.block x i)}} +
      #{x : BitString (2 * 64 * m) | #{i : Fin (2 * 64) | g (BitString.block x i)} ≤ 64} =
        2 ^ (2 * 64 * m) := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (BitString (2 * 64 * m))))
      (fun x => 64 < #{i : Fin (2 * 64) | g (BitString.block x i)})
    simp only [not_lt, card_univ, BitString.card] at h
    exact h
  omega

private theorem two_mul_two_pow_le_three_mul_card_repeat64_not_of_three_eighths {m : ℕ}
    (g : BitString m → Prop) [DecidablePred g]
    (hg : 8 * #{s : BitString m | g s} ≤ 3 * 2 ^ m) :
    2 * 2 ^ (2 * 64 * m) ≤
      3 * #{x : BitString (2 * 64 * m) |
        ¬ 64 < #{i : Fin (2 * 64) | g (BitString.block x i)}} := by
  have hcompl : #{s : BitString m | g s} + #{s : BitString m | ¬ g s} = 2 ^ m := by
    rw [card_filter_add_card_filter_not, card_univ, BitString.card]
  have hadv : 2 * 2 ^ m ≤ 8 * (2 * #{s : BitString m | ¬ g s} - 2 ^ m) := by omega
  have h5 := BitString.five_mul_card_filter_card_filter_block_le (q := 8) (fun s => ¬ g s) hadv
  have h5' : 5 * #{x : BitString (2 * 64 * m) |
      #{i : Fin (2 * 64) | ¬ g (BitString.block x i)} ≤ 64} ≤ 2 ^ (2 * 64 * m) := by
    convert h5 using 2
  have hsub :
      (univ.filter fun x : BitString (2 * 64 * m) =>
        64 < #{i : Fin (2 * 64) | g (BitString.block x i)}) ⊆
      (univ.filter fun x : BitString (2 * 64 * m) =>
        #{i : Fin (2 * 64) | ¬ g (BitString.block x i)} ≤ 64) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨mem_univ _, ?_⟩
    have hblk : #{i : Fin (2 * 64) | g (BitString.block x i)} +
        #{i : Fin (2 * 64) | ¬ g (BitString.block x i)} = 2 * 64 := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    have hlt := hx.2
    omega
  have hbad : 5 * #{x : BitString (2 * 64 * m) |
      64 < #{i : Fin (2 * 64) | g (BitString.block x i)}} ≤ 2 ^ (2 * 64 * m) :=
    (Nat.mul_le_mul_left 5 (card_le_card hsub)).trans h5'
  have hsum :
      #{x : BitString (2 * 64 * m) | 64 < #{i : Fin (2 * 64) | g (BitString.block x i)}} +
      #{x : BitString (2 * 64 * m) | ¬ 64 < #{i : Fin (2 * 64) | g (BitString.block x i)}} =
        2 ^ (2 * 64 * m) := by
    rw [card_filter_add_card_filter_not, card_univ, BitString.card]
  omega

private theorem card_filter_eq_of_eq {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (P : List Bool → Prop) [DecidablePred P] :
    #{r : Fin m₁ → Bool | P (List.ofFn r)} = #{r : Fin m₂ → Bool | P (List.ofFn r)} := by
  subst hm
  rfl

private theorem exists_ofFn_iff_of_eq {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (P : List Bool → Prop) :
    (∃ y : Fin q₁ → Bool, P (List.ofFn y)) ↔ (∃ y : Fin q₂ → Bool, P (List.ofFn y)) := by
  subst hq
  rfl

/-- **Idempotence of the bounded-error operator on `AM`**: `BP·AM = AM` for every instance
encoding. -/
theorem BPOp_AM : BPOp enc (AM (encPair enc encBits)) = AM enc := by
  classical
  ext A
  constructor
  · rintro ⟨p₁, L', hL', hA⟩
    obtain ⟨p₂, q₂, V, hV, hVer⟩ := mem_AM_iff_forall_errorExponent.mp hL' 4
    let P₂ : Polynomial ℕ := p₂.comp (2 * Polynomial.X + 1 + p₁)
    let Q₂ : Polynomial ℕ := q₂.comp (2 * Polynomial.X + 1 + p₁)
    let P : Polynomial ℕ := p₁ + P₂
    let W : α × List Bool → Bool := fun x =>
      V ((x.1, x.2.take (p₁.eval (enc x.1).length)),
        x.2.drop (p₁.eval (enc x.1).length))
    have hp₁ : ComputableInPolyTime (fun x : α × List Bool => p₁.eval (enc x.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval p₁).comp
        ((ComputableInPolyTime.encoding_length enc).comp (.fst enc encBits))
    have hW : ComputableInPolyTime W (encPair enc encBits) encBool :=
      hV.comp (((ComputableInPolyTime.fst enc encBits).prod
        (.bitsTakeWithInput (.snd enc encBits) hp₁)).prod
        (.bitsDropWithInput (.snd enc encBits) hp₁))
    refine ⟨2 * 64 * P, 2 * 64 * Q₂, arthurMerlinRepeat enc 64 P Q₂ W,
      computableInPolyTime_arthurMerlinRepeat hW 64 P Q₂, fun a => ?_⟩
    set n := (enc a).length
    set m₁ := p₁.eval n
    set m₂ := P₂.eval n
    set q := Q₂.eval n
    have hP_eval : P.eval n = m₁ + m₂ := Polynomial.eval_add
    have hpair_len : ∀ r₁ : Fin m₁ → Bool,
        ((encPair enc encBits) (a, List.ofFn r₁)).length =
          (2 * Polynomial.X + 1 + p₁).eval n := fun r₁ => by
      simp [encBits_apply, n, m₁]
    have hp₂_len : ∀ r₁ : Fin m₁ → Bool,
        p₂.eval ((encPair enc encBits) (a, List.ofFn r₁)).length = m₂ := fun r₁ => by
      rw [hpair_len r₁, ← Polynomial.eval_comp]
    have hq₂_len : ∀ r₁ : Fin m₁ → Bool,
        q₂.eval ((encPair enc encBits) (a, List.ofFn r₁)).length = q := fun r₁ => by
      rw [hpair_len r₁, ← Polynomial.eval_comp]
    let gW : BitString (P.eval n) → Prop := fun r =>
      ∃ z : Fin q → Bool, W (a, List.ofFn r ++ List.ofFn z) = true
    have hcount_W : #{r : BitString (P.eval n) | gW r} =
        ∑ r₁ : Fin m₁ → Bool, #{r₂ : Fin m₂ → Bool |
          ∃ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true} := by
      have hW_eq : ∀ v : Fin (m₁ + m₂) → Bool,
          (∃ z : Fin q → Bool, W (a, List.ofFn v ++ List.ofFn z) = true) ↔
            (∃ z : Fin q → Bool,
              V ((a, (List.ofFn v).take m₁), (List.ofFn v).drop m₁ ++ List.ofFn z) = true) := by
        intro v
        refine exists_congr fun z => ?_
        have hlen_v : m₁ ≤ (List.ofFn v).length := by simp
        simp only [W, n, m₁, List.take_append_of_le_length hlen_v,
          List.drop_append_of_le_length hlen_v]
      have hcard_eq : #{r : BitString (P.eval n) | gW r} =
          #{v : Fin (m₁ + m₂) → Bool |
            ∃ z : Fin q → Bool, W (a, List.ofFn v ++ List.ofFn z) = true} :=
        card_filter_eq_of_eq hP_eval (fun w => ∃ z : Fin q → Bool, W (a, w ++ List.ofFn z) = true)
      rw [hcard_eq, filter_congr (fun v _ => hW_eq v)]
      exact BitString.card_filter_ofFn_add m₁ m₂
        (fun u w => ∃ z : Fin q → Bool, V ((a, u), w ++ List.ofFn z) = true)
    have hlen_P : (2 * 64 * P).eval n = 2 * (64 : Polynomial ℕ).eval n * P.eval n := by
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
    have hlen_Q : (2 * 64 * Q₂).eval n = 2 * (64 : Polynomial ℕ).eval n * Q₂.eval n := by
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
    have h64 : (64 : Polynomial ℕ).eval n = 64 := by simp
    have hlen_P' : (2 * 64 * P).eval n = 2 * 64 * P.eval n := by rw [hlen_P, h64]
    have hex_equiv : ∀ x : BitString (2 * 64 * P.eval n),
        (∃ y : Fin ((2 * 64 * Q₂).eval n) → Bool,
          arthurMerlinRepeat enc 64 P Q₂ W (a, List.ofFn x ++ List.ofFn y) = true) ↔
          64 < #{i : Fin (2 * 64) | gW (BitString.block x i)} := by
      intro x
      have h1' := exists_arthurMerlinRepeat_ofFn_append_ofFn_iff (enc := enc) (r := 64)
        (p := P) (q := Q₂) (V := W) a
      rw [exists_ofFn_iff_of_eq hlen_Q
        (fun w => arthurMerlinRepeat enc 64 P Q₂ W (a, List.ofFn x ++ w) = true)]
      revert x
      rw [← h64]
      intro x
      exact h1' x
    constructor
    · intro ha
      have hA_good : 2 * 2 ^ m₁ ≤ 3 * #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} := by
        have h := (hA a).1 ha
        simpa [BoundedErrorAt, n, m₁] using h
      have hinner_good : ∀ r₁ : Fin m₁ → Bool, (a, List.ofFn r₁) ∈ L' →
          15 * 2 ^ m₂ ≤ 16 * #{r₂ : Fin m₂ → Bool |
            ∃ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true} := by
        intro r₁ hr₁
        have hv := (hVer (a, List.ofFn r₁)).1 hr₁
        simp only [Polynomial.eval_ofNat] at hv
        have hbad_eq :
            #{r₂ : Fin (p₂.eval ((encPair enc encBits) (a, List.ofFn r₁)).length) → Bool |
              ∀ z : Fin (q₂.eval ((encPair enc encBits) (a, List.ofFn r₁)).length) → Bool,
                V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = false} =
            #{r₂ : Fin m₂ → Bool |
              ∀ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = false} := by
          rw [card_filter_eq_of_eq (hp₂_len r₁) (fun w =>
            ∀ z : Fin (q₂.eval ((encPair enc encBits) (a, List.ofFn r₁)).length) → Bool,
              V ((a, List.ofFn r₁), w ++ List.ofFn z) = false)]
          refine congrArg card (filter_congr fun r₂ _ => ?_)
          have := exists_ofFn_iff_of_eq (hq₂_len r₁)
            (fun w => V ((a, List.ofFn r₁), List.ofFn r₂ ++ w) = true)
          simp only [← Bool.not_eq_true, ← not_exists]
          exact not_congr this
        rw [hbad_eq, hp₂_len r₁] at hv
        have hsum2 :
            #{r₂ : Fin m₂ → Bool |
              ∃ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true} +
            #{r₂ : Fin m₂ → Bool |
              ∀ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = false} =
              2 ^ m₂ := by
          have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m₂ → Bool)))
            (fun r₂ => ∃ z : Fin q → Bool,
              V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true)
          simp only [not_exists, Bool.not_eq_true, card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin] at h
          exact h
        omega
      have h58 : 5 * 2 ^ P.eval n ≤ 8 * #{r : BitString (P.eval n) | gW r} := by
        rw [hcount_W, hP_eval, pow_add]
        have hsub_sum :
            ∑ r₁ ∈ univ.filter (fun r₁ : Fin m₁ → Bool => (a, List.ofFn r₁) ∈ L'),
              15 * 2 ^ m₂ ≤
            ∑ r₁ : Fin m₁ → Bool,
              16 * #{r₂ : Fin m₂ → Bool |
                ∃ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true} := by
          refine (sum_le_sum fun r₁ hr₁ => hinner_good r₁ (mem_filter.mp hr₁).2).trans ?_
          exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        rw [sum_const, smul_eq_mul, ← mul_sum] at hsub_sum
        have h3 : 30 * (2 ^ m₁ * 2 ^ m₂) ≤ 48 * ∑ r₁ : Fin m₁ → Bool,
            #{r₂ : Fin m₂ → Bool |
              ∃ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true} := by
          calc 30 * (2 ^ m₁ * 2 ^ m₂)
              = 15 * (2 * 2 ^ m₁) * 2 ^ m₂ := by ring
            _ ≤ 15 * (3 * #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'}) * 2 ^ m₂ := by
                gcongr
            _ = 3 * (#{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} * (15 * 2 ^ m₂)) := by ring
            _ ≤ 3 * (16 * ∑ r₁ : Fin m₁ → Bool, #{r₂ : Fin m₂ → Bool |
                  ∃ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true}) :=
                Nat.mul_le_mul_left 3 hsub_sum
            _ = 48 * _ := by ring
        omega
      have hamp := two_mul_two_pow_le_three_mul_card_repeat64_of_five_eighths gW h58
      rw [card_filter_eq_of_eq hlen_P' (fun w =>
        ∃ y : Fin ((2 * 64 * Q₂).eval n) → Bool,
          arthurMerlinRepeat enc 64 P Q₂ W (a, w ++ List.ofFn y) = true)]
      rw [hlen_P']
      exact hamp.trans_eq
        (congrArg (3 * ·) (congrArg card (filter_congr fun x _ => (hex_equiv x).symm)))
    · intro ha
      have hA_bad : 3 * #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} ≤ 2 ^ m₁ := by
        have h : 2 * 2 ^ m₁ ≤ 3 * #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∉ L'} := by
          simpa [BoundedErrorAt, decide_eq_false_iff_not, n, m₁] using (hA a).2 ha
        have hsum1 :
            #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} +
            #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∉ L'} = 2 ^ m₁ := by
          rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
        omega
      have hinner_bad : ∀ r₁ : Fin m₁ → Bool, (a, List.ofFn r₁) ∉ L' →
          16 * #{r₂ : Fin m₂ → Bool |
            ∃ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true} ≤
              2 ^ m₂ := by
        intro r₁ hr₁
        have hv := (hVer (a, List.ofFn r₁)).2 hr₁
        simp only [Polynomial.eval_ofNat] at hv
        have hgood_eq :
            #{r₂ : Fin (p₂.eval ((encPair enc encBits) (a, List.ofFn r₁)).length) → Bool |
              ∃ z : Fin (q₂.eval ((encPair enc encBits) (a, List.ofFn r₁)).length) → Bool,
                V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true} =
            #{r₂ : Fin m₂ → Bool |
              ∃ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true} := by
          rw [card_filter_eq_of_eq (hp₂_len r₁) (fun w =>
            ∃ z : Fin (q₂.eval ((encPair enc encBits) (a, List.ofFn r₁)).length) → Bool,
              V ((a, List.ofFn r₁), w ++ List.ofFn z) = true)]
          refine congrArg card (filter_congr fun r₂ _ => ?_)
          exact exists_ofFn_iff_of_eq (hq₂_len r₁)
            (fun w => V ((a, List.ofFn r₁), List.ofFn r₂ ++ w) = true)
        rw [hgood_eq, hp₂_len r₁] at hv
        simpa using hv
      have h38 : 8 * #{r : BitString (P.eval n) | gW r} ≤ 3 * 2 ^ P.eval n := by
        rw [hcount_W, hP_eval, pow_add]
        let f : (Fin m₁ → Bool) → ℕ := fun r₁ =>
          #{r₂ : Fin m₂ → Bool |
            ∃ z : Fin q → Bool, V ((a, List.ofFn r₁), List.ofFn r₂ ++ List.ofFn z) = true}
        have hsplit : ∑ r₁ : Fin m₁ → Bool, 16 * f r₁ =
            (∑ r₁ ∈ univ.filter (fun r₁ : Fin m₁ → Bool => (a, List.ofFn r₁) ∈ L'), 16 * f r₁) +
            (∑ r₁ ∈ univ.filter (fun r₁ : Fin m₁ → Bool => (a, List.ofFn r₁) ∉ L'), 16 * f r₁) :=
          (sum_filter_add_sum_filter_not _ _ _).symm
        have hpart1 :
            ∑ r₁ ∈ univ.filter (fun r₁ : Fin m₁ → Bool => (a, List.ofFn r₁) ∈ L'), 16 * f r₁ ≤
              #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} * (16 * 2 ^ m₂) := by
          calc ∑ r₁ ∈ univ.filter (fun r₁ : Fin m₁ → Bool => (a, List.ofFn r₁) ∈ L'), 16 * f r₁
              ≤ ∑ _r₁ ∈ univ.filter (fun r₁ : Fin m₁ → Bool => (a, List.ofFn r₁) ∈ L'),
                  16 * 2 ^ m₂ := by
                refine sum_le_sum fun r₁ _ => Nat.mul_le_mul_left 16 ?_
                exact (card_filter_le _ _).trans_eq (by simp)
            _ = _ := by rw [sum_const, smul_eq_mul]
        have hpart2 :
            ∑ r₁ ∈ univ.filter (fun r₁ : Fin m₁ → Bool => (a, List.ofFn r₁) ∉ L'), 16 * f r₁ ≤
              #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∉ L'} * 2 ^ m₂ := by
          calc ∑ r₁ ∈ univ.filter (fun r₁ : Fin m₁ → Bool => (a, List.ofFn r₁) ∉ L'), 16 * f r₁
              ≤ ∑ _r₁ ∈ univ.filter (fun r₁ : Fin m₁ → Bool => (a, List.ofFn r₁) ∉ L'), 2 ^ m₂ :=
                sum_le_sum fun r₁ hr₁ => hinner_bad r₁ (mem_filter.mp hr₁).2
            _ = _ := by rw [sum_const, smul_eq_mul]
        have hsum1 :
            #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} +
            #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∉ L'} = 2 ^ m₁ := by
          rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
        have h16 : 16 * ∑ r₁ : Fin m₁ → Bool, f r₁ ≤
            (15 * #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} + 2 ^ m₁) * 2 ^ m₂ := by
          rw [mul_sum, hsplit]
          calc _ ≤ #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} * (16 * 2 ^ m₂) +
                    #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∉ L'} * 2 ^ m₂ :=
                Nat.add_le_add hpart1 hpart2
            _ = (15 * #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} +
                  (#{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} +
                    #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∉ L'})) * 2 ^ m₂ := by ring
            _ = (15 * #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} + 2 ^ m₁) * 2 ^ m₂ := by
                rw [hsum1]
        have h48 : 48 * ∑ r₁ : Fin m₁ → Bool, f r₁ ≤ 18 * (2 ^ m₁ * 2 ^ m₂) := by
          calc 48 * ∑ r₁ : Fin m₁ → Bool, f r₁
              = 3 * (16 * ∑ r₁ : Fin m₁ → Bool, f r₁) := by ring
            _ ≤ 3 * ((15 * #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'} + 2 ^ m₁) * 2 ^ m₂) :=
                Nat.mul_le_mul_left 3 h16
            _ = (15 * (3 * #{r₁ : Fin m₁ → Bool | (a, List.ofFn r₁) ∈ L'}) +
                  3 * 2 ^ m₁) * 2 ^ m₂ := by ring
            _ ≤ (15 * 2 ^ m₁ + 3 * 2 ^ m₁) * 2 ^ m₂ := by gcongr
            _ = 18 * (2 ^ m₁ * 2 ^ m₂) := by ring
        change 8 * ∑ r₁ : Fin m₁ → Bool, f r₁ ≤ 3 * (2 ^ m₁ * 2 ^ m₂)
        omega
      have hamp := two_mul_two_pow_le_three_mul_card_repeat64_not_of_three_eighths gW h38
      rw [card_filter_eq_of_eq hlen_P' (fun w =>
        ∀ y : Fin ((2 * 64 * Q₂).eval n) → Bool,
          arthurMerlinRepeat enc 64 P Q₂ W (a, w ++ List.ofFn y) = false)]
      rw [hlen_P']
      exact hamp.trans_eq (congrArg (3 * ·) (congrArg card (filter_congr fun x _ => by
        simp only [← Bool.not_eq_true, ← not_exists, hex_equiv x])))
  · intro hA
    refine ⟨0, {x : α × List Bool | x.1 ∈ A},
      PolyTimeReducible.mem_AM ⟨Prod.fst, .fst enc encBits, fun _ => Iff.rfl⟩ hA, fun a => ?_⟩
    constructor
    · intro ha
      change a ∈ A at ha
      simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, Set.mem_ofPred_eq,
        decide_eq_true_iff]
      rw [filter_true_of_mem fun _ _ => ha]
      simp
    · intro ha
      change a ∉ A at ha
      simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, Set.mem_ofPred_eq,
        decide_eq_false_iff_not]
      rw [filter_true_of_mem fun _ _ => ha]
      simp

/-- **`AM` is closed under bounded-error randomized polynomial-time reductions**: if `A` reduces to
`B` via `BPReducible` and `B ∈ AM`, then `A ∈ AM`. -/
theorem BPReducible.mem_AM {β : Type} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (h : BPReducible enc encB A B) (hB : B ∈ AM encB) : A ∈ AM enc := by
  rw [← BPOp_AM]
  obtain ⟨p, f, hf, hdec⟩ := bpReducible_iff.mp h
  exact ⟨p, {x | f x ∈ B}, PolyTimeReducible.mem_AM ⟨f, hf, fun _ => Iff.rfl⟩ hB, hdec⟩

/-- **`AMOne` is closed under bounded-error randomized polynomial-time reductions**. -/
theorem BPReducible.mem_AMOne {β : Type} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (h : BPReducible enc encB A B) (hB : B ∈ AMOne encB) : A ∈ AMOne enc := by
  rw [← AM_eq_AMOne] at hB ⊢
  exact h.mem_AM hB

end Cslib.Complexity
