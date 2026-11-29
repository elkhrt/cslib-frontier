/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Polynomial-Time Linear System Solver over `ZMod d`

This module implements a polynomial-time solver for linear systems `M x = b` over `ZMod d` (with
unary modulus `d ≥ 1` and matrix/vector entries in `ℕ`), by:
1. Factoring unary `d` into maximal prime powers `p ^ e ∥ d` (`p ≤ d` unary);
2. Diagonalizing the augmented system modulo each prime power `q = p ^ e` via `p`-adic valuation
   pivot selection, elementary row/column swaps, unit scaling, and elimination;
3. Checking diagonal solvability and combining across coprime prime powers via the Chinese
   Remainder Theorem.
-/

@[expose] public section

namespace CslibFrontier.ZModLinear

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-! ### Prime-Power Factorization of a Unary Modulus -/

/-- Decidable primality check on a unary natural number. -/
def isPrimeBool (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun k => decide (k < 2) || (p % k != 0)

theorem isPrimeBool_eq_true_iff (p : ℕ) : isPrimeBool p = true ↔ p.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, List.mem_range]
  constructor
  · rintro ⟨hp2, hdiv⟩
    rw [Nat.prime_def_lt]
    refine ⟨hp2, fun m hm hmdiv => ?_⟩
    rcases hdiv m hm with hm2 | hmmod
    · have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · have hp0 := Nat.zero_dvd.1 hmdiv; omega
      · rfl
    · exact absurd (Nat.mod_eq_zero_of_dvd hmdiv) hmmod
  · intro hp
    refine ⟨hp.two_le, fun k hk => ?_⟩
    by_cases hk2 : k < 2
    · exact Or.inl hk2
    · right
      intro hmod
      have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> omega

@[fun_prop]
theorem computableInPolyTime_isPrimeBool :
    ComputableInPolyTime isPrimeBool encUnary encBool := by
  unfold isPrimeBool
  have h2 : ComputableInPolyTime (fun p : ℕ => decide (2 ≤ p)) encUnary encBool := by fun_prop
  have hall : ComputableInPolyTime
      (fun p : ℕ => (List.range p).all fun k => decide (k < 2) || (p % k != 0))
      encUnary encBool := by
    refine allWithInput ComputableInPolyTime.range ?_
    fun_prop
  exact bool_and' h2 hall

/-- Iteration step extracting factors of `p` from `(rem, acc)`. -/
def maxPowStep (p : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if decide (p < 2) || (st.1 == 0) then st
  else if st.1 % p == 0 then (st.1 / p, st.2 * p) else st

@[fun_prop]
theorem computableInPolyTime_maxPowStep :
    ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => maxPowStep q.1 q.2)
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
  unfold maxPowStep
  fun_prop

/-- Compute the largest power `p ^ e` dividing `d` (assuming `p ≥ 2` and `d ≥ 1`). -/
def maxPowDiv (d p : ℕ) : ℕ :=
  ((maxPowStep p)^[d] (d, 1)).2

@[fun_prop]
theorem computableInPolyTime_maxPowDiv :
    ComputableInPolyTime (fun q : ℕ × ℕ => maxPowDiv q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
  unfold maxPowDiv
  refine snd' (iterateWith_spec (par := fun q : ℕ × ℕ => q.2) (count := fun q : ℕ × ℕ => q.1)
    (init := fun q : ℕ × ℕ => (q.1, 1))
    (snd encUnary encUnary) (fst encUnary encUnary)
    ((fst encUnary encUnary).prod (const 1))
    computableInPolyTime_maxPowStep
    (fun q _ st => st.1 * st.2 = q.1 ∧ 0 < st.2 ∧ (q.1 = 0 → st.2 = 1))
    (fun q => ⟨by simp, Nat.one_pos, fun _ => rfl⟩)
    (fun q _ st _ ⟨hmul, hpos, hzero⟩ => by
      dsimp only [maxPowStep]
      split
      · exact ⟨hmul, hpos, hzero⟩
      · split
        · rename_i hcond hmod
          simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hcond
          have hdvd : q.2 ∣ st.1 := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
          refine ⟨?_, Nat.mul_pos hpos (by omega), fun hq0 => by omega⟩
          calc (st.1 / q.2) * (st.2 * q.2)
              = (q.2 * (st.1 / q.2)) * st.2 := by ring
            _ = st.1 * st.2 := by rw [Nat.mul_div_cancel' hdvd]
            _ = q.1 := hmul
        · exact ⟨hmul, hpos, hzero⟩)
    (size := fun q => 2 * q.1 + q.1 + 3)
    (polyBounded (by fun_prop))
    (fun q _ st _ ⟨hmul, hpos, hzero⟩ => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      rcases Nat.eq_zero_or_pos q.1 with hq0 | hqpos
      · have hs2 : st.2 = 1 := hzero hq0
        rw [hq0, hs2] at hmul
        have hs1 : st.1 = 0 := by simpa using hmul
        rw [hq0, hs1, hs2]
        omega
      · have h1le : st.1 ≤ q.1 := by
          calc st.1 = st.1 * 1 := (Nat.mul_one _).symm
            _ ≤ st.1 * st.2 := Nat.mul_le_mul_left _ hpos
            _ = q.1 := hmul
        have hs1pos : 0 < st.1 := by
          rcases Nat.eq_zero_or_pos st.1 with hs0 | hspos
          · simp [hs0] at hmul; omega
          · exact hspos
        have h2le : st.2 ≤ q.1 := by
          calc st.2 = 1 * st.2 := (Nat.one_mul _).symm
            _ ≤ st.1 * st.2 := Nat.mul_le_mul_right _ hs1pos
            _ = q.1 := hmul
        omega)).1

theorem maxPowDiv_spec {d p : ℕ} (hd : 1 ≤ d) (hp : p.Prime) (hpdvd : p ∣ d) :
    1 ≤ d.factorization p ∧ maxPowDiv d p = p ^ (d.factorization p) := by
  have hd0 : d ≠ 0 := by omega
  have hp2 : 2 ≤ p := hp.two_le
  let inv (i : ℕ) (st : ℕ × ℕ) : Prop :=
    st.1 * st.2 = d ∧ 0 < st.1 ∧ 0 < st.2 ∧
      ((∃ e ≤ i, st.2 = p ^ e ∧ ¬ p ∣ st.1) ∨ (st.2 = p ^ i ∧ p ∣ st.1))
  have htrace : ∀ i, inv i ((maxPowStep p)^[i] (d, 1)) := by
    intro i
    induction i with
    | zero =>
      refine ⟨by simp, hd, Nat.one_pos, ?_⟩
      by_cases hdiv : p ∣ d
      · exact Or.inr ⟨by simp, hdiv⟩
      · exact Or.inl ⟨0, le_rfl, by simp, hdiv⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hmul, hpos1, hpos2, hcase⟩ := ih
      dsimp only [maxPowStep]
      have hcond1 : (decide (p < 2) || ((maxPowStep p)^[i] (d, 1)).1 == 0) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, beq_eq_false_iff_ne,
          ne_eq]
        exact ⟨hp2, by omega⟩
      rw [hcond1, ite_eq_right (by decide)]
      rcases hcase with ⟨e, hei, hpow, hndvd⟩ | ⟨hpow, hdvd⟩
      · have hmod0 : ¬ ((maxPowStep p)^[i] (d, 1)).1 % p == 0 := by
          simpa [Nat.dvd_iff_mod_eq_zero] using hndvd
        rw [ite_eq_right hmod0]
        exact ⟨hmul, hpos1, hpos2, Or.inl ⟨e, by omega, hpow, hndvd⟩⟩
      · have hmod0 : ((maxPowStep p)^[i] (d, 1)).1 % p == 0 := by
          simpa [Nat.dvd_iff_mod_eq_zero] using hdvd
        rw [ite_eq_left hmod0]
        have h1pos : 0 < ((maxPowStep p)^[i] (d, 1)).1 / p :=
          Nat.div_pos (Nat.le_of_dvd hpos1 hdvd) hp.pos
        have hmul' : (((maxPowStep p)^[i] (d, 1)).1 / p) *
            (((maxPowStep p)^[i] (d, 1)).2 * p) = d := by
          calc _ = (p * (((maxPowStep p)^[i] (d, 1)).1 / p)) *
                    ((maxPowStep p)^[i] (d, 1)).2 := by ring
            _ = ((maxPowStep p)^[i] (d, 1)).1 * ((maxPowStep p)^[i] (d, 1)).2 := by
                  rw [Nat.mul_div_cancel' hdvd]
            _ = d := hmul
        have hpow' : ((maxPowStep p)^[i] (d, 1)).2 * p = p ^ (i + 1) := by
          rw [hpow, pow_succ]
        refine ⟨hmul', h1pos, Nat.mul_pos hpos2 hp.pos, ?_⟩
        by_cases hdiv' : p ∣ ((maxPowStep p)^[i] (d, 1)).1 / p
        · exact Or.inr ⟨hpow', hdiv'⟩
        · exact Or.inl ⟨i + 1, le_rfl, hpow', hdiv'⟩
  have hfin := htrace d
  rcases hfin.2.2.2 with ⟨e, _, hpow, hndvd⟩ | ⟨hpow, _⟩
  · have hmul : ((maxPowStep p)^[d] (d, 1)).1 * p ^ e = d := by rw [← hpow]; exact hfin.1
    have hfac : d.factorization p = e := by
      have h1 := DFunLike.congr_fun
        (Nat.factorization_mul (by omega : ((maxPowStep p)^[d] (d, 1)).1 ≠ 0)
          (pow_ne_zero e hp.ne_zero)) p
      rw [hmul, Nat.factorization_pow, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul,
        Pi.smul_apply, hp.factorization_self, smul_eq_mul, mul_one,
        Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.zero_add] at h1
      exact h1
    have he1 : 1 ≤ d.factorization p :=
      (hp.dvd_iff_one_le_factorization hd0).1 hpdvd
    exact ⟨he1, hpow.trans (congrArg (p ^ ·) hfac.symm)⟩
  · exfalso
    have hdvd_d : p ^ d ∣ d := by
      refine ⟨((maxPowStep p)^[d] (d, 1)).1, ?_⟩
      calc d = ((maxPowStep p)^[d] (d, 1)).1 * ((maxPowStep p)^[d] (d, 1)).2 := hfin.1.symm
        _ = p ^ d * ((maxPowStep p)^[d] (d, 1)).1 := by rw [hpow, mul_comm]
    have hle : p ^ d ≤ d := Nat.le_of_dvd hd hdvd_d
    have hlt : d < 2 ^ d := Nat.lt_two_pow_self
    have hpowle : 2 ^ d ≤ p ^ d := Nat.pow_le_pow_left hp2 d
    omega

/-- List of `(p, p ^ e)` over all prime power divisors `p ^ e ∥ d`. -/
def primePowers (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (d + 1)).flatMap fun p =>
    if isPrimeBool p && (d % p == 0) then [(p, maxPowDiv d p)] else []

@[fun_prop]
theorem computableInPolyTime_primePowers :
    ComputableInPolyTime primePowers encUnary (encList (encPair encUnary encUnary)) := by
  unfold primePowers
  refine flatMapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  fun_prop

theorem primePowers_spec {d : ℕ} (hd : 1 ≤ d) :
    (∀ pq ∈ primePowers d, pq.1.Prime ∧ ∃ e ≥ 1, pq.2 = pq.1 ^ e) ∧
    (primePowers d).Pairwise (Function.onFun Nat.Coprime Prod.snd) ∧
    ((primePowers d).map Prod.snd).prod = d := by
  have hd0 : d ≠ 0 := by omega
  have hmem : ∀ pq, pq ∈ primePowers d ↔
      pq.1.Prime ∧ pq.1 ∣ d ∧ pq.2 = maxPowDiv d pq.1 := by
    intro ⟨p, q⟩
    simp only [primePowers, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨p', hp', hif⟩
      by_cases hc : (isPrimeBool p' && (d % p' == 0)) = true
      · rw [ite_eq_left hc, List.mem_singleton, Prod.mk.injEq] at hif
        obtain ⟨rfl, rfl⟩ := hif
        simp only [Bool.and_eq_true, beq_iff_eq, isPrimeBool_eq_true_iff] at hc
        exact ⟨hc.1, Nat.dvd_of_mod_eq_zero hc.2, rfl⟩
      · rw [ite_eq_right hc] at hif
        cases hif
    · rintro ⟨hp, hdvd, rfl⟩
      refine ⟨p, Nat.lt_succ_of_le (Nat.le_of_dvd hd hdvd), ?_⟩
      have hc : (isPrimeBool p && (d % p == 0)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, isPrimeBool_eq_true_iff]
        exact ⟨hp, Nat.mod_eq_zero_of_dvd hdvd⟩
      rw [ite_eq_left hc]
      simp
  have hspec1 : ∀ pq ∈ primePowers d, pq.1.Prime ∧ ∃ e ≥ 1, pq.2 = pq.1 ^ e := by
    intro pq hpq
    obtain ⟨hp, hdvd, heq⟩ := (hmem pq).1 hpq
    obtain ⟨he1, hpow⟩ := maxPowDiv_spec hd hp hdvd
    exact ⟨hp, d.factorization pq.1, he1, heq.trans hpow⟩
  have hnodup_fst : ((primePowers d).map Prod.fst).Nodup := by
    let f : ℕ → List (ℕ × ℕ) := fun p =>
      if isPrimeBool p && (d % p == 0) then [(p, maxPowDiv d p)] else []
    have hsub : ∀ l : List ℕ, l.Nodup →
        (l.flatMap (fun p => if isPrimeBool p && (d % p == 0) then [p] else [])).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons]
        by_cases hc : (isPrimeBool a && (d % a == 0)) = true
        · rw [ite_eq_left hc, List.singleton_append, List.nodup_cons]
          refine ⟨?_, ih hl.2⟩
          intro ha
          simp only [List.mem_flatMap] at ha
          obtain ⟨b, hbtl, hba⟩ := ha
          by_cases hb : (isPrimeBool b && (d % b == 0)) = true
          · rw [ite_eq_left hb, List.mem_singleton] at hba
            subst hba; exact hl.1 hbtl
          · rw [ite_eq_right hb] at hba; cases hba
        · rw [ite_eq_right hc, List.nil_append]
          exact ih hl.2
    have hmap_eq : (primePowers d).map Prod.fst =
        (List.range (d + 1)).flatMap
          (fun p => if isPrimeBool p && (d % p == 0) then [p] else []) := by
      simp only [primePowers, List.map_flatMap]
      congr 1; funext p
      by_cases hc : (isPrimeBool p && (d % p == 0)) = true <;> simp [hc]
    rw [hmap_eq]
    exact hsub _ List.nodup_range
  have hpair : (primePowers d).Pairwise (Function.onFun Nat.Coprime Prod.snd) := by
    have hnd : ∀ l : List (ℕ × ℕ), (l.map Prod.fst).Nodup →
        (∀ pq ∈ l, pq.1.Prime ∧ ∃ e ≥ 1, pq.2 = pq.1 ^ e) →
        l.Pairwise (Function.onFun Nat.Coprime Prod.snd) := by
      intro l hnd hl
      induction l with
      | nil => exact List.Pairwise.nil
      | cons a tl ih =>
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, ih hnd.2 fun pq hpq => hl pq (List.mem_cons_of_mem _ hpq)⟩
        obtain ⟨haP, ea, _, haeq⟩ := hl a List.mem_cons_self
        obtain ⟨hbP, eb, _, hbeq⟩ := hl b (List.mem_cons_of_mem _ hb)
        have hne : a.1 ≠ b.1 := fun h => hnd.1 (h ▸ List.mem_map.2 ⟨b, hb, rfl⟩)
        rw [Function.onFun, haeq, hbeq]
        exact (haP.coprime_iff_not_dvd.2 fun hdvd =>
          hne ((Nat.prime_dvd_prime_iff_eq haP hbP).1 hdvd)).pow ea eb
    exact hnd _ hnodup_fst hspec1
  have hprod : ((primePowers d).map Prod.snd).prod = d := by
    have hfinset : ((primePowers d).map Prod.fst).toFinset = d.primeFactors := by
      ext p
      simp only [List.mem_toFinset, List.mem_map, Nat.mem_primeFactors, ne_eq, hd0,
        not_false_eq_true, and_true]
      constructor
      · rintro ⟨⟨p', q⟩, hmem1, rfl⟩
        obtain ⟨hp, hdvd, _⟩ := (hmem (p', q)).1 hmem1
        exact ⟨hp, hdvd⟩
      · rintro ⟨hp, hdvd⟩
        exact ⟨(p, maxPowDiv d p), (hmem (p, maxPowDiv d p)).2 ⟨hp, hdvd, rfl⟩, rfl⟩
    have h1 : (primePowers d).map Prod.snd =
        ((primePowers d).map Prod.fst).map (fun p => p ^ d.factorization p) := by
      rw [List.map_map]
      refine List.map_congr_left fun pq hpq => ?_
      obtain ⟨hp, hdvd, heq⟩ := (hmem pq).1 hpq
      exact heq.trans (maxPowDiv_spec hd hp hdvd).2
    rw [h1, ← List.prod_toFinset (fun p => p ^ d.factorization p) hnodup_fst, hfinset]
    exact Nat.prod_factorization_pow_eq_self hd0
  exact ⟨hspec1, hpair, hprod⟩

/-! ### `p`-adic Decomposition and List Swapping Primitives -/

/-- Swap elements at positions `i` and `j` of a list (using fallback `dflt`). -/
def listSwap {α : Type*} (dflt : α) (l : List α) (i j : ℕ) : List α :=
  l.zipIdx.map fun p =>
    if p.2 == i then l.getD j dflt else if p.2 == j then l.getD i dflt else p.1

theorem listSwap_length {α : Type*} (dflt : α) (l : List α) (i j : ℕ) :
    (listSwap dflt l i j).length = l.length := by
  simp [listSwap]

theorem listSwap_getElem {α : Type*} (dflt : α) (l : List α) {i j k : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hk : k < l.length) :
    (listSwap dflt l i j)[k]'(by rw [listSwap_length]; exact hk) =
      l[if k = i then j else if k = j then i else k]'(by
        split
        · exact hj
        · split
          · exact hi
          · exact hk) := by
  simp only [listSwap, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  by_cases h1 : k = i
  · subst h1; simp [List.getD_eq_getElem?_getD, hj]
  · by_cases h2 : k = j
    · subst h2; simp [h1, List.getD_eq_getElem?_getD, hi]
    · simp [h1, h2]

@[fun_prop]
theorem computableInPolyTime_listSwap {α : Type} (enc : α ↪ List Bool) (dflt : α) :
    ComputableInPolyTime (fun q : (List α × ℕ) × ℕ => listSwap dflt q.1.1 q.1.2 q.2)
      (encPair (encPair (encList enc) encUnary) encUnary) (encList enc) := by
  unfold listSwap
  let encIn := encPair (encPair (encList enc) encUnary) encUnary
  let encStep := encPair encIn (encPair enc encUnary)
  refine mapWithInput ((zipIdx enc).comp (by fun_prop)) ?_
  have h1 : ComputableInPolyTime (fun r : ((List α × ℕ) × ℕ) × (α × ℕ) => r.1.1.1.getD r.1.2 dflt)
      encStep enc :=
    listGetDWithInput (by fun_prop) (by fun_prop) dflt
  have h2 : ComputableInPolyTime
      (fun r : ((List α × ℕ) × ℕ) × (α × ℕ) => r.1.1.1.getD r.1.1.2 dflt) encStep enc :=
    listGetDWithInput (by fun_prop) (by fun_prop) dflt
  have hc1 : ComputableInPolyTime (fun r : ((List α × ℕ) × ℕ) × (α × ℕ) => r.2.2 == r.1.1.2)
      encStep encBool := by fun_prop
  have hc2 : ComputableInPolyTime (fun r : ((List α × ℕ) × ℕ) × (α × ℕ) => r.2.2 == r.1.2)
      encStep encBool := by fun_prop
  have hr : ComputableInPolyTime (fun r : ((List α × ℕ) × ℕ) × (α × ℕ) => r.2.1)
      encStep enc := by fun_prop
  exact ite' hc1 h1 (ite' hc2 h2 hr)

/-- Strip factors of `p` from `(u, c)` in one step. -/
def padicStep (p : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if decide (p < 2) || (st.1 == 0) then st
  else if st.1 % p == 0 then (st.1 / p, st.2 + 1) else st

@[fun_prop]
theorem computableInPolyTime_padicStep :
    ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => padicStep q.1 q.2)
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
  unfold padicStep
  fun_prop

/-- Compute `(u, v)` with `x = u * p ^ v` and `¬ (p ∣ u)` (when `2 ≤ p` and `0 < x < q`). -/
def padicLoop (p q x : ℕ) : ℕ × ℕ :=
  (padicStep p)^[q] (x, 0)

@[fun_prop]
theorem computableInPolyTime_padicLoop :
    ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => padicLoop r.1.1 r.1.2 r.2)
      (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encUnary) := by
  unfold padicLoop
  refine (iterateWith_spec (par := fun r : (ℕ × ℕ) × ℕ => r.1.1)
    (count := fun r : (ℕ × ℕ) × ℕ => r.1.2)
    (init := fun r : (ℕ × ℕ) × ℕ => (r.2, 0))
    (by fun_prop) (by fun_prop) (by fun_prop)
    computableInPolyTime_padicStep
    (fun r i st => st.1 ≤ r.2 ∧ st.2 ≤ i)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun r _ st _ ⟨h1, h2⟩ => by
      dsimp only [padicStep]
      split
      · exact ⟨h1, by omega⟩
      · split
        · rename_i hc _
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
          exact ⟨(Nat.div_le_self _ _).trans h1, by omega⟩
        · exact ⟨h1, by omega⟩)
    (size := fun r => 2 * r.2 + 1 + r.1.2)
    (polyBounded (by fun_prop))
    (fun r i st hi ⟨h1, h2⟩ => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega)).1

theorem padicLoop_spec {p q x : ℕ} (hp : 2 ≤ p) (hx0 : 0 < x) (hxq : x < q) :
    let uv := padicLoop p q x
    0 < uv.1 ∧ uv.1 ≤ x ∧ x = uv.1 * p ^ uv.2 ∧ ¬ p ∣ uv.1 := by
  let inv (i : ℕ) (st : ℕ × ℕ) : Prop :=
    0 < st.1 ∧ st.1 ≤ x ∧ x = st.1 * p ^ st.2 ∧
      ((¬ p ∣ st.1) ∨ (st.2 = i ∧ p ∣ st.1))
  have htrace : ∀ i, inv i ((padicStep p)^[i] (x, 0)) := by
    intro i
    induction i with
    | zero =>
      refine ⟨hx0, le_rfl, by simp, ?_⟩
      by_cases hdiv : p ∣ x
      · exact Or.inr ⟨rfl, hdiv⟩
      · exact Or.inl hdiv
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hpos, hle, heq, hcase⟩ := ih
      dsimp only [padicStep]
      have hc1 : (decide (p < 2) || (((padicStep p)^[i] (x, 0)).1 == 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, beq_eq_false_iff_ne,
          ne_eq]
        exact ⟨hp, by omega⟩
      rw [hc1, ite_eq_right (by decide)]
      rcases hcase with hndvd | ⟨hsi, hdvd⟩
      · have hmod : ¬ (((padicStep p)^[i] (x, 0)).1 % p == 0) := by
          simpa [Nat.dvd_iff_mod_eq_zero] using hndvd
        rw [ite_eq_right hmod]
        exact ⟨hpos, hle, heq, Or.inl hndvd⟩
      · have hmod : ((padicStep p)^[i] (x, 0)).1 % p == 0 := by
          simpa [Nat.dvd_iff_mod_eq_zero] using hdvd
        rw [ite_eq_left hmod]
        have hpos' : 0 < ((padicStep p)^[i] (x, 0)).1 / p :=
          Nat.div_pos (Nat.le_of_dvd hpos hdvd) (by omega)
        have hle' : ((padicStep p)^[i] (x, 0)).1 / p ≤ x := (Nat.div_le_self _ _).trans hle
        have heq' : x = (((padicStep p)^[i] (x, 0)).1 / p) *
            p ^ (((padicStep p)^[i] (x, 0)).2 + 1) := by
          calc x = ((padicStep p)^[i] (x, 0)).1 * p ^ ((padicStep p)^[i] (x, 0)).2 := heq
            _ = (p * (((padicStep p)^[i] (x, 0)).1 / p)) *
                  p ^ ((padicStep p)^[i] (x, 0)).2 := by rw [Nat.mul_div_cancel' hdvd]
            _ = (((padicStep p)^[i] (x, 0)).1 / p) *
                  p ^ (((padicStep p)^[i] (x, 0)).2 + 1) := by rw [pow_succ]; ring
        refine ⟨hpos', hle', heq', ?_⟩
        by_cases hdiv' : p ∣ ((padicStep p)^[i] (x, 0)).1 / p
        · exact Or.inr ⟨by omega, hdiv'⟩
        · exact Or.inl hdiv'
  obtain ⟨hpos, hle, heq, hcase⟩ := htrace q
  refine ⟨hpos, hle, heq, ?_⟩
  rcases hcase with hndvd | ⟨hsq, _⟩
  · exact hndvd
  · exfalso
    have hpow : p ^ q ≤ x := by
      rw [heq, hsq]
      exact Nat.le_mul_of_pos_left _ hpos
    have h2 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2p : 2 ^ q ≤ p ^ q := Nat.pow_le_pow_left hp q
    omega

/-! ### Diagonal Elimination over `ZMod q` -/

/-- Candidate entry `(val, (i, j))` for a single matrix cell, empty if divisible by `q`. -/
def findPivotCell (p q i x j : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  if x % q == 0 then [] else [((padicLoop p q (x % q)).2, (i, j))]

theorem computableInPolyTime_findPivotCell :
    ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => findPivotCell w.1.1.1 w.1.1.2 w.1.2 w.2.1 w.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encUnary))
      (encList (encPair encUnary (encPair encUnary encUnary))) := by
  unfold findPivotCell
  let encPQI := encPair (encPair encUnary encUnary) encUnary
  let encCell := encPair encUnary encUnary
  let encIn := encPair encPQI encCell
  let encCand := encPair encUnary encCell
  have hp : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => w.1.1.1) encIn encUnary := by fun_prop
  have hq : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => w.1.1.2) encIn encUnary := by fun_prop
  have hmod : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => w.2.1 % w.1.1.2) encIn encUnary := by fun_prop
  have hv : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        (padicLoop w.1.1.1 w.1.1.2 (w.2.1 % w.1.1.2)).2) encIn encUnary :=
    snd' (computableInPolyTime_padicLoop.comp ((hp.prod hq).prod hmod))
  have hi : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => w.1.2) encIn encUnary := by fun_prop
  have hj : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => w.2.2) encIn encUnary := by fun_prop
  have hcond : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) => w.2.1 % w.1.1.2 == 0) encIn encBool := by fun_prop
  have hval : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        ((padicLoop w.1.1.1 w.1.1.2 (w.2.1 % w.1.1.2)).2, (w.1.2, w.2.2)))
      encIn encCand :=
    hv.prod (hi.prod hj)
  exact (ite' hcond (const []) ((cons encCand).comp (hval.prod (const [])))).of_enc_eq
    fun _ => by dsimp only [Function.comp_apply]

/-- All non-zero pivot candidates `(v, (i, j))` in `[k .. m-1] × [k .. n-1]`. -/
def findPivotCands (p q k : ℕ) (M : List (List ℕ)) : List (ℕ × (ℕ × ℕ)) :=
  (M.zipIdx.drop k).flatMap fun pRow =>
    (pRow.1.zipIdx.drop k).flatMap fun pCell =>
      findPivotCell p q pRow.2 pCell.1 pCell.2

theorem computableInPolyTime_findPivotCands :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × List (List ℕ) => findPivotCands r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)))
      (encList (encPair encUnary (encPair encUnary encUnary))) := by
  unfold findPivotCands
  let encPQK := encPair (encPair encUnary encUnary) encUnary
  let encMat := encList (encList encUnary)
  let encIn := encPair encPQK encMat
  let encRow := encPair (encList encUnary) encUnary
  let encRowPair := encPair encIn encRow
  let encCell := encPair encUnary encUnary
  let encCellPair := encPair encRowPair encCell
  let encCand := encPair encUnary encCell
  have hk_in : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × List (List ℕ) => r.1.2) encIn encUnary := by fun_prop
  have hDropM : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × List (List ℕ) => r.2.zipIdx.drop r.1.2)
      encIn (encList encRow) :=
    listDropWithInput ((zipIdx (encList encUnary)).comp (snd encPQK encMat)) hk_in
  have hk_row : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List (List ℕ)) × (List ℕ × ℕ) => p.1.1.2)
      encRowPair encUnary := by fun_prop
  have hDropRow : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × ℕ) × List (List ℕ)) × (List ℕ × ℕ) => p.2.1.zipIdx.drop p.1.1.2)
      encRowPair (encList encCell) :=
    listDropWithInput ((zipIdx encUnary).comp (fst' (snd encIn encRow))) hk_row
  have hcellArg : ComputableInPolyTime
      (fun w : ((((ℕ × ℕ) × ℕ) × List (List ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ) =>
        ((w.1.1.1.1, w.1.2.2), w.2))
      encCellPair (encPair encPQK encCell) := by fun_prop
  have hcell : ComputableInPolyTime
      (fun w : ((((ℕ × ℕ) × ℕ) × List (List ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ) =>
        findPivotCell w.1.1.1.1.1 w.1.1.1.1.2 w.1.2.2 w.2.1 w.2.2)
      encCellPair (encList encCand) :=
    (computableInPolyTime_findPivotCell.comp hcellArg).of_enc_eq fun _ => by
      dsimp only [Function.comp_apply]
  exact flatMapWithInput hDropM (flatMapWithInput hDropRow hcell)

/-- Select the coordinate pair `(i, j)` of a candidate with minimal valuation. -/
def findPivotBest (cs : List (ℕ × (ℕ × ℕ))) : ℕ × ℕ :=
  (cs.tail.foldl (fun b c => if c.1 < b.1 then c else b) (cs.headD (0, (0, 0)))).2

theorem computableInPolyTime_findPivotBest :
    ComputableInPolyTime findPivotBest
      (encList (encPair encUnary (encPair encUnary encUnary))) (encPair encUnary encUnary) := by
  let encCand := encPair encUnary (encPair encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => if p.2.1 < p.1.1 then p.2 else p.1)
      (encPair encCand encCand) encCand := by
    have hlt : ComputableInPolyTime
        (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) => decide (p.2.1 < p.1.1))
        (encPair encCand encCand) encBool := by fun_prop
    exact (ite' hlt (snd encCand encCand) (fst encCand encCand)).of_enc_eq fun p => by
      simp [decide_eq_true_eq]
  have hsz : ComputableInPolyTime
      (fun cs : List (ℕ × (ℕ × ℕ)) =>
        (encList encCand cs).length + (encCand (0, (0, 0))).length)
      (encList encCand) encUnary := by fun_prop
  exact snd' (foldl_spec (encA := encCand) (encL := encList encCand) (encB := encCand)
    (list := fun cs => cs.tail)
    (init := fun cs => cs.headD (0, (0, 0)))
    (step := fun b c => if c.1 < b.1 then c else b)
    (listTail encCand) (listHeadDWithInput id' (const (0, (0, 0)))) hstep
    (fun cs _ b => (encCand b).length ≤
      (encList encCand cs).length + (encCand (0, (0, 0))).length)
    (fun cs => by
      cases cs with
      | nil => simp [List.headD]
      | cons a tl =>
        simp only [List.headD_cons]
        exact (SizedListEncoding.length_elem_le (encA := encCand) (encL := encList encCand)
          (a :: tl) a List.mem_cons_self).trans (Nat.le_add_right _ _))
    (fun cs consumed b v hpre hb => by
      split
      · have hv_mem : v ∈ cs := List.mem_of_mem_tail (hpre.subset (by simp))
        exact (SizedListEncoding.length_elem_le (encA := encCand) (encL := encList encCand)
          cs v hv_mem).trans (Nat.le_add_right _ _)
      · exact hb)
    (size := fun cs => (encList encCand cs).length + (encCand (0, (0, 0))).length)
    (polyBounded hsz)
    (fun _ _ _ _ hb => hb)).1

/-- Find a nonzero entry `(i, j)` in `[k .. m-1] × [k .. n-1]` minimizing `p`-adic valuation. -/
def findPivot (p q k : ℕ) (M : List (List ℕ)) : Option (ℕ × ℕ) :=
  let cands := findPivotCands p q k M
  if cands.isEmpty then none else some (findPivotBest cands)

theorem computableInPolyTime_findPivot :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × List (List ℕ) => findPivot r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList (encList encUnary)))
      (encOption (encPair encUnary encUnary)) := by
  let encCand := encPair encUnary (encPair encUnary encUnary)
  have hcands := computableInPolyTime_findPivotCands
  exact ite' ((listIsEmpty' encCand).comp hcands)
    (const none) ((optionSome (encPair encUnary encUnary)).comp
      (computableInPolyTime_findPivotBest.comp hcands))

/-- Swap pivot row `(k, i0)` and pivot column `(k, j0)`. -/
def swapPivot (k i0 j0 : ℕ) (M : List (List ℕ)) (b : List ℕ) :
    List (List ℕ) × List ℕ :=
  let M1 := listSwap [] M k i0
  let b1 := listSwap 0 b k i0
  (M1.map fun row => listSwap 0 row k j0, b1)

theorem computableInPolyTime_swapPivot :
    ComputableInPolyTime
      (fun r : (ℕ × (ℕ × ℕ)) × (List (List ℕ) × List ℕ) =>
        swapPivot r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2)
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair (encList (encList encUnary)) (encList encUnary)))
      (encPair (encList (encList encUnary)) (encList encUnary)) := by
  let encIn := encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair (encList (encList encUnary)) (encList encUnary))
  let encSwapMat := encPair (encPair (encList (encList encUnary)) encUnary) encUnary
  let encSwapVec := encPair (encPair (encList encUnary) encUnary) encUnary
  let encRowStep := encPair encIn (encList encUnary)
  have hArgM1 : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × ℕ)) × (List (List ℕ) × List ℕ) => ((r.2.1, r.1.1), r.1.2.1))
      encIn encSwapMat := by fun_prop
  have hM1 : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × ℕ)) × (List (List ℕ) × List ℕ) => listSwap [] r.2.1 r.1.1 r.1.2.1)
      encIn (encList (encList encUnary)) :=
    (computableInPolyTime_listSwap (encList encUnary) []).comp hArgM1
  have hArgB1 : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × ℕ)) × (List (List ℕ) × List ℕ) => ((r.2.2, r.1.1), r.1.2.1))
      encIn encSwapVec := by fun_prop
  have hb1 : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × ℕ)) × (List (List ℕ) × List ℕ) => listSwap 0 r.2.2 r.1.1 r.1.2.1)
      encIn (encList encUnary) :=
    (computableInPolyTime_listSwap encUnary 0).comp hArgB1
  have hArgRow : ComputableInPolyTime
      (fun w : ((ℕ × (ℕ × ℕ)) × (List (List ℕ) × List ℕ)) × List ℕ =>
        ((w.2, w.1.1.1), w.1.1.2.2))
      encRowStep encSwapVec := by fun_prop
  have hM2 : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × ℕ)) × (List (List ℕ) × List ℕ) =>
        (listSwap [] r.2.1 r.1.1 r.1.2.1).map fun row => listSwap 0 row r.1.1 r.1.2.2)
      encIn (encList (encList encUnary)) :=
    mapWithInput hM1 ((computableInPolyTime_listSwap encUnary 0).comp hArgRow)
  exact (hM2.prod hb1).of_enc_eq fun _ => rfl

/-- Compute `(pv, uInv)` for pivot entry `x0 = u * pv`. -/
def pivotParams (p q x0 : ℕ) : ℕ × ℕ :=
  let u := (padicLoop p q x0).1
  (x0 / u, ((List.range q).find? fun z => (u * z) % q == 1).getD 0)

theorem computableInPolyTime_pivotParams :
    ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ => pivotParams r.1.1 r.1.2 r.2)
      (encPair (encPair encUnary encUnary) encUnary) (encPair encUnary encUnary) := by
  unfold pivotParams
  have hu : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ => (padicLoop r.1.1 r.1.2 r.2).1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    fst' computableInPolyTime_padicLoop
  have hpv : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ => r.2 / (padicLoop r.1.1 r.1.2 r.2).1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    unary_div' (snd _ _) hu
  have huInv : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ =>
        ((List.range r.1.2).find? fun z => ((padicLoop r.1.1 r.1.2 r.2).1 * z) % r.1.2 == 1).getD 0)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    refine optionGetDWithInput
      (findWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_) (const 0)
    have hu_w := hu.comp (fst (encPair (encPair encUnary encUnary) encUnary) encUnary)
    exact unary_beq (unary_mod' (unary_mul' hu_w (snd _ _)) (by fun_prop)) (const 1)
  exact hpv.prod huInv

/-- Scale row `k` of `(M, b)` by `uInv` modulo `q`. -/
def scaleRow (q k uInv : ℕ) (M : List (List ℕ)) (b : List ℕ) : List (List ℕ) × List ℕ :=
  (M.zipIdx.map fun pRow =>
    if pRow.2 == k then pRow.1.map (fun x => (uInv * x) % q) else pRow.1,
   b.zipIdx.map fun py => if py.2 == k then (uInv * py.1) % q else py.1)

theorem computableInPolyTime_scaleRow :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
        scaleRow r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encList (encList encUnary)) (encList encUnary)))
      (encPair (encList (encList encUnary)) (encList encUnary)) := by
  unfold scaleRow
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encPair (encList (encList encUnary)) (encList encUnary))
  let encRowStep := encPair encIn (encPair (encList encUnary) encUnary)
  let encVecStep := encPair encIn (encPair encUnary encUnary)
  let encElemStep := encPair encRowStep encUnary
  have hM : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
        r.2.1.zipIdx.map fun pRow =>
          if pRow.2 == r.1.1.2 then pRow.1.map (fun x => (r.1.2 * x) % r.1.1.1) else pRow.1)
      encIn (encList (encList encUnary)) := by
    refine mapWithInput ((zipIdx (encList encUnary)).comp (by fun_prop)) ?_
    have hc : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
          w.2.2 == w.1.1.1.2) encRowStep encBool := by fun_prop
    have hmap : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
          w.2.1.map fun x => (w.1.1.2 * x) % w.1.1.1.1)
        encRowStep (encList encUnary) := by
      refine mapWithInput (fst' (snd encIn (encPair (encList encUnary) encUnary))) ?_
      have huInv : ComputableInPolyTime
          (fun z : ((((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ)) × ℕ =>
            z.1.1.1.2) encElemStep encUnary := by fun_prop
      have hq : ComputableInPolyTime
          (fun z : ((((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ)) × ℕ =>
            z.1.1.1.1.1) encElemStep encUnary := by fun_prop
      have hx : ComputableInPolyTime
          (fun z : ((((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ)) × ℕ =>
            z.2) encElemStep encUnary := by fun_prop
      exact unary_mod' (unary_mul' huInv hx) hq
    have hrow : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) => w.2.1)
        encRowStep (encList encUnary) := by fun_prop
    exact ite' hc hmap hrow
  have hb : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
        r.2.2.zipIdx.map fun py =>
          if py.2 == r.1.1.2 then (r.1.2 * py.1) % r.1.1.1 else py.1)
      encIn (encList encUnary) := by
    refine mapWithInput ((zipIdx encUnary).comp (by fun_prop)) ?_
    have hc : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) =>
          w.2.2 == w.1.1.1.2) encVecStep encBool := by fun_prop
    have ht : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) =>
          (w.1.1.2 * w.2.1) % w.1.1.1.1) encVecStep encUnary := by fun_prop
    have hf : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) => w.2.1)
        encVecStep encUnary := by fun_prop
    exact ite' hc ht hf
  exact hM.prod hb

/-- Eliminate column `k` in rows `i > k` using row `k` (mod `q`, where `pv = M[k][k]`). -/
def elimRows (q pv k : ℕ) (M : List (List ℕ)) (b : List ℕ) : List (List ℕ) × List ℕ :=
  let rk := M.getD k []
  let bk := b.getD k 0
  (M.zipIdx.map fun pRow =>
    if k < pRow.2 then
      (pRow.1.zip rk).map fun ar =>
        (ar.1 + (q - ((pRow.1.getD k 0) / pv) % q) * ar.2) % q
    else pRow.1,
   b.zipIdx.map fun py =>
    if k < py.2 then
      (py.1 + (q - (((M.getD py.2 []).getD k 0) / pv) % q) * bk) % q
    else py.1)

theorem computableInPolyTime_elimRows :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
        elimRows r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encList (encList encUnary)) (encList encUnary)))
      (encPair (encList (encList encUnary)) (encList encUnary)) := by
  unfold elimRows
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encPair (encList (encList encUnary)) (encList encUnary))
  let encRowPair := encPair encIn (encPair (encList encUnary) encUnary)
  let encElemPair := encPair encRowPair (encPair encUnary encUnary)
  let encIdxPair := encPair encIn (encPair encUnary encUnary)
  have hM : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
        r.2.1.zipIdx.map fun pRow =>
          if r.1.2 < pRow.2 then
            (pRow.1.zip (r.2.1.getD r.1.2 [])).map fun ar =>
              (ar.1 + (r.1.1.1 - (pRow.1.getD r.1.2 0 / r.1.1.2) % r.1.1.1) * ar.2) % r.1.1.1
          else pRow.1)
      encIn (encList (encList encUnary)) := by
    refine mapWithInput ((zipIdx (encList encUnary)).comp (by fun_prop)) ?_
    have hrk : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
          w.1.2.1.getD w.1.1.2 [])
        encRowPair (encList encUnary) :=
      listGetDWithInput (by fun_prop) (by fun_prop) []
    have hzip : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
          w.2.1.zip (w.1.2.1.getD w.1.1.2 []))
        encRowPair (encList (encPair encUnary encUnary)) :=
      (zip encUnary encUnary).comp
        ((fst' (snd encIn (encPair (encList encUnary) encUnary))).prod hrk)
    have hrow : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
          (w.2.1.zip (w.1.2.1.getD w.1.1.2 [])).map fun ar =>
            (ar.1 + (w.1.1.1.1 - ((w.2.1.getD w.1.1.2 0) / w.1.1.1.2) % w.1.1.1.1) * ar.2) %
              w.1.1.1.1)
        encRowPair (encList encUnary) := by
      refine mapWithInput hzip ?_
      have hzk : ComputableInPolyTime (fun z : ((((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) ×
          (List ℕ × ℕ)) × (ℕ × ℕ) => z.1.1.1.2) encElemPair encUnary := by fun_prop
      have hzrow : ComputableInPolyTime (fun z : ((((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) ×
          (List ℕ × ℕ)) × (ℕ × ℕ) => z.1.2.1) encElemPair (encList encUnary) := by fun_prop
      have hzq : ComputableInPolyTime (fun z : ((((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) ×
          (List ℕ × ℕ)) × (ℕ × ℕ) => z.1.1.1.1.1) encElemPair encUnary := by fun_prop
      have hzp : ComputableInPolyTime (fun z : ((((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) ×
          (List ℕ × ℕ)) × (ℕ × ℕ) => z.1.1.1.1.2) encElemPair encUnary := by fun_prop
      have hza1 : ComputableInPolyTime (fun z : ((((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) ×
          (List ℕ × ℕ)) × (ℕ × ℕ) => z.2.1) encElemPair encUnary := by fun_prop
      have hza2 : ComputableInPolyTime (fun z : ((((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) ×
          (List ℕ × ℕ)) × (ℕ × ℕ) => z.2.2) encElemPair encUnary := by fun_prop
      have hc := unary_div' (listGetDWithInput hzrow hzk 0) hzp
      exact unary_mod' (unary_add' hza1 (unary_mul' (unary_sub' hzq (unary_mod' hc hzq)) hza2)) hzq
    have hlt : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
          decide (w.1.1.2 < w.2.2)) encRowPair encBool := by fun_prop
    have hrw : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) => w.2.1)
        encRowPair (encList encUnary) := by fun_prop
    exact (ite' hlt hrow hrw).of_enc_eq fun w => by simp [decide_eq_true_eq]
  have hb : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
        r.2.2.zipIdx.map fun py =>
          if r.1.2 < py.2 then
            (py.1 + (r.1.1.1 - ((r.2.1.getD py.2 []).getD r.1.2 0 / r.1.1.2) % r.1.1.1) *
              (r.2.2.getD r.1.2 0)) % r.1.1.1
          else py.1)
      encIn (encList encUnary) := by
    refine mapWithInput ((zipIdx encUnary).comp (by fun_prop)) ?_
    have hmi : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) =>
          w.1.2.1.getD w.2.2 [])
        encIdxPair (encList encUnary) :=
      listGetDWithInput (by fun_prop) (by fun_prop) []
    have hk : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) => w.1.1.2)
        encIdxPair encUnary := by fun_prop
    have hpv : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) => w.1.1.1.2)
        encIdxPair encUnary := by fun_prop
    have hq : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) => w.1.1.1.1)
        encIdxPair encUnary := by fun_prop
    have hy : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) => w.2.1)
        encIdxPair encUnary := by fun_prop
    have hmij : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) =>
          (w.1.2.1.getD w.2.2 []).getD w.1.1.2 0)
        encIdxPair encUnary :=
      listGetDWithInput hmi hk 0
    have hbk : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) =>
          w.1.2.2.getD w.1.1.2 0)
        encIdxPair encUnary :=
      listGetDWithInput (by fun_prop) hk 0
    have hc := unary_div' hmij hpv
    have hmod := unary_mod' (unary_add' hy (unary_mul' (unary_sub' hq (unary_mod' hc hq)) hbk)) hq
    have hlt : ComputableInPolyTime
        (fun w : (((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) =>
          decide (w.1.1.2 < w.2.2)) encIdxPair encBool := by fun_prop
    exact (ite' hlt hmod hy).of_enc_eq fun w => by simp [decide_eq_true_eq]
  exact hM.prod hb

/-- Zero out columns `j > k` in row `k` (representing column elimination). -/
def zeroRowTail (k : ℕ) (M : List (List ℕ)) : List (List ℕ) :=
  M.zipIdx.map fun pRow =>
    if pRow.2 == k then pRow.1.zipIdx.map fun px => if k < px.2 then 0 else px.1 else pRow.1

theorem computableInPolyTime_zeroRowTail :
    ComputableInPolyTime (fun r : ℕ × List (List ℕ) => zeroRowTail r.1 r.2)
      (encPair encUnary (encList (encList encUnary))) (encList (encList encUnary)) := by
  unfold zeroRowTail
  let encIn := encPair encUnary (encList (encList encUnary))
  let encRowStep := encPair encIn (encPair (encList encUnary) encUnary)
  let encCellStep := encPair encRowStep (encPair encUnary encUnary)
  refine mapWithInput ((zipIdx (encList encUnary)).comp (by fun_prop)) ?_
  have hrow : ComputableInPolyTime
      (fun w : (ℕ × List (List ℕ)) × (List ℕ × ℕ) =>
        w.2.1.zipIdx.map fun px => if w.1.1 < px.2 then 0 else px.1)
      encRowStep (encList encUnary) := by
    refine mapWithInput
      ((zipIdx encUnary).comp (fst' (snd encIn (encPair (encList encUnary) encUnary)))) ?_
    have hlt : ComputableInPolyTime
        (fun z : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ) => decide (z.1.1.1 < z.2.2))
        encCellStep encBool := by fun_prop
    have hx : ComputableInPolyTime
        (fun z : ((ℕ × List (List ℕ)) × (List ℕ × ℕ)) × (ℕ × ℕ) => z.2.1)
        encCellStep encUnary := by fun_prop
    exact (ite' hlt (const 0) hx).of_enc_eq fun z => by simp [decide_eq_true_eq]
  have hc : ComputableInPolyTime
      (fun w : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => w.2.2 == w.1.1)
      encRowStep encBool := by fun_prop
  have helse : ComputableInPolyTime
      (fun w : (ℕ × List (List ℕ)) × (List ℕ × ℕ) => w.2.1)
      encRowStep (encList encUnary) := by fun_prop
  exact ite' hc hrow helse

/-- Combined scaling + row elimination + tail zeroing on swapped `(M2, b1)`. -/
def elimCore (q k pv uInv : ℕ) (M : List (List ℕ)) (b : List ℕ) : List (List ℕ) × List ℕ :=
  let st3 := scaleRow q k uInv M b
  let st4 := elimRows q pv k st3.1 st3.2
  (zeroRowTail k st4.1, st4.2)

theorem computableInPolyTime_elimCore :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × (ℕ × ℕ)) × (List (List ℕ) × List ℕ) =>
        elimCore r.1.1.1 r.1.1.2 r.1.2.1 r.1.2.2 r.2.1 r.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair (encList (encList encUnary)) (encList encUnary)))
      (encPair (encList (encList encUnary)) (encList encUnary)) := by
  let encP2 := encPair encUnary encUnary
  let encP4 := encPair encP2 encP2
  let encMat := encPair (encList (encList encUnary)) (encList encUnary)
  let h1 := fst encP4 encMat
  let hqk := fst' h1
  let hst3 := (computableInPolyTime_scaleRow.comp
    ((hqk.prod (snd' (snd' h1))).prod (snd encP4 encMat))).of_enc_eq fun _ => rfl
  let hst4 := (computableInPolyTime_elimRows.comp
    ((((fst' hqk).prod (fst' (snd' h1))).prod (snd' hqk)).prod hst3)).of_enc_eq fun _ => rfl
  exact ((computableInPolyTime_zeroRowTail.comp ((snd' hqk).prod (fst' hst4))).prod
    (snd' hst4)).of_enc_eq fun _ => rfl

/-- One diagonalization step at pivot index `k`. -/
def elimStep (pq : ℕ × ℕ) (st : ℕ × (List (List ℕ) × List ℕ)) :
    ℕ × (List (List ℕ) × List ℕ) :=
  let p := pq.1
  let q := pq.2
  let k := st.1
  let M := st.2.1
  let b := st.2.2
  if q < 2 then (k + 1, (M, b))
  else
    let piv := findPivot p q k M
    if piv.isNone then (k + 1, (M, b))
    else
      let ij := piv.getD (0, 0)
      let st2 := swapPivot k ij.1 ij.2 M b
      let x0 := ((st2.1.getD k []).getD k 0) % q
      let pars := pivotParams p q x0
      (k + 1, elimCore q k pars.1 pars.2 st2.1 st2.2)

theorem computableInPolyTime_elimStep :
    ComputableInPolyTime
      (fun arg : (ℕ × ℕ) × (ℕ × (List (List ℕ) × List ℕ)) => elimStep arg.1 arg.2)
      (encPair (encPair encUnary encUnary)
        (encPair encUnary (encPair (encList (encList encUnary)) (encList encUnary))))
      (encPair encUnary (encPair (encList (encList encUnary)) (encList encUnary))) := by
  let encPQ := encPair encUnary encUnary
  let encMat := encPair (encList (encList encUnary)) (encList encUnary)
  let encState := encPair encUnary encMat
  let hpq := fst encPQ encState
  let hst := snd encPQ encState
  let hq := snd' hpq
  let hk := fst' hst
  let hstMat := snd' hst
  let hpiv := (computableInPolyTime_findPivot.comp
    ((hpq.prod hk).prod (fst' hstMat))).of_enc_eq fun _ => rfl
  let hst2 := (computableInPolyTime_swapPivot.comp
    ((hk.prod (optionGetDWithInput hpiv (const (0, 0)))).prod hstMat)).of_enc_eq fun _ => rfl
  let hx0 := unary_mod' (listGetDWithInput (listGetDWithInput (fst' hst2) hk []) hk 0) hq
  let hpars := (computableInPolyTime_pivotParams.comp (hpq.prod hx0)).of_enc_eq fun _ => rfl
  let hk1 := unary_add' hk (const 1)
  let hcore := (hk1.prod
    (computableInPolyTime_elimCore.comp (((hq.prod hk).prod hpars).prod hst2))).of_enc_eq
      fun _ => rfl
  let hnone := bool_not.comp (optionIsSome hpiv)
  let hnoop := hk1.prod hstMat
  exact (ite' (unary_lt' hq (const 2)) hnoop (ite' hnone hnoop hcore)).of_enc_eq fun x => by
    simp only [elimStep, encMat, decide_eq_true_eq, Prod.mk.eta, Function.comp_apply]
    cases findPivot x.1.1 x.1.2 x.2.1 x.2.2.1 <;> simp

/-- Check solvability of a diagonal system `M x = b` modulo `q`. -/
def checkDiag (q : ℕ) (M : List (List ℕ)) (b : List ℕ) : Bool :=
  M.zipIdx.all fun p =>
    if p.2 < p.1.length then
      (List.range q).any fun y => ((p.1.getD p.2 0 % q) * y) % q == (b.getD p.2 0 % q)
    else
      (b.getD p.2 0 % q) == 0

theorem computableInPolyTime_checkDiag :
    ComputableInPolyTime
      (fun r : ℕ × (List (List ℕ) × List ℕ) => checkDiag r.1 r.2.1 r.2.2)
      (encPair encUnary (encPair (encList (encList encUnary)) (encList encUnary))) encBool := by
  unfold checkDiag
  let encIn := encPair encUnary (encPair (encList (encList encUnary)) (encList encUnary))
  let encRow := encPair encIn (encPair (encList encUnary) encUnary)
  refine allWithInput ((zipIdx (encList encUnary)).comp (by fun_prop)) ?_
  have hbi : ComputableInPolyTime
      (fun w : (ℕ × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
        w.1.2.2.getD w.2.2 0 % w.1.1) encRow encUnary :=
    unary_mod' (listGetDWithInput (by fun_prop) (by fun_prop) 0) (by fun_prop)
  have hmii : ComputableInPolyTime
      (fun w : (ℕ × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
        w.2.1.getD w.2.2 0 % w.1.1) encRow encUnary :=
    unary_mod' (listGetDWithInput (by fun_prop) (by fun_prop) 0) (by fun_prop)
  have hany : ComputableInPolyTime
      (fun w : (ℕ × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
        (List.range w.1.1).any fun y => ((w.2.1.getD w.2.2 0 % w.1.1) * y) % w.1.1 ==
          w.1.2.2.getD w.2.2 0 % w.1.1) encRow encBool := by
    refine anyWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
    exact unary_beq (unary_mod' (unary_mul' (hmii.comp (fst encRow encUnary))
      (snd encRow encUnary)) (by fun_prop)) (hbi.comp (fst encRow encUnary))
  have hlt : ComputableInPolyTime
      (fun w : (ℕ × (List (List ℕ) × List ℕ)) × (List ℕ × ℕ) =>
        decide (w.2.2 < w.2.1.length)) encRow encBool :=
    unary_lt' (by fun_prop) ((length_list encUnary).comp (by fun_prop))
  exact (ite' hlt hany (unary_beq hbi (const 0))).of_enc_eq fun w => by
    simp [decide_eq_true_eq]

/-- Full `ZMod q` linear system solver via diagonalization. -/
def solveLinearModQ (p q n : ℕ) (M : List (List ℕ)) (b : List ℕ) : Bool :=
  if q < 2 then true
  else
    let M0 := M.map (·.map (· % q))
    let b0 := b.map (· % q)
    let fin := (elimStep (p, q))^[n] (0, (M0, b0))
    checkDiag q fin.2.1 fin.2.2

theorem listSwap_eq {α : Type*} (dflt : α) (l : List α) (i j : ℕ) :
    listSwap dflt l i j = l.zipIdx.map (fun p =>
      if p.2 == i then l.getD j dflt else if p.2 == j then l.getD i dflt else p.1) := rfl

theorem findPivotCell_eq (p q i x j : ℕ) :
    findPivotCell p q i x j =
      if x % q == 0 then [] else [((padicLoop p q (x % q)).2, (i, j))] := rfl

theorem findPivotCands_eq (p q k : ℕ) (M : List (List ℕ)) :
    findPivotCands p q k M = (M.zipIdx.drop k).flatMap (fun pRow =>
      (pRow.1.zipIdx.drop k).flatMap fun pCell => findPivotCell p q pRow.2 pCell.1 pCell.2) := rfl

theorem findPivotBest_eq (cs : List (ℕ × (ℕ × ℕ))) :
    findPivotBest cs =
      (cs.tail.foldl (fun b c => if c.1 < b.1 then c else b) (cs.headD (0, (0, 0)))).2 := rfl

theorem findPivot_eq (p q k : ℕ) (M : List (List ℕ)) :
    findPivot p q k M =
      let cands := findPivotCands p q k M
      if cands.isEmpty then none else some (findPivotBest cands) := rfl

theorem swapPivot_eq (k i0 j0 : ℕ) (M : List (List ℕ)) (b : List ℕ) :
    swapPivot k i0 j0 M b =
      ((listSwap [] M k i0).map (fun row => listSwap 0 row k j0), listSwap 0 b k i0) := rfl

theorem pivotParams_eq (p q x0 : ℕ) :
    pivotParams p q x0 =
      let u := (padicLoop p q x0).1
      (x0 / u, ((List.range q).find? fun z => (u * z) % q == 1).getD 0) := rfl

theorem scaleRow_eq (q k uInv : ℕ) (M : List (List ℕ)) (b : List ℕ) :
    scaleRow q k uInv M b =
      (M.zipIdx.map (fun pRow =>
        if pRow.2 == k then pRow.1.map (fun x => (uInv * x) % q) else pRow.1),
       b.zipIdx.map fun py => if py.2 == k then (uInv * py.1) % q else py.1) := rfl

theorem elimRows_eq (q pv k : ℕ) (M : List (List ℕ)) (b : List ℕ) :
    elimRows q pv k M b =
      (M.zipIdx.map (fun pRow =>
        if k < pRow.2 then
          (pRow.1.zip (M.getD k [])).map fun ar =>
            (ar.1 + (q - ((pRow.1.getD k 0) / pv) % q) * ar.2) % q
        else pRow.1),
       b.zipIdx.map fun py =>
        if k < py.2 then
          (py.1 + (q - (((M.getD py.2 []).getD k 0) / pv) % q) * (b.getD k 0)) % q
        else py.1) := rfl

theorem zeroRowTail_eq (k : ℕ) (M : List (List ℕ)) :
    zeroRowTail k M = M.zipIdx.map (fun pRow =>
      if pRow.2 == k then pRow.1.zipIdx.map fun px => if k < px.2 then 0 else px.1
      else pRow.1) := rfl

theorem elimStep_eq (pq : ℕ × ℕ) (st : ℕ × (List (List ℕ) × List ℕ)) :
    elimStep pq st =
      if pq.2 < 2 then (st.1 + 1, (st.2.1, st.2.2))
      else
        let piv := findPivot pq.1 pq.2 st.1 st.2.1
        if piv.isNone then (st.1 + 1, (st.2.1, st.2.2))
        else
          let ij := piv.getD (0, 0)
          let st2 := swapPivot st.1 ij.1 ij.2 st.2.1 st.2.2
          let pars := pivotParams pq.1 pq.2 (((st2.1.getD st.1 []).getD st.1 0) % pq.2)
          (st.1 + 1, elimCore pq.2 st.1 pars.1 pars.2 st2.1 st2.2) := rfl

theorem checkDiag_eq (q : ℕ) (M : List (List ℕ)) (b : List ℕ) :
    checkDiag q M b = M.zipIdx.all (fun p =>
      if p.2 < p.1.length then
        (List.range q).any fun y => ((p.1.getD p.2 0 % q) * y) % q == (b.getD p.2 0 % q)
      else (b.getD p.2 0 % q) == 0) := rfl

theorem solveLinearModQ_eq (p q n : ℕ) (M : List (List ℕ)) (b : List ℕ) :
    solveLinearModQ p q n M b =
      if q < 2 then true
      else
        let fin := (elimStep (p, q))^[n] (0, (M.map (·.map (· % q)), b.map (· % q)))
        checkDiag q fin.2.1 fin.2.2 := rfl


private theorem mem_of_mem_zipIdx_pair {α : Type*} {l : List α} {x : α} {i : ℕ}
    (h : (x, i) ∈ l.zipIdx) : x ∈ l := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 h
  rw [List.length_zipIdx] at hk
  rw [List.getElem_zipIdx] at hget
  have hx : l[k] = x := congrArg Prod.fst hget
  exact hx ▸ List.getElem_mem hk

private theorem list_getD_mem {α : Type*} (dflt : α) (l : List α) (j : ℕ) :
    l.getD j dflt = dflt ∨ l.getD j dflt ∈ l := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : l[j]? with
  | none => left; rfl
  | some a => right; exact List.mem_of_getElem? hg

private theorem swapPivot_preserves {k i0 j0 q B : ℕ} (hq : 0 < q)
    {M : List (List ℕ)} {b : List ℕ}
    (hrow : ∀ row ∈ M, row.length ≤ B)
    (hM : ∀ row ∈ M, ∀ x ∈ row, x < q)
    (hb : ∀ y ∈ b, y < q) :
    let st := swapPivot k i0 j0 M b
    st.1.length = M.length ∧ st.2.length = b.length ∧
    (∀ row ∈ st.1, row.length ≤ B) ∧
    (∀ row ∈ st.1, ∀ x ∈ row, x < q) ∧
    (∀ y ∈ st.2, y < q) := by
  have hswapM : ∀ row ∈ listSwap [] M k i0, row.length ≤ B ∧ ∀ x ∈ row, x < q := by
    intro row hr
    simp only [listSwap, List.mem_map] at hr
    obtain ⟨⟨rw0, _⟩, hr0, rfl⟩ := hr
    have hrw0 : rw0 ∈ M := mem_of_mem_zipIdx_pair hr0
    split
    · rcases list_getD_mem [] M i0 with h | h
      · rw [h]; exact ⟨Nat.zero_le _, fun _ hx => by cases hx⟩
      · exact ⟨hrow _ h, hM _ h⟩
    · split
      · rcases list_getD_mem [] M k with h | h
        · rw [h]; exact ⟨Nat.zero_le _, fun _ hx => by cases hx⟩
        · exact ⟨hrow _ h, hM _ h⟩
      · exact ⟨hrow _ hrw0, hM _ hrw0⟩
  refine ⟨by simp [swapPivot, listSwap_length], by simp [swapPivot, listSwap_length], ?_, ?_, ?_⟩
  · intro row hr
    simp only [swapPivot, List.mem_map] at hr
    obtain ⟨rw1, hrw1, rfl⟩ := hr
    rw [listSwap_length]
    exact (hswapM rw1 hrw1).1
  · intro row hr x hx
    simp only [swapPivot, List.mem_map] at hr
    obtain ⟨rw1, hrw1, rfl⟩ := hr
    have hx1 := (hswapM rw1 hrw1).2
    simp only [listSwap, List.mem_map] at hx
    obtain ⟨⟨x0, _⟩, hx0, rfl⟩ := hx
    have hx0' : x0 ∈ rw1 := mem_of_mem_zipIdx_pair hx0
    split
    · rcases list_getD_mem 0 rw1 j0 with h | h
      · rw [h]; exact hq
      · exact hx1 _ h
    · split
      · rcases list_getD_mem 0 rw1 k with h | h
        · rw [h]; exact hq
        · exact hx1 _ h
      · exact hx1 _ hx0'
  · intro y hy
    simp only [swapPivot, listSwap, List.mem_map] at hy
    obtain ⟨⟨y0, _⟩, hy0, rfl⟩ := hy
    have hy0' : y0 ∈ b := mem_of_mem_zipIdx_pair hy0
    split
    · rcases list_getD_mem 0 b i0 with h | h
      · rw [h]; exact hq
      · exact hb _ h
    · split
      · rcases list_getD_mem 0 b k with h | h
        · rw [h]; exact hq
        · exact hb _ h
      · exact hb _ hy0'

private theorem elimCore_preserves {q k pv uInv B : ℕ} (hq : 0 < q)
    {M : List (List ℕ)} {b : List ℕ}
    (hrow : ∀ row ∈ M, row.length ≤ B)
    (hM : ∀ row ∈ M, ∀ x ∈ row, x < q)
    (hb : ∀ y ∈ b, y < q) :
    let st := elimCore q k pv uInv M b
    st.1.length = M.length ∧ st.2.length = b.length ∧
    (∀ row ∈ st.1, row.length ≤ B) ∧
    (∀ row ∈ st.1, ∀ x ∈ row, x < q) ∧
    (∀ y ∈ st.2, y < q) := by
  have hs3 : (scaleRow q k uInv M b).1.length = M.length ∧
      (scaleRow q k uInv M b).2.length = b.length ∧
      (∀ row ∈ (scaleRow q k uInv M b).1, row.length ≤ B) ∧
      (∀ row ∈ (scaleRow q k uInv M b).1, ∀ x ∈ row, x < q) ∧
      (∀ y ∈ (scaleRow q k uInv M b).2, y < q) := by
    refine ⟨by simp [scaleRow], by simp [scaleRow], ?_, ?_, ?_⟩
    · intro row hr
      simp only [scaleRow, List.mem_map] at hr
      obtain ⟨⟨rw0, _⟩, hrw0, rfl⟩ := hr
      have hrw0' : rw0 ∈ M := mem_of_mem_zipIdx_pair hrw0
      split <;> [simpa using hrow _ hrw0'; exact hrow _ hrw0']
    · intro row hr x hx
      simp only [scaleRow, List.mem_map] at hr
      obtain ⟨⟨rw0, _⟩, hrw0, rfl⟩ := hr
      have hrw0' : rw0 ∈ M := mem_of_mem_zipIdx_pair hrw0
      split at hx
      · simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.mod_lt _ hq
      · exact hM _ hrw0' x hx
    · intro y hy
      simp only [scaleRow, List.mem_map] at hy
      obtain ⟨⟨y0, _⟩, hy0, rfl⟩ := hy
      have hy0' : y0 ∈ b := mem_of_mem_zipIdx_pair hy0
      split
      · exact Nat.mod_lt _ hq
      · exact hb _ hy0'
  have hs4 : (elimRows q pv k (scaleRow q k uInv M b).1 (scaleRow q k uInv M b).2).1.length =
        M.length ∧
      (elimRows q pv k (scaleRow q k uInv M b).1 (scaleRow q k uInv M b).2).2.length =
        b.length ∧
      (∀ row ∈ (elimRows q pv k (scaleRow q k uInv M b).1
        (scaleRow q k uInv M b).2).1, row.length ≤ B) ∧
      (∀ row ∈ (elimRows q pv k (scaleRow q k uInv M b).1
        (scaleRow q k uInv M b).2).1, ∀ x ∈ row, x < q) ∧
      (∀ y ∈ (elimRows q pv k (scaleRow q k uInv M b).1
        (scaleRow q k uInv M b).2).2, y < q) := by
    refine ⟨by simpa [elimRows] using hs3.1, by simpa [elimRows] using hs3.2.1, ?_, ?_, ?_⟩
    · intro row hr
      simp only [elimRows, List.mem_map] at hr
      obtain ⟨⟨rw3, _⟩, hrw3, rfl⟩ := hr
      have hrw3' := mem_of_mem_zipIdx_pair hrw3
      split
      · simpa [List.length_map, List.length_zip] using
          (Nat.min_le_left _ _).trans (hs3.2.2.1 _ hrw3')
      · exact hs3.2.2.1 _ hrw3'
    · intro row hr x hx
      simp only [elimRows, List.mem_map] at hr
      obtain ⟨⟨rw3, _⟩, hrw3, rfl⟩ := hr
      have hrw3' := mem_of_mem_zipIdx_pair hrw3
      split at hx
      · simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.mod_lt _ hq
      · exact hs3.2.2.2.1 _ hrw3' x hx
    · intro y hy
      simp only [elimRows, List.mem_map] at hy
      obtain ⟨⟨y3, _⟩, hy3, rfl⟩ := hy
      have hy3' := mem_of_mem_zipIdx_pair hy3
      split
      · exact Nat.mod_lt _ hq
      · exact hs3.2.2.2.2 _ hy3'
  refine ⟨by simpa [elimCore, zeroRowTail] using hs4.1, by simpa [elimCore] using hs4.2.1,
    ?_, ?_, hs4.2.2.2.2⟩
  · intro row hr
    simp only [elimCore, zeroRowTail, List.mem_map] at hr
    obtain ⟨⟨rw4, _⟩, hrw4, rfl⟩ := hr
    have hrw4' := mem_of_mem_zipIdx_pair hrw4
    split <;> [simpa using hs4.2.2.1 _ hrw4'; exact hs4.2.2.1 _ hrw4']
  · intro row hr x hx
    simp only [elimCore, zeroRowTail, List.mem_map] at hr
    obtain ⟨⟨rw4, _⟩, hrw4, rfl⟩ := hr
    have hrw4' := mem_of_mem_zipIdx_pair hrw4
    split at hx
    · simp only [List.mem_map] at hx
      obtain ⟨⟨x0, _⟩, hx0, rfl⟩ := hx
      have hx0' := mem_of_mem_zipIdx_pair hx0
      split <;> [exact hq; exact hs4.2.2.2.1 _ hrw4' _ hx0']
    · exact hs4.2.2.2.1 _ hrw4' _ hx

@[fun_prop]
theorem computableInPolyTime_solveLinearModQ :
    ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
        solveLinearModQ r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.2.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary)
        (encPair (encList (encList encUnary)) (encList encUnary))) encBool := by
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encPair (encList (encList encUnary)) (encList encUnary))
  let encState := encPair encUnary (encPair (encList (encList encUnary)) (encList encUnary))
  have hM0 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) => r.2.1.map (·.map (· % r.1.1.2)))
      encIn (encList (encList encUnary)) := by
    refine mapWithInput (by fun_prop) ?_
    refine mapWithInput (by fun_prop) ?_
    fun_prop
  have hb0 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) => r.2.2.map (· % r.1.1.2))
      encIn (encList encUnary) := by
    refine mapWithInput (by fun_prop) ?_
    fun_prop
  let inv (r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ))
      (i : ℕ) (st : ℕ × (List (List ℕ) × List ℕ)) : Prop :=
    st.1 ≤ i ∧
    st.2.1.length = r.2.1.length ∧
    st.2.2.length = r.2.2.length ∧
    (∀ row ∈ st.2.1, row.length ≤ (encList (encList encUnary) r.2.1).length) ∧
    (2 ≤ r.1.1.2 →
      (∀ row ∈ st.2.1, ∀ x ∈ row, x < r.1.1.2) ∧
      (∀ y ∈ st.2.2, y < r.1.1.2)) ∧
    (r.1.1.2 < 2 →
      st.2 = (r.2.1.map (·.map (· % r.1.1.2)), r.2.2.map (· % r.1.1.2)))
  have hloop : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
        (elimStep r.1.1)^[r.1.2] (0, (r.2.1.map (·.map (· % r.1.1.2)),
          r.2.2.map (· % r.1.1.2))))
      encIn encState := by
    refine (iterateWith_spec (par := fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) => r.1.1)
      (count := fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) => r.1.2)
      (init := fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
        (0, (r.2.1.map (·.map (· % r.1.1.2)), r.2.2.map (· % r.1.1.2))))
      (by fun_prop) (by fun_prop) ((const 0).prod (hM0.prod hb0))
      computableInPolyTime_elimStep
      inv
      (fun r => by
        refine ⟨le_rfl, by simp, by simp, ?_, ?_, fun _ => rfl⟩
        · intro row hrow
          simp only [List.mem_map] at hrow
          obtain ⟨row0, hrow0, rfl⟩ := hrow
          rw [List.length_map]
          exact (SizedListEncoding.length_le (encA := encUnary) (encL :=
            encList encUnary) row0).trans
            (SizedListEncoding.length_elem_le _ _ hrow0)
        · intro hq
          have hqpos : 0 < r.1.1.2 := by omega
          refine ⟨fun row hrow x hx => ?_, fun y hy => ?_⟩
          · simp only [List.mem_map] at hrow
            obtain ⟨_, _, rfl⟩ := hrow
            simp only [List.mem_map] at hx
            obtain ⟨x0, _, rfl⟩ := hx
            exact Nat.mod_lt x0 hqpos
          · simp only [List.mem_map] at hy
            obtain ⟨y0, _, rfl⟩ := hy
            exact Nat.mod_lt y0 hqpos)
      (fun r _ st _ ⟨hk, hMlen, hblen, hrowlen, hmod, hlt2⟩ => by
        dsimp only [elimStep]
        by_cases hq2 : r.1.1.2 < 2
        · rw [ite_eq_left hq2]
          exact ⟨by omega, hMlen, hblen, hrowlen, fun h => absurd h (by omega), hlt2⟩
        · rw [ite_eq_right hq2]
          have hqge : 2 ≤ r.1.1.2 := by omega
          have hqpos : 0 < r.1.1.2 := by omega
          obtain ⟨hMlt, hblt⟩ := hmod hqge
          by_cases hnone : (findPivot r.1.1.1 r.1.1.2 st.1 st.2.1).isNone = true
          · rw [ite_eq_left hnone]
            exact ⟨by omega, hMlen, hblen, hrowlen, hmod, hlt2⟩
          · rw [ite_eq_right hnone]
            obtain ⟨hs2Mlen, hs2blen, hs2row, hs2M, hs2b⟩ :=
              swapPivot_preserves hqpos hrowlen hMlt hblt
            obtain ⟨hcMlen, hcblen, hcrow, hcM, hcb⟩ :=
              elimCore_preserves hqpos hs2row hs2M hs2b
            exact ⟨by omega, hcMlen.trans (hs2Mlen.trans hMlen),
              hcblen.trans (hs2blen.trans hblen), hcrow, fun _ => ⟨hcM, hcb⟩,
              fun h => absurd h (by omega)⟩)
      (size := fun r =>
        2 * r.1.2 + 1 +
          (2 * (r.2.1.length * (2 * ((encList (encList encUnary) r.2.1).length *
            (2 * max r.1.1.2 ((encList (encList encUnary) r.2.1).length) + 1)) + 1)) + 1 +
            r.2.2.length * (2 * max r.1.1.2 ((encList encUnary r.2.2).length) + 1)))
      (polyBounded (by
        have h1 : ComputableInPolyTime
            (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
              (encList (encList encUnary) r.2.1).length) encIn encUnary := by fun_prop
        have h2 : ComputableInPolyTime
            (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) =>
              (encList encUnary r.2.2).length) encIn encUnary := by fun_prop
        fun_prop))
      (fun r i st hi ⟨hk, hMlen, hblen, hrowlen, hmod, hlt2⟩ => by
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        have hMenc : (encList (encList encUnary) st.2.1).length ≤
            r.2.1.length * (2 * ((encList (encList encUnary) r.2.1).length *
              (2 * max r.1.1.2 ((encList (encList encUnary) r.2.1).length) + 1)) + 1) := by
          refine (length_encList_le (encList encUnary) st.2.1
            (b := (encList (encList encUnary) r.2.1).length *
              (2 * max r.1.1.2 (encList (encList encUnary) r.2.1).length + 1))
            fun row hrow => ?_).trans (by rw [hMlen])
          refine (length_encList_le encUnary row
            (b := max r.1.1.2 (encList (encList encUnary) r.2.1).length) fun x hx => ?_).trans ?_
          · simp only [encUnary_apply, List.length_replicate]
            by_cases hq2 : r.1.1.2 < 2
            · rw [hlt2 hq2] at hrow
              simp only [List.mem_map] at hrow
              obtain ⟨row0, hrow0, rfl⟩ := hrow
              simp only [List.mem_map] at hx
              obtain ⟨x0, hx0, rfl⟩ := hx
              have hx0_le : x0 ≤ (encList (encList encUnary) r.2.1).length := by
                have := (SizedListEncoding.length_elem_le (encA := encUnary)
                  (encL := encList encUnary) row0 x0 hx0).trans
                  (SizedListEncoding.length_elem_le (encA := encList encUnary)
                    (encL := encList (encList encUnary)) r.2.1 row0 hrow0)
                simpa [encUnary_apply] using this
              exact (Nat.mod_le x0 _).trans (hx0_le.trans (le_max_right _ _))
            · exact ((hmod (by omega)).1 row hrow x hx).le.trans (le_max_left _ _)
          · exact Nat.mul_le_mul_right _ (hrowlen row hrow)
        have hbenc : (encList encUnary st.2.2).length ≤
            r.2.2.length * (2 * max r.1.1.2 ((encList encUnary r.2.2).length) + 1) := by
          refine (length_encList_le encUnary st.2.2 fun y hy => ?_).trans (by rw [hblen])
          simp only [encUnary_apply, List.length_replicate]
          by_cases hq2 : r.1.1.2 < 2
          · rw [hlt2 hq2] at hy
            simp only [List.mem_map] at hy
            obtain ⟨y0, hy0, rfl⟩ := hy
            have hy0_le : y0 ≤ (encList encUnary r.2.2).length := by
              simpa [encUnary_apply] using SizedListEncoding.length_elem_le
                (encA := encUnary) (encL := encList encUnary) r.2.2 y0 hy0
            exact (Nat.mod_le y0 _).trans (hy0_le.trans (le_max_right _ _))
          · exact ((hmod (by omega)).2 y hy).le.trans (le_max_left _ _)
        omega)).1
  have hq : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) => r.1.1.2)
      encIn encUnary := by fun_prop
  have hq2 : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × (List (List ℕ) × List ℕ) => decide (r.1.1.2 < 2))
      encIn encBool := by fun_prop
  exact (ite' hq2 (const true)
    (computableInPolyTime_checkDiag.comp (hq.prod (snd' hloop)))).of_enc_eq fun r => by
    simp only [Function.comp_apply, solveLinearModQ, decide_eq_true_eq]

end CslibFrontier.ZModLinear
