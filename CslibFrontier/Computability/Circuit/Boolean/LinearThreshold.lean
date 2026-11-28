/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Foundations.Data.BitString.Threshold
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Size De Morgan Threshold Circuits

This module constructs linear-size De Morgan Boolean circuits for arbitrary threshold functions
`Cslib.threshold m j` using a binary-tree ripple-carry Hamming-weight counter followed by a
binary constant-threshold comparator, giving an explicit `50 * m + 5` gate upper bound.

## Main results

* `Cslib.Circuits.Boolean.complexity_threshold_le_linear`: every threshold function
  `Cslib.threshold m j` on `m` input bits has De Morgan circuit complexity at most `50 * m + 5`.
* `Cslib.Circuits.Boolean.exists_circuit_threshold_linear`: explicit circuit witness of size at
  most `50 * m + 5` computing `Cslib.threshold m j`.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Finset

/-- Unsigned integer value of a little-endian bit vector `bits : Fin w → Bool`. -/
private def bitsVal {w : ℕ} (bits : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, 2 ^ (i : ℕ) * (bits i).toNat

/-- Full-adder sum bit `a ⊕ b ⊕ c`. -/
private def faSum (a b c : Bool) : Bool :=
  (a ^^ b) ^^ c

/-- Full-adder carry bit `(a ∧ b) ∨ (c ∧ (a ∨ b))`. -/
private def faCarry (a b c : Bool) : Bool :=
  (a && b) || (c && (a || b))

private theorem fa_arith (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = (faSum a b c).toNat + 2 * (faCarry a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Synthesizing both the sum and carry outputs of a full adder costs at most `12` gates. -/
private theorem synthesis_fullAdder {n : ℕ} {s : Set (BooleanFunction n)}
    {a b c : BooleanFunction n} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    Synthesis interpretation s
      ({fun x ↦ faSum (a x) (b x) (c x)} ∪ {fun x ↦ faCarry (a x) (b x) (c x)}) 12 := by
  have hsum : Synthesis interpretation s {fun x ↦ faSum (a x) (b x) (c x)} 8 :=
    (((Synthesis.of_mem ha).xor (Synthesis.of_mem hb)).xor (Synthesis.of_mem hc)).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)
  have hcarry : Synthesis interpretation s {fun x ↦ faCarry (a x) (b x) (c x)} 4 :=
    (((Synthesis.of_mem ha).and (Synthesis.of_mem hb)).or
      ((Synthesis.of_mem hc).and ((Synthesis.of_mem ha).or (Synthesis.of_mem hb)))).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)
  exact (hsum.union hcarry).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- `k`-bit ripple-carry addition of two `k`-bit vectors `A, B` and carry-in `cin`, producing
a `(k + 1)`-bit little-endian sum vector. -/
private def rippleAdd : ∀ {k : ℕ}, (Fin k → Bool) → (Fin k → Bool) → Bool → (Fin (k + 1) → Bool)
  | 0, _, _, cin => fun _ ↦ cin
  | k + 1, A, B, cin =>
      let prev := rippleAdd (fun i : Fin k ↦ A i.castSucc) (fun i : Fin k ↦ B i.castSucc) cin
      let ak := A (Fin.last k)
      let bk := B (Fin.last k)
      let ck := prev (Fin.last k)
      fun i ↦
        if h : (i : ℕ) < k then prev ⟨i, by omega⟩
        else if h2 : (i : ℕ) = k then faSum ak bk ck
        else faCarry ak bk ck

private theorem bitsVal_rippleAdd : ∀ {k : ℕ} (A B : Fin k → Bool) (cin : Bool),
    bitsVal (rippleAdd A B cin) = bitsVal A + bitsVal B + cin.toNat
  | 0, A, B, cin => by
      simp [bitsVal, rippleAdd]
  | k + 1, A, B, cin => by
      set A' : Fin k → Bool := fun i ↦ A i.castSucc
      set B' : Fin k → Bool := fun i ↦ B i.castSucc
      set prev := rippleAdd A' B' cin
      have ih := bitsVal_rippleAdd A' B' cin
      have hprev : bitsVal prev =
          (∑ i : Fin k, 2 ^ (i : ℕ) * (prev i.castSucc).toNat) +
            2 ^ k * (prev (Fin.last k)).toNat := by
        rw [bitsVal, Fin.sum_univ_castSucc]
        simp
      have hA : bitsVal A = bitsVal A' + 2 ^ k * (A (Fin.last k)).toNat := by
        rw [bitsVal, Fin.sum_univ_castSucc]; rfl
      have hB : bitsVal B = bitsVal B' + 2 ^ k * (B (Fin.last k)).toNat := by
        rw [bitsVal, Fin.sum_univ_castSucc]; rfl
      have hres : bitsVal (rippleAdd A B cin) =
          (∑ i : Fin k, 2 ^ (i : ℕ) * (prev i.castSucc).toNat) +
            2 ^ k * (faSum (A (Fin.last k)) (B (Fin.last k)) (prev (Fin.last k))).toNat +
            2 ^ (k + 1) *
              (faCarry (A (Fin.last k)) (B (Fin.last k)) (prev (Fin.last k))).toNat := by
        rw [bitsVal, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hpref : ∑ i : Fin k, 2 ^ (i.castSucc.castSucc : ℕ) *
            (rippleAdd A B cin i.castSucc.castSucc).toNat =
            ∑ i : Fin k, 2 ^ (i : ℕ) * (prev i.castSucc).toNat := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [rippleAdd, Fin.val_castSucc, i.isLt, ↓reduceDIte]
          rfl
        have hmid : rippleAdd A B cin (Fin.last k).castSucc =
            faSum (A (Fin.last k)) (B (Fin.last k)) (prev (Fin.last k)) := by
          simp [rippleAdd, prev, A', B']
        have hlast : rippleAdd A B cin (Fin.last (k + 1)) =
            faCarry (A (Fin.last k)) (B (Fin.last k)) (prev (Fin.last k)) := by
          simp [rippleAdd, prev, A', B']
        rw [hpref, hmid, hlast]
        simp
      have hfa := congrArg (2 ^ k * ·)
        (fa_arith (A (Fin.last k)) (B (Fin.last k)) (prev (Fin.last k)))
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [hpow] at hres
      linarith

/-- Synthesizing all `k + 1` output bits of a `k`-bit ripple-carry adder costs `12 * k` gates. -/
private theorem synthesis_rippleAdd {n : ℕ} :
    ∀ {k : ℕ} {s : Set (BooleanFunction n)}
      (A B : Fin k → BooleanFunction n) (cin : BooleanFunction n),
      (∀ i, A i ∈ s) → (∀ i, B i ∈ s) → cin ∈ s →
      Synthesis interpretation s
        (Set.range fun j : Fin (k + 1) ↦ fun x ↦
          rippleAdd (fun i ↦ A i x) (fun i ↦ B i x) (cin x) j)
        (12 * k)
  | 0, s, A, B, cin, _, _, hcin => by
      refine (Synthesis.of_mem hcin).mono Set.Subset.rfl ?_ (by omega)
      rintro _ ⟨j, rfl⟩
      simp [rippleAdd]
  | k + 1, s, A, B, cin, hA, hB, hcin => by
      let A' : Fin k → BooleanFunction n := fun i ↦ A i.castSucc
      let B' : Fin k → BooleanFunction n := fun i ↦ B i.castSucc
      let prevF : Fin (k + 1) → BooleanFunction n :=
        fun j x ↦ rippleAdd (fun i ↦ A' i x) (fun i ↦ B' i x) (cin x) j
      have hprev : Synthesis interpretation s (Set.range prevF) (12 * k) :=
        synthesis_rippleAdd A' B' cin (fun i ↦ hA i.castSucc) (fun i ↦ hB i.castSucc) hcin
      have hstep : Synthesis interpretation (s ∪ Set.range prevF)
          ({fun x ↦ faSum (A (Fin.last k) x) (B (Fin.last k) x) (prevF (Fin.last k) x)} ∪
            {fun x ↦ faCarry (A (Fin.last k) x) (B (Fin.last k) x) (prevF (Fin.last k) x)}) 12 :=
        synthesis_fullAdder (Or.inl (hA (Fin.last k))) (Or.inl (hB (Fin.last k)))
          (Or.inr ⟨Fin.last k, rfl⟩)
      refine (hprev.comp hstep).mono Set.Subset.rfl ?_ (by omega)
      rintro _ ⟨j, rfl⟩
      by_cases hj1 : (j : ℕ) < k
      · left
        refine ⟨⟨j, by omega⟩, funext fun x ↦ ?_⟩
        simp only [prevF, rippleAdd, hj1, ↓reduceDIte]
        rfl
      · by_cases hj2 : (j : ℕ) = k
        · right; left
          funext x
          simp [rippleAdd, hj2, prevF, A', B']
        · right; right
          funext x
          simp [rippleAdd, hj1, hj2, prevF, A', B']

/-- Binary-tree Hamming-weight counter on `2 ^ d` bits, outputting a `(d + 1)`-bit unsigned
binary representation of the sum of its inputs. -/
private def popcountTree : ∀ {d : ℕ}, (Fin (2 ^ d) → Bool) → (Fin (d + 1) → Bool)
  | 0, f => fun _ ↦ f ⟨0, by norm_num⟩
  | d + 1, f =>
      let left := popcountTree (d := d) fun i ↦ f ⟨i.1, by have := i.2; rw [Nat.pow_succ]; omega⟩
      let right := popcountTree (d := d)
        fun i ↦ f ⟨2 ^ d + i.1, by have := i.2; rw [Nat.pow_succ]; omega⟩
      rippleAdd left right false

private theorem bitsVal_popcountTree : ∀ {d : ℕ} (f : Fin (2 ^ d) → Bool),
    bitsVal (popcountTree f) = ∑ i : Fin (2 ^ d), (f i).toNat
  | 0, f => by
      simp [bitsVal, popcountTree]
  | d + 1, f => by
      let fL : Fin (2 ^ d) → Bool := fun i ↦ f ⟨i.1, by have := i.2; rw [Nat.pow_succ]; omega⟩
      let fR : Fin (2 ^ d) → Bool :=
        fun i ↦ f ⟨2 ^ d + i.1, by have := i.2; rw [Nat.pow_succ]; omega⟩
      have hadd := bitsVal_rippleAdd (popcountTree fL) (popcountTree fR) false
      have ihL := bitsVal_popcountTree fL
      have ihR := bitsVal_popcountTree fR
      have hsplit : ∑ i : Fin (2 ^ (d + 1)), (f i).toNat =
          (∑ i : Fin (2 ^ d), (fL i).toNat) + ∑ i : Fin (2 ^ d), (fR i).toNat := by
        have heq : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        let e : Fin (2 ^ d + 2 ^ d) ≃ Fin (2 ^ (d + 1)) := finCongr heq.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_add]
        rfl
      change bitsVal (rippleAdd (popcountTree fL) (popcountTree fR) false) = _
      rw [hadd, ihL, ihR, hsplit]
      simp

/-- Gate budget for the `2 ^ d`-bit binary-tree Hamming-weight counter. -/
private def popcountCost : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 * popcountCost d + 12 * (d + 1) + 1

private theorem popcountCost_le (d : ℕ) : popcountCost d + 12 * d + 25 = 25 * 2 ^ d := by
  induction d with
  | zero => simp [popcountCost]
  | succ d ih =>
      simp only [popcountCost]
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, mul_comm]
      omega

/-- Synthesizing the `(d + 1)`-bit Hamming weight of `2 ^ d` available functions costs
`popcountCost d` gates. -/
private theorem synthesis_popcountTree {n : ℕ} :
    ∀ {d : ℕ} {s : Set (BooleanFunction n)} (f : Fin (2 ^ d) → BooleanFunction n),
      (∀ i, f i ∈ s) →
      Synthesis interpretation s
        (Set.range fun j : Fin (d + 1) ↦ fun x ↦ popcountTree (fun i ↦ f i x) j)
        (popcountCost d)
  | 0, s, f, hf => by
      refine (Synthesis.of_mem (hf ⟨0, by norm_num⟩)).mono Set.Subset.rfl ?_
        (by simp [popcountCost])
      rintro _ ⟨j, rfl⟩
      simp [popcountTree]
  | d + 1, s, f, hf => by
      let fL : Fin (2 ^ d) → BooleanFunction n :=
        fun i ↦ f ⟨i.1, by have := i.2; rw [Nat.pow_succ]; omega⟩
      let fR : Fin (2 ^ d) → BooleanFunction n :=
        fun i ↦ f ⟨2 ^ d + i.1, by have := i.2; rw [Nat.pow_succ]; omega⟩
      let leftF : Fin (d + 1) → BooleanFunction n :=
        fun j x ↦ popcountTree (fun i ↦ fL i x) j
      let rightF : Fin (d + 1) → BooleanFunction n :=
        fun j x ↦ popcountTree (fun i ↦ fR i x) j
      have hL : Synthesis interpretation s (Set.range leftF) (popcountCost d) :=
        synthesis_popcountTree fL fun i ↦ hf _
      have hR : Synthesis interpretation s (Set.range rightF) (popcountCost d) :=
        synthesis_popcountTree fR fun i ↦ hf _
      have h0 : Synthesis interpretation s {fun _ ↦ false} 1 := Synthesis.const false
      have hprep : Synthesis interpretation s
          ((Set.range leftF ∪ Set.range rightF) ∪ {fun _ ↦ false})
          (2 * popcountCost d + 1) :=
        ((hL.union hR).union h0).mono Set.Subset.rfl Set.Subset.rfl (by omega)
      have hadd : Synthesis interpretation
          (s ∪ ((Set.range leftF ∪ Set.range rightF) ∪ {fun _ ↦ false}))
          (Set.range fun j : Fin (d + 2) ↦ fun x ↦
            rippleAdd (fun i ↦ leftF i x) (fun i ↦ rightF i x) false j)
          (12 * (d + 1)) :=
        synthesis_rippleAdd leftF rightF (fun _ ↦ false)
          (fun i ↦ Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))
          (fun i ↦ Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))
          (Or.inr (Or.inr rfl))
      exact (hprep.trans hadd).mono Set.Subset.rfl Set.Subset.rfl (by simp [popcountCost]; omega)

/-- Synthesize both `decide (t ≤ bitsVal bits)` and `decide (t + 1 ≤ bitsVal bits)` from `w`
available bits in `2 * w + 2` De Morgan gates. -/
private theorem synthesis_bitCmpGeGt {n : ℕ} :
    ∀ {w : ℕ} {s : Set (BooleanFunction n)} (bits : Fin w → BooleanFunction n) (t : ℕ),
      (∀ i, bits i ∈ s) →
      Synthesis interpretation s
        ({fun x ↦ decide (t ≤ bitsVal fun i ↦ bits i x)} ∪
          {fun x ↦ decide (t + 1 ≤ bitsVal fun i ↦ bits i x)})
        (2 * w + 2)
  | 0, s, bits, t, _ => by
      have h1 : Synthesis interpretation s
          {fun x ↦ decide (t ≤ bitsVal fun i : Fin 0 ↦ bits i x)} 1 :=
        Synthesis.of_forall_eq_const (decide (t ≤ 0)) fun _ ↦ by simp [bitsVal]
      have h2 : Synthesis interpretation s
          {fun x ↦ decide (t + 1 ≤ bitsVal fun i : Fin 0 ↦ bits i x)} 1 :=
        Synthesis.of_forall_eq_const (decide (t + 1 ≤ 0)) fun _ ↦ by simp [bitsVal]
      exact (h1.union h2).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  | w + 1, s, bits, t, hbits => by
      let b0 : BooleanFunction n := bits 0
      let hi : Fin w → BooleanFunction n := fun i ↦ bits i.succ
      have hval : ∀ x, bitsVal (fun i : Fin (w + 1) ↦ bits i x) =
          (b0 x).toNat + 2 * bitsVal (fun i : Fin w ↦ hi i x) := by
        intro x
        rw [bitsVal, Fin.sum_univ_succ, bitsVal, Finset.mul_sum]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, b0, hi]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.pow_succ]
        ring
      let q := t / 2
      let geHi : BooleanFunction n := fun x ↦ decide (q ≤ bitsVal fun i ↦ hi i x)
      let gtHi : BooleanFunction n := fun x ↦ decide (q + 1 ≤ bitsVal fun i ↦ hi i x)
      have ih : Synthesis interpretation s ({geHi} ∪ {gtHi}) (2 * w + 2) :=
        synthesis_bitCmpGeGt hi q fun i ↦ hbits i.succ
      have hodd : ∀ x, decide (2 * q + 1 ≤ bitsVal fun i ↦ bits i x) =
          (gtHi x || (b0 x && geHi x)) := by
        intro x
        rw [hval x, Bool.eq_iff_iff]
        simp only [geHi, gtHi, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
        cases b0 x <;>
          simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, false_and, or_false,
            true_and, zero_add] <;> omega
      have heven : ∀ x, decide (2 * q ≤ bitsVal fun i ↦ bits i x) = geHi x := by
        intro x
        rw [hval x, Bool.eq_iff_iff]
        simp only [geHi, decide_eq_true_eq]
        cases b0 x <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_add] <;> omega
      have heven2 : ∀ x, decide (2 * q + 2 ≤ bitsVal fun i ↦ bits i x) = gtHi x := by
        intro x
        rw [hval x, Bool.eq_iff_iff]
        simp only [gtHi, decide_eq_true_eq]
        cases b0 x <;> simp only [Bool.toNat_false, Bool.toNat_true, zero_add] <;> omega
      have hcomb : Synthesis interpretation (s ∪ ({geHi} ∪ {gtHi}))
          {fun x ↦ gtHi x || (b0 x && geHi x)} 2 :=
        ((Synthesis.of_mem (Or.inr (Or.inr rfl))).or
          ((Synthesis.of_mem (Or.inl (hbits 0))).and
            (Synthesis.of_mem (Or.inr (Or.inl rfl))))).mono
          Set.Subset.rfl Set.Subset.rfl (by omega)
      rcases Nat.even_or_odd' t with ⟨r, hr | hr⟩
      · have hqr : q = r := by omega
        have ht0 : t = 2 * q := by omega
        have ht1 : t + 1 = 2 * q + 1 := by omega
        have hstep : Synthesis interpretation (s ∪ ({geHi} ∪ {gtHi}))
            ({fun x ↦ decide (t ≤ bitsVal fun i ↦ bits i x)} ∪
              {fun x ↦ decide (t + 1 ≤ bitsVal fun i ↦ bits i x)}) 2 := by
          have hleft : Synthesis interpretation (s ∪ ({geHi} ∪ {gtHi}))
              {fun x ↦ decide (t ≤ bitsVal fun i ↦ bits i x)} 0 := by
            have heq : (fun x ↦ decide (t ≤ bitsVal fun i ↦ bits i x)) = geHi :=
              funext fun x ↦ by rw [ht0]; exact heven x
            rw [heq]
            exact Synthesis.of_mem (Or.inr (Or.inl rfl))
          have hright : Synthesis interpretation (s ∪ ({geHi} ∪ {gtHi}))
              {fun x ↦ decide (t + 1 ≤ bitsVal fun i ↦ bits i x)} 2 := by
            have heq : (fun x ↦ decide (t + 1 ≤ bitsVal fun i ↦ bits i x)) =
                fun x ↦ gtHi x || (b0 x && geHi x) :=
              funext fun x ↦ by rw [ht1]; exact hodd x
            rw [heq]
            exact hcomb
          exact (hleft.union hright).mono Set.Subset.rfl Set.Subset.rfl (by omega)
        exact (ih.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by omega)
      · have hqr : q = r := by omega
        have ht0 : t = 2 * q + 1 := by omega
        have ht1 : t + 1 = 2 * q + 2 := by omega
        have hstep : Synthesis interpretation (s ∪ ({geHi} ∪ {gtHi}))
            ({fun x ↦ decide (t ≤ bitsVal fun i ↦ bits i x)} ∪
              {fun x ↦ decide (t + 1 ≤ bitsVal fun i ↦ bits i x)}) 2 := by
          have hleft : Synthesis interpretation (s ∪ ({geHi} ∪ {gtHi}))
              {fun x ↦ decide (t ≤ bitsVal fun i ↦ bits i x)} 2 := by
            have heq : (fun x ↦ decide (t ≤ bitsVal fun i ↦ bits i x)) =
                fun x ↦ gtHi x || (b0 x && geHi x) :=
              funext fun x ↦ by rw [ht0]; exact hodd x
            rw [heq]
            exact hcomb
          have hright : Synthesis interpretation (s ∪ ({geHi} ∪ {gtHi}))
              {fun x ↦ decide (t + 1 ≤ bitsVal fun i ↦ bits i x)} 0 := by
            have heq : (fun x ↦ decide (t + 1 ≤ bitsVal fun i ↦ bits i x)) = gtHi :=
              funext fun x ↦ by rw [ht1]; exact heven2 x
            rw [heq]
            exact Synthesis.of_mem (Or.inr (Or.inr rfl))
          exact (hleft.union hright).mono Set.Subset.rfl Set.Subset.rfl (by omega)
        exact (ih.trans hstep).mono Set.Subset.rfl Set.Subset.rfl (by omega)

/-- Every threshold function `Cslib.threshold m j` on `m` Boolean variables has a De Morgan circuit
of size at most `50 * m + 5`. -/
theorem complexity_threshold_le_linear (m j : ℕ) :
    complexity interpretation (single (threshold m j)) ≤ 50 * m + 5 := by
  let d := Nat.clog 2 (max 1 m)
  have hm_le : m ≤ 2 ^ d := (le_max_right 1 m).trans (Nat.le_pow_clog (by norm_num) (max 1 m))
  have h2d_le : 2 ^ d ≤ 2 * max 1 m := by
    by_cases h1 : max 1 m ≤ 1
    · have hd0 : d = 0 := by
        have : max 1 m = 1 := le_antisymm h1 (le_max_left 1 m)
        simp [d, this]
      simp [hd0]; omega
    · have hgt : 1 < max 1 m := by omega
      have hd_pos : 0 < d := Nat.clog_pos (by norm_num) hgt
      have hlt : 2 ^ (d - 1) < max 1 m := by
        by_contra hle
        have hclog : d ≤ d - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr (not_lt.mp hle)
        omega
      have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.pow_succ, mul_comm]
      omega
  let padded : Fin (2 ^ d) → BooleanFunction m :=
    fun i x ↦ if h : i.1 < m then x ⟨i.1, h⟩ else false
  have hpad_sum : ∀ x : BitString m,
      ∑ i : Fin (2 ^ d), (padded i x).toNat = BitString.weight x := by
    intro x
    rw [BitString.weight, Finset.card_filter]
    have h1 : ∑ i : Fin (2 ^ d), (padded i x).toNat =
        ∑ i ∈ Finset.range (2 ^ d), if h : i < m then (x ⟨i, h⟩).toNat else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [padded]
      split_ifs <;> rfl
    have h2 : ∑ i ∈ Finset.range (2 ^ d), (if h : i < m then (x ⟨i, h⟩).toNat else 0) =
        ∑ i ∈ Finset.range m, (if h : i < m then (x ⟨i, h⟩).toNat else 0) := by
      refine (Finset.sum_subset (Finset.range_mono hm_le) fun i _ hi ↦ ?_).symm
      have hnot : ¬ i < m := by simpa using hi
      simp [hnot]
    rw [h1, h2, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [i.isLt, ↓reduceDIte]
    cases x i <;> rfl
  have hfalse : Synthesis interpretation (inputs m) {fun _ ↦ false} 1 := Synthesis.const false
  have hpad_mem : ∀ i : Fin (2 ^ d), padded i ∈ inputs m ∪ {fun _ ↦ false} := fun i ↦ by
    by_cases h : i.1 < m
    · left
      refine ⟨⟨i.1, h⟩, funext fun x ↦ ?_⟩
      simp [padded, h]
    · right
      funext x
      simp [padded, h]
  let countBits : Fin (d + 1) → BooleanFunction m :=
    fun k x ↦ popcountTree (fun i ↦ padded i x) k
  have hpop : Synthesis interpretation (inputs m ∪ {fun _ ↦ false}) (Set.range countBits)
      (popcountCost d) :=
    synthesis_popcountTree padded hpad_mem
  have hcmp : Synthesis interpretation ((inputs m ∪ {fun _ ↦ false}) ∪ Set.range countBits)
      ({fun x ↦ decide (j ≤ bitsVal fun k ↦ countBits k x)} ∪
        {fun x ↦ decide (j + 1 ≤ bitsVal fun k ↦ countBits k x)})
      (2 * (d + 1) + 2) :=
    synthesis_bitCmpGeGt countBits j fun k ↦ Or.inr ⟨k, rfl⟩
  have htotal : Synthesis interpretation (inputs m)
      {fun x ↦ decide (j ≤ bitsVal fun k ↦ countBits k x)}
      (1 + popcountCost d + (2 * (d + 1) + 2)) :=
    ((hfalse.comp hpop).trans
      (hcmp.mono (by rw [Set.union_assoc]) Set.Subset.rfl le_rfl)).mono
      Set.Subset.rfl Set.subset_union_left (by omega)
  have hfun : (fun x : BitString m ↦ decide (j ≤ bitsVal fun k ↦ countBits k x)) =
      threshold m j := by
    funext x
    simp only [countBits, bitsVal_popcountTree, hpad_sum, threshold]
  rw [hfun] at htotal
  have hcost := popcountCost_le d
  refine htotal.complexity_le.trans ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hd0 : d = 0 := by simp [d]
    simp [hd0, popcountCost]
  · have hmax : max 1 m = m := max_eq_right (by omega)
    omega

/-- Existence of a De Morgan circuit of size at most `50 * m + 5` computing
`Cslib.threshold m j`. -/
theorem exists_circuit_threshold_linear (m j : ℕ) :
    ∃ c : Circuit signature m 1, c.Computes interpretation (single (threshold m j)) ∧
      c.size ≤ 50 * m + 5 := by
  obtain ⟨c, hc, hsize⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single (threshold m j))
  exact ⟨c, hc, hsize ▸ complexity_threshold_le_linear m j⟩

end Cslib.Circuits.Boolean
