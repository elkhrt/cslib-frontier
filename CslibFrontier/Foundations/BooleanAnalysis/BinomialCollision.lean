module

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Collision Probabilities and Comparison Identities

This module develops finite-sum identities and sharp inequalities for independent binomial
random variables arising in Boolean analysis and majority-threshold stability: the collision
probability `Pr[Bin(h, q) = Bin'(h, q)]`, the exact comparison identity between `Bin(h + 1, q)`
and `Bin(h, q)`, a positivity threshold for the binomial collision gap, and an elementary
binomial tail union bound.

## Main definitions

* `CslibFrontier.BooleanAnalysis.binomProb`: binomial probability mass
  `C(h, k) p^k (1 - p)^{h - k}`.
* `CslibFrontier.BooleanAnalysis.binomEqProb`: collision probability
  `∑_{k=0}^h (C(h, k) p^k (1 - p)^{h - k})^2` of two independent `Bin(h, p)` variables.

## Main results

* `CslibFrontier.BooleanAnalysis.binomEqProb_one_sub`: symmetry
  `binomEqProb h (1 - p) = binomEqProb h p`.
* `CslibFrontier.BooleanAnalysis.bernoulliAverage_weight_eq_weight`: Bernoulli-mask representation
  of `binomEqProb h p`.
* `CslibFrontier.BooleanAnalysis.binom_comp_bernoulliAverage`,
  `CslibFrontier.BooleanAnalysis.binom_comp_sum`: exact identity
  `Pr[Bin(h + 1, p) ≤ Bin(h, p)] - Pr[Bin(h + 1, p) > Bin(h, p)] = (1 - 2 p) binomEqProb h p`.
* `CslibFrontier.BooleanAnalysis.binomEqProb_gap_pos`: for `h ≥ 2` and
  `1 / ((h - 1)^2 + 2) < q < 1 / 2`,
  `0 < (1 - 2 q) binomEqProb h q + q^(2 h + 1) - (1 - q)^(2 h + 1)`.
* `CslibFrontier.BooleanAnalysis.sum_choose_tail_le`: binomial tail union bound
  `∑_{k = r}^n C(n, k) q^k (1 - q)^{n - k} ≤ C(n, r) q^r` for `r ≤ n` and `q ∈ [0, 1]`.
-/

public section

namespace CslibFrontier.BooleanAnalysis

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-- Binomial point mass `C(h, k) p^k (1 - p)^{h - k}` for `Bin(h, p)`. -/
noncomputable def binomProb (h : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (h.choose k : ℝ) * p ^ k * (1 - p) ^ (h - k)

/-- Binomial collision probability `Pr_{v, v' ~ Bin(h, p)}[v = v']`. -/
noncomputable def binomEqProb (h : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ range (h + 1), (binomProb h p i) ^ 2

/-- Replacing `p` with `1 - p` preserves `binomEqProb h p`. -/
theorem binomEqProb_one_sub (h : ℕ) (p : ℝ) :
    binomEqProb h (1 - p) = binomEqProb h p := by
  unfold binomEqProb binomProb
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ h := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have hsub : h + 1 - 1 - i = h - i := by omega
  have hsub2 : h - (h - i) = i := Nat.sub_sub_self hle
  rw [hsub, Nat.choose_symm hle, hsub2, sub_sub_cancel]
  ring

/-- `binomEqProb h p` is the Bernoulli-mask probability that two independent `h`-bit masks have
equal Hamming weight. -/
theorem bernoulliAverage_weight_eq_weight (h : ℕ) (p : ℝ) :
    bernoulliAverage p (fun x : BitString h ↦
      bernoulliAverage p (fun y : BitString h ↦
        if weight x = weight y then (1 : ℝ) else 0)) = binomEqProb h p := by
  have hinner (x : BitString h) :
      bernoulliAverage p (fun y : BitString h ↦ if weight x = weight y then (1 : ℝ) else 0) =
        binomProb h p (weight x) := by
    have h1 := bernoulliAverage_comp_weight (ι := Fin h) p
      (fun k ↦ if weight x = k then (1 : ℝ) else 0)
    simp only [Fintype.card_fin] at h1
    rw [h1, sum_eq_single (weight x)]
    · simp [binomProb]
    · intro k _ hk
      simp [hk.symm]
    · intro hx
      exact False.elim (hx (mem_range.2 (Nat.lt_succ_of_le (weight_le_length x))))
  simp_rw [hinner]
  have h2 := bernoulliAverage_comp_weight (ι := Fin h) p (fun k ↦ binomProb h p k)
  simp only [Fintype.card_fin] at h2
  rw [h2, binomEqProb]
  refine sum_congr rfl fun k _ ↦ by unfold binomProb; ring

private theorem bernoulliAverage_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (p q : ℝ) (f : (ι → Bool) → (κ → Bool) → ℝ) :
    bernoulliAverage p (fun x ↦ bernoulliAverage q (fun y ↦ f x y)) =
      bernoulliAverage q (fun y ↦ bernoulliAverage p (fun x ↦ f x y)) := by
  simp only [bernoulliAverage, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by ring

/-- Exact binomial comparison on Bernoulli cubes: for independent `u ~ Bin(h + 1, p)` and
`u' ~ Bin(h, p)`, `𝔼[(-1)^{1[u > u']}] = (1 - 2 p) · binomEqProb h p`. -/
theorem binom_comp_bernoulliAverage (h : ℕ) (p : ℝ) :
    bernoulliAverage p (fun u : BitString (h + 1) ↦
      bernoulliAverage p (fun u' : BitString h ↦
        if weight u' < weight u then (-1 : ℝ) else 1)) =
      (1 - 2 * p) * binomEqProb h p := by
  rw [bernoulliAverage_cons]
  have hwc (b : Bool) (v : BitString h) :
      weight (Fin.cons b v) = b.toNat + weight v := by
    rw [weight_cons_succ]
    simp
  have hfalse :
      bernoulliAverage p (fun v : BitString h ↦
        bernoulliAverage p (fun u' : BitString h ↦
          if weight u' < weight (Fin.cons false v) then (-1 : ℝ) else 1)) = binomEqProb h p := by
    have hsym :
        bernoulliAverage p (fun v : BitString h ↦
          bernoulliAverage p (fun u' : BitString h ↦
            if weight u' < weight v then (-1 : ℝ) else 1)) =
        bernoulliAverage p (fun v : BitString h ↦
          bernoulliAverage p (fun u' : BitString h ↦
            if weight v < weight u' then (-1 : ℝ) else 1)) :=
      bernoulliAverage_comm p p _
    have hsum :
        bernoulliAverage p (fun v : BitString h ↦
          bernoulliAverage p (fun u' : BitString h ↦
            (if weight u' < weight v then (-1 : ℝ) else 1) +
              (if weight v < weight u' then (-1 : ℝ) else 1))) = 2 * binomEqProb h p := by
      have hpt (v u' : BitString h) :
          (if weight u' < weight v then (-1 : ℝ) else 1) +
            (if weight v < weight u' then (-1 : ℝ) else 1) =
              2 * (if weight v = weight u' then (1 : ℝ) else 0) := by
        rcases lt_trichotomy (weight v) (weight u') with hlt | heq | hgt
        · simp [hlt, not_lt.2 hlt.le, hlt.ne]
        · simp [heq]; norm_num
        · simp [hgt, not_lt.2 hgt.le, hgt.ne']
      simp_rw [hpt, bernoulliAverage_const_mul, bernoulliAverage_weight_eq_weight]
    simp_rw [hwc, Bool.toNat_false, zero_add]
    simp_rw [bernoulliAverage_add] at hsum
    linarith
  have htrue :
      bernoulliAverage p (fun v : BitString h ↦
        bernoulliAverage p (fun u' : BitString h ↦
          if weight u' < weight (Fin.cons true v) then (-1 : ℝ) else 1)) = -binomEqProb h p := by
    have hsym :
        bernoulliAverage p (fun v : BitString h ↦
          bernoulliAverage p (fun u' : BitString h ↦
            if weight u' < 1 + weight v then (-1 : ℝ) else 1)) =
        bernoulliAverage p (fun v : BitString h ↦
          bernoulliAverage p (fun u' : BitString h ↦
            if weight v < 1 + weight u' then (-1 : ℝ) else 1)) :=
      bernoulliAverage_comm p p _
    have hsum :
        bernoulliAverage p (fun v : BitString h ↦
          bernoulliAverage p (fun u' : BitString h ↦
            (if weight u' < 1 + weight v then (-1 : ℝ) else 1) +
              (if weight v < 1 + weight u' then (-1 : ℝ) else 1))) = -2 * binomEqProb h p := by
      have hpt (v u' : BitString h) :
          (if weight u' < 1 + weight v then (-1 : ℝ) else 1) +
            (if weight v < 1 + weight u' then (-1 : ℝ) else 1) =
              (-2) * (if weight v = weight u' then (1 : ℝ) else 0) := by
        rcases lt_trichotomy (weight v) (weight u') with hlt | heq | hgt
        · have h1 : ¬ weight u' < 1 + weight v := by omega
          have h2 : weight v < 1 + weight u' := by omega
          simp [h1, h2, hlt.ne]
        · simp [heq]; norm_num
        · have h1 : weight u' < 1 + weight v := by omega
          have h2 : ¬ weight v < 1 + weight u' := by omega
          simp [h1, h2, hgt.ne']
      simp_rw [hpt, bernoulliAverage_const_mul, bernoulliAverage_weight_eq_weight]
    simp_rw [hwc, Bool.toNat_true]
    simp_rw [bernoulliAverage_add] at hsum
    linarith
  rw [hfalse, htrue]
  ring

/-- Explicit double-sum version of the binomial comparison identity:
`∑_{u, u'} binomProb (h + 1) p u * binomProb h p u' * (-1)^{1[u > u']} = (1 - 2 p) binomEqProb h p
  = (1 - 2 p) binomEqProb h (1 - p)`. -/
theorem binom_comp_sum (h : ℕ) (p : ℝ) :
    (∑ u ∈ range (h + 2), ∑ u' ∈ range (h + 1),
      binomProb (h + 1) p u * binomProb h p u' * (if u' < u then (-1 : ℝ) else 1)) =
      (1 - 2 * p) * binomEqProb h p ∧
    (1 - 2 * p) * binomEqProb h p = (1 - 2 * p) * binomEqProb h (1 - p) := by
  refine ⟨?_, by rw [binomEqProb_one_sub]⟩
  have h1 := binom_comp_bernoulliAverage h p
  have hinner (u : BitString (h + 1)) :
      bernoulliAverage p (fun u' : BitString h ↦ if weight u' < weight u then (-1 : ℝ) else 1) =
        ∑ u' ∈ range (h + 1), binomProb h p u' * (if u' < weight u then (-1 : ℝ) else 1) := by
    simpa [binomProb, Fintype.card_fin] using
      bernoulliAverage_comp_weight (ι := Fin h) p (fun k ↦ if k < weight u then (-1 : ℝ) else 1)
  simp_rw [hinner] at h1
  have houter := bernoulliAverage_comp_weight (ι := Fin (h + 1)) p
    (fun k ↦ ∑ u' ∈ range (h + 1), binomProb h p u' * (if u' < k then (-1 : ℝ) else 1))
  simp only [Fintype.card_fin] at houter
  rw [houter] at h1
  rw [← h1]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u' _ ↦ ?_
  unfold binomProb
  ring

/-- Positivity of the binomial collision gap: for all `h ≥ 2` and
`q ∈ (1 / ((h - 1)^2 + 2), 1 / 2)`,
`(1 - 2 q) · binomEqProb h q + q^(2 h + 1) - (1 - q)^(2 h + 1) > 0`. -/
theorem binomEqProb_gap_pos {h : ℕ} (hh : 2 ≤ h) {q : ℝ}
    (hq_lo : 1 / (((h : ℝ) - 1) ^ 2 + 2) < q) (hq_hi : q < 1 / 2) :
    0 < (1 - 2 * q) * binomEqProb h q + q ^ (2 * h + 1) - (1 - q) ^ (2 * h + 1) := by
  have hpos_den : (0 : ℝ) < ((h : ℝ) - 1) ^ 2 + 2 := by positivity
  have hq0 : 0 < q := lt_trans (div_pos one_pos hpos_den) hq_lo
  have h1q : 0 < 1 - q := by linarith
  have h12q : 0 < 1 - 2 * q := by linarith
  have hqle : q ≤ 1 - q := by linarith
  have hsub3 : ({0, 1, 2} : Finset ℕ) ⊆ range (h + 1) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    exact mem_range.2 (by omega)
  have hbinom_lb :
      (1 - q) ^ (2 * h) + (h : ℝ) ^ 2 * q ^ 2 * (1 - q) ^ (2 * h - 2) +
        q ^ 4 * (1 - q) ^ (2 * h - 4) ≤ binomEqProb h q := by
    have hsum_le :
        ∑ i ∈ ({0, 1, 2} : Finset ℕ), (binomProb h q i) ^ 2 ≤ binomEqProb h q :=
      sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ sq_nonneg _
    have hchoose2 : (1 : ℝ) ≤ (h.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hh
    have h2 : q ^ 4 * (1 - q) ^ (2 * h - 4) ≤ (binomProb h q 2) ^ 2 := by
      unfold binomProb
      have he : 2 * (h - 2) = 2 * h - 4 := by omega
      have hsq : (1 : ℝ) ≤ (h.choose 2 : ℝ) ^ 2 := by nlinarith
      calc q ^ 4 * (1 - q) ^ (2 * h - 4)
          = 1 * (q ^ 4 * (1 - q) ^ (2 * (h - 2))) := by rw [he, one_mul]
        _ ≤ (h.choose 2 : ℝ) ^ 2 * (q ^ 4 * (1 - q) ^ (2 * (h - 2))) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = ((h.choose 2 : ℝ) * q ^ 2 * (1 - q) ^ (h - 2)) ^ 2 := by ring
    have h0 : (binomProb h q 0) ^ 2 = (1 - q) ^ (2 * h) := by
      unfold binomProb
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
      rw [← pow_mul, mul_comm h 2]
    have h1 : (binomProb h q 1) ^ 2 = (h : ℝ) ^ 2 * q ^ 2 * (1 - q) ^ (2 * h - 2) := by
      unfold binomProb
      have he : 2 * (h - 1) = 2 * h - 2 := by omega
      simp only [Nat.choose_one_right, pow_one]
      rw [← he]
      ring
    have h3sum :
        ∑ i ∈ ({0, 1, 2} : Finset ℕ), (binomProb h q i) ^ 2 =
          (binomProb h q 0) ^ 2 + (binomProb h q 1) ^ 2 + (binomProb h q 2) ^ 2 := by
      simp [add_assoc]
    linarith
  have hgeom :
      (1 - q) ^ (2 * h + 1) - q ^ (2 * h + 1) =
        (1 - 2 * q) * ∑ j ∈ range (2 * h + 1), q ^ j * (1 - q) ^ (2 * h - j) := by
    have hg := geom_sum₂_mul (1 - q) q (2 * h + 1)
    have hrew :
        (∑ j ∈ range (2 * h + 1), (1 - q) ^ j * q ^ (2 * h + 1 - 1 - j)) =
          ∑ j ∈ range (2 * h + 1), q ^ j * (1 - q) ^ (2 * h - j) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ 2 * h := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have h1 : 2 * h + 1 - 1 - j = 2 * h - j := by omega
      have h2 : 2 * h + 1 - 1 - (2 * h - j) = j := by omega
      rw [h1, h2, mul_comm]
    rw [show 1 - 2 * q = (1 - q) - q by ring, ← hrew]
    linarith
  let S4 : Finset ℕ := {0, 1, 2, 4}
  have hS4_sub : S4 ⊆ range (2 * h + 1) := by
    intro j hj
    simp only [S4, mem_insert, mem_singleton] at hj
    exact mem_range.2 (by omega)
  have hrest_card : (range (2 * h + 1) \ S4).card = 2 * h - 3 := by
    have hS4_card : S4.card = 4 := by decide
    rw [card_sdiff_of_subset hS4_sub, card_range, hS4_card]
    omega
  have hrest_le :
      ∑ j ∈ range (2 * h + 1) \ S4, q ^ j * (1 - q) ^ (2 * h - j) ≤
        ((2 * h - 3 : ℕ) : ℝ) * (q ^ 3 * (1 - q) ^ (2 * h - 3)) := by
    calc ∑ j ∈ range (2 * h + 1) \ S4, q ^ j * (1 - q) ^ (2 * h - j)
        ≤ ∑ _j ∈ range (2 * h + 1) \ S4, (q ^ 3 * (1 - q) ^ (2 * h - 3)) := by
          refine sum_le_sum fun j hj ↦ ?_
          rw [mem_sdiff, mem_range] at hj
          have hj3 : 3 ≤ j := by
            by_contra hlt
            have : j ∈ S4 := by simp only [S4, mem_insert, mem_singleton]; omega
            exact hj.2 this
          have hqj : q ^ j = q ^ 3 * q ^ (j - 3) := by
            rw [← pow_add, show 3 + (j - 3) = j by omega]
          have hje : (1 - q) ^ (2 * h - 3) = (1 - q) ^ (j - 3) * (1 - q) ^ (2 * h - j) := by
            rw [← pow_add, show (j - 3) + (2 * h - j) = 2 * h - 3 by omega]
          have hpow : q ^ (j - 3) ≤ (1 - q) ^ (j - 3) :=
            pow_le_pow_left₀ hq0.le hqle (j - 3)
          have hnn : 0 ≤ q ^ 3 * (1 - q) ^ (2 * h - j) := by positivity
          calc q ^ j * (1 - q) ^ (2 * h - j)
              = q ^ (j - 3) * (q ^ 3 * (1 - q) ^ (2 * h - j)) := by rw [hqj]; ring
            _ ≤ (1 - q) ^ (j - 3) * (q ^ 3 * (1 - q) ^ (2 * h - j)) :=
                mul_le_mul_of_nonneg_right hpow hnn
            _ = q ^ 3 * (1 - q) ^ (2 * h - 3) := by rw [hje]; ring
      _ = ((2 * h - 3 : ℕ) : ℝ) * (q ^ 3 * (1 - q) ^ (2 * h - 3)) := by
          rw [sum_const, hrest_card, nsmul_eq_mul]
  have hS4_sum :
      ∑ j ∈ S4, q ^ j * (1 - q) ^ (2 * h - j) =
        (1 - q) ^ (2 * h) + q * (1 - q) ^ (2 * h - 1) +
          q ^ 2 * (1 - q) ^ (2 * h - 2) + q ^ 4 * (1 - q) ^ (2 * h - 4) := by
    have h0 : (0 : ℕ) ∉ ({1, 2, 4} : Finset ℕ) := by decide
    have h1 : (1 : ℕ) ∉ ({2, 4} : Finset ℕ) := by decide
    have h2 : (2 : ℕ) ∉ ({4} : Finset ℕ) := by decide
    simp only [S4, sum_insert h0, sum_insert h1, sum_insert h2, sum_singleton,
      pow_zero, one_mul, Nat.sub_zero, pow_one]
    ring
  have hgeom_split :
      ∑ j ∈ range (2 * h + 1), q ^ j * (1 - q) ^ (2 * h - j) =
        (∑ j ∈ S4, q ^ j * (1 - q) ^ (2 * h - j)) +
          ∑ j ∈ range (2 * h + 1) \ S4, q ^ j * (1 - q) ^ (2 * h - j) := by
    rw [← sum_sdiff hS4_sub, add_comm]
  have hcast : ((2 * h - 3 : ℕ) : ℝ) = 2 * (h : ℝ) - 3 := by
    have : 3 ≤ 2 * h := by omega
    rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  have hq3_le : q ^ 3 * (1 - q) ^ (2 * h - 3) ≤ q ^ 2 * (1 - q) ^ (2 * h - 2) := by
    have h1 : q ^ 3 * (1 - q) ^ (2 * h - 3) = q * (q ^ 2 * (1 - q) ^ (2 * h - 3)) := by ring
    have h2 : q ^ 2 * (1 - q) ^ (2 * h - 2) = (1 - q) * (q ^ 2 * (1 - q) ^ (2 * h - 3)) := by
      have he : 2 * h - 2 = (2 * h - 3) + 1 := by omega
      rw [he, pow_succ]; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hqle (by positivity)
  have h2h3_nn : (0 : ℝ) ≤ 2 * (h : ℝ) - 3 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    linarith
  have h1q_split : (1 - q) ^ (2 * h - 1) = (1 - q) * (1 - q) ^ (2 * h - 2) := by
    have he : 2 * h - 1 = (2 * h - 2) + 1 := by omega
    rw [he, pow_succ']
  have hcrit : 0 < ((h : ℝ) ^ 2 - 2 * (h : ℝ) + 3) * q - 1 := by
    have hmul := (div_lt_iff₀ hpos_den).1 hq_lo
    nlinarith
  have hinner_pos :
      0 < binomEqProb h q - ∑ j ∈ range (2 * h + 1), q ^ j * (1 - q) ^ (2 * h - j) := by
    have hstep1 :
        ((h : ℝ) ^ 2 - 1) * q ^ 2 * (1 - q) ^ (2 * h - 2) - q * (1 - q) ^ (2 * h - 1) -
          (2 * (h : ℝ) - 3) * (q ^ 3 * (1 - q) ^ (2 * h - 3)) ≤
            binomEqProb h q - ∑ j ∈ range (2 * h + 1), q ^ j * (1 - q) ^ (2 * h - j) := by
      rw [hgeom_split, hS4_sum]
      rw [hcast] at hrest_le
      linarith
    have hstep2 :
        (2 * (h : ℝ) - 3) * (q ^ 3 * (1 - q) ^ (2 * h - 3)) ≤
          (2 * (h : ℝ) - 3) * (q ^ 2 * (1 - q) ^ (2 * h - 2)) :=
      mul_le_mul_of_nonneg_left hq3_le h2h3_nn
    have hstep3 :
        q * (1 - q) ^ (2 * h - 2) * (((h : ℝ) ^ 2 - 2 * (h : ℝ) + 3) * q - 1) ≤
          binomEqProb h q - ∑ j ∈ range (2 * h + 1), q ^ j * (1 - q) ^ (2 * h - j) := by
      have hid :
          ((h : ℝ) ^ 2 - 1) * q ^ 2 * (1 - q) ^ (2 * h - 2) - q * (1 - q) ^ (2 * h - 1) -
            (2 * (h : ℝ) - 3) * (q ^ 2 * (1 - q) ^ (2 * h - 2)) =
              q * (1 - q) ^ (2 * h - 2) * (((h : ℝ) ^ 2 - 2 * (h : ℝ) + 3) * q - 1) := by
        rw [h1q_split]; ring
      linarith
    have hpos_prod :
        0 < q * (1 - q) ^ (2 * h - 2) * (((h : ℝ) ^ 2 - 2 * (h : ℝ) + 3) * q - 1) :=
      mul_pos (mul_pos hq0 (pow_pos h1q _)) hcrit
    linarith
  have hgoal :
      (1 - 2 * q) * binomEqProb h q + q ^ (2 * h + 1) - (1 - q) ^ (2 * h + 1) =
        (1 - 2 * q) *
          (binomEqProb h q - ∑ j ∈ range (2 * h + 1), q ^ j * (1 - q) ^ (2 * h - j)) := by
    linarith [hgeom]
  rw [hgoal]
  exact mul_pos h12q hinner_pos

/-- Binomial tail union bound: for `r ≤ n` and `q ∈ [0, 1]`,
`∑_{k = r}^n C(n, k) q^k (1 - q)^{n - k} ≤ C(n, r) q^r`. -/
theorem sum_choose_tail_le {n r : ℕ} (hrn : r ≤ n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ k ∈ Icc r n, (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) ≤
      (n.choose r : ℝ) * q ^ r := by
  have hterm (k : ℕ) (hk : k ∈ Icc r n) :
      (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) ≤
        (n.choose r : ℝ) * q ^ r *
          (((n - r).choose (k - r) : ℝ) * q ^ (k - r) * (1 - q) ^ ((n - r) - (k - r))) := by
    rw [mem_Icc] at hk
    have h1 : (1 : ℝ) ≤ (k.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hk.1
    have hchoose_nat : n.choose k * k.choose r = n.choose r * (n - r).choose (k - r) := by
      have h1f := Nat.choose_mul_factorial_mul_factorial hk.2
      have h2f := Nat.choose_mul_factorial_mul_factorial hk.1
      have h3f := Nat.choose_mul_factorial_mul_factorial (le_trans hk.1 hk.2)
      have h4f := Nat.choose_mul_factorial_mul_factorial (by omega : k - r ≤ n - r)
      have hsub' : n - r - (k - r) = n - k := by omega
      rw [hsub'] at h4f
      have hlhs :
          (n.choose k * k.choose r) * (r.factorial * (k - r).factorial * (n - k).factorial) =
            n.factorial := by
        calc (n.choose k * k.choose r) * (r.factorial * (k - r).factorial * (n - k).factorial)
            = n.choose k * (k.choose r * r.factorial * (k - r).factorial) *
                (n - k).factorial := by ring
          _ = n.choose k * k.factorial * (n - k).factorial := by rw [h2f]
          _ = n.factorial := h1f
      have hrhs :
          (n.choose r * (n - r).choose (k - r)) *
              (r.factorial * (k - r).factorial * (n - k).factorial) = n.factorial := by
        calc (n.choose r * (n - r).choose (k - r)) *
                (r.factorial * (k - r).factorial * (n - k).factorial)
            = n.choose r * r.factorial *
                ((n - r).choose (k - r) * (k - r).factorial * (n - k).factorial) := by ring
          _ = n.choose r * r.factorial * (n - r).factorial := by rw [h4f]
          _ = n.factorial := h3f
      exact Nat.eq_of_mul_eq_mul_right (by positivity) (hlhs.trans hrhs.symm)
    have hchoose : (n.choose k : ℝ) * (k.choose r : ℝ) =
        (n.choose r : ℝ) * ((n - r).choose (k - r) : ℝ) := by exact_mod_cast hchoose_nat
    have hpow : q ^ k = q ^ r * q ^ (k - r) := by
      rw [← pow_add, Nat.add_sub_of_le hk.1]
    have hsub : n - k = (n - r) - (k - r) := by omega
    have hnn : 0 ≤ (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) := by
      have : 0 ≤ 1 - q := by linarith
      positivity
    calc (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)
        ≤ (k.choose r : ℝ) * ((n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)) :=
          le_mul_of_one_le_left hnn h1
      _ = (n.choose k : ℝ) * (k.choose r : ℝ) * q ^ k * (1 - q) ^ (n - k) := by ring
      _ = (n.choose r : ℝ) * ((n - r).choose (k - r) : ℝ) * (q ^ r * q ^ (k - r)) *
            (1 - q) ^ ((n - r) - (k - r)) := by rw [hchoose, hpow, hsub]
      _ = _ := by ring
  calc ∑ k ∈ Icc r n, (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)
      ≤ ∑ k ∈ Icc r n, (n.choose r : ℝ) * q ^ r *
          (((n - r).choose (k - r) : ℝ) * q ^ (k - r) * (1 - q) ^ ((n - r) - (k - r))) :=
        sum_le_sum hterm
    _ = (n.choose r : ℝ) * q ^ r *
          ∑ k ∈ Icc r n, ((n - r).choose (k - r) : ℝ) * q ^ (k - r) *
            (1 - q) ^ ((n - r) - (k - r)) := by rw [← mul_sum]
    _ = (n.choose r : ℝ) * q ^ r *
          ∑ j ∈ range (n - r + 1), ((n - r).choose j : ℝ) * q ^ j * (1 - q) ^ ((n - r) - j) := by
        congr 1
        refine sum_nbij' (fun k ↦ k - r) (fun j ↦ j + r) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Icc] at hk; exact mem_range.2 (by omega)
        · intro j hj; rw [mem_range] at hj; exact mem_Icc.2 (by omega)
        · intro k hk; rw [mem_Icc] at hk; omega
        · intro j _; omega
        · intro _ _; rfl
    _ = (n.choose r : ℝ) * q ^ r * (q + (1 - q)) ^ (n - r) := by
        congr 1
        rw [add_pow]
        refine sum_congr rfl fun j _ ↦ by ring
    _ = (n.choose r : ℝ) * q ^ r := by
        rw [add_sub_cancel, one_pow, mul_one]

end CslibFrontier.BooleanAnalysis
