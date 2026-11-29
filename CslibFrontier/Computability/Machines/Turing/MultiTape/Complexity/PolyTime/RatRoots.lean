/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial-Time Rational Root Finding for Quadratics and Cubics

Exact deterministic polynomial-time algorithms over `ℚ` for enumerating all rational roots of
monic quadratic polynomials `X² + b X + c` (`quadRatRoots`) and monic cubic polynomials
`X³ + b X² + c X + d` (`cubicRatRoots`).

## Main results

- `quadRatRoots` & `mem_quadRatRoots_iff`: exact integer square-root test on the reduced
  numerator and denominator of the discriminant `b² - 4 c`.
- `cubicRatRoots` & `mem_cubicRatRoots_iff`: clears denominators to obtain a monic integer cubic
  `m³ + c₂ m² + c₁ m + c₀`, bounds integer roots in `[-M, M]` via Cauchy's bound, partitions
  `[-M, M]` into at most three strictly monotone intervals using the discrete derivative, and
  locates each candidate root by binary search.
- `quadRatRoots_polyTime` & `cubicRatRoots_polyTime`: `ComputableInPolyTime` certificates over
  `encRat` and `encList encRat`.
-/

public section

namespace CslibFrontier.Computability.PolyTime.RatRoots

open Turing.MultiTapeTM

/-! ### Part 1: Monic Quadratic Rational Roots -/

/-- Exact list of all rational roots of `r² + b r + c = 0`. -/
def quadRatRoots (b c : ℚ) : List ℚ :=
  let disc : ℚ := b ^ 2 - 4 * c
  let sn : ℕ := disc.num.natAbs.sqrt
  let sd : ℕ := disc.den.sqrt
  if decide (0 ≤ disc.num) && decide (sn * sn = disc.num.natAbs) &&
      decide (sd * sd = disc.den) then
    let s : ℚ := Rat.divInt (sn : ℤ) (sd : ℤ)
    [(-b + s) / 2, (-b - s) / 2]
  else
    []

/-- `quadRatRoots b c` contains precisely the rational roots of `r² + b r + c = 0`. -/
theorem mem_quadRatRoots_iff (b c r : ℚ) :
    r ∈ quadRatRoots b c ↔ r ^ 2 + b * r + c = 0 := by
  dsimp only [quadRatRoots]
  set disc : ℚ := b ^ 2 - 4 * c
  set sn : ℕ := disc.num.natAbs.sqrt
  set sd : ℕ := disc.den.sqrt
  have hquad : r ^ 2 + b * r + c = 0 ↔ (2 * r + b) ^ 2 = disc := by
    constructor <;> intro h <;> dsimp only [disc] at * <;> nlinarith
  rw [hquad]
  by_cases hcond : 0 ≤ disc.num ∧ sn * sn = disc.num.natAbs ∧ sd * sd = disc.den
  · rcases hcond with ⟨hnn, hsn, hsd⟩
    have hcond_true : (decide (0 ≤ disc.num) && decide (sn * sn = disc.num.natAbs) &&
        decide (sd * sd = disc.den)) = true := by
      simp [hnn, hsn, hsd]
    simp only [hcond_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    have hsd_ne : (sd : ℚ) ≠ 0 := by
      intro h0
      have hsd0 : sd = 0 := by exact_mod_cast h0
      have hden0 : disc.den = 0 := by rw [← hsd, hsd0]
      exact disc.den_nz hden0
    have hs_eq : Rat.divInt (sn : ℤ) (sd : ℤ) = (sn : ℚ) / (sd : ℚ) := by
      rw [Rat.divInt_eq_div]
      norm_cast
    have hs_sq : (Rat.divInt (sn : ℤ) (sd : ℤ)) ^ 2 = disc := by
      rw [hs_eq, div_pow]
      have hnum_eq : ((sn : ℚ) ^ 2) = (disc.num : ℚ) := by
        have h1 : (sn : ℤ) ^ 2 = disc.num := by
          have hsnZ : (sn : ℤ) * (sn : ℤ) = (disc.num.natAbs : ℤ) := by exact_mod_cast hsn
          have habsZ : (disc.num.natAbs : ℤ) = disc.num := Int.natAbs_of_nonneg hnn
          nlinarith
        exact_mod_cast h1
      have hden_eq : ((sd : ℚ) ^ 2) = (disc.den : ℚ) := by
        have h1 : sd ^ 2 = disc.den := by simpa [sq] using hsd
        exact_mod_cast h1
      rw [hnum_eq, hden_eq, Rat.num_div_den]
    constructor
    · rintro (rfl | rfl) <;>
        (have : (2 * ((-b + Rat.divInt (sn : ℤ) (sd : ℤ)) / 2) + b) ^ 2 =
            (Rat.divInt (sn : ℤ) (sd : ℤ)) ^ 2 := by ring
         have : (2 * ((-b - Rat.divInt (sn : ℤ) (sd : ℤ)) / 2) + b) ^ 2 =
            (Rat.divInt (sn : ℤ) (sd : ℤ)) ^ 2 := by ring
         nlinarith [hs_sq])
    · intro hsq
      have hdiff : (2 * r + b - Rat.divInt (sn : ℤ) (sd : ℤ)) *
          (2 * r + b + Rat.divInt (sn : ℤ) (sd : ℤ)) = 0 := by
        nlinarith [hs_sq]
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · left; linarith
      · right; linarith
  · have hcond_false : (decide (0 ≤ disc.num) && decide (sn * sn = disc.num.natAbs) &&
        decide (sd * sd = disc.den)) = false := by
      rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]
      by_cases h1 : 0 ≤ disc.num
      · by_cases h2 : sn * sn = disc.num.natAbs
        · have h3 : ¬ (sd * sd = disc.den) := fun h3 => hcond ⟨h1, h2, h3⟩
          right; simp [h3]
        · left; right; simp [h2]
      · left; left; simp [h1]
    simp only [hcond_false, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
    intro hsq
    set t : ℚ := 2 * r + b
    have hnum : disc.num = t.num ^ 2 := by
      rw [← hsq, Rat.num_pow]
    have hden : disc.den = t.den ^ 2 := by
      rw [← hsq, Rat.den_pow]
    have hnn : 0 ≤ disc.num := by rw [hnum]; positivity
    have hnatAbs : disc.num.natAbs = t.num.natAbs * t.num.natAbs := by
      rw [hnum, Int.natAbs_pow, sq]
    have hsn : sn * sn = disc.num.natAbs := by
      dsimp only [sn]
      rw [hnatAbs, Nat.sqrt_eq]
    have hsd : sd * sd = disc.den := by
      dsimp only [sd]
      rw [hden, sq, Nat.sqrt_eq]
    exact hcond ⟨hnn, hsn, hsd⟩

/-! ### Part 2: Monic Cubic Integer Scaling & Monotone Partition -/

/-- Scaled monic integer cubic `m³ + c₂ m² + c₁ m + c₀`. -/
def intCubic (c2 c1 c0 m : ℤ) : ℤ :=
  m ^ 3 + c2 * m ^ 2 + c1 * m + c0

/-- Integer denominator clearing for `X³ + b X² + c X + d`: returns `(D, c₂, c₁, c₀)` where
`D = b.den * c.den * d.den > 0`. -/
def clearCubicDenoms (b c d : ℚ) : ℕ × ℤ × ℤ × ℤ :=
  let D : ℕ := b.den * c.den * d.den
  let c2 : ℤ := b.num * ((c.den * d.den : ℕ) : ℤ)
  let c1 : ℤ := c.num * ((b.den * d.den : ℕ) : ℤ) * (D : ℤ)
  let c0 : ℤ := d.num * ((b.den * c.den : ℕ) : ℤ) * (D : ℤ) * (D : ℤ)
  (D, c2, c1, c0)

private theorem clearCubicDenoms_pos (b c d : ℚ) : 0 < (clearCubicDenoms b c d).1 :=
  Nat.mul_pos (Nat.mul_pos b.den_pos c.den_pos) d.den_pos

private theorem rat_mul_den (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have h := Rat.num_div_den q
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  exact (eq_div_iff hd).mp h.symm

private theorem clearCubicDenoms_eval (b c d : ℚ) (m : ℤ) :
    let t := clearCubicDenoms b c d
    (intCubic t.2.1 t.2.2.1 t.2.2.2 m : ℚ) =
      (t.1 : ℚ) ^ 3 *
        (((m : ℚ) / (t.1 : ℚ)) ^ 3 + b * ((m : ℚ) / (t.1 : ℚ)) ^ 2 +
          c * ((m : ℚ) / (t.1 : ℚ)) + d) := by
  dsimp only [clearCubicDenoms, intCubic]
  have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  have hc : (c.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  have hd : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_nz
  have hbm := rat_mul_den b
  have hcm := rat_mul_den c
  have hdm := rat_mul_den d
  push_cast
  field_simp
  linear_combination
    (c.den : ℚ) * (d.den : ℚ) * (m : ℚ) ^ 2 * hbm.symm +
    (b.den : ℚ) ^ 2 * (c.den : ℚ) * (d.den : ℚ) ^ 2 * (m : ℚ) * hcm.symm +
    (b.den : ℚ) ^ 3 * (c.den : ℚ) ^ 3 * (d.den : ℚ) ^ 2 * hdm.symm

/-- Monic rational root theorem for `X³ + c₂ X² + c₁ X + c₀`: any rational root is an integer. -/
private theorem int_of_monic_cubic_root {c2 c1 c0 : ℤ} {q : ℚ}
    (hq : q ^ 3 + (c2 : ℚ) * q ^ 2 + (c1 : ℚ) * q + (c0 : ℚ) = 0) :
    q.den = 1 := by
  have hqm := rat_mul_den q
  have hmul : ((q.num ^ 3 + c2 * q.num ^ 2 * (q.den : ℤ) +
      c1 * q.num * (q.den : ℤ) ^ 2 + c0 * (q.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
    push_cast
    linear_combination
      (q.den : ℚ) ^ 3 * hq -
      (q ^ 2 * (q.den : ℚ) ^ 2 + q * (q.den : ℚ) * (q.num : ℚ) + (q.num : ℚ) ^ 2) * hqm -
      (c2 : ℚ) * (q.den : ℚ) * (q * (q.den : ℚ) + (q.num : ℚ)) * hqm -
      (c1 : ℚ) * (q.den : ℚ) ^ 2 * hqm
  have hint : q.num ^ 3 + c2 * q.num ^ 2 * (q.den : ℤ) +
      c1 * q.num * (q.den : ℤ) ^ 2 + c0 * (q.den : ℤ) ^ 3 = 0 := by
    exact_mod_cast hmul
  have hdvdZ : (q.den : ℤ) ∣ q.num ^ 3 := by
    refine ⟨-(c2 * q.num ^ 2 + c1 * q.num * (q.den : ℤ) + c0 * (q.den : ℤ) ^ 2), ?_⟩
    linarith
  have hdvdN : q.den ∣ q.num.natAbs ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa [Int.natAbs_pow] using this
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 3) := (q.reduced.symm).pow_right 3
  exact Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvdN.mul_left 1))

/-- Cauchy bound on integer roots of `m³ + c₂ m² + c₁ m + c₀ = 0`. -/
def cubicCauchyBound (c2 c1 c0 : ℤ) : ℤ :=
  ((1 + c2.natAbs + c1.natAbs + c0.natAbs : ℕ) : ℤ)

private theorem abs_le_cubicCauchyBound {c2 c1 c0 m : ℤ} (hm : intCubic c2 c1 c0 m = 0) :
    -cubicCauchyBound c2 c1 c0 ≤ m ∧ m ≤ cubicCauchyBound c2 c1 c0 := by
  have hM : (m.natAbs : ℤ) ≤ cubicCauchyBound c2 c1 c0 := by
    by_contra hlt
    push Not at hlt
    dsimp only [cubicCauchyBound] at hlt
    have hm_pos : 1 ≤ m.natAbs := by omega
    have hM_lt : 1 + c2.natAbs + c1.natAbs + c0.natAbs < m.natAbs := by omega
    have h1 : (c2 * m ^ 2 + c1 * m + c0).natAbs ≤
        c2.natAbs * m.natAbs ^ 2 + c1.natAbs * m.natAbs + c0.natAbs := by
      calc (c2 * m ^ 2 + c1 * m + c0).natAbs
          ≤ (c2 * m ^ 2 + c1 * m).natAbs + c0.natAbs := Int.natAbs_add_le _ _
        _ ≤ (c2 * m ^ 2).natAbs + (c1 * m).natAbs + c0.natAbs :=
            Nat.add_le_add_right (Int.natAbs_add_le _ _) _
        _ = c2.natAbs * m.natAbs ^ 2 + c1.natAbs * m.natAbs + c0.natAbs := by
            simp [Int.natAbs_mul, Int.natAbs_pow]
    have h2 : c2.natAbs * m.natAbs ^ 2 + c1.natAbs * m.natAbs + c0.natAbs ≤
        (c2.natAbs + c1.natAbs + c0.natAbs) * m.natAbs ^ 2 := by
      have hm1 : 1 ≤ m.natAbs ^ 2 := by nlinarith
      have hm2 : m.natAbs ≤ m.natAbs ^ 2 := by nlinarith
      have ha : c1.natAbs * m.natAbs ≤ c1.natAbs * m.natAbs ^ 2 := Nat.mul_le_mul_left _ hm2
      have hb : c0.natAbs ≤ c0.natAbs * m.natAbs ^ 2 := by
        simpa using Nat.mul_le_mul_left c0.natAbs hm1
      rw [add_mul, add_mul]
      omega
    have h3 : (c2.natAbs + c1.natAbs + c0.natAbs) * m.natAbs ^ 2 < m.natAbs ^ 3 := by
      have hm2 : 0 < m.natAbs ^ 2 := by nlinarith
      nlinarith
    have heq : m ^ 3 = -(c2 * m ^ 2 + c1 * m + c0) := by
      unfold intCubic at hm; linarith
    have habs : m.natAbs ^ 3 = (c2 * m ^ 2 + c1 * m + c0).natAbs := by
      rw [← Int.natAbs_pow, heq, Int.natAbs_neg]
    omega
  constructor <;> omega

/-! ### Part 3: Binary Search on Monotone Integer Intervals -/

/-- One binary-search step on `[lo, hi]` for `intCubic c2 c1 c0`, where `inc = true` means
strictly increasing and `inc = false` means strictly decreasing. -/
def bsearchStep (inc : Bool) (c2 c1 c0 : ℤ) (st : ℤ × ℤ) : ℤ × ℤ :=
  if st.1 < st.2 then
    let mid : ℤ := ((st.1 + st.2 : ℚ) / 2).floor
    let v : ℤ := intCubic c2 c1 c0 mid
    if inc then
      if v < 0 then (mid + 1, st.2) else (st.1, mid)
    else
      if 0 < v then (mid + 1, st.2) else (st.1, mid)
  else
    st

/-- Binary search for an integer root of `intCubic c2 c1 c0` in `[lo, hi]`. -/
def bsearchCubic (inc : Bool) (c2 c1 c0 lo hi : ℤ) : ℤ :=
  ((bsearchStep inc c2 c1 c0)^[(hi - lo).toNat.size] (lo, hi)).1

private theorem floor_midpoint_bounds {lo hi : ℤ} (h : lo < hi) :
    let mid : ℤ := ((lo + hi : ℚ) / 2).floor
    lo ≤ mid ∧ mid < hi ∧ 2 * mid ≤ lo + hi ∧ lo + hi ≤ 2 * mid + 1 := by
  intro mid
  have h1 : (mid : ℚ) ≤ (lo + hi : ℚ) / 2 := Int.floor_le _
  have h2 : (lo + hi : ℚ) / 2 < (mid : ℚ) + 1 := Int.lt_floor_add_one _
  have hz1 : 2 * mid ≤ lo + hi := by
    have : (2 * mid : ℚ) ≤ (lo + hi : ℚ) := by linarith
    exact_mod_cast this
  have hz2 : lo + hi < 2 * mid + 2 := by
    have : (lo + hi : ℚ) < (2 * mid + 2 : ℚ) := by linarith
    exact_mod_cast this
  omega

private theorem bsearchStep_bounds (inc : Bool) (c2 c1 c0 lo₀ hi₀ : ℤ) (st : ℤ × ℤ)
    (hlo : lo₀ ≤ st.1) (hhi : st.2 ≤ hi₀) (hle : st.1 ≤ st.2) :
    let st' := bsearchStep inc c2 c1 c0 st
    lo₀ ≤ st'.1 ∧ st'.2 ≤ hi₀ ∧ st'.1 ≤ st'.2 ∧
      2 * (st'.2 - st'.1).toNat ≤ (st.2 - st.1).toNat := by
  by_cases hlt : st.1 < st.2
  · have hm := floor_midpoint_bounds hlt
    dsimp only at hm
    dsimp only [bsearchStep]
    simp only [hlt, ↓reduceIte]
    cases inc <;> (split_ifs <;> omega)
  · dsimp only [bsearchStep]
    simp only [hlt, ↓reduceIte]
    omega

private theorem bsearchStep_iter_bounds (inc : Bool) (c2 c1 c0 lo hi : ℤ) (hle : lo ≤ hi) :
    ∀ k : ℕ,
      let st := (bsearchStep inc c2 c1 c0)^[k] (lo, hi)
      lo ≤ st.1 ∧ st.2 ≤ hi ∧ st.1 ≤ st.2 ∧
        2 ^ k * (st.2 - st.1).toNat ≤ (hi - lo).toNat := by
  intro k
  induction k with
  | zero => simp [hle]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := bsearchStep_bounds inc c2 c1 c0 lo hi
      ((bsearchStep inc c2 c1 c0)^[k] (lo, hi)) ih.1 ih.2.1 ih.2.2.1
    refine ⟨hstep.1, hstep.2.1, hstep.2.2.1, ?_⟩
    have h1 := hstep.2.2.2
    have h2 := ih.2.2.2
    calc 2 ^ (k + 1) * _ = 2 ^ k * (2 * _) := by ring
      _ ≤ 2 ^ k * _ := Nat.mul_le_mul_left _ h1
      _ ≤ (hi - lo).toNat := h2

private theorem bsearchStep_preserves_root (inc : Bool) (c2 c1 c0 lo₀ hi₀ m : ℤ)
    (hmono : ∀ a b : ℤ, lo₀ ≤ a → a < b → b ≤ hi₀ →
      if inc then intCubic c2 c1 c0 a < intCubic c2 c1 c0 b
      else intCubic c2 c1 c0 b < intCubic c2 c1 c0 a)
    (hm0 : intCubic c2 c1 c0 m = 0)
    (st : ℤ × ℤ) (hlo : lo₀ ≤ st.1) (hhi : st.2 ≤ hi₀)
    (hm1 : st.1 ≤ m) (hm2 : m ≤ st.2) :
    let st' := bsearchStep inc c2 c1 c0 st
    st'.1 ≤ m ∧ m ≤ st'.2 := by
  by_cases hlt : st.1 < st.2
  · have hmb := floor_midpoint_bounds hlt
    dsimp only at hmb
    set mid : ℤ := ((st.1 + st.2 : ℚ) / 2).floor
    dsimp only [bsearchStep]
    simp only [hlt, ↓reduceIte]
    cases inc
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hv
      · change 0 < intCubic c2 c1 c0 mid at hv
        refine ⟨?_, hm2⟩
        by_contra h
        push Not at h
        have hle : m ≤ mid := by omega
        rcases eq_or_lt_of_le hle with rfl | hltm
        · omega
        · have hdec := hmono m mid (by omega) hltm (by omega)
          simp only [Bool.false_eq_true, ↓reduceIte] at hdec
          omega
      · change ¬(0 < intCubic c2 c1 c0 mid) at hv
        refine ⟨hm1, ?_⟩
        by_contra h
        push Not at h
        have hdec := hmono mid m (by omega) (by omega) (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte] at hdec
        omega
    · simp only [↓reduceIte]
      split_ifs with hv
      · change intCubic c2 c1 c0 mid < 0 at hv
        refine ⟨?_, hm2⟩
        by_contra h
        push Not at h
        have hle : m ≤ mid := by omega
        rcases eq_or_lt_of_le hle with rfl | hltm
        · omega
        · have hinc := hmono m mid (by omega) hltm (by omega)
          simp only [↓reduceIte] at hinc
          omega
      · change ¬(intCubic c2 c1 c0 mid < 0) at hv
        refine ⟨hm1, ?_⟩
        by_contra h
        push Not at h
        have hinc := hmono mid m (by omega) (by omega) (by omega)
        simp only [↓reduceIte] at hinc
        omega
  · dsimp only [bsearchStep]
    simp only [hlt, ↓reduceIte]
    exact ⟨hm1, hm2⟩

private theorem bsearchCubic_eq_root (inc : Bool) (c2 c1 c0 lo hi m : ℤ)
    (hmono : ∀ a b : ℤ, lo ≤ a → a < b → b ≤ hi →
      if inc then intCubic c2 c1 c0 a < intCubic c2 c1 c0 b
      else intCubic c2 c1 c0 b < intCubic c2 c1 c0 a)
    (hm0 : intCubic c2 c1 c0 m = 0)
    (hm1 : lo ≤ m) (hm2 : m ≤ hi) :
    bsearchCubic inc c2 c1 c0 lo hi = m := by
  have hle : lo ≤ hi := le_trans hm1 hm2
  have hinv : ∀ k : ℕ,
      let st := (bsearchStep inc c2 c1 c0)^[k] (lo, hi)
      st.1 ≤ m ∧ m ≤ st.2 := by
    intro k
    induction k with
    | zero => exact ⟨hm1, hm2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hb := bsearchStep_iter_bounds inc c2 c1 c0 lo hi hle k
      exact bsearchStep_preserves_root inc c2 c1 c0 lo hi m hmono hm0 _ hb.1 hb.2.1 ih.1 ih.2
  set K := (hi - lo).toNat.size
  have hbK := bsearchStep_iter_bounds inc c2 c1 c0 lo hi hle K
  have hinvK := hinv K
  set st := (bsearchStep inc c2 c1 c0)^[K] (lo, hi)
  have hlt_pow : (hi - lo).toNat < 2 ^ K := Nat.lt_size_self (hi - lo).toNat
  have hzero : (st.2 - st.1).toNat = 0 := by
    by_contra hne
    have hpos : 1 ≤ (st.2 - st.1).toNat := Nat.pos_of_ne_zero hne
    have hmul : 2 ^ K ≤ 2 ^ K * (st.2 - st.1).toNat := Nat.le_mul_of_pos_right _ hpos
    omega
  have heq : st.1 = st.2 := by omega
  dsimp only [bsearchCubic]
  change st.1 = m
  omega

/-- Strictly monotone helper from adjacent integer steps. -/
private theorem strict_mono_of_step {f : ℤ → ℤ} {lo hi : ℤ}
    (hstep : ∀ t : ℤ, lo ≤ t → t < hi → f t < f (t + 1)) :
    ∀ a b : ℤ, lo ≤ a → a < b → b ≤ hi → f a < f b := by
  intro a b ha hab hb
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + (k + 1 : ℕ) := ⟨(b - a - 1).toNat, by omega⟩
  subst hk
  induction k with
  | zero =>
    simpa using hstep a ha (by omega)
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hstep (a + (k + 1 : ℕ)) (by omega) (by omega)
    have heq : a + ((k + 1 + 1 : ℕ) : ℤ) = a + (k + 1 : ℕ) + 1 := by push_cast; ring
    rw [heq]
    omega

/-- Strictly antitone helper from adjacent integer steps. -/
private theorem strict_anti_of_step {f : ℤ → ℤ} {lo hi : ℤ}
    (hstep : ∀ t : ℤ, lo ≤ t → t < hi → f (t + 1) < f t) :
    ∀ a b : ℤ, lo ≤ a → a < b → b ≤ hi → f b < f a := by
  intro a b ha hab hb
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + (k + 1 : ℕ) := ⟨(b - a - 1).toNat, by omega⟩
  subst hk
  induction k with
  | zero =>
    simpa using hstep a ha (by omega)
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hstep (a + (k + 1 : ℕ)) (by omega) (by omega)
    have heq : a + ((k + 1 + 1 : ℕ) : ℤ) = a + (k + 1 : ℕ) + 1 := by push_cast; ring
    rw [heq]
    omega

/-- Exact discrete derivative identity for `intCubic`. -/
private theorem intCubic_diff_identity (c2 c1 c0 m : ℤ) :
    12 * (intCubic c2 c1 c0 (m + 1) - intCubic c2 c1 c0 m) =
      (6 * m + 2 * c2 + 3) ^ 2 - (4 * c2 ^ 2 - 12 * c1 - 3) := by
  unfold intCubic
  ring

/-- Exact candidate integer roots of `intCubic c2 c1 c0` (up to 3 candidates). -/
def intCubicCandidates (c2 c1 c0 : ℤ) : List ℤ :=
  let M : ℤ := cubicCauchyBound c2 c1 c0
  let Δ : ℤ := 4 * c2 ^ 2 - 12 * c1 - 3
  if Δ < 0 then
    [bsearchCubic true c2 c1 c0 (-M) M]
  else
    let s : ℤ := (Δ.toNat.sqrt : ℤ)
    let a : ℤ := -(2 * c2 + 3) - s
    let b : ℤ := -(2 * c2 + 3) + s
    let k1 : ℤ := ((a - 1 : ℚ) / 6).floor
    let k2 : ℤ := ((b : ℚ) / 6).floor
    [bsearchCubic true c2 c1 c0 (-M) (min M (k1 + 1)),
     bsearchCubic false c2 c1 c0 (max (-M) (k1 + 2)) (min M k2),
     bsearchCubic true c2 c1 c0 (max (-M) (k2 + 1)) M]

/-- Exact list of all rational roots of `r³ + b r² + c r + d = 0`. -/
def cubicRatRoots (b c d : ℚ) : List ℚ :=
  let t := clearCubicDenoms b c d
  let D := t.1
  let c2 := t.2.1
  let c1 := t.2.2.1
  let c0 := t.2.2.2
  ((intCubicCandidates c2 c1 c0).filter (fun m => decide (intCubic c2 c1 c0 m = 0))).map
    (fun m => Rat.divInt m (D : ℤ))

private theorem mem_intCubicCandidates_of_root {c2 c1 c0 m : ℤ}
    (hm : intCubic c2 c1 c0 m = 0) :
    m ∈ intCubicCandidates c2 c1 c0 := by
  have hM := abs_le_cubicCauchyBound hm
  dsimp only [intCubicCandidates]
  set M : ℤ := cubicCauchyBound c2 c1 c0
  set Δ : ℤ := 4 * c2 ^ 2 - 12 * c1 - 3
  split_ifs with hΔ
  · rw [List.mem_singleton]
    symm
    refine bsearchCubic_eq_root true c2 c1 c0 (-M) M m ?_ hm hM.1 hM.2
    have hinc := strict_mono_of_step (f := intCubic c2 c1 c0) (lo := -M) (hi := M) (by
      intro t _ _
      have hid := intCubic_diff_identity c2 c1 c0 t
      have hsq : 0 ≤ (6 * t + 2 * c2 + 3) ^ 2 := sq_nonneg _
      linarith)
    intro a b ha hab hb
    simpa using hinc a b ha hab hb
  · push Not at hΔ
    set s : ℤ := (Δ.toNat.sqrt : ℤ)
    set a : ℤ := -(2 * c2 + 3) - s
    set b : ℤ := -(2 * c2 + 3) + s
    set k1 : ℤ := ((a - 1 : ℚ) / 6).floor
    set k2 : ℤ := ((b : ℚ) / 6).floor
    have hs_nonneg : 0 ≤ s := Int.natCast_nonneg _
    have hs_sq_le : s ^ 2 ≤ Δ := by
      have h1 : Δ.toNat.sqrt * Δ.toNat.sqrt ≤ Δ.toNat := Nat.sqrt_le _
      have h2 : (Δ.toNat : ℤ) = Δ := Int.toNat_of_nonneg hΔ
      have h3 : (Δ.toNat.sqrt : ℤ) * (Δ.toNat.sqrt : ℤ) ≤ (Δ.toNat : ℤ) := by exact_mod_cast h1
      nlinarith
    have hΔ_lt_sq : Δ < (s + 1) ^ 2 := by
      have h1 : Δ.toNat < (Δ.toNat.sqrt + 1) * (Δ.toNat.sqrt + 1) := Nat.lt_succ_sqrt _
      have h2 : (Δ.toNat : ℤ) = Δ := Int.toNat_of_nonneg hΔ
      have h3 : (Δ.toNat : ℤ) < ((Δ.toNat.sqrt + 1 : ℕ) : ℤ) * ((Δ.toNat.sqrt + 1 : ℕ) : ℤ) := by
        exact_mod_cast h1
      push_cast at h3
      nlinarith
    have hk1_le : 6 * k1 ≤ a - 1 := by
      have h1 : (k1 : ℚ) ≤ (a - 1 : ℚ) / 6 := Int.floor_le _
      have : (6 * k1 : ℚ) ≤ (a - 1 : ℚ) := by linarith
      exact_mod_cast this
    have hk1_gt : a - 1 < 6 * (k1 + 1) := by
      have h1 : (a - 1 : ℚ) / 6 < (k1 : ℚ) + 1 := Int.lt_floor_add_one _
      have : (a - 1 : ℚ) < (6 * (k1 + 1) : ℚ) := by linarith
      exact_mod_cast this
    have hk2_le : 6 * k2 ≤ b := by
      have h1 : (k2 : ℚ) ≤ (b : ℚ) / 6 := Int.floor_le _
      have : (6 * k2 : ℚ) ≤ (b : ℚ) := by linarith
      exact_mod_cast this
    have hk2_gt : b < 6 * (k2 + 1) := by
      have h1 : (b : ℚ) / 6 < (k2 : ℚ) + 1 := Int.lt_floor_add_one _
      have : (b : ℚ) < (6 * (k2 + 1) : ℚ) := by linarith
      exact_mod_cast this
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    by_cases h1 : m ≤ k1 + 1
    · left
      symm
      refine bsearchCubic_eq_root true c2 c1 c0 (-M) (min M (k1 + 1)) m ?_ hm hM.1 (le_min hM.2 h1)
      have hinc := strict_mono_of_step (f := intCubic c2 c1 c0) (lo := -M)
        (hi := min M (k1 + 1)) (by
          intro t _ ht
          have htk1 : t ≤ k1 := by omega
          have h6t : 6 * t + 2 * c2 + 3 ≤ -(s + 1) := by omega
          have hid := intCubic_diff_identity c2 c1 c0 t
          nlinarith)
      intro x y hx hxy hy
      simpa using hinc x y hx hxy hy
    · by_cases h2 : m ≤ k2
      · right; left
        symm
        refine bsearchCubic_eq_root false c2 c1 c0 (max (-M) (k1 + 2)) (min M k2) m ?_ hm
          (max_le hM.1 (by omega)) (le_min hM.2 h2)
        have hdec := strict_anti_of_step (f := intCubic c2 c1 c0)
          (lo := max (-M) (k1 + 2)) (hi := min M k2) (by
            intro t ht1 ht2
            have hlo_t : k1 + 2 ≤ t := le_trans (le_max_right _ _) ht1
            have hhi_t : t ≤ k2 - 1 := by omega
            have h6a : -s < 6 * t + 2 * c2 + 3 := by omega
            have h6b : 6 * t + 2 * c2 + 3 < s := by omega
            have hsq : (6 * t + 2 * c2 + 3) ^ 2 < s ^ 2 := by nlinarith
            have hid := intCubic_diff_identity c2 c1 c0 t
            linarith)
        intro x y hx hxy hy
        simpa using hdec x y hx hxy hy
      · right; right
        symm
        refine bsearchCubic_eq_root true c2 c1 c0 (max (-M) (k2 + 1)) M m ?_ hm
          (max_le hM.1 (by omega)) hM.2
        have hinc := strict_mono_of_step (f := intCubic c2 c1 c0)
          (lo := max (-M) (k2 + 1)) (hi := M) (by
            intro t ht _
            have htk2 : k2 + 1 ≤ t := le_trans (le_max_right _ _) ht
            have h6t : s + 1 ≤ 6 * t + 2 * c2 + 3 := by omega
            have hid := intCubic_diff_identity c2 c1 c0 t
            nlinarith)
        intro x y hx hxy hy
        simpa using hinc x y hx hxy hy

/-- `cubicRatRoots b c d` contains precisely the rational roots of `r³ + b r² + c r + d = 0`. -/
theorem mem_cubicRatRoots_iff (b c d r : ℚ) :
    r ∈ cubicRatRoots b c d ↔ r ^ 3 + b * r ^ 2 + c * r + d = 0 := by
  unfold cubicRatRoots
  set t := clearCubicDenoms b c d
  have hDpos : 0 < t.1 := clearCubicDenoms_pos b c d
  have hDne : (t.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨m, ⟨_, hm0⟩, rfl⟩
    have hev := clearCubicDenoms_eval b c d m
    dsimp only [t] at hev hm0 ⊢
    rw [hm0, Int.cast_zero] at hev
    have hdiv : Rat.divInt m (t.1 : ℤ) = (m : ℚ) / (t.1 : ℚ) := by
      rw [Rat.divInt_eq_div]; norm_cast
    rw [hdiv]
    have hD3 : ((t.1 : ℚ) ^ 3) ≠ 0 := pow_ne_zero 3 hDne
    rcases mul_eq_zero.mp hev.symm with h0 | hroot
    · exact absurd h0 hD3
    · exact hroot
  · intro hr
    set q : ℚ := (t.1 : ℚ) * r
    have hq_root : q ^ 3 + (t.2.1 : ℚ) * q ^ 2 + (t.2.2.1 : ℚ) * q + (t.2.2.2 : ℚ) = 0 := by
      have hbm := rat_mul_den b
      have hcm := rat_mul_den c
      have hdm := rat_mul_den d
      dsimp only [q, t, clearCubicDenoms]
      push_cast
      linear_combination
        ((b.den : ℚ) * (c.den : ℚ) * (d.den : ℚ)) ^ 3 * hr +
        (c.den : ℚ) ^ 3 * (d.den : ℚ) ^ 3 * (b.den : ℚ) ^ 2 * r ^ 2 * hbm.symm +
        (b.den : ℚ) ^ 3 * (d.den : ℚ) ^ 3 * (c.den : ℚ) ^ 2 * r * hcm.symm +
        (b.den : ℚ) ^ 3 * (c.den : ℚ) ^ 3 * (d.den : ℚ) ^ 2 * hdm.symm
    have hqden : q.den = 1 := int_of_monic_cubic_root hq_root
    have hq_int : (q.num : ℚ) = q := by
      have := Rat.num_div_den q
      rw [hqden, Nat.cast_one, div_one] at this
      exact this
    have hm_root : intCubic t.2.1 t.2.2.1 t.2.2.2 q.num = 0 := by
      have : ((intCubic t.2.1 t.2.2.1 t.2.2.2 q.num : ℤ) : ℚ) = 0 := by
        unfold intCubic
        push_cast
        rw [hq_int]
        exact hq_root
      exact_mod_cast this
    refine ⟨q.num, ⟨mem_intCubicCandidates_of_root hm_root, hm_root⟩, ?_⟩
    rw [Rat.divInt_eq_div, Int.cast_natCast, hq_int]
    dsimp only [q]
    field_simp

/-! ### Part 4: Polynomial-Time Certificates -/

private theorem poly_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB :=
  (funext h) ▸ hf

private theorem poly_intCubic {α : Type} {encIn : α ↪ List Bool}
    {c2 c1 c0 m : α → ℤ}
    (hc2 : ComputableInPolyTime c2 encIn encIntBin)
    (hc1 : ComputableInPolyTime c1 encIn encIntBin)
    (hc0 : ComputableInPolyTime c0 encIn encIntBin)
    (hm : ComputableInPolyTime m encIn encIntBin) :
    ComputableInPolyTime (fun x => intCubic (c2 x) (c1 x) (c0 x) (m x)) encIn encIntBin := by
  have hm2 := ComputableInPolyTime.intBin_mul' hm hm
  have hm3 := ComputableInPolyTime.intBin_mul' hm2 hm
  have hres := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_add' hm3 (ComputableInPolyTime.intBin_mul' hc2 hm2))
      (ComputableInPolyTime.intBin_mul' hc1 hm))
    hc0
  exact poly_congr hres fun x => by unfold intCubic; ring

private theorem poly_quadRatRoots {α : Type} {encIn : α ↪ List Bool}
    {bf cf : α → ℚ}
    (hb : ComputableInPolyTime bf encIn encRat)
    (hc : ComputableInPolyTime cf encIn encRat) :
    ComputableInPolyTime (fun x => quadRatRoots (bf x) (cf x)) encIn (encList encRat) := by
  have hdisc : ComputableInPolyTime (fun x => (bf x) ^ 2 - 4 * cf x) encIn encRat := by
    have h1 := ComputableInPolyTime.rat_mul' hb hb
    have h2 := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (4 : ℚ)) hc
    exact poly_congr (ComputableInPolyTime.rat_sub' h1 h2) fun x => by ring
  have hnum := ComputableInPolyTime.rat_num.comp hdisc
  have hden := ComputableInPolyTime.rat_den.comp hdisc
  have hnumAbs := ComputableInPolyTime.intBin_natAbs.comp hnum
  have hsn := ComputableInPolyTime.binary_sqrt' hnumAbs
  have hsd := ComputableInPolyTime.binary_sqrt' hden
  have hnn : ComputableInPolyTime (fun x => decide (0 ≤ ((bf x) ^ 2 - 4 * cf x).num))
      encIn encBool :=
    ComputableInPolyTime.intBin_le' (ComputableInPolyTime.const (0 : ℤ)) hnum
  have hsn_eq : ComputableInPolyTime
      (fun x =>
        decide (((bf x) ^ 2 - 4 * cf x).num.natAbs.sqrt *
            ((bf x) ^ 2 - 4 * cf x).num.natAbs.sqrt =
          ((bf x) ^ 2 - 4 * cf x).num.natAbs))
      encIn encBool := by
    have hsq := ComputableInPolyTime.binary_mul' hsn hsn
    have hle1 := ComputableInPolyTime.binary_le' hsq hnumAbs
    have hle2 := ComputableInPolyTime.binary_le' hnumAbs hsq
    exact poly_congr (ComputableInPolyTime.bool_and' hle1 hle2) fun x => by
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply]
      omega
  have hsd_eq : ComputableInPolyTime
      (fun x =>
        decide (((bf x) ^ 2 - 4 * cf x).den.sqrt * ((bf x) ^ 2 - 4 * cf x).den.sqrt =
          ((bf x) ^ 2 - 4 * cf x).den))
      encIn encBool := by
    have hsq := ComputableInPolyTime.binary_mul' hsd hsd
    have hle1 := ComputableInPolyTime.binary_le' hsq hden
    have hle2 := ComputableInPolyTime.binary_le' hden hsq
    exact poly_congr (ComputableInPolyTime.bool_and' hle1 hle2) fun x => by
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply]
      omega
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hnn hsn_eq) hsd_eq
  have hs := ComputableInPolyTime.rat_divInt'
    (ComputableInPolyTime.intBin_natCast.comp hsn)
    (ComputableInPolyTime.intBin_natCast.comp hsd)
  have hr1 := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_neg' hb) hs)
    (ComputableInPolyTime.const (2 : ℚ))
  have hr2 := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.rat_neg' hb) hs)
    (ComputableInPolyTime.const (2 : ℚ))
  have hlist := (ComputableInPolyTime.cons encRat).comp
    (hr1.prod ((ComputableInPolyTime.cons encRat).comp
      (hr2.prod (ComputableInPolyTime.const ([] : List ℚ)))))
  exact poly_congr (hcond.ite' hlist (ComputableInPolyTime.const ([] : List ℚ))) fun x => by
    simp only [quadRatRoots, Function.comp_apply]

/-- `quadRatRoots` is computable in deterministic polynomial time. -/
theorem quadRatRoots_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ => quadRatRoots p.1 p.2)
      (encPair encRat encRat) (encList encRat) :=
  poly_quadRatRoots (ComputableInPolyTime.fst encRat encRat)
    (ComputableInPolyTime.snd encRat encRat)

private theorem poly_bsearchStep (inc : Bool) :
    ComputableInPolyTime
      (fun p : (ℤ × ℤ × ℤ) × (ℤ × ℤ) => bsearchStep inc p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encIntBin (encPair encIntBin encIntBin)) (encPair encIntBin encIntBin))
      (encPair encIntBin encIntBin) := by
  let encP := encPair (encPair encIntBin (encPair encIntBin encIntBin))
    (encPair encIntBin encIntBin)
  have hp1 : ComputableInPolyTime (fun p : (ℤ × ℤ × ℤ) × (ℤ × ℤ) => p.1) encP _ :=
    ComputableInPolyTime.fst _ _
  have hp2 : ComputableInPolyTime (fun p : (ℤ × ℤ × ℤ) × (ℤ × ℤ) => p.2) encP _ :=
    ComputableInPolyTime.snd _ _
  have hc2 := (ComputableInPolyTime.fst encIntBin _).comp hp1
  have hc1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp
    ((ComputableInPolyTime.snd encIntBin _).comp hp1)
  have hc0 := (ComputableInPolyTime.snd encIntBin encIntBin).comp
    ((ComputableInPolyTime.snd encIntBin _).comp hp1)
  have hlo := (ComputableInPolyTime.fst encIntBin encIntBin).comp hp2
  have hhi := (ComputableInPolyTime.snd encIntBin encIntBin).comp hp2
  have hlt := ComputableInPolyTime.intBin_lt' hlo hhi
  have hmid : ComputableInPolyTime
      (fun p : (ℤ × ℤ × ℤ) × (ℤ × ℤ) => ((p.2.1 + p.2.2 : ℚ) / 2).floor) encP encIntBin := by
    have hq := ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_add'
        (ComputableInPolyTime.rat_intCast.comp hlo)
        (ComputableInPolyTime.rat_intCast.comp hhi))
      (ComputableInPolyTime.const (2 : ℚ))
    exact ComputableInPolyTime.rat_floor' hq
  have hv := poly_intCubic hc2 hc1 hc0 hmid
  have hmid1 := ComputableInPolyTime.intBin_add' hmid (ComputableInPolyTime.const (1 : ℤ))
  have hleft := hmid1.prod hhi
  have hright := hlo.prod hmid
  have hbranch : ComputableInPolyTime
      (fun p : (ℤ × ℤ × ℤ) × (ℤ × ℤ) =>
        let mid := ((p.2.1 + p.2.2 : ℚ) / 2).floor
        let v := intCubic p.1.1 p.1.2.1 p.1.2.2 mid
        if inc then (if v < 0 then (mid + 1, p.2.2) else (p.2.1, mid))
        else (if 0 < v then (mid + 1, p.2.2) else (p.2.1, mid)))
      encP (encPair encIntBin encIntBin) := by
    cases inc
    · have hcnd := ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.const (0 : ℤ)) hv
      exact poly_congr (hcnd.ite' hleft hright) fun p => by simp
    · have hcnd := ComputableInPolyTime.intBin_lt' hv (ComputableInPolyTime.const (0 : ℤ))
      exact poly_congr (hcnd.ite' hleft hright) fun p => by simp
  exact poly_congr (hlt.ite' hbranch hp2) fun p => by
    unfold bsearchStep
    simp

private theorem poly_bsearchCubic {α : Type} {encIn : α ↪ List Bool} (inc : Bool)
    {c2 c1 c0 lo hi : α → ℤ}
    (hc2 : ComputableInPolyTime c2 encIn encIntBin)
    (hc1 : ComputableInPolyTime c1 encIn encIntBin)
    (hc0 : ComputableInPolyTime c0 encIn encIntBin)
    (hlo : ComputableInPolyTime lo encIn encIntBin)
    (hhi : ComputableInPolyTime hi encIn encIntBin) :
    ComputableInPolyTime
      (fun x => bsearchCubic inc (c2 x) (c1 x) (c0 x) (lo x) (hi x))
      encIn encIntBin := by
  have hpar := hc2.prod (hc1.prod hc0)
  have hinit := hlo.prod hhi
  have hcount : ComputableInPolyTime (fun x => (hi x - lo x).toNat.size) encIn encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_sub' hhi hlo))
  have hB : PolyBounded (fun x => (encIn x).length)
      (fun x => 3 * (max (lo x).natAbs (hi x).natAbs).size + 4) := by
    obtain ⟨c1', d1', h1'⟩ := hlo.polyBounded_length.exists_le
    obtain ⟨c2', d2', h2'⟩ := hhi.polyBounded_length.exists_le
    refine PolyBounded.of_forall_le (3 * (c1' + c2') + 4) (max d1' d2') fun x => ?_
    have hlo_sz : (lo x).natAbs.size ≤ (encIntBin (lo x)).length := by
      rw [length_encIntBin]; omega
    have hhi_sz : (hi x).natAbs.size ≤ (encIntBin (hi x)).length := by
      rw [length_encIntBin]; omega
    have hmax_sz : (max (lo x).natAbs (hi x).natAbs).size ≤
        max (lo x).natAbs.size (hi x).natAbs.size := by
      rcases le_total (lo x).natAbs (hi x).natAbs with h | h
      · rw [max_eq_right h]; exact le_max_right _ _
      · rw [max_eq_left h]; exact le_max_left _ _
    have hpow1 : ((encIn x).length + 1) ^ d1' ≤ ((encIn x).length + 1) ^ max d1' d2' :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hpow2 : ((encIn x).length + 1) ^ d2' ≤ ((encIn x).length + 1) ^ max d1' d2' :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hpow_ge : 1 ≤ ((encIn x).length + 1) ^ max d1' d2' :=
      Nat.one_le_pow _ _ (by omega)
    have hbound1 : (lo x).natAbs.size ≤ c1' * ((encIn x).length + 1) ^ max d1' d2' :=
      hlo_sz.trans ((h1' x).trans (Nat.mul_le_mul_left _ hpow1))
    have hbound2 : (hi x).natAbs.size ≤ c2' * ((encIn x).length + 1) ^ max d1' d2' :=
      hhi_sz.trans ((h2' x).trans (Nat.mul_le_mul_left _ hpow2))
    have hmax_le : (max (lo x).natAbs (hi x).natAbs).size ≤
        (c1' + c2') * ((encIn x).length + 1) ^ max d1' d2' := by
      have : max (lo x).natAbs.size (hi x).natAbs.size ≤
          c1' * ((encIn x).length + 1) ^ max d1' d2' +
          c2' * ((encIn x).length + 1) ^ max d1' d2' := by
        exact max_le (Nat.le_add_right_of_le hbound1) (Nat.le_add_left_of_le hbound2)
      calc (max (lo x).natAbs (hi x).natAbs).size
          ≤ max (lo x).natAbs.size (hi x).natAbs.size := hmax_sz
        _ ≤ _ := this
        _ = (c1' + c2') * ((encIn x).length + 1) ^ max d1' d2' := by ring
    calc 3 * (max (lo x).natAbs (hi x).natAbs).size + 4
        ≤ 3 * ((c1' + c2') * ((encIn x).length + 1) ^ max d1' d2') +
            4 * ((encIn x).length + 1) ^ max d1' d2' := by
          omega
      _ = (3 * (c1' + c2') + 4) * ((encIn x).length + 1) ^ max d1' d2' := by ring
  have hiter := ComputableInPolyTime.iterateWith
    (step := fun (par : ℤ × ℤ × ℤ) (st : ℤ × ℤ) => bsearchStep inc par.1 par.2.1 par.2.2 st)
    hpar hcount hinit (poly_bsearchStep inc) hB (by
      intro x i _
      set st := (bsearchStep inc (c2 x) (c1 x) (c0 x))^[i] (lo x, hi x) with hst_def
      have hst_abs : st.1.natAbs ≤ max (lo x).natAbs (hi x).natAbs ∧
          st.2.natAbs ≤ max (lo x).natAbs (hi x).natAbs := by
        by_cases hle : lo x ≤ hi x
        · have hb := bsearchStep_iter_bounds inc (c2 x) (c1 x) (c0 x) (lo x) (hi x) hle i
          rw [← hst_def] at hb
          constructor <;> omega
        · have hfix : ∀ k : ℕ, (bsearchStep inc (c2 x) (c1 x) (c0 x))^[k] (lo x, hi x) =
              (lo x, hi x) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
              rw [Function.iterate_succ_apply', ih]
              unfold bsearchStep
              have : ¬ (lo x < hi x) := by omega
              simp [this]
          rw [hst_def, hfix i]
          exact ⟨le_max_left _ _, le_max_right _ _⟩
      have h1 : (encIntBin st.1).length ≤ (max (lo x).natAbs (hi x).natAbs).size + 1 := by
        rw [length_encIntBin]
        exact Nat.add_le_add_right (Nat.size_le_size hst_abs.1) 1
      have h2 : (encIntBin st.2).length ≤ (max (lo x).natAbs (hi x).natAbs).size + 1 := by
        rw [length_encIntBin]
        exact Nat.add_le_add_right (Nat.size_le_size hst_abs.2) 1
      rw [length_encPair]
      omega)
  exact (ComputableInPolyTime.fst encIntBin encIntBin).comp hiter

/-- `cubicRatRoots` is computable in deterministic polynomial time. -/
theorem cubicRatRoots_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ × ℚ => cubicRatRoots p.1 p.2.1 p.2.2)
      (encPair encRat (encPair encRat encRat)) (encList encRat) := by
  let encIn := encPair encRat (encPair encRat encRat)
  have hb : ComputableInPolyTime (fun p : ℚ × ℚ × ℚ => p.1) encIn encRat :=
    ComputableInPolyTime.fst encRat _
  have hc : ComputableInPolyTime (fun p : ℚ × ℚ × ℚ => p.2.1) encIn encRat :=
    (ComputableInPolyTime.fst encRat encRat).comp (ComputableInPolyTime.snd encRat _)
  have hd : ComputableInPolyTime (fun p : ℚ × ℚ × ℚ => p.2.2) encIn encRat :=
    (ComputableInPolyTime.snd encRat encRat).comp (ComputableInPolyTime.snd encRat _)
  have hbn := ComputableInPolyTime.rat_num.comp hb
  have hbd := ComputableInPolyTime.rat_den.comp hb
  have hcn := ComputableInPolyTime.rat_num.comp hc
  have hcd := ComputableInPolyTime.rat_den.comp hc
  have hdn := ComputableInPolyTime.rat_num.comp hd
  have hdd := ComputableInPolyTime.rat_den.comp hd
  have hD := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hbd hcd) hdd
  have hDZ := ComputableInPolyTime.intBin_natCast.comp hD
  have hc2 := ComputableInPolyTime.intBin_mul' hbn
    (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_mul' hcd hdd))
  have hc1 := ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_mul' hcn
      (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_mul' hbd hdd)))
    hDZ
  have hc0 := ComputableInPolyTime.intBin_mul'
    (ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' hdn
        (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.binary_mul' hbd hcd)))
      hDZ)
    hDZ
  have hM : ComputableInPolyTime
      (fun p : ℚ × ℚ × ℚ =>
        let t := clearCubicDenoms p.1 p.2.1 p.2.2
        cubicCauchyBound t.2.1 t.2.2.1 t.2.2.2)
      encIn encIntBin :=
    ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const (1 : ℕ))
            (ComputableInPolyTime.intBin_natAbs.comp hc2))
          (ComputableInPolyTime.intBin_natAbs.comp hc1))
        (ComputableInPolyTime.intBin_natAbs.comp hc0))
  have hnegM := ComputableInPolyTime.intBin_neg.comp hM
  have hΔ : ComputableInPolyTime
      (fun p : ℚ × ℚ × ℚ =>
        let t := clearCubicDenoms p.1 p.2.1 p.2.2
        4 * t.2.1 ^ 2 - 12 * t.2.2.1 - 3)
      encIn encIntBin := by
    have hres := ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_sub'
        (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (4 : ℤ))
          (ComputableInPolyTime.intBin_mul' hc2 hc2))
        (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (12 : ℤ)) hc1))
      (ComputableInPolyTime.const (3 : ℤ))
    exact poly_congr hres fun p => by dsimp only [clearCubicDenoms, Function.comp_def]; ring
  have hs := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.binary_sqrt' (ComputableInPolyTime.intBin_toNat.comp hΔ))
  have hneg2c2 := ComputableInPolyTime.intBin_neg.comp
    (ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) hc2)
      (ComputableInPolyTime.const (3 : ℤ)))
  have ha := ComputableInPolyTime.intBin_sub' hneg2c2 hs
  have hbb := ComputableInPolyTime.intBin_add' hneg2c2 hs
  have hk1 := ComputableInPolyTime.rat_floor'
    (ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_intCast.comp
        (ComputableInPolyTime.intBin_sub' ha (ComputableInPolyTime.const (1 : ℤ))))
      (ComputableInPolyTime.const (6 : ℚ)))
  have hk2 := ComputableInPolyTime.rat_floor'
    (ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_intCast.comp hbb)
      (ComputableInPolyTime.const (6 : ℚ)))
  have hmin : ∀ {f g : ℚ × ℚ × ℚ → ℤ},
      ComputableInPolyTime f encIn encIntBin → ComputableInPolyTime g encIn encIntBin →
      ComputableInPolyTime (fun p => min (f p) (g p)) encIn encIntBin := by
    intro f g hf hg
    exact poly_congr ((ComputableInPolyTime.intBin_le' hf hg).ite' hf hg) fun p => by
      by_cases h : f p ≤ g p <;> simp [h, le_of_not_ge]
  have hmax : ∀ {f g : ℚ × ℚ × ℚ → ℤ},
      ComputableInPolyTime f encIn encIntBin → ComputableInPolyTime g encIn encIntBin →
      ComputableInPolyTime (fun p => max (f p) (g p)) encIn encIntBin := by
    intro f g hf hg
    exact poly_congr ((ComputableInPolyTime.intBin_le' hf hg).ite' hg hf) fun p => by
      by_cases h : f p ≤ g p <;> simp [h, le_of_not_ge]
  have h0 := poly_bsearchCubic true hc2 hc1 hc0 hnegM hM
  have h1 := poly_bsearchCubic true hc2 hc1 hc0 hnegM
    (hmin hM (ComputableInPolyTime.intBin_add' hk1 (ComputableInPolyTime.const (1 : ℤ))))
  have h2 := poly_bsearchCubic false hc2 hc1 hc0
    (hmax hnegM (ComputableInPolyTime.intBin_add' hk1 (ComputableInPolyTime.const (2 : ℤ))))
    (hmin hM hk2)
  have h3 := poly_bsearchCubic true hc2 hc1 hc0
    (hmax hnegM (ComputableInPolyTime.intBin_add' hk2 (ComputableInPolyTime.const (1 : ℤ))))
    hM
  have hlist1 := (ComputableInPolyTime.cons encIntBin).comp
    (h0.prod (ComputableInPolyTime.const ([] : List ℤ)))
  have hlist3 := (ComputableInPolyTime.cons encIntBin).comp
    (h1.prod ((ComputableInPolyTime.cons encIntBin).comp
      (h2.prod ((ComputableInPolyTime.cons encIntBin).comp
        (h3.prod (ComputableInPolyTime.const ([] : List ℤ)))))))
  have hcands : ComputableInPolyTime
      (fun p : ℚ × ℚ × ℚ =>
        let t := clearCubicDenoms p.1 p.2.1 p.2.2
        intCubicCandidates t.2.1 t.2.2.1 t.2.2.2)
      encIn (encList encIntBin) := by
    have hlt0 := ComputableInPolyTime.intBin_lt' hΔ (ComputableInPolyTime.const (0 : ℤ))
    exact poly_congr (hlt0.ite' hlist1 hlist3) fun p => by
      dsimp only [intCubicCandidates, clearCubicDenoms, Function.comp_def]
      simp [Int.cast_sub]
  have hpar3 := hc2.prod (hc1.prod hc0)
  have htest : ComputableInPolyTime
      (fun q : (ℤ × ℤ × ℤ) × ℤ => decide (intCubic q.1.1 q.1.2.1 q.1.2.2 q.2 = 0))
      (encPair (encPair encIntBin (encPair encIntBin encIntBin)) encIntBin) encBool := by
    let encQ := encPair (encPair encIntBin (encPair encIntBin encIntBin)) encIntBin
    have hq1 : ComputableInPolyTime (fun q : (ℤ × ℤ × ℤ) × ℤ => q.1) encQ _ :=
      ComputableInPolyTime.fst _ _
    have hq2 : ComputableInPolyTime (fun q : (ℤ × ℤ × ℤ) × ℤ => q.2) encQ encIntBin :=
      ComputableInPolyTime.snd _ _
    have q2 := (ComputableInPolyTime.fst encIntBin _).comp hq1
    have q1 := (ComputableInPolyTime.fst encIntBin encIntBin).comp
      ((ComputableInPolyTime.snd encIntBin _).comp hq1)
    have q0 := (ComputableInPolyTime.snd encIntBin encIntBin).comp
      ((ComputableInPolyTime.snd encIntBin _).comp hq1)
    exact ComputableInPolyTime.intBin_isZero.comp (poly_intCubic q2 q1 q0 hq2)
  have hfilt := ComputableInPolyTime.filterWith htest hpar3 hcands
  have hmap := ComputableInPolyTime.mapWith
    (ComputableInPolyTime.rat_divInt'
      (ComputableInPolyTime.snd encIntBin encIntBin)
      (ComputableInPolyTime.fst encIntBin encIntBin))
    hDZ hfilt
  exact poly_congr hmap fun p => by
    unfold cubicRatRoots
    rfl

end CslibFrontier.Computability.PolyTime.RatRoots
