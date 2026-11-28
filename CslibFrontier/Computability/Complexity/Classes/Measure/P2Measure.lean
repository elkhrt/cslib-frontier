module

public import CslibFrontier.Computability.Complexity.Classes.FewP
public import CslibFrontier.Computability.Complexity.Classes.Measure.Basic
public import CslibFrontier.Computability.Complexity.Classes.Measure.Conservation
public import CslibFrontier.Computability.Complexity.Classes.UP
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasipolynomial `p₂`-Measure and Measure Conservation in `EXP`

This module formalizes quasipolynomial-time (`p₂`) resource-bounded martingales, `p₂`-measure zero,
measure zero and measure one in `EXP`, nonmeasurability in `EXP`, the Measure Conservation Theorem
showing that `EXP` does not have `p₂`-measure zero, and the characterization `X = EXP` iff
`X` has measure one in `EXP` for subclasses of `EXP` closed under finite union and symmetric
difference with finite sets.

## Main definitions

* `CslibFrontier.Computability.Complexity.Classes.Measure.quasiPolyBound`:
  quasipolynomial bound `2 ^ (⌊log₂ (m + 1)⌋ + 1) ^ k`.
* `CslibFrontier.Computability.Complexity.Classes.Measure.IsP2Martingale`,
  `CslibFrontier.Computability.Complexity.Classes.Measure.HasP2MeasureZero`,
  `CslibFrontier.Computability.Complexity.Classes.Measure.HasMeasureZeroInEXP`,
  `CslibFrontier.Computability.Complexity.Classes.Measure.HasMeasureOneInEXP`,
  `CslibFrontier.Computability.Complexity.Classes.Measure.IsNotMeasurableInEXP`:
  quasipolynomial resource-bounded measure predicates in `EXP`.

## Main results

* `CslibFrontier.Computability.Complexity.Classes.Measure.HasPMeasureZero.hasP2MeasureZero`,
  `CslibFrontier.Computability.Complexity.Classes.Measure.HasPMeasureZero.hasMeasureZeroInEXP`:
  `p`-measure zero implies `p₂`-measure zero and measure zero in `EXP`.
* `CslibFrontier.Computability.Complexity.Classes.Measure.not_hasP2MeasureZero_EXP`,
  `CslibFrontier.Computability.Complexity.Classes.Measure.not_hasMeasureZeroInEXP_EXP`:
  Measure Conservation Theorem for `EXP`.
* `CslibFrontier.Computability.Complexity.Classes.Measure.eq_EXP_iff_hasMeasureOneInEXP_of_closed`:
  measure-one characterization of `EXP` for classes closed under finite union and finite
  symmetric differences.
-/

public section

namespace CslibFrontier.Computability.Complexity.Classes.Measure

open Cslib.Complexity Cslib.Complexity.Measure
open Turing.MultiTapeTM

/-- Quasipolynomial growth bound `2 ^ (⌊log₂ (m + 1)⌋ + 1) ^ k`. -/
def quasiPolyBound (k m : ℕ) : ℕ := 2 ^ (Nat.log 2 (m + 1) + 1) ^ k

theorem quasiPolyBound_eq (k m : ℕ) : quasiPolyBound k m = 2 ^ (Nat.log 2 (m + 1) + 1) ^ k := by
  rfl

/-! ### `p₂`-martingales and measure in `EXP` -/

/-- A `p₂`-martingale:
a martingale `d : List Bool → ℝ` with an approximation `dhat (r, w) / 2 ^ r` within `2 ^ (-r)`
computable in quasipolynomial time `O(2 ^ (log₂ (|(r, w)| + 1) + 1) ^ k)`.
-/
structure IsP2Martingale (d : List Bool → ℝ) : Prop where
  /-- `d` is a fair martingale on binary prefixes. -/
  isMartingale : IsMartingale d
  /-- Quasipolynomial-time dyadic rational approximation. -/
  exists_approx : ∃ (dhat : ℕ × List Bool → ℕ) (k : ℕ) (S : ℕ × List Bool → ℕ),
    ComputableInO dhat (encPair encUnary encBits) encNat
      (fun p => quasiPolyBound k (encPair encUnary encBits p).length) S ∧
      ∀ r w, |(dhat (r, w) : ℝ) / 2 ^ r - d w| ≤ 1 / 2 ^ r

/-- A class `X` of languages has `p₂`-measure zero (`μ_{p₂}(X) = 0`). -/
def HasP2MeasureZero (X : Set (Set (List Bool))) : Prop :=
  ∃ d, IsP2Martingale d ∧ X ⊆ successSet d

theorem hasP2MeasureZero_iff {X : Set (Set (List Bool))} :
    HasP2MeasureZero X ↔ ∃ d, IsP2Martingale d ∧ X ⊆ successSet d := by rfl

/-- A class `X` has measure zero in `EXP`:
`μ_{p₂}(X ∩ EXP) = 0`.
-/
def HasMeasureZeroInEXP (X : Set (Set (List Bool))) : Prop :=
  HasP2MeasureZero (X ∩ EXP encBits)

theorem hasMeasureZeroInEXP_iff {X : Set (Set (List Bool))} :
    HasMeasureZeroInEXP X ↔ HasP2MeasureZero (X ∩ EXP encBits) := by rfl

/-- A class `X` has measure one in `EXP`:
`μ(Xᶜ | EXP) = 0`.
-/
def HasMeasureOneInEXP (X : Set (Set (List Bool))) : Prop :=
  HasMeasureZeroInEXP Xᶜ

theorem hasMeasureOneInEXP_iff {X : Set (Set (List Bool))} :
    HasMeasureOneInEXP X ↔ HasMeasureZeroInEXP Xᶜ := by rfl

/-- A class `X` is not measurable in `EXP`:
neither `μ(X | EXP) = 0` nor `μ(X | EXP) = 1`.
-/
def IsNotMeasurableInEXP (X : Set (Set (List Bool))) : Prop :=
  ¬ HasMeasureZeroInEXP X ∧ ¬ HasMeasureOneInEXP X

theorem isNotMeasurableInEXP_iff {X : Set (Set (List Bool))} :
    IsNotMeasurableInEXP X ↔ ¬ HasMeasureZeroInEXP X ∧ ¬ HasMeasureOneInEXP X := by rfl

/-! ### Quasipolynomial arithmetic bounds -/

theorem one_le_quasiPolyBound (k m : ℕ) : 1 ≤ quasiPolyBound k m := by
  rw [quasiPolyBound_eq]
  exact Nat.one_le_two_pow

theorem quasiPolyBound_mono_left {k₁ k₂ m : ℕ} (hk : k₁ ≤ k₂) :
    quasiPolyBound k₁ m ≤ quasiPolyBound k₂ m := by
  rw [quasiPolyBound_eq, quasiPolyBound_eq]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (Nat.succ_pos _) hk)

theorem quasiPolyBound_mono_right {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    quasiPolyBound k m₁ ≤ quasiPolyBound k m₂ := by
  rw [quasiPolyBound_eq, quasiPolyBound_eq]
  exact Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right (Nat.succ_le_succ hm))) k)

/-- Polynomial-to-quasipolynomial bound holding for all `d, m : ℕ`:
`(m + 1) ^ d ≤ quasiPolyBound (d + 1) m`. -/
theorem pow_succ_le_quasiPolyBound (d m : ℕ) :
    (m + 1) ^ d ≤ quasiPolyBound (d + 1) m := by
  rw [quasiPolyBound_eq]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hlog1 : 1 ≤ Nat.log 2 (m + 1) := Nat.le_log_of_pow_le one_lt_two (by omega)
    have hlog : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have h1 : (m + 1) ^ d ≤ (2 ^ (Nat.log 2 (m + 1) + 1)) ^ d := Nat.pow_le_pow_left hlog.le d
    rw [← pow_mul] at h1
    refine h1.trans (Nat.pow_le_pow_right two_pos ?_)
    set L := Nat.log 2 (m + 1) + 1
    have hL2 : 2 ≤ L := by omega
    calc L * d ≤ L * 2 ^ d := Nat.mul_le_mul_left L Nat.lt_two_pow_self.le
      _ ≤ L * L ^ d := Nat.mul_le_mul_left L (Nat.pow_le_pow_left hL2 d)
      _ = L ^ (d + 1) := by rw [pow_succ']

/-- Clean polynomial-shift absorption for `quasiPolyBound`: for any `k e c : ℕ`, there exist `C K`
such that `(m + 1) ^ e * quasiPolyBound k (m + c) ≤ C * quasiPolyBound K m` for all `m`. -/
theorem exists_mul_quasiPolyBound_shift_le (k e c : ℕ) :
    ∃ (C K : ℕ), ∀ m : ℕ,
      (m + 1) ^ e * quasiPolyBound k (m + c) ≤ C * quasiPolyBound K m := by
  set K := max k e + 3
  set B := max (c + 2) (2 ^ K + 1)
  set C := 2 ^ (B * e + (B + c + 1) ^ k)
  refine ⟨C, K, fun m => ?_⟩
  rw [quasiPolyBound_eq, quasiPolyBound_eq]
  set L := Nat.log 2 (m + 1) + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hlog_add : Nat.log 2 (m + c + 1) + 1 ≤ L + (c + 1) := by
    have h1 : m + c + 1 < 2 ^ (L + (c + 1)) := by
      have hm : m + 1 < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two (m + 1)
      have hc : c + 1 ≤ 2 ^ (c + 1) := Nat.lt_two_pow_self.le
      have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (c + 1) := Nat.one_le_two_pow
      rw [pow_add]
      have hmul : (m + 1) + (c + 1) ≤ 2 ^ L * 2 ^ (c + 1) := by nlinarith
      omega
    have hlt := (Nat.log_lt_iff_lt_pow one_lt_two (by omega : m + c + 1 ≠ 0)).mpr h1
    omega
  have hpoly : (m + 1) ^ e ≤ 2 ^ (L * e) := by
    have hm : m + 1 < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two (m + 1)
    rw [pow_mul]
    exact Nat.pow_le_pow_left hm.le e
  have hexp : L * e + (L + (c + 1)) ^ k ≤ (B * e + (B + c + 1) ^ k) + L ^ K := by
    by_cases hLB : L ≤ B
    · have h1 : L * e ≤ B * e := Nat.mul_le_mul_right e hLB
      have h2 : (L + (c + 1)) ^ k ≤ (B + c + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      omega
    · have hBL : B < L := Nat.lt_of_not_le hLB
      have hL2 : L + (c + 1) ≤ 2 * L := by omega
      have h1 : (L + (c + 1)) ^ k ≤ (2 * L) ^ k := Nat.pow_le_pow_left hL2 k
      have h2 : (2 * L) ^ k = 2 ^ k * L ^ k := mul_pow 2 L k
      have h3 : 2 ^ k * L ^ k ≤ 2 ^ (K - 2) * L ^ (K - 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
          (Nat.pow_le_pow_right hL (by omega))
      have h4 : L * e ≤ 2 ^ (K - 2) * L ^ (K - 2) := by
        have he : e ≤ 2 ^ (K - 2) := Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_right two_pos (by omega))
        have hLpow : L ≤ L ^ (K - 2) := Nat.le_self_pow (by omega) L
        calc L * e ≤ L ^ (K - 2) * 2 ^ (K - 2) := Nat.mul_le_mul hLpow he
          _ = 2 ^ (K - 2) * L ^ (K - 2) := mul_comm _ _
      have hsum : L * e + (L + (c + 1)) ^ k ≤ 2 ^ (K - 1) * L ^ (K - 2) := by
        have h2pow : 2 ^ (K - 1) = 2 ^ (K - 2) + 2 ^ (K - 2) := by
          rw [show K - 1 = (K - 2) + 1 by omega, pow_succ]; ring
        have h13 : (L + (c + 1)) ^ k ≤ 2 ^ (K - 2) * L ^ (K - 2) := by
          calc (L + (c + 1)) ^ k ≤ (2 * L) ^ k := h1
            _ = 2 ^ k * L ^ k := h2
            _ ≤ 2 ^ (K - 2) * L ^ (K - 2) := h3
        conv_rhs => rw [h2pow, add_mul]
        exact Nat.add_le_add h4 h13
      have h2K_le : 2 ^ (K - 1) ≤ L ^ 2 := by
        have h2K : 2 ^ (K - 1) ≤ 2 ^ K := Nat.pow_le_pow_right two_pos (by omega)
        have hLsq : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
        omega
      have hfin : 2 ^ (K - 1) * L ^ (K - 2) ≤ L ^ K := by
        calc 2 ^ (K - 1) * L ^ (K - 2) ≤ L ^ 2 * L ^ (K - 2) := Nat.mul_le_mul_right _ h2K_le
          _ = L ^ (2 + (K - 2)) := (pow_add L 2 (K - 2)).symm
          _ = L ^ K := by rw [show 2 + (K - 2) = K by omega]
      exact (hsum.trans hfin).trans (Nat.le_add_left _ _)
  calc (m + 1) ^ e * 2 ^ (Nat.log 2 (m + c + 1) + 1) ^ k
      ≤ 2 ^ (L * e) * 2 ^ ((L + (c + 1)) ^ k) :=
        Nat.mul_le_mul hpoly
          (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left hlog_add k))
    _ = 2 ^ (L * e + (L + (c + 1)) ^ k) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((B * e + (B + c + 1) ^ k) + L ^ K) := Nat.pow_le_pow_right two_pos hexp
    _ = C * 2 ^ L ^ K := by rw [pow_add]

/-- Raising a quasipolynomial bound to a constant power stays quasipolynomial up to a constant. -/
theorem quasiPolyBound_pow_le (k e : ℕ) :
    ∃ (C K : ℕ), ∀ m : ℕ, (quasiPolyBound k m) ^ e ≤ C * quasiPolyBound K m := by
  refine ⟨2 ^ e, k + e + 1, fun m => ?_⟩
  rw [quasiPolyBound_eq, quasiPolyBound_eq, ← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  set L := Nat.log 2 (m + 1) + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  by_cases hL1 : L = 1
  · simp [hL1]
  · have hL2 : 2 ≤ L := by omega
    calc L ^ k * e ≤ L ^ k * 2 ^ e := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ ≤ L ^ k * L ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL2 e)
      _ = L ^ (k + e) := (pow_add L k e).symm
      _ ≤ L ^ (k + e + 1) := Nat.pow_le_pow_right hL (by omega)
      _ ≤ e + L ^ (k + e + 1) := Nat.le_add_left _ _

/-- Quasipolynomial absorption of affine input scaling `a * m + c`. -/
theorem quasiPolyBound_mul_add_le (k a c : ℕ) :
    ∃ (C K : ℕ), ∀ m : ℕ, quasiPolyBound k (a * m + c) ≤ C * quasiPolyBound K m := by
  set B := max 2 (a + c + 2)
  have hlog : ∀ m, Nat.log 2 (a * m + c + 1) + 1 ≤ (Nat.log 2 (m + 1) + 1) + B := by
    intro m
    set L := Nat.log 2 (m + 1) + 1
    have hm : m + 1 < 2 ^ L := Nat.lt_pow_succ_log_self one_lt_two (m + 1)
    have hB : a + c + 1 ≤ 2 ^ B := by
      have : a + c + 1 ≤ B := by omega
      exact this.trans Nat.lt_two_pow_self.le
    have h1 : a * m + c + 1 < 2 ^ (L + B) := by
      rw [pow_add]
      have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      nlinarith
    have hlt := (Nat.log_lt_iff_lt_pow one_lt_two (by omega : a * m + c + 1 ≠ 0)).mpr h1
    omega
  set K := k + 2
  set M := max B (2 ^ K + 1)
  set C := 2 ^ ((M + B) ^ k)
  refine ⟨C, K, fun m => ?_⟩
  rw [quasiPolyBound_eq, quasiPolyBound_eq]
  set L := Nat.log 2 (m + 1) + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hexp : (Nat.log 2 (a * m + c + 1) + 1) ^ k ≤ (M + B) ^ k + L ^ K := by
    calc (Nat.log 2 (a * m + c + 1) + 1) ^ k ≤ (L + B) ^ k := Nat.pow_le_pow_left (hlog m) k
      _ ≤ (M + B) ^ k + L ^ K := by
        by_cases hLM : L ≤ M
        · exact (Nat.pow_le_pow_left (by omega) k).trans (Nat.le_add_right _ _)
        · have hML : M < L := Nat.lt_of_not_le hLM
          have hLB : L + B ≤ 2 * L := by omega
          have h1 : (L + B) ^ k ≤ 2 ^ k * L ^ k := by
            rw [← mul_pow]; exact Nat.pow_le_pow_left hLB k
          have h2 : 2 ^ k ≤ L ^ 2 := by
            have : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right two_pos (by omega)
            have : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
            omega
          have h3 : 2 ^ k * L ^ k ≤ L ^ K := by
            calc 2 ^ k * L ^ k ≤ L ^ 2 * L ^ k := Nat.mul_le_mul_right _ h2
              _ = L ^ (2 + k) := (pow_add L 2 k).symm
              _ = L ^ K := by rw [add_comm]
          exact (h1.trans h3).trans (Nat.le_add_left _ _)
  calc 2 ^ (Nat.log 2 (a * m + c + 1) + 1) ^ k
      ≤ 2 ^ ((M + B) ^ k + L ^ K) := Nat.pow_le_pow_right two_pos hexp
    _ = C * 2 ^ L ^ K := by rw [pow_add]

/-! ### Closure properties of `p₂`-measure -/

/-- Every `p`-martingale is a `p₂`-martingale. -/
theorem isP2Martingale_of_isPMartingale {d : List Bool → ℝ} (hd : IsPMartingale d) :
    IsP2Martingale d where
  isMartingale := hd.isMartingale
  exists_approx := by
    obtain ⟨dhat, hc, happ⟩ := hd.exists_approx
    obtain ⟨deg, _, hdeg⟩ := hc.exists_degree
    refine ⟨dhat, deg + 1, _, hdeg.inO.mono_le (fun p => pow_succ_le_quasiPolyBound deg _)
      (fun _ => le_rfl), happ⟩

/-- `p`-measure zero implies `p₂`-measure zero. -/
theorem HasPMeasureZero.hasP2MeasureZero {X : Set (Set (List Bool))} (h : HasPMeasureZero X) :
    HasP2MeasureZero X := by
  obtain ⟨d, hd, hX⟩ := hasPMeasureZero_iff.mp h
  exact ⟨d, isP2Martingale_of_isPMartingale hd, hX⟩

/-- `p`-measure zero implies measure zero in `EXP`. -/
theorem HasPMeasureZero.hasMeasureZeroInEXP {X : Set (Set (List Bool))} (h : HasPMeasureZero X) :
    HasMeasureZeroInEXP X := by
  obtain ⟨d, hd, hX⟩ := hasPMeasureZero_iff.mp h
  exact ⟨d, isP2Martingale_of_isPMartingale hd, Set.inter_subset_left.trans hX⟩

theorem HasP2MeasureZero.mono {X Y : Set (Set (List Bool))} (hY : HasP2MeasureZero Y)
    (h : X ⊆ Y) : HasP2MeasureZero X := by
  obtain ⟨d, hd, hY⟩ := hasP2MeasureZero_iff.mp hY
  exact ⟨d, hd, h.trans hY⟩

theorem HasMeasureZeroInEXP.mono {X Y : Set (Set (List Bool))} (hY : HasMeasureZeroInEXP Y)
    (h : X ⊆ Y) : HasMeasureZeroInEXP X :=
  HasP2MeasureZero.mono hY (Set.inter_subset_inter_left _ h)

/-- Rounding the sum of two `2 ^ (-(r + 2))` approximations to precision `r` stays within
`2 ^ (-r)`. -/
private theorem abs_shiftRight_add_sub_le' {r a b : ℕ} {x y : ℝ}
    (ha : |(a : ℝ) / 2 ^ (r + 2) - x| ≤ 1 / 2 ^ (r + 2))
    (hb : |(b : ℝ) / 2 ^ (r + 2) - y| ≤ 1 / 2 ^ (r + 2)) :
    |(((a + b + 2) >>> 2 : ℕ) : ℝ) / 2 ^ r - (x + y)| ≤ 1 / 2 ^ r := by
  set q := (a + b + 2) >>> 2
  have hq : (a + b + 2) / 4 = q := by simp [q, Nat.shiftRight_eq_div_pow]
  have hq₁ : (4 * q : ℝ) ≤ a + b + 2 := by exact_mod_cast (by omega : 4 * q ≤ a + b + 2)
  have hq₂ : (a + b + 2 : ℝ) < 4 * q + 4 := by exact_mod_cast (by omega : a + b + 2 < 4 * q + 4)
  have hP : (0 : ℝ) < 2 ^ r := by positivity
  have h4 : (2 : ℝ) ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
  have hP4 : (0 : ℝ) < 4 * 2 ^ r := by positivity
  rw [h4, div_sub' hP4.ne', abs_div, abs_of_pos hP4, div_le_div_iff_of_pos_right hP4,
    abs_le] at ha hb
  rw [div_sub' hP.ne', abs_div, abs_of_pos hP, div_le_div_iff_of_pos_right hP, abs_le]
  constructor <;> nlinarith

/-- Sum of two `p₂`-martingales is a `p₂`-martingale. -/
theorem IsP2Martingale.add {d₁ d₂ : List Bool → ℝ} (hd₁ : IsP2Martingale d₁)
    (hd₂ : IsP2Martingale d₂) : IsP2Martingale (d₁ + d₂) where
  isMartingale := hd₁.isMartingale.add hd₂.isMartingale
  exists_approx := by
    obtain ⟨f₁, k₁, S₁, hf₁, happ₁⟩ := hd₁.exists_approx
    obtain ⟨f₂, k₂, S₂, hf₂, happ₂⟩ := hd₂.exists_approx
    set k := max k₁ k₂
    let shift : ℕ × List Bool → ℕ × List Bool := fun p => (p.1 + 2, p.2)
    have hshift_pt : ComputableInPolyTime shift (encPair encUnary encBits)
        (encPair encUnary encBits) := by
      unfold shift; fun_prop
    obtain ⟨dsh, _, hshift_deg⟩ := hshift_pt.exists_degree
    let comb : ℕ × ℕ → ℕ := fun q => (q.1 + q.2 + 2) >>> 2
    have hcomb_pt : ComputableInPolyTime comb (encPair encNat encNat) encNat := by
      unfold comb; fun_prop
    obtain ⟨dcomb, _, hcomb_deg⟩ := hcomb_pt.exists_degree
    have hf₁m : ComputableInO f₁ (encPair encUnary encBits) encNat
        (fun p => quasiPolyBound k (encPair encUnary encBits p).length) S₁ :=
      hf₁.mono_le (fun p => quasiPolyBound_mono_left (le_max_left k₁ k₂)) (fun _ => le_rfl)
    have hf₂m : ComputableInO f₂ (encPair encUnary encBits) encNat
        (fun p => quasiPolyBound k (encPair encUnary encBits p).length) S₂ :=
      hf₂.mono_le (fun p => quasiPolyBound_mono_left (le_max_right k₁ k₂)) (fun _ => le_rfl)
    obtain ⟨c₁, hc₁⟩ := hf₁m.length_le_time
    obtain ⟨c₂, hc₂⟩ := hf₂m.length_le_time
    have hlen_sh (p : ℕ × List Bool) :
        (encPair encUnary encBits (shift p)).length = (encPair encUnary encBits p).length + 4 := by
      simp [shift, encUnary_apply, encBits_apply]
      omega
    have htot := hcomb_deg.inO.comp ((hf₁m.comp hshift_deg.inO).prod (hf₂m.comp hshift_deg.inO))
    obtain ⟨Csh, Ksh, hCsh⟩ := exists_mul_quasiPolyBound_shift_le k dsh 4
    obtain ⟨Cpow, Kpow, hCpow⟩ := quasiPolyBound_pow_le Ksh dcomb
    set K := max Ksh Kpow
    let M' := 2 * (2 * c₁ + c₂ + 2) * (Csh + 1)
    have htime' : ∀ p : ℕ × List Bool,
        (((encPair encUnary encBits p).length + 1) ^ dsh +
          quasiPolyBound k (encPair encUnary encBits (shift p)).length +
          (((encPair encUnary encBits p).length + 1) ^ dsh +
            quasiPolyBound k (encPair encUnary encBits (shift p)).length) +
          ((encPair encNat encNat (f₁ (shift p), f₂ (shift p))).length + 1) ^ dcomb) ≤
        (4 * Csh + M' ^ dcomb * Cpow) *
          quasiPolyBound K (encPair encUnary encBits p).length := by
      intro p
      set m := (encPair encUnary encBits p).length
      have hqp_pos : 1 ≤ quasiPolyBound k (m + 4) := one_le_quasiPolyBound _ _
      have hqpKsh_pos : 1 ≤ quasiPolyBound Ksh m := one_le_quasiPolyBound _ _
      have hqpKsh_le : quasiPolyBound Ksh m ≤ quasiPolyBound K m :=
        quasiPolyBound_mono_left (le_max_left _ _)
      have hqpKpow_le : quasiPolyBound Kpow m ≤ quasiPolyBound K m :=
        quasiPolyBound_mono_left (le_max_right _ _)
      have h1 : (m + 1) ^ dsh ≤ Csh * quasiPolyBound Ksh m :=
        (Nat.le_mul_of_pos_right _ hqp_pos).trans (hCsh m)
      have h2 : quasiPolyBound k (m + 4) ≤ Csh * quasiPolyBound Ksh m :=
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.succ_pos m))).trans (hCsh m)
      have hpair_len : (encPair encNat encNat (f₁ (shift p), f₂ (shift p))).length + 1 ≤
          M' * quasiPolyBound Ksh m := by
        have h1l : (encNat (f₁ (shift p))).length ≤ c₁ * (quasiPolyBound k (m + 4) + 1) := by
          simpa only [hlen_sh p] using hc₁ (shift p)
        have h2l : (encNat (f₂ (shift p))).length ≤ c₂ * (quasiPolyBound k (m + 4) + 1) := by
          simpa only [hlen_sh p] using hc₂ (shift p)
        have hqp1 : quasiPolyBound k (m + 4) + 1 ≤ 2 * (Csh + 1) * quasiPolyBound Ksh m := by
          nlinarith
        rw [length_encPair]
        have hle : 2 * (encNat (f₁ (shift p))).length + 1 +
            (encNat (f₂ (shift p))).length + 1 ≤
            (2 * c₁ + c₂ + 2) * (quasiPolyBound k (m + 4) + 1) := by
          nlinarith
        calc 2 * (encNat (f₁ (shift p))).length + 1 + (encNat (f₂ (shift p))).length + 1
            ≤ (2 * c₁ + c₂ + 2) * (quasiPolyBound k (m + 4) + 1) := hle
          _ ≤ (2 * c₁ + c₂ + 2) * (2 * (Csh + 1) * quasiPolyBound Ksh m) :=
              Nat.mul_le_mul_left _ hqp1
          _ = M' * quasiPolyBound Ksh m := by dsimp only [M']; ring
      have hpow : ((encPair encNat encNat (f₁ (shift p), f₂ (shift p))).length + 1) ^ dcomb ≤
          M' ^ dcomb * Cpow * quasiPolyBound K m := by
        calc ((encPair encNat encNat (f₁ (shift p), f₂ (shift p))).length + 1) ^ dcomb
            ≤ (M' * quasiPolyBound Ksh m) ^ dcomb := Nat.pow_le_pow_left hpair_len dcomb
          _ = M' ^ dcomb * (quasiPolyBound Ksh m) ^ dcomb := mul_pow _ _ _
          _ ≤ M' ^ dcomb * (Cpow * quasiPolyBound Kpow m) := Nat.mul_le_mul_left _ (hCpow m)
          _ = M' ^ dcomb * Cpow * quasiPolyBound Kpow m := (mul_assoc _ _ _).symm
          _ ≤ M' ^ dcomb * Cpow * quasiPolyBound K m := Nat.mul_le_mul_left _ hqpKpow_le
      rw [hlen_sh p]
      have h4le : (m + 1) ^ dsh + quasiPolyBound k (m + 4) +
          ((m + 1) ^ dsh + quasiPolyBound k (m + 4)) ≤
          4 * Csh * quasiPolyBound K m := by
        calc (m + 1) ^ dsh + quasiPolyBound k (m + 4) +
              ((m + 1) ^ dsh + quasiPolyBound k (m + 4))
            ≤ 4 * (Csh * quasiPolyBound Ksh m) := by omega
          _ = 4 * Csh * quasiPolyBound Ksh m := (mul_assoc _ _ _).symm
          _ ≤ 4 * Csh * quasiPolyBound K m := Nat.mul_le_mul_left _ hqpKsh_le
      calc (m + 1) ^ dsh + quasiPolyBound k (m + 4) +
            ((m + 1) ^ dsh + quasiPolyBound k (m + 4)) +
            ((encPair encNat encNat (f₁ (shift p), f₂ (shift p))).length + 1) ^ dcomb
          ≤ 4 * Csh * quasiPolyBound K m + M' ^ dcomb * Cpow * quasiPolyBound K m :=
            Nat.add_le_add h4le hpow
        _ = (4 * Csh + M' ^ dcomb * Cpow) * quasiPolyBound K m := (add_mul _ _ _).symm
    let S_tot : ℕ × List Bool → ℕ := fun p =>
      ((encPair encUnary encBits p).length + 1) ^ dsh + S₁ (shift p) +
        (((encPair encUnary encBits p).length + 1) ^ dsh + S₂ (shift p)) +
        ((encPair encNat encNat (f₁ (shift p), f₂ (shift p))).length + 1) ^ dcomb
    refine ⟨fun p => comb (f₁ (shift p), f₂ (shift p)), K, S_tot,
      htot.mono (4 * Csh + M' ^ dcomb * Cpow + 1)
        (fun p => (htime' p).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))
        (fun p => Nat.le_trans (Nat.le_succ _)
          (Nat.le_mul_of_pos_left (S_tot p + 1) (Nat.succ_pos _))),
      fun r w => abs_shiftRight_add_sub_le' (happ₁ (r + 2) w) (happ₂ (r + 2) w)⟩

/-- Union of two `p₂`-measure-zero classes has `p₂`-measure zero. -/
theorem HasP2MeasureZero.union {X Y : Set (Set (List Bool))} (hX : HasP2MeasureZero X)
    (hY : HasP2MeasureZero Y) : HasP2MeasureZero (X ∪ Y) := by
  obtain ⟨d, hd, hX⟩ := hasP2MeasureZero_iff.mp hX
  obtain ⟨d', hd', hY⟩ := hasP2MeasureZero_iff.mp hY
  exact ⟨d + d', hd.add hd',
    Set.union_subset (hX.trans (successSet_mono fun w => by simpa using hd'.isMartingale.nonneg w))
      (hY.trans (successSet_mono fun w => by simpa using hd.isMartingale.nonneg w))⟩

/-- Union of two classes of measure zero in `EXP` has measure zero in `EXP`. -/
theorem HasMeasureZeroInEXP.union {X Y : Set (Set (List Bool))} (hX : HasMeasureZeroInEXP X)
    (hY : HasMeasureZeroInEXP Y) : HasMeasureZeroInEXP (X ∪ Y) := by
  rw [hasMeasureZeroInEXP_iff, Set.union_inter_distrib_right]
  exact HasP2MeasureZero.union hX hY

/-! ### Measure Conservation Theorem for `EXP` -/

/-- `stdIndex w + 1` in binary has encoding `w.reverse ++ [true]`, hence is polynomial-time. -/
theorem encNat_stdIndex_add_one (w : List Bool) :
    encNat (stdIndex w + 1) = w.reverse ++ [true] := by
  rw [encNat_apply, stdIndex, Ladner.index,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.foldr_bit_one_ne_zero w.reverse)),
    Nat.bits_foldr_bit_one]

theorem computableInPolyTime_stdIndex_add_one :
    ComputableInPolyTime (fun w : List Bool => stdIndex w + 1) encBits encNat := by
  have h : ComputableInPolyTime (fun w : List Bool => w.reverse ++ [true]) encBits encBits := by
    fun_prop
  exact h.of_enc_eq fun w => by simpa only [encBits_apply] using encNat_stdIndex_add_one w

theorem computableInPolyTime_stdIndex :
    ComputableInPolyTime stdIndex encBits encNat := by
  have h : ComputableInPolyTime (fun w : List Bool => (stdIndex w + 1) - 1) encBits encNat :=
    ComputableInPolyTime.binary_sub' computableInPolyTime_stdIndex_add_one
      (ComputableInPolyTime.const 1)
  exact h.of_enc_eq fun w => congrArg encNat (Nat.add_sub_cancel _ 1)

/-- Convert any `ComputableInO f encIn encOut T S` into one with space also `O(T + |in|)`. -/
private theorem computableInO_space_le_time {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {T S : α → ℕ}
    (hf : ComputableInO f encIn encOut T S) :
    ComputableInO f encIn encOut T (fun a => T a + (encIn a).length) := by
  obtain ⟨co, hco⟩ := hf.length_le_time
  obtain ⟨c, hts, -⟩ := hf
  obtain ⟨cs, hts'⟩ := hts.exists_space_linear
  set K := cs * c + cs + c + co + 1
  refine ComputableInO.of_bounds hts' K (fun a => ?_) (fun a => ?_) (fun a => ?_)
  · exact Nat.mul_le_mul_right (T a + 1) (by dsimp only [K]; omega)
  · have h1 : cs * (c * (T a + 1)) + cs ≤ (cs * c + cs) * (T a + 1) := by
      rw [add_mul, mul_assoc]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right cs (Nat.succ_pos _)) _
    have h2 : (cs * c + cs) * (T a + 1) ≤ K * (T a + (encIn a).length + 1) :=
      Nat.mul_le_mul (by dsimp only [K]; omega) (by omega)
    exact h1.trans h2
  · exact (hco a).trans (Nat.mul_le_mul (by dsimp only [K]; omega) (by omega))

/-- Local copy of `diagStep` with exposed body for `p₂`-diagonalization. -/
private def p2DiagStep (dhat : ℕ × List Bool → ℕ) (w : List Bool) : List Bool :=
  w ++ [decide (dhat (w.length + 2, w ++ [true]) < dhat (w.length + 2, w ++ [false]))]

/-- Local diagonal bits against `dhat`. -/
private def p2DiagBits (dhat : ℕ × List Bool → ℕ) (n : ℕ) : List Bool :=
  (p2DiagStep dhat)^[n] []

private theorem length_p2DiagBits (dhat : ℕ × List Bool → ℕ) (n : ℕ) :
    (p2DiagBits dhat n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [p2DiagBits, Function.iterate_succ_apply', p2DiagStep, List.length_append,
      List.length_singleton]
    exact congrArg (· + 1) ih

private theorem p2DiagBits_prefix (dhat : ℕ × List Bool → ℕ) {m n : ℕ} (h : m ≤ n) :
    p2DiagBits dhat m <+: p2DiagBits dhat n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    conv_rhs => rw [p2DiagBits, Function.iterate_succ_apply', p2DiagStep]
    exact ih.trans (List.prefix_append _ _)

private theorem getD_p2DiagBits (dhat : ℕ × List Bool → ℕ) {m n j : ℕ} (hm : j < m) (hn : j < n) :
    (p2DiagBits dhat m).getD j false = (p2DiagBits dhat n).getD j false := by
  wlog h : m ≤ n generalizing m n
  · exact (this hn hm (by omega)).symm
  rw [List.getD_eq_getElem _ _ (by rw [length_p2DiagBits]; exact hm),
    List.getD_eq_getElem _ _ (by rw [length_p2DiagBits]; exact hn)]
  exact (p2DiagBits_prefix dhat h).getElem _

/-- Local diagonal language against `dhat`. -/
private def p2DiagLanguage (dhat : ℕ × List Bool → ℕ) : Set (List Bool) :=
  {w | (p2DiagBits dhat (stdIndex w + 1)).getD (stdIndex w) false = true}

private theorem charPrefix_p2DiagLanguage (dhat : ℕ × List Bool → ℕ) (n : ℕ) :
    charPrefix (p2DiagLanguage dhat) n = p2DiagBits dhat n := by
  conv_lhs => rw [← length_p2DiagBits dhat n]
  refine charPrefix_eq_iff.mpr fun j hj => ?_
  simp only [p2DiagLanguage, Set.mem_ofPred_eq, stdIndex_stdWord]
  rw [getD_p2DiagBits dhat (n := n) (Nat.lt_succ_self j) (by rwa [length_p2DiagBits] at hj),
    List.getD_eq_getElem _ _ hj]

private theorem le_p2DiagStep {d : List Bool → ℝ} {dhat : ℕ × List Bool → ℕ} (hd : IsMartingale d)
    (happ : ∀ r w, |(dhat (r, w) : ℝ) / 2 ^ r - d w| ≤ 1 / 2 ^ r) (w : List Bool) :
    d (p2DiagStep dhat w) ≤ d w + 1 / 2 ^ (w.length + 1) := by
  set Q : ℝ := 2 ^ (w.length + 2) with hQdef
  have hQ : (0 : ℝ) < Q := by positivity
  have hmul : ∀ v, |(dhat (w.length + 2, v) : ℝ) - Q * d v| ≤ 1 := fun v => by
    have := happ (w.length + 2) v
    rwa [div_sub' hQ.ne', abs_div, abs_of_pos hQ, div_le_div_iff_of_pos_right hQ] at this
  have h0 := abs_le.mp (hmul (w ++ [false]))
  have h1 := abs_le.mp (hmul (w ++ [true]))
  have havg : Q * d w = (Q * d (w ++ [false]) + Q * d (w ++ [true])) / 2 := by
    rw [hd.average w]; ring
  have hgoal : (1 : ℝ) / 2 ^ (w.length + 1) = 2 / Q := by
    rw [div_eq_div_iff (by positivity) hQ.ne', hQdef]; ring
  rw [hgoal, ← mul_le_mul_iff_of_pos_left hQ, mul_add, mul_div_cancel₀ _ hQ.ne']
  unfold p2DiagStep
  by_cases hlt : dhat (w.length + 2, w ++ [true]) < dhat (w.length + 2, w ++ [false])
  · rw [decide_eq_true hlt]
    have : (dhat (w.length + 2, w ++ [true]) : ℝ) < dhat (w.length + 2, w ++ [false]) := by
      exact_mod_cast hlt
    linarith
  · rw [decide_eq_false hlt]
    have : (dhat (w.length + 2, w ++ [false]) : ℝ) ≤ dhat (w.length + 2, w ++ [true]) := by
      exact_mod_cast Nat.le_of_not_lt hlt
    linarith

private theorem p2DiagLanguage_notMem_successSet {d : List Bool → ℝ} {dhat : ℕ × List Bool → ℕ}
    (hd : IsMartingale d) (happ : ∀ r w, |(dhat (r, w) : ℝ) / 2 ^ r - d w| ≤ 1 / 2 ^ r) :
    p2DiagLanguage dhat ∉ successSet d := by
  rw [notMem_successSet_iff]
  refine ⟨d [] + 1, fun n => ?_⟩
  rw [charPrefix_p2DiagLanguage]
  suffices h : d (p2DiagBits dhat n) ≤ d [] + 1 - 1 / 2 ^ n by
    have : (0 : ℝ) < 1 / 2 ^ n := by positivity
    linarith
  induction n with
  | zero => simp [p2DiagBits]
  | succ n ih =>
    have h := le_p2DiagStep hd happ (p2DiagBits dhat n)
    rw [length_p2DiagBits] at h
    rw [show p2DiagBits dhat (n + 1) = p2DiagStep dhat (p2DiagBits dhat n) from by
      rw [p2DiagBits, Function.iterate_succ_apply']; rfl]
    have : (1 : ℝ) / 2 ^ (n + 1) = 1 / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    linarith

/-- The diagonal language against a `p₂`-computable approximation `dhat` is in `EXP`. -/
private theorem p2DiagLanguage_mem_EXP {dhat : ℕ × List Bool → ℕ} {k : ℕ} {S : ℕ × List Bool → ℕ}
    (hc : ComputableInO dhat (encPair encUnary encBits) encNat
      (fun p => quasiPolyBound k (encPair encUnary encBits p).length) S) :
    p2DiagLanguage dhat ∈ EXP encBits := by
  have hc' : ComputableInO dhat (encPair encUnary encBits) encNat
      (fun p => quasiPolyBound k (encPair encUnary encBits p).length)
      (fun p => quasiPolyBound k (encPair encUnary encBits p).length +
        (encPair encUnary encBits p).length) :=
    computableInO_space_le_time hc
  obtain ⟨cOut, hcOut⟩ := hc'.length_le_time
  let argT : List Bool → ℕ × List Bool := fun w => (w.length + 2, w ++ [true])
  let argF : List Bool → ℕ × List Bool := fun w => (w.length + 2, w ++ [false])
  have harg_pt (b : Bool) : ComputableInPolyTime
      (fun w : List Bool => (w.length + 2, w ++ [b])) encBits (encPair encUnary encBits) :=
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.length_bits (.const 2)).prod
      (ComputableInPolyTime.bitsAppend .id' (.const [b]))
  have hargT_pt : ComputableInPolyTime argT encBits (encPair encUnary encBits) := harg_pt true
  have hargF_pt : ComputableInPolyTime argF encBits (encPair encUnary encBits) := harg_pt false
  obtain ⟨daT, _, haT⟩ := hargT_pt.exists_degree
  obtain ⟨daF, _, haF⟩ := hargF_pt.exists_degree
  let ltPair : ℕ × ℕ → Bool := fun q => decide (q.1 < q.2)
  have hlt_pt : ComputableInPolyTime ltPair (encPair encNat encNat) encBool := by
    unfold ltPair; exact ComputableInPolyTime.binary_lt' (.fst _ _) (.snd _ _)
  obtain ⟨dlt, _, hlt⟩ := hlt_pt.exists_degree
  let snocBool : List Bool × Bool → List Bool := fun q => q.1 ++ [q.2]
  have hsnoc_pt : ComputableInPolyTime snocBool (encPair encBits encBool) encBits :=
    ComputableInPolyTime.bitsAppend (.fst _ _)
      (ComputableInPolyTime.bitsCons (.snd _ _) (.const []))
  obtain ⟨dsn, _, hsn⟩ := hsnoc_pt.exists_degree
  have hlen_arg (w : List Bool) (b : Bool) :
      (encPair encUnary encBits (w.length + 2, w ++ [b])).length = 3 * w.length + 6 := by
    simp [encUnary_apply, encBits_apply]
    omega
  have hstep_raw : ComputableInO (p2DiagStep dhat) encBits encBits _ _ :=
    (hsn.inO.comp
      ((ComputableInO.of_eq (encIn := encBits) (encMid := encBits) (f := id) fun _ => rfl).prod
        (hlt.inO.comp ((hc'.comp haT.inO).prod (hc'.comp haF.inO))))).of_enc_eq
      fun w => by simp [p2DiagStep, snocBool, ltPair, argT, argF]
  obtain ⟨C3, K3, hC3⟩ := quasiPolyBound_mul_add_le k 3 6
  obtain ⟨Cpow, Kpow, hCpow⟩ := quasiPolyBound_pow_le K3 (max dlt 1)
  set d0 := max (max daT daF) dsn
  set Kst := max (max K3 Kpow) (d0 + 2)
  have hstep_inO : ∃ Cst : ℕ, ComputableInO (p2DiagStep dhat) encBits encBits
      (fun w => Cst * quasiPolyBound Kst w.length)
      (fun w => Cst * quasiPolyBound Kst w.length) := by
    let M1 := 2 * (2 * cOut + cOut + 2) * (C3 + 1)
    let Cst := 10 * (C3 + 1) + (M1 + 1) ^ dlt * Cpow + 10 * 3 ^ dsn + 40
    have hbound (w : List Bool) :
        let m := w.length
        (m + ((m + 1) ^ daT + (quasiPolyBound k (3 * m + 6) + (3 * m + 6)) +
          ((m + 1) ^ daF + (quasiPolyBound k (3 * m + 6) + (3 * m + 6))) +
          ((encPair encNat encNat (dhat (argT w), dhat (argF w))).length + 1) ^ dlt) +
          (2 * m + 1 + 1 + 1) ^ dsn) ≤ Cst * quasiPolyBound Kst m := by
      intro m
      have hqp_pos : 1 ≤ quasiPolyBound Kst m := one_le_quasiPolyBound _ _
      have hK3_le : quasiPolyBound K3 m ≤ quasiPolyBound Kst m :=
        quasiPolyBound_mono_left ((le_max_left _ _).trans (le_max_left _ _))
      have hKpow_le : quasiPolyBound Kpow m ≤ quasiPolyBound Kst m :=
        quasiPolyBound_mono_left ((le_max_right _ _).trans (le_max_left _ _))
      have hqp3 : quasiPolyBound k (3 * m + 6) ≤ C3 * quasiPolyBound K3 m := hC3 m
      have hpoly (d : ℕ) (hd : d ≤ d0) : (m + 1) ^ d ≤ quasiPolyBound Kst m := by
        calc (m + 1) ^ d ≤ (m + 1) ^ d0 := Nat.pow_le_pow_right (Nat.succ_pos m) hd
          _ ≤ quasiPolyBound (d0 + 1) m := pow_succ_le_quasiPolyBound d0 m
          _ ≤ quasiPolyBound Kst m :=
              quasiPolyBound_mono_left ((by omega : d0 + 1 ≤ d0 + 2).trans (le_max_right _ _))
      have hdaT : (m + 1) ^ daT ≤ quasiPolyBound Kst m :=
        hpoly daT ((le_max_left _ _).trans (le_max_left _ _))
      have hdaF : (m + 1) ^ daF ≤ quasiPolyBound Kst m :=
        hpoly daF ((le_max_right _ _).trans (le_max_left _ _))
      have hdsn : (2 * m + 1 + 1 + 1) ^ dsn ≤ 3 ^ dsn * quasiPolyBound Kst m := by
        have h1 : 2 * m + 1 + 1 + 1 ≤ 3 * (m + 1) := by omega
        calc (2 * m + 1 + 1 + 1) ^ dsn ≤ (3 * (m + 1)) ^ dsn := Nat.pow_le_pow_left h1 dsn
          _ = 3 ^ dsn * (m + 1) ^ dsn := mul_pow _ _ _
          _ ≤ 3 ^ dsn * quasiPolyBound Kst m :=
              Nat.mul_le_mul_left _ (hpoly dsn (le_max_right _ _))
      have hargTl : (encPair encUnary encBits (argT w)).length = 3 * m + 6 := hlen_arg w true
      have hargFl : (encPair encUnary encBits (argF w)).length = 3 * m + 6 := hlen_arg w false
      have hpair_lt : ((encPair encNat encNat (dhat (argT w), dhat (argF w))).length + 1) ^ dlt ≤
          (M1 + 1) ^ dlt * Cpow * quasiPolyBound Kst m := by
        have hlT : (encNat (dhat (argT w))).length ≤ cOut * (quasiPolyBound k (3 * m + 6) + 1) := by
          simpa only [hargTl] using hcOut (argT w)
        have hlF : (encNat (dhat (argF w))).length ≤ cOut * (quasiPolyBound k (3 * m + 6) + 1) := by
          simpa only [hargFl] using hcOut (argF w)
        have hqpK3_pos : 1 ≤ quasiPolyBound K3 m := one_le_quasiPolyBound _ _
        have hplen : (encPair encNat encNat (dhat (argT w), dhat (argF w))).length + 1 ≤
            (M1 + 1) * quasiPolyBound K3 m := by
          rw [length_encPair]
          have h1 : quasiPolyBound k (3 * m + 6) + 1 ≤ 2 * (C3 + 1) * quasiPolyBound K3 m := by
            nlinarith
          have h2 : 2 * (encNat (dhat (argT w))).length + 1 +
              (encNat (dhat (argF w))).length + 1 ≤
              (2 * cOut + cOut + 2) * (quasiPolyBound k (3 * m + 6) + 1) := by nlinarith
          calc 2 * (encNat (dhat (argT w))).length + 1 + (encNat (dhat (argF w))).length + 1
              ≤ (2 * cOut + cOut + 2) * (2 * (C3 + 1) * quasiPolyBound K3 m) :=
                h2.trans (Nat.mul_le_mul_left _ h1)
            _ = M1 * quasiPolyBound K3 m := by dsimp only [M1]; ring
            _ ≤ (M1 + 1) * quasiPolyBound K3 m := Nat.mul_le_mul_right _ (Nat.le_succ _)
        calc ((encPair encNat encNat (dhat (argT w), dhat (argF w))).length + 1) ^ dlt
            ≤ ((M1 + 1) * quasiPolyBound K3 m) ^ dlt := Nat.pow_le_pow_left hplen dlt
          _ = (M1 + 1) ^ dlt * (quasiPolyBound K3 m) ^ dlt := mul_pow _ _ _
          _ ≤ (M1 + 1) ^ dlt * (quasiPolyBound K3 m) ^ (max dlt 1) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_quasiPolyBound _ _)
                (le_max_left _ _))
          _ ≤ (M1 + 1) ^ dlt * (Cpow * quasiPolyBound Kpow m) := Nat.mul_le_mul_left _ (hCpow m)
          _ = (M1 + 1) ^ dlt * Cpow * quasiPolyBound Kpow m := (mul_assoc _ _ _).symm
          _ ≤ (M1 + 1) ^ dlt * Cpow * quasiPolyBound Kst m := Nat.mul_le_mul_left _ hKpow_le
      have harg_qp : quasiPolyBound k (3 * m + 6) ≤ C3 * quasiPolyBound Kst m :=
        hqp3.trans (Nat.mul_le_mul_left C3 hK3_le)
      have hm_le : m ≤ quasiPolyBound Kst m := by
        calc m ≤ (m + 1) ^ 1 := by simp
          _ ≤ quasiPolyBound 2 m := pow_succ_le_quasiPolyBound 1 m
          _ ≤ quasiPolyBound Kst m :=
              quasiPolyBound_mono_left ((by omega : 2 ≤ d0 + 2).trans (le_max_right _ _))
      have hC3_le : 2 * (C3 * quasiPolyBound Kst m) ≤ 10 * (C3 + 1) * quasiPolyBound Kst m := by
        nlinarith
      have hdsn_le : 3 ^ dsn * quasiPolyBound Kst m ≤ 10 * 3 ^ dsn * quasiPolyBound Kst m :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      have hsum_lin : m + (m + 1) ^ daT + (3 * m + 6) + (m + 1) ^ daF + (3 * m + 6) ≤
          40 * quasiPolyBound Kst m := by omega
      dsimp only [Cst]
      calc m + ((m + 1) ^ daT + (quasiPolyBound k (3 * m + 6) + (3 * m + 6)) +
              ((m + 1) ^ daF + (quasiPolyBound k (3 * m + 6) + (3 * m + 6))) +
              ((encPair encNat encNat (dhat (argT w), dhat (argF w))).length + 1) ^ dlt) +
              (2 * m + 1 + 1 + 1) ^ dsn
          ≤ 40 * quasiPolyBound Kst m + 2 * (C3 * quasiPolyBound Kst m) +
              (M1 + 1) ^ dlt * Cpow * quasiPolyBound Kst m + 3 ^ dsn * quasiPolyBound Kst m := by
            omega
        _ ≤ 40 * quasiPolyBound Kst m + 10 * (C3 + 1) * quasiPolyBound Kst m +
              (M1 + 1) ^ dlt * Cpow * quasiPolyBound Kst m +
              10 * 3 ^ dsn * quasiPolyBound Kst m := by omega
        _ = (10 * (C3 + 1) + (M1 + 1) ^ dlt * Cpow + 10 * 3 ^ dsn + 40) *
              quasiPolyBound Kst m := by ring
    refine ⟨Cst, hstep_raw.mono_le (fun w => ?_) (fun w => ?_)⟩
    · have hT : (encPair encUnary encBits (argT w)).length = 3 * w.length + 6 := hlen_arg w true
      have hF : (encPair encUnary encBits (argF w)).length = 3 * w.length + 6 := hlen_arg w false
      have hsp : (encPair encBits encBool
          (w, ltPair (dhat (argT w), dhat (argF w)))).length = 2 * w.length + 1 + 1 := by
        simp [encBits_apply, encBool_apply]
      simp only [Function.comp_apply, id_eq, encBits_apply, hT, hF]
      rw [hsp]
      have hb := hbound w
      dsimp only at hb
      omega
    · have hT : (encPair encUnary encBits (argT w)).length = 3 * w.length + 6 := hlen_arg w true
      have hF : (encPair encUnary encBits (argF w)).length = 3 * w.length + 6 := hlen_arg w false
      have hsp : (encPair encBits encBool
          (w, ltPair (dhat (argT w), dhat (argF w)))).length = 2 * w.length + 1 + 1 := by
        simp [encBits_apply, encBool_apply]
      simp only [Function.comp_apply, id_eq, encBits_apply, hT, hF]
      rw [hsp]
      exact hbound w
  obtain ⟨Cst, hstep⟩ := hstep_inO
  obtain ⟨dn, _, hn⟩ := computableInPolyTime_stdIndex_add_one.exists_degree
  have hinit : ComputableInO (fun _ : List Bool => ([] : List Bool)) encBits encBits
      (fun w => w.length) (fun w => w.length) := ComputableInO.const []
  have hiter := ComputableInO.iterate hn.inO hinit hstep
    (R := fun w => Cst * quasiPolyBound Kst (2 ^ (w.length + 1)))
    (Q := fun w => Cst * quasiPolyBound Kst (2 ^ (w.length + 1)))
    (B := fun w => 2 ^ (w.length + 1))
    (fun w j hj => by
      have hlen : ((p2DiagStep dhat)^[j] []).length = j := length_p2DiagBits dhat j
      rw [hlen]
      exact Nat.mul_le_mul_left Cst (quasiPolyBound_mono_right
        (hj.trans (by have := stdIndex_add_two_le w; omega))))
    (fun w j hj => by
      have hlen : ((p2DiagStep dhat)^[j] []).length = j := length_p2DiagBits dhat j
      rw [hlen]
      exact Nat.mul_le_mul_left Cst (quasiPolyBound_mono_right
        (hj.trans (by have := stdIndex_add_two_le w; omega))))
    (fun w j hj => by
      have hlen : ((p2DiagStep dhat)^[j] []).length = j := length_p2DiagBits dhat j
      simp only [encBits_apply, hlen]
      exact hj.trans (by have := stdIndex_add_two_le w; omega))
  let readLast : List Bool → Bool := fun l => l.getLastD false
  have hlast_pt : ComputableInPolyTime readLast encBits encBool := by
    have hrev : ComputableInPolyTime (fun l : List Bool => l.reverse.getD 0 false) encBits
        encBool := by
      fun_prop
    exact hrev.of_enc_eq fun l => congrArg encBool (by
      cases l using List.reverseRecOn with
      | nil => simp [readLast]
      | append_singleton xs b => simp [readLast])
  obtain ⟨dl, _, hlast⟩ := hlast_pt.exists_degree
  have hdec := hlast.inO.comp hiter
  have hdec_eq (w : List Bool) :
      readLast ((p2DiagStep dhat)^[stdIndex w + 1] []) = true ↔ w ∈ p2DiagLanguage dhat := by
    have hlen : ((p2DiagStep dhat)^[stdIndex w + 1] []).length = stdIndex w + 1 :=
      length_p2DiagBits dhat (stdIndex w + 1)
    have hget : readLast ((p2DiagStep dhat)^[stdIndex w + 1] []) =
        ((p2DiagStep dhat)^[stdIndex w + 1] []).getD (stdIndex w) false := by
      generalize hxs : (p2DiagStep dhat)^[stdIndex w + 1] [] = xs at hlen ⊢
      have hne : xs ≠ [] := by intro h; simp [h] at hlen
      have h1 : readLast xs = xs.getLast hne := by
        cases xs using List.reverseRecOn with
        | nil => exact absurd rfl hne
        | append_singleton ys b => simp [readLast]
      rw [h1, List.getLast_eq_getElem, List.getD_eq_getElem _ _ (by omega)]
      congr 1
      omega
    rw [hget]
    rfl
  have hlog2p (n : ℕ) : Nat.log 2 (2 ^ (n + 1) + 1) + 1 ≤ n + 3 := by
    have hlt : 2 ^ (n + 1) + 1 < 2 ^ (n + 2) := by
      have h1 : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := pow_succ 2 (n + 1)
      have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      omega
    have := (Nat.log_lt_iff_lt_pow one_lt_two (by omega)).mpr hlt
    omega
  have hqp_exp (n : ℕ) : quasiPolyBound Kst (2 ^ (n + 1)) ≤ 2 ^ ((n + 3) ^ Kst) := by
    rw [quasiPolyBound_eq]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (hlog2p n) Kst)
  set expH : ℕ → ℕ := fun n =>
    (n + 1) * (dn + 1) + (n + 1) + (n + 3) ^ Kst + (n + 2) * (dl + 4) + Cst + 12
  have hmem : {w | readLast ((p2DiagStep dhat)^[stdIndex w + 1] []) = true} ∈
      DTIME encBits (fun n => 2 ^ expH n) := by
    refine setOf_mem_DTIME_of_computableInO hdec fun w => ?_
    set n := w.length
    have henc_idx : (encNat (stdIndex w + 1)).length = n + 1 := by
      rw [encNat_stdIndex_add_one]; simp [n]
    have hres_len : ((p2DiagStep dhat)^[stdIndex w + 1] []).length = stdIndex w + 1 :=
      length_p2DiagBits dhat (stdIndex w + 1)
    have hsi : stdIndex w + 1 + 1 ≤ 2 ^ (n + 2) := by
      have h0 : stdIndex w + 2 ≤ 2 ^ (n + 1) := stdIndex_add_two_le w
      have h1 : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := pow_succ 2 (n + 1)
      omega
    have hpow_dn : (n + 1) ^ dn ≤ 2 ^ ((n + 1) * dn) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le dn
    have hres_pow : (stdIndex w + 1 + 1) ^ dl ≤ 2 ^ ((n + 2) * dl) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hsi dl
    have hsq : (n + 1 + 1) ^ 2 ≤ 2 ^ (2 * (n + 2)) := by
      rw [mul_comm 2 (n + 2), pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
    have hCst : Cst ≤ 2 ^ Cst := Nat.lt_two_pow_self.le
    have hqpe : quasiPolyBound Kst (2 ^ (n + 1)) ≤ 2 ^ ((n + 3) ^ Kst) := hqp_exp n
    simp only [encBits_apply, henc_idx, hres_len]
    change (n + 1) ^ dn + n + (stdIndex w + 1 + 1) *
        (Cst * quasiPolyBound Kst (2 ^ (n + 1)) + 2 ^ (n + 1) + (n + 1 + 1) ^ 2) +
        (stdIndex w + 1 + 1) ^ dl ≤ 2 ^ expH n
    have hA : (n + 1) ^ dn ≤ 2 ^ (expH n - 3) := by
      have hle : (n + 1) * dn ≤ (n + 1) * (dn + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact hpow_dn.trans (Nat.pow_le_pow_right two_pos (by dsimp only [expH]; omega))
    have hB : n ≤ 2 ^ (expH n - 3) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by dsimp only [expH]; omega))
    have hC : (stdIndex w + 1 + 1) * (Cst * quasiPolyBound Kst (2 ^ (n + 1)) +
        2 ^ (n + 1) + (n + 1 + 1) ^ 2) ≤ 2 ^ (expH n - 1) := by
      have h2 : Cst * quasiPolyBound Kst (2 ^ (n + 1)) ≤ 2 ^ (Cst + (n + 3) ^ Kst) := by
        conv_rhs => rw [pow_add]
        exact Nat.mul_le_mul hCst hqpe
      have hsum : Cst * quasiPolyBound Kst (2 ^ (n + 1)) + 2 ^ (n + 1) + (n + 1 + 1) ^ 2 ≤
          2 ^ (Cst + (n + 3) ^ Kst + 2 * (n + 2) + 2) := by
        have ha : Cst * quasiPolyBound Kst (2 ^ (n + 1)) ≤
            2 ^ (Cst + (n + 3) ^ Kst + 2 * (n + 2)) :=
          h2.trans (Nat.pow_le_pow_right two_pos (by omega))
        have hb : 2 ^ (n + 1) ≤ 2 ^ (Cst + (n + 3) ^ Kst + 2 * (n + 2)) :=
          Nat.pow_le_pow_right two_pos (by omega)
        have hc : (n + 1 + 1) ^ 2 ≤ 2 ^ (Cst + (n + 3) ^ Kst + 2 * (n + 2)) :=
          hsq.trans (Nat.pow_le_pow_right two_pos (by omega))
        have h4 : 2 ^ (Cst + (n + 3) ^ Kst + 2 * (n + 2) + 2) =
            4 * 2 ^ (Cst + (n + 3) ^ Kst + 2 * (n + 2)) := by
          rw [pow_add]; ring
        omega
      have hexp_le : (n + 2) + (Cst + (n + 3) ^ Kst + 2 * (n + 2) + 2) ≤ expH n - 1 := by
        have h3 : 3 * (n + 2) ≤ (n + 2) * (dl + 4) := by nlinarith
        dsimp only [expH]; omega
      calc (stdIndex w + 1 + 1) *
            (Cst * quasiPolyBound Kst (2 ^ (n + 1)) + 2 ^ (n + 1) + (n + 1 + 1) ^ 2)
          ≤ 2 ^ (n + 2) * 2 ^ (Cst + (n + 3) ^ Kst + 2 * (n + 2) + 2) := Nat.mul_le_mul hsi hsum
        _ = 2 ^ ((n + 2) + (Cst + (n + 3) ^ Kst + 2 * (n + 2) + 2)) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (expH n - 1) := Nat.pow_le_pow_right two_pos hexp_le
    have hD : (stdIndex w + 1 + 1) ^ dl ≤ 2 ^ (expH n - 3) := by
      have hle : (n + 2) * dl ≤ (n + 2) * (dl + 4) := Nat.mul_le_mul_left _ (by omega)
      exact hres_pow.trans (Nat.pow_le_pow_right two_pos (by dsimp only [expH]; omega))
    have hpow_split : 2 ^ (expH n) =
        2 ^ (expH n - 1) + 2 ^ (expH n - 3) + 2 ^ (expH n - 3) + 2 ^ (expH n - 3) +
        2 ^ (expH n - 3) := by
      have he3 : 3 ≤ expH n := by dsimp only [expH]; omega
      have h1 : 2 ^ (expH n) = 2 * 2 ^ (expH n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2 : 2 ^ (expH n - 1) = 4 * 2 ^ (expH n - 3) := by
        rw [show expH n - 1 = (expH n - 3) + 2 by omega, pow_add]; ring
      omega
    omega
  have hEXP : {w | readLast ((p2DiagStep dhat)^[stdIndex w + 1] []) = true} ∈ EXP encBits :=
    DTIME_two_pow_subset_EXP (by dsimp only [expH]; fun_prop) hmem
  convert hEXP using 1
  ext w
  exact (hdec_eq w).symm

/-- **Measure Conservation Theorem for `EXP`**: `EXP` does not have `p₂`-measure zero. -/
theorem not_hasP2MeasureZero_EXP : ¬ HasP2MeasureZero (EXP encBits) := by
  rintro ⟨d, hd, hsub⟩
  obtain ⟨dhat, k, S, hc, happ⟩ := hd.exists_approx
  exact p2DiagLanguage_notMem_successSet hd.isMartingale happ
    (hsub (p2DiagLanguage_mem_EXP hc))

/-- `EXP` does not have measure zero in `EXP`. -/
theorem not_hasMeasureZeroInEXP_EXP : ¬ HasMeasureZeroInEXP (EXP encBits) := by
  simpa only [HasMeasureZeroInEXP, Set.inter_self] using not_hasP2MeasureZero_EXP

/-! ### Regan–Sivakumar–Cai / Lutz theorem: `X = EXP ↔ μ(X | EXP) = 1` -/

/-- Flipping every bit of a martingale's input prefix preserves `IsP2Martingale` and pulls back
`successSet d` along complementation `A ↦ Aᶜ`. -/
private theorem HasP2MeasureZero.preimage_compl {X : Set (Set (List Bool))}
    (hX : HasP2MeasureZero X) : HasP2MeasureZero {A | Aᶜ ∈ X} := by
  obtain ⟨d, hd, hsub⟩ := hasP2MeasureZero_iff.mp hX
  let d' : List Bool → ℝ := fun w => d (w.map Bool.not)
  have hmart : IsMartingale d' :=
    { nonneg := fun w => hd.isMartingale.nonneg _
      average := fun w => by
        dsimp only [d']
        rw [List.map_append, List.map_append, List.map_singleton, List.map_singleton,
          Bool.not_false, Bool.not_true, add_comm]
        exact hd.isMartingale.average (w.map Bool.not) }
  have hp2 : IsP2Martingale d' := by
    refine ⟨hmart, ?_⟩
    obtain ⟨dhat, k, S, hc, happ⟩ := hd.exists_approx
    let flip : ℕ × List Bool → ℕ × List Bool := fun p => (p.1, p.2.map Bool.not)
    have hflip_pt : ComputableInPolyTime flip (encPair encUnary encBits)
        (encPair encUnary encBits) := by
      unfold flip
      have hnot : ComputableInPolyTime (List.map Bool.not) encBits encBits :=
        ComputableInPolyTime.listToBits.comp
          ((ComputableInPolyTime.map (ComputableInPolyTime.of_finite Bool.not)).comp
            ComputableInPolyTime.bitsToList)
      exact (ComputableInPolyTime.fst encUnary encBits).prod
        (hnot.comp (ComputableInPolyTime.snd encUnary encBits))
    obtain ⟨df, _, hflip⟩ := hflip_pt.exists_degree
    have hlen_flip (p : ℕ × List Bool) :
        (encPair encUnary encBits (flip p)).length = (encPair encUnary encBits p).length := by
      simp [flip, encUnary_apply, encBits_apply]
    set K := max k (df + 1)
    let S' : ℕ × List Bool → ℕ :=
      fun p => ((encPair encUnary encBits p).length + 1) ^ df + S (flip p)
    refine ⟨fun p => dhat (flip p), K, S', (hc.comp hflip.inO).mono 2 (fun p => ?_)
      (fun p => by dsimp only [S']; omega),
      fun r w => by simpa [flip, d'] using happ r (w.map Bool.not)⟩
    rw [hlen_flip p]
    have h1 : ((encPair encUnary encBits p).length + 1) ^ df ≤
        quasiPolyBound K (encPair encUnary encBits p).length :=
      (pow_succ_le_quasiPolyBound df _).trans (quasiPolyBound_mono_left (le_max_right _ _))
    have h2 : quasiPolyBound k (encPair encUnary encBits p).length ≤
        quasiPolyBound K (encPair encUnary encBits p).length :=
      quasiPolyBound_mono_left (le_max_left _ _)
    omega
  refine ⟨d', hp2, fun A hA => ?_⟩
  have hsucc : Aᶜ ∈ successSet d := hsub hA
  rw [mem_successSet_iff] at hsucc ⊢
  intro C
  obtain ⟨n, hn⟩ := hsucc C
  refine ⟨n, ?_⟩
  have hchar : (charPrefix A n).map Bool.not = charPrefix Aᶜ n := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    rw [List.getElem_map, Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, Ne,
      getElem_charPrefix_eq_true_iff, getElem_charPrefix_eq_true_iff]
    rfl
  simpa [d', hchar] using hn

/-- XORing a martingale's prefix with a fixed language `A ∈ EXP` preserves `IsP2Martingale` and
pulls back `successSet d` along `B ↦ symmDiff A B`. -/
private theorem HasP2MeasureZero.preimage_symmDiff {A : Set (List Bool)} (hA : A ∈ EXP encBits)
    {X : Set (Set (List Bool))} (hX : HasP2MeasureZero X) :
    HasP2MeasureZero {B | symmDiff A B ∈ X} := by
  obtain ⟨d, hd, hsub⟩ := hasP2MeasureZero_iff.mp hX
  obtain ⟨kA, hAk⟩ := mem_EXP_iff.mp hA
  obtain ⟨gA, hgA_iff, hgA_inO⟩ := exists_computableInO_of_mem_DTIME hAk
  let xorPrefix : List Bool → List Bool := fun w =>
    (List.range w.length).map fun j => xor (gA (stdWord j)) (w.getD j false)
  have hlen_xor (w : List Bool) : (xorPrefix w).length = w.length := by
    simp [xorPrefix]
  have hxor_append (w : List Bool) (b : Bool) :
      xorPrefix (w ++ [b]) = xorPrefix w ++ [xor (gA (stdWord w.length)) b] := by
    refine List.ext_getElem (by simp [xorPrefix]) fun j hj₁ hj₂ => ?_
    have hj_lt : j < w.length + 1 := by simpa [xorPrefix] using hj₁
    simp only [xorPrefix, List.length_append, List.length_singleton, List.getElem_map,
      List.getElem_range]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hj | rfl
    · rw [List.getElem_append_left (by simp [hj]), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by simp; omega : j < (w ++ [b]).length),
        List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]
    · rw [List.getElem_append_right (by simp),
        List.getD_eq_getElem _ _ (by simp : w.length < (w ++ [b]).length)]
      simp
  let d' : List Bool → ℝ := fun w => d (xorPrefix w)
  have hmart : IsMartingale d' :=
    { nonneg := fun w => hd.isMartingale.nonneg _
      average := fun w => by
        dsimp only [d']
        rw [hxor_append w false, hxor_append w true]
        cases gA (stdWord w.length)
        · simpa using hd.isMartingale.average (xorPrefix w)
        · rw [Bool.xor_false, Bool.xor_true, add_comm]
          exact hd.isMartingale.average (xorPrefix w) }
  have hxor_inO : ∃ (C K : ℕ), ComputableInO xorPrefix encBits encBits
      (fun w => C * quasiPolyBound K w.length) (fun w => C * quasiPolyBound K w.length) := by
    let step : List Bool × List Bool → List Bool × List Bool := fun st =>
      (st.1, st.2 ++ [xor (gA (stdWord st.2.length)) (st.1.getD st.2.length false)])
    have hsw_pt : ComputableInPolyTime (fun st : List Bool × List Bool => stdWord st.2.length)
        (encPair encBits encBits) encBits := by
      have := computableInPolyTime_stdWord
      fun_prop
    obtain ⟨dsw, _, hsw⟩ := hsw_pt.exists_degree
    have hget_pt : ComputableInPolyTime
        (fun st : List Bool × List Bool => st.1.getD st.2.length false)
        (encPair encBits encBits) encBool := by fun_prop
    obtain ⟨dget, _, hget⟩ := hget_pt.exists_degree
    have hcomb_pt : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × (Bool × Bool) =>
          (q.1.1, q.1.2 ++ [xor q.2.1 q.2.2]))
        (encPair (encPair encBits encBits) (encPair encBool encBool))
        (encPair encBits encBits) := by
      have hxor_b : ComputableInPolyTime (fun p : Bool × Bool => xor p.1 p.2)
          (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
      exact ((ComputableInPolyTime.fst encBits encBits).comp (.fst _ _)).prod
        (ComputableInPolyTime.bitsAppend
          ((ComputableInPolyTime.snd encBits encBits).comp (.fst _ _))
          (ComputableInPolyTime.bitsCons (hxor_b.comp (.snd _ _)) (.const [])))
    obtain ⟨dcomb, _, hcomb⟩ := hcomb_pt.exists_degree
    have hstep_raw : ComputableInO step (encPair encBits encBits) (encPair encBits encBits) _ _ :=
      (hcomb.inO.comp
        ((ComputableInO.of_eq (encIn := encPair encBits encBits)
          (encMid := encPair encBits encBits) (f := id) fun _ => rfl).prod
          ((hgA_inO.comp hsw.inO).prod hget.inO))).of_enc_eq fun _ => rfl
    have hstep_iter (w : List Bool) (j : ℕ) :
        step^[j] (w, []) =
          (w, (List.range j).map fun i => xor (gA (stdWord i)) (w.getD i false)) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Function.iterate_succ_apply', ih, List.range_succ, List.map_append,
          List.map_singleton]
        simp [step]
    have hlen_pt : ComputableInPolyTime (fun w : List Bool => w.length) encBits encNat :=
      ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.length_bits
    obtain ⟨dlen, _, hlen⟩ := hlen_pt.exists_degree
    have hinit : ComputableInO (fun w : List Bool => (w, ([] : List Bool))) encBits
        (encPair encBits encBits) (fun w => 2 * w.length) (fun w => 2 * w.length) :=
      ((ComputableInO.of_eq (encIn := encBits) (encMid := encBits) (f := id) fun _ => rfl).prod
        (ComputableInO.const [])).mono_le (fun w => by simp; omega) (fun w => by simp; omega)
    set dmax := max (max dsw dget) dcomb
    set K0 := max kA (dmax + 2)
    have hB_le (w : List Bool) (j : ℕ) (hj : j ≤ w.length) :
        (encPair encBits encBits (step^[j] (w, []))).length ≤ 3 * w.length + 1 := by
      rw [hstep_iter w j, length_encPair]
      simp only [encBits_apply, List.length_map, List.length_range]
      omega
    have hstd_le (w : List Bool) (j : ℕ) (hj : j ≤ w.length) :
        (stdWord j).length ≤ Nat.log 2 (w.length + 1) := by
      have h1 : 2 ^ (stdWord j).length ≤ j + 1 := two_pow_length_stdWord_le j
      exact Nat.le_log_of_pow_le one_lt_two (h1.trans (Nat.succ_le_succ hj))
    have hstep_b2 (w : List Bool) (j : ℕ) (hj : j ≤ w.length) :
        let st := step^[j] (w, [])
        let L := (encPair encBits encBits st).length
        L + ((L + 1) ^ dsw + 2 ^ (stdWord st.2.length).length ^ kA + (L + 1) ^ dget) +
          ((encPair (encPair encBits encBits) (encPair encBool encBool)
            (st, (gA (stdWord st.2.length), st.1.getD st.2.length false))).length + 1) ^ dcomb ≤
          (10 + 3 * 10 ^ dmax) * quasiPolyBound (K0 + 2) w.length := by
      intro st L
      have hst_eq : st = (w, (List.range j).map fun i => xor (gA (stdWord i)) (w.getD i false)) :=
        hstep_iter w j
      have hst2_len : st.2.length = j := by simp [hst_eq]
      have hL_le : L ≤ 3 * w.length + 1 := hB_le w j hj
      have h2pow : 2 ^ (stdWord st.2.length).length ^ kA ≤ quasiPolyBound (K0 + 2) w.length := by
        rw [hst2_len, quasiPolyBound_eq]
        refine Nat.pow_le_pow_right two_pos ?_
        calc (stdWord j).length ^ kA ≤ (Nat.log 2 (w.length + 1) + 1) ^ kA :=
              Nat.pow_le_pow_left ((hstd_le w j hj).trans (Nat.le_succ _)) kA
          _ ≤ (Nat.log 2 (w.length + 1) + 1) ^ (K0 + 2) :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      have hpolyL (d : ℕ) (hd : d ≤ dmax) :
          (L + 1) ^ d ≤ 10 ^ dmax * quasiPolyBound (K0 + 2) w.length := by
        have h1 : L + 1 ≤ 10 * (w.length + 1) := by omega
        calc (L + 1) ^ d ≤ (10 * (w.length + 1)) ^ d := Nat.pow_le_pow_left h1 d
          _ = 10 ^ d * (w.length + 1) ^ d := mul_pow _ _ _
          _ ≤ 10 ^ dmax * (w.length + 1) ^ dmax :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hd)
                (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
          _ ≤ 10 ^ dmax * quasiPolyBound (K0 + 2) w.length :=
              Nat.mul_le_mul_left _ ((pow_succ_le_quasiPolyBound dmax w.length).trans
                (quasiPolyBound_mono_left (by omega)))
      have hpair_comb : ((encPair (encPair encBits encBits) (encPair encBool encBool)
          (st, (gA (stdWord st.2.length), st.1.getD st.2.length false))).length + 1) ^ dcomb ≤
          10 ^ dmax * quasiPolyBound (K0 + 2) w.length := by
        have hlen_c : (encPair (encPair encBits encBits) (encPair encBool encBool)
            (st, (gA (stdWord st.2.length), st.1.getD st.2.length false))).length + 1 ≤
            10 * (w.length + 1) := by
          have hbb : (encPair encBool encBool
              (gA (stdWord st.2.length), st.1.getD st.2.length false)).length = 4 := by
            simp [encBool_apply]
          rw [length_encPair, hbb]
          dsimp only [L] at hL_le ⊢
          omega
        calc _ ≤ (10 * (w.length + 1)) ^ dcomb := Nat.pow_le_pow_left hlen_c dcomb
          _ = 10 ^ dcomb * (w.length + 1) ^ dcomb := mul_pow _ _ _
          _ ≤ 10 ^ dmax * (w.length + 1) ^ dmax :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
                (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
          _ ≤ 10 ^ dmax * quasiPolyBound (K0 + 2) w.length :=
              Nat.mul_le_mul_left _ ((pow_succ_le_quasiPolyBound dmax w.length).trans
                (quasiPolyBound_mono_left (by omega)))
      have hL_qp : L ≤ 4 * quasiPolyBound (K0 + 2) w.length := by
        have h0 := pow_succ_le_quasiPolyBound 1 w.length
        simp only [pow_one] at h0
        have h1 : w.length + 1 ≤ quasiPolyBound (K0 + 2) w.length :=
          h0.trans (quasiPolyBound_mono_left (by omega))
        omega
      have hdsw_b := hpolyL dsw ((le_max_left _ _).trans (le_max_left _ _))
      have hdget_b := hpolyL dget ((le_max_right _ _).trans (le_max_left _ _))
      nlinarith
    have hit := ComputableInO.iterate hlen.inO hinit hstep_raw
      (R := fun w => (10 + 3 * 10 ^ dmax) * quasiPolyBound (K0 + 2) w.length)
      (Q := fun w => (10 + 3 * 10 ^ dmax) * quasiPolyBound (K0 + 2) w.length)
      (B := fun w => 3 * w.length + 1)
      (fun w j hj => by simpa only [Function.comp_apply, id_eq] using hstep_b2 w j hj)
      (fun w j hj => by simpa only [Function.comp_apply, id_eq] using hstep_b2 w j hj)
      (fun w j hj => hB_le w j hj)
    have hres : ComputableInO xorPrefix encBits encBits _ _ :=
      hit.snd'.of_enc_eq fun w => by
        congr 1; simp [hstep_iter w w.length, xorPrefix]
    obtain ⟨Cx, Kx, hCx⟩ := exists_mul_quasiPolyBound_shift_le (K0 + 2) 1 0
    set Kf := max (max Kx (K0 + 2)) (max dlen 3 + 1)
    set Cf := (10 + 3 * 10 ^ dmax + 10) * (Cx + 1) + 10
    refine ⟨Cf, Kf, hres.mono_le (fun w => ?_) (fun w => ?_)⟩
    · set m := w.length
      have hqp_pos : 1 ≤ quasiPolyBound Kf m := one_le_quasiPolyBound _ _
      have henc_m : (encNat m).length ≤ m + 1 := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using
          (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
      have hm1_qp : (m + 1) ^ dlen ≤ quasiPolyBound Kf m :=
        (pow_succ_le_quasiPolyBound dlen m).trans (quasiPolyBound_mono_left (by omega))
      have hmul_qp : (m + 1) * quasiPolyBound (K0 + 2) m ≤ Cx * quasiPolyBound Kf m := by
        have := hCx m
        simp only [pow_one, add_zero] at this
        exact this.trans (Nat.mul_le_mul_left Cx (quasiPolyBound_mono_left
          ((le_max_left _ _).trans (le_max_left _ _))))
      have hm1_sq : (m + 1) * (3 * m + 1 + ((encNat m).length + 1) ^ 2) ≤
          7 * quasiPolyBound Kf m := by
        have h1 : 3 * m + 1 + ((encNat m).length + 1) ^ 2 ≤ 7 * (m + 1) ^ 2 := by
          have : (encNat m).length + 1 ≤ 2 * (m + 1) := by omega
          nlinarith
        calc (m + 1) * (3 * m + 1 + ((encNat m).length + 1) ^ 2)
            ≤ (m + 1) * (7 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ h1
          _ = 7 * (m + 1) ^ 3 := by ring
          _ ≤ 7 * quasiPolyBound 4 m := Nat.mul_le_mul_left 7 (pow_succ_le_quasiPolyBound 3 m)
          _ ≤ 7 * quasiPolyBound Kf m :=
              Nat.mul_le_mul_left 7 (quasiPolyBound_mono_left (by omega))
      have h2m : 2 * m ≤ 2 * quasiPolyBound Kf m := by
        have h0 := pow_succ_le_quasiPolyBound 1 m
        simp only [pow_one] at h0
        have : m + 1 ≤ quasiPolyBound Kf m := h0.trans (quasiPolyBound_mono_left (by omega))
        omega
      simp only [encBits_apply]
      change (m + 1) ^ dlen + 2 * m + (m + 1) * ((10 + 3 * 10 ^ dmax) *
          quasiPolyBound (K0 + 2) m + (3 * m + 1) + ((encNat m).length + 1) ^ 2) ≤
        Cf * quasiPolyBound Kf m
      have hterm : (m + 1) * ((10 + 3 * 10 ^ dmax) * quasiPolyBound (K0 + 2) m) ≤
          (10 + 3 * 10 ^ dmax) * (Cx * quasiPolyBound Kf m) := by
        rw [← mul_left_comm]
        exact Nat.mul_le_mul_left _ hmul_qp
      have hterm2 : (10 + 3 * 10 ^ dmax) * (Cx * quasiPolyBound Kf m) + 10 * quasiPolyBound Kf m ≤
          Cf * quasiPolyBound Kf m := by
        have hle : (10 + 3 * 10 ^ dmax) * Cx + 10 ≤ Cf :=
          Nat.add_le_add_right (Nat.mul_le_mul (by omega) (Nat.le_succ Cx)) 10
        calc (10 + 3 * 10 ^ dmax) * (Cx * quasiPolyBound Kf m) + 10 * quasiPolyBound Kf m
            = ((10 + 3 * 10 ^ dmax) * Cx + 10) * quasiPolyBound Kf m := by ring
          _ ≤ Cf * quasiPolyBound Kf m := Nat.mul_le_mul_right _ hle
      have hdist : (m + 1) * ((10 + 3 * 10 ^ dmax) * quasiPolyBound (K0 + 2) m + (3 * m + 1) +
            ((encNat m).length + 1) ^ 2) =
          (m + 1) * ((10 + 3 * 10 ^ dmax) * quasiPolyBound (K0 + 2) m) +
            (m + 1) * (3 * m + 1 + ((encNat m).length + 1) ^ 2) := by ring
      omega
    · set m := w.length
      have hqp_pos : 1 ≤ quasiPolyBound Kf m := one_le_quasiPolyBound _ _
      have henc_m : (encNat m).length ≤ m + 1 := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using
          (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _)
      have hm1_qp : (m + 1) ^ dlen ≤ quasiPolyBound Kf m :=
        (pow_succ_le_quasiPolyBound dlen m).trans (quasiPolyBound_mono_left (by omega))
      have hm_le : m + 1 ≤ quasiPolyBound Kf m := by
        have h0 := pow_succ_le_quasiPolyBound 1 m
        simp only [pow_one] at h0
        exact h0.trans (quasiPolyBound_mono_left (by omega))
      have hK0_le : quasiPolyBound (K0 + 2) m ≤ quasiPolyBound Kf m :=
        quasiPolyBound_mono_left ((le_max_right _ _).trans (le_max_left _ _))
      simp only [encBits_apply]
      change (m + 1) ^ dlen + 2 * m + (10 + 3 * 10 ^ dmax) * quasiPolyBound (K0 + 2) m +
          (3 * m + 1) + (encNat m).length ≤ Cf * quasiPolyBound Kf m
      have hterm : (10 + 3 * 10 ^ dmax) * quasiPolyBound (K0 + 2) m ≤
          (10 + 3 * 10 ^ dmax) * quasiPolyBound Kf m := Nat.mul_le_mul_left _ hK0_le
      have hcf_ge : (10 + 3 * 10 ^ dmax) + 10 ≤ Cf :=
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos Cx)).trans (Nat.le_add_right _ 10)
      have htot_le : ((10 + 3 * 10 ^ dmax) + 10) * quasiPolyBound Kf m ≤ Cf * quasiPolyBound Kf m :=
        Nat.mul_le_mul_right _ hcf_ge
      rw [add_mul] at htot_le
      omega
  obtain ⟨Cx, Kx, hxor⟩ := hxor_inO
  have hp2 : IsP2Martingale d' := by
    refine ⟨hmart, ?_⟩
    obtain ⟨dhat, k, S, hc, happ⟩ := hd.exists_approx
    let mapP : ℕ × List Bool → ℕ × List Bool := fun p => (p.1, xorPrefix p.2)
    have hmapP : ComputableInO mapP (encPair encUnary encBits) (encPair encUnary encBits)
        (fun a => (encPair encUnary encBits a).length +
          ((encPair encUnary encBits a).length + Cx * quasiPolyBound Kx a.2.length))
        (fun a => (encPair encUnary encBits a).length +
          ((encPair encUnary encBits a).length + Cx * quasiPolyBound Kx a.2.length)) :=
      ((ComputableInO.fst encUnary encBits).prod
        (hxor.comp (ComputableInO.snd encUnary encBits))).of_enc_eq fun _ => rfl
    have hlen_map (p : ℕ × List Bool) :
        (encPair encUnary encBits (mapP p)).length = (encPair encUnary encBits p).length := by
      simp [mapP, encUnary_apply, encBits_apply, hlen_xor]
    set K := max (max k Kx) 2
    let S' : ℕ × List Bool → ℕ := fun p =>
      (encPair encUnary encBits p).length +
        ((encPair encUnary encBits p).length + Cx * quasiPolyBound Kx p.2.length) + S (mapP p)
    refine ⟨fun p => dhat (mapP p), K, S', (hc.comp hmapP).mono (Cx + 3) (fun p => ?_)
      (fun p => (Nat.le_succ (S' p)).trans (Nat.le_mul_of_pos_left _ (by omega))),
      fun r w => by simpa [mapP, d'] using happ r (xorPrefix w)⟩
    rw [hlen_map p]
    set L := (encPair encUnary encBits p).length
    have hwL : p.2.length ≤ L := by simp [L, encBits_apply]
    have h1 : L ≤ quasiPolyBound K L := by
      have h0 := pow_succ_le_quasiPolyBound 1 L
      simp only [pow_one] at h0
      exact ((Nat.le_succ L).trans h0).trans (quasiPolyBound_mono_left (le_max_right _ _))
    have h2 : quasiPolyBound Kx p.2.length ≤ quasiPolyBound K L :=
      (quasiPolyBound_mono_right hwL).trans
        (quasiPolyBound_mono_left ((le_max_right _ _).trans (le_max_left _ _)))
    have h3 : quasiPolyBound k L ≤ quasiPolyBound K L :=
      quasiPolyBound_mono_left ((le_max_left _ _).trans (le_max_left _ _))
    have hL2 : L + (L + Cx * quasiPolyBound Kx p.2.length) + quasiPolyBound k L ≤
        (Cx + 3) * (quasiPolyBound K L + 1) := by
      nlinarith
    exact hL2
  refine ⟨d', hp2, fun B hB => ?_⟩
  have hsucc : symmDiff A B ∈ successSet d := hsub hB
  rw [mem_successSet_iff] at hsucc ⊢
  intro C
  obtain ⟨n, hn⟩ := hsucc C
  refine ⟨n, ?_⟩
  have hchar : xorPrefix (charPrefix B n) = charPrefix (symmDiff A B) n := by
    refine List.ext_getElem (by simp [xorPrefix]) fun j hj₁ hj₂ => ?_
    have hjn : j < n := by simpa [length_charPrefix] using hj₂
    simp only [xorPrefix, length_charPrefix, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp [hjn]), Bool.eq_iff_iff,
      getElem_charPrefix_eq_true_iff]
    simp only [Set.mem_symmDiff]
    have hb_iff : (charPrefix B n)[j]'(by simp [hjn]) = true ↔ stdWord j ∈ B :=
      getElem_charPrefix_eq_true_iff _
    by_cases h1 : stdWord j ∈ A <;> by_cases h2 : stdWord j ∈ B
    · have hg : gA (stdWord j) = true := (hgA_iff _).mp h1
      have hcb : (charPrefix B n)[j]'(by simp [hjn]) = true := hb_iff.mpr h2
      simp [hg, hcb, h1, h2]
    · have hg : gA (stdWord j) = true := (hgA_iff _).mp h1
      have hcb : (charPrefix B n)[j]'(by simp [hjn]) = false :=
        Bool.eq_false_iff.mpr fun h => h2 (hb_iff.mp h)
      simp [hg, hcb, h1, h2]
    · have hg : gA (stdWord j) = false := Bool.eq_false_iff.mpr fun h => h1 ((hgA_iff _).mpr h)
      have hcb : (charPrefix B n)[j]'(by simp [hjn]) = true := hb_iff.mpr h2
      simp [hg, hcb, h1, h2]
    · have hg : gA (stdWord j) = false := Bool.eq_false_iff.mpr fun h => h1 ((hgA_iff _).mpr h)
      have hcb : (charPrefix B n)[j]'(by simp [hjn]) = false :=
        Bool.eq_false_iff.mpr fun h => h2 (hb_iff.mp h)
      simp [hg, hcb, h1, h2]
  simpa [d', hchar] using hn

/-- `EXP` is closed under symmetric difference. -/
theorem symmDiff_mem_EXP {A B : Set (List Bool)} (hA : A ∈ EXP encBits) (hB : B ∈ EXP encBits) :
    symmDiff A B ∈ EXP encBits := by
  obtain ⟨kA, hAk⟩ := mem_EXP_iff.mp hA
  obtain ⟨kB, hBk⟩ := mem_EXP_iff.mp hB
  obtain ⟨gA, hgA, hO_A⟩ := exists_computableInO_of_mem_DTIME hAk
  obtain ⟨gB, hgB, hO_B⟩ := exists_computableInO_of_mem_DTIME hBk
  have hxor : ComputableInPolyTime (fun p : Bool × Bool => xor p.1 p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  obtain ⟨dx, _, hdx⟩ := hxor.exists_degree
  have hcomp := hdx.inO.comp (hO_A.prod hO_B)
  set K := max kA kB
  have hmem : {w | xor (gA w) (gB w) = true} ∈
      DTIME encBits (fun n => 2 ^ (n ^ K + 10 + 4 * dx)) := by
    refine setOf_mem_DTIME_of_computableInO hcomp fun w => ?_
    set n := w.length
    have h1 : 2 ^ n ^ kA ≤ 2 * 2 ^ n ^ K := by
      rw [← pow_succ']
      refine Nat.pow_le_pow_right two_pos ?_
      rcases eq_or_ne n 0 with hn0 | hn
      · rw [hn0]; cases kA <;> simp
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (le_max_left _ _)).trans
          (Nat.le_succ _)
    have h2 : 2 ^ n ^ kB ≤ 2 * 2 ^ n ^ K := by
      rw [← pow_succ']
      refine Nat.pow_le_pow_right two_pos ?_
      rcases eq_or_ne n 0 with hn0 | hn
      · rw [hn0]; cases kB <;> simp
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (le_max_right _ _)).trans
          (Nat.le_succ _)
    have h3 : (2 * 1 + 1 + 1 + 1) ^ dx ≤ 2 ^ (3 * dx) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num : 2 * 1 + 1 + 1 + 1 ≤ 2 ^ 3) dx
    simp only [length_encPair, encBool_apply, List.length_singleton, encBits_apply]
    change 2 ^ n ^ kA + 2 ^ n ^ kB + (2 * 1 + 1 + 1 + 1) ^ dx ≤ 2 ^ (n ^ K + 10 + 4 * dx)
    have hpos : 1 ≤ 2 ^ n ^ K := Nat.one_le_two_pow
    have hpow : 2 ^ (n ^ K + 10 + 4 * dx) = 2 ^ n ^ K * 2 ^ 10 * 2 ^ (4 * dx) := by
      rw [pow_add, pow_add]
    have h3dx : 2 ^ (3 * dx) ≤ 2 ^ (4 * dx) := Nat.pow_le_pow_right two_pos (by omega)
    have h4dx : 1 ≤ 2 ^ (4 * dx) := Nat.one_le_two_pow
    nlinarith
  have hEXP : {w | xor (gA w) (gB w) = true} ∈ EXP encBits :=
    DTIME_two_pow_subset_EXP (by fun_prop) hmem
  convert hEXP using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_symmDiff]
  by_cases ha : w ∈ A <;> by_cases hb : w ∈ B
  · simp [(hgA w).mp ha, (hgB w).mp hb, ha, hb]
  · simp [(hgA w).mp ha, Bool.eq_false_iff.mpr fun h => hb ((hgB w).mpr h), ha, hb]
  · simp [Bool.eq_false_iff.mpr fun h => ha ((hgA w).mpr h), (hgB w).mp hb, ha, hb]
  · simp [Bool.eq_false_iff.mpr fun h => ha ((hgA w).mpr h),
      Bool.eq_false_iff.mpr fun h => hb ((hgB w).mpr h), ha, hb]

/-- **Regan–Sivakumar–Cai / Lutz characterization** (``):
for any class `X ⊆ EXP` closed under finite union and finite intersection,
`X = EXP ↔ μ(X | EXP) = 1`.
-/
theorem eq_EXP_iff_hasMeasureOneInEXP_of_closed {X : Set (Set (List Bool))}
    (hX_sub : X ⊆ EXP encBits)
    (hX_union : ∀ A ∈ X, ∀ B ∈ X, A ∪ B ∈ X)
    (hX_inter : ∀ A ∈ X, ∀ B ∈ X, A ∩ B ∈ X) :
    X = EXP encBits ↔ HasMeasureOneInEXP X := by
  constructor
  · rintro rfl
    rw [hasMeasureOneInEXP_iff, hasMeasureZeroInEXP_iff, Set.compl_inter_self]
    exact ⟨fun _ => ((0 : ℕ) : ℝ), isP2Martingale_of_isPMartingale (isPMartingale_const 0),
      Set.empty_subset _⟩
  · intro h1
    refine Set.Subset.antisymm hX_sub fun A hA => ?_
    have hY0 : HasP2MeasureZero (Xᶜ ∩ EXP encBits) := h1
    have hY1 : HasP2MeasureZero {B | Bᶜ ∈ Xᶜ ∩ EXP encBits} := hY0.preimage_compl
    have hY2 : HasP2MeasureZero {B | symmDiff A B ∈ Xᶜ ∩ EXP encBits} := hY0.preimage_symmDiff hA
    have hY3 : HasP2MeasureZero {B | symmDiff A Bᶜ ∈ Xᶜ ∩ EXP encBits} := hY2.preimage_compl
    have hU : HasP2MeasureZero ((Xᶜ ∩ EXP encBits) ∪ {B | Bᶜ ∈ Xᶜ ∩ EXP encBits} ∪
        {B | symmDiff A B ∈ Xᶜ ∩ EXP encBits} ∪ {B | symmDiff A Bᶜ ∈ Xᶜ ∩ EXP encBits}) :=
      ((hY0.union hY1).union hY2).union hY3
    have hex : ∃ B ∈ EXP encBits,
        B ∈ X ∧ Bᶜ ∈ X ∧ symmDiff A B ∈ X ∧ symmDiff A Bᶜ ∈ X := by
      by_contra hall
      push Not at hall
      refine not_hasP2MeasureZero_EXP (hU.mono fun B hB => ?_)
      by_cases h1 : B ∈ X
      · by_cases h2 : Bᶜ ∈ X
        · by_cases h3 : symmDiff A B ∈ X
          · have h4 : symmDiff A Bᶜ ∉ X := hall B hB h1 h2 h3
            exact Or.inr ⟨h4, symmDiff_mem_EXP hA (compl_mem_EXP hB)⟩
          · exact Or.inl (Or.inr ⟨h3, symmDiff_mem_EXP hA hB⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨h2, compl_mem_EXP hB⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨h1, hB⟩))
    obtain ⟨B, -, hBX, hBcX, hABX, hABcX⟩ := hex
    have hid : A = (B ∩ symmDiff A Bᶜ) ∪ (symmDiff A B ∩ Bᶜ) := by
      ext x
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [Set.mem_symmDiff, hxA, hxB]
    rw [hid]
    exact hX_union _ (hX_inter _ hBX _ hABcX) _ (hX_inter _ hABX _ hBcX)

/-! ### Closure and `EXP`-containment for `NP ∩ coNP`, `UP ∩ coUP`, and `FewP` -/

theorem NP_inter_coNP_subset_EXP : NP encBits ∩ coNP encBits ⊆ EXP encBits :=
  Set.inter_subset_left.trans NP_subset_EXP

theorem UP_inter_coUP_subset_EXP : UP encBits ∩ coUP encBits ⊆ EXP encBits :=
  Set.inter_subset_left.trans (UP_subset_NP.trans NP_subset_EXP)

theorem FewP_subset_EXP : FewP encBits ⊆ EXP encBits :=
  FewP_subset_NP.trans NP_subset_EXP

theorem union_mem_NP_inter_coNP {A B : Set (List Bool)}
    (hA : A ∈ NP encBits ∩ coNP encBits) (hB : B ∈ NP encBits ∩ coNP encBits) :
    A ∪ B ∈ NP encBits ∩ coNP encBits :=
  ⟨union_mem_NP hA.1 hB.1, union_mem_coNP hA.2 hB.2⟩

theorem inter_mem_NP_inter_coNP {A B : Set (List Bool)}
    (hA : A ∈ NP encBits ∩ coNP encBits) (hB : B ∈ NP encBits ∩ coNP encBits) :
    A ∩ B ∈ NP encBits ∩ coNP encBits :=
  ⟨inter_mem_NP hA.1 hB.1, inter_mem_coNP hA.2 hB.2⟩

theorem inter_mem_UP {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ UP enc) (hB : B ∈ UP enc) : A ∩ B ∈ UP enc := by
  obtain ⟨f, hf, hfle, hfA⟩ := hA
  obtain ⟨g, hg, hgle, hgB⟩ := hB
  refine ⟨f * g, SharpP.mul_mem hf hg, fun a => by simpa using Nat.mul_le_mul (hfle a) (hgle a),
    fun a => ?_⟩
  simp only [Set.mem_inter_iff, Pi.mul_apply, hfA a, hgB a]
  have := hfle a; have := hgle a
  constructor
  · rintro ⟨h1, h2⟩; simp [h1, h2]
  · intro h; exact ⟨by nlinarith, by nlinarith⟩

theorem union_mem_UP_inter_coUP {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ UP enc ∩ coUP enc) (hB : B ∈ UP enc ∩ coUP enc) :
    A ∪ B ∈ UP enc ∩ coUP enc := by
  refine ⟨?_, ?_⟩
  · obtain ⟨fA, hfA, hfAle, hfAiff⟩ := hA.1
    obtain ⟨fAc, hfAc, hfAcle, hfAciff⟩ := hA.2
    obtain ⟨fB, hfB, hfBle, hfBiff⟩ := hB.1
    refine ⟨fA + fAc * fB, SharpP.add_mem hfA (SharpP.mul_mem hfAc hfB), fun a => ?_, fun a => ?_⟩
    · simp only [Pi.add_apply, Pi.mul_apply]
      by_cases ha : a ∈ A
      · have h1 : fA a = 1 := (hfAiff a).mp ha
        have h2 : fAc a = 0 := by
          have := hfAcle a; have hnot : fAc a ≠ 1 := fun h => ((hfAciff a).mpr h) ha; omega
        simp [h1, h2]
      · have h1 : fA a = 0 := by
          have := hfAle a; have hnot : fA a ≠ 1 := fun h => ha ((hfAiff a).mpr h); omega
        have h2 : fAc a = 1 := (hfAciff a).mp ha
        have h3 := hfBle a
        simp [h1, h2, h3]
    · simp only [Set.mem_union, Pi.add_apply, Pi.mul_apply]
      by_cases ha : a ∈ A
      · have h1 : fA a = 1 := (hfAiff a).mp ha
        have h2 : fAc a = 0 := by
          have := hfAcle a; have hnot : fAc a ≠ 1 := fun h => ((hfAciff a).mpr h) ha; omega
        simp [ha, h1, h2]
      · have h1 : fA a = 0 := by
          have := hfAle a; have hnot : fA a ≠ 1 := fun h => ha ((hfAiff a).mpr h); omega
        have h2 : fAc a = 1 := (hfAciff a).mp ha
        simp [ha, h1, h2, hfBiff a]
  · change (A ∪ B)ᶜ ∈ UP enc
    rw [Set.compl_union]
    exact inter_mem_UP hA.2 hB.2

theorem inter_mem_UP_inter_coUP {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ UP enc ∩ coUP enc) (hB : B ∈ UP enc ∩ coUP enc) :
    A ∩ B ∈ UP enc ∩ coUP enc := by
  refine ⟨inter_mem_UP hA.1 hB.1, ?_⟩
  change (A ∩ B)ᶜ ∈ UP enc
  rw [Set.compl_inter]
  exact (union_mem_UP_inter_coUP ⟨hA.2, by simpa using hA.1⟩ ⟨hB.2, by simpa using hB.1⟩).1

end CslibFrontier.Computability.Complexity.Classes.Measure
