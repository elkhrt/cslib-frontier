module

public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.UniformNat
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Modular Reduction of Uniform Discrete Distributions

Exact counting formulas and probability bounds for reducing a uniform index on `Fin M` (or the
leading `w` bits of a uniform binary word in `Cslib.BitString.uniformList`) modulo a positive
integer `R`.

When `R ∣ M`, modular reduction is exactly uniform with point probability `1 / R`. When `R ∤ M`,
residues `0 ≤ m < M % R` occur with strictly elevated probability `(M / R + 1) / M > 1 / R`,
while every residue satisfies the sharp universal upper bound `⌈M / R⌉ / M ≤ 1 / R + 1 / M`.
Independent `n`-fold products obey the corresponding `(⌈M / R⌉ / M)^n` bound.

## Main definitions

* `CslibFrontier.Probability.modResidueCount`: exact cardinality of `{i : Fin M | i.val % R = m}`.
* `CslibFrontier.Probability.ceilDiv`: ceiling quotient `⌈M / R⌉ = (M + R - 1) / R`.

## Main results

* `CslibFrontier.Probability.card_filter_val_mod_eq`: exact residue fiber cardinality in `Fin M`.
* `CslibFrontier.Probability.toOuterMeasure_uniformOfFintype_mod_eq`: exact residue probability
  for a uniform draw on `Fin M`.
* `CslibFrontier.Probability.toOuterMeasure_uniformOfFintype_mod_le`: sharp upper bound
  `⌈M / R⌉ / M` for any residue target.
* `CslibFrontier.Probability.toOuterMeasure_uniformOfFintype_mod_eq_inv_of_dvd`: exact uniformity
  `1 / R` whenever `R ∣ M`.
* `CslibFrontier.Probability.toOuterMeasure_uniformOfFintype_mod_zero_gt_inv`: strict modulo bias
  at residue `0` whenever `¬ R ∣ M`.
* `CslibFrontier.Probability.ceilDiv_div_le_inv_add_inv`: additive bias bound
  `⌈M / R⌉ / M ≤ 1 / R + 1 / M`.
* `CslibFrontier.Probability.ceilDiv_two_pow_div_lt_one`: strict `< 1` contraction for `1 ≤ w`
  and `2 ≤ R`.
* `CslibFrontier.Probability.toOuterMeasure_uniformList_take_binaryValue_mod_le`: modular
  reduction bound on the big-endian integer prefix of a uniform bit string.
* `CslibFrontier.Probability.toOuterMeasure_uniformOfFintype_pi_mod_le`: independent `n`-fold
  product bound `(⌈M / R⌉ / M)^n`.
-/

public section

namespace CslibFrontier.Probability

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

/-- Exact number of residues in `Fin M` congruent to `m` modulo `R` (for `m < R`). -/
@[expose]
def modResidueCount (M R m : ℕ) : ℕ :=
  M / R + if m < M % R then 1 else 0

/-- Ceiling quotient `⌈M / R⌉ = (M + R - 1) / R`. -/
@[expose]
def ceilDiv (M R : ℕ) : ℕ :=
  (M + R - 1) / R

/-- For `0 < R`, `ceilDiv M R` equals `M / R + 1` if `0 < M % R` and `M / R` otherwise. -/
theorem ceilDiv_eq_div_add_ite {M R : ℕ} (hR : 0 < R) :
    ceilDiv M R = M / R + if 0 < M % R then 1 else 0 := by
  unfold ceilDiv
  have hdiv : M = R * (M / R) + M % R := (Nat.div_add_mod M R).symm
  have hmod : M % R < R := Nat.mod_lt M hR
  by_cases hm : M % R = 0
  · simp only [hm, lt_self_iff_false, ↓reduceIte, add_zero]
    have h1 : M + R - 1 = R * (M / R) + (R - 1) := by omega
    rw [h1, Nat.mul_add_div hR, Nat.div_eq_of_lt (by omega : R - 1 < R), add_zero]
  · have hmpos : 0 < M % R := Nat.pos_of_ne_zero hm
    simp only [hmpos, ↓reduceIte]
    have h1 : M + R - 1 = R * (M / R + 1) + (M % R - 1) := by
      have : R * (M / R + 1) = R * (M / R) + R := Nat.mul_succ R (M / R)
      omega
    rw [h1, Nat.mul_add_div hR, Nat.div_eq_of_lt (by omega : M % R - 1 < R), add_zero]

/-- `modResidueCount M R m ≤ ceilDiv M R` for all `0 < R`. -/
theorem modResidueCount_le_ceilDiv {M R m : ℕ} (hR : 0 < R) :
    modResidueCount M R m ≤ ceilDiv M R := by
  rw [modResidueCount, ceilDiv_eq_div_add_ite hR]
  split_ifs <;> omega

/-- When `R ∣ M`, `ceilDiv M R = M / R`. -/
theorem ceilDiv_eq_div_of_dvd {M R : ℕ} (hR : 0 < R) (hdvd : R ∣ M) :
    ceilDiv M R = M / R := by
  rw [ceilDiv_eq_div_add_ite hR, Nat.mod_eq_zero_of_dvd hdvd]
  simp

/-- Exact count of `i : Fin M` with `i.val % R = m` for `m < R`. -/
theorem card_filter_val_mod_eq (M R m : ℕ) (hm : m < R) :
    (Finset.univ.filter fun i : Fin M => i.val % R = m).card = modResidueCount M R m := by
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le m) hm
  have hdiv : M = R * (M / R) + M % R := (Nat.div_add_mod M R).symm
  have hmod : M % R < R := Nat.mod_lt M hR
  let e : {i : Fin M // i.val % R = m} ≃ Fin (modResidueCount M R m) :=
    { toFun := fun ⟨i, hi⟩ =>
        ⟨i.val / R, by
          have hq : R * (i.val / R) + m = i.val := by
            rw [← hi]; exact Nat.div_add_mod i.val R
          have hlt : R * (i.val / R) + m < R * (M / R) + M % R := by omega
          dsimp only [modResidueCount]
          split_ifs with hltm
          · by_contra hge
            have hge' : M / R + 1 ≤ i.val / R := by omega
            have hmul : R * (M / R + 1) ≤ R * (i.val / R) := Nat.mul_le_mul_left R hge'
            have hsucc : R * (M / R + 1) = R * (M / R) + R := Nat.mul_succ R (M / R)
            omega
          · by_contra hge
            have hge' : M / R ≤ i.val / R := by omega
            have hmul : R * (M / R) ≤ R * (i.val / R) := Nat.mul_le_mul_left R hge'
            omega⟩
      invFun := fun q =>
        ⟨⟨R * q.val + m, by
          have hq := q.isLt
          dsimp only [modResidueCount] at hq
          split_ifs at hq with hltm
          · have hle : q.val ≤ M / R := by omega
            have hmul : R * q.val ≤ R * (M / R) := Nat.mul_le_mul_left R hle
            omega
          · have hle : q.val + 1 ≤ M / R := by omega
            have hmul : R * (q.val + 1) ≤ R * (M / R) := Nat.mul_le_mul_left R hle
            have hsucc : R * (q.val + 1) = R * q.val + R := Nat.mul_succ R q.val
            omega⟩, by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hm]⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Subtype.ext
        apply Fin.ext
        dsimp only
        rw [← hi]
        exact Nat.div_add_mod i.val R
      right_inv := fun q => by
        apply Fin.ext
        dsimp only
        rw [Nat.mul_add_div hR, Nat.div_eq_of_lt hm, add_zero] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

/-- Exact outer-measure probability that a uniform index `i : Fin M` satisfies `i.val % R = m`
for `m < R`. -/
theorem toOuterMeasure_uniformOfFintype_mod_eq {M R m : ℕ} [NeZero M] (hm : m < R) :
    (PMF.uniformOfFintype (Fin M)).toOuterMeasure {i : Fin M | i.val % R = m} =
      (modResidueCount M R m : ℝ≥0∞) / M := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin, div_eq_mul_inv]
  simp only [Set.mem_ofPred_eq, card_filter_val_mod_eq M R m hm]

/-- Sharp upper bound for modular reduction of a uniform `Fin M` value modulo `R > 0`. -/
theorem toOuterMeasure_uniformOfFintype_mod_le {M R m : ℕ} [NeZero M] (hR : 0 < R) :
    (PMF.uniformOfFintype (Fin M)).toOuterMeasure {i : Fin M | i.val % R = m} ≤
      (ceilDiv M R : ℝ≥0∞) / M := by
  by_cases hm : m < R
  · rw [toOuterMeasure_uniformOfFintype_mod_eq hm]
    gcongr
    exact_mod_cast modResidueCount_le_ceilDiv hR
  · have hempty : {i : Fin M | i.val % R = m} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hlt := Nat.mod_lt i.val hR
      omega
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

/-- Exact uniformity `(1 / R)` holds when `R ∣ M`. -/
theorem toOuterMeasure_uniformOfFintype_mod_eq_inv_of_dvd {M R m : ℕ} [NeZero M]
    (hR : 0 < R) (hm : m < R) (hdvd : R ∣ M) :
    (PMF.uniformOfFintype (Fin M)).toOuterMeasure {i : Fin M | i.val % R = m} =
      (1 : ℝ≥0∞) / R := by
  rw [toOuterMeasure_uniformOfFintype_mod_eq hm]
  simp only [modResidueCount, Nat.mod_eq_zero_of_dvd hdvd, Nat.not_lt_zero, ↓reduceIte, add_zero]
  obtain ⟨k, hk⟩ := hdvd
  have hMpos : 0 < M := NeZero.pos M
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hdiv : M / R = k := by rw [hk, Nat.mul_div_cancel_left k hR]
  rw [hdiv, hk, Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hR.ne')) (Or.inl (ENNReal.natCast_ne_top R)),
    mul_comm (R : ℝ≥0∞)⁻¹, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hkpos.ne') (ENNReal.natCast_ne_top k),
    one_mul, one_div]

/-- Strict modulo bias: whenever `R` does not divide `M`, residue `0` occurs with probability
strictly greater than `1 / R` under `PMF.uniformOfFintype (Fin M)`. -/
theorem toOuterMeasure_uniformOfFintype_mod_zero_gt_inv {M R : ℕ} [NeZero M]
    (hR : 0 < R) (hndvd : ¬ R ∣ M) :
    (1 : ℝ≥0∞) / R <
      (PMF.uniformOfFintype (Fin M)).toOuterMeasure {i : Fin M | i.val % R = 0} := by
  rw [toOuterMeasure_uniformOfFintype_mod_eq hR]
  have hmpos : 0 < M % R := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hmod : M % R < R := Nat.mod_lt M hR
  have hMpos : 0 < M := NeZero.pos M
  have hdiv : M = R * (M / R) + M % R := (Nat.div_add_mod M R).symm
  have hstrict : M < (M / R + 1) * R := by
    have : (M / R + 1) * R = R * (M / R) + R := by ring
    omega
  simp only [modResidueCount, hmpos, ↓reduceIte]
  rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr hR.ne'))
    (Or.inl (ENNReal.natCast_ne_top R))]
  rw [show ((M / R + 1 : ℕ) : ℝ≥0∞) / M * R = ((M / R + 1 : ℕ) : ℝ≥0∞) * R / M by
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]]
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr hMpos.ne'))
    (Or.inl (ENNReal.natCast_ne_top M)), one_mul]
  exact_mod_cast hstrict

/-- Additive bias bound: for `0 < R ≤ M`, `⌈M / R⌉ / M ≤ 1 / R + 1 / M` in `ℝ≥0`. -/
theorem ceilDiv_div_le_inv_add_inv {M R : ℕ} (hR : 0 < R) (hRM : R ≤ M) :
    ((ceilDiv M R : ℕ) : ℝ≥0) / M ≤ (1 : ℝ≥0) / R + 1 / M := by
  have hM : 0 < M := lt_of_lt_of_le hR hRM
  have hceil : ceilDiv M R ≤ M / R + 1 := by
    rw [ceilDiv_eq_div_add_ite hR]
    split_ifs <;> omega
  have hmul : R * (M / R) ≤ M := Nat.mul_div_le M R
  have hnat : R * ceilDiv M R ≤ M + R := by
    calc
      R * ceilDiv M R ≤ R * (M / R + 1) := Nat.mul_le_mul_left R hceil
      _ = R * (M / R) + R := Nat.mul_succ R (M / R)
      _ ≤ M + R := Nat.add_le_add_right hmul R
  have hcast : ((R : ℝ≥0) * (ceilDiv M R : ℝ≥0)) ≤ (M : ℝ≥0) + R := by
    exact_mod_cast hnat
  have hRne : (R : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hMne : (M : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  calc
    ((ceilDiv M R : ℕ) : ℝ≥0) / M
        = ((R : ℝ≥0) * (ceilDiv M R : ℝ≥0)) / ((R : ℝ≥0) * M) := by
          rw [mul_div_mul_left _ _ hRne]
    _ ≤ ((M : ℝ≥0) + R) / ((R : ℝ≥0) * M) := by gcongr
    _ = (M : ℝ≥0) / ((R : ℝ≥0) * M) + (R : ℝ≥0) / ((R : ℝ≥0) * M) := add_div _ _ _
    _ = (1 : ℝ≥0) / R + 1 / M := by
          have h1 : (M : ℝ≥0) / ((R : ℝ≥0) * M) = (1 : ℝ≥0) / R := by
            rw [mul_comm, div_mul_eq_div_div, div_self hMne]
          have h2 : (R : ℝ≥0) / ((R : ℝ≥0) * M) = (1 : ℝ≥0) / M := by
            rw [div_mul_eq_div_div, div_self hRne]
          rw [h1, h2]

/-- Whenever `1 ≤ w` and `2 ≤ R`, the maximum residue probability `⌈2^w / R⌉ / 2^w` is strictly
less than `1`. -/
theorem ceilDiv_two_pow_div_lt_one {w R : ℕ} (hw : 1 ≤ w) (hR : 2 ≤ R) :
    ((ceilDiv (2 ^ w) R : ℕ) : ℝ≥0) / (2 ^ w : ℝ≥0) < 1 := by
  have hRpos : 0 < R := by omega
  have h2w : 2 ≤ 2 ^ w := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hlt : ceilDiv (2 ^ w) R < 2 ^ w := by
    unfold ceilDiv
    rw [Nat.div_lt_iff_lt_mul hRpos]
    have h1 : 1 ≤ R - 1 := by omega
    have h2 : (R - 1) * 2 ≤ (R - 1) * 2 ^ w := Nat.mul_le_mul_left (R - 1) h2w
    have h3 : 2 ^ w * R = 2 ^ w + (R - 1) * 2 ^ w := by
      cases R with
      | zero => omega
      | succ r =>
        simp only [Nat.add_sub_cancel, Nat.mul_succ]
        ring
    omega
  rw [div_lt_one (by positivity : (0 : ℝ≥0) < (2 ^ w : ℝ≥0))]
  exact_mod_cast hlt

/-- Taking the leading `w` bits of a uniform `outW`-bit word (`w ≤ outW`), decoding in big-endian
binary, and reducing modulo `R > 0` hits any target residue with probability at most
`⌈2^w / R⌉ / 2^w`. -/
theorem toOuterMeasure_uniformList_take_binaryValue_mod_le {w outW R : ℕ}
    (hw : w ≤ outW) (hR : 0 < R) (target : ℕ) :
    (Cslib.BitString.uniformList outW).toOuterMeasure
        {tag : List Bool | Cslib.BitString.binaryValue (tag.take w) % R = target} ≤
      (ceilDiv (2 ^ w) R : ℝ≥0∞) / 2 ^ w := by
  have hpre :
      (Cslib.BitString.uniformList outW).toOuterMeasure
        {tag : List Bool | Cslib.BitString.binaryValue (tag.take w) % R = target} =
      ((Cslib.BitString.uniformList outW).map
        (Cslib.BitString.binaryValue ∘ List.take w)).toOuterMeasure
          {v : ℕ | v % R = target} := by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hpre]
  have hmap :
      (Cslib.BitString.uniformList outW).map
        (Cslib.BitString.binaryValue ∘ List.take w) =
      (PMF.uniformOfFintype (Fin (2 ^ w))).map Fin.val := by
    rw [← PMF.map_comp, Cslib.BitString.uniformList_take hw,
      Cslib.BitString.uniformList_binaryValue w]
  rw [hmap, PMF.toOuterMeasure_map_apply]
  have hpre2 : Fin.val ⁻¹' {v : ℕ | v % R = target} = {i : Fin (2 ^ w) | i.val % R = target} := rfl
  rw [hpre2]
  have hbound := toOuterMeasure_uniformOfFintype_mod_le (M := 2 ^ w) (R := R) (m := target) hR
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hbound

/-- Independent `n`-fold product bound for uniform modular reduction on `Fin M`: matching an
arbitrary target tuple `target : Fin n → ℕ` across `n` independent uniform coordinates occurs with
probability at most `(⌈M / R⌉ / M)^n`. -/
theorem toOuterMeasure_uniformOfFintype_pi_mod_le {M R : ℕ} [NeZero M] (hR : 0 < R)
    (n : ℕ) (target : Fin n → ℕ) :
    (PMF.uniformOfFintype (Fin n → Fin M)).toOuterMeasure
        {raws : Fin n → Fin M | ∀ k : Fin n, (raws k).val % R = target k} ≤
      ((ceilDiv M R : ℝ≥0∞) / M) ^ n := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype, Fintype.card_pi]
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have hset :
      (Finset.univ.filter fun raws : Fin n → Fin M =>
        raws ∈ {raws : Fin n → Fin M | ∀ k : Fin n, (raws k).val % R = target k}) =
      Fintype.piFinset (fun k : Fin n =>
        Finset.univ.filter fun r : Fin M => r.val % R = target k) := by
    ext raws
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset]
  have hprod :
      (∏ k : Fin n, (Finset.univ.filter fun r : Fin M => r.val % R = target k).card) ≤
        (ceilDiv M R) ^ n := by
    calc
      (∏ k : Fin n, (Finset.univ.filter fun r : Fin M => r.val % R = target k).card)
          ≤ ∏ _k : Fin n, ceilDiv M R := by
            refine Finset.prod_le_prod fun k _ => ?_
            by_cases hlt : target k < R
            · rw [card_filter_val_mod_eq M R (target k) hlt]
              exact modResidueCount_le_ceilDiv hR
            · have hempty :
                  (Finset.univ.filter fun r : Fin M => r.val % R = target k) = ∅ := by
                ext r
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false]
                have hlt' := Nat.mod_lt r.val hR
                omega
              rw [hempty, Finset.card_empty]
              exact Nat.zero_le _
      _ = (ceilDiv M R) ^ n := by simp
  have hMpos : 0 < M := NeZero.pos M
  calc
    (((∏ k : Fin n,
          (Finset.univ.filter fun r : Fin M => r.val % R = target k).card : ℕ) : ℝ≥0∞) *
        ((M ^ n : ℕ) : ℝ≥0∞)⁻¹)
        ≤ ((ceilDiv M R ^ n : ℕ) : ℝ≥0∞) * ((M ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
          gcongr
    _ = ((ceilDiv M R : ℝ≥0∞) / M) ^ n := by
          rw [Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

end CslibFrontier.Probability
