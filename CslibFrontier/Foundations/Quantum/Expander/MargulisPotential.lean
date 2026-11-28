module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced-Residue Potential Bound for Gabber–Galil Shears on `ZMod m × ZMod m`

Proves the pointwise cosine-weighted potential inequality `≤ 199 / 25` on nonzero points of
`ZMod m × ZMod m` for the four Gabber–Galil shear maps `(u, v) ↦ (u, v ± 2u)` and
`(u, v) ↦ (u ± 2v, v)` using balanced residues in `(-m/2, m/2]` and asymmetric weights in
`{5/7, 1, 7/5}`, together with the weighted quadratic-form pairing bound.

## Main definitions

* `CslibFrontier.Foundations.Quantum.Expander.qBalRes`: balanced residue in `(-m/2, m/2]`.
* `CslibFrontier.Foundations.Quantum.Expander.qWt`: asymmetric potential weight in `{5/7, 1, 7/5}`.

## Main results

* `CslibFrontier.Foundations.Quantum.Expander.qPot_pair_sum_le`: pointwise cosine-weighted shear
  potential bound `≤ 199 / 25` on `(ZMod m × ZMod m) \ {(0, 0)}`.
* `CslibFrontier.Foundations.Quantum.Expander.sum_pair_qWt_norm_le`: weighted quadratic-form
  pairing inequality over permutations of `ZMod m × ZMod m`.
-/

public section

namespace CslibFrontier.Foundations.Quantum.Expander

open Finset

/-- Balanced residue representative of `u : ZMod m` in `(-m/2, m/2]`. -/
@[expose] def qBalRes (m : ℕ) (u : ZMod m) : ℤ :=
  if 2 * u.val ≤ m then (u.val : ℤ) else (u.val : ℤ) - m

private theorem qBalRes_abs_le {m : ℕ} [NeZero m] (u : ZMod m) :
    2 * |qBalRes m u| ≤ (m : ℤ) := by
  have hlt : (u.val : ℤ) < m := Int.ofNat_lt.mpr (ZMod.val_lt u)
  have h0 : (0 : ℤ) ≤ u.val := Int.natCast_nonneg _
  dsimp [qBalRes]
  split_ifs with h
  · rw [abs_of_nonneg h0]; omega
  · rw [abs_of_neg (by omega)]; omega

private theorem qBalRes_eq_zero_iff {m : ℕ} [NeZero m] (u : ZMod m) :
    qBalRes m u = 0 ↔ u = 0 := by
  have hlt : (u.val : ℤ) < m := Int.ofNat_lt.mpr (ZMod.val_lt u)
  dsimp [qBalRes]
  split_ifs with h
  · rw [← ZMod.val_eq_zero]; omega
  · constructor <;> intro hu
    · omega
    · subst hu; simp at h

private theorem qBalRes_mod_eq {m : ℕ} [NeZero m] (u : ZMod m) :
    ((qBalRes m u : ℤ) : ZMod m) = u := by
  dsimp [qBalRes]; split_ifs <;> simp

private theorem qBalRes_abs_intCast_eq {m : ℕ} [NeZero m] {z : ℤ} (hz : |z| ≤ (m : ℤ)) :
    |qBalRes m (z : ZMod m)| = if 2 * |z| ≤ (m : ℤ) then |z| else (m : ℤ) - |z| := by
  have hm_pos : (0 : ℤ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  by_cases hzm : |z| = (m : ℤ)
  · have hz_mod : (z : ZMod m) = 0 := by
      rcases eq_or_eq_neg_of_abs_eq hzm with rfl | rfl <;> simp
    rw [hz_mod, show qBalRes m 0 = 0 by simp [qBalRes], abs_zero, hzm]
    split_ifs <;> omega
  · have hz_lt : |z| < (m : ℤ) := lt_of_le_of_ne hz hzm
    by_cases hz0 : 0 ≤ z
    · have htoNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
      have hz_lt' : z < m := lt_of_le_of_lt (le_abs_self z) hz_lt
      have hlt_nat : z.toNat < m := by omega
      have hnat : (z : ZMod m) = (z.toNat : ZMod m) := by rw [← Int.cast_natCast, htoNat]
      have hval : ((z : ZMod m).val : ℤ) = z := by
        rw [hnat, ZMod.val_natCast_of_lt hlt_nat, htoNat]
      dsimp [qBalRes]
      by_cases h1 : 2 * (z : ZMod m).val ≤ m <;> by_cases h2 : 2 * |z| ≤ (m : ℤ) <;>
        simp only [h1, h2, ↓reduceIte]
      · rw [hval]
      · zify at h1; rw [hval] at h1; rw [abs_of_nonneg hz0] at h2; omega
      · zify at h1; rw [hval] at h1; rw [abs_of_nonneg hz0] at h2; omega
      · rw [hval, abs_of_nonneg hz0, abs_of_neg (by rw [abs_of_nonneg hz0] at h2; omega)]; ring
    · have hz_neg_lt : -z < m := lt_of_le_of_lt (neg_le_abs z) hz_lt
      have h1 : ((m + z).toNat : ℤ) = (m : ℤ) + z := Int.toNat_of_nonneg (by omega)
      have hlt_nat : (m + z).toNat < m := by omega
      have hnat : (z : ZMod m) = ((m + z).toNat : ZMod m) := by
        rw [← Int.cast_natCast, h1, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add]
      have hval : ((z : ZMod m).val : ℤ) = m + z := by
        rw [hnat, ZMod.val_natCast_of_lt hlt_nat, h1]
      dsimp [qBalRes]
      by_cases h1' : 2 * (z : ZMod m).val ≤ m <;> by_cases h2' : 2 * |z| ≤ (m : ℤ) <;>
        simp only [h1', h2', ↓reduceIte]
      · zify at h1'; rw [hval] at h1'; rw [abs_of_neg (by omega)] at h2'
        rw [hval, abs_of_nonneg (by omega), abs_of_neg (by omega)]; omega
      · rw [hval, abs_of_nonneg (by omega), abs_of_neg (by omega)]; ring
      · rw [hval, show (m : ℤ) + z - m = z by ring]
      · zify at h1'; rw [hval] at h1'; rw [abs_of_neg (by omega)] at h2'; omega


private def qPot (m : ℕ) (p : ZMod m × ZMod m) : ℤ :=
  |qBalRes m p.1| + |qBalRes m p.2|

/-- Gabber–Galil asymmetric potential weight (`7/5`, `5/7`, or `1`) on `ZMod m × ZMod m`. -/
noncomputable def qWt (m : ℕ) (p q : ZMod m × ZMod m) : ℝ :=
  if qPot m q < qPot m p then 7 / 5
  else if qPot m p < qPot m q then 5 / 7
  else 1

private theorem qWt_pos (m : ℕ) (p q : ZMod m × ZMod m) : 0 < qWt m p q := by
  dsimp [qWt]; split_ifs <;> norm_num

private theorem qWt_mul_symm (m : ℕ) (p q : ZMod m × ZMod m) : qWt m p q * qWt m q p = 1 := by
  dsimp [qWt]; split_ifs with h1 h2 h3 <;> try omega
  all_goals norm_num

private theorem two_mul_le_qWt_sq (m : ℕ) (p q : ZMod m × ZMod m) (a b : ℝ) :
    2 * a * b ≤ qWt m p q * a ^ 2 + qWt m q p * b ^ 2 := by
  have hc : 0 < qWt m p q := qWt_pos m p q
  have hinv : qWt m q p = (qWt m p q)⁻¹ := by
    have hmul := qWt_mul_symm m p q
    field_simp [hc.ne'] at hmul ⊢; linarith
  rw [hinv]
  have hsq : 0 ≤ (Real.sqrt (qWt m p q) * a - Real.sqrt (qWt m p q)⁻¹ * b) ^ 2 := sq_nonneg _
  have hsqrt : Real.sqrt (qWt m p q) * Real.sqrt (qWt m p q)⁻¹ = 1 := by
    rw [← Real.sqrt_mul hc.le, mul_inv_cancel₀ hc.ne', Real.sqrt_one]
  have hexp :
      (Real.sqrt (qWt m p q) * a - Real.sqrt (qWt m p q)⁻¹ * b) ^ 2 =
        qWt m p q * a ^ 2 + (qWt m p q)⁻¹ * b ^ 2 - 2 * a * b := by
    calc (Real.sqrt (qWt m p q) * a - Real.sqrt (qWt m p q)⁻¹ * b) ^ 2
        = (Real.sqrt (qWt m p q)) ^ 2 * a ^ 2 + (Real.sqrt (qWt m p q)⁻¹) ^ 2 * b ^ 2 -
            2 * (Real.sqrt (qWt m p q) * Real.sqrt (qWt m p q)⁻¹) * a * b := by ring
      _ = qWt m p q * a ^ 2 + (qWt m p q)⁻¹ * b ^ 2 - 2 * a * b := by
            rw [Real.sq_sqrt hc.le, Real.sq_sqrt (inv_pos.mpr hc).le, hsqrt]; ring
  linarith

private theorem qWt_le_seven_fifths (m : ℕ) (p q : ZMod m × ZMod m) : qWt m p q ≤ 7 / 5 := by
  dsimp [qWt]; split_ifs <;> norm_num

private theorem qWt_le_one_of_le (m : ℕ) {p q : ZMod m × ZMod m} (h : qPot m p ≤ qPot m q) :
    qWt m p q ≤ 1 := by
  dsimp [qWt]; split_ifs <;> first | omega | norm_num

private theorem qWt_eq_five_sevenths_of_lt (m : ℕ) {p q : ZMod m × ZMod m}
    (h : qPot m p < qPot m q) : qWt m p q = 5 / 7 := by
  dsimp [qWt]; split_ifs <;> first | omega | rfl

/-- Pointwise Gabber–Galil cosine-weighted potential bound (`≤ 199/25`) on `(ZMod m)² \ {(0,0)}`. -/
theorem qPot_pair_sum_le {m : ℕ} [NeZero m] (u v : ZMod m) (hne : (u, v) ≠ (0, 0)) :
    2 * |Real.cos (Real.pi * (qBalRes m u : ℝ) / m)| *
        (qWt m (u, v) (u, v - 2 * u) + qWt m (u, v) (u, v + 2 * u)) +
      2 * |Real.cos (Real.pi * (qBalRes m v : ℝ) / m)| *
        (qWt m (u, v) (u - 2 * v, v) + qWt m (u, v) (u + 2 * v, v)) ≤ 199 / 25 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hpot_swap : ∀ u₁ v₁ u₂ v₂ : ZMod m,
      qWt m (v₁, u₁) (v₂, u₂) = qWt m (u₁, v₁) (u₂, v₂) := fun u₁ v₁ u₂ v₂ => by
    have hp1 : qPot m (v₁, u₁) = qPot m (u₁, v₁) := by dsimp [qPot]; ring
    have hq1 : qPot m (v₂, u₂) = qPot m (u₂, v₂) := by dsimp [qPot]; ring
    dsimp [qWt]; rw [hp1, hq1]
  have hsymm : ∀ (u₀ v₀ : ZMod m), (u₀, v₀) ≠ (0, 0) →
      |qBalRes m u₀| ≤ |qBalRes m v₀| →
      2 * |Real.cos (Real.pi * (qBalRes m u₀ : ℝ) / m)| *
          (qWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) + qWt m (u₀, v₀) (u₀, v₀ + 2 * u₀)) +
        2 * |Real.cos (Real.pi * (qBalRes m v₀ : ℝ) / m)| *
          (qWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) + qWt m (u₀, v₀) (u₀ + 2 * v₀, v₀)) ≤ 199 / 25 := by
    intro u₀ v₀ hne₀ hle_ab
    set a : ℤ := |qBalRes m u₀|
    set b : ℤ := |qBalRes m v₀|
    have ha0 : 0 ≤ a := abs_nonneg _
    have hb_pos : 0 < b := by
      have hv0 : v₀ ≠ 0 := by
        intro hv; subst hv
        have hb0 : b = 0 := by simp [b, qBalRes]
        have ha_eq : a = 0 := le_antisymm (hle_ab.trans_eq hb0) ha0
        exact hne₀ (Prod.ext ((qBalRes_eq_zero_iff u₀).mp (abs_eq_zero.mp ha_eq)) rfl)
      exact abs_pos.mpr (mt (qBalRes_eq_zero_iff v₀).mp hv0)
    have ha_half : 2 * a ≤ m := qBalRes_abs_le u₀
    have hb_half : 2 * b ≤ m := qBalRes_abs_le v₀
    have hcos_le1 : ∀ w : ZMod m, |Real.cos (Real.pi * (qBalRes m w : ℝ) / m)| ≤ 1 :=
      fun _ => Real.abs_cos_le_one _
    have hcos_quarter : ∀ w : ZMod m, (m : ℤ) ≤ 4 * |qBalRes m w| →
        |Real.cos (Real.pi * (qBalRes m w : ℝ) / m)| ≤ 1 / Real.sqrt 2 := by
      intro w hw
      have hw_half : 2 * |qBalRes m w| ≤ m := qBalRes_abs_le w
      have harg_lo : Real.pi / 4 ≤ Real.pi * (|qBalRes m w| : ℝ) / m := by
        have hwR : (m : ℝ) ≤ 4 * (|qBalRes m w| : ℝ) := by exact_mod_cast hw
        rw [le_div_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      have harg_hi : Real.pi * (|qBalRes m w| : ℝ) / m ≤ Real.pi / 2 := by
        have hwR : 2 * (|qBalRes m w| : ℝ) ≤ (m : ℝ) := by exact_mod_cast hw_half
        rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      have hcos_nonneg : 0 ≤ Real.cos (Real.pi * (|qBalRes m w| : ℝ) / m) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_hi⟩
      have hcos_le : Real.cos (Real.pi * (|qBalRes m w| : ℝ) / m) ≤ Real.cos (Real.pi / 4) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) harg_lo
      have habs_eq : |Real.cos (Real.pi * (qBalRes m w : ℝ) / m)| =
          Real.cos (Real.pi * (|qBalRes m w| : ℝ) / m) := by
        rw [← Real.cos_abs (Real.pi * (qBalRes m w : ℝ) / m)]
        have habs : |Real.pi * (qBalRes m w : ℝ) / m| = Real.pi * (|qBalRes m w| : ℝ) / m := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]
        rw [habs, abs_of_nonneg hcos_nonneg]
      have hrt : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
        rw [Real.cos_pi_div_four]
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]
      rw [habs_eq, ← hrt]; exact hcos_le
    have hsqrt2_le : Real.sqrt 2 ≤ 142 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hinv_sqrt2 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hs]; rw [Real.sq_sqrt (by norm_num)]
    have h1 := qWt_le_seven_fifths m (u₀, v₀) (u₀, v₀ - 2 * u₀)
    have h2 := qWt_le_seven_fifths m (u₀, v₀) (u₀, v₀ + 2 * u₀)
    have h3 := qWt_le_seven_fifths m (u₀, v₀) (u₀ - 2 * v₀, v₀)
    have h4 := qWt_le_seven_fifths m (u₀, v₀) (u₀ + 2 * v₀, v₀)
    have hca0 : 0 ≤ |Real.cos (Real.pi * (qBalRes m u₀ : ℝ) / m)| := abs_nonneg _
    have hcb0 : 0 ≤ |Real.cos (Real.pi * (qBalRes m v₀ : ℝ) / m)| := abs_nonneg _
    have hs_abs_2v : ∀ s : ℤ, s = 1 ∨ s = -1 → |s * (2 * qBalRes m v₀)| = 2 * b := fun s hs => by
      have h1s : |s| = 1 := by rcases hs with rfl | rfl <;> decide
      rw [abs_mul, h1s, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    have hs_abs_2u : ∀ s : ℤ, s = 1 ∨ s = -1 → |s * (2 * qBalRes m u₀)| = 2 * a := fun s hs => by
      have h1s : |s| = 1 := by rcases hs with rfl | rfl <;> decide
      rw [abs_mul, h1s, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    by_cases ha_ge : (m : ℤ) ≤ 4 * a
    · have hb_ge : (m : ℤ) ≤ 4 * b := le_trans ha_ge (by omega)
      have hca := (hcos_quarter u₀ ha_ge).trans_eq hinv_sqrt2
      have hcb := (hcos_quarter v₀ hb_ge).trans_eq hinv_sqrt2
      have ha_term : 2 * |Real.cos (Real.pi * (qBalRes m u₀ : ℝ) / m)| *
          (qWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) + qWt m (u₀, v₀) (u₀, v₀ + 2 * u₀)) ≤
          2 * (Real.sqrt 2 / 2) * (7 / 5 + 7 / 5) := by nlinarith
      have hb_term : 2 * |Real.cos (Real.pi * (qBalRes m v₀ : ℝ) / m)| *
          (qWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) + qWt m (u₀, v₀) (u₀ + 2 * v₀, v₀)) ≤
          2 * (Real.sqrt 2 / 2) * (7 / 5 + 7 / 5) := by nlinarith
      linarith
    · push Not at ha_ge
      by_cases ha0' : a = 0
      · have hu0 : u₀ = 0 := (qBalRes_eq_zero_iff u₀).mp (abs_eq_zero.mp ha0')
        subst hu0
        have hwt_v : qWt m (0, v₀) (0, v₀ - 2 * 0) + qWt m (0, v₀) (0, v₀ + 2 * 0) = 2 := by
          simp [qWt]; norm_num
        have hv_term : 2 * |Real.cos (Real.pi * (qBalRes m 0 : ℝ) / m)| *
            (qWt m (0, v₀) (0, v₀ - 2 * 0) + qWt m (0, v₀) (0, v₀ + 2 * 0)) = 4 := by
          have h0 : qBalRes m 0 = 0 := by simp [qBalRes]
          rw [hwt_v, h0]; simp [Real.cos_zero]; norm_num
        by_cases hb_le : 4 * b ≤ m
        · have hb_ge : ∀ s : ℤ, s = 1 ∨ s = -1 →
              |qBalRes m (0 + (s : ZMod m) * (2 * v₀))| = 2 * b := fun s hs => by
            have hcast : 0 + (s : ZMod m) * (2 * v₀) =
                ((s * (2 * qBalRes m v₀) : ℤ) : ZMod m) := by
              push_cast; rw [qBalRes_mod_eq]; ring
            have habs_s := hs_abs_2v s hs
            rw [hcast, qBalRes_abs_intCast_eq (by omega), habs_s]; split_ifs <;> omega
          have h1s : qPot m (0, v₀) < qPot m (0 - 2 * v₀, v₀) := by
            have h := hb_ge (-1) (Or.inr rfl)
            rw [show (0 : ZMod m) + ((-1 : ℤ) : ZMod m) * (2 * v₀) = 0 - 2 * v₀ by
              push_cast; ring] at h
            have h0 : |qBalRes m 0| = 0 := by simp [qBalRes]
            dsimp [qPot]; omega
          have h2s : qPot m (0, v₀) < qPot m (0 + 2 * v₀, v₀) := by
            have h := hb_ge 1 (Or.inl rfl)
            rw [show (0 : ZMod m) + ((1 : ℤ) : ZMod m) * (2 * v₀) = 0 + 2 * v₀ by
              push_cast; ring] at h
            have h0 : |qBalRes m 0| = 0 := by simp [qBalRes]
            dsimp [qPot]; omega
          rw [hv_term, qWt_eq_five_sevenths_of_lt m h1s, qWt_eq_five_sevenths_of_lt m h2s]
          have hcb := hcos_le1 v₀; nlinarith
        · push Not at hb_le
          have h0 : |qBalRes m 0| = 0 := by simp [qBalRes]
          have hu1 : qWt m (0, v₀) (0 - 2 * v₀, v₀) ≤ 1 := qWt_le_one_of_le m (by
            dsimp [qPot]; rw [h0]; linarith [abs_nonneg (qBalRes m (0 - 2 * v₀))])
          have hu2 : qWt m (0, v₀) (0 + 2 * v₀, v₀) ≤ 1 := qWt_le_one_of_le m (by
            dsimp [qPot]; rw [h0]; linarith [abs_nonneg (qBalRes m (0 + 2 * v₀))])
          have hcb := (hcos_quarter v₀ hb_le.le).trans_eq hinv_sqrt2
          rw [hv_term]; nlinarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha0')
        by_cases hb_le : 4 * b ≤ m
        · have hv_sum : qWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) +
              qWt m (u₀, v₀) (u₀, v₀ + 2 * u₀) ≤ 7 / 5 + 1 := by
            have hnot_both_v : ¬ (qPot m (u₀, v₀ - 2 * u₀) < qPot m (u₀, v₀) ∧
                qPot m (u₀, v₀ + 2 * u₀) < qPot m (u₀, v₀)) := by
              rintro ⟨hv1, hv2⟩
              dsimp [qPot] at hv1 hv2
              have hv_le : ∀ s : ℤ, s = 1 ∨ s = -1 →
                  |qBalRes m (v₀ + (s : ZMod m) * (2 * u₀))| < b →
                  |qBalRes m v₀ + s * (2 * qBalRes m u₀)| < b := fun s hs hlt => by
                have hcast : v₀ + (s : ZMod m) * (2 * u₀) =
                    ((qBalRes m v₀ + s * (2 * qBalRes m u₀) : ℤ) : ZMod m) := by
                  push_cast; rw [qBalRes_mod_eq, qBalRes_mod_eq]
                set z : ℤ := qBalRes m v₀ + s * (2 * qBalRes m u₀)
                have h2u := hs_abs_2u s hs
                have hz_hi : |z| ≤ b + 2 * a :=
                  (abs_add_le (qBalRes m v₀) (s * (2 * qBalRes m u₀))).trans (by dsimp [b]; omega)
                rw [hcast, qBalRes_abs_intCast_eq (by omega)] at hlt
                split_ifs at hlt <;> omega
              have hlt1 := hv_le (-1) (Or.inr rfl) (by
                rw [show v₀ + ((-1 : ℤ) : ZMod m) * (2 * u₀) = v₀ - 2 * u₀ by push_cast; ring]
                omega)
              have hlt2 := hv_le 1 (Or.inl rfl) (by
                rw [show v₀ + ((1 : ℤ) : ZMod m) * (2 * u₀) = v₀ + 2 * u₀ by push_cast; ring]
                omega)
              have htri : 2 * b ≤ |qBalRes m v₀ + (-1) * (2 * qBalRes m u₀)| +
                  |qBalRes m v₀ + 1 * (2 * qBalRes m u₀)| := by
                have hsum : 2 * qBalRes m v₀ = (qBalRes m v₀ + (-1) * (2 * qBalRes m u₀)) +
                    (qBalRes m v₀ + 1 * (2 * qBalRes m u₀)) := by ring
                have h2b : |2 * qBalRes m v₀| = 2 * b := by
                  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
                rw [← h2b, hsum]; exact abs_add_le _ _
              omega
            by_cases hdv1 : qPot m (u₀, v₀ - 2 * u₀) < qPot m (u₀, v₀)
            · have hdv2 : qPot m (u₀, v₀) ≤ qPot m (u₀, v₀ + 2 * u₀) := by
                by_contra hcon; exact hnot_both_v ⟨hdv1, by omega⟩
              linarith [qWt_le_one_of_le m hdv2]
            · have hle : qPot m (u₀, v₀) ≤ qPot m (u₀, v₀ - 2 * u₀) := by omega
              linarith [qWt_le_one_of_le m hle]
          by_cases hab_eq : a = b
          · have hb_lt_4 : 4 * b < m := by omega
            have hstep_pair : ∀ x y : ZMod m, |qBalRes m x| = b → |qBalRes m y| = b →
                qWt m (x, y) (x - 2 * y, y) + qWt m (x, y) (x + 2 * y, y) ≤ 1 + 5 / 7 := by
              intro x y hx hy
              have hchoose : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
                  |qBalRes m x + s * (2 * qBalRes m y)| = 3 * b ∧
                  |qBalRes m x + (-s) * (2 * qBalRes m y)| = b := by
                rcases eq_or_eq_neg_of_abs_eq hx with hx_p | hx_n <;>
                  rcases eq_or_eq_neg_of_abs_eq hy with hy_p | hy_n
                · refine ⟨1, Or.inl rfl, ?_, ?_⟩
                  · rw [one_mul, hx_p, hy_p, show b + 2 * b = 3 * b by ring, abs_of_pos (by omega)]
                  · rw [neg_one_mul, hx_p, hy_p, show b + -(2 * b) = -b by ring,
                      abs_neg, abs_of_pos hb_pos]
                · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
                  · rw [neg_one_mul, hx_p, hy_n, show b + -(2 * -b) = 3 * b by ring,
                      abs_of_pos (by omega)]
                  · rw [neg_neg, one_mul, hx_p, hy_n, show b + 2 * -b = -b by ring,
                      abs_neg, abs_of_pos hb_pos]
                · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
                  · rw [neg_one_mul, hx_n, hy_p, show -b + -(2 * b) = -(3 * b) by ring,
                      abs_neg, abs_of_pos (by omega)]
                  · rw [neg_neg, one_mul, hx_n, hy_p, show -b + 2 * b = b by ring,
                      abs_of_pos hb_pos]
                · refine ⟨1, Or.inl rfl, ?_, ?_⟩
                  · rw [one_mul, hx_n, hy_n, show -b + 2 * -b = -(3 * b) by ring,
                      abs_neg, abs_of_pos (by omega)]
                  · rw [neg_one_mul, hx_n, hy_n, show -b + -(2 * -b) = b by ring,
                      abs_of_pos hb_pos]
              rcases hchoose with ⟨s, hs, h3b, h1b⟩
              have hcast_s : ∀ s' : ℤ, x + (s' : ZMod m) * (2 * y) =
                  ((qBalRes m x + s' * (2 * qBalRes m y) : ℤ) : ZMod m) := fun s' => by
                push_cast; rw [qBalRes_mod_eq, qBalRes_mod_eq]
              have hgt_s : qPot m (x, y) < qPot m (x + (s : ZMod m) * (2 * y), y) := by
                dsimp [qPot]; rw [hcast_s s, qBalRes_abs_intCast_eq (by omega), h3b]
                split_ifs <;> omega
              have hge_neg : qPot m (x, y) ≤
                  qPot m (x + ((-s : ℤ) : ZMod m) * (2 * y), y) := by
                dsimp [qPot]; rw [hcast_s (-s), qBalRes_abs_intCast_eq (by omega), h1b]
                split_ifs; omega
              rcases hs with rfl | rfl
              · rw [show x + ((1 : ℤ) : ZMod m) * (2 * y) = x + 2 * y by push_cast; ring] at hgt_s
                rw [show x + ((-1 : ℤ) : ZMod m) * (2 * y) = x - 2 * y by push_cast; ring]
                  at hge_neg
                rw [qWt_eq_five_sevenths_of_lt m hgt_s]; linarith [qWt_le_one_of_le m hge_neg]
              · rw [show x + ((-1 : ℤ) : ZMod m) * (2 * y) = x - 2 * y by push_cast; ring]
                  at hgt_s
                rw [show x + ((-(-1 : ℤ) : ℤ) : ZMod m) * (2 * y) = x + 2 * y by push_cast; ring]
                  at hge_neg
                rw [qWt_eq_five_sevenths_of_lt m hgt_s]; linarith [qWt_le_one_of_le m hge_neg]
            have hu_sum := hstep_pair u₀ v₀ (by dsimp [a, b] at hab_eq ⊢; exact hab_eq) rfl
            have hv_sum' : qWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) +
                qWt m (u₀, v₀) (u₀, v₀ + 2 * u₀) ≤ 1 + 5 / 7 := by
              rw [← hpot_swap u₀ v₀ u₀ (v₀ - 2 * u₀), ← hpot_swap u₀ v₀ u₀ (v₀ + 2 * u₀)]
              exact hstep_pair v₀ u₀ rfl (by dsimp [a, b] at hab_eq ⊢; exact hab_eq)
            have hca := hcos_le1 u₀; have hcb := hcos_le1 v₀; nlinarith
          · have ha_lt_b : a < b := lt_of_le_of_ne hle_ab hab_eq
            have hinc_u : ∀ s : ℤ, s = 1 ∨ s = -1 →
                qPot m (u₀, v₀) < qPot m (u₀ + (s : ZMod m) * (2 * v₀), v₀) := fun s hs => by
              have hcast : u₀ + (s : ZMod m) * (2 * v₀) =
                  ((qBalRes m u₀ + s * (2 * qBalRes m v₀) : ℤ) : ZMod m) := by
                push_cast; rw [qBalRes_mod_eq, qBalRes_mod_eq]
              set z : ℤ := qBalRes m u₀ + s * (2 * qBalRes m v₀)
              have h2v := hs_abs_2v s hs
              have hz_lo : 2 * b - a ≤ |z| := by
                have htri := abs_sub_abs_le_abs_sub (s * (2 * qBalRes m v₀)) (-qBalRes m u₀)
                simp only [sub_neg_eq_add, abs_neg] at htri
                have hcomm : s * (2 * qBalRes m v₀) + qBalRes m u₀ = z := by dsimp [z]; ring
                rw [hcomm] at htri; dsimp [a]; omega
              have hz_hi : |z| ≤ a + 2 * b :=
                (abs_add_le (qBalRes m u₀) (s * (2 * qBalRes m v₀))).trans (by dsimp [a]; omega)
              have habs_z : a < |qBalRes m (z : ZMod m)| := by
                rw [qBalRes_abs_intCast_eq (by omega)]; split_ifs <;> omega
              dsimp [qPot]; rw [hcast]; omega
            have h1s : qPot m (u₀, v₀) < qPot m (u₀ - 2 * v₀, v₀) := by
              have h := hinc_u (-1) (Or.inr rfl)
              rwa [show u₀ + ((-1 : ℤ) : ZMod m) * (2 * v₀) = u₀ - 2 * v₀ by push_cast; ring] at h
            have h2s : qPot m (u₀, v₀) < qPot m (u₀ + 2 * v₀, v₀) := by
              have h := hinc_u 1 (Or.inl rfl)
              rwa [show u₀ + ((1 : ℤ) : ZMod m) * (2 * v₀) = u₀ + 2 * v₀ by push_cast; ring] at h
            rw [qWt_eq_five_sevenths_of_lt m h1s, qWt_eq_five_sevenths_of_lt m h2s]
            have hca := hcos_le1 u₀; have hcb := hcos_le1 v₀; nlinarith
        · push Not at hb_le
          by_cases hsum_ge : (m : ℤ) ≤ 2 * (a + b)
          · have harg_a : 0 ≤ Real.pi * (a : ℝ) / m := by positivity
            have harg_a_le : Real.pi * (a : ℝ) / m ≤ Real.pi / 4 := by
              have haR : 4 * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha_ge.le
              rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
            have harg_b : Real.pi / 2 - Real.pi * (a : ℝ) / m ≤ Real.pi * (b : ℝ) / m := by
              have hsumR : (m : ℝ) ≤ 2 * ((a : ℝ) + (b : ℝ)) := by exact_mod_cast hsum_ge
              rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ two_pos hm_pos]
              nlinarith [Real.pi_pos]
            have harg_b_le : Real.pi * (b : ℝ) / m ≤ Real.pi / 2 := by
              have hbR : 2 * (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hb_half
              rw [div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
            have hcos_a : |Real.cos (Real.pi * (qBalRes m u₀ : ℝ) / m)| =
                Real.cos (Real.pi * (a : ℝ) / m) := by
              rw [← Real.cos_abs (Real.pi * (qBalRes m u₀ : ℝ) / m)]
              have habs : |Real.pi * (qBalRes m u₀ : ℝ) / m| = Real.pi * (a : ℝ) / m := by
                rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]; simp [a]
              rw [habs, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
                ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)]
            have hcos_b : |Real.cos (Real.pi * (qBalRes m v₀ : ℝ) / m)| ≤
                Real.sin (Real.pi * (a : ℝ) / m) := by
              have habs : |Real.pi * (qBalRes m v₀ : ℝ) / m| = Real.pi * (b : ℝ) / m := by
                rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hm_pos]; simp [b]
              rw [← Real.cos_abs (Real.pi * (qBalRes m v₀ : ℝ) / m), habs,
                abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
                  ⟨by linarith [Real.pi_pos], harg_b_le⟩), ← Real.cos_pi_div_two_sub]
              exact Real.cos_le_cos_of_nonneg_of_le_pi
                (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) harg_b
            have hcs_sum : Real.cos (Real.pi * (a : ℝ) / m) + Real.sin (Real.pi * (a : ℝ) / m) ≤
                Real.sqrt 2 := by
              have hsq : (Real.cos (Real.pi * (a : ℝ) / m) + Real.sin (Real.pi * (a : ℝ) / m)) ^ 2 ≤
                  2 := by
                have hid :
                    (Real.cos (Real.pi * (a : ℝ) / m) + Real.sin (Real.pi * (a : ℝ) / m)) ^ 2 +
                      (Real.cos (Real.pi * (a : ℝ) / m) -
                        Real.sin (Real.pi * (a : ℝ) / m)) ^ 2 = 2 := by
                  linear_combination 2 * Real.cos_sq_add_sin_sq (Real.pi * (a : ℝ) / m)
                nlinarith [sq_nonneg (Real.cos (Real.pi * (a : ℝ) / m) -
                  Real.sin (Real.pi * (a : ℝ) / m))]
              exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (Real.sqrt_nonneg 2)
                (by rw [Real.sq_sqrt (by norm_num)]; exact hsq)
            have ha_term : 2 * |Real.cos (Real.pi * (qBalRes m u₀ : ℝ) / m)| *
                (qWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) + qWt m (u₀, v₀) (u₀, v₀ + 2 * u₀)) ≤
                2 * Real.cos (Real.pi * (a : ℝ) / m) * (14 / 5) := by
              rw [hcos_a]
              have hca_nn : 0 ≤ Real.cos (Real.pi * (a : ℝ) / m) :=
                Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              nlinarith
            have hb_term : 2 * |Real.cos (Real.pi * (qBalRes m v₀ : ℝ) / m)| *
                (qWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) + qWt m (u₀, v₀) (u₀ + 2 * v₀, v₀)) ≤
                2 * Real.sin (Real.pi * (a : ℝ) / m) * (14 / 5) := by nlinarith
            linarith
          · push Not at hsum_ge
            have ha_lt_b : a < b := by omega
            have hv_sum : qWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) +
                qWt m (u₀, v₀) (u₀, v₀ + 2 * u₀) ≤ 7 / 5 + 5 / 7 := by
              have hex_inc : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
                  b < |qBalRes m (v₀ + (s : ZMod m) * (2 * u₀))| := by
                have hchoose : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
                    |qBalRes m v₀ + s * (2 * qBalRes m u₀)| = b + 2 * a := by
                  rcases eq_or_eq_neg_of_abs_eq (rfl : |qBalRes m v₀| = b) with hv_pos | hv_neg <;>
                    rcases eq_or_eq_neg_of_abs_eq (rfl : |qBalRes m u₀| = a) with hu_pos | hu_neg
                  · refine ⟨1, Or.inl rfl, ?_⟩; rw [one_mul, hv_pos, hu_pos, abs_of_pos (by omega)]
                  · refine ⟨-1, Or.inr rfl, ?_⟩
                    rw [neg_one_mul, hv_pos, hu_neg, show b + -(2 * -a) = b + 2 * a by ring,
                      abs_of_pos (by omega)]
                  · refine ⟨-1, Or.inr rfl, ?_⟩
                    rw [neg_one_mul, hv_neg, hu_pos, show -b + -(2 * a) = -(b + 2 * a) by ring,
                      abs_neg, abs_of_pos (by omega)]
                  · refine ⟨1, Or.inl rfl, ?_⟩
                    rw [one_mul, hv_neg, hu_neg, show -b + 2 * -a = -(b + 2 * a) by ring,
                      abs_neg, abs_of_pos (by omega)]
                rcases hchoose with ⟨s, hs, hsum_abs⟩
                refine ⟨s, hs, ?_⟩
                have hcast : v₀ + (s : ZMod m) * (2 * u₀) =
                    ((qBalRes m v₀ + s * (2 * qBalRes m u₀) : ℤ) : ZMod m) := by
                  push_cast; rw [qBalRes_mod_eq, qBalRes_mod_eq]
                rw [hcast, qBalRes_abs_intCast_eq (by omega), hsum_abs]
                split_ifs <;> omega
              rcases hex_inc with ⟨s, hs, hs_lt⟩
              have hcast_lt : qPot m (u₀, v₀) < qPot m (u₀, v₀ + (s : ZMod m) * (2 * u₀)) := by
                dsimp [qPot]; omega
              rcases hs with rfl | rfl
              · rw [show v₀ + ((1 : ℤ) : ZMod m) * (2 * u₀) = v₀ + 2 * u₀ by push_cast; ring]
                  at hcast_lt
                rw [qWt_eq_five_sevenths_of_lt m hcast_lt]; linarith
              · rw [show v₀ + ((-1 : ℤ) : ZMod m) * (2 * u₀) = v₀ - 2 * u₀ by push_cast; ring]
                  at hcast_lt
                rw [qWt_eq_five_sevenths_of_lt m hcast_lt]; linarith
            have hu_sum : qWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) +
                qWt m (u₀, v₀) (u₀ + 2 * v₀, v₀) ≤ 7 / 5 + 1 := by
              have hnot_both_u : ¬ (qPot m (u₀ - 2 * v₀, v₀) < qPot m (u₀, v₀) ∧
                  qPot m (u₀ + 2 * v₀, v₀) < qPot m (u₀, v₀)) := by
                rintro ⟨hu1, hu2⟩
                dsimp [qPot] at hu1 hu2
                let sgnM : ℤ := if 0 ≤ qBalRes m v₀ then (m : ℤ) else -(m : ℤ)
                let v' : ℤ := 2 * qBalRes m v₀ - sgnM
                have hv'_abs : |v'| = m - 2 * b := by
                  have hb_half' : 2 * |qBalRes m v₀| ≤ m := hb_half
                  dsimp [v', sgnM, b]
                  by_cases h0 : 0 ≤ qBalRes m v₀
                  · simp only [h0, ↓reduceIte, abs_of_nonneg h0]
                    rw [abs_of_nonpos (by rw [abs_of_nonneg h0] at hb_half'; linarith)]; ring
                  · have hneg : qBalRes m v₀ ≤ 0 := le_of_not_ge h0
                    simp only [h0, ↓reduceIte, abs_of_nonpos hneg]
                    rw [abs_of_nonneg (by rw [abs_of_nonpos hneg] at hb_half'; linarith)]; ring
                have hle_a : ∀ s : ℤ, s = 1 ∨ s = -1 →
                    |qBalRes m (u₀ + (s : ZMod m) * (2 * v₀))| < a →
                    |qBalRes m u₀ + s * v'| < a := fun s hs hlt => by
                  set w : ℤ := qBalRes m u₀ + s * v'
                  have hcast : u₀ + (s : ZMod m) * (2 * v₀) = (w : ZMod m) := by
                    dsimp [w, v', sgnM]; push_cast; rw [qBalRes_mod_eq, qBalRes_mod_eq]
                    split_ifs <;> simp
                  have h1s : |s| = 1 := by rcases hs with rfl | rfl <;> decide
                  have hw_abs : |w| ≤ a + (m - 2 * b) := by
                    have hadd := abs_add_le (qBalRes m u₀) (s * v')
                    rw [abs_mul, h1s, one_mul, hv'_abs] at hadd
                    exact hadd.trans (by dsimp [a]; omega)
                  have hm_bound : |w| ≤ (m : ℤ) := by dsimp [a, b] at hw_abs ha_lt_b ⊢; omega
                  rw [hcast, qBalRes_abs_intCast_eq hm_bound] at hlt
                  by_cases h2w : 2 * |w| ≤ (m : ℤ)
                  · simp only [h2w, ↓reduceIte] at hlt; exact hlt
                  · simp only [h2w, ↓reduceIte] at hlt; linarith [hw_abs, ha_lt_b]
                have hw1 := hle_a (-1) (Or.inr rfl) (by
                  rw [show u₀ + ((-1 : ℤ) : ZMod m) * (2 * v₀) = u₀ - 2 * v₀ by push_cast; ring]
                  dsimp [a] at *; omega)
                have hw2 := hle_a 1 (Or.inl rfl) (by
                  rw [show u₀ + ((1 : ℤ) : ZMod m) * (2 * v₀) = u₀ + 2 * v₀ by push_cast; ring]
                  dsimp [a] at *; omega)
                have hdiff : 2 * |v'| ≤ |qBalRes m u₀ + (-1) * v'| + |qBalRes m u₀ + 1 * v'| := by
                  have hsub : 2 * v' = (qBalRes m u₀ + 1 * v') - (qBalRes m u₀ + (-1) * v') := by
                    ring
                  have h2v : |2 * v'| = 2 * |v'| := by
                    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
                  rw [← h2v, hsub]
                  have htr := abs_sub (qBalRes m u₀ + 1 * v') (qBalRes m u₀ + (-1) * v')
                  linarith
                have hcontra : 2 * (m - 2 * b) < 2 * a := by linarith [hw1, hw2, hdiff, hv'_abs]
                omega
              by_cases hdu1 : qPot m (u₀ - 2 * v₀, v₀) < qPot m (u₀, v₀)
              · have hdu2 : qPot m (u₀, v₀) ≤ qPot m (u₀ + 2 * v₀, v₀) := by
                  by_contra hcon; exact hnot_both_u ⟨hdu1, by omega⟩
                linarith [qWt_le_one_of_le m hdu2]
              · have hle : qPot m (u₀, v₀) ≤ qPot m (u₀ - 2 * v₀, v₀) := by omega
                linarith [qWt_le_one_of_le m hle]
            have hca := hcos_le1 u₀
            have hcb := (hcos_quarter v₀ hb_le.le).trans_eq hinv_sqrt2
            have ha_term : 2 * |Real.cos (Real.pi * (qBalRes m u₀ : ℝ) / m)| *
                (qWt m (u₀, v₀) (u₀, v₀ - 2 * u₀) + qWt m (u₀, v₀) (u₀, v₀ + 2 * u₀)) ≤
                2 * 1 * (7 / 5 + 5 / 7) := by nlinarith
            have hb_term : 2 * |Real.cos (Real.pi * (qBalRes m v₀ : ℝ) / m)| *
                (qWt m (u₀, v₀) (u₀ - 2 * v₀, v₀) + qWt m (u₀, v₀) (u₀ + 2 * v₀, v₀)) ≤
                2 * (Real.sqrt 2 / 2) * (7 / 5 + 1) := by nlinarith
            linarith
  rcases le_total |qBalRes m u| |qBalRes m v| with hle | hle
  · exact hsymm u v hne hle
  · have hne' : (v, u) ≠ (0, 0) :=
      fun h => hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hs := hsymm v u hne' hle
    rw [hpot_swap u v (u - 2 * v) v, hpot_swap u v (u + 2 * v) v,
      hpot_swap u v u (v - 2 * u), hpot_swap u v u (v + 2 * u)] at hs
    linarith

/-- Cauchy–Schwarz / weighted AM-GM bound for a shear pair in the Weyl–Bell basis. -/
theorem sum_pair_qWt_norm_le {m : ℕ} [NeZero m]
    (g : ZMod m × ZMod m → ℂ) (c : ZMod m × ZMod m → ℂ) (b : ZMod m × ZMod m → ℝ)
    (σ : Equiv.Perm (ZMod m × ZMod m))
    (hc : ∀ p, ‖c p‖ = 2 * b p) (hb0 : ∀ p, 0 ≤ b p) (hb_inv : ∀ p, b (σ p) = b p) :
    ‖∑ p : ZMod m × ZMod m, c p * star (g (σ p)) * g p‖ ≤
      ∑ p : ZMod m × ZMod m, b p * (qWt m p (σ p) + qWt m p (σ.symm p)) * ‖g p‖ ^ 2 := by
  have h1 : ‖∑ p : ZMod m × ZMod m, c p * star (g (σ p)) * g p‖ ≤
      ∑ p : ZMod m × ZMod m,
        b p * (qWt m p (σ p) * ‖g p‖ ^ 2 + qWt m (σ p) p * ‖g (σ p)‖ ^ 2) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, norm_mul, hc p, norm_star]
    have hsq := two_mul_le_qWt_sq m p (σ p) ‖g p‖ ‖g (σ p)‖
    nlinarith [hb0 p]
  refine h1.trans_eq ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hsecond :
      ∑ p : ZMod m × ZMod m, b p * (qWt m (σ p) p * ‖g (σ p)‖ ^ 2) =
        ∑ p : ZMod m × ZMod m, b p * qWt m p (σ.symm p) * ‖g p‖ ^ 2 := by
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hinv : σ (σ.symm p) = p := σ.apply_symm_apply p
    have hb_eq : b (σ.symm p) = b p := by rw [← hb_inv (σ.symm p), hinv]
    rw [hinv, hb_eq]; ring
  rw [hsecond, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring


end CslibFrontier.Foundations.Quantum.Expander

end
