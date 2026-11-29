/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
public import CslibFrontier.Computability.QueryComplexity.SpectralSensitivity
import CslibFrontier.Foundations.Data.BitString.Flip
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree vs. Approximate Degree via Spectral Sensitivity and Bernstein's Inequality

This module proves the quadratic degree-vs-approximate-degree theorem
`deg(f) ≤ 4 · adeg_{1/6}(f)²` (equivalently `4 · adeg_{1/3}^{±1}(f)²`, corresponding to `{±1}`
error `1/3` and `{0, 1}` error `1/6`) of Aaronson–Ben-David–Kothari–Rao–Tal:

1. **Bernstein's inequality for trigonometric polynomials** (`bernstein_trigPoly`): proved via the
   discrete Fejér kernel on Riesz nodes.
2. **Hypercube commutator bound**: bounds the commutator of a degree-`d` multilinear polynomial and
   the hypercube adjacency operator, yielding
   `(1 - 2ε) · spectralSensitivity f ≤ (1 + 2ε) · approxDegree ε f` for `ε < 1/2`
   (`one_sub_two_mul_spectralSensitivity_le_approxDegree`).
3. **Quadratic degree bound** (`degree_le_four_mul_approxDegree_sq`): combining with
   `Cslib.QueryComplexity.degree_le_spectralSensitivity_sq` yields
   `degree f ≤ 4 * approxDegree ((1 / 3 : ℝ≥0) / 2) f ^ 2`.
4. **Quadratic block-sensitivity bound** (`blockSensitivity_le_three_mul_approxDegree_sq`):
   from `Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le`,
   `blockSensitivity f ≤ 3 * approxDegree ((1 / 3 : ℝ≥0) / 2) f ^ 2`.
-/

@[expose] public section

open scoped NNReal

namespace Cslib

namespace QueryComplexity

open Finset Function BitString

/-! ### Discrete Fejér-kernel proof of Bernstein's inequality for trigonometric polynomials -/

private noncomputable def rieszNode (d : ℕ) (j : Fin (2 * d)) : ℝ :=
  ((2 * j.1 + 1 : ℕ) : ℝ) * Real.pi / (2 * d : ℝ)

private noncomputable def fejerKernel (d : ℕ) (t : ℝ) : ℝ :=
  (1 / (d : ℝ)) *
    ‖∑ r ∈ range d, Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))‖ ^ 2

private theorem fejerKernel_nonneg (d : ℕ) (t : ℝ) : 0 ≤ fejerKernel d t := by
  unfold fejerKernel
  positivity

private theorem fejerKernel_coe_eq_sum (d : ℕ) (t : ℝ) :
    (fejerKernel d t : ℂ) =
      (1 / (d : ℂ)) * ∑ r ∈ range d, ∑ s ∈ range d,
        Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (t : ℂ)) := by
  unfold fejerKernel
  push_cast
  congr 1
  have hsq : (‖∑ r ∈ range d, Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))‖ : ℂ) ^ 2 =
      (∑ r ∈ range d, Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))) *
        starRingEnd ℂ (∑ s ∈ range d, Complex.exp (Complex.I * (s : ℂ) * (t : ℂ))) := by
    rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
  rw [hsq, map_sum, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_natCast,
    Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  ring

private theorem exp_rieszNode_sum (d : ℕ) (hd : 1 ≤ d) (m : ℤ)
    (hm1 : -2 * (d : ℤ) < m) (hm2 : m < 4 * (d : ℤ)) :
    ∑ j : Fin (2 * d), Complex.exp (Complex.I * (m : ℂ) * (rieszNode d j : ℂ)) =
      if m = 0 then (2 * d : ℂ)
      else if m = 2 * (d : ℤ) then -(2 * d : ℂ)
      else 0 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ) / (d : ℂ))
  let α : ℂ := Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ) / (2 * (d : ℂ)))
  have hterm (j : Fin (2 * d)) :
      Complex.exp (Complex.I * (m : ℂ) * (rieszNode d j : ℂ)) = α * ζ ^ j.1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [rieszNode]
    push_cast
    field_simp
    ring
  simp_rw [hterm, ← mul_sum, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  by_cases hm0 : m = 0
  · subst hm0
    simp [α, ζ]
  · by_cases hm2d : m = 2 * (d : ℤ)
    · subst hm2d
      have hζ : ζ = 1 := by
        simp only [ζ]
        have harg : Complex.I * ((2 * (d : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (d : ℂ) =
            2 * Real.pi * Complex.I := by
          push_cast; field_simp
        rw [harg, Complex.exp_two_pi_mul_I]
      have hα : α = -1 := by
        simp only [α]
        have harg : Complex.I * ((2 * (d : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) / (2 * (d : ℂ)) =
            Real.pi * Complex.I := by
          push_cast; field_simp
        rw [harg, Complex.exp_pi_mul_I]
      rw [ite_eq_right hm0, ite_eq_left rfl, hζ, hα]
      simp [sum_const]
    · rw [ite_eq_right hm0, ite_eq_right hm2d]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have hmul : (m : ℂ) = (2 * n : ℤ) * (d : ℂ) := by
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
          have h1' : Complex.I * (m : ℂ) * (Real.pi : ℂ) =
              (n : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := (div_eq_iff hd0).mp hn
          have h2 : (m : ℂ) * (Complex.I * (Real.pi : ℂ)) =
              ((2 * n : ℤ) * (d : ℂ)) * (Complex.I * (Real.pi : ℂ)) := by
            push_cast; linear_combination h1'
          exact mul_right_cancel₀ (mul_ne_zero hI hpi) h2
        have hmint : m = 2 * n * (d : ℤ) := by exact_mod_cast hmul
        have hnd : n = 0 ∨ n = 1 := by
          rcases le_or_gt n (-1) with hle | hgt
          · have : 2 * n * (d : ℤ) ≤ -2 * (d : ℤ) := by nlinarith
            omega
          · rcases le_or_gt 2 n with hge | hlt
            · have : 4 * (d : ℤ) ≤ 2 * n * (d : ℤ) := by nlinarith
              omega
            · omega
        rcases hnd with rfl | rfl <;> omega
      have hpow : ζ ^ (2 * d) = 1 := by
        rw [← Complex.exp_nat_mul]
        have harg : ((2 * d : ℕ) : ℂ) * (Complex.I * (m : ℂ) * (Real.pi : ℂ) / (d : ℂ)) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hgeom := mul_geom_sum ζ (2 * d)
      rw [hpow, sub_self] at hgeom
      have hsum0 : ∑ i ∈ range (2 * d), ζ ^ i = 0 :=
        (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)
      rw [hsum0, mul_zero]

private theorem neg_one_pow_rieszNode (d : ℕ) (hd : 1 ≤ d) (j : Fin (2 * d)) :
    ((-1 : ℂ) ^ j.1) =
      (Complex.exp (Complex.I * (d : ℂ) * (rieszNode d j : ℂ)) -
        Complex.exp (Complex.I * (-(d : ℤ) : ℂ) * (rieszNode d j : ℂ))) / (2 * Complex.I) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg1 : Complex.I * (d : ℂ) * (rieszNode d j : ℂ) =
      (j.1 : ℂ) * (Real.pi * Complex.I) + Real.pi / 2 * Complex.I := by
    simp only [rieszNode]; push_cast; field_simp
  have harg2 : Complex.I * (-(d : ℤ) : ℂ) * (rieszNode d j : ℂ) =
      -((j.1 : ℂ) * (Real.pi * Complex.I) + Real.pi / 2 * Complex.I) := by
    simp only [rieszNode]; push_cast; field_simp
  rw [harg1, harg2, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I, Complex.exp_neg, Complex.exp_add, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  have hinv : ((-1 : ℂ) ^ j.1 * Complex.I)⁻¹ = -((-1 : ℂ) ^ j.1 * Complex.I) := by
    rw [mul_inv, Complex.inv_I, ← inv_pow, inv_neg, inv_one]; ring
  rw [hinv]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

private theorem riesz_weight_identity (d : ℕ) (hd : 1 ≤ d) (k : ℤ)
    (hk1 : -(d : ℤ) ≤ k) (hk2 : k ≤ d) :
    ∑ j : Fin (2 * d),
      (((1 / 2 : ℝ) * (-1 : ℝ) ^ j.1 * fejerKernel d (rieszNode d j) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (rieszNode d j : ℂ)) =
      Complex.I * (k : ℂ) := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnonneg : ∀ k' : ℤ, 0 ≤ k' → k' ≤ d →
      ∑ j : Fin (2 * d),
        (((1 / 2 : ℝ) * (-1 : ℝ) ^ j.1 * fejerKernel d (rieszNode d j) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k' : ℂ) * (rieszNode d j : ℂ)) =
        Complex.I * (k' : ℂ) := by
    intro k' hk'0 hk'd
    have hrewrite :
        ∑ j : Fin (2 * d),
          (((1 / 2 : ℝ) * (-1 : ℝ) ^ j.1 * fejerKernel d (rieszNode d j) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k' : ℂ) * (rieszNode d j : ℂ)) =
        (1 / (4 * Complex.I * (d : ℂ))) *
          ∑ r ∈ range d, ∑ s ∈ range d,
            (∑ j : Fin (2 * d),
              Complex.exp (Complex.I * (((d : ℤ) + (r : ℤ) - (s : ℤ) + k' : ℤ) : ℂ) *
                (rieszNode d j : ℂ)) -
             ∑ j : Fin (2 * d),
              Complex.exp (Complex.I * ((-(d : ℤ) + (r : ℤ) - (s : ℤ) + k' : ℤ) : ℂ) *
                (rieszNode d j : ℂ))) := by
      rw [mul_sum]
      conv_rhs =>
        arg 2; ext r
        rw [mul_sum]
        arg 2; ext s
        rw [← sum_sub_distrib, mul_sum]
      conv_rhs =>
        arg 2; ext r
        rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      push_cast
      rw [fejerKernel_coe_eq_sum, neg_one_pow_rieszNode d hd j]
      simp only [mul_sum, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      refine sum_congr rfl fun s _ => ?_
      have hexp1 :
          Complex.exp (Complex.I * (d : ℂ) * (rieszNode d j : ℂ)) *
            Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (rieszNode d j : ℂ)) *
            Complex.exp (Complex.I * (k' : ℂ) * (rieszNode d j : ℂ)) =
          Complex.exp (Complex.I * (((d : ℤ) + (r : ℤ) - (s : ℤ) + k' : ℤ) : ℂ) *
            (rieszNode d j : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hexp2 :
          Complex.exp (Complex.I * (-(d : ℤ) : ℂ) * (rieszNode d j : ℂ)) *
            Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (rieszNode d j : ℂ)) *
            Complex.exp (Complex.I * (k' : ℂ) * (rieszNode d j : ℂ)) =
          Complex.exp (Complex.I * ((-(d : ℤ) + (r : ℤ) - (s : ℤ) + k' : ℤ) : ℂ) *
            (rieszNode d j : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hterm1 :
          1 / 2 *
              ((Complex.exp (Complex.I * (d : ℂ) * (rieszNode d j : ℂ)) -
                  Complex.exp (Complex.I * -((d : ℤ) : ℂ) * (rieszNode d j : ℂ))) /
                (2 * Complex.I)) *
            (1 / (d : ℂ) *
              Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (rieszNode d j : ℂ))) *
            Complex.exp (Complex.I * (k' : ℂ) * (rieszNode d j : ℂ)) =
          1 / (4 * Complex.I * (d : ℂ)) *
            (Complex.exp (Complex.I * (d : ℂ) * (rieszNode d j : ℂ)) *
              Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (rieszNode d j : ℂ)) *
              Complex.exp (Complex.I * (k' : ℂ) * (rieszNode d j : ℂ)) -
            Complex.exp (Complex.I * (-(d : ℤ) : ℂ) * (rieszNode d j : ℂ)) *
              Complex.exp (Complex.I * ((r : ℤ) - (s : ℤ) : ℂ) * (rieszNode d j : ℂ)) *
              Complex.exp (Complex.I * (k' : ℂ) * (rieszNode d j : ℂ))) := by
        push_cast; field_simp [hI, hd0]; ring
      rw [hterm1, hexp1, hexp2]
      push_cast
      rfl
    rw [hrewrite]
    have hinner :
        ∑ r ∈ range d, ∑ s ∈ range d,
          (∑ j : Fin (2 * d),
            Complex.exp (Complex.I * (((d : ℤ) + (r : ℤ) - (s : ℤ) + k' : ℤ) : ℂ) *
              (rieszNode d j : ℂ)) -
           ∑ j : Fin (2 * d),
            Complex.exp (Complex.I * ((-(d : ℤ) + (r : ℤ) - (s : ℤ) + k' : ℤ) : ℂ) *
              (rieszNode d j : ℂ))) =
        -(4 * (d : ℂ) * (k' : ℂ)) := by
      have heval : ∀ r ∈ range d, ∀ s ∈ range d,
          (∑ j : Fin (2 * d),
            Complex.exp (Complex.I * (((d : ℤ) + (r : ℤ) - (s : ℤ) + k' : ℤ) : ℂ) *
              (rieszNode d j : ℂ)) -
           ∑ j : Fin (2 * d),
            Complex.exp (Complex.I * ((-(d : ℤ) + (r : ℤ) - (s : ℤ) + k' : ℤ) : ℂ) *
              (rieszNode d j : ℂ))) =
          if (r : ℤ) - (s : ℤ) = (d : ℤ) - k' then -(4 * (d : ℂ)) else 0 := by
        intro r hr s hs
        rw [mem_range] at hr hs
        have h1 := exp_rieszNode_sum d hd ((d : ℤ) + (r : ℤ) - (s : ℤ) + k')
          (by omega) (by omega)
        have h2 := exp_rieszNode_sum d hd (-(d : ℤ) + (r : ℤ) - (s : ℤ) + k')
          (by omega) (by omega)
        rw [h1, h2]
        have hne1 : (d : ℤ) + (r : ℤ) - (s : ℤ) + k' ≠ 0 := by omega
        have hne2 : -(d : ℤ) + (r : ℤ) - (s : ℤ) + k' ≠ 2 * (d : ℤ) := by omega
        rw [ite_eq_right hne1, ite_eq_right hne2]
        by_cases hcond : (r : ℤ) - (s : ℤ) = (d : ℤ) - k'
        · rw [ite_eq_left hcond, ite_eq_left (by omega), ite_eq_left (by omega)]
          ring
        · rw [ite_eq_right hcond, ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
      rw [sum_congr rfl fun r hr => sum_congr rfl fun s hs => heval r hr s hs]
      obtain ⟨kn, rfl⟩ := Int.eq_ofNat_of_zero_le hk'0
      have hkn : kn ≤ d := by omega
      have hcount :
          ∑ r ∈ range d, ∑ s ∈ range d,
            (if (r : ℤ) - (s : ℤ) = (d : ℤ) - (kn : ℤ) then (-(4 * (d : ℂ))) else 0) =
          (kn : ℂ) * (-(4 * (d : ℂ))) := by
        rw [sum_comm]
        have hrow (s : ℕ) (hs : s ∈ range d) :
            ∑ r ∈ range d,
              (if (r : ℤ) - (s : ℤ) = (d : ℤ) - (kn : ℤ) then (-(4 * (d : ℂ))) else 0) =
            if s < kn then -(4 * (d : ℂ)) else 0 := by
          rw [mem_range] at hs
          by_cases hsk : s < kn
          · rw [ite_eq_left hsk, sum_eq_single (s + d - kn)]
            · rw [ite_eq_left (by omega)]
            · intro r _ hrne; rw [ite_eq_right (by omega)]
            · intro hnot; exact (hnot (mem_range.mpr (by omega))).elim
          · rw [ite_eq_right hsk, sum_eq_zero]
            intro r hr
            rw [mem_range] at hr
            rw [ite_eq_right (by omega)]
        rw [sum_congr rfl hrow, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
        have hfilt : (range d).filter (fun s => s < kn) = range kn := by
          ext s; simp only [mem_filter, mem_range]; omega
        rw [hfilt, card_range]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hcount
    rw [hinner]
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    calc (1 / (4 * Complex.I * (d : ℂ))) * -(4 * (d : ℂ) * (k' : ℂ))
        = -(k' : ℂ) / Complex.I := by field_simp [hI, hd0]
      _ = Complex.I * (k' : ℂ) := by rw [div_eq_mul_inv, Complex.inv_I]; ring
  by_cases hk0 : 0 ≤ k
  · exact hnonneg k hk0 hk2
  · have hneg := hnonneg (-k) (by omega) (by omega)
    have hconj := congrArg (starRingEnd ℂ) hneg
    simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg,
      map_neg, ← Complex.exp_conj] at hconj
    have hconj_int : (starRingEnd ℂ) (k : ℂ) = (k : ℂ) := Complex.conj_ofReal k
    simp only [hconj_int] at hconj
    convert hconj using 1
    · refine sum_congr rfl fun j _ => ?_
      congr 1; congr 1; ring
    · ring

/-- **Bernstein's inequality for trigonometric polynomials**: if a trigonometric polynomial
`∑_{k=-d}^d c_k e^{ikθ}` is bounded by `M` everywhere on `ℝ`, then
`‖∑_{k=-d}^d k c_k‖ ≤ d · M`. -/
theorem bernstein_trigPoly (d : ℕ) (c : ℤ → ℂ) (M : ℝ) (_hM : 0 ≤ M)
    (hbound : ∀ t : ℝ, ‖∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp (Complex.I * k * t)‖ ≤ M) :
    ‖∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k‖ ≤ (d : ℝ) * M := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  let w : Fin (2 * d) → ℝ := fun j => (1 / 2) * (-1 : ℝ) ^ j.1 * fejerKernel d (rieszNode d j)
  have hsum_abs_w : ∑ j : Fin (2 * d), |w j| = (d : ℝ) := by
    have hpos : ∀ j : Fin (2 * d), |w j| = (-1 : ℝ) ^ j.1 * w j := by
      intro j
      simp only [w, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (fejerKernel_nonneg d _)]
      have hsq : (-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ j.1 = 1 := by
        rw [← mul_pow]; norm_num
      linear_combination (1 / 2) * fejerKernel d (rieszNode d j) * hsq.symm
    have hC : ((∑ j : Fin (2 * d), |w j| : ℝ) : ℂ) = (d : ℂ) := by
      simp_rw [hpos]
      push_cast
      have h1 := riesz_weight_identity d hd (d : ℤ) (by omega) (le_refl _)
      have h2 := riesz_weight_identity d hd (-(d : ℤ)) (le_refl _) (by omega)
      have hsub : ∑ j : Fin (2 * d), (-1 : ℂ) ^ j.1 * (w j : ℂ) =
          (1 / (2 * Complex.I)) *
            ((∑ j : Fin (2 * d), (w j : ℂ) *
                Complex.exp (Complex.I * ((d : ℤ) : ℂ) * (rieszNode d j : ℂ))) -
             (∑ j : Fin (2 * d), (w j : ℂ) *
                Complex.exp (Complex.I * ((-(d : ℤ) : ℤ) : ℂ) * (rieszNode d j : ℂ)))) := by
        rw [← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [neg_one_pow_rieszNode d hd j]; push_cast; ring
      rw [hsub]
      simp only [w] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      field_simp [hI]; ring
    exact_mod_cast hC
  have hrep : Complex.I * ∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k =
      ∑ j : Fin (2 * d), (w j : ℂ) *
        ∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp (Complex.I * (k : ℂ) * (rieszNode d j : ℂ)) := by
    rw [mul_sum]
    conv_rhs => arg 2; ext j; rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    have hw := riesz_weight_identity d hd k hk.1 hk.2
    have hpull : ∑ j : Fin (2 * d), (w j : ℂ) *
        (c k * Complex.exp (Complex.I * (k : ℂ) * (rieszNode d j : ℂ))) =
        c k * ∑ j : Fin (2 * d), (w j : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (rieszNode d j : ℂ)) := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    rw [hpull, hw]; ring
  calc ‖∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k‖
      = ‖Complex.I * ∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * c k‖ := by simp
    _ = ‖∑ j : Fin (2 * d), (w j : ℂ) * ∑ k ∈ Icc (-(d : ℤ)) d,
          c k * Complex.exp (Complex.I * (k : ℂ) * (rieszNode d j : ℂ))‖ := by
        rw [hrep]
    _ ≤ ∑ j : Fin (2 * d), ‖(w j : ℂ) *
          ∑ k ∈ Icc (-(d : ℤ)) d, c k * Complex.exp (Complex.I * (k : ℂ) * (rieszNode d j : ℂ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin (2 * d), |w j| * M := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hbound (rieszNode d j)) (abs_nonneg _)
    _ = (∑ j : Fin (2 * d), |w j|) * M := (sum_mul _ _ _).symm
    _ = (d : ℝ) * M := by rw [hsum_abs_w]

/-! ### Commutator bound on the Boolean hypercube -/

/-- Complex Fourier coefficient on the Boolean cube. -/
private noncomputable def fourierCoeffC {n : ℕ} (u : BitString n → ℂ) (S : Finset (Fin n)) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x : BitString n, u x * chi ℂ S x

private theorem chi_complex_eq_ofReal {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    chi ℂ S x = ((chi ℝ S x : ℝ) : ℂ) := by
  simp [chi]

private theorem sum_chi_mul_chi_complex {n : ℕ} (S T : Finset (Fin n)) :
    ∑ x : BitString n, chi ℂ S x * chi ℂ T x = if S = T then (2 : ℂ) ^ n else 0 := by
  have hreal : ∑ x : BitString n, chi ℝ S x * chi ℝ T x =
      if S = T then (2 : ℝ) ^ n else 0 := by
    have he := expect_chi_mul_chi (ι := Fin n) S T
    rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at he
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    split_ifs at he ⊢
    · exact (div_eq_iff h2).mp he |>.trans (one_mul _)
    · exact (div_eq_zero_iff.mp he).resolve_right h2
  have hcast := congrArg (Complex.ofReal) hreal
  simpa [chi_complex_eq_ofReal, apply_ite Complex.ofReal] using hcast

private theorem inv_two_pow_mul_sum_ite_eq {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (a : α) (f : α → ℂ) (v : ℂ)
    (hinner : ∀ y : α, f y = if y = a then (2 : ℂ) ^ n * v else 0) :
    ((2 : ℂ) ^ n)⁻¹ * ∑ y : α, f y = v := by
  simp_rw [hinner]
  rw [sum_ite_eq']
  simp only [mem_univ, ite_true]
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]

private theorem sum_fourierCoeffC_mul_chi {n : ℕ} (u : BitString n → ℂ) (x : BitString n) :
    ∑ S : Finset (Fin n), fourierCoeffC u S * chi ℂ S x = u x := by
  classical
  simp only [fourierCoeffC, mul_assoc, ← mul_sum]
  conv_lhs => arg 2; arg 2; ext S; rw [sum_mul]
  rw [sum_comm]
  refine inv_two_pow_mul_sum_ite_eq n x _ (u x) fun y => ?_
  have hpull : ∑ S : Finset (Fin n), u y * chi ℂ S y * chi ℂ S x =
      u y * ∑ S : Finset (Fin n), chi ℂ S y * chi ℂ S x := by
    rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
  rw [hpull]
  have hpow := sum_powerset_chi_mul_chi (R := ℂ) (univ : Finset (Fin n)) y x
  have huniv : (univ : Finset (Fin n)).powerset = univ := by ext S; simp
  rw [huniv, card_univ, Fintype.card_fin] at hpow
  rw [hpow]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, ite_eq_left (fun _ _ => rfl)]
    ring
  · rw [ite_eq_right hyx, ite_eq_right (fun h => hyx (funext fun i => h i (mem_univ i))),
      mul_zero]

private theorem parseval_complex {n : ℕ} (u : BitString n → ℂ) :
    ∑ x : BitString n, ‖u x‖ ^ 2 =
      (2 : ℝ) ^ n * ∑ S : Finset (Fin n), ‖fourierCoeffC u S‖ ^ 2 := by
  have hC : ((∑ x : BitString n, ‖u x‖ ^ 2 : ℝ) : ℂ) =
      (((2 : ℝ) ^ n * ∑ S : Finset (Fin n), ‖fourierCoeffC u S‖ ^ 2 : ℝ) : ℂ) := by
    have hlhs : ((∑ x : BitString n, ‖u x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : BitString n, u x * starRingEnd ℂ (u x) := by
      push_cast
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    have hrhs : (((2 : ℝ) ^ n * ∑ S : Finset (Fin n), ‖fourierCoeffC u S‖ ^ 2 : ℝ) : ℂ) =
        (2 : ℂ) ^ n * ∑ S : Finset (Fin n),
          fourierCoeffC u S * starRingEnd ℂ (fourierCoeffC u S) := by
      push_cast
      congr 1
      refine sum_congr rfl fun S _ => ?_
      rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    rw [hlhs, hrhs, mul_sum]
    conv_lhs =>
      arg 2; ext x
      rw [← sum_fourierCoeffC_mul_chi u x, map_sum, sum_mul]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    have hinner (T : Finset (Fin n)) :
        ∑ x : BitString n, fourierCoeffC u S * chi ℂ S x *
            starRingEnd ℂ (fourierCoeffC u T * chi ℂ T x) =
          if S = T then (2 : ℂ) ^ n * (fourierCoeffC u S * starRingEnd ℂ (fourierCoeffC u S))
          else 0 := by
      have hpull : ∑ x : BitString n, fourierCoeffC u S * chi ℂ S x *
            starRingEnd ℂ (fourierCoeffC u T * chi ℂ T x) =
          fourierCoeffC u S * starRingEnd ℂ (fourierCoeffC u T) *
            ∑ x : BitString n, chi ℂ S x * chi ℂ T x := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [map_mul, chi_complex_eq_ofReal T x, Complex.conj_ofReal, ← chi_complex_eq_ofReal]
        ring
      rw [hpull, sum_chi_mul_chi_complex]
      split_ifs with hST
      · subst hST; ring
      · simp
    calc ∑ x : BitString n, ∑ T : Finset (Fin n),
            (fourierCoeffC u S * chi ℂ S x * starRingEnd ℂ (fourierCoeffC u T * chi ℂ T x))
        = ∑ T : Finset (Fin n), ∑ x : BitString n,
            fourierCoeffC u S * chi ℂ S x * starRingEnd ℂ (fourierCoeffC u T * chi ℂ T x) :=
          sum_comm
      _ = ∑ T : Finset (Fin n),
            if S = T then (2 : ℂ) ^ n * (fourierCoeffC u S * starRingEnd ℂ (fourierCoeffC u S))
            else 0 := sum_congr rfl fun T _ => hinner T
      _ = (2 : ℂ) ^ n * (fourierCoeffC u S * starRingEnd ℂ (fourierCoeffC u S)) := by
          rw [sum_ite_eq]; simp
  exact_mod_cast hC

/-- Unitary flow `U(t)` diagonal in the Fourier basis with eigenvalue `e^{i |S| t}`. -/
private noncomputable def fourierFlow {n : ℕ} (t : ℝ) (u : BitString n → ℂ) : BitString n → ℂ :=
  fun x => ∑ S : Finset (Fin n),
    Complex.exp (Complex.I * (S.card : ℂ) * (t : ℂ)) * fourierCoeffC u S * chi ℂ S x

private theorem fourierCoeffC_fourierFlow {n : ℕ} (t : ℝ) (u : BitString n → ℂ)
    (T : Finset (Fin n)) :
    fourierCoeffC (fourierFlow t u) T =
      Complex.exp (Complex.I * (T.card : ℂ) * (t : ℂ)) * fourierCoeffC u T := by
  rw [fourierCoeffC]
  simp only [fourierFlow, sum_mul]
  rw [sum_comm]
  have hinner (S : Finset (Fin n)) :
      ∑ x : BitString n,
        Complex.exp (Complex.I * (S.card : ℂ) * (t : ℂ)) * fourierCoeffC u S *
          chi ℂ S x * chi ℂ T x =
        if S = T then (2 : ℂ) ^ n *
          (Complex.exp (Complex.I * (T.card : ℂ) * (t : ℂ)) * fourierCoeffC u T) else 0 := by
    have hpull : ∑ x : BitString n,
        Complex.exp (Complex.I * (S.card : ℂ) * (t : ℂ)) * fourierCoeffC u S *
          chi ℂ S x * chi ℂ T x =
        Complex.exp (Complex.I * (S.card : ℂ) * (t : ℂ)) * fourierCoeffC u S *
          ∑ x : BitString n, chi ℂ S x * chi ℂ T x := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    rw [hpull, sum_chi_mul_chi_complex]
    split_ifs with hST
    · subst hST; ring
    · simp
  exact inv_two_pow_mul_sum_ite_eq n T _ _ hinner

private theorem norm_sq_fourierFlow {n : ℕ} (t : ℝ) (u : BitString n → ℂ) :
    ∑ x : BitString n, ‖fourierFlow t u x‖ ^ 2 = ∑ x : BitString n, ‖u x‖ ^ 2 := by
  rw [parseval_complex, parseval_complex]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeffC_fourierFlow, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * (S.card : ℂ) * (t : ℂ))‖ = 1 := by
    have harg : Complex.I * (S.card : ℂ) * (t : ℂ) =
        (((S.card : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, one_mul]

private theorem hypercube_commutator_bound {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) {M : ℝ} (hM : 0 ≤ M) (hpM : ∀ x, |p x| ≤ M)
    (u v : BitString n → ℝ) :
    |∑ x : BitString n, ∑ i : Fin n,
        u x * (p x - p (update x i (!x i))) * v (update x i (!x i))| ≤
      2 * (d : ℝ) * M * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2) := by
  classical
  let uc : BitString n → ℂ := fun x => (u x : ℂ)
  let vc : BitString n → ℂ := fun x => (v x : ℂ)
  let pc : BitString n → ℂ := fun x => (p x : ℂ)
  let g (t : ℝ) : ℂ :=
    ∑ x : BitString n, starRingEnd ℂ (fourierFlow t uc x) * pc x * fourierFlow t vc x
  have hg_bound (t : ℝ) : ‖g t‖ ≤ M * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2) := by
    calc ‖g t‖
        ≤ ∑ x : BitString n,
            ‖starRingEnd ℂ (fourierFlow t uc x) * pc x * fourierFlow t vc x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x : BitString n, M * (‖fourierFlow t uc x‖ * ‖fourierFlow t vc x‖) := by
          refine sum_le_sum fun x _ => ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          have hp' : ‖pc x‖ ≤ M := by simpa [pc] using hpM x
          have h1 : ‖fourierFlow t uc x‖ * ‖pc x‖ * ‖fourierFlow t vc x‖ =
              ‖pc x‖ * (‖fourierFlow t uc x‖ * ‖fourierFlow t vc x‖) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right hp' (by positivity)
      _ = M * ∑ x : BitString n, ‖fourierFlow t uc x‖ * ‖fourierFlow t vc x‖ :=
          (mul_sum _ _ _).symm
      _ ≤ M * (√(∑ x, ‖fourierFlow t uc x‖ ^ 2) * √(∑ x, ‖fourierFlow t vc x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ _ _) hM
      _ = M * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2) := by
          rw [norm_sq_fourierFlow, norm_sq_fourierFlow]
          have hu : ∑ x : BitString n, ‖uc x‖ ^ 2 = ∑ x, u x ^ 2 := by
            refine sum_congr rfl fun x _ => by simp [uc]
          have hv : ∑ x : BitString n, ‖vc x‖ ^ 2 = ∑ x, v x ^ 2 := by
            refine sum_congr rfl fun x _ => by simp [vc]
          rw [hu, hv]; ring
  have htriple (S₁ S₂ T : Finset (Fin n)) :
      ∑ x : BitString n, chi ℂ S₁ x * chi ℂ T x * chi ℂ S₂ x =
        if symmDiff S₁ S₂ = T then (2 : ℂ) ^ n else 0 := by
    have hmul (x : BitString n) : chi ℂ S₁ x * chi ℂ T x * chi ℂ S₂ x =
        chi ℂ (symmDiff S₁ S₂) x * chi ℂ T x := by
      have h12 : chi ℂ S₁ x * chi ℂ S₂ x = chi ℂ (symmDiff S₁ S₂) x := by
        have hr := chi_mul_chi S₁ S₂ x (R := ℝ)
        simpa [chi_complex_eq_ofReal] using congrArg Complex.ofReal hr
      calc chi ℂ S₁ x * chi ℂ T x * chi ℂ S₂ x
          = (chi ℂ S₁ x * chi ℂ S₂ x) * chi ℂ T x := by ring
        _ = chi ℂ (symmDiff S₁ S₂) x * chi ℂ T x := by rw [h12]
    simp_rw [hmul]
    exact sum_chi_mul_chi_complex (symmDiff S₁ S₂) T
  have hp_expand (x : BitString n) :
      pc x = ∑ T : Finset (Fin n), (fourierCoeff p T : ℂ) * chi ℂ T x := by
    have hr := sum_fourierCoeff_mul_chi p x
    have hc := congrArg Complex.ofReal hr.symm
    simpa [pc, chi_complex_eq_ofReal] using hc
  have hg_fourier (t : ℝ) :
      g t = (2 : ℂ) ^ n * ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
        Complex.exp (Complex.I * (((S₂.card : ℤ) - (S₁.card : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
            (fourierCoeff p (symmDiff S₁ S₂) : ℂ)) := by
    have h1 (x : BitString n) :
        starRingEnd ℂ (fourierFlow t uc x) * pc x * fourierFlow t vc x =
          ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n), ∑ T : Finset (Fin n),
            Complex.exp (Complex.I * (((S₂.card : ℤ) - (S₁.card : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
              (starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
                (fourierCoeff p T : ℂ)) *
              (chi ℂ S₁ x * chi ℂ T x * chi ℂ S₂ x) := by
      simp only [fourierFlow, hp_expand x, map_sum]
      rw [sum_mul, sum_mul]
      refine sum_congr rfl fun S₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun S₂ _ => ?_
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun T _ => ?_
      rw [map_mul, map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
        Complex.conj_natCast, Complex.conj_ofReal]
      have hchiS₁ : (starRingEnd ℂ) (chi ℂ S₁ x) = chi ℂ S₁ x := by
        rw [chi_complex_eq_ofReal, Complex.conj_ofReal]
      rw [hchiS₁]
      have hexp :
          Complex.exp (-Complex.I * (S₁.card : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * (S₂.card : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * (((S₂.card : ℤ) - (S₁.card : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hterm :
          Complex.exp (-Complex.I * (S₁.card : ℂ) * (t : ℂ)) *
              starRingEnd ℂ (fourierCoeffC uc S₁) * chi ℂ S₁ x *
              ((fourierCoeff p T : ℂ) * chi ℂ T x) *
              (Complex.exp (Complex.I * (S₂.card : ℂ) * (t : ℂ)) *
                fourierCoeffC vc S₂ * chi ℂ S₂ x) =
            (Complex.exp (-Complex.I * (S₁.card : ℂ) * (t : ℂ)) *
                Complex.exp (Complex.I * (S₂.card : ℂ) * (t : ℂ))) *
              (starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
                (fourierCoeff p T : ℂ)) *
              (chi ℂ S₁ x * chi ℂ T x * chi ℂ S₂ x) := by ring
      rw [hterm]
      rw [hexp]
    simp only [g]
    simp_rw [h1]
    rw [sum_comm]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    conv_lhs => arg 2; ext S₁; arg 2; ext S₂; rw [sum_comm]
    rw [mul_sum]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun S₂ _ => ?_
    have hpull (T : Finset (Fin n)) :
        ∑ x : BitString n,
          Complex.exp (Complex.I * (((S₂.card : ℤ) - (S₁.card : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
            (starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
              (fourierCoeff p T : ℂ)) *
            (chi ℂ S₁ x * chi ℂ T x * chi ℂ S₂ x) =
          if symmDiff S₁ S₂ = T then
            (2 : ℂ) ^ n *
              (Complex.exp (Complex.I * (((S₂.card : ℤ) - (S₁.card : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
                (starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
                  (fourierCoeff p T : ℂ)))
          else 0 := by
      rw [← mul_sum, htriple]
      split_ifs <;> ring
    simp_rw [hpull]
    rw [sum_ite_eq]
    simp
  let coeff (k : ℤ) : ℂ :=
    (2 : ℂ) ^ n * ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
      if (S₂.card : ℤ) - (S₁.card : ℤ) = k then
        starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
          (fourierCoeff p (symmDiff S₁ S₂) : ℂ)
      else 0
  have hsupport (S₁ S₂ : Finset (Fin n))
      (hne : fourierCoeff p (symmDiff S₁ S₂) ≠ 0) :
      (S₂.card : ℤ) - (S₁.card : ℤ) ∈ Icc (-(d : ℤ)) d := by
    have hcard_le : (symmDiff S₁ S₂).card ≤ d := by
      by_contra hgt
      exact hne (fourierCoeff_eq_zero_of_mem_lowDegree hp (Nat.lt_of_not_le hgt))
    have h1 : S₂.card ≤ S₁.card + (symmDiff S₁ S₂).card := by
      calc S₂.card ≤ (S₁ ∪ symmDiff S₁ S₂).card :=
            card_le_card (fun i hi => by
              by_cases hi1 : i ∈ S₁
              · exact mem_union_left _ hi1
              · exact mem_union_right _ (mem_symmDiff.mpr (Or.inr ⟨hi, hi1⟩)))
        _ ≤ S₁.card + (symmDiff S₁ S₂).card := card_union_le _ _
    have h2 : S₁.card ≤ S₂.card + (symmDiff S₁ S₂).card := by
      calc S₁.card ≤ (S₂ ∪ symmDiff S₁ S₂).card :=
            card_le_card (fun i hi => by
              by_cases hi2 : i ∈ S₂
              · exact mem_union_left _ hi2
              · exact mem_union_right _ (mem_symmDiff.mpr (Or.inl ⟨hi, hi2⟩)))
        _ ≤ S₂.card + (symmDiff S₁ S₂).card := card_union_le _ _
    rw [mem_Icc]
    omega
  have hg_eq_trig (t : ℝ) :
      g t = ∑ k ∈ Icc (-(d : ℤ)) d, coeff k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by
    rw [hg_fourier t, mul_sum]
    simp only [coeff, mul_sum, sum_mul]
    conv_rhs => rw [sum_comm]
    conv_rhs => arg 2; ext S₁; rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => sum_congr rfl fun S₂ _ => ?_
    by_cases hne : fourierCoeff p (symmDiff S₁ S₂) = 0
    · simp [hne]
    · have hmem := hsupport S₁ S₂ hne
      have hite (k : ℤ) :
          (2 : ℂ) ^ n *
            (if (S₂.card : ℤ) - (S₁.card : ℤ) = k then
              starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
                (fourierCoeff p (symmDiff S₁ S₂) : ℂ)
            else 0) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
          if k = (S₂.card : ℤ) - (S₁.card : ℤ) then
            (2 : ℂ) ^ n *
              (Complex.exp (Complex.I * (((S₂.card : ℤ) - (S₁.card : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
                (starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
                  (fourierCoeff p (symmDiff S₁ S₂) : ℂ)))
          else 0 := by
        split_ifs with h1 h2 h2
        · subst h2; ring
        · exact (h2 h1.symm).elim
        · exact (h1 h2.symm).elim
        · simp
      simp_rw [hite]
      rw [sum_ite_eq']
      simp [hmem]
  have hbern := bernstein_trigPoly d coeff (M * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2))
    (by positivity) (fun t => by rw [← hg_eq_trig t]; exact hg_bound t)
  have hderiv_eq :
      ∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * coeff k =
        (2 : ℂ) ^ n * ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
          (((S₂.card : ℤ) - (S₁.card : ℤ) : ℤ) : ℂ) *
            (starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
              (fourierCoeff p (symmDiff S₁ S₂) : ℂ)) := by
    simp only [coeff, mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => sum_congr rfl fun S₂ _ => ?_
    by_cases hne : fourierCoeff p (symmDiff S₁ S₂) = 0
    · simp [hne]
    · have hmem := hsupport S₁ S₂ hne
      have hite (k : ℤ) :
          (k : ℂ) * ((2 : ℂ) ^ n *
            if (S₂.card : ℤ) - (S₁.card : ℤ) = k then
              starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
                (fourierCoeff p (symmDiff S₁ S₂) : ℂ)
            else 0) =
          if k = (S₂.card : ℤ) - (S₁.card : ℤ) then
            (2 : ℂ) ^ n *
              ((((S₂.card : ℤ) - (S₁.card : ℤ) : ℤ) : ℂ) *
                (starRingEnd ℂ (fourierCoeffC uc S₁) * fourierCoeffC vc S₂ *
                  (fourierCoeff p (symmDiff S₁ S₂) : ℂ)))
          else 0 := by
        split_ifs with h1 h2 h2
        · subst h2; ring
        · exact (h2 h1.symm).elim
        · exact (h1 h2.symm).elim
        · simp
      simp_rw [hite]
      rw [sum_ite_eq']
      simp [hmem]
  have hH_chi (S : Finset (Fin n)) (x : BitString n) :
      ∑ i : Fin n, chi ℂ S (update x i (!x i)) =
        ((n : ℂ) - 2 * (S.card : ℂ)) * chi ℂ S x := by
    have hflip (i : Fin n) :
        chi ℂ S (update x i (!x i)) = (if i ∈ S then -1 else 1) * chi ℂ S x := by
      have hupd : update x i (!x i) = x + fun j => decide (j = i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          rw [update_self, Pi.add_apply]
          have hd : decide (j = j) = true := decide_eq_true rfl
          rw [hd]
          cases x j <;> rfl
        · rw [Function.update_of_ne hj, Pi.add_apply]
          have hd : decide (j = i) = false := decide_eq_false hj
          rw [hd]
          cases x j <;> rfl
      rw [hupd, chi_add, mul_comm]
      congr 1
      simp only [chi]
      by_cases hiS : i ∈ S
      · rw [ite_eq_left hiS, prod_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact (h hiS).elim
      · rw [ite_eq_right hiS]
        refine prod_eq_one fun j hj => ?_
        have hji : j ≠ i := fun h => hiS (h ▸ hj)
        simp [hji]
    simp_rw [hflip, ← sum_mul]
    congr 1
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (univ.filter (fun i : Fin n => i ∈ S)).card = S.card := by
      congr 1; ext i; simp
    have h2 : (univ.filter (fun i : Fin n => i ∉ S)).card = n - S.card := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i ∈ S)
      rw [card_univ, Fintype.card_fin, h1] at h
      omega
    have hle : S.card ≤ n := by simpa using card_le_univ S
    rw [h1, h2, Nat.cast_sub hle]
    ring
  have hH_expand (w : BitString n → ℂ) (x : BitString n) :
      ∑ i : Fin n, w (update x i (!x i)) =
        ∑ S : Finset (Fin n),
          ((n : ℂ) - 2 * (S.card : ℂ)) * fourierCoeffC w S * chi ℂ S x := by
    conv_lhs => arg 2; ext i; rw [← sum_fourierCoeffC_mul_chi w (update x i (!x i))]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [← mul_sum, hH_chi S x]
    ring
  have hcomm_eq :
      ((∑ x : BitString n, ∑ i : Fin n,
          u x * (p x - p (update x i (!x i))) * v (update x i (!x i)) : ℝ) : ℂ) =
        (-2) * ∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * coeff k := by
    have hsplit :
        ((∑ x : BitString n, ∑ i : Fin n,
            u x * (p x - p (update x i (!x i))) * v (update x i (!x i)) : ℝ) : ℂ) =
          (∑ x : BitString n,
              starRingEnd ℂ (uc x) * pc x * (∑ i : Fin n, vc (update x i (!x i)))) -
          (∑ x : BitString n,
              starRingEnd ℂ (∑ i : Fin n, uc (update x i (!x i))) * pc x * vc x) := by
      have hswap :
          ∑ x : BitString n, ∑ i : Fin n,
              u x * p (update x i (!x i)) * v (update x i (!x i)) =
          ∑ x : BitString n, ∑ i : Fin n, u (update x i (!x i)) * p x * v x := by
        rw [sum_comm]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        let F : BitString n → ℝ := fun x => u (update x i (!x i)) * p x * v x
        have hbi : ∑ x : BitString n, F (update x i (!x i)) = ∑ x : BitString n, F x :=
          sum_update_not i F
        rw [← hbi]
        refine sum_congr rfl fun x _ => ?_
        have hidem : update (update x i (!x i)) i (!(update x i (!x i) i)) = x := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        simp [F]
      have hdiff :
          ∑ x : BitString n, ∑ i : Fin n,
              u x * (p x - p (update x i (!x i))) * v (update x i (!x i)) =
          (∑ x : BitString n, u x * p x * ∑ i : Fin n, v (update x i (!x i))) -
          (∑ x : BitString n, (∑ i : Fin n, u (update x i (!x i))) * p x * v x) := by
        have h1 : ∀ x i, u x * (p x - p (update x i (!x i))) * v (update x i (!x i)) =
            u x * p x * v (update x i (!x i)) -
              u x * p (update x i (!x i)) * v (update x i (!x i)) :=
          fun _ _ => by ring
        simp_rw [h1, sum_sub_distrib]
        rw [hswap]
        congr 1
        · refine sum_congr rfl fun x _ => by rw [← mul_sum]
        · refine sum_congr rfl fun x _ => by simp only [sum_mul]
      rw [hdiff]
      push_cast
      simp [uc, vc, pc]
    rw [hsplit, hderiv_eq]
    have hform (a b : BitString n → ℂ) :
        ∑ x : BitString n, starRingEnd ℂ (a x) * pc x * b x =
          (2 : ℂ) ^ n * ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
            starRingEnd ℂ (fourierCoeffC a S₁) * fourierCoeffC b S₂ *
              (fourierCoeff p (symmDiff S₁ S₂) : ℂ) := by
      have hexp (x : BitString n) :
          starRingEnd ℂ (a x) * pc x * b x =
            ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n), ∑ T : Finset (Fin n),
              (starRingEnd ℂ (fourierCoeffC a S₁) * fourierCoeffC b S₂ *
                (fourierCoeff p T : ℂ)) *
                (chi ℂ S₁ x * chi ℂ T x * chi ℂ S₂ x) := by
        conv_lhs =>
          rw [← sum_fourierCoeffC_mul_chi a x, ← sum_fourierCoeffC_mul_chi b x, hp_expand x]
        simp only [map_sum]
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun S₁ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun S₂ _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun T _ => ?_
        rw [map_mul]
        have hchiS₁ : (starRingEnd ℂ) (chi ℂ S₁ x) = chi ℂ S₁ x := by
          rw [chi_complex_eq_ofReal, Complex.conj_ofReal]
        rw [hchiS₁]
        ring
      simp_rw [hexp]
      rw [sum_comm]
      conv_lhs => arg 2; ext S₁; rw [sum_comm]
      conv_lhs => arg 2; ext S₁; arg 2; ext S₂; rw [sum_comm]
      rw [mul_sum]
      refine sum_congr rfl fun S₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun S₂ _ => ?_
      have hpull (T : Finset (Fin n)) :
          ∑ x : BitString n,
            (starRingEnd ℂ (fourierCoeffC a S₁) * fourierCoeffC b S₂ *
              (fourierCoeff p T : ℂ)) *
              (chi ℂ S₁ x * chi ℂ T x * chi ℂ S₂ x) =
            if symmDiff S₁ S₂ = T then
              (2 : ℂ) ^ n * (starRingEnd ℂ (fourierCoeffC a S₁) * fourierCoeffC b S₂ *
                (fourierCoeff p T : ℂ))
            else 0 := by
        rw [← mul_sum, htriple]
        split_ifs <;> ring
      simp_rw [hpull]
      rw [sum_ite_eq]
      simp
    have hfc_H (w : BitString n → ℂ) (S : Finset (Fin n)) :
        fourierCoeffC (fun x => ∑ i : Fin n, w (update x i (!x i))) S =
          ((n : ℂ) - 2 * (S.card : ℂ)) * fourierCoeffC w S := by
      conv_lhs => rw [fourierCoeffC]
      simp_rw [hH_expand w, sum_mul]
      rw [sum_comm]
      have hinner (T : Finset (Fin n)) :
          ∑ x : BitString n, ((n : ℂ) - 2 * (T.card : ℂ)) * fourierCoeffC w T *
              chi ℂ T x * chi ℂ S x =
            if T = S then (2 : ℂ) ^ n * (((n : ℂ) - 2 * (S.card : ℂ)) * fourierCoeffC w S)
            else 0 := by
        have hpull : ∑ x : BitString n, ((n : ℂ) - 2 * (T.card : ℂ)) * fourierCoeffC w T *
              chi ℂ T x * chi ℂ S x =
            ((n : ℂ) - 2 * (T.card : ℂ)) * fourierCoeffC w T *
              ∑ x : BitString n, chi ℂ T x * chi ℂ S x := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
        rw [hpull, sum_chi_mul_chi_complex]
        split_ifs with hTS
        · subst hTS; ring
        · simp
      exact inv_two_pow_mul_sum_ite_eq n S _ _ hinner
    rw [hform uc (fun x => ∑ i : Fin n, vc (update x i (!x i))),
      hform (fun x => ∑ i : Fin n, uc (update x i (!x i))) vc]
    simp_rw [hfc_H]
    rw [← mul_sub, mul_left_comm (-2 : ℂ) ((2 : ℂ) ^ n)]
    congr 1
    rw [← sum_sub_distrib]
    conv_rhs => rw [mul_sum]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [← sum_sub_distrib]
    conv_rhs => rw [mul_sum]
    refine sum_congr rfl fun S₂ _ => ?_
    simp only [map_mul, map_sub, map_natCast, map_ofNat]
    push_cast
    ring
  have hnorm := congrArg norm hcomm_eq
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_neg, Complex.norm_ofNat] at hnorm
  rw [hnorm]
  calc 2 * ‖∑ k ∈ Icc (-(d : ℤ)) d, (k : ℂ) * coeff k‖
      ≤ 2 * ((d : ℝ) * (M * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2))) :=
        mul_le_mul_of_nonneg_left hbern (by norm_num)
    _ = 2 * (d : ℝ) * M * √(∑ x, u x ^ 2) * √(∑ x, v x ^ 2) := by ring

/-! ### Spectral sensitivity vs. approximate degree and quadratic degree bounds -/

/-- Spectral sensitivity is bounded linearly by `ε`-approximate degree (`{0, 1}` error `ε < 1/2`):
`(1 - 2ε) · λ(f) ≤ (1 + 2ε) · approxDegree ε f`. -/
theorem one_sub_two_mul_spectralSensitivity_le_approxDegree {n : ℕ}
    (f : BooleanFunction n) {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    (1 - 2 * (ε : ℝ)) * spectralSensitivity f ≤
      (1 + 2 * (ε : ℝ)) * (approxDegree ε f : ℝ) := by
  set d := approxDegree ε f
  obtain ⟨p₀, hp₀_deg, hp₀_approx⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  let p : BitString n → ℝ := fun x => 1 - 2 * p₀ x
  have hp_deg : p ∈ lowDegree ℝ (Fin n) d :=
    Submodule.sub_mem _ (const_mem_lowDegree d 1) (Submodule.smul_mem _ (2 : ℝ) hp₀_deg)
  have hp_approx (x : BitString n) : |signVal (f x) - p x| ≤ 2 * (ε : ℝ) := by
    have hx := hp₀_approx x
    have hdiff : signVal (f x) - p x = 2 * (p₀ x - bitVal ℝ (f x)) := by
      cases f x <;> simp [p, signVal, bitVal]; ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpM (x : BitString n) : |p x| ≤ 1 + 2 * (ε : ℝ) := by
    have hx := hp_approx x
    have hs : |signVal (f x)| = 1 := by cases f x <;> simp [signVal]
    have htri : |p x| ≤ |signVal (f x)| + |signVal (f x) - p x| := by
      have := abs_sub_abs_le_abs_sub (p x) (signVal (f x))
      rw [abs_sub_comm (p x) (signVal (f x))] at this
      linarith
    linarith
  have hK : 0 ≤ (1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ)) * (d : ℝ) := by
    have h1 : 0 < 1 - 2 * (ε : ℝ) := by linarith
    positivity
  suffices hspec : spectralSensitivity f ≤ (1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ)) * (d : ℝ) by
    have h1 : 0 < 1 - 2 * (ε : ℝ) := by linarith
    calc (1 - 2 * (ε : ℝ)) * spectralSensitivity f
        ≤ (1 - 2 * (ε : ℝ)) * ((1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ)) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hspec h1.le
      _ = (1 + 2 * (ε : ℝ)) * (d : ℝ) := by field_simp
  refine spectralSensitivity_le_of_forall_sum_le hK fun u w hu hw hu1 hw1 => ?_
  let u0 : BitString n → ℝ := fun x => if f x = false then u x else 0
  let u1 : BitString n → ℝ := fun x => if f x = true then u x else 0
  let w0 : BitString n → ℝ := fun x => if f x = false then w x else 0
  let w1 : BitString n → ℝ := fun x => if f x = true then w x else 0
  have hsens_iff (x : BitString n) (i : Fin n) :
      i ∈ sensitiveCoords f x ↔ f (update x i (!x i)) ≠ f x :=
    mem_sensitiveCoords
  have hsplit :
      ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i)) =
        (∑ x, ∑ i : Fin n, u0 x * w1 (update x i (!x i))) +
        (∑ x, ∑ i : Fin n, u1 x * w0 (update x i (!x i))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, ← univ_inter (sensitiveCoords f x), ← sum_ite_mem]
    refine sum_congr rfl fun i _ => ?_
    simp only [hsens_iff, u0, u1, w0, w1]
    by_cases hfx : f x <;> by_cases hfy : f (update x i (!x i)) <;> simp [hfx, hfy]
  have hpart01 :
      2 * (1 - 2 * (ε : ℝ)) * ∑ x, ∑ i : Fin n, u0 x * w1 (update x i (!x i)) ≤
        2 * (d : ℝ) * (1 + 2 * (ε : ℝ)) * √(∑ x, u0 x ^ 2) * √(∑ x, w1 x ^ 2) := by
    have hle : 2 * (1 - 2 * (ε : ℝ)) * ∑ x, ∑ i : Fin n, u0 x * w1 (update x i (!x i)) ≤
        ∑ x, ∑ i : Fin n, u0 x * (p x - p (update x i (!x i))) * w1 (update x i (!x i)) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      simp only [u0, w1]
      split_ifs with hfx hfy
      · have hpx : 1 - 2 * (ε : ℝ) ≤ p x := by
          have := (abs_le.mp (hp_approx x)).2; simp [hfx, signVal] at this; linarith
        have hpy : p (update x i (!x i)) ≤ -(1 - 2 * (ε : ℝ)) := by
          have := (abs_le.mp (hp_approx (update x i (!x i)))).1; simp [hfy, signVal] at this
          linarith
        have hdiff : 2 * (1 - 2 * (ε : ℝ)) ≤ p x - p (update x i (!x i)) := by linarith
        have hnn : 0 ≤ u x * w (update x i (!x i)) := mul_nonneg (hu x) (hw _)
        nlinarith
      · simp
      · simp
      · simp
    exact hle.trans ((le_abs_self _).trans
      (hypercube_commutator_bound hp_deg (by positivity) hpM u0 w1))
  have hpart10 :
      2 * (1 - 2 * (ε : ℝ)) * ∑ x, ∑ i : Fin n, u1 x * w0 (update x i (!x i)) ≤
        2 * (d : ℝ) * (1 + 2 * (ε : ℝ)) * √(∑ x, u1 x ^ 2) * √(∑ x, w0 x ^ 2) := by
    have hle : 2 * (1 - 2 * (ε : ℝ)) * ∑ x, ∑ i : Fin n, u1 x * w0 (update x i (!x i)) ≤
        -(∑ x, ∑ i : Fin n, u1 x * (p x - p (update x i (!x i))) * w0 (update x i (!x i))) := by
      rw [← sum_neg_distrib, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_neg_distrib, mul_sum]
      refine sum_le_sum fun i _ => ?_
      simp only [u1, w0]
      split_ifs with hfx hfy
      · have hpx : p x ≤ -(1 - 2 * (ε : ℝ)) := by
          have := (abs_le.mp (hp_approx x)).1; simp [hfx, signVal] at this; linarith
        have hpy : 1 - 2 * (ε : ℝ) ≤ p (update x i (!x i)) := by
          have := (abs_le.mp (hp_approx (update x i (!x i)))).2; simp [hfy, signVal] at this
          linarith
        have hdiff : 2 * (1 - 2 * (ε : ℝ)) ≤ -(p x - p (update x i (!x i))) := by linarith
        have hnn : 0 ≤ u x * w (update x i (!x i)) := mul_nonneg (hu x) (hw _)
        nlinarith
      · simp
      · simp
      · simp
    exact hle.trans ((neg_le_abs _).trans
      (hypercube_commutator_bound hp_deg (by positivity) hpM u1 w0))
  have hu_sum : ∑ x, u0 x ^ 2 + ∑ x, u1 x ^ 2 = 1 := by
    rw [← sum_add_distrib, ← hu1]
    refine sum_congr rfl fun x _ => by cases hfx : f x <;> simp [u0, u1, hfx]
  have hw_sum : ∑ x, w1 x ^ 2 + ∑ x, w0 x ^ 2 = 1 := by
    rw [← sum_add_distrib, ← hw1]
    refine sum_congr rfl fun x _ => by cases hfx : f x <;> simp [w0, w1, hfx]
  have hcs : √(∑ x, u0 x ^ 2) * √(∑ x, w1 x ^ 2) + √(∑ x, u1 x ^ 2) * √(∑ x, w0 x ^ 2) ≤ 1 := by
    have h1 := two_mul_le_add_sq (√(∑ x, u0 x ^ 2)) (√(∑ x, w1 x ^ 2))
    have h2 := two_mul_le_add_sq (√(∑ x, u1 x ^ 2)) (√(∑ x, w0 x ^ 2))
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h1 h2
    linarith
  have h1eps : 0 < 1 - 2 * (ε : ℝ) := by linarith
  have hsum_le :
      (1 - 2 * (ε : ℝ)) * ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i)) ≤
        (1 + 2 * (ε : ℝ)) * (d : ℝ) := by
    rw [hsplit]
    have hadd : (1 - 2 * (ε : ℝ)) * (∑ x, ∑ i : Fin n, u0 x * w1 (update x i (!x i)) +
        ∑ x, ∑ i : Fin n, u1 x * w0 (update x i (!x i))) ≤
        (d : ℝ) * (1 + 2 * (ε : ℝ)) *
          (√(∑ x, u0 x ^ 2) * √(∑ x, w1 x ^ 2) + √(∑ x, u1 x ^ 2) * √(∑ x, w0 x ^ 2)) := by
      linarith
    have hprod : (d : ℝ) * (1 + 2 * (ε : ℝ)) *
        (√(∑ x, u0 x ^ 2) * √(∑ x, w1 x ^ 2) + √(∑ x, u1 x ^ 2) * √(∑ x, w0 x ^ 2)) ≤
        (d : ℝ) * (1 + 2 * (ε : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    linarith
  calc ∑ x, ∑ i ∈ sensitiveCoords f x, u x * w (update x i (!x i))
      ≤ ((1 + 2 * (ε : ℝ)) * (d : ℝ)) / (1 - 2 * (ε : ℝ)) := (le_div_iff₀ h1eps).mpr (by linarith)
    _ = (1 + 2 * (ε : ℝ)) / (1 - 2 * (ε : ℝ)) * (d : ℝ) := by ring

/-- **Aaronson–Ben-David–Kothari–Rao–Tal quadratic degree bound**: for every Boolean function
`f : BooleanFunction n`, `deg(f) ≤ 4 · adeg_{1/6}(f)²` (where `1/6 = (1/3)/2` in `{0, 1}` error
corresponds to `{±1}` error `1/3`). -/
theorem degree_le_four_mul_approxDegree_sq {n : ℕ} (f : BooleanFunction n) :
    degree f ≤ 4 * approxDegree ((1 / 3 : ℝ≥0) / 2) f ^ 2 := by
  have h1 := degree_le_spectralSensitivity_sq f
  have hcoe : (((1 / 3 : ℝ≥0) / 2 : ℝ≥0) : ℝ) = 1 / 6 := by push_cast; norm_num
  have h2 := one_sub_two_mul_spectralSensitivity_le_approxDegree f
    (ε := (1 / 3 : ℝ≥0) / 2) (by rw [hcoe]; norm_num)
  rw [hcoe] at h2
  have hspec : spectralSensitivity f ≤ 2 * (approxDegree ((1 / 3 : ℝ≥0) / 2) f : ℝ) := by
    linarith
  have hsq : (degree f : ℝ) ≤ 4 * (approxDegree ((1 / 3 : ℝ≥0) / 2) f : ℝ) ^ 2 := by
    calc (degree f : ℝ)
        ≤ spectralSensitivity f ^ 2 := h1
      _ ≤ (2 * (approxDegree ((1 / 3 : ℝ≥0) / 2) f : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (spectralSensitivity_nonneg f) hspec 2
      _ = 4 * (approxDegree ((1 / 3 : ℝ≥0) / 2) f : ℝ) ^ 2 := by ring
  exact_mod_cast hsq

/-- **Nisan–Szegedy quadratic block-sensitivity bound** at `{0, 1}` error `1/6`:
`bs(f) ≤ 3 · adeg_{1/6}(f)²`. -/
theorem blockSensitivity_le_three_mul_approxDegree_sq {n : ℕ} (f : BooleanFunction n) :
    blockSensitivity f ≤ 3 * approxDegree ((1 / 3 : ℝ≥0) / 2) f ^ 2 := by
  have hns := one_sub_two_mul_mul_blockSensitivity_le (f := f) (ε := (1 / 3 : ℝ≥0) / 2)
  have hcoe : (((1 / 3 : ℝ≥0) / 2 : ℝ≥0) : ℝ) = 1 / 6 := by push_cast; norm_num
  rw [hcoe] at hns
  have hreal : (blockSensitivity f : ℝ) ≤ 3 * (approxDegree ((1 / 3 : ℝ≥0) / 2) f : ℝ) ^ 2 := by
    linarith
  exact_mod_cast hreal

end QueryComplexity

end Cslib
