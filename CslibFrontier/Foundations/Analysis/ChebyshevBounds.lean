module
-- upstream: candidate

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Chebyshev Orthogonality and Real/Complex Growth Bounds

This module proves discrete orthogonality of Chebyshev polynomials of the first kind on the
Chebyshev nodes, Chebyshev expansion coefficient bounds for univariate real polynomials bounded
on `[-1, 1]`, and explicit real and complex growth inequalities outside `[-1, 1]`.

## Main results

- `CslibFrontier.Foundations.Analysis.abs_eval_le_of_bound_Icc_real`: growth bound for
  `|q.eval x|` at real `x ≥ 1` given `|q| ≤ B` on `[-1, 1]`.
- `CslibFrontier.Foundations.Analysis.norm_aeval_le_of_bound_Icc_complex`: growth bound for
  `‖Polynomial.aeval z q‖` at complex `z` with `‖z‖ ≤ r` given `|q| ≤ B` on `[-1, 1]`.
-/

public section

namespace CslibFrontier.Foundations.Analysis

open Finset Polynomial
open scoped BigOperators

private lemma eval_sum_eq_cheb {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma sum_cos_chebyshevNodes_eq_zero {M m : ℕ} (hM : 0 < M) (hm0 : 0 < m)
    (hm2 : m < 2 * M) :
    ∑ k ∈ range M, Real.cos (m * ((2 * (k : ℝ) + 1) * Real.pi / (2 * M))) = 0 := by
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let θ₀ : ℝ := m * Real.pi / (2 * M)
  let w : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  let z : ℂ := Complex.exp (((2 * θ₀ : ℝ) : ℂ) * Complex.I)
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨n, hn⟩ := hz1
    have hmul : 2 * θ₀ = n * (2 * Real.pi) := by
      have hr : (n : ℂ) * (2 * Real.pi * Complex.I) =
          ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hr] at hn
      have him := congrArg Complex.im hn
      simpa [Complex.mul_im] using him
    have h1 : (m : ℝ) / M * Real.pi = 2 * (n : ℝ) * Real.pi := by
      simp only [θ₀] at hmul
      have h2 : 2 * ((m : ℝ) * Real.pi / (2 * M)) = (m : ℝ) / M * Real.pi := by
        field_simp [hMR.ne']
      linarith
    have hm_eq : (m : ℝ) = (2 * n : ℤ) * M := by
      have hdiv := mul_right_cancel₀ Real.pi_ne_zero h1
      push_cast; linarith [(div_eq_iff hMR.ne').mp hdiv]
    have hm_int : (m : ℤ) = 2 * n * (M : ℤ) := by exact_mod_cast hm_eq
    have : (0 : ℤ) < m := Int.natCast_pos.mpr hm0
    have : (m : ℤ) < 2 * M := by exact_mod_cast hm2
    have : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    rcases le_or_gt n 0 with _ | _ <;> nlinarith
  have hterm (k : ℕ) :
      Real.cos (m * ((2 * (k : ℝ) + 1) * Real.pi / (2 * M))) = (w * z ^ k).re := by
    have harg : w * z ^ k = Complex.exp (((m * ((2 * (k : ℝ) + 1) * Real.pi / (2 * M)) : ℝ) : ℂ) *
        Complex.I) := by
      simp only [w, z, θ₀, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hMR.ne']; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hsum : (∑ k ∈ range M, Real.cos (m * ((2 * (k : ℝ) + 1) * Real.pi / (2 * M)))) =
      (w * ((z ^ M - 1) / (z - 1))).re := by
    simp_rw [hterm]
    rw [← Complex.re_sum, ← Finset.mul_sum, geom_sum_eq hz_ne]
  rw [hsum]
  have hzM : z ^ M = (-1 : ℂ) ^ m := by
    simp only [z, θ₀, ← Complex.exp_nat_mul]
    have harg : (M : ℂ) * (((2 * (m * Real.pi / (2 * M)) : ℝ) : ℂ) * Complex.I) =
        (m : ℂ) * (Real.pi * Complex.I) := by
      push_cast
      have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      field_simp [hMC]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hzM]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : (-1 : ℂ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp [h1]
  · have h1 : (-1 : ℂ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hzw : z = w ^ 2 := by
      simp only [z, w, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hdiff_ne : w - w⁻¹ ≠ 0 := by
      intro h0
      apply hz_ne
      have hweq : w = w⁻¹ := sub_eq_zero.mp h0
      calc z = w * w := by rw [hzw, sq]
        _ = w * w⁻¹ := by rw [← hweq]
        _ = 1 := mul_inv_cancel₀ hw_ne
    have hfrac : w * ((-1 - 1) / (z - 1)) = (-2 : ℂ) / (w - w⁻¹) := by
      have hfactor : z - 1 = w * (w - w⁻¹) := by rw [hzw, mul_sub, mul_inv_cancel₀ hw_ne, sq]
      rw [hfactor]; field_simp [hw_ne, hdiff_ne]; ring
    have hw_sub : w - w⁻¹ = 2 * (Real.sin θ₀ : ℂ) * Complex.I := by
      simp only [w, ← Complex.exp_neg]
      rw [show -((θ₀ : ℂ) * Complex.I) = (-(θ₀ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_sin]
      ring
    have hsin_ne : Real.sin θ₀ ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (by simp only [θ₀]; positivity) ?_).ne'
      have hlt : ((2 * r + 1 : ℕ) : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hm2
      simp only [θ₀]; rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hsimp : (-2 : ℂ) / (2 * (Real.sin θ₀ : ℂ) * Complex.I) =
        ((1 / Real.sin θ₀ : ℝ) : ℂ) * Complex.I := by
      have hsinC : (Real.sin θ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
      push_cast; field_simp [hsinC, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [h1, hfrac, hw_sub, hsimp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma sum_T_mul_T_chebyshevNodes {d j l : ℕ} (hj : j ≤ d) (hl : l ≤ d) :
    ∑ k ∈ range (d + 1),
      (Chebyshev.T ℝ j).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (d + 1)))) *
      (Chebyshev.T ℝ l).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (d + 1)))) =
    if j = l then (if j = 0 then (d + 1 : ℝ) else (d + 1 : ℝ) / 2) else 0 := by
  have hM : 0 < d + 1 := Nat.succ_pos d
  let θ (k : ℕ) : ℝ := (2 * (k : ℝ) + 1) * Real.pi / (2 * (d + 1 : ℕ))
  let diff : ℕ := if j ≤ l then l - j else j - l
  have hterm (k : ℕ) :
      (Chebyshev.T ℝ j).eval (Real.cos (θ k)) * (Chebyshev.T ℝ l).eval (Real.cos (θ k)) =
      (Real.cos ((j + l : ℕ) * θ k) + Real.cos ((diff : ℕ) * θ k)) * (1 / 2) := by
    rw [Chebyshev.T_real_cos, Chebyshev.T_real_cos]
    simp only [Int.cast_natCast]
    have hcos : Real.cos (j * θ k) * Real.cos (l * θ k) =
        (Real.cos (j * θ k + l * θ k) + Real.cos (j * θ k - l * θ k)) * (1 / 2) := by
      linarith [Real.cos_add (j * θ k) (l * θ k), Real.cos_sub (j * θ k) (l * θ k)]
    rw [hcos]; congr 2
    · congr 1; push_cast; ring
    · by_cases hjl : j ≤ l
      · simp only [diff, hjl, ↓reduceIte]
        rw [Nat.cast_sub hjl, ← Real.cos_neg]; congr 1; ring
      · have hlj : l ≤ j := by omega
        simp only [diff, hjl, ↓reduceIte]
        rw [Nat.cast_sub hlj]; congr 1; ring
  have hsum :
      (∑ k ∈ range (d + 1),
        (Chebyshev.T ℝ j).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (d + 1)))) *
        (Chebyshev.T ℝ l).eval (Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (d + 1))))) =
      ((∑ k ∈ range (d + 1), Real.cos ((j + l : ℕ) * θ k)) +
       (∑ k ∈ range (d + 1), Real.cos ((diff : ℕ) * θ k))) * (1 / 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by simpa [θ] using hterm k
  rw [hsum]
  by_cases hjl : j = l
  · subst hjl
    have hdiff0 : diff = 0 := by simp [diff]
    simp only [hdiff0, Nat.cast_zero, zero_mul, Real.cos_zero, sum_const, card_range,
      nsmul_eq_mul, mul_one, ↓reduceIte]
    by_cases hj0 : j = 0
    · subst hj0; simp; ring
    · have hsum0 : ∑ k ∈ range (d + 1), Real.cos ((j + j : ℕ) * θ k) = 0 :=
        sum_cos_chebyshevNodes_eq_zero hM (by omega) (by omega)
      simp only [hj0, ↓reduceIte, hsum0, zero_add]; push_cast; ring
  · have hsum1 : ∑ k ∈ range (d + 1), Real.cos ((j + l : ℕ) * θ k) = 0 :=
      sum_cos_chebyshevNodes_eq_zero hM (by omega) (by omega)
    have hsum2 : ∑ k ∈ range (d + 1), Real.cos ((diff : ℕ) * θ k) = 0 :=
      sum_cos_chebyshevNodes_eq_zero hM (by simp only [diff]; split_ifs <;> omega)
        (by simp only [diff]; split_ifs <;> omega)
    simp only [hjl, ↓reduceIte, hsum1, hsum2]; norm_num

private lemma exists_chebyshev_expansion {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d) :
    ∃ c : Fin (d + 1) → ℝ, q = ∑ j : Fin (d + 1), C (c j) * Chebyshev.T ℝ j.1 := by
  induction d generalizing q with
  | zero =>
    refine ⟨fun _ => q.coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.cast_zero, Chebyshev.T_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hq
  | succ d ih =>
    by_cases hle : q.natDegree ≤ d
    · obtain ⟨c, hc⟩ := ih hle
      refine ⟨Fin.snoc c 0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_mul, add_zero, Fin.val_castSucc]
      exact hc
    · have hdeg : q.natDegree = d + 1 := by omega
      have hTdeg : (Chebyshev.T ℝ (d + 1 : ℕ)).natDegree = d + 1 := by
        rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
      have hTlc : (Chebyshev.T ℝ (d + 1 : ℕ)).leadingCoeff ≠ 0 := by
        intro h0
        have hTz : Chebyshev.T ℝ (d + 1 : ℕ) = 0 := leadingCoeff_eq_zero.mp h0
        rw [hTz, natDegree_zero] at hTdeg; omega
      let α : ℝ := q.leadingCoeff / (Chebyshev.T ℝ (d + 1 : ℕ)).leadingCoeff
      let r : ℝ[X] := q - C α * Chebyshev.T ℝ (d + 1 : ℕ)
      have hrdeg : r.natDegree ≤ d := by
        have hsub : r.natDegree ≤ d + 1 :=
          (natDegree_sub_le _ _).trans (max_le hq ((natDegree_C_mul_le _ _).trans hTdeg.le))
        have hcoeff : r.coeff (d + 1) = 0 := by
          simp only [r, coeff_sub, coeff_C_mul]
          have hq_lc : q.coeff (d + 1) = q.leadingCoeff := by rw [← hdeg, coeff_natDegree]
          have hT_lc : (Chebyshev.T ℝ (d + 1 : ℕ)).coeff (d + 1) =
              (Chebyshev.T ℝ (d + 1 : ℕ)).leadingCoeff := by
            simpa only [hTdeg] using (Chebyshev.T ℝ (d + 1 : ℕ)).coeff_natDegree
          rw [hq_lc, hT_lc]; simp only [α]; field_simp [hTlc]; ring
        by_contra hgt
        have heq : r.natDegree = d + 1 := by omega
        have hr_ne : r.coeff (d + 1) ≠ 0 := by
          rw [← heq]
          exact leadingCoeff_ne_zero.mpr fun hr0 => by rw [hr0, natDegree_zero] at heq; omega
        exact hr_ne hcoeff
      obtain ⟨c, hc⟩ := ih hrdeg
      refine ⟨Fin.snoc c α, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, ← hc, r]; ring

private lemma abs_chebyshev_coeff_le {d : ℕ} {q : ℝ[X]} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |q.eval s| ≤ B)
    {c : Fin (d + 1) → ℝ} (hc : q = ∑ j : Fin (d + 1), C (c j) * Chebyshev.T ℝ j.1)
    (j : Fin (d + 1)) :
    |c j| ≤ 2 * B := by
  let ξ (k : ℕ) : ℝ := Real.cos ((2 * (k : ℝ) + 1) * Real.pi / (2 * (d + 1)))
  have hξ_mem (k : ℕ) : ξ k ∈ Set.Icc (-1 : ℝ) 1 := Real.cos_mem_Icc _
  have hinner :
      ∑ k ∈ range (d + 1), q.eval (ξ k) * (Chebyshev.T ℝ j.1).eval (ξ k) =
        c j * (if j.1 = 0 then (d + 1 : ℝ) else (d + 1 : ℝ) / 2) := by
    have hqeval (k : ℕ) :
        q.eval (ξ k) = ∑ l : Fin (d + 1), c l * (Chebyshev.T ℝ l.1).eval (ξ k) := by
      rw [hc, eval_sum_eq_cheb]
      refine Finset.sum_congr rfl fun l _ => by simp
    simp_rw [hqeval, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm (l : Fin (d + 1)) :
        ∑ k ∈ range (d + 1),
          c l * (Chebyshev.T ℝ l.1).eval (ξ k) * (Chebyshev.T ℝ j.1).eval (ξ k) =
        if l = j then c j * (if j.1 = 0 then (d + 1 : ℝ) else (d + 1 : ℝ) / 2) else 0 := by
      have hmul : ∑ k ∈ range (d + 1),
            c l * (Chebyshev.T ℝ l.1).eval (ξ k) * (Chebyshev.T ℝ j.1).eval (ξ k) =
          c l * ∑ k ∈ range (d + 1),
            (Chebyshev.T ℝ l.1).eval (ξ k) * (Chebyshev.T ℝ j.1).eval (ξ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmul, sum_T_mul_T_chebyshevNodes (Nat.lt_succ_iff.mp l.2) (Nat.lt_succ_iff.mp j.2)]
      by_cases hlj : l = j
      · subst hlj; simp
      · have hne : l.1 ≠ j.1 := fun h => hlj (Fin.ext h)
        simp [hlj, hne]
    simp_rw [hterm]; simp
  have hsum_abs :
      |∑ k ∈ range (d + 1), q.eval (ξ k) * (Chebyshev.T ℝ j.1).eval (ξ k)| ≤ (d + 1 : ℝ) * B := by
    calc |∑ k ∈ range (d + 1), q.eval (ξ k) * (Chebyshev.T ℝ j.1).eval (ξ k)|
        ≤ ∑ k ∈ range (d + 1), |q.eval (ξ k) * (Chebyshev.T ℝ j.1).eval (ξ k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range (d + 1), B := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          have hT : |(Chebyshev.T ℝ j.1).eval (ξ k)| ≤ 1 :=
            Chebyshev.abs_eval_T_real_le_one j.1 (abs_le.mpr (hξ_mem k))
          exact (mul_le_of_le_one_right (abs_nonneg _) hT).trans (hbound (ξ k) (hξ_mem k))
      _ = (d + 1 : ℝ) * B := by simp
  rw [hinner, abs_mul] at hsum_abs
  have hdpos : (0 : ℝ) < d + 1 := by positivity
  by_cases hj0 : j.1 = 0
  · simp only [hj0, ↓reduceIte, abs_of_pos hdpos] at hsum_abs; nlinarith
  · have hpos2 : (0 : ℝ) < (d + 1 : ℝ) / 2 := by positivity
    simp only [hj0, ↓reduceIte, abs_of_pos hpos2] at hsum_abs
    nlinarith

private lemma eval_T_real_le_pow {x lam : ℝ} (hx : 1 ≤ x) (hlam : 1 ≤ lam)
    (hquad : 2 * x * lam ≤ lam ^ 2 + 1) (j : ℕ) :
    (Chebyshev.T ℝ j).eval x ≤ lam ^ j := by
  have hstep : ∀ k : ℕ, (Chebyshev.T ℝ (k + 1 : ℕ)).eval x ≤ lam * (Chebyshev.T ℝ k).eval x := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, Chebyshev.T_one, eval_X, Chebyshev.T_zero,
        eval_one, mul_one]
      nlinarith
    | succ k ih =>
      have hpos : 0 ≤ (Chebyshev.T ℝ (k + 1 : ℕ)).eval x :=
        le_trans zero_le_one (Chebyshev.one_le_eval_T_real _ hx)
      have hrec : (Chebyshev.T ℝ (k + 2 : ℕ)).eval x =
          2 * x * (Chebyshev.T ℝ (k + 1 : ℕ)).eval x - (Chebyshev.T ℝ k).eval x := by
        have h := congrArg (eval x) (Chebyshev.T_add_two ℝ (k : ℤ))
        have h1 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [h1, h2]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
        exact h
      rw [show ((k + 1 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, hrec]
      nlinarith
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    exact (hstep j).trans (mul_le_mul_of_nonneg_left ih (by linarith))

private lemma norm_eval_T_complex_le_pow {z : ℂ} {r lam : ℝ} (hz : ‖z‖ ≤ r) (hlam : 1 ≤ lam)
    (hquad : 2 * r * lam + 1 ≤ lam ^ 2) (j : ℕ) :
    ‖(Chebyshev.T ℂ j).eval z‖ ≤ lam ^ j := by
  have hpair : ∀ k : ℕ,
      ‖(Chebyshev.T ℂ k).eval z‖ ≤ lam ^ k ∧
        ‖(Chebyshev.T ℂ (k + 1 : ℕ)).eval z‖ ≤ lam ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [zero_add, Nat.cast_one, Chebyshev.T_one, eval_X, pow_one]
      have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hz
      nlinarith
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : (Chebyshev.T ℂ (k + 2 : ℕ)).eval z =
          2 * z * (Chebyshev.T ℂ (k + 1 : ℕ)).eval z - (Chebyshev.T ℂ k).eval z := by
        have h := congrArg (eval z) (Chebyshev.T_add_two ℂ (k : ℤ))
        have h1 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
        have h2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [h1, h2]
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at h
        exact h
      rw [show ((k + 1 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, hrec]
      have hmul : 2 * ‖z‖ * ‖(Chebyshev.T ℂ (k + 1 : ℕ)).eval z‖ ≤ 2 * r * lam ^ (k + 1) := by
        have h1 : 2 * ‖z‖ ≤ 2 * r := by linarith
        exact mul_le_mul h1 ih.2 (norm_nonneg _) (by linarith [norm_nonneg z])
      calc ‖2 * z * (Chebyshev.T ℂ (k + 1 : ℕ)).eval z - (Chebyshev.T ℂ k).eval z‖
          ≤ ‖2 * z * (Chebyshev.T ℂ (k + 1 : ℕ)).eval z‖ + ‖(Chebyshev.T ℂ k).eval z‖ :=
            norm_sub_le _ _
        _ = 2 * ‖z‖ * ‖(Chebyshev.T ℂ (k + 1 : ℕ)).eval z‖ + ‖(Chebyshev.T ℂ k).eval z‖ := by
            simp [mul_assoc]
        _ ≤ 2 * r * lam ^ (k + 1) + lam ^ k := add_le_add hmul ih.1
        _ = (2 * r * lam + 1) * lam ^ k := by rw [pow_succ]; ring
        _ ≤ lam ^ 2 * lam ^ k := mul_le_mul_of_nonneg_right hquad (by positivity)
        _ = lam ^ (k + 2) := by ring
  exact (hpair j).1

/-- Real growth bound outside `[-1, 1]` for a degree-`≤ d` real polynomial bounded by `B` on
`[-1, 1]`: if `x ≥ 1`, `lam ≥ 1`, and `2 * x * lam ≤ lam ^ 2 + 1`, then
`|q.eval x| ≤ 2 * (d + 1) * B * lam ^ d`. -/
theorem abs_eval_le_of_bound_Icc_real {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |q.eval s| ≤ B)
    {x lam : ℝ} (hx : 1 ≤ x) (hlam : 1 ≤ lam) (hquad : 2 * x * lam ≤ lam ^ 2 + 1) :
    |q.eval x| ≤ 2 * (d + 1 : ℝ) * B * lam ^ d := by
  obtain ⟨c, hc⟩ := exists_chebyshev_expansion hq
  rw [hc, eval_sum_eq_cheb]
  calc |∑ j : Fin (d + 1), (C (c j) * Chebyshev.T ℝ j.1).eval x|
      ≤ ∑ j : Fin (d + 1), |c j * (Chebyshev.T ℝ j.1).eval x| := by
        simpa [eval_mul, eval_C] using
          Finset.abs_sum_le_sum_abs (fun j : Fin (d + 1) => (C (c j) * Chebyshev.T ℝ j.1).eval x)
            univ
    _ ≤ ∑ _j : Fin (d + 1), 2 * B * lam ^ d := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hcj : |c j| ≤ 2 * B := abs_chebyshev_coeff_le hB hbound hc j
        have hT0 : 0 ≤ (Chebyshev.T ℝ j.1).eval x :=
          le_trans zero_le_one (Chebyshev.one_le_eval_T_real _ hx)
        have hTj : |(Chebyshev.T ℝ j.1).eval x| ≤ lam ^ d := by
          rw [abs_of_nonneg hT0]
          exact (eval_T_real_le_pow hx hlam hquad j.1).trans
            (pow_le_pow_right₀ hlam (Nat.lt_succ_iff.mp j.2))
        exact mul_le_mul hcj hTj (abs_nonneg _) (by positivity)
    _ = 2 * (d + 1 : ℝ) * B * lam ^ d := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Complex growth bound for a degree-`≤ d` real polynomial bounded by `B` on `[-1, 1]`:
if `‖z‖ ≤ r`, `lam ≥ 1`, and `2 * r * lam + 1 ≤ lam ^ 2`, then
`‖Polynomial.aeval z q‖ ≤ 2 * (d + 1) * B * lam ^ d`. -/
theorem norm_aeval_le_of_bound_Icc_complex {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |q.eval s| ≤ B)
    {z : ℂ} {r lam : ℝ} (hz : ‖z‖ ≤ r) (hlam : 1 ≤ lam) (hquad : 2 * r * lam + 1 ≤ lam ^ 2) :
    ‖Polynomial.aeval z q‖ ≤ 2 * (d + 1 : ℝ) * B * lam ^ d := by
  obtain ⟨c, hc⟩ := exists_chebyshev_expansion hq
  have hTmap (k : ℕ) : Polynomial.aeval z (Chebyshev.T ℝ k) = (Chebyshev.T ℂ k).eval z := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Chebyshev.map_T]
  rw [hc, map_sum]
  calc ‖∑ j : Fin (d + 1), Polynomial.aeval z (C (c j) * Chebyshev.T ℝ j.1)‖
      ≤ ∑ j : Fin (d + 1), ‖(c j : ℂ) * (Chebyshev.T ℂ j.1).eval z‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun j _ => by simp [map_mul, hTmap]
    _ ≤ ∑ _j : Fin (d + 1), 2 * B * lam ^ d := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hcj : |c j| ≤ 2 * B := abs_chebyshev_coeff_le hB hbound hc j
        have hTj : ‖(Chebyshev.T ℂ j.1).eval z‖ ≤ lam ^ d :=
          (norm_eval_T_complex_le_pow hz hlam hquad j.1).trans
            (pow_le_pow_right₀ hlam (Nat.lt_succ_iff.mp j.2))
        exact mul_le_mul hcj hTj (norm_nonneg _) (by positivity)
    _ = 2 * (d + 1 : ℝ) * B * lam ^ d := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end CslibFrontier.Foundations.Analysis
