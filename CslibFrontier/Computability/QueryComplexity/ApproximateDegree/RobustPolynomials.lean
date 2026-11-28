module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.MvPolynomial.Basic

import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.DualAndSpectral
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic

/-!
# Robust Multivariate Polynomials

This module proves that every bounded real multilinear polynomial on the Boolean hypercube can be
made robust to bounded additive input perturbations with only a constant-factor increase in total
degree: for any `p ∈ lowDegree ℝ (Fin n) d` taking values in `[-1/3, 4/3]` on `{0, 1}^n`, there
exists `p_rob : MvPolynomial (Fin n) ℝ` of total degree at most ` * d + 10010` such that
`|p_rob(x + Δ) - p(x)| ≤ 1 / 6` (hence `≤ 1 / 3`) for all `x ∈ {0, 1}^n` and
`Δ ∈ [-1/3, 1/3]^n`.

## Main results

* `CslibFrontier.QueryComplexity.exists_robust_mvPolynomial_sixth`
* `CslibFrontier.QueryComplexity.exists_robust_mvPolynomial`
-/

public section

open scoped NNReal Polynomial

namespace CslibFrontier.QueryComplexity

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

private theorem ofReal_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    (MvPolynomial.eval v P : ℂ) = MvPolynomial.aeval (fun j => (v j : ℂ)) P := by
  have h : Complex.ofRealHom.comp (MvPolynomial.eval v) =
      (MvPolynomial.aeval (fun j => (v j : ℂ))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun j => by simp)
  exact congrFun (congrArg DFunLike.coe h) P

private theorem eval_aeval_mvPolynomial {n : ℕ} (f : Fin n → ℝ[X]) (s : ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    (MvPolynomial.aeval f P).eval s = MvPolynomial.eval (fun j => (f j).eval s) P := by
  have h : (Polynomial.evalRingHom s).comp (MvPolynomial.aeval f).toRingHom =
      MvPolynomial.eval (fun j => (f j).eval s) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) (fun j => by simp)
  exact congrFun (congrArg DFunLike.coe h) P

private theorem aeval_aeval_mvPolynomial {n : ℕ} (f : Fin n → ℝ[X]) (z : ℂ)
    (P : MvPolynomial (Fin n) ℝ) :
    Polynomial.aeval z (MvPolynomial.aeval f P) =
      MvPolynomial.aeval (fun j => Polynomial.aeval z (f j)) P := by
  have h : (Polynomial.aeval z).comp (MvPolynomial.aeval f) =
      MvPolynomial.aeval (fun j => Polynomial.aeval z (f j)) := by
    refine MvPolynomial.algHom_ext fun j => by simp
  exact congrFun (congrArg DFunLike.coe h) P

private theorem aeval_ofReal_polynomial (h : ℝ[X]) (r : ℝ) :
    Polynomial.aeval (r : ℂ) h = ((Polynomial.eval r h : ℝ) : ℂ) := by
  have heq : (Polynomial.aeval (r : ℂ)).toRingHom =
      Complex.ofRealHom.comp (Polynomial.evalRingHom r) := by
    refine Polynomial.ringHom_ext (fun c => by simp) (by simp)
  exact congrFun (congrArg DFunLike.coe heq) h

private theorem continuous_eval_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun v : Fin n → ℝ => MvPolynomial.eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C]
    fun_prop
  | add p q hp hq =>
    simp only [map_add]
    fun_prop
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    fun_prop

/-- Upper bound `‖aeval z (T ℝ k)‖ ≤ (2 M + 1)^k` for complex `z` with `‖z‖ ≤ M` (`M ≥ 1`). -/
private theorem norm_aeval_chebyshev_T_le (k : ℕ) {z : ℂ} {M : ℝ} (hM : 1 ≤ M) (hz : ‖z‖ ≤ M) :
    ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ k)‖ ≤ (2 * M + 1) ^ k := by
  suffices h : ∀ m : ℕ,
      ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ m)‖ ≤ (2 * M + 1) ^ m ∧
      ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ (m + 1))‖ ≤ (2 * M + 1) ^ (m + 1) from (h k).1
  intro m
  induction m with
  | zero =>
    constructor
    · simp
    · simp only [Nat.cast_zero, zero_add, Polynomial.Chebyshev.T_one, Polynomial.aeval_X, pow_one]
      linarith
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hidx : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by push_cast; ring
    have hrec : Polynomial.Chebyshev.T ℝ ((m : ℤ) + 2) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1) -
          Polynomial.Chebyshev.T ℝ (m : ℤ) := by
      exact Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)
    rw [hidx, hrec, map_sub, map_mul, map_mul, map_ofNat, Polynomial.aeval_X]
    calc ‖2 * z * Polynomial.aeval z (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)) -
            Polynomial.aeval z (Polynomial.Chebyshev.T ℝ (m : ℤ))‖
        ≤ ‖2 * z * Polynomial.aeval z (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1))‖ +
            ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ (m : ℤ))‖ := norm_sub_le _ _
      _ = 2 * ‖z‖ * ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1))‖ +
            ‖Polynomial.aeval z (Polynomial.Chebyshev.T ℝ (m : ℤ))‖ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * M * (2 * M + 1) ^ (m + 1) + (2 * M + 1) ^ m := by
          gcongr
          · exact ih.2
          · exact ih.1
      _ ≤ 2 * M * (2 * M + 1) ^ (m + 1) + (2 * M + 1) ^ (m + 1) := by
          have : (2 * M + 1) ^ m ≤ (2 * M + 1) ^ (m + 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.le_succ m)
          linarith
      _ = (2 * M + 1) ^ (m + 1 + 1) := by rw [pow_succ]; ring

/-- Every univariate real polynomial of degree `≤ d` is a linear combination of Chebyshev
polynomials `T_0, ..., T_d`. -/
private theorem exists_chebyshev_expansion (h : ℝ[X]) (d : ℕ) (hd : h.natDegree ≤ d) :
    ∃ c : ℕ → ℝ, h = ∑ k ∈ range (d + 1), Polynomial.C (c k) * Polynomial.Chebyshev.T ℝ k := by
  induction d generalizing h with
  | zero =>
    refine ⟨fun _ => h.coeff 0, ?_⟩
    rw [range_one, sum_singleton]
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hd
  | succ d ih =>
    let a : ℝ := h.coeff (d + 1) / (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).leadingCoeff
    have hT_deg : (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).natDegree = d + 1 := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hT_lc : (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).leadingCoeff ≠ 0 := by
      intro h0
      have hT0 : Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ) = 0 :=
        Polynomial.leadingCoeff_eq_zero.mp h0
      rw [hT0, Polynomial.natDegree_zero] at hT_deg
      omega
    let h' : ℝ[X] := h - Polynomial.C a * Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)
    have hh'_deg : h'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hm1 : m = d + 1
      · subst hm1
        have hlc : (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).coeff (d + 1) =
            (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hT_deg]
        rw [hlc, div_mul_cancel₀ _ hT_lc, sub_self]
      · have hgt : d + 1 < m := by omega
        have hgt' : (Polynomial.Chebyshev.T ℝ ((d + 1 : ℕ) : ℤ)).natDegree < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt hgt', mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := ih h' hh'_deg
    refine ⟨fun k => if k = d + 1 then a else c' k, ?_⟩
    rw [sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ k ∈ range (d + 1),
        Polynomial.C (if k = d + 1 then a else c' k) * Polynomial.Chebyshev.T ℝ k = h' := by
      rw [hc']
      refine sum_congr rfl fun k hk => ?_
      have hne : k ≠ d + 1 := (mem_range.mp hk).ne
      simp only [hne, ↓reduceIte]
    rw [hsum]
    dsimp [h']; ring

/-- **Complex growth bound for bounded univariate polynomials**: if `h : ℝ[X]` has degree `≤ d`
and `|h(x)| ≤ B` for all `x ∈ [-1, 1]`, then `‖aeval z h‖ ≤ 3 * B * (2 * M + 1)^d` for all
`z : ℂ` with `‖z‖ ≤ M` (`M ≥ 1`). -/
private theorem norm_aeval_le_of_bound_Icc {h : ℝ[X]} {d : ℕ} (hd : h.natDegree ≤ d)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |h.eval x| ≤ B)
    {z : ℂ} {M : ℝ} (hM : 1 ≤ M) (hz : ‖z‖ ≤ M) :
    ‖Polynomial.aeval z h‖ ≤ 3 * B * (2 * M + 1) ^ d := by
  obtain ⟨c, hc⟩ := exists_chebyshev_expansion h d hd
  let K : ℕ := d + 1
  have hK_pos : 0 < K := Nat.succ_pos d
  let θ : ℕ → ℝ := fun j => (2 * (j : ℝ) + 1) * Real.pi / (2 * (K : ℝ))
  have hcos_orth : ∀ k m : ℕ, k ≤ d → m ≤ d →
      ∑ j ∈ range (2 * K), Real.cos ((k : ℝ) * θ j) * Real.cos ((m : ℝ) * θ j) =
        if k = m then (if k = 0 then (2 * (K : ℝ)) else (K : ℝ)) else 0 := by
    intro k m hkd hmd
    suffices hC : (∑ j ∈ range (2 * K),
        ((Real.cos ((k : ℝ) * θ j) * Real.cos ((m : ℝ) * θ j) : ℝ) : ℂ)) =
        if k = m then (if k = 0 then (2 * (K : ℂ)) else (K : ℂ)) else 0 by
      have hcast : (((if k = m then (if k = 0 then (2 * (K : ℝ)) else (K : ℝ)) else 0) : ℝ) : ℂ) =
          if k = m then (if k = 0 then (2 * (K : ℂ)) else (K : ℂ)) else 0 := by
        split_ifs <;> simp
      have htot : ((∑ j ∈ range (2 * K), Real.cos ((k : ℝ) * θ j) *
          Real.cos ((m : ℝ) * θ j) : ℝ) : ℂ) =
          (((if k = m then (if k = 0 then (2 * (K : ℝ)) else (K : ℝ)) else 0) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, hC, ← hcast]
      exact_mod_cast htot
    have hcos_exp : ∀ (a : ℕ) (j : ℕ), (Real.cos ((a : ℝ) * θ j) : ℂ) =
        (Complex.exp ((a : ℂ) * (θ j : ℂ) * Complex.I) +
          Complex.exp (-(a : ℂ) * (θ j : ℂ) * Complex.I)) / 2 := by
      intro a j
      rw [show -(a : ℂ) * (θ j : ℂ) * Complex.I = (((-((a : ℝ) * θ j) : ℝ) : ℂ)) * Complex.I by
        push_cast; ring]
      rw [show (a : ℂ) * (θ j : ℂ) * Complex.I = ((((a : ℝ) * θ j : ℝ) : ℂ)) * Complex.I by
        push_cast; ring]
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hexpand : ∀ j ∈ range (2 * K),
        ((Real.cos ((k : ℝ) * θ j) * Real.cos ((m : ℝ) * θ j) : ℝ) : ℂ) =
        (1 / 4 : ℂ) *
          (Complex.exp ((((k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ) * Complex.I) +
           Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ) * Complex.I) +
           Complex.exp (((-(k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ) * Complex.I) +
           Complex.exp (((-(k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ) * Complex.I)) := by
      intro j _
      rw [Complex.ofReal_mul, hcos_exp k j, hcos_exp m j]
      have hadd (a b : ℤ) :
          Complex.exp ((a : ℂ) * (θ j : ℂ) * Complex.I) *
            Complex.exp ((b : ℂ) * (θ j : ℂ) * Complex.I) =
          Complex.exp (((a + b : ℤ) : ℂ) * (θ j : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h1 := hadd k m
      have h2 := hadd k (-m)
      have h3 := hadd (-k) m
      have h4 := hadd (-k) (-m)
      simp only [Int.cast_neg, Int.cast_natCast] at h1 h2 h3 h4
      have h2' : Complex.exp ((k : ℂ) * (θ j : ℂ) * Complex.I) *
          Complex.exp (-(m : ℂ) * (θ j : ℂ) * Complex.I) =
          Complex.exp ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ) * Complex.I) := by
        simpa [sub_eq_add_neg] using h2
      have h3' : Complex.exp (-(k : ℂ) * (θ j : ℂ) * Complex.I) *
          Complex.exp ((m : ℂ) * (θ j : ℂ) * Complex.I) =
          Complex.exp (((-(k : ℤ) + (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ) * Complex.I) := by
        simpa using h3
      have h4' : Complex.exp (-(k : ℂ) * (θ j : ℂ) * Complex.I) *
          Complex.exp (-(m : ℂ) * (θ j : ℂ) * Complex.I) =
          Complex.exp (((-(k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ) * Complex.I) := by
        simpa [sub_eq_add_neg] using h4
      linear_combination (1 / 4 : ℂ) * (h1 + h2' + h3' + h4')
    rw [sum_congr rfl hexpand, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    dsimp only [θ]
    simp_rw [sum_exp_odd_grid K hK_pos]
    have hndiv_small (r : ℤ) (hr1 : -(2 * (K : ℤ)) < r) (hr2 : r < 2 * (K : ℤ)) :
        ((2 * (K : ℤ)) ∣ r) ↔ r = 0 := by
      constructor
      · rintro ⟨q, hq⟩
        have : q = 0 := by nlinarith
        subst this; omega
      · rintro rfl; exact dvd_zero _
    have hpp : ((2 * (K : ℤ)) ∣ ((k : ℤ) + (m : ℤ))) ↔ k = 0 ∧ m = 0 := by
      rw [hndiv_small _ (by omega) (by omega)]; omega
    have hpm : ((2 * (K : ℤ)) ∣ ((k : ℤ) - (m : ℤ))) ↔ k = m := by
      rw [hndiv_small _ (by omega) (by omega)]; omega
    have hmp : ((2 * (K : ℤ)) ∣ (-(k : ℤ) + (m : ℤ))) ↔ k = m := by
      rw [hndiv_small _ (by omega) (by omega)]; omega
    have hmm : ((2 * (K : ℤ)) ∣ (-(k : ℤ) - (m : ℤ))) ↔ k = 0 ∧ m = 0 := by
      rw [hndiv_small _ (by omega) (by omega)]; omega
    by_cases hkm : k = m
    · subst hkm
      by_cases hk0 : k = 0
      · subst hk0; simp; ring
      · simp only [hpp, hmm, hk0, false_and, ↓reduceIte, sub_self, neg_add_cancel, dvd_zero,
          Int.zero_ediv, Int.natAbs_zero, pow_zero, mul_one]
        ring
    · simp only [hpp, hpm, hmp, hmm, hkm, ↓reduceIte]
      have hnot0 : ¬ (k = 0 ∧ m = 0) := fun ⟨h1, h2⟩ => hkm (h1.trans h2.symm)
      simp [hnot0]
  have hc_bound : ∀ k ≤ d, |c k| ≤ if k = 0 then B else 2 * B := by
    intro k hkd
    have hsum_h : ∑ j ∈ range (2 * K), h.eval (Real.cos (θ j)) * Real.cos ((k : ℝ) * θ j) =
        c k * (if k = 0 then 2 * (K : ℝ) else (K : ℝ)) := by
      have heval : ∀ j : ℕ, h.eval (Real.cos (θ j)) =
          ∑ m ∈ range (d + 1), c m * Real.cos ((m : ℝ) * θ j) := by
        intro j
        conv_lhs => rw [hc]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
      simp_rw [heval, sum_mul]
      rw [sum_comm]
      rw [sum_eq_single k]
      · simp_rw [mul_assoc, ← mul_sum]
        rw [hcos_orth k k hkd hkd]
        simp only [↓reduceIte]
      · intro m hm hmk
        have hmd : m ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hm)
        simp_rw [mul_assoc, ← mul_sum]
        rw [hcos_orth m k hmd hkd]
        simp only [hmk, ↓reduceIte, mul_zero]
      · intro hnot; exact (hnot (mem_range.mpr (Nat.lt_succ_of_le hkd))).elim
    have hle_sum : |∑ j ∈ range (2 * K), h.eval (Real.cos (θ j)) * Real.cos ((k : ℝ) * θ j)| ≤
        2 * (K : ℝ) * B := by
      calc |∑ j ∈ range (2 * K), h.eval (Real.cos (θ j)) * Real.cos ((k : ℝ) * θ j)|
          ≤ ∑ j ∈ range (2 * K), |h.eval (Real.cos (θ j)) * Real.cos ((k : ℝ) * θ j)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ range (2 * K), B := by
            refine sum_le_sum fun j _ => ?_
            rw [abs_mul]
            exact (mul_le_mul (hbound _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
              (Real.abs_cos_le_one _) (abs_nonneg _) hB).trans (by rw [mul_one])
        _ = 2 * (K : ℝ) * B := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    rw [hsum_h, abs_mul] at hle_sum
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte] at hle_sum ⊢
      rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * (K : ℝ))] at hle_sum
      nlinarith [show (0 : ℝ) < 2 * (K : ℝ) by positivity]
    · simp only [hk0, ↓reduceIte] at hle_sum ⊢
      rw [abs_of_pos (by positivity : (0 : ℝ) < (K : ℝ))] at hle_sum
      nlinarith [show (0 : ℝ) < (K : ℝ) by positivity]
  have hgeom : ∀ r : ℝ, 3 ≤ r → ∀ m : ℕ,
      (∑ k ∈ range (m + 1), (if k = 0 then (1 : ℝ) else 2) * r ^ k) ≤ 3 * r ^ m := by
    intro r hr m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h1 : 3 * r ^ m ≤ r ^ (m + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ r) m]
      linarith
  calc ‖Polynomial.aeval z h‖
      = ‖∑ k ∈ range (d + 1), (c k : ℂ) * Polynomial.aeval z (Polynomial.Chebyshev.T ℝ k)‖ := by
        conv_lhs => rw [hc, map_sum]
        congr 1; refine sum_congr rfl fun k _ => by simp
    _ ≤ ∑ k ∈ range (d + 1), ‖(c k : ℂ) * Polynomial.aeval z (Polynomial.Chebyshev.T ℝ k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ range (d + 1), ((if k = 0 then (1 : ℝ) else 2) * B) * (2 * M + 1) ^ k := by
        refine sum_le_sum fun k hk => ?_
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hck : |c k| ≤ (if k = 0 then (1 : ℝ) else 2) * B := by
          have := hc_bound k hkd
          split_ifs at this ⊢ <;> linarith
        exact mul_le_mul hck (norm_aeval_chebyshev_T_le k hM hz) (norm_nonneg _) (by positivity)
    _ = B * ∑ k ∈ range (d + 1), (if k = 0 then (1 : ℝ) else 2) * (2 * M + 1) ^ k := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => by ring
    _ ≤ B * (3 * (2 * M + 1) ^ d) :=
        mul_le_mul_of_nonneg_left (hgeom (2 * M + 1) (by linarith) d) hB
    _ = 3 * B * (2 * M + 1) ^ d := by ring

/-- Explicit step polynomial `rawI k(w) = ∫_0^w (1 - u^2)^k du` of degree `≤ 2 k + 1`. -/
private noncomputable def rawStepPoly (k : ℕ) : ℝ[X] :=
  ∑ j ∈ range (k + 1),
    Polynomial.C (((-1 : ℝ) ^ j * (k.choose j : ℝ)) / (2 * (j : ℝ) + 1)) *
      Polynomial.X ^ (2 * j + 1)

private theorem natDegree_rawStepPoly_le (k : ℕ) : (rawStepPoly k).natDegree ≤ 2 * k + 1 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le _).trans (by omega))

private theorem hasDerivAt_rawStepPoly (k : ℕ) (w : ℝ) :
    HasDerivAt (fun t => (rawStepPoly k).eval t) ((1 - w ^ 2) ^ k) w := by
  have hterm : ∀ j ∈ range (k + 1),
      HasDerivAt (fun t => (((-1 : ℝ) ^ j * (k.choose j : ℝ)) / (2 * (j : ℝ) + 1)) *
        t ^ (2 * j + 1))
        (((-1 : ℝ) ^ j * (k.choose j : ℝ)) * w ^ (2 * j)) w := by
    intro j _
    have hpow := hasDerivAt_pow (2 * j + 1) w
    have hmul := (hasDerivAt_const w (((-1 : ℝ) ^ j * (k.choose j : ℝ)) / (2 * (j : ℝ) + 1))).mul
      hpow
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    convert hmul using 1
    push_cast
    field_simp [hne]
    ring
  have hsum := HasDerivAt.fun_sum hterm
  have heq : (fun t => (rawStepPoly k).eval t) =
      fun t => ∑ j ∈ range (k + 1),
        (((-1 : ℝ) ^ j * (k.choose j : ℝ)) / (2 * (j : ℝ) + 1)) * t ^ (2 * j + 1) := by
    funext t
    simp [rawStepPoly, Polynomial.eval_finsetSum]
  have hbin : (∑ j ∈ range (k + 1), ((-1 : ℝ) ^ j * (k.choose j : ℝ)) * w ^ (2 * j)) =
      (1 - w ^ 2) ^ k := by
    rw [show (1 - w ^ 2 : ℝ) = (-w ^ 2) + 1 by ring, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [show -w ^ 2 = (-1 : ℝ) * w ^ 2 by ring, mul_pow, ← pow_mul]
    ring
  rw [heq, ← hbin]
  exact hsum

private theorem eval_rawStepPoly_eq_integral (k : ℕ) (w : ℝ) :
    (rawStepPoly k).eval w = ∫ u in (0 : ℝ)..w, (1 - u ^ 2) ^ k := by
  have h0 : (rawStepPoly k).eval 0 = 0 := by
    simp [rawStepPoly, Polynomial.eval_finsetSum]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (rawStepPoly k).eval t) (f' := fun t => (1 - t ^ 2) ^ k)
    (fun t _ => hasDerivAt_rawStepPoly k t)
    (Continuous.intervalIntegrable (by fun_prop) 0 w)
  linarith

private theorem eval_rawStepPoly_neg (k : ℕ) (w : ℝ) :
    (rawStepPoly k).eval (-w) = -(rawStepPoly k).eval w := by
  simp only [rawStepPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [neg_pow w (2 * j + 1), show (-1 : ℝ) ^ (2 * j + 1) = -1 by
    rw [pow_succ, pow_mul]; norm_num]
  ring

/-- Normalized odd step polynomial `stepPoly k` of degree `≤ 2 k + 1` approximating `sgn(w)` on
`[-1, -1/5] ∪ [1/5, 1]`. -/
private noncomputable def stepPoly (k : ℕ) : ℝ[X] :=
  Polynomial.C ((rawStepPoly k).eval 1)⁻¹ * rawStepPoly k

private theorem natDegree_stepPoly_le (k : ℕ) : (stepPoly k).natDegree ≤ 2 * k + 1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_rawStepPoly_le k)

private theorem eval_rawStepPoly_one_ge (k : ℕ) :
    (1 / 10 : ℝ) * (99 / 100 : ℝ) ^ k ≤ (rawStepPoly k).eval 1 := by
  rw [eval_rawStepPoly_eq_integral]
  have hcont : Continuous (fun u : ℝ => (1 - u ^ 2) ^ k) := by fun_prop
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := 0) (b := 1 / 10) (c := 1)
    (hcont.intervalIntegrable 0 (1 / 10)) (hcont.intervalIntegrable (1 / 10) 1)).symm
  have h1 : (1 / 10 : ℝ) * (99 / 100 : ℝ) ^ k ≤ ∫ u in (0 : ℝ)..(1 / 10), (1 - u ^ 2) ^ k := by
    have hconst : ∫ _u in (0 : ℝ)..(1 / 10), (99 / 100 : ℝ) ^ k =
        (1 / 10 : ℝ) * (99 / 100 : ℝ) ^ k := by
      simp [intervalIntegral.integral_const]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) fun u hu => ?_
    refine pow_le_pow_left₀ (by norm_num) ?_ k
    nlinarith [hu.1, hu.2]
  have h2 : 0 ≤ ∫ u in (1 / 10 : ℝ)..1, (1 - u ^ 2) ^ k := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun u hu => ?_
    exact pow_nonneg (by nlinarith [hu.1, hu.2]) k
  linarith

private theorem eval_stepPoly_props (k : ℕ) (w : ℝ) (hw1 : 1 / 5 ≤ w) (hw2 : w ≤ 1) :
    0 ≤ (stepPoly k).eval w ∧ (stepPoly k).eval w ≤ 1 ∧
      1 - (stepPoly k).eval w ≤ 8 * (32 / 33 : ℝ) ^ k := by
  have hden_ge := eval_rawStepPoly_one_ge k
  have hden_pos : 0 < (rawStepPoly k).eval 1 := lt_of_lt_of_le (by positivity) hden_ge
  have hcont : Continuous (fun u : ℝ => (1 - u ^ 2) ^ k) := by fun_prop
  have hval_nn : 0 ≤ (rawStepPoly k).eval w := by
    rw [eval_rawStepPoly_eq_integral]
    exact intervalIntegral.integral_nonneg (by linarith) fun u hu =>
      pow_nonneg (by nlinarith [hu.1, hu.2]) k
  have hdiff : (rawStepPoly k).eval 1 - (rawStepPoly k).eval w =
      ∫ u in w..1, (1 - u ^ 2) ^ k := by
    rw [eval_rawStepPoly_eq_integral, eval_rawStepPoly_eq_integral]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := 0) (b := w) (c := 1)
      (hcont.intervalIntegrable 0 w) (hcont.intervalIntegrable w 1)
    linarith
  have hdiff_nn : 0 ≤ (rawStepPoly k).eval 1 - (rawStepPoly k).eval w := by
    rw [hdiff]
    exact intervalIntegral.integral_nonneg hw2 fun u hu =>
      pow_nonneg (by nlinarith [hu.1, hu.2]) k
  have hdiff_le : (rawStepPoly k).eval 1 - (rawStepPoly k).eval w ≤
      (4 / 5 : ℝ) * (24 / 25 : ℝ) ^ k := by
    rw [hdiff]
    have h1 : ∫ u in w..1, (1 - u ^ 2) ^ k ≤ ∫ _u in w..1, (24 / 25 : ℝ) ^ k := by
      refine intervalIntegral.integral_mono_on hw2 (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun u hu => ?_
      refine pow_le_pow_left₀ (by nlinarith [hu.1, hu.2]) ?_ k
      nlinarith [hu.1, hu.2]
    have hconst : ∫ _u in w..1, (24 / 25 : ℝ) ^ k = (1 - w) * (24 / 25 : ℝ) ^ k := by
      simp [intervalIntegral.integral_const]
    rw [hconst] at h1
    have : (1 - w) * (24 / 25 : ℝ) ^ k ≤ (4 / 5 : ℝ) * (24 / 25 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hstep_eval : (stepPoly k).eval w = (rawStepPoly k).eval w / (rawStepPoly k).eval 1 := by
    simp [stepPoly, div_eq_inv_mul]
  refine ⟨by rw [hstep_eval]; positivity,
    by rw [hstep_eval, div_le_one hden_pos]; linarith, ?_⟩
  rw [hstep_eval, one_sub_div hden_pos.ne']
  calc ((rawStepPoly k).eval 1 - (rawStepPoly k).eval w) / (rawStepPoly k).eval 1
      ≤ ((4 / 5 : ℝ) * (24 / 25 : ℝ) ^ k) / ((1 / 10 : ℝ) * (99 / 100 : ℝ) ^ k) :=
        div_le_div₀ (by positivity) hdiff_le (by positivity) hden_ge
    _ = 8 * (32 / 33 : ℝ) ^ k := by
        rw [mul_div_mul_comm, ← div_pow]
        norm_num

private theorem eval_stepPoly_abs_le_one (k : ℕ) (w : ℝ) (hw : |w| ∈ Set.Icc (1 / 5 : ℝ) 1) :
    |(stepPoly k).eval w| ≤ 1 ∧
      |(stepPoly k).eval w - (if 0 ≤ w then 1 else -1)| ≤ 8 * (32 / 33 : ℝ) ^ k := by
  by_cases hw0 : 0 ≤ w
  · rw [abs_of_nonneg hw0] at hw
    obtain ⟨hnn, hle, herr⟩ := eval_stepPoly_props k w hw.1 hw.2
    simp only [hw0, ↓reduceIte]
    exact ⟨by rw [abs_of_nonneg hnn]; exact hle,
      by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact herr⟩
  · have hw_neg : w < 0 := lt_of_not_ge hw0
    rw [abs_of_neg hw_neg] at hw
    obtain ⟨hnn, hle, herr⟩ := eval_stepPoly_props k (-w) hw.1 hw.2
    have hodd : (stepPoly k).eval w = -(stepPoly k).eval (-w) := by
      have := eval_rawStepPoly_neg k (-w)
      simp only [neg_neg] at this
      simp only [stepPoly, Polynomial.eval_mul, Polynomial.eval_C, this, mul_neg]
    simp only [hw0, ↓reduceIte]
    rw [hodd, abs_neg, abs_of_nonneg hnn]
    refine ⟨hle, ?_⟩
    have : -(stepPoly k).eval (-w) - -1 = 1 - (stepPoly k).eval (-w) := by ring
    rw [this, abs_of_nonneg (by linarith)]
    exact herr

/-- Discrete Fourier coefficient extraction on the circle of radius `R > 0`: for any complex
polynomial `P : ℂ[X]` bounded by `B` on `|t| = R`, every coefficient satisfies
`‖P.coeff m‖ ≤ B / R^m`. -/
private theorem norm_coeff_le_of_circle_bound (P : ℂ[X]) {R B : ℝ} (hR : 0 < R)
    (hbound : ∀ θ : ℝ, ‖P.eval ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ B) (m : ℕ) :
    ‖P.coeff m‖ ≤ B / R ^ m := by
  let K : ℕ := max (P.natDegree + 1) (m + 1)
  have hK_pos : 0 < K := by positivity
  let θ : ℕ → ℝ := fun j => (2 * (j : ℝ) + 1) * Real.pi / (2 * (K : ℝ))
  have hcoeff : (2 * (K : ℂ)) * ((R : ℂ) ^ m * P.coeff m) =
      ∑ j ∈ range (2 * K),
        P.eval ((R : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
          Complex.exp (-(m : ℂ) * (θ j : ℂ) * Complex.I) := by
    have heval : ∀ j : ℕ,
        P.eval ((R : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
          Complex.exp (-(m : ℂ) * (θ j : ℂ) * Complex.I) =
        ∑ r ∈ range (P.natDegree + 1),
          P.coeff r * (R : ℂ) ^ r *
            Complex.exp ((((r : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ) * Complex.I) := by
      intro j
      rw [Polynomial.eval_eq_sum_range, sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp : Complex.exp ((r : ℂ) * ((θ j : ℂ) * Complex.I)) *
          Complex.exp (-(m : ℂ) * (θ j : ℂ) * Complex.I) =
          Complex.exp ((((r : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ j : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (P.coeff r * (R : ℂ) ^ r) * hexp
    rw [sum_congr rfl fun j _ => heval j, sum_comm]
    by_cases hm_lt : m < P.natDegree + 1
    · rw [sum_eq_single m]
      · simp_rw [← mul_sum]
        dsimp only [θ]
        rw [sum_exp_odd_grid K hK_pos]
        simp only [sub_self, dvd_zero, ↓reduceIte, Int.zero_ediv, Int.natAbs_zero, pow_zero,
          mul_one]
        ring
      · intro r hr hrm
        have hr_lt : r < P.natDegree + 1 := mem_range.mp hr
        simp_rw [← mul_sum]
        dsimp only [θ]
        rw [sum_exp_odd_grid K hK_pos]
        have hndiv : ¬ (2 * (K : ℤ)) ∣ ((r : ℤ) - (m : ℤ)) := by
          rintro ⟨q, hq⟩
          have hK1 : P.natDegree + 1 ≤ K := le_max_left _ _
          have hK2 : m + 1 ≤ K := le_max_right _ _
          have : q = 0 := by nlinarith
          subst this; omega
        simp only [hndiv, ↓reduceIte, mul_zero]
      · intro hnot; exact (hnot (mem_range.mpr hm_lt)).elim
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
      symm
      refine sum_eq_zero fun r hr => ?_
      have hr_lt : r < P.natDegree + 1 := mem_range.mp hr
      simp_rw [← mul_sum]
      dsimp only [θ]
      rw [sum_exp_odd_grid K hK_pos]
      have hndiv : ¬ (2 * (K : ℤ)) ∣ ((r : ℤ) - (m : ℤ)) := by
        rintro ⟨q, hq⟩
        have hK1 : P.natDegree + 1 ≤ K := le_max_left _ _
        have hK2 : m + 1 ≤ K := le_max_right _ _
        have : q = 0 := by nlinarith
        subst this; omega
      simp only [hndiv, ↓reduceIte, mul_zero]
  have hnorm : (2 * (K : ℝ)) * (R ^ m * ‖P.coeff m‖) ≤ (2 * (K : ℝ)) * B := by
    have h1 : (2 * (K : ℝ)) * (R ^ m * ‖P.coeff m‖) =
        ‖(2 * (K : ℂ)) * ((R : ℂ) ^ m * P.coeff m)‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
    rw [h1, hcoeff]
    calc ‖∑ j ∈ range (2 * K), P.eval ((R : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
            Complex.exp (-(m : ℂ) * (θ j : ℂ) * Complex.I)‖
        ≤ ∑ j ∈ range (2 * K), ‖P.eval ((R : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) *
            Complex.exp (-(m : ℂ) * (θ j : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range (2 * K), B := by
          refine sum_le_sum fun j _ => ?_
          rw [norm_mul,
            show -(m : ℂ) * (θ j : ℂ) * Complex.I = (((-((m : ℝ) * θ j) : ℝ) : ℂ)) * Complex.I by
              push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hbound (θ j)
      _ = (2 * (K : ℝ)) * B := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have h2K : 0 < 2 * (K : ℝ) := by positivity
  have hRm : 0 < R ^ m := pow_pos hR m
  rw [le_div_iff₀ hRm, mul_comm]
  exact le_of_mul_le_mul_left hnorm h2K

/-- **Robust multivariate polynomial construction (error `1 / 6`)**:
for any degree-`d` polynomial `p : {0,1}^n → [-1/3, 4/3]`, there exists a multivariate polynomial
`p_robust : MvPolynomial (Fin n) ℝ` of total degree at most ` * d + 10010` such that
`|p(x) - p_robust(x + Δ)| ≤ 1 / 6` for all `x ∈ {0,1}^n` and `Δ ∈ [-1/3, 1/3]^n`.
-/
theorem exists_robust_mvPolynomial_sixth {n d : ℕ} {p : BitString n → ℝ}
    (hp_deg : p ∈ lowDegree ℝ (Fin n) d)
    (hp_range : ∀ x : BitString n, -1 / 3 ≤ p x ∧ p x ≤ 4 / 3) :
    ∃ p_rob : MvPolynomial (Fin n) ℝ,
      p_rob.totalDegree ≤ 2002 * d + 10010 ∧
      ∀ (x : BitString n) (Δ : Fin n → ℝ), (∀ j, |Δ j| ≤ 1 / 3) →
        |MvPolynomial.eval (fun j => bitVal ℝ (x j) + Δ j) p_rob - p x| ≤ 1 / 6 := by
  classical
  let q : BitString n → ℝ := fun x => (6 / 5 : ℝ) * (p x - 1 / 2)
  have hq_deg : q ∈ lowDegree ℝ (Fin n) d :=
    Submodule.smul_mem _ (6 / 5 : ℝ) (Submodule.sub_mem _ hp_deg (const_mem_lowDegree d (1 / 2)))
  have hq_bound : ∀ x : BitString n, |q x| ≤ 1 := by
    intro x
    have hr := hp_range x
    rw [abs_le]; dsimp [q]; constructor <;> linarith
  let Q : MvPolynomial (Fin n) ℝ :=
    ∑ S : Finset (Fin n),
      if #S ≤ d then MvPolynomial.C (fourierCoeff q S) * ∏ j ∈ S, (-MvPolynomial.X j) else 0
  have hQ_eval_cube : ∀ x : BitString n,
      MvPolynomial.eval (fun j => if x j then (1 : ℝ) else -1) Q = q x := by
    intro x
    simp only [Q, map_sum]
    have hterm : ∀ S : Finset (Fin n),
        MvPolynomial.eval (fun j => if x j then (1 : ℝ) else -1)
          (if #S ≤ d then MvPolynomial.C (fourierCoeff q S) *
            ∏ j ∈ S, (-MvPolynomial.X j) else 0) =
        fourierCoeff q S * chi ℝ S x := by
      intro S
      by_cases hSd : #S ≤ d
      · simp only [hSd, ↓reduceIte, map_mul, MvPolynomial.eval_C, map_prod, map_neg,
          MvPolynomial.eval_X, chi_eq_prod_signVal]
        congr 1; refine prod_congr rfl fun j _ => by cases x j <;> simp [signVal]
      · simp only [hSd, ↓reduceIte, map_zero]
        rw [fourierCoeff_eq_zero_of_mem_lowDegree hq_deg (Nat.lt_of_not_ge hSd), zero_mul]
    rw [sum_congr rfl fun S _ => hterm S, sum_fourierCoeff_mul_chi]
  have hQ_interp : ∀ v : Fin n → ℂ,
      MvPolynomial.aeval v Q =
        ∑ a : BitString n, (q a : ℂ) *
          ∏ j : Fin n, (if a j then (1 + v j) / 2 else (1 - v j) / 2) := by
    intro v
    have hcoeff : ∀ S : Finset (Fin n),
        (fourierCoeff q S : ℂ) =
          (2 ^ n : ℂ)⁻¹ * ∑ a : BitString n, (q a : ℂ) *
            ∏ j ∈ S, (if a j then (-1 : ℂ) else 1) := by
      intro S
      rw [fourierCoeff_eq_sum]
      simp only [chi_eq_prod_signVal, Fintype.card_fin]
      push_cast
      rw [div_eq_inv_mul]
      congr 1
      refine sum_congr rfl fun a _ => ?_
      congr 1
      refine prod_congr rfl fun j _ => by cases a j <;> simp [signVal]
    have hQ_full : MvPolynomial.aeval v Q =
        ∑ S : Finset (Fin n), (fourierCoeff q S : ℂ) * ∏ j ∈ S, (-v j) := by
      simp only [Q, map_sum]
      refine sum_congr rfl fun S _ => ?_
      by_cases hSd : #S ≤ d
      · simp [hSd]
      · simp only [hSd, ↓reduceIte, map_zero,
          fourierCoeff_eq_zero_of_mem_lowDegree hq_deg (Nat.lt_of_not_ge hSd),
          Complex.ofReal_zero, zero_mul]
    rw [hQ_full]
    simp_rw [hcoeff]
    have hswap : (∑ S : Finset (Fin n),
        ((2 ^ n : ℂ)⁻¹ * ∑ a : BitString n, (q a : ℂ) *
          ∏ j ∈ S, (if a j then (-1 : ℂ) else 1)) * ∏ j ∈ S, (-v j)) =
        ∑ a : BitString n, (q a : ℂ) *
          ((2 ^ n : ℂ)⁻¹ * ∑ S : Finset (Fin n),
            ∏ j ∈ S, ((if a j then (-1 : ℂ) else 1) * (-v j))) := by
      have h1 : ∀ S : Finset (Fin n),
          ((2 ^ n : ℂ)⁻¹ * ∑ a : BitString n, (q a : ℂ) *
            ∏ j ∈ S, (if a j then (-1 : ℂ) else 1)) * ∏ j ∈ S, (-v j) =
          ∑ a : BitString n, (q a : ℂ) * ((2 ^ n : ℂ)⁻¹ *
            ∏ j ∈ S, ((if a j then (-1 : ℂ) else 1) * (-v j))) := by
        intro S
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [prod_mul_distrib]; ring
      rw [sum_congr rfl fun S _ => h1 S, sum_comm]
      refine sum_congr rfl fun a _ => by rw [← mul_sum, ← mul_sum]
    rw [hswap]
    refine sum_congr rfl fun a _ => ?_
    congr 1
    have hprod_sum : (∑ S : Finset (Fin n), ∏ j ∈ S, ((if a j then (-1 : ℂ) else 1) * (-v j))) =
        ∏ j : Fin n, (1 + (if a j then (-1 : ℂ) else 1) * (-v j)) := by
      rw [Finset.prod_one_add]
      have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
        ext S; simp
      rw [hpow]
    rw [hprod_sum]
    have h2n : (2 ^ n : ℂ)⁻¹ = ∏ _j : Fin n, (2 : ℂ)⁻¹ := by
      simp
    rw [h2n, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    cases a j <;> simp <;> ring
  have hQ_real_unit : ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) → |MvPolynomial.eval v Q| ≤ 1 := by
    intro v hv
    have hreal : MvPolynomial.eval v Q =
        ∑ a : BitString n, q a * ∏ j : Fin n, (if a j then (1 + v j) / 2 else (1 - v j) / 2) := by
      have hC := (ofReal_eval_mvPolynomial Q v).trans (hQ_interp (fun j => (v j : ℂ)))
      have hC' : ((MvPolynomial.eval v Q : ℝ) : ℂ) =
          ((∑ a : BitString n, q a *
            ∏ j : Fin n, (if a j then (1 + v j) / 2 else (1 - v j) / 2) : ℝ) : ℂ) := by
        rw [hC]; push_cast; refine sum_congr rfl fun a _ => ?_
        congr 1; refine prod_congr rfl fun j _ => by cases a j <;> simp
      exact_mod_cast hC'
    rw [hreal]
    have hprob_nn : ∀ a : BitString n,
        0 ≤ ∏ j : Fin n, (if a j then (1 + v j) / 2 else (1 - v j) / 2) := fun a =>
      prod_nonneg fun j _ => by
        have := abs_le.mp (hv j)
        cases a j <;> simp <;> linarith
    have hprob_sum : ∑ a : BitString n,
        ∏ j : Fin n, (if a j then (1 + v j) / 2 else (1 - v j) / 2) = 1 := by
      rw [← Fintype.prod_sum fun (j : Fin n) (b : Bool) =>
        if b then (1 + v j) / 2 else (1 - v j) / 2]
      exact Finset.prod_eq_one fun j _ => by simp; ring
    calc |∑ a : BitString n, q a * ∏ j : Fin n, (if a j then (1 + v j) / 2 else (1 - v j) / 2)|
        ≤ ∑ a : BitString n, |q a * ∏ j : Fin n, (if a j then (1 + v j) / 2 else (1 - v j) / 2)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : BitString n, ∏ j : Fin n, (if a j then (1 + v j) / 2 else (1 - v j) / 2) := by
          refine sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (hprob_nn a)]
          exact mul_le_of_le_one_left (hprob_nn a) (hq_bound a)
      _ = 1 := hprob_sum
  have hslice_deg : ∀ a b : Fin n → ℝ,
      (MvPolynomial.aeval (fun j => Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)
        Q).natDegree ≤ d := by
    intro a b
    let F : ℝ[X] :=
      MvPolynomial.aeval (fun j => Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X) Q
    change F.natDegree ≤ d
    have hF : F = ∑ S : Finset (Fin n),
        if #S ≤ d then Polynomial.C (fourierCoeff q S) *
          ∏ j ∈ S, -(Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X) else 0 := by
      simp only [F, Q, map_sum]
      refine sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [hF]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun S _ => ?_)
    dsimp only [Function.comp_apply]
    split_ifs with hSd
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hsum : ∑ j ∈ S, (-(Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)).natDegree ≤
          ∑ _j ∈ S, 1 := Finset.sum_le_sum fun j _ => by
        rw [Polynomial.natDegree_neg]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
      exact hsum.trans (by simpa using hSd)
    · simp
  have hQ_real_four : ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 4) →
      |MvPolynomial.eval v Q| ≤ 3 * (9 : ℝ) ^ d := by
    intro v hv
    let h : ℝ[X] := MvPolynomial.aeval (fun j => Polynomial.C (0 : ℝ) +
      Polynomial.C (v j / 4) * Polynomial.X) Q
    have hdeg : h.natDegree ≤ d := hslice_deg 0 (fun j => v j / 4)
    have hval : ∀ s : ℝ, h.eval s = MvPolynomial.eval (fun j => s * (v j / 4)) Q := by
      intro s
      dsimp [h]
      rw [eval_aeval_mvPolynomial]
      have hfun : (fun j => (Polynomial.C (0 : ℝ) + Polynomial.C (v j / 4) * Polynomial.X).eval s) =
          fun j => s * (v j / 4) := funext fun j => by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          zero_add]
        ring
      rw [hfun]
    have hbd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |h.eval s| ≤ 1 := by
      intro s hs
      rw [hval s]
      refine hQ_real_unit _ fun j => ?_
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hs1 : |s| ≤ 1 := abs_le.mpr hs
      have hv4 : |v j| / 4 ≤ 1 := by linarith [hv j]
      exact (mul_le_mul hs1 hv4 (by positivity) zero_le_one).trans (by norm_num)
    have hC := norm_aeval_le_of_bound_Icc hdeg zero_le_one hbd (z := (4 : ℂ)) (M := 4)
      (by norm_num) (by simp)
    have h4 : Polynomial.aeval (4 : ℂ) h = ((Polynomial.eval 4 h : ℝ) : ℂ) := by
      simpa using aeval_ofReal_polynomial h 4
    have hev4 : h.eval 4 = MvPolynomial.eval v Q := by
      have hfun : (fun j => 4 * (v j / 4)) = v := funext fun j => by ring
      rw [hval 4, hfun]
    rw [h4, hev4, Complex.norm_real, Real.norm_eq_abs] at hC
    simpa [show (2 * (4 : ℝ) + 1) = 9 by norm_num] using hC
  have hQ_complex_two : ∀ u : Fin n → ℂ, (∀ j, ‖u j‖ ≤ 2) →
      ‖MvPolynomial.aeval u Q‖ ≤ 9 * (27 : ℝ) ^ d := by
    intro u hu
    let a : Fin n → ℝ := fun j => (u j).re
    let b : Fin n → ℝ := fun j => (u j).im
    have ha2 : ∀ j, |a j| ≤ 2 := fun j => (Complex.abs_re_le_norm (u j)).trans (hu j)
    have hb2 : ∀ j, |b j| ≤ 2 := fun j => (Complex.abs_im_le_norm (u j)).trans (hu j)
    let h : ℝ[X] := MvPolynomial.aeval (fun j => Polynomial.C (a j) +
      Polynomial.C (b j) * Polynomial.X) Q
    have hdeg : h.natDegree ≤ d := hslice_deg a b
    have hval : ∀ s : ℝ, h.eval s = MvPolynomial.eval (fun j => a j + b j * s) Q := by
      intro s
      dsimp [h]
      rw [eval_aeval_mvPolynomial]
      have hfun : (fun j => (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X).eval s) =
          fun j => a j + b j * s := funext fun j => by simp
      rw [hfun]
    have hbd : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |h.eval s| ≤ 3 * (9 : ℝ) ^ d := by
      intro s hs
      rw [hval s]
      refine hQ_real_four _ fun j => ?_
      have hs1 : |s| ≤ 1 := abs_le.mpr hs
      calc |a j + b j * s| ≤ |a j| + |b j * s| := abs_add_le _ _
        _ = |a j| + |b j| * |s| := by rw [abs_mul]
        _ ≤ 2 + 2 * 1 := add_le_add (ha2 j)
            (mul_le_mul (hb2 j) hs1 (abs_nonneg _) (by norm_num))
        _ = 4 := by norm_num
    have hC := norm_aeval_le_of_bound_Icc hdeg (by positivity) hbd (z := Complex.I) (M := 1)
      le_rfl (by simp)
    have hI : Polynomial.aeval Complex.I h = MvPolynomial.aeval u Q := by
      dsimp [h]
      rw [aeval_aeval_mvPolynomial]
      have hfun : (fun j => Polynomial.aeval Complex.I
            (Polynomial.C (a j) + Polynomial.C (b j) * Polynomial.X)) = u :=
        funext fun j => by simp [a, b, Complex.re_add_im]
      rw [hfun]
    rw [hI] at hC
    calc ‖MvPolynomial.aeval u Q‖
        ≤ 3 * (3 * (9 : ℝ) ^ d) * (2 * 1 + 1) ^ d := hC
      _ = 9 * (27 : ℝ) ^ d := by
          rw [show (2 * (1 : ℝ) + 1) = 3 by norm_num]
          calc 3 * (3 * (9 : ℝ) ^ d) * (3 : ℝ) ^ d = 9 * ((9 : ℝ) ^ d * (3 : ℝ) ^ d) := by ring
            _ = 9 * (27 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  let A : ℕ → ℝ[X] := fun i => stepPoly (500 * 2 ^ i)
  let Δp : ℕ → ℝ[X] := fun i => A i - A (i - 1)
  have hA_deg : ∀ i, (A i).natDegree ≤ 1001 * 2 ^ i := fun i =>
    (natDegree_stepPoly_le _).trans (by
      have : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
      omega)
  have hΔ_deg : ∀ i, 1 ≤ i → (Δp i).natDegree ≤ 1001 * 2 ^ i := fun i hi => by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (hA_deg i) ?_)
    exact (hA_deg (i - 1)).trans
      (Nat.mul_le_mul_left 1001 (Nat.pow_le_pow_right (by norm_num) (by omega)))
  let linCoord : Fin n → MvPolynomial (Fin n) ℝ := fun j =>
    MvPolynomial.C (3 / 5 : ℝ) * (MvPolynomial.C (2 : ℝ) * MvPolynomial.X j - 1)
  have hlin_deg : ∀ j, (linCoord j).totalDegree ≤ 1 := by
    intro j
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]
  have haeval_lin_deg : ∀ (r : ℝ[X]) (j : Fin n),
      (Polynomial.aeval (linCoord j) r).totalDegree ≤ r.natDegree := by
    intro r j
    rw [Polynomial.aeval_eq_sum_range]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
    have htr : t ≤ r.natDegree := Nat.lt_succ_iff.mp (mem_range.mp ht)
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left t (hlin_deg j)).trans (by omega))
  let U : ℕ → Fin n → (MvPolynomial (Fin n) ℝ)[X] := fun L j =>
    Polynomial.C (Polynomial.aeval (linCoord j) (A 0)) +
      ∑ i ∈ Icc 1 L, Polynomial.C (Polynomial.aeval (linCoord j) (Δp i)) * Polynomial.X ^ (2 ^ i)
  let G : ℕ → (MvPolynomial (Fin n) ℝ)[X] := fun L => MvPolynomial.aeval (U L) Q
  have hG_eq : ∀ L, G L = ∑ S : Finset (Fin n),
      if #S ≤ d then Polynomial.C (MvPolynomial.C (fourierCoeff q S)) *
        ∏ j ∈ S, (-U L j) else 0 := by
    intro L
    simp only [G, Q, map_sum]
    refine sum_congr rfl fun S _ => by split_ifs <;> simp
  have hG_coeff_deg : ∀ L m, ((G L).coeff m).totalDegree ≤ 1001 * (d + m) := by
    intro L
    have hU_deg : ∀ (j : Fin n) (m : ℕ), ((U L j).coeff m).totalDegree ≤ 1001 * (1 + m) := by
      intro j m
      simp only [U, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · split_ifs with hm0
        · exact (haeval_lin_deg (A 0) j).trans ((hA_deg 0).trans (by omega))
        · simp
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
        split_ifs with hmi
        · rw [mul_one]
          exact (haeval_lin_deg (Δp i) j).trans ((hΔ_deg i hi1).trans (by subst hmi; omega))
        · simp
    have hprod_deg : ∀ (S : Finset (Fin n)) (m : ℕ),
        ((∏ j ∈ S, (-U L j)).coeff m).totalDegree ≤ 1001 * (#S + m) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro m
        simp only [prod_empty, card_empty, zero_add, Polynomial.coeff_one]
        split_ifs <;> simp
      | insert a S ha ih =>
        intro m
        rw [prod_insert ha, card_insert_of_notMem ha, Polynomial.coeff_mul]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun ab hab => ?_)
        have hsum_ab : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [Polynomial.coeff_neg, MvPolynomial.totalDegree_neg]
        have h1 := hU_deg a ab.1
        have h2 := ih ab.2
        omega
    intro m
    rw [hG_eq L, Polynomial.finsetSum_coeff]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ => ?_)
    split_ifs with hSd
    · rw [Polynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (hprod_deg S m).trans (by omega)
    · simp
  let M0 : ℕ := d + 10
  have hG_coeff_stable : ∀ L, M0 ≤ L → ∀ m ≤ M0, (G L).coeff m = (G M0).coeff m := by
    intro L hLM
    have hU_eq : ∀ (j : Fin n) (m : ℕ), m ≤ M0 → (U L j).coeff m = (U M0 j).coeff m := by
      intro j m hm
      simp only [U, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      congr 1
      symm
      refine sum_subset (Icc_subset_Icc_right hLM) fun i hi hni => ?_
      have hi_gt : M0 < i := by simp only [mem_Icc] at hi hni; omega
      have hpow_gt : m < 2 ^ i := lt_of_le_of_lt hm (lt_trans hi_gt (Nat.lt_two_pow_self))
      have hne : m ≠ 2 ^ i := hpow_gt.ne
      simp only [hne, ↓reduceIte, mul_zero]
    have hprod_eq : ∀ (S : Finset (Fin n)) (m : ℕ), m ≤ M0 →
        (∏ j ∈ S, (-U L j)).coeff m = (∏ j ∈ S, (-U M0 j)).coeff m := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro m _; simp
      | insert a S ha ih =>
        intro m hm
        rw [prod_insert ha, prod_insert ha, Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine sum_congr rfl fun ab hab => ?_
        have hsum_ab : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
        rw [Polynomial.coeff_neg, Polynomial.coeff_neg, hU_eq a ab.1 (by omega),
          ih ab.2 (by omega)]
    intro m hm
    rw [hG_eq L, hG_eq M0, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine sum_congr rfl fun S _ => ?_
    split_ifs <;> simp [hprod_eq S m hm]
  let q_rob : MvPolynomial (Fin n) ℝ := ∑ m ∈ range (M0 + 1), (G M0).coeff m
  let p_rob : MvPolynomial (Fin n) ℝ :=
    MvPolynomial.C (5 / 6 : ℝ) * q_rob + MvPolynomial.C (1 / 2 : ℝ)
  refine ⟨p_rob, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    have hm_le : m ≤ M0 := Nat.lt_succ_iff.mp (mem_range.mp hm)
    exact (hG_coeff_deg M0 m).trans (by omega)
  · intro x Δ hΔ
    let z : Fin n → ℝ := fun j => bitVal ℝ (x j) + Δ j
    let w : Fin n → ℝ := fun j => (3 / 5 : ℝ) * (2 * z j - 1)
    have hw_range : ∀ j, |w j| ∈ Set.Icc (1 / 5 : ℝ) 1 := by
      intro j
      have hΔj := abs_le.mp (hΔ j)
      cases hxj : x j
      · have hwj : w j ∈ Set.Icc (-1 : ℝ) (-1 / 5) := by
          dsimp [w, z]; simp only [hxj, bitVal_false]; constructor <;> linarith
        rw [abs_of_neg (by linarith [hwj.2])]
        exact ⟨by linarith [hwj.2], by linarith [hwj.1]⟩
      · have hwj : w j ∈ Set.Icc (1 / 5 : ℝ) 1 := by
          dsimp [w, z]; simp only [hxj, bitVal_true]; constructor <;> linarith
        rw [abs_of_nonneg (by linarith [hwj.1])]
        exact hwj
    have hw_sign : ∀ j, (if 0 ≤ w j then (1 : ℝ) else -1) = (if x j then 1 else -1) := by
      intro j
      have hΔj := abs_le.mp (hΔ j)
      cases hxj : x j
      · have hneg : ¬ (0 ≤ w j) := by dsimp [w, z]; simp only [hxj, bitVal_false]; linarith
        simp [hneg]
      · have hpos : 0 ≤ w j := by dsimp [w, z]; simp only [hxj, bitVal_true]; linarith
        simp [hpos]
    have hbase32 : (32 / 33 : ℝ) ^ 25 ≤ 1 / 2 := by norm_num
    have h500 : (32 / 33 : ℝ) ^ 500 ≤ (1 / 2 : ℝ) ^ 20 := by
      rw [show (500 : ℕ) = 25 * 20 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hbase32 20
    have hΔ_bound : ∀ i : ℕ, 1 ≤ i → ∀ j : Fin n,
        |(Δp i).eval (w j)| ≤ 16 * ((1 / 2 : ℝ) ^ 20) ^ (2 ^ (i - 1)) := by
      intro i hi j
      have h1 := (eval_stepPoly_abs_le_one (500 * 2 ^ i) (w j) (hw_range j)).2
      have h2 := (eval_stepPoly_abs_le_one (500 * 2 ^ (i - 1)) (w j) (hw_range j)).2
      have hsub : (Δp i).eval (w j) =
          ((A i).eval (w j) - (if 0 ≤ w j then 1 else -1)) -
          ((A (i - 1)).eval (w j) - (if 0 ≤ w j then 1 else -1)) := by
        simp [Δp]
      rw [hsub]
      have hpow_le : (32 / 33 : ℝ) ^ (500 * 2 ^ i) ≤ (32 / 33 : ℝ) ^ (500 * 2 ^ (i - 1)) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num)
          (Nat.mul_le_mul_left 500 (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h500_pow : (32 / 33 : ℝ) ^ (500 * 2 ^ (i - 1)) ≤ ((1 / 2 : ℝ) ^ 20) ^ (2 ^ (i - 1)) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) h500 _
      calc |((A i).eval (w j) - _) - ((A (i - 1)).eval (w j) - _)|
          ≤ |(A i).eval (w j) - _| + |(A (i - 1)).eval (w j) - _| := abs_sub _ _
        _ ≤ 8 * (32 / 33 : ℝ) ^ (500 * 2 ^ i) + 8 * (32 / 33 : ℝ) ^ (500 * 2 ^ (i - 1)) :=
            add_le_add h1 h2
        _ ≤ 16 * ((1 / 2 : ℝ) ^ 20) ^ (2 ^ (i - 1)) := by linarith
    have hlim : Filter.Tendsto (fun L => MvPolynomial.eval (fun j => (A L).eval (w j)) Q)
        Filter.atTop (nhds (q x)) := by
      rw [← hQ_eval_cube x]
      have hcont : Continuous (fun v : Fin n → ℝ => MvPolynomial.eval v Q) :=
        continuous_eval_mvPolynomial Q
      refine hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun j => ?_)
      rw [← hw_sign j, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun L => (eval_stepPoly_abs_le_one (500 * 2 ^ L) (w j) (hw_range j)).2) ?_
      have h0 : Filter.Tendsto (fun L : ℕ => 8 * ((1 / 2 : ℝ) ^ 20) ^ (2 ^ L))
          Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto (fun L : ℕ => ((1 / 2 : ℝ) ^ 20) ^ (2 ^ L))
            Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
        simpa using hsub.const_mul 8
      refine squeeze_zero (fun _ => by positivity) (fun L => ?_) h0
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h500 _) (by norm_num)
    have hev_close := (Metric.tendsto_atTop.mp hlim) (1 / 100) (by norm_num)
    obtain ⟨L1, hL1⟩ := hev_close
    let L : ℕ := max M0 L1
    have hLM0 : M0 ≤ L := le_max_left M0 L1
    have hclose1 : |MvPolynomial.eval (fun j => (A L).eval (w j)) Q - q x| ≤ 1 / 100 := by
      have := hL1 L (le_max_right M0 L1)
      rw [Real.dist_eq] at this
      exact this.le
    let evalC : MvPolynomial (Fin n) ℝ →+* ℂ :=
      Complex.ofRealHom.comp (MvPolynomial.eval z)
    let Pz : ℂ[X] := (G L).map evalC
    have hPz_eval : ∀ t : ℂ,
        Pz.eval t = MvPolynomial.aeval (fun j : Fin n =>
          (((A 0).eval (w j) : ℝ) : ℂ) +
            ∑ i ∈ Icc 1 L, (((Δp i).eval (w j) : ℝ) : ℂ) * t ^ (2 ^ i)) Q := by
      intro t
      have hU_eval : ∀ j : Fin n,
          ((U L j).map evalC).eval t =
            (((A 0).eval (w j) : ℝ) : ℂ) +
              ∑ i ∈ Icc 1 L, (((Δp i).eval (w j) : ℝ) : ℂ) * t ^ (2 ^ i) := by
        intro j
        have hlin_z : MvPolynomial.eval z (linCoord j) = w j := by
          simp [linCoord, w]
        have haeval_z : ∀ r : ℝ[X],
            evalC (Polynomial.aeval (linCoord j) r) = ((r.eval (w j) : ℝ) : ℂ) := by
          intro r
          change ((MvPolynomial.eval z (Polynomial.aeval (linCoord j) r) : ℝ) : ℂ) = _
          have : MvPolynomial.eval z (Polynomial.aeval (linCoord j) r) = r.eval (w j) := by
            rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
            refine sum_congr rfl fun k _ => by
              simp [hlin_z]
          rw [this]
        simp only [U, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_finsetSum,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          haeval_z]
      have hhom : ((Polynomial.evalRingHom t).comp (Polynomial.mapRingHom evalC)).comp
            (MvPolynomial.aeval (R := ℝ) (U L)).toRingHom =
          (MvPolynomial.aeval (R := ℝ) (fun j => ((U L j).map evalC).eval t)).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun r => by simp [evalC]) (fun j => by simp)
      have happly := congrFun (congrArg DFunLike.coe hhom) Q
      simpa [Pz, G, hU_eval] using happly
    have hPz_circle : ∀ θ : ℝ,
        ‖Pz.eval ((54 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ 9 * (27 : ℝ) ^ d := by
      intro θ
      rw [hPz_eval]
      refine hQ_complex_two _ fun j => ?_
      have hA0 : ‖(((A 0).eval (w j) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (eval_stepPoly_abs_le_one _ _ (hw_range j)).1
      have hsum_tail : ‖∑ i ∈ Icc 1 L, (((Δp i).eval (w j) : ℝ) : ℂ) *
          ((54 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 ^ i)‖ ≤ 1 := by
        calc ‖∑ i ∈ Icc 1 L, _‖
            ≤ ∑ i ∈ Icc 1 L, ‖(((Δp i).eval (w j) : ℝ) : ℂ) *
                ((54 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 ^ i)‖ := norm_sum_le _ _
          _ ≤ ∑ i ∈ Icc 1 L, 16 * (1 / 2 : ℝ) ^ (i + 4) := by
              refine sum_le_sum fun i hi => ?_
              have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
              rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_exp_ofReal_mul_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs]
              have h54 : (54 : ℝ) ^ (2 ^ i) = ((54 : ℝ) ^ 2) ^ (2 ^ (i - 1)) := by
                rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hi1]
              have hratio : (1 / 2 : ℝ) ^ 20 * (54 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 8 := by norm_num
              have hpow_ge : i + 4 ≤ 8 * 2 ^ (i - 1) := by
                have h2i : i ≤ 2 ^ (i - 1) := by
                  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
                  simp only [Nat.add_sub_cancel]
                  exact Nat.lt_two_pow_self
                omega
              calc |(Δp i).eval (w j)| * (54 : ℝ) ^ (2 ^ i)
                  ≤ (16 * ((1 / 2 : ℝ) ^ 20) ^ (2 ^ (i - 1))) *
                      (((54 : ℝ) ^ 2) ^ (2 ^ (i - 1))) := by
                    rw [← h54]
                    exact mul_le_mul_of_nonneg_right (hΔ_bound i hi1 j) (by positivity)
                _ = 16 * ((1 / 2 : ℝ) ^ 20 * (54 : ℝ) ^ 2) ^ (2 ^ (i - 1)) := by
                    rw [mul_assoc, ← mul_pow]
                _ ≤ 16 * ((1 / 2 : ℝ) ^ 8) ^ (2 ^ (i - 1)) := by gcongr
                _ = 16 * (1 / 2 : ℝ) ^ (8 * 2 ^ (i - 1)) := by rw [← pow_mul]
                _ ≤ 16 * (1 / 2 : ℝ) ^ (i + 4) := by
                    exact mul_le_mul_of_nonneg_left
                      (pow_le_pow_of_le_one (by positivity) (by norm_num) hpow_ge) (by norm_num)
          _ = ∑ i ∈ Icc 1 L, (1 / 2 : ℝ) ^ i := by
              refine sum_congr rfl fun i _ => by rw [pow_add]; norm_num; ring
          _ ≤ 1 := by
              have hgeom : ∑ i ∈ Icc 1 L, (1 / 2 : ℝ) ^ i = 1 - (1 / 2 : ℝ) ^ L := by
                induction L with
                | zero => simp
                | succ L ih =>
                  have hIcc : Icc 1 (L + 1) = insert (L + 1) (Icc 1 L) := by
                    ext i; simp only [mem_Icc, mem_insert]; omega
                  rw [hIcc, sum_insert (by simp [mem_Icc]), ih, pow_succ]
                  ring
              rw [hgeom]
              linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) L]
      calc ‖(((A 0).eval (w j) : ℝ) : ℂ) + ∑ i ∈ Icc 1 L, _‖
          ≤ ‖(((A 0).eval (w j) : ℝ) : ℂ)‖ + ‖∑ i ∈ Icc 1 L, _‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add hA0 hsum_tail
        _ = 2 := by norm_num
    have hPz_one : Pz.eval 1 = ((MvPolynomial.eval (fun j => (A L).eval (w j)) Q : ℝ) : ℂ) := by
      rw [hPz_eval 1]
      have htel : ∀ j : Fin n,
          (((A 0).eval (w j) : ℝ) : ℂ) +
            ∑ i ∈ Icc 1 L, (((Δp i).eval (w j) : ℝ) : ℂ) * (1 : ℂ) ^ (2 ^ i) =
          (((A L).eval (w j) : ℝ) : ℂ) := by
        intro j
        suffices hR : (A 0).eval (w j) + ∑ i ∈ Icc 1 L, (Δp i).eval (w j) = (A L).eval (w j) by
          have : (((A 0).eval (w j) : ℝ) : ℂ) +
              ∑ i ∈ Icc 1 L, (((Δp i).eval (w j) : ℝ) : ℂ) * 1 =
              (((A 0).eval (w j) + ∑ i ∈ Icc 1 L, (Δp i).eval (w j) : ℝ) : ℂ) := by
            push_cast; simp
          simpa using this.trans (congrArg Complex.ofReal hR)
        induction L with
        | zero => simp
        | succ L ih =>
          have hIcc : Icc 1 (L + 1) = insert (L + 1) (Icc 1 L) := by
            ext i; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp [mem_Icc])]
          have hΔ : (Δp (L + 1)).eval (w j) = (A (L + 1)).eval (w j) - (A L).eval (w j) := by
            simp [Δp]
          linarith
      simp_rw [htel]
      exact (ofReal_eval_mvPolynomial Q (fun j => (A L).eval (w j))).symm
    have hqrob_eq : (MvPolynomial.eval z q_rob : ℂ) = ∑ m ∈ range (M0 + 1), Pz.coeff m := by
      simp only [q_rob, map_sum, Complex.ofReal_sum]
      refine sum_congr rfl fun m hm => ?_
      have hm_le : m ≤ M0 := Nat.lt_succ_iff.mp (mem_range.mp hm)
      rw [← hG_coeff_stable L hLM0 m hm_le]
      simp [Pz, evalC]
    have htail_bound :
        |MvPolynomial.eval z q_rob -
          MvPolynomial.eval (fun j => (A L).eval (w j)) Q| ≤ 1 / 100 := by
      have hC_diff : ((MvPolynomial.eval z q_rob -
          MvPolynomial.eval (fun j => (A L).eval (w j)) Q : ℝ) : ℂ) =
          -(∑ m ∈ Ico (M0 + 1) (max (Pz.natDegree + 1) (M0 + 1)), Pz.coeff m) := by
        rw [Complex.ofReal_sub, hqrob_eq, ← hPz_one]
        have hsum_all : Pz.eval 1 =
            ∑ m ∈ range (max (Pz.natDegree + 1) (M0 + 1)), Pz.coeff m := by
          rw [Polynomial.eval_eq_sum_range' (n := max (Pz.natDegree + 1) (M0 + 1))
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
          simp only [one_pow, mul_one]
        rw [hsum_all]
        have hsplit := sum_range_add_sum_Ico (f := fun m => Pz.coeff m)
          (le_max_right (Pz.natDegree + 1) (M0 + 1))
        linear_combination hsplit
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hC_diff, norm_neg]
      have hcoeff_bd : ∀ m, ‖Pz.coeff m‖ ≤ 9 * (27 : ℝ) ^ d / (54 : ℝ) ^ m := fun m =>
        norm_coeff_le_of_circle_bound Pz (by norm_num) hPz_circle m
      calc ‖∑ m ∈ Ico (M0 + 1) (max (Pz.natDegree + 1) (M0 + 1)), Pz.coeff m‖
          ≤ ∑ m ∈ Ico (M0 + 1) (max (Pz.natDegree + 1) (M0 + 1)), ‖Pz.coeff m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Ico (M0 + 1) (max (Pz.natDegree + 1) (M0 + 1)),
              9 * (27 : ℝ) ^ d / (54 : ℝ) ^ m := sum_le_sum fun m _ => hcoeff_bd m
        _ ≤ (9 * (27 : ℝ) ^ d / (54 : ℝ) ^ (M0 + 1)) * 2 := by
            have hshift : ∑ m ∈ Ico (M0 + 1) (max (Pz.natDegree + 1) (M0 + 1)),
                9 * (27 : ℝ) ^ d / (54 : ℝ) ^ m =
                (9 * (27 : ℝ) ^ d / (54 : ℝ) ^ (M0 + 1)) *
                  ∑ t ∈ range (max (Pz.natDegree + 1) (M0 + 1) - (M0 + 1)),
                    (1 / 54 : ℝ) ^ t := by
              rw [mul_sum]
              refine Finset.sum_bij (fun m _ => m - (M0 + 1)) ?_ ?_ ?_ ?_
              · intro m hm; simp only [mem_Ico, mem_range] at hm ⊢; omega
              · intro m₁ hm₁ m₂ hm₂ h; simp only [mem_Ico] at hm₁ hm₂; omega
              · intro t ht; refine ⟨(M0 + 1) + t, ?_, by omega⟩
                simp only [mem_range, mem_Ico] at ht ⊢; omega
              · intro m hm
                have hge : M0 + 1 ≤ m := (mem_Icc.mp (Ico_subset_Icc_self hm)).1
                rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, ← pow_add,
                  Nat.add_sub_of_le hge]
            rw [hshift]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hgeom : ∀ K : ℕ, ∑ t ∈ range K, (1 / 54 : ℝ) ^ t ≤ 2 := by
              intro K
              calc ∑ t ∈ range K, (1 / 54 : ℝ) ^ t
                  ≤ ∑ t ∈ range K, (1 / 2 : ℝ) ^ t :=
                    sum_le_sum fun t _ => pow_le_pow_left₀ (by positivity) (by norm_num) t
                _ = 2 - 2 * (1 / 2 : ℝ) ^ K := by
                    induction K with
                    | zero => simp
                    | succ K ih => rw [sum_range_succ, ih, pow_succ]; ring
                _ ≤ 2 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
            exact hgeom _
        _ ≤ 1 / 100 := by
            have h54d : (54 : ℝ) ^ (M0 + 1) = (27 : ℝ) ^ d * (2 : ℝ) ^ d * (54 : ℝ) ^ 11 := by
              have hM0 : M0 + 1 = d + 11 := rfl
              rw [hM0, pow_add, show (54 : ℝ) = 27 * 2 by norm_num, mul_pow]
            rw [h54d]
            have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            have h27 : (0 : ℝ) < (27 : ℝ) ^ d := by positivity
            have hsimp : 9 * (27 : ℝ) ^ d / ((27 : ℝ) ^ d * (2 : ℝ) ^ d * (54 : ℝ) ^ 11) * 2 =
                18 / ((2 : ℝ) ^ d * (54 : ℝ) ^ 11) := by
              field_simp [h27.ne']; ring
            rw [hsimp, div_le_iff₀ (by positivity)]
            have : (54 : ℝ) ^ 11 ≤ (2 : ℝ) ^ d * (54 : ℝ) ^ 11 := by
              nlinarith [show (0 : ℝ) < (54 : ℝ) ^ 11 by positivity]
            have hbig : (1800 : ℝ) ≤ (54 : ℝ) ^ 11 := by norm_num
            linarith
    have hq_err : |MvPolynomial.eval z q_rob - q x| ≤ 1 / 50 := by
      rw [show MvPolynomial.eval z q_rob - q x =
          (MvPolynomial.eval z q_rob - MvPolynomial.eval (fun j => (A L).eval (w j)) Q) +
          (MvPolynomial.eval (fun j => (A L).eval (w j)) Q - q x) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    have hp_diff : MvPolynomial.eval z p_rob - p x =
        (5 / 6 : ℝ) * (MvPolynomial.eval z q_rob - q x) := by
      simp only [p_rob, map_add, map_mul, MvPolynomial.eval_C, q]; ring
    rw [hp_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)]
    linarith

/-- **Robust multivariate polynomial construction (error `1 / 3`)**:
for any degree-`d` polynomial `p : {0,1}^n → [-1/3, 4/3]`, there exists a multivariate polynomial
`p_robust : MvPolynomial (Fin n) ℝ` of total degree at most ` * d + 10010` such that
`|p(x) - p_robust(x + Δ)| ≤ 1 / 3` for all `x ∈ {0,1}^n` and `Δ ∈ [-1/3, 1/3]^n`.
-/
theorem exists_robust_mvPolynomial {n d : ℕ} {p : BitString n → ℝ}
    (hp_deg : p ∈ lowDegree ℝ (Fin n) d)
    (hp_range : ∀ x : BitString n, -1 / 3 ≤ p x ∧ p x ≤ 4 / 3) :
    ∃ p_rob : MvPolynomial (Fin n) ℝ,
      p_rob.totalDegree ≤ 2002 * d + 10010 ∧
      ∀ (x : BitString n) (Δ : Fin n → ℝ), (∀ j, |Δ j| ≤ 1 / 3) →
        |p x - MvPolynomial.eval (fun j => bitVal ℝ (x j) + Δ j) p_rob| ≤ 1 / 3 := by
  obtain ⟨p_rob, hdeg, herr⟩ := exists_robust_mvPolynomial_sixth hp_deg hp_range
  refine ⟨p_rob, hdeg, fun x Δ hΔ => ?_⟩
  rw [abs_sub_comm]
  exact (herr x Δ hΔ).trans (by norm_num)

end CslibFrontier.QueryComplexity
