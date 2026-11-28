module

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Markov–Chebyshev Degree Lower Bounds

This module proves a sharp discrete univariate Markov–Chebyshev degree lower bound and its
Boolean-cube consequence via Minsky–Papert symmetrization: any real polynomial bounded in magnitude
by `h > 0` on the integer grid `{0, 1, ..., n}` with `q(0) = h` and `q(1) ≤ 0` has degree at least
`√(n / 2)`.

## Main results

- `CslibFrontier.Foundations.Analysis.nat_le_two_mul_sq_of_eval_zero_eq`: univariate discrete
  Markov–Chebyshev bound `n ≤ 2 * d ^ 2` for real polynomials of degree at most `d`.
- `CslibFrontier.Foundations.Analysis.degree_ge_sqrt_half_of_sign_change_at_one`: multivariate
  Boolean-cube bound via layer symmetrization: any `p ∈ lowDegree ℝ (Fin n) d` satisfying
  `|p(x)| ≤ h`, `p(0ⁿ) = h > 0`, and `p(x) * p(0ⁿ) ≤ 0` on weight-`1` inputs satisfies
  `n ≤ 2 * d ^ 2` and `√(n / 2) ≤ d`.
-/

public section

namespace CslibFrontier.Foundations.Analysis

open Cslib Cslib.BitString Finset Polynomial Real
open Set (Icc Ioo)
open scoped BigOperators

private theorem abs_eval_sub_le_half_sq_of_deriv_zero_right (q : ℝ[X]) {a b K : ℝ}
    (hab : a ≤ b) (ha : (Polynomial.derivative q).eval a = 0)
    (hK : ∀ t ∈ Icc a b, |(Polynomial.derivative (Polynomial.derivative q)).eval t| ≤ K) :
    |q.eval b - q.eval a| ≤ K / 2 * (b - a) ^ 2 := by
  have hderiv1 : ∀ t ∈ Icc a b, |(Polynomial.derivative q).eval t| ≤ K * (t - a) := by
    intro t ht
    have h1 : MonotoneOn (fun s => K * (s - a) - (Polynomial.derivative q).eval s) (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (by fun_prop) (by fun_prop) fun s hs => ?_
      have hlin : HasDerivAt (fun x : ℝ => K * (x - a)) K s := by
        simpa [mul_one] using ((hasDerivAt_id s).sub_const a).const_mul K
      have hsf : HasDerivAt (fun s => K * (s - a) - (Polynomial.derivative q).eval s)
          (K - (Polynomial.derivative (Polynomial.derivative q)).eval s) s :=
        hlin.sub ((Polynomial.derivative q).hasDerivAt s)
      rw [hsf.deriv]
      linarith [(abs_le.1 (hK s (interior_subset hs))).2]
    have h2 : MonotoneOn (fun s => K * (s - a) + (Polynomial.derivative q).eval s) (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (by fun_prop) (by fun_prop) fun s hs => ?_
      have hlin : HasDerivAt (fun x : ℝ => K * (x - a)) K s := by
        simpa [mul_one] using ((hasDerivAt_id s).sub_const a).const_mul K
      have hsf : HasDerivAt (fun s => K * (s - a) + (Polynomial.derivative q).eval s)
          (K + (Polynomial.derivative (Polynomial.derivative q)).eval s) s :=
        hlin.add ((Polynomial.derivative q).hasDerivAt s)
      rw [hsf.deriv]
      linarith [(abs_le.1 (hK s (interior_subset hs))).1]
    have hle1 := h1 ⟨le_rfl, hab⟩ ht ht.1
    have hle2 := h2 ⟨le_rfl, hab⟩ ht ht.1
    dsimp only at hle1 hle2
    rw [sub_self, mul_zero, ha, sub_zero] at hle1
    rw [sub_self, mul_zero, ha, add_zero] at hle2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hquad_deriv : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ => K / 2 * (x - a) ^ 2) (K * (s - a)) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (s - a)) s := by
      have := (hasDerivAt_pow 2 (s - a)).comp s ((hasDerivAt_id s).sub_const a)
      simpa [Function.comp_def] using this
    have h2 := h1.const_mul (K / 2)
    have hval : K / 2 * (2 * (s - a)) = K * (s - a) := by ring
    rwa [hval] at h2
  have hm1 : MonotoneOn (fun s => K / 2 * (s - a) ^ 2 - (q.eval s - q.eval a)) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (by fun_prop) (by fun_prop) fun s hs => ?_
    have hsf : HasDerivAt (fun s => K / 2 * (s - a) ^ 2 - (q.eval s - q.eval a))
        (K * (s - a) - (Polynomial.derivative q).eval s) s :=
      (hquad_deriv s).sub ((q.hasDerivAt s).sub_const (q.eval a))
    rw [hsf.deriv]
    linarith [(abs_le.1 (hderiv1 s (interior_subset hs))).2]
  have hm2 : MonotoneOn (fun s => K / 2 * (s - a) ^ 2 + (q.eval s - q.eval a)) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (by fun_prop) (by fun_prop) fun s hs => ?_
    have hsf : HasDerivAt (fun s => K / 2 * (s - a) ^ 2 + (q.eval s - q.eval a))
        (K * (s - a) + (Polynomial.derivative q).eval s) s :=
      (hquad_deriv s).add ((q.hasDerivAt s).sub_const (q.eval a))
    rw [hsf.deriv]
    linarith [(abs_le.1 (hderiv1 s (interior_subset hs))).1]
  have hle1 := hm1 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hle2 := hm2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hle1 hle2
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem abs_eval_sub_le_half_sq_of_deriv_zero (q : ℝ[X]) {u v a K : ℝ}
    (ha : a ∈ Icc u v) (hderiv : (Polynomial.derivative q).eval a = 0)
    (hK : ∀ t ∈ Icc u v, |(Polynomial.derivative (Polynomial.derivative q)).eval t| ≤ K)
    {z : ℝ} (hz : z ∈ Icc u v) :
    |q.eval z - q.eval a| ≤ K / 2 * (z - a) ^ 2 := by
  rcases le_total a z with haz | hza
  · exact abs_eval_sub_le_half_sq_of_deriv_zero_right q haz hderiv
      fun t ht => hK t ⟨ha.1.trans ht.1, ht.2.trans hz.2⟩
  · set r : ℝ[X] := q.comp (C (2 * a) - X)
    have hr_eval (s : ℝ) : r.eval s = q.eval (2 * a - s) := by simp [r]
    have hr_d1_poly : Polynomial.derivative r =
        -((Polynomial.derivative q).comp (C (2 * a) - X)) := by
      simp [r, Polynomial.derivative_comp]
    have hr_d1 (s : ℝ) :
        (Polynomial.derivative r).eval s = -(Polynomial.derivative q).eval (2 * a - s) := by
      rw [hr_d1_poly]; simp
    have hr_d2 (s : ℝ) :
        (Polynomial.derivative (Polynomial.derivative r)).eval s =
          (Polynomial.derivative (Polynomial.derivative q)).eval (2 * a - s) := by
      rw [hr_d1_poly, Polynomial.derivative_neg, Polynomial.derivative_comp]
      simp
    have hbound := abs_eval_sub_le_half_sq_of_deriv_zero_right r (a := a) (b := 2 * a - z)
      (by linarith) (by rw [hr_d1]; simpa [show 2 * a - a = a by ring] using hderiv) fun t ht => by
        rw [hr_d2]
        exact hK (2 * a - t) ⟨by linarith [hz.1, ht.2], by linarith [ha.2, ht.1]⟩
    rw [hr_eval, hr_eval] at hbound
    have h1 : 2 * a - (2 * a - z) = z := by ring
    have h2 : 2 * a - a = a := by ring
    have h3 : (2 * a - z - a) ^ 2 = (z - a) ^ 2 := by ring
    rw [h1, h2, h3] at hbound
    exact hbound

private theorem seven_mul_abs_eval_le_eight_mul_of_forall_nat {d n : ℕ} {q : ℝ[X]}
    (hq : q.natDegree ≤ d) (hn : 2 * d ^ 2 < n) {h : ℝ} (hh : 0 < h)
    (hb : ∀ k : ℕ, k ≤ n → |q.eval (k : ℝ)| ≤ h) :
    ∀ y ∈ Icc (0 : ℝ) n, 7 * |q.eval y| ≤ 8 * h := by
  have hn_pos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hnR.le)
    (continuous_abs.comp q.continuous).continuousOn
  set M := |q.eval y₀| with hM_def
  suffices hM : 7 * M ≤ 8 * h by
    intro y hy
    have hle : |q.eval y| ≤ M := hmax hy
    linarith
  by_cases hM0 : M = 0
  · linarith
  by_cases hend : y₀ = 0 ∨ y₀ = (n : ℝ)
  · rcases hend with rfl | rfl
    · have h0 := hb 0 (Nat.zero_le n)
      simp only [Nat.cast_zero] at h0
      linarith
    · have hn' := hb n le_rfl
      linarith
  · push Not at hend
    have hy₀_mem : y₀ ∈ Ioo (0 : ℝ) n := ⟨lt_of_le_of_ne hy₀.1 hend.1.symm,
      lt_of_le_of_ne hy₀.2 hend.2⟩
    have hloc : IsLocalMax (fun y => q.eval y ^ 2) y₀ := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy₀_mem) fun y hy => ?_
      have hle : |q.eval y| ≤ |q.eval y₀| := hmax (Set.Ioo_subset_Icc_self hy)
      nlinarith [sq_abs (q.eval y), sq_abs (q.eval y₀), abs_nonneg (q.eval y)]
    have hderiv_sq : deriv (fun y => q.eval y ^ 2) y₀ = 0 := hloc.deriv_eq_zero
    have hhas : HasDerivAt (fun y => q.eval y ^ 2)
        (2 * q.eval y₀ * (Polynomial.derivative q).eval y₀) y₀ := by
      have h1 := (hasDerivAt_pow 2 (q.eval y₀)).comp y₀ (q.hasDerivAt y₀)
      simpa [Function.comp_def, mul_assoc] using h1
    rw [hhas.deriv] at hderiv_sq
    have hqy₀ : q.eval y₀ ≠ 0 := fun h0 => hM0 (by simp [M, h0])
    have hd0 : (Polynomial.derivative q).eval y₀ = 0 := by
      rcases mul_eq_zero.1 hderiv_sq with h2 | hder
      · rcases mul_eq_zero.1 h2 with h2' | hq'
        · norm_num at h2'
        · exact absurd hq' hqy₀
      · exact hder
    have hM1 : ∀ y ∈ Icc (0 : ℝ) n,
        |(Polynomial.derivative q).eval y| ≤ 2 * (d : ℝ) ^ 2 / n * M := by
      intro y hy
      have hmk := sub_mul_abs_eval_derivative_le hq hnR (fun z hz => hmax hz) hy
      dsimp only [Function.comp_apply] at hmk
      rw [sub_zero, ← hM_def] at hmk
      rw [div_mul_eq_mul_div, le_div_iff₀ hnR]
      linarith
    have hM2 : ∀ y ∈ Icc (0 : ℝ) n,
        |(Polynomial.derivative (Polynomial.derivative q)).eval y| ≤
          4 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 * M := by
      intro y hy
      have hdeg' : (Polynomial.derivative q).natDegree ≤ d :=
        (natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans hq)
      have hmk := sub_mul_abs_eval_derivative_le hdeg' hnR hM1 hy
      rw [sub_zero] at hmk
      have hnn : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnR
      rw [div_mul_eq_mul_div, le_div_iff₀ hnn]
      have hmul : (n : ℝ) * ((n : ℝ) * |(Polynomial.derivative (Polynomial.derivative q)).eval y|) ≤
          (n : ℝ) * (2 * (d : ℝ) ^ 2 * (2 * (d : ℝ) ^ 2 / n * M)) :=
        mul_le_mul_of_nonneg_left hmk hnR.le
      have hsimp : (n : ℝ) * (2 * (d : ℝ) ^ 2 * (2 * (d : ℝ) ^ 2 / n * M)) =
          4 * (d : ℝ) ^ 4 * M := by
        field_simp
        ring
      nlinarith
    set k := ⌊y₀ + 1 / 2⌋₊
    have hk₁ : (k : ℝ) ≤ y₀ + 1 / 2 := Nat.floor_le (by linarith [hy₀.1])
    have hk₂ : y₀ + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
    have hkN : k ≤ n :=
      Nat.lt_succ_iff.1 (by exact_mod_cast (by linarith [hy₀.2] : (k : ℝ) < n + 1))
    have hdiff := abs_eval_sub_le_half_sq_of_deriv_zero q hy₀ hd0 hM2
      (z := (k : ℝ)) ⟨k.cast_nonneg, by exact_mod_cast hkN⟩
    have hsq : ((k : ℝ) - y₀) ^ 2 ≤ 1 / 4 := by
      have habs : |(k : ℝ) - y₀| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_le.1 habs]
    have hstep : |q.eval (k : ℝ) - q.eval y₀| ≤ (d : ℝ) ^ 4 / (2 * (n : ℝ) ^ 2) * M := by
      have h1 : 4 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 * M / 2 * ((k : ℝ) - y₀) ^ 2 ≤
          4 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 * M / 2 * (1 / 4) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : 4 * (d : ℝ) ^ 4 / (n : ℝ) ^ 2 * M / 2 * (1 / 4) =
          (d : ℝ) ^ 4 / (2 * (n : ℝ) ^ 2) * M := by ring
      linarith
    have hdn : (2 * (d : ℝ) ^ 2) < n := by exact_mod_cast hn
    have hratio : (d : ℝ) ^ 4 / (2 * (n : ℝ) ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg (d : ℝ)]
    have hMpos : 0 ≤ M := abs_nonneg _
    have hqk : |q.eval (k : ℝ)| ≤ h := hb k hkN
    have htri : M - h ≤ |q.eval (k : ℝ) - q.eval y₀| := by
      have := abs_sub_abs_le_abs_sub (q.eval y₀) (q.eval (k : ℝ))
      rw [abs_sub_comm] at this
      linarith
    have hprod : (d : ℝ) ^ 4 / (2 * (n : ℝ) ^ 2) * M ≤ (1 / 8) * M :=
      mul_le_mul_of_nonneg_right hratio hMpos
    linarith

private theorem cos_le_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hm : MonotoneOn (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht => ?_
    have htpos : 0 < t := by simpa [interior_Ici] using ht
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      have hv : (2 : ℕ) * t ^ (2 - 1) / 2 = t := by norm_num
      rwa [hv] at this
    have h2 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (t ^ 3 / 6) t := by
      have := (hasDerivAt_pow 4 t).div_const 24
      have hv : (4 : ℕ) * t ^ (4 - 1) / 24 = t ^ 3 / 6 := by
        simp only [Nat.cast_ofNat]; ring
      rwa [hv] at this
    have h3 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
        (0 - t + t ^ 3 / 6 - -Real.sin t) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub h1).add h2).sub (Real.hasDerivAt_cos t)
    rw [h3.deriv]
    linarith [Real.sin_gt_sub_cube htpos]
  have hle := hm (Set.mem_Ici.2 le_rfl) hx hx
  simp only [zero_pow two_ne_zero, zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_zero, add_zero,
    Real.cos_zero, sub_self] at hle
  linarith

private theorem chebyshev_eval_zero_bounds {d n : ℕ} (hd : 1 ≤ d) (hn : 2 * d ^ 2 < n)
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_le : t₀ ≤ 1) :
    0 < (Chebyshev.T ℝ d).eval
        (Real.cos (π / (2 * d)) + t₀ / (n - t₀) * (1 + Real.cos (π / (2 * d)))) ∧
      (Chebyshev.T ℝ d).eval
        (Real.cos (π / (2 * d)) + t₀ / (n - t₀) * (1 + Real.cos (π / (2 * d)))) < 7 / 8 := by
  set x₀ : ℝ := Real.cos (π / (2 * d)) with hx₀_def
  set L0 : ℝ := x₀ + t₀ / ((n : ℝ) - t₀) * (1 + x₀) with hL0_def
  have hn3 : 3 ≤ n := by nlinarith
  have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (2 * (d : ℝ) ^ 2 + 1 : ℝ) ≤ n := by exact_mod_cast (show 2 * d ^ 2 + 1 ≤ n by omega)
  have hnt_pos : 0 < (n : ℝ) - t₀ := by linarith
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hx₀ : x₀ = 0 := by simp [x₀]
    have hL0_pos : 0 < L0 := by
      simp only [L0, hx₀, zero_add, add_zero, mul_one]
      exact div_pos ht₀_pos hnt_pos
    have hL0_le : L0 ≤ 1 / 2 := by
      simp only [L0, hx₀, zero_add, add_zero, mul_one]
      rw [div_le_div_iff₀ hnt_pos (by norm_num)]
      linarith
    have hT1 : (Chebyshev.T ℝ (1 : ℕ)).eval L0 = L0 := by simp
    rw [hT1]
    exact ⟨hL0_pos, by linarith⟩
  · have hd2R : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hd_pos : (0 : ℝ) < d := by linarith
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
    set θ := π / (4 * d) with hθ_def
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt : θ < 0.4 := by
      have hpi : π < 3.15 := Real.pi_lt_d2
      rw [hθ_def, div_lt_iff₀ (by positivity)]
      nlinarith
    have hsin_gt : 0.97 * θ < Real.sin θ := by
      have hs := Real.sin_gt_sub_cube hθ_pos
      have hsq : θ ^ 2 < 0.16 := by nlinarith
      nlinarith
    have hx₀_eq : 1 - x₀ = 2 * Real.sin θ ^ 2 := by
      have h2θ : 2 * θ = π / (2 * d) := by rw [hθ_def]; ring
      have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq θ]; ring
      rw [hx₀_def, ← h2θ, hcos]
      ring
    have hx₀_pos : 0 ≤ x₀ := by
      have hdiv_nn : 0 ≤ π / (2 * (d : ℝ)) := by positivity
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [pi_pos], div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith)⟩
    have hx₀_le1 : x₀ ≤ 1 := Real.cos_le_one _
    have h1x₀ : 1.15 / (d : ℝ) ^ 2 < 1 - x₀ := by
      rw [hx₀_eq]
      have hpi : 3.14 < π := Real.pi_gt_d2
      have hθ_lb : 3.14 / (4 * (d : ℝ)) < θ := by
        rw [hθ_def]
        exact div_lt_div_of_pos_right hpi (by positivity)
      have hsin_lb : 0.97 * (3.14 / (4 * (d : ℝ))) < Real.sin θ := by linarith
      have hlb_nn : 0 ≤ 0.97 * (3.14 / (4 * (d : ℝ))) := by positivity
      have hsin_sq : (0.97 * (3.14 / (4 * (d : ℝ)))) ^ 2 < Real.sin θ ^ 2 := by
        nlinarith [hlb_nn, hsin_lb]
      have hnum : 1.15 / (d : ℝ) ^ 2 < 2 * (0.97 * (3.14 / (4 * (d : ℝ)))) ^ 2 := by
        rw [show 2 * (0.97 * (3.14 / (4 * (d : ℝ)))) ^ 2 =
            (2 * 0.97 ^ 2 * 3.14 ^ 2 / 16) / (d : ℝ) ^ 2 by ring]
        exact div_lt_div_of_pos_right (by norm_num) hd2_pos
      linarith
    have hshift_le : t₀ / (n - t₀) * (1 + x₀) ≤ 1 / (d : ℝ) ^ 2 := by
      have h1 : t₀ / ((n : ℝ) - t₀) ≤ 1 / (2 * (d : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hnt_pos (by positivity)]
        nlinarith [hnR, ht₀_le]
      have h2 : 1 + x₀ ≤ 2 := by linarith [hx₀_le1]
      calc t₀ / ((n : ℝ) - t₀) * (1 + x₀)
          ≤ 1 / (2 * (d : ℝ) ^ 2) * 2 :=
            mul_le_mul h1 h2 (by linarith [hx₀_pos]) (by positivity)
        _ = 1 / (d : ℝ) ^ 2 := by field_simp
    have h1L0 : 0.15 / (d : ℝ) ^ 2 < 1 - L0 := by
      have heq1 : 1 - L0 = (1 - x₀) - t₀ / ((n : ℝ) - t₀) * (1 + x₀) := by rw [hL0_def]; ring
      have heq2 : 0.15 / (d : ℝ) ^ 2 = 1.15 / (d : ℝ) ^ 2 - 1 / (d : ℝ) ^ 2 := by ring
      linarith [heq1, heq2, h1x₀, hshift_le]
    have hL0_lt1 : L0 < 1 := by
      have hpos : (0 : ℝ) < 0.15 / (d : ℝ) ^ 2 := by positivity
      linarith [h1L0, hpos]
    have hL0_gt_x₀ : x₀ < L0 := by
      have hpos : 0 < t₀ / ((n : ℝ) - t₀) * (1 + x₀) := by positivity
      linarith [hL0_def, hpos]
    set α := Real.arccos L0 with hα_def
    have hcos_α : Real.cos α = L0 := Real.cos_arccos (by linarith [hx₀_pos, hL0_gt_x₀]) hL0_lt1.le
    have hα_pos : 0 < α := Real.arccos_pos.2 hL0_lt1
    have hα_lt : α < π / (2 * d) := by
      have hmem : π / (2 * d) ∈ Icc (0 : ℝ) π :=
        ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by nlinarith [pi_pos, hd2R])⟩
      rw [← Real.arccos_cos hmem.1 hmem.2, hα_def]
      exact Real.arccos_lt_arccos (by linarith [hx₀_pos]) hL0_gt_x₀ hL0_lt1.le
    have hα_le_pi : α ≤ π := by
      have hdiv : π / (2 * (d : ℝ)) ≤ π := div_le_self pi_pos.le (by linarith [hd2R])
      linarith [hα_lt, hdiv]
    have hdα_lt : (d : ℝ) * α < π / 2 := by
      have hmul := mul_lt_mul_of_pos_left hα_lt hd_pos
      have hsimp : (d : ℝ) * (π / (2 * d)) = π / 2 := by field_simp
      linarith [hmul, hsimp]
    have hdα_pos : 0 < (d : ℝ) * α := mul_pos hd_pos hα_pos
    have hT_eq : (Chebyshev.T ℝ d).eval L0 = Real.cos ((d : ℝ) * α) := by
      rw [← hcos_α, Chebyshev.T_real_cos]
      simp
    rw [hT_eq]
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hdα_pos], hdα_lt⟩, ?_⟩
    have h1cos : 1 - Real.cos α ≤ α ^ 2 / 2 := by
      have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
        conv_lhs => rw [show α = 2 * (α / 2) by ring]
        rw [Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (α / 2)]
      have hsin_le : Real.sin (α / 2) ≤ α / 2 := Real.sin_le (by linarith [hα_pos])
      have hsin_nn : 0 ≤ Real.sin (α / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hα_pos]) (by linarith [hα_le_pi])
      nlinarith [hcos, hsin_le, hsin_nn]
    have hdα_sq : (3 / 10 : ℝ) < ((d : ℝ) * α) ^ 2 := by
      rw [hcos_α] at h1cos
      have hmul : (d : ℝ) ^ 2 * (0.15 / (d : ℝ) ^ 2) < (d : ℝ) ^ 2 * (α ^ 2 / 2) :=
        mul_lt_mul_of_pos_left (by linarith [h1L0, h1cos]) hd2_pos
      have hsimp : (d : ℝ) ^ 2 * (0.15 / (d : ℝ) ^ 2) = 3 / 20 := by field_simp; norm_num
      have hsq_eq : (d : ℝ) ^ 2 * (α ^ 2 / 2) = ((d : ℝ) * α) ^ 2 / 2 := by ring
      linarith [hmul, hsimp, hsq_eq]
    have hdα_gt : (27 / 50 : ℝ) < (d : ℝ) * α := by
      by_contra hle
      push Not at hle
      have hsq : ((d : ℝ) * α) ^ 2 ≤ (27 / 50 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hdα_pos.le hle 2
      have hnum : (27 / 50 : ℝ) ^ 2 < 3 / 10 := by norm_num
      linarith [hdα_sq, hsq, hnum]
    have hdα_le_pi : (d : ℝ) * α ≤ π := by linarith [hdα_lt, pi_pos]
    have hcos_lt : Real.cos ((d : ℝ) * α) < Real.cos (27 / 50) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) hdα_le_pi hdα_gt
    have hcos54 : Real.cos (27 / 50) ≤ 1 - (27 / 50 : ℝ) ^ 2 / 2 + (27 / 50 : ℝ) ^ 4 / 24 :=
      cos_le_one_sub_sq_div_two_add_pow_four (by norm_num)
    have hnum78 : 1 - (27 / 50 : ℝ) ^ 2 / 2 + (27 / 50 : ℝ) ^ 4 / 24 < 7 / 8 := by norm_num
    linarith [hcos_lt, hcos54, hnum78]

/-- Univariate discrete Markov–Chebyshev bound: a real polynomial `q` of degree at most `d` with
`|q(k)| ≤ h` for all integers `0 ≤ k ≤ n`, `q(0) = h > 0`, and `q(1) ≤ 0` (when `n ≥ 1`) satisfies
`n ≤ 2 * d ^ 2` (equivalently `d ≥ √(n / 2)`). -/
theorem nat_le_two_mul_sq_of_eval_zero_eq {d n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {h : ℝ} (hh : 0 < h) (h0 : q.eval 0 = h) (h1 : 1 ≤ n → q.eval 1 ≤ 0)
    (hb : ∀ k : ℕ, k ≤ n → |q.eval (k : ℝ)| ≤ h) :
    n ≤ 2 * d ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_contra hgt
    have hn1 : 1 ≤ n := by omega
    have hconst : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hq)
    have heq : q.eval 1 = q.eval 0 := by rw [hconst]; simp
    linarith [h1 hn1]
  by_contra hlt
  push Not at hlt
  have hn1 : 1 ≤ n := by nlinarith
  have hn3 : 3 ≤ n := by nlinarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM78 : ∀ y ∈ Icc (0 : ℝ) n, 7 * |q.eval y| ≤ 8 * h :=
    seven_mul_abs_eval_le_eight_mul_of_forall_nat hq hlt hh hb
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hnR.le)
    (continuous_abs.comp q.continuous).continuousOn
  set M := |q.eval y₀|
  have hM_le : 7 * M ≤ 8 * h := hM78 y₀ hy₀
  have hM_bound : ∀ y ∈ Icc (0 : ℝ) n, |q.eval y| ≤ M := fun y hy => hmax hy
  have h0mem : (0 : ℝ) ∈ Icc (q.eval 1) (q.eval 0) := ⟨h1 hn1, by linarith⟩
  obtain ⟨t₀, ht₀_mem, ht₀_root⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) q.continuous.continuousOn h0mem
  dsimp only at ht₀_root
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun heq => by
    rw [← heq, h0] at ht₀_root; linarith
  have ht₀_le1 : t₀ ≤ 1 := ht₀_mem.2
  set x₀ := Real.cos (π / (2 * d))
  have hx₀_nn : 0 ≤ x₀ := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hdiv_nn : 0 ≤ π / (2 * (d : ℝ)) := by positivity
    exact Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [pi_pos], div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith)⟩
  have h1x₀_pos : 0 < 1 + x₀ := by linarith
  have hnt_pos : 0 < (n : ℝ) - t₀ := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  set s := (1 + x₀) / ((n : ℝ) - t₀)
  have hs_pos : 0 < s := div_pos h1x₀_pos hnt_pos
  set L : ℝ[X] := C x₀ - C s * (X - C t₀)
  have hL_eval (t : ℝ) : L.eval t = x₀ - s * (t - t₀) := by simp [L]
  have hL0 : L.eval 0 = x₀ + t₀ / ((n : ℝ) - t₀) * (1 + x₀) := by
    rw [hL_eval]; simp only [s]; ring
  have hLT := chebyshev_eval_zero_bounds hd hlt ht₀_pos ht₀_le1
  rw [← hL0] at hLT
  set T0 := (Chebyshev.T ℝ d).eval (L.eval 0)
  have hT0_pos : 0 < T0 := hLT.1
  have hT0_lt : T0 < 7 / 8 := hLT.2
  have hMT : M * T0 < h := by
    have hM_nn : 0 ≤ M := abs_nonneg _
    nlinarith
  set c := (M + h / T0) / 2 with hc_def
  have hMc : M < c := by
    have h1 : M < h / T0 := (lt_div_iff₀ hT0_pos).2 hMT
    linarith [hc_def, h1]
  have hcT : c * T0 < h := by
    have h1 : M * T0 < h := hMT
    have hc_eq : c * T0 = (M * T0 + h) / 2 := by
      simp only [c]; field_simp
    linarith
  set g : ℝ[X] := q - C c * (Chebyshev.T ℝ d).comp L
  have hL_deg : L.natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_C x₀ |>.le.trans (Nat.zero_le 1)) ?_)
    exact (natDegree_C_mul_le s (X - C t₀)).trans (natDegree_X_sub_C t₀).le
  have hg_deg : g.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le hq ?_)
    refine (natDegree_C_mul_le c _).trans ?_
    refine natDegree_comp_le.trans ?_
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left d hL_deg).trans (by simp)
  have hg0 : 0 < g.eval 0 := by
    simp only [g, eval_sub, eval_mul, eval_C, eval_comp, h0]
    linarith
  have hgt₀ : g.eval t₀ = 0 := by
    have hLt₀ : L.eval t₀ = x₀ := by rw [hL_eval]; ring
    have hTx₀ : (Chebyshev.T ℝ d).eval x₀ = 0 := by
      simp only [x₀, Chebyshev.T_real_cos]
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have harg : ((d : ℤ) : ℝ) * (π / (2 * d)) = π / 2 := by
        rw [Int.cast_natCast]; field_simp
      rw [harg, Real.cos_pi_div_two]
    simp only [g, eval_sub, eval_mul, eval_C, eval_comp, ht₀_root, hLt₀, hTx₀, mul_zero, sub_zero]
  obtain ⟨g₁, hg₁_eq⟩ := Polynomial.dvd_iff_isRoot.2 hgt₀
  have hg₁_ne : g₁ ≠ 0 := fun h0' => by
    rw [h0', mul_zero] at hg₁_eq
    rw [hg₁_eq, eval_zero] at hg0
    exact lt_irrefl 0 hg0
  have hg₁_deg : g₁.natDegree ≤ d - 1 := by
    have hmon : (X - C t₀ : ℝ[X]).Monic := Polynomial.monic_X_sub_C t₀
    have hnd := Polynomial.natDegree_mul' (p := X - C t₀) (q := g₁) (by
      rw [hmon.leadingCoeff, one_mul]; exact leadingCoeff_ne_zero.2 hg₁_ne)
    rw [← hg₁_eq, natDegree_X_sub_C] at hnd
    omega
  let t : ℕ → ℝ := fun j => t₀ + (x₀ - Real.cos (j * π / d)) / s
  have hLt (j : ℕ) : L.eval (t j) = Real.cos (j * π / d) := by
    rw [hL_eval]; simp only [t]; field_simp; ring
  have ht_gt (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) : t₀ < t j := by
    simp only [t]
    have hlt_ang : π / (2 * d) < j * π / d := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hpid : (0 : ℝ) < π * d := mul_pos pi_pos (by exact_mod_cast hd)
      nlinarith
    have hle_pi : (j : ℝ) * π / d ≤ π := by
      rw [div_le_iff₀ (by positivity)]
      have hjR : (j : ℝ) ≤ d := by exact_mod_cast hjd
      nlinarith [pi_pos]
    have hcos_lt : Real.cos (j * π / d) < x₀ :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle_pi hlt_ang
    linarith [div_pos (sub_pos.2 hcos_lt) hs_pos]
  have ht_le_n (j : ℕ) (hjd : j ≤ d) : t j ≤ n := by
    simp only [t, s]
    have h1 : -1 ≤ Real.cos (j * π / d) := Real.neg_one_le_cos _
    have hle : (x₀ - Real.cos (j * π / d)) / ((1 + x₀) / ((n : ℝ) - t₀)) ≤ (n : ℝ) - t₀ := by
      rw [div_div_eq_mul_div, div_le_iff₀ h1x₀_pos]
      nlinarith
    linarith
  have ht_strict {j : ℕ} (hjd : j + 1 ≤ d) : t j < t (j + 1) := by
    simp only [t]
    have hlt_ang : (j : ℝ) * π / d < ((j + 1 : ℕ) : ℝ) * π / d := by
      apply div_lt_div_of_pos_right _ (by positivity)
      push_cast; nlinarith [pi_pos]
    have hle_pi : ((j + 1 : ℕ) : ℝ) * π / d ≤ π := by
      rw [div_le_iff₀ (by positivity)]
      have hjR : ((j + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hjd
      nlinarith [pi_pos]
    have hcos_lt : Real.cos (((j + 1 : ℕ) : ℝ) * π / d) < Real.cos (j * π / d) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle_pi hlt_ang
    have hdiv : (x₀ - Real.cos (j * π / d)) / s <
        (x₀ - Real.cos (((j + 1 : ℕ) : ℝ) * π / d)) / s :=
      div_lt_div_of_pos_right (by linarith) hs_pos
    linarith
  have hg_eval_t (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
      ((-1 : ℝ) ^ (j + 1)) * g₁.eval (t j) > 0 := by
    have hTval : (Chebyshev.T ℝ d).eval (L.eval (t j)) = (-1 : ℝ) ^ j := by
      rw [hLt j, Chebyshev.T_real_cos]
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have harg : ((d : ℤ) : ℝ) * ((j : ℝ) * π / d) = j * π := by
        rw [Int.cast_natCast]; field_simp
      rw [harg, Real.cos_nat_mul_pi]
    have hq_le : |q.eval (t j)| ≤ M := hM_bound (t j)
      ⟨(ht₀_pos.trans (ht_gt j hj1 hjd)).le, ht_le_n j hjd⟩
    have hg_eq : g.eval (t j) = q.eval (t j) - c * (-1 : ℝ) ^ j := by
      simp only [g, eval_sub, eval_mul, eval_C, eval_comp, hTval]
    have hsign_g : 0 < (-1 : ℝ) ^ (j + 1) * g.eval (t j) := by
      rw [hg_eq]
      have hpow : (-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j = -1 := by
        rw [← pow_add, show j + 1 + j = 2 * j + 1 by ring, Odd.neg_one_pow ⟨j, rfl⟩]
      have hlin : (-1 : ℝ) ^ (j + 1) * (q.eval (t j) - c * (-1 : ℝ) ^ j) =
          c + (-1 : ℝ) ^ (j + 1) * q.eval (t j) := by
        calc (-1 : ℝ) ^ (j + 1) * (q.eval (t j) - c * (-1 : ℝ) ^ j)
            = (-1 : ℝ) ^ (j + 1) * q.eval (t j) - c * ((-1 : ℝ) ^ (j + 1) * (-1 : ℝ) ^ j) := by
              ring
          _ = c + (-1 : ℝ) ^ (j + 1) * q.eval (t j) := by rw [hpow]; ring
      rw [hlin]
      have habs : |(-1 : ℝ) ^ (j + 1) * q.eval (t j)| ≤ M := by
        simpa [abs_mul] using hq_le
      linarith [(abs_le.1 habs).1]
    have hfac : g.eval (t j) = (t j - t₀) * g₁.eval (t j) := by
      rw [hg₁_eq, eval_mul, eval_sub, eval_X, eval_C]
    rw [hfac] at hsign_g
    have hpos_diff : 0 < t j - t₀ := sub_pos.2 (ht_gt j hj1 hjd)
    have : 0 < (t j - t₀) * ((-1 : ℝ) ^ (j + 1) * g₁.eval (t j)) := by linarith
    exact pos_of_mul_pos_right this hpos_diff.le
  have hg₁_0 : g₁.eval 0 < 0 := by
    have hfac : g.eval 0 = (0 - t₀) * g₁.eval 0 := by
      rw [hg₁_eq, eval_mul, eval_sub, eval_X, eval_C]
    nlinarith
  have hg₁_1 : 0 < g₁.eval (t 1) := by
    have := hg_eval_t 1 le_rfl hd
    simpa using this
  have hex_root0 : ∃ r ∈ Ioo (0 : ℝ) (t 1), g₁.eval r = 0 := by
    have h0t1 : (0 : ℝ) ≤ t 1 := (ht₀_pos.trans (ht_gt 1 le_rfl hd)).le
    have h0mem' : (0 : ℝ) ∈ Icc (g₁.eval 0) (g₁.eval (t 1)) := ⟨hg₁_0.le, hg₁_1.le⟩
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc h0t1 g₁.continuous.continuousOn h0mem'
    dsimp only at hr_eq
    refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 fun h' => by rw [← h'] at hr_eq; linarith,
      lt_of_le_of_ne hr_mem.2 fun h' => by rw [h'] at hr_eq; linarith⟩, hr_eq⟩
  have hex_root_step :
      ∀ j : ℕ, 1 ≤ j → j + 1 ≤ d → ∃ r ∈ Ioo (t j) (t (j + 1)), g₁.eval r = 0 := by
    intro j hj1 hjd
    have hs1 := hg_eval_t j hj1 (by omega)
    have hs2 := hg_eval_t (j + 1) (by omega) hjd
    have ht_lt : t j < t (j + 1) := ht_strict hjd
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hp1 : (-1 : ℝ) ^ (m + m + 1) = -1 := Odd.neg_one_pow ⟨m, by omega⟩
      have hp2 : (-1 : ℝ) ^ (m + m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
      rw [hp1] at hs1; rw [hp2] at hs2
      have h0mem' : (0 : ℝ) ∈ Icc (g₁.eval (m + m |> t)) (g₁.eval (t (m + m + 1))) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc ht_lt.le g₁.continuous.continuousOn h0mem'
      dsimp only at hr_eq
      refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 fun h' => by rw [← h'] at hr_eq; linarith,
        lt_of_le_of_ne hr_mem.2 fun h' => by rw [h'] at hr_eq; linarith⟩, hr_eq⟩
    · have hp1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
      have hp2 : (-1 : ℝ) ^ (2 * m + 1 + 1 + 1) = -1 := Odd.neg_one_pow ⟨m + 1, by omega⟩
      rw [hp1] at hs1; rw [hp2] at hs2
      have h0mem' : (0 : ℝ) ∈ Icc (g₁.eval (t (2 * m + 1 + 1))) (g₁.eval (t (2 * m + 1))) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨r, hr_mem, hr_eq⟩ :=
        intermediate_value_Icc' ht_lt.le g₁.continuous.continuousOn h0mem'
      dsimp only at hr_eq
      refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 fun h' => by rw [← h'] at hr_eq; linarith,
        lt_of_le_of_ne hr_mem.2 fun h' => by rw [h'] at hr_eq; linarith⟩, hr_eq⟩
  have hex_all : ∀ k : Fin d, ∃ r : ℝ, g₁.eval r = 0 ∧
      (k.val = 0 ∧ r ∈ Ioo (0 : ℝ) (t 1) ∨
        1 ≤ k.val ∧ r ∈ Ioo (t k.val) (t (k.val + 1))) := by
    intro k
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · obtain ⟨r, hrI, hreq⟩ := hex_root0
      exact ⟨r, hreq, Or.inl ⟨hk0, hrI⟩⟩
    · obtain ⟨r, hrI, hreq⟩ := hex_root_step k.val hkpos (Nat.succ_le_of_lt k.isLt)
      exact ⟨r, hreq, Or.inr ⟨hkpos, hrI⟩⟩
  choose r hr_root hr_int using hex_all
  have ht_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ d → t a ≤ t b := by
    intro a b ha hab hbd
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt'
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (ht_strict hbd).le
  have hr_lt : ∀ i j : Fin d, i.val < j.val → r i < r j := by
    intro i j hlt_ij
    rcases hr_int i with ⟨hi0, hiI⟩ | ⟨hi1, hiI⟩
    · rcases hr_int j with ⟨hj0, _⟩ | ⟨hj1, hjI⟩
      · omega
      · exact hiI.2.trans_le ((ht_mono le_rfl hj1 (by omega)).trans hjI.1.le)
    · rcases hr_int j with ⟨hj0, _⟩ | ⟨hj1, hjI⟩
      · omega
      · exact hiI.2.trans_le ((ht_mono (by omega) hlt_ij (by omega)).trans hjI.1.le)
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt_ij | hlt_ji
    · exact lt_irrefl (r i) (hij ▸ hr_lt i j hlt_ij)
    · exact lt_irrefl (r j) (hij.symm ▸ hr_lt j i hlt_ji)
  have hsub : (univ : Finset (Fin d)).image r ⊆ g₁.roots.toFinset := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := mem_image.1 hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg₁_ne]
    exact hr_root k
  have hcard : d ≤ g₁.natDegree := by
    calc d = #(univ : Finset (Fin d)) := (card_fin d).symm
      _ = #((univ : Finset (Fin d)).image r) := (card_image_of_injective _ hr_inj).symm
      _ ≤ #g₁.roots.toFinset := card_le_card hsub
      _ ≤ Multiset.card g₁.roots := Multiset.toFinset_card_le _
      _ ≤ g₁.natDegree := Polynomial.card_roots' g₁
  omega

/-- Boolean-cube degree lower bound via layer symmetrization: if `p ∈ lowDegree ℝ (Fin n) d` and
`h > 0` satisfy `|p(x)| ≤ h` for all `x`, `p(0ⁿ) = h`, and `p(x) * p(0ⁿ) ≤ 0` for all weight-`1`
inputs `x`, then `n ≤ 2 * d ^ 2` and `√(n / 2) ≤ d`. -/
theorem degree_ge_sqrt_half_of_sign_change_at_one {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) {h : ℝ} (hh : 0 < h)
    (hbound : ∀ x, |p x| ≤ h) (hzero : p (fun _ => false) = h)
    (hweight1 : ∀ x, weight x = 1 → p x * p (fun _ => false) ≤ 0) :
    n ≤ 2 * d ^ 2 ∧ √((n : ℝ) / 2) ≤ (d : ℝ) := by
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hp
  rw [Fintype.card_fin] at hq_eval
  have hq0 : q.eval 0 = h := by
    rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by simp, hq_eval 0 (Nat.zero_le n)]
    have hset : ({x : BitString n | weight x = 0} : Finset (BitString n)) =
        {fun _ => false} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton, weight, card_eq_zero,
        filter_eq_empty_iff]
      exact ⟨fun hx => _root_.funext fun i => Bool.eq_false_iff.2 (hx (x := i) trivial),
        fun hx i _ => by simp [hx]⟩
    simp [layerAverage, hset, hzero]
  have hq1 : 1 ≤ n → q.eval 1 ≤ 0 := fun hn1 => by
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by simp, hq_eval 1 hn1, layerAverage]
    have hne : ({x : BitString n | weight x = 1} : Finset (BitString n)).Nonempty := by
      simpa only [weightLayer] using weightLayer_nonempty hn1
    refine expect_le hne fun x hx => ?_
    have hwx : weight x = 1 := (mem_filter.1 hx).2
    have hmul := hweight1 x hwx
    rw [hzero] at hmul
    nlinarith
  have hqb : ∀ k ≤ n, |q.eval (k : ℝ)| ≤ h := fun k hk => by
    rw [hq_eval k hk, layerAverage]
    have hne : ({x : BitString n | weight x = k} : Finset (BitString n)).Nonempty := by
      simpa only [weightLayer] using weightLayer_nonempty hk
    exact (abs_expect_le _ _).trans (expect_le hne fun x _ => hbound x)
  have hnat : n ≤ 2 * d ^ 2 := nat_le_two_mul_sq_of_eval_zero_eq hq_deg hh hq0 hq1 hqb
  refine ⟨hnat, ?_⟩
  rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
  have hnatR : (n : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

end CslibFrontier.Foundations.Analysis
