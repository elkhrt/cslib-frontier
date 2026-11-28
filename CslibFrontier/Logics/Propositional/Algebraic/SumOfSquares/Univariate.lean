/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Univariate Sum-of-Squares Representations on `ℝ` and `[0, 1]`

This module proves the classical univariate sum-of-squares representation theorems for real
polynomials with sharp degree bounds:

* Every univariate real polynomial `q : ℝ[X]` of degree at most `d` that is nonnegative on all of
  `ℝ` is a sum of two squares `a ^ 2 + b ^ 2` with `2 * a.natDegree ≤ d` and `2 * b.natDegree ≤ d`
  (`real_poly_nonneg_eq_sq_add_sq`).
* **Markov–Lukács representation on `[0, 1]`** (`real_poly_nonneg_Icc_sos`): every univariate real
  polynomial `h : ℝ[X]` of degree at most `d` that is nonnegative on `[0, 1]` can be written as
  `p₁ ^ 2 + p₂ ^ 2 + X * (1 - X) * (q₁ ^ 2 + q₂ ^ 2)` (when `d` is even) or
  `X * (p₁ ^ 2 + p₂ ^ 2) + (1 - X) * (q₁ ^ 2 + q₂ ^ 2)` (when `d` is odd), with sharp degree
  control on each summand.

The proof of `real_poly_nonneg_eq_sq_add_sq` proceeds by strong induction on `d` using the
fundamental theorem of algebra (`IsAlgClosed.exists_root` over `ℂ`) and the Brahmagupta–Fibonacci
identity for pairs of conjugate non-real roots. The Markov–Lukács representation follows via the
Möbius substitution `s = (1 + y ^ 2)⁻¹`, separating even and odd parts of the resulting
two-square decomposition, and homogenizing back to `[0, 1]`.

## Main results

* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.real_poly_nonneg_eq_sq_add_sq`:
  univariate sum-of-two-squares theorem on `ℝ`.
* `CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.real_poly_nonneg_Icc_sos`:
  Markov–Lukács weighted sum-of-squares theorem on `[0, 1]`.
-/

public section

open Polynomial Finset Real Set Filter
open scoped BigOperators Topology

namespace CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares

private lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, Finset.sum_insert ha, ih]

/-- Every univariate real polynomial `q : ℝ[X]` of degree at most `d` that is nonnegative on all of
`ℝ` is a sum of two squares `a ^ 2 + b ^ 2` with `2 * a.natDegree ≤ d` and `2 * b.natDegree ≤ d`. -/
theorem real_poly_nonneg_eq_sq_add_sq :
    ∀ (d : ℕ) (q : ℝ[X]), q.natDegree ≤ d → (∀ t : ℝ, 0 ≤ q.eval t) →
      ∃ a b : ℝ[X], 2 * a.natDegree ≤ d ∧ 2 * b.natDegree ≤ d ∧ q = a ^ 2 + b ^ 2 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro q hq_deg hq_nn
    by_cases hq0 : q = 0
    · exact ⟨0, 0, by simp, by simp, by simp [hq0]⟩
    by_cases hdeg0 : q.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 hdeg0
      have hc0 : 0 ≤ c := by simpa using hq_nn 0
      refine ⟨Polynomial.C (Real.sqrt c), 0, by simp, by simp, ?_⟩
      simp [← map_pow, Real.sq_sqrt hc0]
    have hdeg_map : (q.map Complex.ofRealHom).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]
      intro h0
      exact hdeg0 (Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 h0.le)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map Complex.ofRealHom) hdeg_map
    have hroot : Polynomial.aeval z q = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hz
    by_cases hzim : z.im = 0
    · set r : ℝ := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [hzim])
      have hqr : q.eval r = 0 := by
        rw [hz_eq] at hroot
        have h1 : ((q.eval r : ℝ) : ℂ) = 0 := by
          rwa [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply,
            Complex.coe_algebraMap] at hroot
        exact Complex.ofReal_eq_zero.1 h1
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.2 hqr
      have hq1_r : q₁.eval r = 0 := by
        by_contra hne
        have hcont : Continuous fun t ↦ q₁.eval t := q₁.continuous
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨δ, hδ, hneg⟩ :=
            Metric.continuousAt_iff.1 hcont.continuousAt (-q₁.eval r) (by linarith)
          have hval := hq_nn (r + δ / 2)
          rw [hq₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hval
          have hdist : dist (r + δ / 2) r < δ := by
            rw [Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith
          have hq1_neg : q₁.eval (r + δ / 2) < 0 := by
            have := hneg hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.1 this).2]
          nlinarith
        · obtain ⟨δ, hδ, hpos⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (q₁.eval r) hgt
          have hval := hq_nn (r - δ / 2)
          rw [hq₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hval
          have hdist : dist (r - δ / 2) r < δ := by
            rw [Real.dist_eq, show r - δ / 2 - r = -(δ / 2) by ring, abs_neg,
              abs_of_pos (half_pos hδ)]; linarith
          have hq1_pos : 0 < q₁.eval (r - δ / 2) := by
            have := hpos hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.1 this).1]
          nlinarith
      obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.2 hq1_r
      have hfac : q = (Polynomial.X - Polynomial.C r) ^ 2 * q₂ := by
        rw [hq₁, hq₂]; ring
      have hq2_ne : q₂ ≠ 0 := fun h ↦ hq0 (by simp [hfac, h])
      have hdeg2 : q.natDegree = 2 + q₂.natDegree := by
        rw [hfac, Polynomial.natDegree_mul (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero r)) hq2_ne,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hq2_nn : ∀ t : ℝ, 0 ≤ q₂.eval t := by
        intro t
        by_cases ht : t = r
        · subst ht
          have hcont : Continuous fun s ↦ q₂.eval s := q₂.continuous
          have hlim : Tendsto (fun k : ℕ ↦ q₂.eval (r + 1 / ((k : ℝ) + 1))) atTop (𝓝 (q₂.eval r)) :=
            hcont.continuousAt.tendsto.comp <| by
              simpa only [add_zero] using
                (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
          refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ ?_)
          have hpos : 0 < ((r + 1 / ((k : ℝ) + 1)) - r) ^ 2 := by
            rw [add_sub_cancel_left]; positivity
          have hval := hq_nn (r + 1 / ((k : ℝ) + 1))
          rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C] at hval
          exact nonneg_of_mul_nonneg_right hval hpos
        · have hpos : 0 < (t - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 ht)
          have hval := hq_nn t
          rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C] at hval
          exact nonneg_of_mul_nonneg_right hval hpos
      obtain ⟨a, b, ha, hb, hab⟩ := ih (d - 2) (by omega) q₂ (by omega) hq2_nn
      refine ⟨(Polynomial.X - Polynomial.C r) * a, (Polynomial.X - Polynomial.C r) * b, ?_, ?_, ?_⟩
      · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C r) (q := a)
        rw [Polynomial.natDegree_X_sub_C] at h1; omega
      · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C r) (q := b)
        rw [Polynomial.natDegree_X_sub_C] at h1; omega
      · rw [hfac, hab]; ring
    · let p2 : ℝ[X] := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
      have hp2_monic : p2.Monic := by
        have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2).Monic :=
          (Polynomial.monic_X_sub_C z.re).pow 2
        refine h1.add_of_left ?_
        rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C]
        exact (Polynomial.degree_C_le).trans_lt (by norm_num)
      have hp2_deg : p2.natDegree = 2 := by
        have h1 : ((Polynomial.X - Polynomial.C z.re) ^ 2).natDegree = 2 := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have h2 : (Polynomial.C (z.im ^ 2)).natDegree < ((Polynomial.X -
            Polynomial.C z.re) ^ 2).natDegree := by
          rw [h1, Polynomial.natDegree_C]; norm_num
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
      have hp2_eval_z : Polynomial.aeval z p2 = 0 := by
        simp only [p2, map_add, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
          Complex.coe_algebraMap]
        apply Complex.ext <;> simp [sq]
      set q₂ := q /ₘ p2
      set rem := q %ₘ p2
      have hdiv := Polynomial.modByMonic_add_div q p2
      have hrem_deg : rem.degree < p2.degree := Polynomial.degree_modByMonic_lt q hp2_monic
      have hrem_z : Polynomial.aeval z rem = 0 := by
        have h := congrArg (Polynomial.aeval z) hdiv
        rw [map_add, map_mul, hp2_eval_z, zero_mul, add_zero, hroot] at h
        exact h
      have hrem0 : rem = 0 := by
        by_contra hne
        have hnat : rem.natDegree ≤ 1 := by
          have hp2d : p2.degree = 2 := by
            rw [Polynomial.degree_eq_natDegree hp2_monic.ne_zero, hp2_deg]; rfl
          rw [hp2d, Polynomial.degree_eq_natDegree hne] at hrem_deg
          have : rem.natDegree < 2 := WithBot.coe_lt_coe.1 hrem_deg
          omega
        have hrem_lin : rem =
            Polynomial.C (rem.coeff 1) * Polynomial.X + Polynomial.C (rem.coeff 0) := by
          ext k
          rcases k with _ | _ | k'
          · simp
          · simp
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : rem.natDegree < k' + 2)]
            simp
        rw [hrem_lin] at hrem_z
        simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Complex.coe_algebraMap] at hrem_z
        have him := congrArg Complex.im hrem_z
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, Complex.zero_im] at him
        have hc1 : rem.coeff 1 = 0 := (mul_eq_zero.1 him).resolve_right hzim
        have hre := congrArg Complex.re hrem_z
        simp only [hc1, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_re,
          Complex.zero_re] at hre
        exact hne (by rw [hrem_lin, hc1, hre]; simp)
      have hfac : q = p2 * q₂ := by
        rw [← hdiv]
        change rem + p2 * q₂ = p2 * q₂
        rw [hrem0, zero_add]
      have hq2_ne : q₂ ≠ 0 := fun h ↦ hq0 (by simp [hfac, h])
      have hdeg2 : q.natDegree = 2 + q₂.natDegree := by
        rw [hfac, Polynomial.natDegree_mul hp2_monic.ne_zero hq2_ne, hp2_deg]
      have hq2_nn : ∀ t : ℝ, 0 ≤ q₂.eval t := fun t ↦ by
        have hp2_pos : 0 < p2.eval t := by
          simp only [p2, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          nlinarith [sq_pos_of_ne_zero hzim, sq_nonneg (t - z.re)]
        have hval := hq_nn t
        rw [hfac, Polynomial.eval_mul] at hval
        exact nonneg_of_mul_nonneg_right hval hp2_pos
      obtain ⟨a, b, ha, hb, hab⟩ := ih (d - 2) (by omega) q₂ (by omega) hq2_nn
      refine ⟨(Polynomial.X - Polynomial.C z.re) * a - Polynomial.C z.im * b,
        (Polynomial.X - Polynomial.C z.re) * b + Polynomial.C z.im * a, ?_, ?_, ?_⟩
      · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C z.re) (q := a)
        rw [Polynomial.natDegree_X_sub_C] at h1
        have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C z.im) (q := b)
        rw [Polynomial.natDegree_C] at h2
        have h3 := Polynomial.natDegree_sub_le ((Polynomial.X - Polynomial.C z.re) * a)
          (Polynomial.C z.im * b)
        omega
      · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C z.re) (q := b)
        rw [Polynomial.natDegree_X_sub_C] at h1
        have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C z.im) (q := a)
        rw [Polynomial.natDegree_C] at h2
        have h3 := Polynomial.natDegree_add_le ((Polynomial.X - Polynomial.C z.re) * b)
          (Polynomial.C z.im * a)
        omega
      · rw [hfac, hab]; simp only [p2, map_pow]; ring

/-- **Markov–Lukács representation on `[0, 1]`**: every univariate real polynomial `h : ℝ[X]` of
degree at most `d` that is nonnegative on `[0, 1]` admits a weighted sum-of-squares decomposition
with sharp degree bounds, using `X * (1 - X)` for even `d` and `X`, `1 - X` for odd `d`. -/
theorem real_poly_nonneg_Icc_sos {d : ℕ} (h : ℝ[X]) (hd : h.natDegree ≤ d)
    (hnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ h.eval s) :
    ∃ (p₁ p₂ q₁ q₂ : ℝ[X]),
      (2 * p₁.natDegree ≤ d ∧ 2 * p₂.natDegree ≤ d ∧
       (q₁ = 0 ∨ 2 * q₁.natDegree + 2 ≤ d) ∧ (q₂ = 0 ∨ 2 * q₂.natDegree + 2 ≤ d) ∧
       h = p₁ ^ 2 + p₂ ^ 2 + Polynomial.X * (1 - Polynomial.X) * (q₁ ^ 2 + q₂ ^ 2)) ∨
      (2 * p₁.natDegree + 1 ≤ d ∧ 2 * p₂.natDegree + 1 ≤ d ∧
       2 * q₁.natDegree + 1 ≤ d ∧ 2 * q₂.natDegree + 1 ≤ d ∧
       h = Polynomial.X * (p₁ ^ 2 + p₂ ^ 2) + (1 - Polynomial.X) * (q₁ ^ 2 + q₂ ^ 2)) := by
  let H : ℝ[X] := ∑ k ∈ Finset.range (d + 1),
    Polynomial.C (h.coeff k) * (1 + Polynomial.X ^ 2) ^ (d - k)
  have hH_deg : H.natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sum_le _ _).trans
      ((Finset.fold_max_le (2 * d)).2 ⟨by omega, fun k hk ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    have hk' : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 : ((1 + Polynomial.X ^ 2 : ℝ[X]) ^ (d - k)).natDegree ≤ 2 * (d - k) := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have h2 : (1 + Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left (d - k) h2).trans (by omega)
    exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
  have hH_nn : ∀ y : ℝ, 0 ≤ H.eval y := fun y ↦ by
    have hpos : 0 < 1 + y ^ 2 := by positivity
    have hmem : (1 + y ^ 2)⁻¹ ∈ Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.2 hpos.le, inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])⟩
    have heq : H.eval y = (1 + y ^ 2) ^ d * h.eval (1 + y ^ 2)⁻¹ := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
      simp only [H, eval_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [inv_pow]
      have hpow : (1 + y ^ 2) ^ d = (1 + y ^ 2) ^ (d - k) * (1 + y ^ 2) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk']
      rw [hpow]
      field_simp [pow_ne_zero k hpos.ne']
    rw [heq]
    exact mul_nonneg (pow_nonneg hpos.le d) (hnn _ hmem)
  obtain ⟨U, V, hU_deg, hV_deg, hUV⟩ := real_poly_nonneg_eq_sq_add_sq (2 * d) H hH_deg hH_nn
  let evenPart : ℝ[X] → ℝ[X] := fun P ↦
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (P.coeff (2 * j)) * Polynomial.X ^ j
  let oddPart : ℝ[X] → ℝ[X] := fun P ↦
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (P.coeff (2 * j + 1)) * Polynomial.X ^ j
  have hsplit : ∀ P : ℝ[X], P.natDegree ≤ d →
      ∀ y : ℝ, P.eval y = (evenPart P).eval (y ^ 2) + y * (oddPart P).eval (y ^ 2) := by
    intro P hP y
    rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < 2 * (d + 1))]
    simp only [evenPart, oddPart, eval_sum_poly, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    have hpair : ∀ m : ℕ, ∑ k ∈ Finset.range (2 * m), P.coeff k * y ^ k =
        ∑ j ∈ Finset.range m, (P.coeff (2 * j) * (y ^ 2) ^ j + y * (P.coeff (2 * j +
          1) * (y ^ 2) ^ j)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ]
        rw [show (y ^ 2) ^ m = y ^ (2 * m) by rw [← pow_mul], pow_succ]
        ring
    exact hpair (d + 1)
  have hH_even : ∀ y : ℝ, H.eval y =
      ((evenPart U).eval (y ^ 2)) ^ 2 + ((evenPart V).eval (y ^ 2)) ^ 2 +
      y ^ 2 * (((oddPart U).eval (y ^ 2)) ^ 2 + ((oddPart V).eval (y ^ 2)) ^ 2) := fun y ↦ by
    have hpos := congrArg (Polynomial.eval y) hUV
    have hneg := congrArg (Polynomial.eval (-y)) hUV
    have hH_sym : H.eval (-y) = H.eval y := by
      simp [H, eval_sum_poly, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    rw [hH_sym] at hneg
    simp only [Polynomial.eval_add, Polynomial.eval_pow] at hpos hneg
    rw [hsplit U (by omega) y, hsplit V (by omega) y] at hpos
    rw [hsplit U (by omega) (-y), hsplit V (by omega) (-y), neg_sq] at hneg
    linarith
  let homog : ℕ → ℝ[X] → ℝ[X] := fun m P ↦
    ∑ j ∈ Finset.range (m + 1),
      Polynomial.C (P.coeff j) * (1 - Polynomial.X) ^ j * Polynomial.X ^ (m - j)
  have hhomog_deg : ∀ m P, (homog m P).natDegree ≤ m := fun m P ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans
      ((Finset.fold_max_le m).2 ⟨Nat.zero_le m, fun j hj ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 : ((1 - Polynomial.X : ℝ[X]) ^ j).natDegree ≤ j := by
      have h10 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact (Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left j h10).trans (by omega))
    have h2 : (Polynomial.X ^ (m - j) : ℝ[X]).natDegree ≤ m - j := by simp
    have h3 : (Polynomial.C (P.coeff j) * (1 - Polynomial.X) ^ j).natDegree ≤ j :=
      (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C]; omega)
    exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hhomog_eval : ∀ (m : ℕ) (P : ℝ[X]), P.natDegree ≤ m → ∀ s : ℝ, s ≠ 0 →
      (homog m P).eval s = s ^ m * P.eval ((1 - s) / s) := by
    intro m P hP s hs
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
    simp only [homog, eval_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [div_pow]
    have hpow : s ^ m = s ^ (m - j) * s ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
    rw [hpow]; field_simp [pow_ne_zero j hs]
  have heven_deg : ∀ P : ℝ[X], P.natDegree ≤ d → (evenPart P).natDegree ≤ d / 2 := fun P hP ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans
      ((Finset.fold_max_le (d / 2)).2 ⟨Nat.zero_le _, fun j _ ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    by_cases hj : 2 * j ≤ d
    · exact (Polynomial.natDegree_mul_le).trans <| by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 2 * j)]; simp
  have hodd_deg : ∀ P : ℝ[X], P.natDegree ≤ d → (oddPart P).natDegree ≤ (d - 1) / 2 := fun P hP ↦ by
    refine (Polynomial.natDegree_sum_le _ _).trans
      ((Finset.fold_max_le ((d - 1) / 2)).2 ⟨Nat.zero_le _, fun j _ ↦ ?_⟩)
    dsimp only [Function.comp_apply]
    by_cases hj : 2 * j + 1 ≤ d
    · exact (Polynomial.natDegree_mul_le).trans <| by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 2 * j + 1)]; simp
  have hpoly_eq_of_Ioo : ∀ A B : ℝ[X], (∀ s ∈ Ioo (0 : ℝ) 1, A.eval s = B.eval s) → A = B := by
    intro A B hAB
    by_contra hne
    have hsub : A - B ≠ 0 := sub_ne_zero.2 hne
    have hinf : (Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    have hroots : ∀ s ∈ Ioo (0 : ℝ) 1, s ∈ (A - B).roots.toFinset := fun s hs ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub,
        hAB s hs, sub_self]
    exact hinf ((A - B).roots.toFinset.finite_toSet.subset hroots)
  rcases Nat.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine ⟨homog 0 (evenPart U), homog 0 (evenPart V), 0, 0, Or.inl
        ⟨by have := hhomog_deg 0 (evenPart U); omega,
         by have := hhomog_deg 0 (evenPart V); omega, Or.inl rfl, Or.inl rfl, ?_⟩⟩
      refine hpoly_eq_of_Ioo _ _ fun s hs ↦ ?_
      have hH0 := hH_even (Real.sqrt ((1 - s) / s))
      have hodd0 : ∀ P : ℝ[X], P.natDegree ≤ 0 → oddPart P = 0 := fun P hP ↦ by
        simp only [oddPart, zero_add, Finset.sum_range_one, mul_zero, pow_zero, mul_one,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 1), map_zero]
      simp only [H, hodd0 U (by omega), hodd0 V (by omega), Polynomial.eval_zero,
        zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero, zero_add, Finset.sum_range_one,
        Nat.sub_zero, pow_zero, mul_one, Polynomial.eval_C] at hH0
      have hev0 : ∀ P : ℝ[X], P.natDegree ≤ 0 →
          (homog 0 (evenPart P)).eval s = (evenPart P).eval ((1 - s) / s) :=
        fun P hP ↦ by simpa using hhomog_eval 0 (evenPart P) (heven_deg P hP) s hs.1.ne'
      have hsq : Real.sqrt ((1 - s) / s) ^ 2 = (1 - s) / s :=
        Real.sq_sqrt (div_nonneg (by linarith [hs.2]) hs.1.le)
      rw [hsq] at hH0
      have hc0 : h.eval s = h.coeff 0 := by
        rw [Polynomial.eval_eq_sum_range' (by omega : h.natDegree < 1), Finset.sum_range_one,
          pow_zero, mul_one]
      simp only [Polynomial.eval_add, Polynomial.eval_pow,
        zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero,
        hev0 U (by omega), hev0 V (by omega), hc0]
      exact hH0
    · refine ⟨homog r (evenPart U), homog r (evenPart V), homog (r - 1) (oddPart U),
        homog (r - 1) (oddPart V), Or.inl ⟨by have := hhomog_deg r (evenPart U); omega,
        by have := hhomog_deg r (evenPart V); omega,
        Or.inr (by have := hhomog_deg (r - 1) (oddPart U); omega),
        Or.inr (by have := hhomog_deg (r - 1) (oddPart V); omega), ?_⟩⟩
      refine hpoly_eq_of_Ioo _ _ fun s hs ↦ ?_
      set y := Real.sqrt ((1 - s) / s)
      have hy2 : y ^ 2 = (1 - s) / s := Real.sq_sqrt (div_nonneg (by linarith [hs.2]) hs.1.le)
      have h1y2 : 1 + y ^ 2 = s⁻¹ := by rw [hy2]; field_simp [hs.1.ne']; ring
      have hH_val : H.eval y = s⁻¹ ^ (r + r) * h.eval s := by
        have h1 : H.eval y = (1 + y ^ 2) ^ (r + r) * h.eval (1 + y ^ 2)⁻¹ := by
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
          simp only [H, eval_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k ≤ r + r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have hpos : 0 < 1 + y ^ 2 := by positivity
          rw [inv_pow, show (1 + y ^ 2) ^ (r + r) = (1 + y ^ 2) ^ (r + r - k) * (1 + y ^ 2) ^ k by
            rw [← pow_add, Nat.sub_add_cancel hk']]
          field_simp [pow_ne_zero k hpos.ne']
        rw [h1, h1y2, inv_inv]
      have hE := hH_even y
      rw [hH_val, hy2] at hE
      have heU := hhomog_eval r (evenPart U) (by have := heven_deg U (by omega); omega) s hs.1.ne'
      have heV := hhomog_eval r (evenPart V) (by have := heven_deg V (by omega); omega) s hs.1.ne'
      have hoU := hhomog_eval (r - 1) (oddPart U)
        (by have := hodd_deg U (by omega); omega) s hs.1.ne'
      have hoV := hhomog_eval (r - 1) (oddPart V)
        (by have := hodd_deg V (by omega); omega) s hs.1.ne'
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, heU, heV, hoU, hoV]
      have hs_pow : s ^ (r + r) * (s⁻¹ ^ (r + r) * h.eval s) = h.eval s := by
        rw [inv_pow]; field_simp [pow_ne_zero (r + r) hs.1.ne']
      rw [← hs_pow, hE]
      have hp1 : (s ^ r) ^ 2 = s ^ (r + r) := by rw [← pow_mul, mul_two]
      have hp2 : s * (1 - s) * (s ^ (r - 1)) ^ 2 = s ^ (r + r) * ((1 - s) / s) := by
        rw [← pow_mul, show r + r = (r - 1) * 2 + 2 by omega, pow_add, sq]
        field_simp [hs.1.ne']
      calc s ^ (r + r) * (((evenPart U).eval ((1 - s) / s)) ^ 2 +
          ((evenPart V).eval ((1 - s) / s)) ^ 2 +
            (1 - s) / s * (((oddPart U).eval ((1 - s) / s)) ^ 2 +
              ((oddPart V).eval ((1 - s) / s)) ^ 2))
          = (s ^ r) ^ 2 * (((evenPart U).eval ((1 - s) / s)) ^ 2 +
            ((evenPart V).eval ((1 - s) / s)) ^ 2) +
            (s ^ (r + r) * ((1 - s) / s)) * (((oddPart U).eval ((1 - s) / s)) ^ 2 +
              ((oddPart V).eval ((1 - s) / s)) ^ 2) := by
              rw [hp1]; ring
        _ = _ := by rw [← hp2]; ring
  · refine ⟨homog r (evenPart U), homog r (evenPart V), homog r (oddPart U), homog r (oddPart V),
      Or.inr ⟨by have := hhomog_deg r (evenPart U); omega,
      by have := hhomog_deg r (evenPart V); omega,
      by have := hhomog_deg r (oddPart U); omega,
      by have := hhomog_deg r (oddPart V); omega, ?_⟩⟩
    refine hpoly_eq_of_Ioo _ _ fun s hs ↦ ?_
    set y := Real.sqrt ((1 - s) / s)
    have hy2 : y ^ 2 = (1 - s) / s := Real.sq_sqrt (div_nonneg (by linarith [hs.2]) hs.1.le)
    have h1y2 : 1 + y ^ 2 = s⁻¹ := by rw [hy2]; field_simp [hs.1.ne']; ring
    have hH_val : H.eval y = s⁻¹ ^ (2 * r + 1) * h.eval s := by
      have h1 : H.eval y = (1 + y ^ 2) ^ (2 * r + 1) * h.eval (1 + y ^ 2)⁻¹ := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
        simp only [H, eval_sum_poly, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k ≤ 2 * r + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hpos : 0 < 1 + y ^ 2 := by positivity
        rw [inv_pow, show (1 + y ^ 2) ^ (2 * r + 1) =
          (1 + y ^ 2) ^ (2 * r + 1 - k) * (1 + y ^ 2) ^ k by
          rw [← pow_add, Nat.sub_add_cancel hk']]
        field_simp [pow_ne_zero k hpos.ne']
      rw [h1, h1y2, inv_inv]
    have hE := hH_even y
    rw [hH_val, hy2] at hE
    have heU := hhomog_eval r (evenPart U) (by have := heven_deg U (by omega); omega) s hs.1.ne'
    have heV := hhomog_eval r (evenPart V) (by have := heven_deg V (by omega); omega) s hs.1.ne'
    have hoU := hhomog_eval r (oddPart U) (by have := hodd_deg U (by omega); omega) s hs.1.ne'
    have hoV := hhomog_eval r (oddPart V) (by have := hodd_deg V (by omega); omega) s hs.1.ne'
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, heU, heV, hoU, hoV]
    have hs_pow : s ^ (2 * r + 1) * (s⁻¹ ^ (2 * r + 1) * h.eval s) = h.eval s := by
      rw [inv_pow]; field_simp [pow_ne_zero (2 * r + 1) hs.1.ne']
    rw [← hs_pow, hE]
    have hp1 : s * (s ^ r) ^ 2 = s ^ (2 * r + 1) := by rw [← pow_mul, mul_comm r 2, pow_succ]; ring
    have hp2 : (1 - s) * (s ^ r) ^ 2 = s ^ (2 * r + 1) * ((1 - s) / s) := by
      rw [← pow_mul, mul_comm r 2, pow_succ]; field_simp [hs.1.ne']
    calc s ^ (2 * r + 1) * (((evenPart U).eval ((1 - s) / s)) ^ 2 +
        ((evenPart V).eval ((1 - s) / s)) ^ 2 +
          (1 - s) / s * (((oddPart U).eval ((1 - s) / s)) ^ 2 +
            ((oddPart V).eval ((1 - s) / s)) ^ 2))
        = (s * (s ^ r) ^ 2) * (((evenPart U).eval ((1 - s) / s)) ^ 2 +
          ((evenPart V).eval ((1 - s) / s)) ^ 2) +
          ((1 - s) * (s ^ r) ^ 2) * (((oddPart U).eval ((1 - s) / s)) ^ 2 +
            ((oddPart V).eval ((1 - s) / s)) ^ 2) := by
            rw [hp1, hp2]; ring
      _ = _ := by ring

end CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares
