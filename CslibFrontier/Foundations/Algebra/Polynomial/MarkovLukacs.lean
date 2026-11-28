module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Markov–Lukács sum-of-squares representation on `[0, 1]`

This module proves the univariate real sum-of-squares characterizations unconditionally under
standard Lean axioms:

* `nonneg_real_iff_sum_two_sq`: a real polynomial `H : Polynomial ℝ` of degree at most `2 * m` is
  nonnegative on `ℝ` if and only if `H = A ^ 2 + B ^ 2` for real polynomials `A, B` of degree at
  most `m`.
* `nonneg_Icc_zero_one_iff_markovLukacs`: a real polynomial `g : Polynomial ℝ` of degree at most
  `2 * m` is nonnegative on `[0, 1]` if and only if
  `g = (U₀ ^ 2 + V₀ ^ 2) + X * (1 - X) * (U₁ ^ 2 + V₁ ^ 2)` for real polynomials `U₀, V₀` of
  degree at most `m` and `U₁, V₁` of degree at most `m - 1` (with `U₁ = V₁ = 0` when `m = 0`).
-/

public section

namespace CslibFrontier.Foundations.Algebra.Polynomial

open _root_.Polynomial
open scoped BigOperators

/-! ### Degree bounds for sums of two squares -/

/-- No cancellation occurs at the top degree of `A ^ 2 + B ^ 2` over `ℝ`: both `2 * A.natDegree`
and `2 * B.natDegree` are bounded by `(A ^ 2 + B ^ 2).natDegree`. -/
theorem two_mul_natDegree_le_sq_add_sq (A B : Polynomial ℝ) :
    2 * A.natDegree ≤ (A ^ 2 + B ^ 2).natDegree ∧
      2 * B.natDegree ≤ (A ^ 2 + B ^ 2).natDegree := by
  have h1 : ∀ P Q : Polynomial ℝ, 2 * P.natDegree ≤ (P ^ 2 + Q ^ 2).natDegree := by
    intro P Q
    by_cases hP : P = 0
    · simp [hP]
    set m := max P.natDegree Q.natDegree
    have hPm : P.natDegree ≤ m := le_max_left _ _
    have hQm : Q.natDegree ≤ m := le_max_right _ _
    have hcoeffP : (P ^ 2).coeff (2 * m) = P.coeff m ^ 2 := by
      rw [sq, coeff_mul]
      rw [Finset.sum_eq_single (m, m)]
      · ring
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hlt : m < a ∨ m < b := by
          by_contra h
          push Not at h
          apply hne
          ext <;> omega
        rcases hlt with ha | hb
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPm ha), zero_mul]
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPm hb), mul_zero]
      · intro h
        exact (h (Finset.mem_antidiagonal.2 (two_mul m).symm)).elim
    have hcoeffQ : (Q ^ 2).coeff (2 * m) = Q.coeff m ^ 2 := by
      rw [sq, coeff_mul]
      rw [Finset.sum_eq_single (m, m)]
      · ring
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hlt : m < a ∨ m < b := by
          by_contra h
          push Not at h
          apply hne
          ext <;> omega
        rcases hlt with ha | hb
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQm ha), zero_mul]
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQm hb), mul_zero]
      · intro h
        exact (h (Finset.mem_antidiagonal.2 (two_mul m).symm)).elim
    have hpos : 0 < (P ^ 2 + Q ^ 2).coeff (2 * m) := by
      rw [coeff_add, hcoeffP, hcoeffQ]
      rcases le_total P.natDegree Q.natDegree with hle | hle
      · by_cases hQ : Q = 0
        · have hmP : m = P.natDegree := by simp [m, hQ]
          have hPc : P.coeff m ≠ 0 := by rw [hmP]; exact leadingCoeff_ne_zero.2 hP
          have hPsq : 0 < P.coeff m ^ 2 := sq_pos_of_ne_zero hPc
          nlinarith [sq_nonneg (Q.coeff m)]
        · have hmQ : m = Q.natDegree := max_eq_right hle
          have hQc : Q.coeff m ≠ 0 := by rw [hmQ]; exact leadingCoeff_ne_zero.2 hQ
          have hQsq : 0 < Q.coeff m ^ 2 := sq_pos_of_ne_zero hQc
          nlinarith [sq_nonneg (P.coeff m)]
      · have hmP : m = P.natDegree := max_eq_left hle
        have hPc : P.coeff m ≠ 0 := by rw [hmP]; exact leadingCoeff_ne_zero.2 hP
        have hPsq : 0 < P.coeff m ^ 2 := sq_pos_of_ne_zero hPc
        nlinarith [sq_nonneg (Q.coeff m)]
    have hdeg_ge : 2 * m ≤ (P ^ 2 + Q ^ 2).natDegree := le_natDegree_of_ne_zero hpos.ne'
    omega
  exact ⟨h1 A B, by rw [add_comm]; exact h1 B A⟩

/-! ### Univariate sum-of-two-squares theorem on `ℝ` -/

/-- A real polynomial nonnegative everywhere on `ℝ` is a sum of two polynomial squares. -/
theorem exists_sq_add_sq_of_nonneg {H : Polynomial ℝ} (hH : ∀ t : ℝ, 0 ≤ H.eval t) :
    ∃ A B : Polynomial ℝ, H = A ^ 2 + B ^ 2 := by
  induction hd : H.natDegree using Nat.strongRecOn generalizing H with
  | ind n ih =>
    by_cases hH0 : H = 0
    · exact ⟨0, 0, by simp [hH0]⟩
    by_cases hn0 : n = 0
    · have hdeg0 : H.natDegree = 0 := hd.trans hn0
      have hHconst : H = C (H.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : 0 ≤ H.coeff 0 := by
        have h0 := hH 0
        rw [hHconst, eval_C] at h0
        exact h0
      refine ⟨C (Real.sqrt (H.coeff 0)), 0, ?_⟩
      conv_lhs => rw [hHconst]
      rw [sq, ← map_mul, Real.mul_self_sqrt hc0, zero_pow (by norm_num), add_zero]
    let HC : Polynomial ℂ := H.map (algebraMap ℝ ℂ)
    have hdegC : HC.natDegree = H.natDegree :=
      natDegree_map_eq_of_injective Complex.ofReal_injective _
    have hHC_ne : HC ≠ 0 := fun h => hH0 <|
      map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa [HC] using h)
    have hdeg_pos : 0 < HC.degree := by
      have hpos : 0 < HC.natDegree := by omega
      rw [degree_eq_natDegree hHC_ne]
      exact WithBot.coe_pos.2 hpos
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
    have hz_eval : HC.eval z = 0 := hz
    by_cases him : z.im = 0
    · set r : ℝ := z.re
      have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [him])
      have hHr : H.eval r = 0 := by
        apply Complex.ofReal_injective
        have h1 : (H.map (algebraMap ℝ ℂ)).eval (r : ℂ) = ((H.eval r : ℝ) : ℂ) :=
          eval_map_apply (algebraMap ℝ ℂ) r
        rw [← h1, ← hz_eq]
        exact hz_eval
      obtain ⟨H₁, hH₁⟩ := dvd_iff_isRoot.2 hHr
      have hH₁r : H₁.eval r = 0 := by
        by_contra hne
        have hcont : ContinuousAt (fun t => H₁.eval t) r := H₁.continuous.continuousAt
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hev := hcont.eventually (Iio_mem_nhds hneg)
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
          have hmem : r + δ / 2 ∈ Metric.ball r δ := by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
            linarith
          have h1 : H₁.eval (r + δ / 2) < 0 := hball hmem
          have h2 : H.eval (r + δ / 2) < 0 := by
            rw [hH₁, eval_mul, eval_sub, eval_X, eval_C]
            nlinarith
          linarith [hH (r + δ / 2)]
        · have hev := hcont.eventually (Ioi_mem_nhds hpos)
          obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
          have hmem : r - δ / 2 ∈ Metric.ball r δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
              abs_of_pos (by linarith)]
            linarith
          have h1 : 0 < H₁.eval (r - δ / 2) := hball hmem
          have h2 : H.eval (r - δ / 2) < 0 := by
            rw [hH₁, eval_mul, eval_sub, eval_X, eval_C]
            nlinarith
          linarith [hH (r - δ / 2)]
      obtain ⟨H₂, hH₂⟩ := dvd_iff_isRoot.2 hH₁r
      have hH_fact : H = (X - C r) ^ 2 * H₂ := by
        rw [hH₁, hH₂]; ring
      have hH₂_ne : H₂ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hH_fact; exact hH0 hH_fact
      have hsq_ne : (X - C r) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero r)
      have hdeg2 : H₂.natDegree < n := by
        have h1 : H.natDegree = ((X - C r) ^ 2).natDegree + H₂.natDegree := by
          rw [hH_fact, natDegree_mul hsq_ne hH₂_ne]
        have h2 : ((X - C r) ^ 2).natDegree = 2 := by
          rw [natDegree_pow, natDegree_X_sub_C]
        omega
      have hH₂_nn : ∀ t : ℝ, 0 ≤ H₂.eval t := by
        intro t
        by_cases htr : t = r
        · subst htr
          by_contra hlt
          push Not at hlt
          have hcont : ContinuousAt (fun x => H₂.eval x) r := H₂.continuous.continuousAt
          obtain ⟨δ, hδ, hball⟩ :=
            Metric.eventually_nhds_iff.1 (hcont.eventually (Iio_mem_nhds hlt))
          have hmem : r + δ / 2 ∈ Metric.ball r δ := by
            rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
            linarith
          have h1 : H₂.eval (r + δ / 2) < 0 := hball hmem
          have h2 : H.eval (r + δ / 2) < 0 := by
            rw [hH_fact, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
            have hsqpos : 0 < (r + δ / 2 - r) ^ 2 := by rw [add_sub_cancel_left]; positivity
            nlinarith
          linarith [hH (r + δ / 2)]
        · have hsqpos : 0 < (t - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 htr)
          have hval : H.eval t = (t - r) ^ 2 * H₂.eval t := by
            rw [hH_fact, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
          have := hH t
          nlinarith
      obtain ⟨A₂, B₂, hAB⟩ := ih H₂.natDegree hdeg2 hH₂_nn rfl
      refine ⟨(X - C r) * A₂, (X - C r) * B₂, ?_⟩
      rw [hH_fact, hAB]; ring
    · set a : ℝ := z.re
      set b : ℝ := z.im
      let q : Polynomial ℝ := (X - C a) ^ 2 + C (b ^ 2)
      have hq_monic : q.Monic := by
        have hlead : ((X - C a) ^ 2 : Polynomial ℝ).Monic := (monic_X_sub_C a).pow 2
        have hdeg_lt : (C (b ^ 2) : Polynomial ℝ).degree <
            ((X - C a) ^ 2 : Polynomial ℝ).degree := by
          have hd1 : ((X - C a) ^ 2 : Polynomial ℝ).degree = 2 := by
            rw [degree_pow, degree_X_sub_C]; norm_num
          rw [hd1]
          exact lt_of_le_of_lt degree_C_le (by norm_num)
        exact hlead.add_of_left hdeg_lt
      have hq_deg : q.natDegree = 2 := by
        have hlead : ((X - C a) ^ 2 : Polynomial ℝ).natDegree = 2 := by
          rw [natDegree_pow, natDegree_X_sub_C]
        have hlt : (C (b ^ 2) : Polynomial ℝ).natDegree <
            ((X - C a) ^ 2 : Polynomial ℝ).natDegree := by
          rw [natDegree_C, hlead]; omega
        rw [natDegree_add_eq_left_of_natDegree_lt hlt, hlead]
      have hqC : q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (starRingEnd ℂ z)) := by
        have hz_sum : z + starRingEnd ℂ z = (2 * a : ℂ) := by
          apply Complex.ext <;> simp [a]; ring
        have hz_mul : z * starRingEnd ℂ z = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [a, b, sq]
          ring
        have hmap : q.map (algebraMap ℝ ℂ) =
            X ^ 2 - C ((2 * a : ℝ) : ℂ) * X + C ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
          have hq_exp : q = X ^ 2 - C (2 * a) * X + C (a ^ 2 + b ^ 2) := by
            dsimp only [q]
            simp only [sub_sq, map_mul, map_add, map_pow, map_ofNat]
            ring
          rw [hq_exp]
          simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_C, Polynomial.map_X]
        rw [hmap]
        have hmul : (X - C z) * (X - C (starRingEnd ℂ z)) =
            X ^ 2 - C (z + starRingEnd ℂ z) * X + C (z * starRingEnd ℂ z) := by
          rw [map_add, map_mul]; ring
        rw [hmul, hz_sum, hz_mul]
        push_cast
        rfl
      have hz_bar : HC.eval (starRingEnd ℂ z) = 0 := by
        have hconj : HC.eval (starRingEnd ℂ z) = starRingEnd ℂ (HC.eval z) := by
          simp only [HC, eval_map, eval₂_eq_sum_range, map_sum, map_mul, map_pow]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp
        rw [hconj, hz_eval, map_zero]
      have hne_conj : z ≠ starRingEnd ℂ z := by
        intro heq
        have := congrArg Complex.im heq
        simp only [Complex.conj_im] at this
        exact him (by linarith)
      have hdvdC : q.map (algebraMap ℝ ℂ) ∣ HC := by
        rw [hqC]
        obtain ⟨P₁, hP₁⟩ := dvd_iff_isRoot.2 hz_eval
        have hP₁_bar : P₁.eval (starRingEnd ℂ z) = 0 := by
          have h0 : HC.eval (starRingEnd ℂ z) =
              (starRingEnd ℂ z - z) * P₁.eval (starRingEnd ℂ z) := by
            rw [hP₁, eval_mul, eval_sub, eval_X, eval_C]
          rw [hz_bar] at h0
          exact (mul_eq_zero.1 h0.symm).resolve_left (sub_ne_zero.2 hne_conj.symm)
        obtain ⟨P₂, hP₂⟩ := dvd_iff_isRoot.2 hP₁_bar
        exact ⟨P₂, by rw [hP₁, hP₂]; ring⟩
      set H₂ := H /ₘ q
      set R := H %ₘ q
      have hdiv : H = R + q * H₂ := (modByMonic_add_div H q).symm
      have hR0 : R = 0 := by
        have hRC_dvd : q.map (algebraMap ℝ ℂ) ∣ R.map (algebraMap ℝ ℂ) := by
          have hmap_div : HC =
              R.map (algebraMap ℝ ℂ) + q.map (algebraMap ℝ ℂ) * H₂.map (algebraMap ℝ ℂ) := by
            simpa [HC, Polynomial.map_add,
              Polynomial.map_mul] using congrArg (Polynomial.map (algebraMap ℝ ℂ)) hdiv
          obtain ⟨K, hK⟩ := hdvdC
          refine ⟨K - H₂.map (algebraMap ℝ ℂ), ?_⟩
          rw [mul_sub, ← hK, hmap_div]; ring
        by_contra hRne
        have hRdeg : R.degree < q.degree := degree_modByMonic_lt H hq_monic
        have hRC_ne : R.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 =>
          hRne (map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0))
        have hle := degree_le_of_dvd hRC_dvd hRC_ne
        have hdR : (R.map (algebraMap ℝ ℂ)).degree = R.degree :=
          degree_map_eq_of_injective Complex.ofReal_injective R
        have hdq : (q.map (algebraMap ℝ ℂ)).degree = q.degree :=
          degree_map_eq_of_injective Complex.ofReal_injective q
        rw [hdR, hdq] at hle
        exact not_lt_of_ge hle hRdeg
      have hH_fact : H = q * H₂ := by simpa [hR0] using hdiv
      have hH₂_ne : H₂ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hH_fact; exact hH0 hH_fact
      have hdeg2 : H₂.natDegree < n := by
        have h1 : H.natDegree = q.natDegree + H₂.natDegree := by
          rw [hH_fact, natDegree_mul hq_monic.ne_zero hH₂_ne]
        omega
      have hH₂_nn : ∀ t : ℝ, 0 ≤ H₂.eval t := by
        intro t
        have hqpos : 0 < q.eval t := by
          simp only [q, eval_add, eval_pow, eval_sub, eval_X, eval_C]
          have hbpos : 0 < b ^ 2 := sq_pos_of_ne_zero him
          nlinarith [sq_nonneg (t - a)]
        have hval : H.eval t = q.eval t * H₂.eval t := by rw [hH_fact, eval_mul]
        have := hH t
        nlinarith
      obtain ⟨A₂, B₂, hAB⟩ := ih H₂.natDegree hdeg2 hH₂_nn rfl
      refine ⟨(X - C a) * A₂ - C b * B₂, (X - C a) * B₂ + C b * A₂, ?_⟩
      rw [hH_fact, hAB]
      dsimp only [q]
      rw [C_pow]
      ring

/-- Every real polynomial `H` of degree `≤ 2 * m` nonnegative on `ℝ` is a sum of two squares of
polynomials of degree `≤ m`. -/
theorem nonneg_real_iff_sum_two_sq {m : ℕ} {H : Polynomial ℝ} (hdeg : H.natDegree ≤ 2 * m) :
    (∀ t : ℝ, 0 ≤ H.eval t) ↔
      ∃ A B : Polynomial ℝ, A.natDegree ≤ m ∧ B.natDegree ≤ m ∧ H = A ^ 2 + B ^ 2 := by
  constructor
  · intro hH
    obtain ⟨A, B, rfl⟩ := exists_sq_add_sq_of_nonneg hH
    have ⟨hA, hB⟩ := two_mul_natDegree_le_sq_add_sq A B
    exact ⟨A, B, by omega, by omega, rfl⟩
  · rintro ⟨A, B, -, -, rfl⟩ t
    simp only [eval_add, eval_pow]
    positivity

/-! ### Even/odd decomposition and Möbius homogenization for `[0, 1]` -/

/-- Even part of a polynomial `A(t)`: `(evenPart A)(t²) = (A(t) + A(-t)) / 2`. -/
noncomputable def evenPart (A : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (A.natDegree / 2 + 1), C (A.coeff (2 * j)) * X ^ j

/-- Odd part of a polynomial `A(t)`: `t * (oddPart A)(t²) = (A(t) - A(-t)) / 2`. -/
noncomputable def oddPart (A : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range ((A.natDegree + 1) / 2), C (A.coeff (2 * j + 1)) * X ^ j

/-- Degree bound for the even part of a polynomial. -/
theorem natDegree_evenPart_le (A : Polynomial ℝ) : (evenPart A).natDegree ≤ A.natDegree / 2 := by
  unfold evenPart
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hj' : j ≤ A.natDegree / 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact (natDegree_C_mul_X_pow_le _ _).trans hj'

/-- Degree bound for the odd part of a polynomial. -/
theorem natDegree_oddPart_le (A : Polynomial ℝ) :
    (oddPart A).natDegree ≤ (A.natDegree - 1) / 2 := by
  unfold oddPart
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hj' : j < (A.natDegree + 1) / 2 := Finset.mem_range.1 hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Evaluation identity `A(t) = (evenPart A)(t²) + t * (oddPart A)(t²)`. -/
theorem eval_eq_evenPart_add_mul_oddPart (A : Polynomial ℝ) (t : ℝ) :
    A.eval t = (evenPart A).eval (t ^ 2) + t * (oddPart A).eval (t ^ 2) := by
  rw [eval_eq_sum_range]
  unfold evenPart oddPart
  rw [← coe_evalRingHom, map_sum, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  have hpow_even : ∀ j : ℕ, A.coeff (2 * j) * (t ^ 2) ^ j = A.coeff (2 * j) * t ^ (2 * j) :=
    fun j => by rw [← pow_mul]
  have hpow_odd : ∀ j : ℕ, t * (A.coeff (2 * j + 1) * (t ^ 2) ^ j) =
      A.coeff (2 * j + 1) * t ^ (2 * j + 1) := fun j => by
    rw [← pow_mul, pow_succ]; ring
  simp_rw [hpow_even, hpow_odd]
  have hsplit : ∀ N : ℕ, ∑ i ∈ Finset.range N, A.coeff i * t ^ i =
      (∑ j ∈ Finset.range ((N + 1) / 2), A.coeff (2 * j) * t ^ (2 * j)) +
      (∑ j ∈ Finset.range (N / 2), A.coeff (2 * j + 1) * t ^ (2 * j + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : (m + m + 1 + 1) / 2 = m + 1 := by omega
        have h2 : (m + m + 1) / 2 = m := by omega
        have h3 : (m + m) / 2 = m := by omega
        rw [h1, h2, h3, Finset.sum_range_succ, show 2 * m = m + m by omega]
        ring
      · have h1 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
        have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        have h3 : (2 * m + 1) / 2 = m := by omega
        rw [h1, h2, h3]
        rw [Finset.sum_range_succ (fun j => A.coeff (2 * j + 1) * t ^ (2 * j + 1)) m]
        ring
  have h := hsplit (A.natDegree + 1)
  have heq1 : (A.natDegree + 1 + 1) / 2 = A.natDegree / 2 + 1 := by omega
  rw [heq1] at h
  exact h

/-- Homogenized reversal at degree `d`: `(mobiusPoly d g)(s) = (1 + s)^d * g(s / (1 + s))`. -/
noncomputable def mobiusPoly (d : ℕ) (g : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1), C (g.coeff j) * X ^ j * (1 + X) ^ (d - j)

/-- Inverse Möbius homogenization at degree `m`:
`(invMobiusPoly m P)(p) = (1 - p)^m * P(p / (1 - p))`. -/
noncomputable def invMobiusPoly (m : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (m + 1), C (P.coeff j) * X ^ j * (1 - X) ^ (m - j)

/-- Degree bound for the inverse Möbius homogenization. -/
theorem natDegree_invMobiusPoly_le (m : ℕ) (P : Polynomial ℝ) :
    (invMobiusPoly m P).natDegree ≤ m := by
  unfold invMobiusPoly
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun j hj => ?_⟩
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have h1 : (C (P.coeff j) * X ^ j * (1 - X : Polynomial ℝ) ^ (m - j)).natDegree ≤
      (C (P.coeff j) * X ^ j).natDegree + ((1 - X : Polynomial ℝ) ^ (m - j)).natDegree :=
    natDegree_mul_le
  have h2 : (C (P.coeff j) * X ^ j).natDegree ≤ j := natDegree_C_mul_X_pow_le _ _
  have h3 : ((1 - X : Polynomial ℝ) ^ (m - j)).natDegree ≤ m - j := by
    refine (natDegree_pow_le).trans ?_
    have h1x : (1 - X : Polynomial ℝ).natDegree ≤ 1 := by
      have hsub := natDegree_add_le (1 : Polynomial ℝ) (-X)
      rw [← sub_eq_add_neg, natDegree_one, natDegree_neg, natDegree_X] at hsub
      exact hsub
    simpa using Nat.mul_le_mul_left (m - j) h1x
  dsimp only [Function.comp_apply]
  omega

/-- Evaluation formula for `mobiusPoly`. -/
theorem eval_mobiusPoly {d : ℕ} {g : Polynomial ℝ} (hg : g.natDegree ≤ d) (s : ℝ)
    (hs : 1 + s ≠ 0) :
    (mobiusPoly d g).eval s = (1 + s) ^ d * g.eval (s / (1 + s)) := by
  unfold mobiusPoly
  rw [← coe_evalRingHom, map_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X]
  rw [div_pow]
  have hsplit : (1 + s) ^ d = (1 + s) ^ j * (1 + s) ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjd]
  rw [hsplit]
  have hpow_ne : (1 + s) ^ j ≠ 0 := pow_ne_zero j hs
  field_simp [hpow_ne]

/-- Evaluation formula for `invMobiusPoly`. -/
theorem eval_invMobiusPoly {m : ℕ} {P : Polynomial ℝ} (hP : P.natDegree ≤ m) (p : ℝ)
    (hp : 1 - p ≠ 0) :
    (invMobiusPoly m P).eval p = (1 - p) ^ m * P.eval (p / (1 - p)) := by
  unfold invMobiusPoly
  rw [← coe_evalRingHom, map_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
  rw [div_pow]
  have hsplit : (1 - p) ^ m = (1 - p) ^ j * (1 - p) ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjm]
  rw [hsplit]
  have hpow_ne : (1 - p) ^ j ≠ 0 := pow_ne_zero j hp
  field_simp [hpow_ne]

/-- **Markov–Lukács sum-of-squares theorem on `[0, 1]`**:
a real polynomial `g : Polynomial ℝ` with `g.natDegree ≤ 2 * m` satisfies `∀ p ∈ [0, 1], 0 ≤ g(p)`
if and only if `g = (U₀ ^ 2 + V₀ ^ 2) + X * (1 - X) * (U₁ ^ 2 + V₁ ^ 2)` for real polynomials
`U₀, V₀` of degree `≤ m` and `U₁, V₁` of degree `≤ m - 1` (with `U₁ = V₁ = 0` if `m = 0`). -/
theorem nonneg_Icc_zero_one_iff_markovLukacs {m : ℕ} {g : Polynomial ℝ}
    (hg : g.natDegree ≤ 2 * m) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g.eval p) ↔
      ∃ U₀ V₀ U₁ V₁ : Polynomial ℝ,
        U₀.natDegree ≤ m ∧ V₀.natDegree ≤ m ∧
        U₁.natDegree ≤ m - 1 ∧ V₁.natDegree ≤ m - 1 ∧
        (m = 0 → U₁ = 0 ∧ V₁ = 0) ∧
        g = (U₀ ^ 2 + V₀ ^ 2) + X * (1 - X) * (U₁ ^ 2 + V₁ ^ 2) := by
  constructor
  · intro hnn
    by_cases hm0 : m = 0
    · subst hm0
      have hdeg0 : g.natDegree = 0 := by omega
      have hconst : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : 0 ≤ g.coeff 0 := by
        have h0 := hnn 0 ⟨le_rfl, zero_le_one⟩
        rw [hconst, eval_C] at h0
        exact h0
      refine ⟨C (Real.sqrt (g.coeff 0)), 0, 0, 0, by simp, by simp, by simp, by simp,
        fun _ => ⟨rfl, rfl⟩, ?_⟩
      conv_lhs => rw [hconst]
      rw [sq, ← map_mul, Real.mul_self_sqrt hc0]
      ring
    let Q : Polynomial ℝ := mobiusPoly (2 * m) g
    have hQ_deg : Q.natDegree ≤ 2 * m := by
      unfold Q mobiusPoly
      refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj => ?_⟩
      have hj2m : j ≤ 2 * m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have h1 : (C (g.coeff j) * X ^ j * (1 + X) ^ (2 * m - j)).natDegree ≤
          (C (g.coeff j) * X ^ j).natDegree + ((1 + X) ^ (2 * m - j)).natDegree := natDegree_mul_le
      have h2 : (C (g.coeff j) * X ^ j).natDegree ≤ j := natDegree_C_mul_X_pow_le _ _
      have h3 : ((1 + X : Polynomial ℝ) ^ (2 * m - j)).natDegree ≤ 2 * m - j := by
        refine (natDegree_pow_le).trans ?_
        have h1x : (1 + X : Polynomial ℝ).natDegree ≤ 1 :=
          (natDegree_add_le (1 : Polynomial ℝ) X).trans (by simp)
        calc (2 * m - j) * (1 + X : Polynomial ℝ).natDegree
            ≤ (2 * m - j) * 1 := Nat.mul_le_mul_left (2 * m - j) h1x
          _ = 2 * m - j := mul_one _
      dsimp only [Function.comp_apply]
      omega
    let H : Polynomial ℝ := Q.comp (X ^ 2)
    have hH_deg : H.natDegree ≤ 4 * m := by
      refine (natDegree_comp_le).trans ?_
      have hX2 : (X ^ 2 : Polynomial ℝ).natDegree = 2 := natDegree_X_pow 2
      rw [hX2]
      omega
    have hH_nn : ∀ t : ℝ, 0 ≤ H.eval t := by
      intro t
      rw [show H.eval t = Q.eval (t ^ 2) by simp [H, eval_comp]]
      have hden : 0 < 1 + t ^ 2 := by positivity
      rw [eval_mobiusPoly hg (t ^ 2) hden.ne']
      refine mul_nonneg (pow_nonneg hden.le _) ?_
      refine hnn (t ^ 2 / (1 + t ^ 2)) ⟨by positivity, ?_⟩
      rw [div_le_one hden]; linarith
    obtain ⟨A, B, hA_deg, hB_deg, hH_eq⟩ := (nonneg_real_iff_sum_two_sq (m := 2 * m)
      (by omega : H.natDegree ≤ 2 * (2 * m))).1 hH_nn
    let Ae := evenPart A
    let Ao := oddPart A
    let Be := evenPart B
    let Bo := oddPart B
    have hQ_sos : Q = (Ae ^ 2 + Be ^ 2) + X * (Ao ^ 2 + Bo ^ 2) := by
      apply Polynomial.funext
      suffices hnonneg : ∀ s : ℝ, 0 ≤ s →
          Q.eval s = ((Ae ^ 2 + Be ^ 2) + X * (Ao ^ 2 + Bo ^ 2)).eval s by
        have hdiff_zero : Q - ((Ae ^ 2 + Be ^ 2) + X * (Ao ^ 2 + Bo ^ 2)) = 0 := by
          by_contra hne
          set R := (Q - ((Ae ^ 2 + Be ^ 2) + X * (Ao ^ 2 + Bo ^ 2))).roots
          have hroot : ∀ k : ℕ, (k : ℝ) ∈ R := fun k =>
            (mem_roots hne).2 (by
              simp only [IsRoot, eval_sub, sub_eq_zero]
              exact hnonneg k (Nat.cast_nonneg k))
          have hcard : ∀ N : ℕ, N ≤ R.card := fun N => by
            have hinj : Set.InjOn (fun k : ℕ => (k : ℝ)) (Finset.range N : Set ℕ) :=
              fun a _ b _ h => Nat.cast_injective h
            calc N = (Finset.range N).card := (Finset.card_range N).symm
              _ = ((Finset.range N).image (fun k : ℕ => (k : ℝ))).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ R.toFinset.card := Finset.card_le_card (fun x hx => by
                  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
                  exact Multiset.mem_toFinset.2 (hroot k))
              _ ≤ R.card := Multiset.toFinset_card_le R
          exact absurd (hcard (R.card + 1)) (by omega)
        intro x
        exact congrArg (fun P => P.eval x) (sub_eq_zero.1 hdiff_zero)
      intro s hs
      set t := Real.sqrt s
      have ht2 : t ^ 2 = s := Real.sq_sqrt hs
      have hpos_eval : Q.eval s = A.eval t ^ 2 + B.eval t ^ 2 := by
        have h1 := congrArg (fun P => P.eval t) hH_eq
        simp only [H, eval_comp, eval_pow, eval_X, eval_add, ht2] at h1
        exact h1
      have hneg_eval : Q.eval s = A.eval (-t) ^ 2 + B.eval (-t) ^ 2 := by
        have h1 := congrArg (fun P => P.eval (-t)) hH_eq
        simp only [H, eval_comp, eval_pow, eval_X, eval_add, neg_sq, ht2] at h1
        exact h1
      have hAt := eval_eq_evenPart_add_mul_oddPart A t
      have hAn := eval_eq_evenPart_add_mul_oddPart A (-t)
      have hBt := eval_eq_evenPart_add_mul_oddPart B t
      have hBn := eval_eq_evenPart_add_mul_oddPart B (-t)
      rw [neg_sq, ht2] at hAn hBn
      rw [ht2] at hAt hBt
      simp only [eval_add, eval_mul, eval_pow, eval_X, Ae, Ao, Be, Bo]
      have hcomb : 2 * Q.eval s =
          (A.eval t ^ 2 + A.eval (-t) ^ 2) + (B.eval t ^ 2 + B.eval (-t) ^ 2) := by
        linarith
      rw [hAt, hAn, hBt, hBn] at hcomb
      have hsq_sum : ((evenPart A).eval s + t * (oddPart A).eval s) ^ 2 +
            ((evenPart A).eval s + -t * (oddPart A).eval s) ^ 2 +
          (((evenPart B).eval s + t * (oddPart B).eval s) ^ 2 +
            ((evenPart B).eval s + -t * (oddPart B).eval s) ^ 2) =
          2 * (((evenPart A).eval s ^ 2 + (evenPart B).eval s ^ 2) +
            t ^ 2 * ((oddPart A).eval s ^ 2 + (oddPart B).eval s ^ 2)) := by ring
      rw [hsq_sum, ht2] at hcomb
      linarith
    have hAe_deg : Ae.natDegree ≤ m := (natDegree_evenPart_le A).trans (by omega)
    have hBe_deg : Be.natDegree ≤ m := (natDegree_evenPart_le B).trans (by omega)
    have hAo_deg : Ao.natDegree ≤ m - 1 := (natDegree_oddPart_le A).trans (by omega)
    have hBo_deg : Bo.natDegree ≤ m - 1 := (natDegree_oddPart_le B).trans (by omega)
    let U₀ := invMobiusPoly m Ae
    let V₀ := invMobiusPoly m Be
    let U₁ := invMobiusPoly (m - 1) Ao
    let V₁ := invMobiusPoly (m - 1) Bo
    refine ⟨U₀, V₀, U₁, V₁, natDegree_invMobiusPoly_le m Ae, natDegree_invMobiusPoly_le m Be,
      natDegree_invMobiusPoly_le (m - 1) Ao, natDegree_invMobiusPoly_le (m - 1) Bo,
      fun h => (hm0 h).elim, ?_⟩
    suffices hopen : ∀ p : ℝ, 0 < p → p < 1 →
        g.eval p = ((U₀ ^ 2 + V₀ ^ 2) + X * (1 - X) * (U₁ ^ 2 + V₁ ^ 2)).eval p by
      have hdiff_zero : g - ((U₀ ^ 2 + V₀ ^ 2) + X * (1 - X) * (U₁ ^ 2 + V₁ ^ 2)) = 0 := by
        by_contra hne
        set R := (g - ((U₀ ^ 2 + V₀ ^ 2) + X * (1 - X) * (U₁ ^ 2 + V₁ ^ 2))).roots
        have hroot : ∀ k : ℕ, (1 / ((k : ℝ) + 2)) ∈ R := fun k =>
          (mem_roots hne).2 (by
            simp only [IsRoot, eval_sub, sub_eq_zero]
            exact hopen (1 / ((k : ℝ) + 2)) (by positivity)
              (by rw [div_lt_one (by positivity)]; linarith))
        have hcard : ∀ N : ℕ, N ≤ R.card := fun N => by
          have hinj : Set.InjOn (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2))
              (Finset.range N : Set ℕ) := by
            intro a _ b _ h
            have h1 : ((a : ℝ) + 2)⁻¹ = ((b : ℝ) + 2)⁻¹ := by simpa only [one_div] using h
            have h2 : (a : ℝ) + 2 = (b : ℝ) + 2 := inv_injective h1
            exact Nat.cast_injective (add_right_cancel h2)
          calc N = (Finset.range N).card := (Finset.card_range N).symm
            _ = ((Finset.range N).image (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2))).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ R.toFinset.card := Finset.card_le_card (fun x hx => by
                obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
                exact Multiset.mem_toFinset.2 (hroot k))
            _ ≤ R.card := Multiset.toFinset_card_le R
        exact absurd (hcard (R.card + 1)) (by omega)
      exact sub_eq_zero.1 hdiff_zero
    intro p hp0 hp1
    have h1p : 1 - p ≠ 0 := by linarith
    set s : ℝ := p / (1 - p)
    have h1s : 1 + s = 1 / (1 - p) := by dsimp only [s]; field_simp [h1p]; ring
    have h1s_ne : 1 + s ≠ 0 := by rw [h1s]; exact div_ne_zero one_ne_zero h1p
    have hs_inv : s / (1 + s) = p := by
      rw [h1s]; dsimp only [s]; field_simp [h1p]
    have hQ_val : Q.eval s = (1 - p)⁻¹ ^ (2 * m) * g.eval p := by
      dsimp only [Q]
      rw [eval_mobiusPoly hg s h1s_ne, hs_inv, h1s, one_div]
    have hQ_rhs : Q.eval s =
        Ae.eval s ^ 2 + Be.eval s ^ 2 + s * (Ao.eval s ^ 2 + Bo.eval s ^ 2) := by
      have := congrArg (fun P => P.eval s) hQ_sos
      simpa [eval_add, eval_mul, eval_pow, eval_X] using this
    have hU0 : U₀.eval p = (1 - p) ^ m * Ae.eval s := eval_invMobiusPoly hAe_deg p h1p
    have hV0 : V₀.eval p = (1 - p) ^ m * Be.eval s := eval_invMobiusPoly hBe_deg p h1p
    have hU1 : U₁.eval p = (1 - p) ^ (m - 1) * Ao.eval s := eval_invMobiusPoly hAo_deg p h1p
    have hV1 : V₁.eval p = (1 - p) ^ (m - 1) * Bo.eval s := eval_invMobiusPoly hBo_deg p h1p
    have hpow2m : (1 - p) ^ (2 * m) * ((1 - p)⁻¹ ^ (2 * m)) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h1p, one_pow]
    have hpow_m1 : (1 - p) ^ (2 * m) * s = p * (1 - p) * ((1 - p) ^ (m - 1)) ^ 2 := by
      dsimp only [s]
      have hexp : 2 * m = (m - 1) + (m - 1) + 2 := by omega
      rw [hexp, pow_add, pow_add, sq (1 - p), sq ((1 - p) ^ (m - 1))]
      field_simp [h1p]
    have hpow_m : ((1 - p) ^ m) ^ 2 = (1 - p) ^ (2 * m) := by
      rw [← pow_mul, mul_comm]
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, hU0, hV0, hU1, hV1]
    calc g.eval p = (1 - p) ^ (2 * m) * ((1 - p)⁻¹ ^ (2 * m) * g.eval p) := by
          rw [← mul_assoc, hpow2m, one_mul]
      _ = (1 - p) ^ (2 * m) * Q.eval s := by rw [← hQ_val]
      _ = (1 - p) ^ (2 * m) * (Ae.eval s ^ 2 + Be.eval s ^ 2) +
            ((1 - p) ^ (2 * m) * s) * (Ao.eval s ^ 2 + Bo.eval s ^ 2) := by rw [hQ_rhs]; ring
      _ = ((1 - p) ^ m * Ae.eval s) ^ 2 + ((1 - p) ^ m * Be.eval s) ^ 2 +
            p * (1 - p) * (((1 - p) ^ (m - 1) * Ao.eval s) ^ 2 +
              ((1 - p) ^ (m - 1) * Bo.eval s) ^ 2) := by
          rw [hpow_m1, mul_pow, mul_pow, mul_pow, mul_pow, hpow_m]
          ring
  · rintro ⟨U₀, V₀, U₁, V₁, -, -, -, -, -, rfl⟩ p ⟨hp0, hp1⟩
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
    have h1p : 0 ≤ 1 - p := by linarith
    positivity

end CslibFrontier.Foundations.Algebra.Polynomial
