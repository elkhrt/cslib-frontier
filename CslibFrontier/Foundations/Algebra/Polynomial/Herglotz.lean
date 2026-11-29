/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealStable

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Herglotz Partial-Fraction and Logarithmic-Derivative Identities

This module provides the univariate complex-analytic and algebraic tools needed for the barrier
method on real-stable polynomials:

1. `exists_partial_fraction_of_nonpos_im_uhp`: if `a, b : Polynomial ℝ` with `b ≠ 0`, `b.Splits`,
   and `Im(a(z) / b(z)) ≤ 0` on the open upper half-plane `{Im z > 0}`, then
   `a(t) / b(t) = c₀ - c₁ t + ∑ r ∈ S, w r / (t - r)` with `c₁ ≥ 0` and `w r ≥ 0`.
2. `deriv_div_eq_sum_inv` and `deriv2_div_eq`: logarithmic-derivative identities `p'(x)/p(x)` and
   `p''(x)/p(x)` for split polynomials.
3. `eq_zero_of_eval_eq_zero_box`: a multivariate real polynomial vanishing on a positive orthant
   box `∀ k, v k ≤ u k` is identically zero.
-/

namespace CslibFrontier

open scoped BigOperators Topology
open MvPolynomial Filter Set

private lemma prod_map_eq_prod_toFinset {α β : Type*} [DecidableEq α] [CommMonoid β]
    (m : Multiset α) (f : α → β) :
    (m.map f).prod = ∏ r ∈ m.toFinset, (f r) ^ (m.count r) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ ha, Multiset.count_cons_self]
      rw [pow_succ', ← mul_assoc]
      congr 1
      apply Finset.prod_congr rfl
      intro r hr
      have hne : r ≠ a := (Finset.mem_erase.mp hr).1
      rw [Multiset.count_cons_of_ne hne]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self]
      have hc0 : s.count a = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)
      rw [hc0, zero_add, pow_one]
      congr 1
      apply Finset.prod_congr rfl
      intro r hr
      have hne : r ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp (Multiset.mem_toFinset.mpr hr))
      rw [Multiset.count_cons_of_ne hne]

private lemma coprime_finset_prod_dvd {S : Finset ℝ} (e : ℝ → ℕ) (p : Polynomial ℝ)
    (hdvd : ∀ r ∈ S, (Polynomial.X - Polynomial.C r) ^ e r ∣ p) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ e r) ∣ p := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have hs : (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ e r) ∣ p :=
      ih fun r hr => hdvd r (Finset.mem_insert_of_mem hr)
    have ha : (Polynomial.X - Polynomial.C a) ^ e a ∣ p := hdvd a (Finset.mem_insert_self a s)
    obtain ⟨q, rfl⟩ := hs
    have hcop_lin : ∀ r ∈ s, IsCoprime (Polynomial.X - Polynomial.C a)
        (Polynomial.X - Polynomial.C r) := by
      intro r hr
      have har : r - a ≠ 0 := sub_ne_zero.mpr fun h => has (h ▸ hr)
      refine ⟨Polynomial.C (r - a)⁻¹, -Polynomial.C (r - a)⁻¹, ?_⟩
      calc Polynomial.C (r - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
            -Polynomial.C (r - a)⁻¹ * (Polynomial.X - Polynomial.C r)
          = Polynomial.C (r - a)⁻¹ * Polynomial.C (r - a) := by
            rw [Polynomial.C_sub]; ring
        _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ har, Polynomial.C_1]
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C a) ^ e a)
        (∏ r ∈ s, (Polynomial.X - Polynomial.C r) ^ e r) := by
      apply IsCoprime.prod_right
      intro r hr
      exact (hcop_lin r hr).pow
    rw [mul_comm ((Polynomial.X - Polynomial.C a) ^ e a)]
    exact mul_dvd_mul_left _ (hcop.dvd_of_dvd_mul_left ha)

private lemma dvd_pow_sub_of_le_rootMultiplicity {p : Polynomial ℝ} (r : ℝ)
    {k : ℕ} (hk : k ≤ p.rootMultiplicity r) :
    (Polynomial.X - Polynomial.C r) ^ k ∣ p :=
  (pow_dvd_pow _ hk).trans (Polynomial.pow_rootMultiplicity_dvd p r)

private lemma natDegree_prod_X_sub_C {S : Finset ℝ} :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r)).natDegree = S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has]
    have hmon : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hprod_ne : (∏ r ∈ s, (Polynomial.X - Polynomial.C r)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro r _
      exact (Polynomial.monic_X_sub_C r).ne_zero
    rw [hmon.natDegree_mul' hprod_ne, Polynomial.natDegree_X_sub_C, ih]
    omega

private lemma factor_rootMultiplicity {p : Polynomial ℝ} (hp : p ≠ 0) (r : ℝ) :
    ∃ q : Polynomial ℝ,
      p = (Polynomial.X - Polynomial.C r) ^ p.rootMultiplicity r * q ∧ q.eval r ≠ 0 := by
  obtain ⟨q, hq⟩ := Polynomial.pow_rootMultiplicity_dvd p r
  refine ⟨q, hq, ?_⟩
  intro hr0
  have h1 : Polynomial.X - Polynomial.C r ∣ q := Polynomial.dvd_iff_isRoot.mpr hr0
  obtain ⟨q', hq'⟩ := h1
  have h2 : (Polynomial.X - Polynomial.C r) ^ (p.rootMultiplicity r + 1) ∣ p := by
    refine ⟨q', ?_⟩
    conv_lhs => rw [hq, hq']
    rw [pow_succ]
    ring
  have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr h2
  omega

private lemma eval_map_ofReal (p : Polynomial ℝ) (t : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h1 h2 => simp [Polynomial.map_add, Polynomial.eval_add, h1, h2]
  | monomial n a => simp

private lemma rootMultiplicity_le_of_nonpos_im_uhp {a b : Polynomial ℝ} (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (him : ∀ z : ℂ, 0 < z.im →
      ((a.map (algebraMap ℝ ℂ)).eval z / (b.map (algebraMap ℝ ℂ)).eval z).im ≤ 0)
    (r : ℝ) :
    b.rootMultiplicity r - 1 ≤ a.rootMultiplicity r := by
  by_contra hlt
  push Not at hlt
  set m := a.rootMultiplicity r
  set d := b.rootMultiplicity r
  have hmd : m + 2 ≤ d := by omega
  set k := d - m
  have hk2 : 2 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨a₀, ha_eq, ha₀_ne⟩ := factor_rootMultiplicity ha0 r
  obtain ⟨b₀, hb_eq, hb₀_ne⟩ := factor_rootMultiplicity hb0 r
  let invN : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hratio : ∀ (θ : ℝ), 0 < Real.sin θ →
      let z : ℕ → ℂ := fun n =>
        (r : ℂ) + (invN n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      Tendsto (fun n => ((invN n ^ k : ℝ) : ℂ) *
          ((a.map (algebraMap ℝ ℂ)).eval (z n) / (b.map (algebraMap ℝ ℂ)).eval (z n)))
        atTop (𝓝 (Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) *
          ((a₀.eval r / b₀.eval r : ℝ) : ℂ))) := by
    intro θ _
    dsimp only
    let z : ℕ → ℂ := fun n =>
      (r : ℂ) + (invN n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_tend : Tendsto z atTop (𝓝 (r : ℂ)) := by
      have hinv : Tendsto (fun n : ℕ => (invN n : ℂ)) atTop (𝓝 0) := by
        have hr : Tendsto invN atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr
      simpa [z] using tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
    have ha₀_tend : Tendsto (fun n => (a₀.map (algebraMap ℝ ℂ)).eval (z n))
        atTop (𝓝 ((a₀.eval r : ℝ) : ℂ)) := by
      have hcont := (Polynomial.continuous (a₀.map (algebraMap ℝ ℂ))).continuousAt.tendsto.comp
        hz_tend
      simpa only [Function.comp_def, eval_map_ofReal] using hcont
    have hb₀_tend : Tendsto (fun n => (b₀.map (algebraMap ℝ ℂ)).eval (z n))
        atTop (𝓝 ((b₀.eval r : ℝ) : ℂ)) := by
      have hcont := (Polynomial.continuous (b₀.map (algebraMap ℝ ℂ))).continuousAt.tendsto.comp
        hz_tend
      simpa only [Function.comp_def, eval_map_ofReal] using hcont
    have hb₀_ne_c : ((b₀.eval r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb₀_ne
    have hq_tend : Tendsto (fun n => (a₀.map (algebraMap ℝ ℂ)).eval (z n) /
          (b₀.map (algebraMap ℝ ℂ)).eval (z n))
        atTop (𝓝 (((a₀.eval r / b₀.eval r : ℝ) : ℂ))) := by
      convert ha₀_tend.div hb₀_tend hb₀_ne_c using 2
      exact Complex.ofReal_div _ _
    have hconst : Tendsto (fun _ : ℕ => Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I))
        atTop (𝓝 (Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I))) := tendsto_const_nhds
    have hlim := hconst.mul hq_tend
    refine hlim.congr' ?_
    have hb_ev : ∀ᶠ n in atTop, (b₀.map (algebraMap ℝ ℂ)).eval (z n) ≠ 0 :=
      hb₀_tend.eventually (isOpen_ne.mem_nhds hb₀_ne_c)
    filter_upwards [hb_ev] with n hbn
    have hzn_sub : z n - (r : ℂ) = (invN n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp [z]
    have hne_rn : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hinv_ne : (invN n : ℂ) ≠ 0 := by
      dsimp only [invN]
      rw [Complex.ofReal_inv]
      exact inv_ne_zero hne_rn
    have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hpow_eq : (z n - (r : ℂ)) ^ k =
        ((invN n : ℂ) ^ k) * Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) := by
      rw [hzn_sub, mul_pow, ← Complex.exp_nat_mul, mul_assoc]
    have ha_val : (a.map (algebraMap ℝ ℂ)).eval (z n) =
        (z n - (r : ℂ)) ^ m * (a₀.map (algebraMap ℝ ℂ)).eval (z n) := by
      conv_lhs => rw [ha_eq]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap]
      rfl
    have hb_val : (b.map (algebraMap ℝ ℂ)).eval (z n) =
        (z n - (r : ℂ)) ^ d * (b₀.map (algebraMap ℝ ℂ)).eval (z n) := by
      conv_lhs => rw [hb_eq]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap]
      rfl
    have hdk : d = m + k := by omega
    rw [ha_val, hb_val, hdk, pow_add]
    have hsub_ne : z n - (r : ℂ) ≠ 0 := by
      rw [hzn_sub]
      exact mul_ne_zero hinv_ne hexp_ne
    have hpow_m_ne : (z n - (r : ℂ)) ^ m ≠ 0 := pow_ne_zero m hsub_ne
    have hexp_inv : Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) =
        (Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I))⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [hexp_inv, hpow_eq, Complex.ofReal_pow]
    field_simp [hpow_m_ne, hinv_ne, hexp_ne, hbn]
  have h_test : ∀ θ : ℝ, 0 < Real.sin θ →
      (Complex.exp (-((k : ℂ) * (θ : ℂ)) * Complex.I) *
        ((a₀.eval r / b₀.eval r : ℝ) : ℂ)).im ≤ 0 := by
    intro θ hsin
    have him_ev : ∀ n : ℕ, (((invN n ^ k : ℝ) : ℂ) *
        ((a.map (algebraMap ℝ ℂ)).eval
          ((r : ℂ) + (invN n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
          (b.map (algebraMap ℝ ℂ)).eval
          ((r : ℂ) + (invN n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).im ≤ 0 := by
      intro n
      have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) =
          (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      have hzim : 0 < ((r : ℂ) + (invN n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im := by
        rw [hexp_eq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        exact mul_pos (inv_pos.mpr (by positivity)) hsin
      have h1 := him _ hzim
      have hpow_nn : 0 ≤ invN n ^ k := by dsimp only [invN]; positivity
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hpow_nn h1
    exact le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp (hratio θ hsin))
      (Eventually.of_forall him_ev)
  have hθ₁_pos : 0 < Real.sin (Real.pi / (2 * k)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have : 1 < (2 * k : ℝ) := by norm_cast; omega
      exact div_lt_self Real.pi_pos this
  have hθ₂_pos : 0 < Real.sin (3 * Real.pi / (2 * k)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have : (3 : ℝ) < 2 * k := by norm_cast; omega
      calc 3 * Real.pi / (2 * k) < (2 * k) * Real.pi / (2 * k) := by gcongr
        _ = Real.pi := mul_div_cancel_left₀ Real.pi (by positivity)
  have h1 := h_test (Real.pi / (2 * k)) hθ₁_pos
  have h2 := h_test (3 * Real.pi / (2 * k)) hθ₂_pos
  have hexp1 : Complex.exp (-((k : ℂ) * ((Real.pi / (2 * k) : ℝ) : ℂ)) * Complex.I) =
      -Complex.I := by
    have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
    have hsub : (k : ℝ) * (Real.pi / (2 * k)) = Real.pi / 2 := by field_simp [hk0]
    have harg : -((k : ℂ) * ((Real.pi / (2 * k) : ℝ) : ℂ)) * Complex.I =
        -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hsub, neg_mul]
    rw [harg, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [Complex.inv_I]
  have hexp2 : Complex.exp (-((k : ℂ) * ((3 * Real.pi / (2 * k) : ℝ) : ℂ)) * Complex.I) =
      Complex.I := by
    have hk0 : (k : ℝ) ≠ 0 := hkpos.ne'
    have hsub : (k : ℝ) * (3 * Real.pi / (2 * k)) = 3 * Real.pi / 2 := by field_simp [hk0]
    have harg : -((k : ℂ) * ((3 * Real.pi / (2 * k) : ℝ) : ℂ)) * Complex.I =
        -(((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hsub, neg_mul]
    rw [harg, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hcos, hsin]
    simp [Complex.inv_I]
  rw [hexp1] at h1
  rw [hexp2] at h2
  simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re] at h1
  simp only [Complex.I_mul_im, Complex.ofReal_re] at h2
  have h0 : a₀.eval r / b₀.eval r = 0 := by linarith
  exact (div_ne_zero ha₀_ne hb₀_ne) h0

public section

/-- If `a, b : Polynomial ℝ` with `b ≠ 0`, `b.Splits`, and `Im(a(z) / b(z)) ≤ 0` for all `z` in
the open upper half-plane, then `a / b` has a Pick-Nevanlinna / Herglotz partial-fraction
representation `c₀ - c₁ * t + ∑ r ∈ S, w r / (t - r)` with `0 ≤ c₁` and `0 ≤ w r` for all
`r ∈ S ⊆ b.roots`. -/
theorem exists_partial_fraction_of_nonpos_im_uhp {a b : Polynomial ℝ} (hb0 : b ≠ 0)
    (hbsp : b.Splits) (him : ∀ z : ℂ, 0 < z.im →
      ((a.map (algebraMap ℝ ℂ)).eval z / (b.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    ∃ (c₀ c₁ : ℝ) (S : Finset ℝ) (w : ℝ → ℝ),
      0 ≤ c₁ ∧ (∀ r ∈ S, r ∈ b.roots ∧ 0 ≤ w r) ∧
      ∀ t : ℝ, t ∉ S →
        a.eval t / b.eval t = c₀ - c₁ * t + ∑ r ∈ S, w r / (t - r) := by
  classical
  set S : Finset ℝ := b.roots.toFinset
  by_cases ha0 : a = 0
  · refine ⟨0, 0, S, fun _ => 0, le_rfl, fun r hr => ⟨Multiset.mem_toFinset.mp hr, le_rfl⟩,
      fun t _ => ?_⟩
    simp [ha0]
  have hb_fac : b = Polynomial.C b.leadingCoeff *
      ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ b.rootMultiplicity r := by
    have h1 := hbsp.eq_prod_roots
    rw [prod_map_eq_prod_toFinset] at h1
    conv_lhs => rw [h1]
    congr 1
    apply Finset.prod_congr rfl
    intro r _
    rw [Polynomial.count_roots]
  have hmult : ∀ r ∈ S, b.rootMultiplicity r - 1 ≤ a.rootMultiplicity r :=
    fun r _ => rootMultiplicity_le_of_nonpos_im_uhp ha0 hb0 him r
  set rem_div : Polynomial ℝ :=
    ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ (b.rootMultiplicity r - 1)
  set b_red : Polynomial ℝ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  have hb_eq2 : b = Polynomial.C b.leadingCoeff * rem_div * b_red := by
    conv_lhs => rw [hb_fac]
    rw [mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have hpos : 0 < b.rootMultiplicity r :=
      (Polynomial.rootMultiplicity_pos hb0).mpr
        ((Polynomial.mem_roots hb0).mp (Multiset.mem_toFinset.mp hr))
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  have hdvd_rem : rem_div ∣ a := by
    apply coprime_finset_prod_dvd
    intro r hr
    exact dvd_pow_sub_of_le_rootMultiplicity r (hmult r hr)
  obtain ⟨a_red, ha_red_eq⟩ := hdvd_rem
  have hrem_div_ne : rem_div ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r _
    exact pow_ne_zero _ (Polynomial.monic_X_sub_C r).ne_zero
  have hb_red_ne : b_red ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r _
    exact (Polynomial.monic_X_sub_C r).ne_zero
  have hlc_ne : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
  let w : ℝ → ℝ := fun r =>
    a_red.eval r / (b.leadingCoeff * ∏ s ∈ S.erase r, (r - s))
  let invN : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hw_nonneg : ∀ r ∈ S, 0 ≤ w r := by
    intro r hr
    let z : ℕ → ℂ := fun n => (r : ℂ) + (invN n : ℂ) * Complex.I
    have h_tend : Tendsto (fun n => (invN n : ℂ) *
        ((a.map (algebraMap ℝ ℂ)).eval (z n) / (b.map (algebraMap ℝ ℂ)).eval (z n)))
        atTop (𝓝 (-Complex.I * (w r : ℂ))) := by
      have hz_tend : Tendsto z atTop (𝓝 (r : ℂ)) := by
        have hinv : Tendsto (fun n : ℕ => (invN n : ℂ)) atTop (𝓝 0) := by
          have hr1 : Tendsto invN atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr1
        simpa [z] using tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
      have ha_tend : Tendsto (fun n => (a_red.map (algebraMap ℝ ℂ)).eval (z n))
          atTop (𝓝 ((a_red.eval r : ℝ) : ℂ)) := by
        simpa only [Function.comp_def, eval_map_ofReal] using
          (Polynomial.continuous (a_red.map (algebraMap ℝ ℂ))).continuousAt.tendsto.comp hz_tend
      let den : Polynomial ℝ := Polynomial.C b.leadingCoeff *
        ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)
      have hden_tend : Tendsto (fun n => (den.map (algebraMap ℝ ℂ)).eval (z n))
          atTop (𝓝 ((den.eval r : ℝ) : ℂ)) := by
        simpa only [Function.comp_def, eval_map_ofReal] using
          (Polynomial.continuous (den.map (algebraMap ℝ ℂ))).continuousAt.tendsto.comp hz_tend
      have hden_val : den.eval r = b.leadingCoeff * ∏ s ∈ S.erase r, (r - s) := by
        simp [den, Polynomial.eval_prod]
      have hden_ne : den.eval r ≠ 0 := by
        rw [hden_val]
        refine mul_ne_zero hlc_ne ?_
        apply Finset.prod_ne_zero_iff.mpr
        intro s hs
        exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hs).1)
      have hden_ne_c : ((den.eval r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne
      have hdiv_tend : Tendsto (fun n => (a_red.map (algebraMap ℝ ℂ)).eval (z n) /
            (den.map (algebraMap ℝ ℂ)).eval (z n))
          atTop (𝓝 (((a_red.eval r / den.eval r : ℝ) : ℂ))) := by
        convert ha_tend.div hden_tend hden_ne_c using 2
        exact Complex.ofReal_div _ _
      have hlim : Tendsto (fun n => (-Complex.I) *
            ((a_red.map (algebraMap ℝ ℂ)).eval (z n) / (den.map (algebraMap ℝ ℂ)).eval (z n)))
          atTop (𝓝 (-Complex.I * (w r : ℂ))) := by
        have := hdiv_tend.const_mul (-Complex.I)
        simpa [w, hden_val] using this
      refine hlim.congr' ?_
      have hden_ev : ∀ᶠ n in atTop, (den.map (algebraMap ℝ ℂ)).eval (z n) ≠ 0 :=
        hden_tend.eventually (isOpen_ne.mem_nhds hden_ne_c)
      filter_upwards [hden_ev] with n hdn
      have hzim_pos : 0 < (z n).im := by
        dsimp only [z]
        rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        exact inv_pos.mpr (by positivity)
      have hrem_eval_ne : (rem_div.map (algebraMap ℝ ℂ)).eval (z n) ≠ 0 := by
        have hrm : (rem_div.map (algebraMap ℝ ℂ)).eval (z n) =
            ∏ u ∈ S, (z n - (u : ℂ)) ^ (b.rootMultiplicity u - 1) := by
          simp [rem_div]
        rw [hrm]
        apply Finset.prod_ne_zero_iff.mpr
        intro u _
        apply pow_ne_zero
        intro hzu
        have him0 := congrArg Complex.im hzu
        simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him0
        linarith
      have hb_red_eq : b_red = (Polynomial.X - Polynomial.C r) *
          ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s) := by
        simpa [b_red] using
          (Finset.mul_prod_erase S (fun s => Polynomial.X - Polynomial.C s) hr).symm
      have ha_ev : (a.map (algebraMap ℝ ℂ)).eval (z n) =
          (rem_div.map (algebraMap ℝ ℂ)).eval (z n) *
            (a_red.map (algebraMap ℝ ℂ)).eval (z n) := by
        conv_lhs => rw [ha_red_eq]
        simp [Polynomial.map_mul, Polynomial.eval_mul]
      have hb_ev : (b.map (algebraMap ℝ ℂ)).eval (z n) =
          (rem_div.map (algebraMap ℝ ℂ)).eval (z n) * (z n - (r : ℂ)) *
            (den.map (algebraMap ℝ ℂ)).eval (z n) := by
        conv_lhs => rw [hb_eq2, hb_red_eq]
        simp only [den, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_prod]
        simp only [Complex.coe_algebraMap]
        ring
      have hzn_sub : z n - (r : ℂ) = (invN n : ℂ) * Complex.I := by simp [z]
      have hinv_ne : (invN n : ℂ) ≠ 0 := by
        dsimp only [invN]
        rw [Complex.ofReal_inv]
        exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      rw [ha_ev, hb_ev, hzn_sub]
      have hI : (-Complex.I) = Complex.I⁻¹ := by simp [Complex.inv_I]
      rw [hI]
      field_simp [hrem_eval_ne, hdn, hinv_ne]
    have him_ev : ∀ n : ℕ, ((invN n : ℂ) *
        ((a.map (algebraMap ℝ ℂ)).eval (z n) / (b.map (algebraMap ℝ ℂ)).eval (z n))).im ≤ 0 := by
      intro n
      have hzim : 0 < (z n).im := by
        dsimp only [z]
        rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
        exact inv_pos.mpr (by positivity)
      have h1 := him (z n) hzim
      have hnn : (0 : ℝ) ≤ invN n := inv_nonneg.mpr (by positivity)
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hnn h1
    have hlim_im := le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp h_tend)
      (Eventually.of_forall him_ev)
    simp only [neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re] at hlim_im
    linarith
  set D : Polynomial ℝ := Polynomial.C b.leadingCoeff * b_red
  have hD_ne : D ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hlc_ne) hb_red_ne
  set q : Polynomial ℝ := a_red / D
  set rem : Polynomial ℝ := a_red % D
  have hdiv_eq : D * q + rem = a_red := EuclideanDomain.div_add_mod a_red D
  let lag : Polynomial ℝ := Polynomial.C b.leadingCoeff *
    ∑ r ∈ S, Polynomial.C (w r) * ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)
  have hrem_eq_lag : rem = lag := by
    by_cases hS : S = ∅
    · have hD0 : D = Polynomial.C b.leadingCoeff := by simp [D, b_red, hS]
      have hD_unit : IsUnit D := by rw [hD0]; exact Polynomial.isUnit_C.mpr (Ne.isUnit hlc_ne)
      have hrem0 : rem = 0 := EuclideanDomain.mod_eq_zero.mpr hD_unit.dvd
      simp [hrem0, lag, hS]
    · have hSpos : 0 < S.card := Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hS)
      have hD_deg : D.natDegree = S.card := by
        rw [Polynomial.natDegree_C_mul hlc_ne, natDegree_prod_X_sub_C]
      have hD_deg_ne : D.natDegree ≠ 0 := by rw [hD_deg]; omega
      have hrem_deg : rem.natDegree < S.card := by
        rw [← hD_deg]
        exact Polynomial.natDegree_mod_lt a_red hD_deg_ne
      have hlag_deg : lag.natDegree < S.card := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        change S.sup (fun r => (Polynomial.C (w r) *
          ∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)).natDegree) < S.card
        rw [Finset.sup_lt_iff hSpos]
        intro r hr
        refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
        have h1 : (∏ s ∈ S.erase r, (Polynomial.X - Polynomial.C s)).natDegree =
            (S.erase r).card := natDegree_prod_X_sub_C
        rw [h1, Finset.card_erase_of_mem hr]
        omega
      have hdiff_deg : (rem - lag).natDegree < S.card :=
        (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hrem_deg hlag_deg)
      have hdiff_eval : ∀ r ∈ S, (rem - lag).eval r = 0 := by
        intro r hr
        have hD_eval : D.eval r = 0 := by
          simp only [D, b_red, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
          rw [← Finset.mul_prod_erase S _ hr, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, sub_self, zero_mul, mul_zero]
        have hrem_eval : rem.eval r = a_red.eval r := by
          have := congrArg (fun p : Polynomial ℝ => p.eval r) hdiv_eq
          simp only [Polynomial.eval_add, Polynomial.eval_mul, hD_eval, zero_mul, zero_add] at this
          exact this
        have hlag_eval : lag.eval r = a_red.eval r := by
          simp only [lag, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
            Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
          rw [← Finset.add_sum_erase S _ hr]
          have hsum0 : ∑ x ∈ S.erase r, w x * ∏ s ∈ S.erase x, (r - s) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            have hrx : r ∈ S.erase x := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1.symm, hr⟩
            have hprod0 : ∏ s ∈ S.erase x, (r - s) = 0 := by
              rw [← Finset.mul_prod_erase _ _ hrx, sub_self, zero_mul]
            rw [hprod0, mul_zero]
          rw [hsum0, add_zero]
          have hden_ne : b.leadingCoeff * ∏ s ∈ S.erase r, (r - s) ≠ 0 := by
            refine mul_ne_zero hlc_ne (Finset.prod_ne_zero_iff.mpr fun s hs => ?_)
            exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hs).1)
          have hprod_ne : ∏ s ∈ S.erase r, (r - s) ≠ 0 := right_ne_zero_of_mul hden_ne
          dsimp only [w]
          field_simp [hlc_ne, hprod_ne]
        rw [Polynomial.eval_sub, hrem_eval, hlag_eval, sub_self]
      have hdvd : b_red ∣ rem - lag := by
        have hpow : b_red = ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ 1 := by
          simp [b_red]
        rw [hpow]
        apply coprime_finset_prod_dvd
        intro r hr
        rw [pow_one]
        exact Polynomial.dvd_iff_isRoot.mpr (hdiff_eval r hr)
      by_contra hne
      have hsub_ne : rem - lag ≠ 0 := sub_ne_zero.mpr hne
      have hle : b_red.natDegree ≤ (rem - lag).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hsub_ne
      rw [natDegree_prod_X_sub_C] at hle
      omega
  have hrat_c : ∀ z : ℂ, (∀ r ∈ S, z ≠ (r : ℂ)) →
      (a.map (algebraMap ℝ ℂ)).eval z / (b.map (algebraMap ℝ ℂ)).eval z =
        (q.map (algebraMap ℝ ℂ)).eval z + ∑ r ∈ S, (w r : ℂ) / (z - (r : ℂ)) := by
    intro z hzS
    have hrem_ne : (rem_div.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
      simp only [rem_div, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_prod, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun r hr =>
        pow_ne_zero _ (sub_ne_zero.mpr (hzS r hr))
    have hbred_ne : (b_red.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
      simp only [b_red, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun r hr => sub_ne_zero.mpr (hzS r hr)
    have hD_val_ne : (D.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
      simp only [D, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hlc_ne) hbred_ne
    have hsum_eq : (lag.map (algebraMap ℝ ℂ)).eval z / (D.map (algebraMap ℝ ℂ)).eval z =
        ∑ r ∈ S, (w r : ℂ) / (z - (r : ℂ)) := by
      have hlag_val : (lag.map (algebraMap ℝ ℂ)).eval z =
          (b.leadingCoeff : ℂ) * ∑ r ∈ S, (w r : ℂ) * ∏ s ∈ S.erase r, (z - (s : ℂ)) := by
        simp [lag]
      have hD_val : (D.map (algebraMap ℝ ℂ)).eval z =
          (b.leadingCoeff : ℂ) * ∏ s ∈ S, (z - (s : ℂ)) := by
        simp [D, b_red]
      have hlc_c : (b.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlc_ne
      have hprodS_ne : ∏ s ∈ S, (z - (s : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr (hzS s hs)
      rw [hlag_val, hD_val, mul_div_mul_left _ _ hlc_c]
      calc (∑ r ∈ S, (w r : ℂ) * ∏ s ∈ S.erase r, (z - (s : ℂ))) / (∏ s ∈ S, (z - (s : ℂ)))
          = ∑ r ∈ S, ((w r : ℂ) * ∏ s ∈ S.erase r, (z - (s : ℂ))) /
              (∏ s ∈ S, (z - (s : ℂ))) := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro r _; rw [← div_eq_mul_inv]
        _ = ∑ r ∈ S, (w r : ℂ) / (z - (r : ℂ)) := by
            apply Finset.sum_congr rfl
            intro r hr
            have hfac : ∏ s ∈ S, (z - (s : ℂ)) =
                (z - (r : ℂ)) * ∏ s ∈ S.erase r, (z - (s : ℂ)) :=
              (Finset.mul_prod_erase S (fun s => z - (s : ℂ)) hr).symm
            have herase_ne : ∏ s ∈ S.erase r, (z - (s : ℂ)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun s hs =>
                sub_ne_zero.mpr (hzS s (Finset.mem_erase.mp hs).2)
            rw [hfac]
            field_simp [herase_ne, sub_ne_zero.mpr (hzS r hr)]
    have hb_eval_c : (b.map (algebraMap ℝ ℂ)).eval z =
        (rem_div.map (algebraMap ℝ ℂ)).eval z * (D.map (algebraMap ℝ ℂ)).eval z := by
      conv_lhs => rw [hb_eq2]
      simp only [D, Polynomial.map_mul, Polynomial.eval_mul]
      ring
    calc (a.map (algebraMap ℝ ℂ)).eval z / (b.map (algebraMap ℝ ℂ)).eval z
        = ((rem_div.map (algebraMap ℝ ℂ)).eval z * (a_red.map (algebraMap ℝ ℂ)).eval z) /
            ((rem_div.map (algebraMap ℝ ℂ)).eval z * (D.map (algebraMap ℝ ℂ)).eval z) := by
          rw [hb_eval_c]
          conv_lhs => rw [ha_red_eq]
          simp [Polynomial.map_mul, Polynomial.eval_mul]
      _ = (a_red.map (algebraMap ℝ ℂ)).eval z / (D.map (algebraMap ℝ ℂ)).eval z :=
          mul_div_mul_left _ _ hrem_ne
      _ = ((D.map (algebraMap ℝ ℂ)).eval z * (q.map (algebraMap ℝ ℂ)).eval z +
            (lag.map (algebraMap ℝ ℂ)).eval z) / (D.map (algebraMap ℝ ℂ)).eval z := by
          congr 1
          conv_lhs => rw [← hdiv_eq, hrem_eq_lag]
          simp [Polynomial.eval_add, Polynomial.eval_mul]
      _ = (q.map (algebraMap ℝ ℂ)).eval z +
            (lag.map (algebraMap ℝ ℂ)).eval z / (D.map (algebraMap ℝ ℂ)).eval z := by
          field_simp [hD_val_ne]
      _ = (q.map (algebraMap ℝ ℂ)).eval z + ∑ r ∈ S, (w r : ℂ) / (z - (r : ℂ)) := by
          rw [hsum_eq]
  have hq_deg : q.natDegree ≤ 1 := by
    by_contra hlt
    push Not at hlt
    set deg := q.natDegree
    have hdeg2 : 2 ≤ deg := by omega
    have hdeg_pos : (0 : ℝ) < (deg : ℝ) := by positivity
    have hq_ne : q ≠ 0 := fun h0 => by simp [deg, h0] at hdeg2
    have hqlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hq_lim : ∀ (θ : ℝ), 0 < Real.sin θ →
        (q.leadingCoeff * Complex.exp (((deg : ℂ) * (θ : ℂ)) * Complex.I)).im ≤ 0 := by
      intro θ hsin
      let R : ℕ → ℝ := fun n => (n + 1 : ℕ)
      let invRdeg : ℕ → ℝ := fun n => (R n ^ deg)⁻¹
      let z : ℕ → ℂ := fun n => (R n : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_im_pos : ∀ n, 0 < (z n).im := by
        intro n
        have hexp_eq : Complex.exp ((θ : ℂ) * Complex.I) =
            (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
          rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        have him_val : (z n).im = R n * Real.sin θ := by
          dsimp only [z]
          rw [hexp_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
            Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        rw [him_val]
        exact mul_pos (by positivity) hsin
      have hz_not_S : ∀ n, ∀ r ∈ S, z n ≠ (r : ℂ) := by
        intro n r _ hzr
        have him0 := congrArg Complex.im hzr
        simp only [Complex.ofReal_im] at him0
        linarith [hz_im_pos n]
      have hpoly_tend : Tendsto (fun n => (invRdeg n : ℂ) * (q.map (algebraMap ℝ ℂ)).eval (z n))
          atTop (𝓝 (q.leadingCoeff * Complex.exp (((deg : ℂ) * (θ : ℂ)) * Complex.I))) := by
        have hrew : ∀ n, (invRdeg n : ℂ) * (q.map (algebraMap ℝ ℂ)).eval (z n) =
            ∑ i ∈ Finset.range (deg + 1), (q.coeff i : ℂ) * (((R n : ℂ)⁻¹) ^ (deg - i)) *
              Complex.exp (((i : ℂ) * (θ : ℂ)) * Complex.I) := by
          intro n
          have hdeg_map : (q.map (algebraMap ℝ ℂ)).natDegree < deg + 1 :=
            Nat.lt_succ_of_le Polynomial.natDegree_map_le
          rw [Polynomial.eval_eq_sum_range' hdeg_map, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hi_le : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hRi : (R n : ℂ) ^ deg = (R n : ℂ) ^ i * (R n : ℂ) ^ (deg - i) := by
            rw [← pow_add, Nat.add_sub_of_le hi_le]
          have hRne : (R n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
          have hRine : (R n : ℂ) ^ i ≠ 0 := pow_ne_zero i hRne
          have hRdegne : (R n : ℂ) ^ deg ≠ 0 := pow_ne_zero deg hRne
          rw [Polynomial.coeff_map, Complex.coe_algebraMap]
          have hinvRdeg : (invRdeg n : ℂ) = ((R n : ℂ) ^ deg)⁻¹ := by
            dsimp only [invRdeg]
            rw [Complex.ofReal_inv, Complex.ofReal_pow]
          have hzpow : (z n) ^ i =
              (R n : ℂ) ^ i * Complex.exp (((i : ℂ) * (θ : ℂ)) * Complex.I) := by
            dsimp only [z]
            rw [mul_pow, ← Complex.exp_nat_mul]
            congr 2
            ring
          rw [hinvRdeg, hzpow, hRi, mul_inv]
          calc (((R n : ℂ) ^ i)⁻¹ * ((R n : ℂ) ^ (deg - i))⁻¹) *
                ((q.coeff i : ℂ) * ((R n : ℂ) ^ i *
                  Complex.exp (((i : ℂ) * (θ : ℂ)) * Complex.I)))
              = (q.coeff i : ℂ) * ((R n : ℂ) ^ (deg - i))⁻¹ *
                  Complex.exp (((i : ℂ) * (θ : ℂ)) * Complex.I) := by
                field_simp [hRine, pow_ne_zero (deg - i) hRne]
            _ = (q.coeff i : ℂ) * (((R n : ℂ)⁻¹) ^ (deg - i)) *
                  Complex.exp (((i : ℂ) * (θ : ℂ)) * Complex.I) := by
                rw [← inv_pow]
        simp_rw [hrew]
        have hterm : ∀ i ∈ Finset.range (deg + 1),
            Tendsto (fun n => (q.coeff i : ℂ) * (((R n : ℂ)⁻¹) ^ (deg - i)) *
                Complex.exp (((i : ℂ) * (θ : ℂ)) * Complex.I))
              atTop (𝓝 (if i = deg then
                (q.leadingCoeff : ℂ) *
                  Complex.exp (((deg : ℂ) * (θ : ℂ)) * Complex.I) else 0)) := by
          intro i hi
          by_cases hid : i = deg
          · subst hid
            simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one]
            exact tendsto_const_nhds
          · simp only [hid, ↓reduceIte]
            have hi_lt : i < deg := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hid
            have hk_pos : 0 < deg - i := Nat.sub_pos_of_lt hi_lt
            have hinv : Tendsto (fun n : ℕ => (R n : ℂ)⁻¹) atTop (𝓝 0) := by
              have hr1 : Tendsto (fun n : ℕ => (R n)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
              simpa [Function.comp_def] using
                Complex.continuous_ofReal.continuousAt.tendsto.comp hr1
            have hpow0 : Tendsto (fun n : ℕ => ((R n : ℂ)⁻¹) ^ (deg - i)) atTop (𝓝 0) := by
              simpa [zero_pow hk_pos.ne'] using hinv.pow (deg - i)
            have hmul0 := (hpow0.const_mul (q.coeff i : ℂ)).mul_const
              (Complex.exp (((i : ℂ) * (θ : ℂ)) * Complex.I))
            simpa using hmul0
        have hsum_tend := tendsto_finsetSum (Finset.range (deg + 1)) hterm
        simpa [Finset.mem_range] using hsum_tend
      have hrem_tend : Tendsto (fun n => (invRdeg n : ℂ) *
            ∑ r ∈ S, (w r : ℂ) / (z n - (r : ℂ)))
          atTop (𝓝 0) := by
        rw [show (0 : ℂ) = 0 * ∑ r ∈ S, (0 : ℂ) by simp]
        have hinv_deg : Tendsto (fun n : ℕ => (invRdeg n : ℂ)) atTop (𝓝 0) := by
          have hr1 : Tendsto invRdeg atTop (𝓝 0) := by
            have h1 : Tendsto (fun n : ℕ => (R n)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
            simpa [invRdeg, inv_pow, zero_pow (by omega : deg ≠ 0)] using h1.pow deg
          simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr1
        apply hinv_deg.mul
        apply tendsto_finsetSum
        intro r _
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hR_sub : Tendsto (fun n : ℕ => R n - |r|) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => -|r|) atTop (𝓝 (-|r|)))
        have hnorm : Tendsto (fun n : ℕ => ‖(w r : ℂ)‖ / (R n - |r|)) atTop (𝓝 0) :=
          Tendsto.const_div_atTop hR_sub ‖(w r : ℂ)‖
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
          (Eventually.of_forall fun _ => norm_nonneg _) ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil |r| + 1)] with n hn
        have hR_gt : |r| < R n := by
          have hceil : |r| ≤ Nat.ceil |r| := Nat.le_ceil _
          have hnat : (Nat.ceil |r| + 1 : ℝ) ≤ (n + 1 : ℕ) := by
            exact_mod_cast Nat.le_succ_of_le hn
          dsimp only [R]; linarith
        have hzn_norm : ‖z n‖ = R n := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hlow : R n - |r| ≤ ‖z n - (r : ℂ)‖ := by
          have h1 : ‖z n‖ - ‖(r : ℂ)‖ ≤ ‖z n - (r : ℂ)‖ := norm_sub_norm_le _ _
          simpa [hzn_norm, Complex.norm_real] using h1
        rw [norm_div]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hR_gt) hlow
      have htot_tend : Tendsto (fun n => (invRdeg n : ℂ) *
            ((a.map (algebraMap ℝ ℂ)).eval (z n) / (b.map (algebraMap ℝ ℂ)).eval (z n)))
          atTop (𝓝 (q.leadingCoeff * Complex.exp (((deg : ℂ) * (θ : ℂ)) * Complex.I))) := by
        have hadd := hpoly_tend.add hrem_tend
        simp only [add_zero] at hadd
        refine hadd.congr fun n => ?_
        rw [hrat_c (z n) (hz_not_S n), mul_add]
      have him_ev : ∀ n : ℕ, ((invRdeg n : ℂ) *
          ((a.map (algebraMap ℝ ℂ)).eval (z n) / (b.map (algebraMap ℝ ℂ)).eval (z n))).im ≤ 0 := by
        intro n
        have h1 := him (z n) (hz_im_pos n)
        have hpos : (0 : ℝ) ≤ invRdeg n := by dsimp only [invRdeg]; positivity
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hpos h1
      exact le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp htot_tend)
        (Eventually.of_forall him_ev)
    have hθ₁_pos : 0 < Real.sin (Real.pi / (2 * deg)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have : 1 < (2 * deg : ℝ) := by norm_cast; omega
        exact div_lt_self Real.pi_pos this
    have hθ₂_pos : 0 < Real.sin (3 * Real.pi / (2 * deg)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · have : (3 : ℝ) < 2 * deg := by norm_cast; omega
        calc 3 * Real.pi / (2 * deg) < (2 * deg) * Real.pi / (2 * deg) := by gcongr
          _ = Real.pi := mul_div_cancel_left₀ Real.pi (by positivity)
    have h1 := hq_lim (Real.pi / (2 * deg)) hθ₁_pos
    have h2 := hq_lim (3 * Real.pi / (2 * deg)) hθ₂_pos
    have hexp1 : Complex.exp (((deg : ℂ) * ((Real.pi / (2 * deg) : ℝ) : ℂ)) * Complex.I) =
        Complex.I := by
      have hd0 : (deg : ℝ) ≠ 0 := hdeg_pos.ne'
      have hsub : (deg : ℝ) * (Real.pi / (2 * deg)) = Real.pi / 2 := by field_simp [hd0]
      have harg : ((deg : ℂ) * ((Real.pi / (2 * deg) : ℝ) : ℂ)) * Complex.I =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hsub]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hexp2 : Complex.exp (((deg : ℂ) * ((3 * Real.pi / (2 * deg) : ℝ) : ℂ)) * Complex.I) =
        -Complex.I := by
      have hd0 : (deg : ℝ) ≠ 0 := hdeg_pos.ne'
      have hsub : (deg : ℝ) * (3 * Real.pi / (2 * deg)) = 3 * Real.pi / 2 := by field_simp [hd0]
      have harg : ((deg : ℂ) * ((3 * Real.pi / (2 * deg) : ℝ) : ℂ)) * Complex.I =
          ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, hsub]
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
        have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
        have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
      rw [hcos, hsin]
      simp
    rw [hexp1] at h1
    rw [hexp2] at h2
    simp only [Complex.mul_I_im, Complex.ofReal_re] at h1
    simp only [mul_neg, Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re] at h2
    exact hqlc_ne (by linarith)
  have hq_eq : q = Polynomial.C (q.coeff 0) + Polynomial.C (q.coeff 1) * Polynomial.X := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have h0 : q.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h0]
  have hq_c1_nonpos : q.coeff 1 ≤ 0 := by
    let R : ℕ → ℝ := fun n => (n + 1 : ℕ)
    let invR : ℕ → ℝ := fun n => (R n)⁻¹
    let z : ℕ → ℂ := fun n => (R n : ℂ) * Complex.I
    have hz_im : ∀ n, 0 < (z n).im := fun n => by
      dsimp only [z]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith [show (0 : ℝ) < R n by dsimp only [R]; positivity]
    have hz_not_S : ∀ n, ∀ r ∈ S, z n ≠ (r : ℂ) := fun n r _ hzr => by
      have him0 := congrArg Complex.im hzr
      simp only [Complex.ofReal_im] at him0
      linarith [hz_im n]
    have hpoly_tend : Tendsto (fun n => (invR n : ℂ) * (q.map (algebraMap ℝ ℂ)).eval (z n))
        atTop (𝓝 ((q.coeff 1 : ℂ) * Complex.I)) := by
      have hrew : ∀ n, (invR n : ℂ) * (q.map (algebraMap ℝ ℂ)).eval (z n) =
          (invR n : ℂ) * (q.coeff 0 : ℂ) + (q.coeff 1 : ℂ) * Complex.I := by
        intro n
        have hRne : (R n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp only [R]; positivity)
        have hinvR : (invR n : ℂ) = (R n : ℂ)⁻¹ := Complex.ofReal_inv (R n)
        conv_lhs => rw [hq_eq]
        simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, z,
          Complex.coe_algebraMap, hinvR]
        field_simp [hRne]
      simp_rw [hrew]
      have hinv : Tendsto (fun n : ℕ => (invR n : ℂ)) atTop (𝓝 0) := by
        have hr1 : Tendsto invR atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr1
      simpa using (hinv.mul_const (q.coeff 0 : ℂ)).add_const ((q.coeff 1 : ℂ) * Complex.I)
    have hrem_tend : Tendsto (fun n => (invR n : ℂ) *
          ∑ r ∈ S, (w r : ℂ) / (z n - (r : ℂ)))
        atTop (𝓝 0) := by
      rw [show (0 : ℂ) = 0 * ∑ r ∈ S, (0 : ℂ) by simp]
      have hinv : Tendsto (fun n : ℕ => (invR n : ℂ)) atTop (𝓝 0) := by
        have hr1 : Tendsto invR atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr1
      apply hinv.mul
      apply tendsto_finsetSum
      intro r _
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hR_sub : Tendsto (fun n : ℕ => R n - |r|) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => -|r|) atTop (𝓝 (-|r|)))
      have hnorm : Tendsto (fun n : ℕ => ‖(w r : ℂ)‖ / (R n - |r|)) atTop (𝓝 0) :=
        Tendsto.const_div_atTop hR_sub ‖(w r : ℂ)‖
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil |r| + 1)] with n hn
      have hR_gt : |r| < R n := by
        have hceil : |r| ≤ Nat.ceil |r| := Nat.le_ceil _
        have hnat : (Nat.ceil |r| + 1 : ℝ) ≤ (n + 1 : ℕ) := by
          exact_mod_cast Nat.le_succ_of_le hn
        dsimp only [R]; linarith
      have hzn_norm : ‖z n‖ = R n := by
        simp [z, Complex.norm_real, Real.norm_of_nonneg (by dsimp only [R]; positivity : 0 ≤ R n)]
      have hlow : R n - |r| ≤ ‖z n - (r : ℂ)‖ := by
        have h1 : ‖z n‖ - ‖(r : ℂ)‖ ≤ ‖z n - (r : ℂ)‖ := norm_sub_norm_le _ _
        simpa [hzn_norm, Complex.norm_real] using h1
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hR_gt) hlow
    have htot_tend : Tendsto (fun n => (invR n : ℂ) *
          ((a.map (algebraMap ℝ ℂ)).eval (z n) / (b.map (algebraMap ℝ ℂ)).eval (z n)))
        atTop (𝓝 ((q.coeff 1 : ℂ) * Complex.I)) := by
      have hadd := hpoly_tend.add hrem_tend
      simp only [add_zero] at hadd
      refine hadd.congr fun n => ?_
      rw [hrat_c (z n) (hz_not_S n), mul_add]
    have him_ev : ∀ n : ℕ, ((invR n : ℂ) *
        ((a.map (algebraMap ℝ ℂ)).eval (z n) / (b.map (algebraMap ℝ ℂ)).eval (z n))).im ≤ 0 := by
      intro n
      have h1 := him (z n) (hz_im n)
      have hnn : (0 : ℝ) ≤ invR n := inv_nonneg.mpr (by dsimp only [R]; positivity)
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hnn h1
    have hlim_im := le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp htot_tend)
      (Eventually.of_forall him_ev)
    simpa using hlim_im
  refine ⟨q.coeff 0, -(q.coeff 1), S, w, neg_nonneg.mpr hq_c1_nonpos, ?_, ?_⟩
  · intro r hr
    exact ⟨Multiset.mem_toFinset.mp hr, hw_nonneg r hr⟩
  · intro t htS
    have htc := hrat_c (t : ℂ) (fun r hr h => htS (by
      have : t = r := Complex.ofReal_injective h
      subst this; exact hr))
    rw [eval_map_ofReal a t, eval_map_ofReal b t, eval_map_ofReal q t] at htc
    have hdiv_rew : ((a.eval t : ℝ) : ℂ) / ((b.eval t : ℝ) : ℂ) =
        ((a.eval t / b.eval t : ℝ) : ℂ) := by push_cast; rfl
    have hsum_rew : ∑ r ∈ S, (w r : ℂ) / ((t : ℂ) - (r : ℂ)) =
        ((∑ r ∈ S, w r / (t - r) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hdiv_rew, hsum_rew, ← Complex.ofReal_add] at htc
    have hreal := Complex.ofReal_injective htc
    rw [hreal]
    conv_lhs => rw [hq_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    ring

/-- If a multivariate polynomial over `ℝ` vanishes on a positive orthant box `∀ k, v k ≤ u k`,
then it is identically zero. -/
theorem eq_zero_of_eval_eq_zero_box {σ : Type*}
    (R : MvPolynomial σ ℝ) (v : σ → ℝ)
    (hzero : ∀ u : σ → ℝ, (∀ k, v k ≤ u k) → MvPolynomial.eval u R = 0) :
    R = 0 := by
  classical
  have hgen : ∀ (T : Finset σ) (u : σ → ℝ), (∀ k ∉ T, v k ≤ u k) → MvPolynomial.eval u R = 0 := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro u hu
      exact hzero u fun k => hu k (Finset.notMem_empty k)
    | @insert a s has ih =>
      intro u hu
      let p : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
        (fun k => if k = a then Polynomial.X else Polynomial.C (u k)) R
      have hp_eval : ∀ t : ℝ, p.eval t = MvPolynomial.eval (Function.update u a t) R := by
        intro t
        have h : ∀ R' : MvPolynomial σ ℝ,
            (MvPolynomial.eval₂Hom Polynomial.C
              (fun k => if k = a then Polynomial.X else Polynomial.C (u k)) R').eval t =
              MvPolynomial.eval (Function.update u a t) R' := by
          intro R'
          induction R' using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ h1 h2 =>
            simp only [map_add, Polynomial.eval_add] at h1 h2 ⊢
            rw [h1, h2]
          | mul_X p₁ k h1 =>
            rw [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, h1, map_mul,
              MvPolynomial.eval_X]
            by_cases hk : k = a
            · subst hk; simp
            · simp [hk]
        exact h R
      have hp_roots : ∀ t : ℝ, v a ≤ t → p.eval t = 0 := by
        intro t ht
        rw [hp_eval]
        apply ih
        intro k hk
        by_cases hka : k = a
        · subst hka; rw [Function.update_self]; exact ht
        · rw [Function.update_of_ne hka]
          exact hu k (by simp [Finset.mem_insert, hka, hk])
      have hp0 : p = 0 := by
        by_contra hne
        let big : ℝ := max (v a) (1 + ∑ r ∈ p.roots.toFinset, |r|)
        have hbig_ge : v a ≤ big := le_max_left _ _
        have hbig_root : big ∈ p.roots := (Polynomial.mem_roots hne).mpr (hp_roots big hbig_ge)
        have hbig_mem : big ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr hbig_root
        have hle_abs : big ≤ ∑ r ∈ p.roots.toFinset, |r| :=
          (le_abs_self big).trans (Finset.single_le_sum (fun r _ => abs_nonneg r) hbig_mem)
        have hlt : ∑ r ∈ p.roots.toFinset, |r| < big :=
          (lt_one_add _).trans_le (le_max_right _ _)
        linarith
      have hfin := hp_eval (u a)
      rw [hp0, Polynomial.eval_zero, Function.update_eq_self] at hfin
      exact hfin.symm
  apply MvPolynomial.funext
  intro u₀
  let u : σ → ℝ := fun k => if k ∈ R.vars then u₀ k else v k
  have hu : MvPolynomial.eval u R = 0 := by
    apply hgen R.vars u
    intro k hk
    simp [u, hk]
  have heq : MvPolynomial.eval u₀ R = MvPolynomial.eval u R := by
    conv_lhs => rw [R.as_sum]
    conv_rhs => rw [R.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    apply Finset.sum_congr rfl
    intro m hm
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    have hkR : k ∈ R.vars := (MvPolynomial.mem_vars_iff_mem_support k).mpr ⟨m, hm, hk⟩
    simp [u, hkR]
  exact heq.trans hu

/-- Logarithmic derivative of a split polynomial: `p'(x) / p(x) = ∑_{r ∈ roots p} 1 / (x - r)`. -/
theorem deriv_div_eq_sum_inv {p : Polynomial ℝ} (hp : p.Splits) (x : ℝ)
    (hx : p.eval x ≠ 0) :
    p.derivative.eval x / p.eval x = (p.roots.map fun r => (x - r)⁻¹).sum := by
  have hgen : ∀ (s : Multiset ℝ), (∀ r ∈ s, x - r ≠ 0) →
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval x =
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval x *
        (s.map fun r => (x - r)⁻¹).sum := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      intro hne
      have ha : x - a ≠ 0 := hne a (Multiset.mem_cons_self _ _)
      have hs : ∀ r ∈ s, x - r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
        Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [ih hs]
      field_simp [ha]
  have hp0 : p ≠ 0 := fun h0 => hx (by rw [h0, Polynomial.eval_zero])
  have hne : ∀ r ∈ p.roots, x - r ≠ 0 := fun r hr hsub => by
    have hxr : x = r := sub_eq_zero.mp hsub
    subst hxr
    exact hx ((Polynomial.mem_roots hp0).mp hr)
  have h1 : p.derivative.eval x = p.leadingCoeff *
      (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval x := by
    conv_lhs => rw [hp.eq_prod_roots]
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  have h2 : p.eval x =
      p.leadingCoeff * (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval x := by
    conv_lhs => rw [hp.eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hprod_ne : (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval x ≠ 0 := by
    intro h0
    rw [h2, h0, mul_zero] at hx
    exact hx rfl
  rw [h1, hgen p.roots hne, h2]
  field_simp [hlc, hprod_ne]

/-- Second-derivative identity of a split polynomial:
`p''(x) / p(x) = (p'(x) / p(x)) ^ 2 - ∑_{r ∈ roots p} (x - r)⁻²`. -/
theorem deriv2_div_eq {p : Polynomial ℝ} (hp : p.Splits) (x : ℝ)
    (hx : p.eval x ≠ 0) :
    p.derivative.derivative.eval x / p.eval x =
      (p.derivative.eval x / p.eval x) ^ 2 - (p.roots.map fun r => (x - r)⁻¹ ^ 2).sum := by
  have h1_mult : ∀ (u : Multiset ℝ), (∀ r ∈ u, x - r ≠ 0) →
      (u.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.eval x =
      (u.map fun r => Polynomial.X - Polynomial.C r).prod.eval x *
        (u.map fun r => (x - r)⁻¹).sum := by
    intro u
    induction u using Multiset.induction with
    | empty => simp
    | cons b t ih' =>
      intro ht_all
      have hb : x - b ≠ 0 := ht_all b (Multiset.mem_cons_self _ _)
      have ht : ∀ r ∈ t, x - r ≠ 0 := fun r hr => ht_all r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
        Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [ih' ht]
      field_simp [hb]
  have hgen : ∀ (s : Multiset ℝ), (∀ r ∈ s, x - r ≠ 0) →
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.derivative.eval x =
      (s.map fun r => Polynomial.X - Polynomial.C r).prod.eval x *
        ((s.map fun r => (x - r)⁻¹).sum ^ 2 - (s.map fun r => (x - r)⁻¹ ^ 2).sum) := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      intro hne
      have ha : x - a ≠ 0 := hne a (Multiset.mem_cons_self _ _)
      have hs : ∀ r ∈ s, x - r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
      have h1_s := h1_mult s hs
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
        Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.derivative_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [h1_s, ih hs]
      field_simp [ha]
      ring
  have hp0 : p ≠ 0 := fun h0 => hx (by rw [h0, Polynomial.eval_zero])
  have hne : ∀ r ∈ p.roots, x - r ≠ 0 := fun r hr hsub => by
    have hxr : x = r := sub_eq_zero.mp hsub
    subst hxr
    exact hx ((Polynomial.mem_roots hp0).mp hr)
  have h1 : p.derivative.derivative.eval x = p.leadingCoeff *
      (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.derivative.derivative.eval x := by
    conv_lhs => rw [hp.eq_prod_roots]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C]
  have h2 : p.eval x =
      p.leadingCoeff * (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval x := by
    conv_lhs => rw [hp.eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hprod_ne : (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.eval x ≠ 0 := by
    intro h0
    rw [h2, h0, mul_zero] at hx
    exact hx rfl
  rw [deriv_div_eq_sum_inv hp x hx, h1, hgen p.roots hne, h2]
  field_simp [hlc, hprod_ne]

end

end CslibFrontier
