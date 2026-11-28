/-
Copyright (c) 2026 The PanMath contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PanMath contributors
-/
module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.Basic

/-!
# Univariate Root Bounds, Polynomial Hurwitz Limits, and Binary Interlacing

This module provides univariate polynomial root-localization primitives for real-rooted
polynomial families under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. A characterization of real-rootedness via complex roots
   (`splits_real_iff_forall_complex_im_zero`).
2. An elementary polynomial Hurwitz theorem showing closedness of lower-half-plane root
   localization under degree-bounded coefficientwise limits
   (`eval_ne_zero_of_tendsto_im_nonpos`).
3. The binary interlacing maximum-root bound for monic real-rooted convex pencils
   (`exists_roots_le_of_convex_splits`).

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.splits_real_iff_forall_complex_im_zero`:
  a nonzero real polynomial splits over `ℝ` iff every complex root has imaginary part `0`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.eval_ne_zero_of_tendsto_im_nonpos`:
  degree-bounded coefficientwise limits of complex polynomials with roots in `{Im ≤ 0}`
  have no root in `{Im > 0}`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.exists_roots_le_of_convex_splits`:
  if every convex combination of monic degree-`d` real polynomials `p₀, p₁` splits over `ℝ`
  and `(1/2) • p₀ + (1/2) • p₁` has all roots `≤ M`, then at least one of `p₀, p₁` has all
  roots `≤ M`.
-/

public section

open Filter Finset Polynomial Topology
open scoped BigOperators

namespace CslibFrontier.Foundations.LinearAlgebra.Matrix

section UnivariateInterlacing

private lemma complex_norm_root_le_one_add_sum_coeff {p : Polynomial ℂ} (hp : p.Monic)
    {r : ℂ} (hr : p.IsRoot r) :
    ‖r‖ ≤ 1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  by_cases h1 : ‖r‖ ≤ 1
  · exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  · push Not at h1
    have hd : 0 < p.natDegree := by
      by_contra h0
      have hp1 : p = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero hp (Nat.eq_zero_of_not_pos h0)
      rw [Polynomial.IsRoot, hp1, Polynomial.eval_one] at hr
      exact one_ne_zero hr
    have heval : p.eval r =
        r ^ p.natDegree + ∑ k ∈ Finset.range p.natDegree, p.coeff k * r ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
        add_comm]
    have hpow : r ^ p.natDegree = -(∑ k ∈ Finset.range p.natDegree, p.coeff k * r ^ k) := by
      rw [Polynomial.IsRoot] at hr
      linear_combination hr - heval
    have hnorm : ‖r‖ ^ p.natDegree ≤
        (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖r‖ ^ (p.natDegree - 1) := by
      calc ‖r‖ ^ p.natDegree = ‖r ^ p.natDegree‖ := (norm_pow r _).symm
        _ = ‖∑ k ∈ Finset.range p.natDegree, p.coeff k * r ^ k‖ := by rw [hpow, norm_neg]
        _ ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k * r ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖r‖ ^ (p.natDegree - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ h1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)))
              (norm_nonneg _)
        _ = (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖r‖ ^ (p.natDegree - 1) :=
            (Finset.sum_mul _ _ _).symm
    have hrpos : 0 < ‖r‖ ^ (p.natDegree - 1) := pow_pos (by linarith) _
    have hsplit : ‖r‖ ^ p.natDegree = ‖r‖ * ‖r‖ ^ (p.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hd]
    rw [hsplit] at hnorm
    linarith [le_of_mul_le_mul_right hnorm hrpos]

private lemma eval_pos_of_monic_splits_all_lt {p : Polynomial ℝ} (hp : p.Monic) (hs : p.Splits)
    {M : ℝ} (hM : ∀ r ∈ p.roots, r ≤ M) {x : ℝ} (hx : M < x) :
    0 < p.eval x := by
  rw [hs.eval_eq_prod_roots_of_monic hp]
  refine Multiset.prod_pos fun y hy ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  linarith [hM r hr]

/-- A nonzero real polynomial splits over `ℝ` iff all of its complex roots are real. -/
theorem splits_real_iff_forall_complex_im_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    p.Splits ↔ ∀ w : ℂ, (p.map (algebraMap ℝ ℂ)).eval w = 0 → w.im = 0 := by
  have hpC : p.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦
    hp (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0))
  constructor
  · intro hs w hw
    have hmem : w ∈ (p.map (algebraMap ℝ ℂ)).roots := (Polynomial.mem_roots hpC).mpr hw
    rw [hs.roots_map_of_injective Complex.ofReal_injective] at hmem
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hmem
    simp
  · intro h
    have hsC : (p.map (algebraMap ℝ ℂ)).Splits := IsAlgClosed.splits _
    let m : Multiset ℝ := (p.map (algebraMap ℝ ℂ)).roots.map Complex.re
    have hmap_m : m.map (algebraMap ℝ ℂ) = (p.map (algebraMap ℝ ℂ)).roots := by
      dsimp only [m]
      rw [Multiset.map_map]
      refine (Multiset.map_congr rfl fun w hw ↦ ?_).trans (Multiset.map_id _)
      have hw0 : (p.map (algebraMap ℝ ℂ)).eval w = 0 := (Polynomial.mem_roots hpC).mp hw
      exact Complex.ext rfl (by simpa using (h w hw0).symm)
    have hp_eq : p = Polynomial.C p.leadingCoeff *
        (m.map (fun r : ℝ ↦ Polynomial.X - Polynomial.C r)).prod := by
      apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      have heqC := hsC.eq_prod_roots
      have hlead : (p.map (algebraMap ℝ ℂ)).leadingCoeff = algebraMap ℝ ℂ p.leadingCoeff := by
        rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective]
      rw [hlead, ← hmap_m, Multiset.map_map] at heqC
      rw [heqC, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
        Multiset.map_map]
      congr 2
      dsimp only [m]
      rw [Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun r _ ↦ by simp [Function.comp_def]
    rw [hp_eq]
    have hprod_splits :
        ∀ s : Multiset ℝ, (s.map (fun r : ℝ ↦ Polynomial.X - Polynomial.C r)).prod.Splits := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact (Polynomial.Splits.X_sub_C r).mul ih
    exact Polynomial.Splits.mul (Polynomial.Splits.C _) (hprod_splits m)

private lemma list_map_prod_eq_fin_prod {α β : Type*} [CommMonoid β] (l : List α) (f : α → β) :
    (l.map f).prod = ∏ j : Fin l.length, f (l.get j) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ fun j : Fin (l.length + 1) ↦ f ((a :: l).get j)).symm

/-- Elementary polynomial Hurwitz theorem: if degree-bounded nonzero complex polynomials `p n`
have all roots in `{Im ≤ 0}` and converge coefficientwise to a nonzero polynomial `q`, then `q`
has no root in `{Im > 0}`. -/
theorem eval_ne_zero_of_tendsto_im_nonpos {M : ℕ} {p : ℕ → Polynomial ℂ} {q : Polynomial ℂ}
    (_hp_ne : ∀ n, p n ≠ 0) (hp_deg : ∀ n, (p n).natDegree ≤ M)
    (hq_ne : q ≠ 0) (hq_deg : q.natDegree ≤ M)
    (htend : ∀ k, Tendsto (fun n ↦ (p n).coeff k) atTop (𝓝 (q.coeff k)))
    (him : ∀ n, ∀ r ∈ (p n).roots, r.im ≤ 0)
    {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    q.eval w₀ ≠ 0 := by
  classical
  let R : ℝ := 2 * (‖w₀‖ + 1)
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let sm : ℕ → Multiset ℂ := fun n ↦ (p n).roots.filter (fun r ↦ ‖r‖ ≤ R)
  let lg : ℕ → Multiset ℂ := fun n ↦ (p n).roots.filter (fun r ↦ ¬ ‖r‖ ≤ R)
  have hcard_sum : ∀ n, (sm n).card + (lg n).card = (p n).natDegree := fun n ↦ by
    rw [← Multiset.card_add, Multiset.filter_add_not,
      (IsAlgClosed.splits (p n)).natDegree_eq_card_roots]
  have hpair_lt : ∀ n, (sm n).card < M + 1 ∧ (lg n).card < M + 1 := fun n ↦ by
    have hsum := hcard_sum n
    have hle := hp_deg n
    omega
  let pair : ℕ → Fin (M + 1) × Fin (M + 1) :=
    fun n ↦ (⟨(sm n).card, (hpair_lt n).1⟩, ⟨(lg n).card, (hpair_lt n).2⟩)
  obtain ⟨ab, hab_inf⟩ := Finite.exists_infinite_fiber pair
  let a : ℕ := ab.1.1
  let b : ℕ := ab.2.1
  have hab_freq : ∃ᶠ n in atTop, pair n = ab := by
    rw [Filter.frequently_atTop]
    intro N
    have hinf_set : {n : ℕ | pair n = ab}.Infinite := Set.infinite_coe_iff.mp hab_inf
    obtain ⟨n, hn_mem, hn_not⟩ := hinf_set.exists_notMem_finite (Finset.range N).finite_toSet
    exact ⟨n, not_lt.mp (Finset.mem_range.not.mp hn_not), hn_mem⟩
  obtain ⟨ψ, hψ_mono, hψ_eq⟩ := extraction_of_frequently_atTop hab_freq
  have hsm_card : ∀ n, (sm (ψ n)).card = a := fun n ↦ congrArg (fun x ↦ x.1.1) (hψ_eq n)
  have hlg_card : ∀ n, (lg (ψ n)).card = b := fun n ↦ congrArg (fun x ↦ x.2.1) (hψ_eq n)
  let rSeq : ℕ → Fin a → ℂ := fun n j ↦
    ((sm (ψ n)).toList).get (Fin.cast (by simp [hsm_card n]) j)
  let uSeq : ℕ → Fin b → ℂ := fun n j ↦
    (((lg (ψ n)).toList).get (Fin.cast (by simp [hlg_card n]) j))⁻¹
  have hr_mem : ∀ n j, rSeq n j ∈ sm (ψ n) := fun n j ↦
    Multiset.mem_toList.mp (List.get_mem _ _)
  have hu_mem : ∀ (n : ℕ) (j : Fin b),
      ((lg (ψ n)).toList).get (Fin.cast (by simp [hlg_card n]) j) ∈ lg (ψ n) :=
    fun n j ↦ Multiset.mem_toList.mp (List.get_mem _ _)
  have hr_bdd : ∀ n, rSeq n ∈ Metric.closedBall (0 : Fin a → ℂ) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
    intro j
    exact (Multiset.mem_filter.mp (hr_mem n j)).2
  have hu_bdd : ∀ n, uSeq n ∈ Metric.closedBall (0 : Fin b → ℂ) R⁻¹ := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hR_pos.le)]
    intro j
    have hgt : R < ‖((lg (ψ n)).toList).get (Fin.cast (by simp [hlg_card n]) j)‖ :=
      lt_of_not_ge (Multiset.mem_filter.mp (hu_mem n j)).2
    dsimp only [uSeq]
    rw [norm_inv]
    exact (inv_strictAnti₀ hR_pos hgt).le
  let pairSeq : ℕ → (Fin a → ℂ) × (Fin b → ℂ) := fun n ↦ (rSeq n, uSeq n)
  have hpair_mem : ∀ n, pairSeq n ∈
      Metric.closedBall (0 : Fin a → ℂ) R ×ˢ Metric.closedBall (0 : Fin b → ℂ) R⁻¹ :=
    fun n ↦ ⟨hr_bdd n, hu_bdd n⟩
  obtain ⟨⟨rLim, uLim⟩, ⟨_, huLim_mem⟩, φ, hφ_mono, hpair_tend⟩ :=
    ((isCompact_closedBall (0 : Fin a → ℂ) R).prod
      (isCompact_closedBall (0 : Fin b → ℂ) R⁻¹)).tendsto_subseq hpair_mem
  have hr_tend : Tendsto (fun n ↦ rSeq (φ n)) atTop (𝓝 rLim) :=
    continuous_fst.continuousAt.tendsto.comp hpair_tend
  have hu_tend : Tendsto (fun n ↦ uSeq (φ n)) atTop (𝓝 uLim) :=
    continuous_snd.continuousAt.tendsto.comp hpair_tend
  let G : ℂ → ℂ := fun w ↦ (∏ j : Fin a, (w - rLim j)) * (∏ l : Fin b, (1 - uLim l * w))
  let Gn : ℕ → ℂ → ℂ := fun n w ↦
    (∏ j : Fin a, (w - rSeq (φ n) j)) * (∏ l : Fin b, (1 - uSeq (φ n) l * w))
  have hG_tend : ∀ w : ℂ, Tendsto (fun n ↦ Gn n w) atTop (𝓝 (G w)) := fun w ↦
    (tendsto_finsetProd _ fun j _ ↦ tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hr_tend) j)).mul
      (tendsto_finsetProd _ fun l _ ↦
        tendsto_const_nhds.sub (((tendsto_pi_nhds.mp hu_tend) l).mul_const w))
  have hfactor : ∀ n, ∃ C : ℂ, ∀ w : ℂ, (p (ψ (φ n))).eval w = C * Gn n w := by
    intro n
    set k := ψ (φ n)
    have hsplit : (p k).roots = sm k + lg k := (Multiset.filter_add_not _ _).symm
    let C : ℂ := (p k).leadingCoeff * ((lg k).map fun r ↦ -r).prod
    refine ⟨C, fun w ↦ ?_⟩
    rw [(IsAlgClosed.splits (p k)).eval_eq_prod_roots, hsplit, Multiset.map_add,
      Multiset.prod_add]
    have hsm_prod : ((sm k).map (w - ·)).prod = ∏ j : Fin a, (w - rSeq (φ n) j) := by
      have hlist : sm k = ((sm k).toList : Multiset ℂ) := (Multiset.coe_toList _).symm
      rw [hlist, Multiset.map_coe, Multiset.prod_coe, list_map_prod_eq_fin_prod]
      exact Finset.prod_bij (fun j _ ↦ Fin.cast (by simp [k, hsm_card (φ n)]) j)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
        (fun j _ ↦ ⟨Fin.cast (by simp [k, hsm_card (φ n)]) j, Finset.mem_univ _, by ext; simp⟩)
        (fun _ _ ↦ rfl)
    have hlg_prod : ((lg k).map (w - ·)).prod =
        ((lg k).map fun r ↦ -r).prod * ∏ l : Fin b, (1 - uSeq (φ n) l * w) := by
      have hlist : lg k = ((lg k).toList : Multiset ℂ) := (Multiset.coe_toList _).symm
      rw [hlist, Multiset.map_coe, Multiset.prod_coe, Multiset.map_coe, Multiset.prod_coe,
        list_map_prod_eq_fin_prod, list_map_prod_eq_fin_prod]
      have hbij : ∏ l : Fin b, (1 - uSeq (φ n) l * w) =
          ∏ l : Fin (lg k).toList.length, (1 - ((lg k).toList.get l)⁻¹ * w) := by
        exact Finset.prod_bij (fun l _ ↦ Fin.cast (by simp [k, hlg_card (φ n)]) l)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
          (fun l _ ↦ ⟨Fin.cast (by simp [k, hlg_card (φ n)]) l, Finset.mem_univ _, by ext; simp⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      set r := (lg k).toList.get l
      have hr_ne : r ≠ 0 := by
        intro hr0
        have hr_mem_lg : r ∈ lg k := Multiset.mem_toList.mp (List.get_mem _ _)
        have hgt : R < ‖r‖ := lt_of_not_ge (Multiset.mem_filter.mp hr_mem_lg).2
        rw [hr0, norm_zero] at hgt
        linarith
      field_simp [hr_ne]
      ring
    rw [hsm_prod, hlg_prod]
    dsimp only [C, Gn]
    ring
  choose Cseq hCseq using hfactor
  let Gpoly : Polynomial ℂ :=
    (∏ j : Fin a, (Polynomial.X - Polynomial.C (rLim j))) *
      (∏ l : Fin b, (1 - Polynomial.C (uLim l) * Polynomial.X))
  have hGpoly_eval : ∀ w, Gpoly.eval w = G w := fun w ↦ by
    simp [Gpoly, G, Polynomial.eval_prod]
  have hGpoly_ne : Gpoly ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun l _ h0 ↦ ?_)
    have h1 := congrArg (Polynomial.eval 0) h0
    simp at h1
  have hprod_ne : q * Gpoly ≠ 0 := mul_ne_zero hq_ne hGpoly_ne
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : ℂ, q.eval w₁ ≠ 0 ∧ G w₁ ≠ 0 := by
    have hfin : ((q * Gpoly).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    obtain ⟨w₁, -, hw₁⟩ := Set.infinite_univ.exists_notMem_finite hfin
    have hne0 : (q * Gpoly).eval w₁ ≠ 0 := fun h0 ↦
      hw₁ (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr h0)))
    rw [Polynomial.eval_mul, hGpoly_eval] at hne0
    exact ⟨w₁, left_ne_zero_of_mul hne0, right_ne_zero_of_mul hne0⟩
  have hp_eval_tend : ∀ w : ℂ, Tendsto (fun n ↦ (p (ψ (φ n))).eval w) atTop (𝓝 (q.eval w)) := by
    intro w
    have h_p : ∀ n, (p (ψ (φ n))).eval w =
        ∑ k ∈ Finset.range (M + 1), (p (ψ (φ n))).coeff k * w ^ k := fun n ↦
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp_deg _)) w
    have h_q : q.eval w = ∑ k ∈ Finset.range (M + 1), q.coeff k * w ^ k :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg) w
    simp_rw [h_p, h_q]
    exact tendsto_finsetSum _ fun k _ ↦
      ((htend k).comp (hψ_mono.comp hφ_mono).tendsto_atTop).mul_const _
  have hC_tend : Tendsto Cseq atTop (𝓝 (q.eval w₁ / G w₁)) := by
    have hdiv : Tendsto (fun n ↦ (p (ψ (φ n))).eval w₁ / Gn n w₁) atTop (𝓝 (q.eval w₁ / G w₁)) :=
      (hp_eval_tend w₁).div (hG_tend w₁) hw₁.2
    refine hdiv.congr' ?_
    filter_upwards [(hG_tend w₁).eventually_ne hw₁.2] with n hn
    rw [hCseq n w₁, mul_div_cancel_right₀ _ hn]
  have hq_w₀ : q.eval w₀ = (q.eval w₁ / G w₁) * G w₀ :=
    tendsto_nhds_unique (hp_eval_tend w₀)
      ((hC_tend.mul (hG_tend w₀)).congr fun n ↦ (hCseq n w₀).symm)
  rw [hq_w₀]
  refine mul_ne_zero (div_ne_zero hw₁.1 hw₁.2) (mul_ne_zero ?_ ?_)
  · refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
    have hr_im : (rLim j).im ≤ 0 :=
      le_of_tendsto
        (Complex.continuous_im.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hr_tend) j))
        (Eventually.of_forall fun n ↦
          him (ψ (φ n)) (rSeq (φ n) j) (Multiset.mem_filter.mp (hr_mem (φ n) j)).1)
    have heq : w₀ = rLim j := sub_eq_zero.mp h0
    rw [heq] at hw₀
    linarith
  · refine Finset.prod_ne_zero_iff.mpr fun l _ h0 ↦ ?_
    have hu_le : ‖uLim l‖ ≤ R⁻¹ := by
      rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hR_pos.le)] at huLim_mem
      exact huLim_mem l
    have hlt : ‖uLim l * w₀‖ < 1 := by
      rw [norm_mul]
      calc ‖uLim l‖ * ‖w₀‖ ≤ R⁻¹ * ‖w₀‖ := mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
        _ < R⁻¹ * R := mul_lt_mul_of_pos_left (by dsimp only [R]; linarith [norm_nonneg w₀])
            (inv_pos.mpr hR_pos)
        _ = 1 := inv_mul_cancel₀ hR_pos.ne'
    have heq : uLim l * w₀ = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt

private lemma real_root_le_of_tendsto_monic {d : ℕ} {p : ℕ → Polynomial ℝ} {q : Polynomial ℝ}
    (hp_monic : ∀ n, (p n).Monic) (hp_deg : ∀ n, (p n).natDegree = d)
    (hp_splits : ∀ n, (p n).Splits)
    (hq_monic : q.Monic) (hq_deg : q.natDegree = d)
    (htend : ∀ k, Tendsto (fun n ↦ (p n).coeff k) atTop (𝓝 (q.coeff k)))
    {M : ℝ} (hM : ∀ n, ∀ r ∈ (p n).roots, r ≤ M) :
    ∀ r ∈ q.roots, r ≤ M := by
  have hcard : ∀ n, (p n).roots.card = d := fun n ↦ by
    rw [← (hp_splits n).natDegree_eq_card_roots, hp_deg n]
  let rSeq : ℕ → Fin d → ℝ := fun n j ↦
    ((p n).roots.toList).get (Fin.cast (by simp [hcard n]) j)
  have hprod_eq : ∀ (n : ℕ) (x : ℝ), (p n).eval x = ∏ j : Fin d, (x - rSeq n j) := by
    intro n x
    rw [(hp_splits n).eval_eq_prod_roots_of_monic (hp_monic n)]
    have hlist : (p n).roots = ((p n).roots.toList : Multiset ℝ) := (Multiset.coe_toList _).symm
    rw [hlist, Multiset.map_coe, Multiset.prod_coe, list_map_prod_eq_fin_prod]
    exact Finset.prod_bij (fun j _ ↦ Fin.cast (by simp [hcard n]) j)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
      (fun j _ ↦ ⟨Fin.cast (by simp [hcard n]) j, Finset.mem_univ _, by ext; simp⟩)
      (fun _ _ ↦ rfl)
  have hmem_roots : ∀ n j, rSeq n j ∈ (p n).roots := fun n j ↦
    Multiset.mem_toList.mp (List.get_mem _ _)
  have hbdd_coeff : ∀ k, ∃ B : ℝ, ∀ n, ‖(p n).coeff k‖ ≤ B := fun k ↦ by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ (htend k)).exists_norm_le
    exact ⟨B, fun n ↦ hB _ ⟨n, rfl⟩⟩
  choose B hB using hbdd_coeff
  let R : ℝ := 1 + ∑ k ∈ Finset.range d, max 0 (B k)
  have hR_bound : ∀ n, rSeq n ∈ Metric.closedBall (0 : Fin d → ℝ) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by
      dsimp only [R]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range d) ↦ le_max_left (0 : ℝ) (B k)])]
    intro j
    have hrootC : ((p n).map (algebraMap ℝ ℂ)).IsRoot ((rSeq n j : ℝ) : ℂ) := by
      have hr : (p n).eval (rSeq n j) = 0 :=
        (Polynomial.mem_roots (hp_monic n).ne_zero).mp (hmem_roots n j)
      rw [Polynomial.IsRoot, Polynomial.eval_map,
        show ((rSeq n j : ℝ) : ℂ) = algebraMap ℝ ℂ (rSeq n j) from rfl,
        ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply]
      change algebraMap ℝ ℂ ((p n).eval (rSeq n j)) = 0
      rw [hr, map_zero]
    have hc := complex_norm_root_le_one_add_sum_coeff ((hp_monic n).map (algebraMap ℝ ℂ)) hrootC
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hp_deg n] at hc
    have hnorm : ‖((rSeq n j : ℝ) : ℂ)‖ = ‖rSeq n j‖ := Complex.norm_real _
    rw [hnorm] at hc
    refine hc.trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_))
    rw [Polynomial.coeff_map]
    change ‖((p n).coeff k : ℂ)‖ ≤ max 0 (B k)
    rw [Complex.norm_real]
    exact (hB k n).trans (le_max_right _ _)
  obtain ⟨rLim, -, φ, hφ_mono, hr_tend⟩ :=
    (isCompact_closedBall (0 : Fin d → ℝ) R).tendsto_subseq hR_bound
  have hq_eval : ∀ x : ℝ, q.eval x = ∏ j : Fin d, (x - rLim j) := by
    intro x
    have h1 : Tendsto (fun n ↦ (p (φ n)).eval x) atTop (𝓝 (q.eval x)) := by
      have heq_p : ∀ n, (p (φ n)).eval x =
          ∑ k ∈ Finset.range (d + 1), (p (φ n)).coeff k * x ^ k :=
        fun n ↦ by rw [Polynomial.eval_eq_sum_range, hp_deg (φ n)]
      have heq_q : q.eval x = ∑ k ∈ Finset.range (d + 1), q.coeff k * x ^ k := by
        rw [Polynomial.eval_eq_sum_range, hq_deg]
      simp_rw [heq_p, heq_q]
      exact tendsto_finsetSum _ fun k _ ↦ ((htend k).comp hφ_mono.tendsto_atTop).mul_const _
    have h2 : Tendsto (fun n ↦ (p (φ n)).eval x) atTop (𝓝 (∏ j : Fin d, (x - rLim j))) := by
      simp_rw [hprod_eq]
      exact tendsto_finsetProd _ fun j _ ↦
        tendsto_const_nhds.sub ((tendsto_pi_nhds.mp hr_tend) j)
    exact tendsto_nhds_unique h1 h2
  intro r hr
  have hr0 : q.eval r = 0 := (Polynomial.mem_roots hq_monic.ne_zero).mp hr
  rw [hq_eval r, Finset.prod_eq_zero_iff] at hr0
  obtain ⟨j, -, hj⟩ := hr0
  rw [sub_eq_zero.mp hj]
  exact le_of_tendsto ((tendsto_pi_nhds.mp hr_tend) j)
    (Eventually.of_forall fun n ↦ hM (φ n) (rSeq (φ n) j) (hmem_roots (φ n) j))

private lemma monic_convex_comb {d : ℕ} {p₀ p₁ : Polynomial ℝ}
    (h0m : p₀.Monic) (h0d : p₀.natDegree = d)
    (h1m : p₁.Monic) (h1d : p₁.natDegree = d) (t : ℝ) :
    ((1 - t) • p₀ + t • p₁).Monic ∧ ((1 - t) • p₀ + t • p₁).natDegree = d := by
  have hdeg_le : ((1 - t) • p₀ + t • p₁).natDegree ≤ d :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_smul_le _ _).trans h0d.le)
      ((Polynomial.natDegree_smul_le _ _).trans h1d.le))
  have hcoeff_d : ((1 - t) • p₀ + t • p₁).coeff d = 1 := by
    rw [Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ← h0d, h0m.coeff_natDegree, h0d, ← h1d,
      h1m.coeff_natDegree]
    ring
  have hdeg : ((1 - t) • p₀ + t • p₁).natDegree = d :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_d]; exact one_ne_zero))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_d], hdeg⟩

/-- **Binary interlacing maximum-root lemma**: if `p₀, p₁ : Polynomial ℝ` are monic of degree `d`
such that every convex combination `(1 - t) • p₀ + t • p₁` (`t ∈ [0, 1]`) splits over `ℝ`, and
every root of `(1 / 2) • p₀ + (1 / 2) • p₁` is `≤ M`, then either every root of `p₀` is `≤ M` or
every root of `p₁` is `≤ M`. -/
theorem exists_roots_le_of_convex_splits {d : ℕ} {p₀ p₁ : Polynomial ℝ}
    (h0m : p₀.Monic) (h0d : p₀.natDegree = d)
    (h1m : p₁.Monic) (h1d : p₁.natDegree = d)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • p₀ + t • p₁).Splits)
    {M : ℝ} (hM : ∀ r ∈ ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁).roots, r ≤ M) :
    (∀ r ∈ p₀.roots, r ≤ M) ∨ (∀ r ∈ p₁.roots, r ≤ M) := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨⟨a₀, ha₀_mem, ha₀_gt⟩, ⟨a₁, ha₁_mem, ha₁_gt⟩⟩ := hcontra
  have haux : ∀ (q₀ q₁ : Polynomial ℝ),
      q₀.Monic → q₀.natDegree = d → q₁.Monic → q₁.natDegree = d →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • q₀ + t • q₁).Splits) →
      (∀ r ∈ ((1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁).roots, r ≤ M) →
      ∀ (r₀ r₁ : ℝ), r₀ ∈ q₀.roots → (∀ r ∈ q₀.roots, r ≤ r₀) →
        r₁ ∈ q₁.roots → (∀ r ∈ q₁.roots, r ≤ r₁) →
        M < r₀ → r₀ ≤ r₁ → False := by
    intro q₀ q₁ hq₀m hq₀d hq₁m hq₁d hqs hqM r₀ r₁ hr₀_mem hr₀_max hr₁_mem hr₁_max hMr₀ hr₀₁
    let f : ℝ → Polynomial ℝ := fun t ↦ (1 - t) • q₀ + t • q₁
    have hf_monic : ∀ t, (f t).Monic := fun t ↦ (monic_convex_comb hq₀m hq₀d hq₁m hq₁d t).1
    have hf_deg : ∀ t, (f t).natDegree = d := fun t ↦ (monic_convex_comb hq₀m hq₀d hq₁m hq₁d t).2
    have hq₀_splits : q₀.Splits := by simpa [f] using hqs 0 ⟨le_rfl, zero_le_one⟩
    have hq₁_splits : q₁.Splits := by simpa [f] using hqs 1 ⟨zero_le_one, le_rfl⟩
    have hhalf_eq : f (1 / 2) = (1 / 2 : ℝ) • q₀ + (1 / 2 : ℝ) • q₁ := by
      dsimp only [f]; norm_num
    have hhalf_pos : 0 < (f (1 / 2)).eval r₀ :=
      eval_pos_of_monic_splits_all_lt (hf_monic (1 / 2))
        (hqs (1 / 2) ⟨by norm_num, by norm_num⟩) (by simpa only [hhalf_eq] using hqM) hMr₀
    have hq₀_r₀ : q₀.eval r₀ = 0 := (Polynomial.mem_roots hq₀m.ne_zero).mp hr₀_mem
    have hq₁_r₀_pos : 0 < q₁.eval r₀ := by
      have h1 : (f (1 / 2)).eval r₀ = (1 / 2) * q₀.eval r₀ + (1 / 2) * q₁.eval r₀ := by
        rw [hhalf_eq, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_smul, smul_eq_mul,
          smul_eq_mul]
      linarith
    have hr₀_lt_r₁ : r₀ < r₁ := lt_of_le_of_ne hr₀₁ fun hEq ↦ by
      have h1 : q₁.eval r₁ = 0 := (Polynomial.mem_roots hq₁m.ne_zero).mp hr₁_mem
      rw [← hEq] at h1; linarith
    let S : Set ℝ := {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ r ∈ (f t).roots, r ≤ r₀}
    have hf_r₀_pos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < (f t).eval r₀ := fun t ht ↦ by
      have h1 : (f t).eval r₀ = (1 - t) * q₀.eval r₀ + t * q₁.eval r₀ := by simp [f]
      rw [h1, hq₀_r₀, mul_zero, zero_add]
      exact mul_pos ht.1 hq₁_r₀_pos
    have h1_not_S : (1 : ℝ) ∉ S := fun h1S ↦ by
      linarith [h1S.2 r₁ (by simpa [f] using hr₁_mem)]
    have hS_ne : S.Nonempty := by
      obtain ⟨δ, hδ_pos, hδ_pos_val⟩ :=
        Metric.eventually_nhds_iff.mp
          (q₁.continuous.continuousAt.eventually (Ioi_mem_nhds hq₁_r₀_pos))
      let δ' : ℝ := min (δ / 2) (r₁ - r₀)
      have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (sub_pos.mpr hr₀_lt_r₁)
      have hK_ne : (Set.Icc (r₀ + δ') (r₁ + 1)).Nonempty :=
        ⟨r₁ + 1, by dsimp only [δ']; linarith [min_le_right (δ / 2) (r₁ - r₀)], le_rfl⟩
      obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
        isCompact_Icc.exists_isMinOn hK_ne q₀.continuous.continuousOn
      have hm_pos : 0 < q₀.eval x_min :=
        eval_pos_of_monic_splits_all_lt hq₀m hq₀_splits hr₀_max (by linarith [hx_min_mem.1])
      obtain ⟨x_max, -, hx_max⟩ :=
        isCompact_Icc.exists_isMaxOn hK_ne (continuous_abs.comp q₁.continuous).continuousOn
      let B : ℝ := |q₁.eval x_max| + 1
      have hB_pos : 0 < B := by positivity
      let t₀ : ℝ := min (1 / 2) (q₀.eval x_min / (2 * (q₀.eval x_min + B)))
      have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
      have ht₀_le_half : t₀ ≤ 1 / 2 := min_le_left _ _
      refine ⟨t₀, ⟨ht₀_pos, by linarith⟩, fun r hr ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      have hroot : (f t₀).eval r = 0 := (Polynomial.mem_roots (hf_monic t₀).ne_zero).mp hr
      have hft_pos : 0 < (f t₀).eval r := by
        have hfeval : (f t₀).eval r = (1 - t₀) * q₀.eval r + t₀ * q₁.eval r := by simp [f]
        rw [hfeval]
        by_cases hr_small : r ≤ r₀ + δ'
        · have hq0p : 0 < q₀.eval r :=
            eval_pos_of_monic_splits_all_lt hq₀m hq₀_splits hr₀_max hgt
          have hdist : dist r r₀ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
            linarith [min_le_left (δ / 2) (r₁ - r₀)]
          nlinarith [hδ_pos_val hdist]
        · push Not at hr_small
          by_cases hr_mid : r ≤ r₁ + 1
          · have hq0_ge : q₀.eval x_min ≤ q₀.eval r := hx_min ⟨hr_small.le, hr_mid⟩
            have hq1_ge : -B ≤ q₁.eval r := by
              have hmx : |q₁.eval r| ≤ |q₁.eval x_max| := hx_max ⟨hr_small.le, hr_mid⟩
              exact (abs_le.mp (hmx.trans (by dsimp only [B]; linarith))).1
            have ht_bound : t₀ * (q₀.eval x_min + B) ≤ q₀.eval x_min / 2 := by
              calc t₀ * (q₀.eval x_min + B)
                  ≤ (q₀.eval x_min / (2 * (q₀.eval x_min + B))) * (q₀.eval x_min + B) :=
                    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
                _ = q₀.eval x_min / 2 := by field_simp [(by positivity : q₀.eval x_min + B ≠ 0)]
            nlinarith
          · push Not at hr_mid
            have hq0p := eval_pos_of_monic_splits_all_lt hq₀m hq₀_splits hr₀_max (x := r)
              (by linarith)
            have hq1p := eval_pos_of_monic_splits_all_lt hq₁m hq₁_splits hr₁_max (x := r)
              (by linarith)
            nlinarith
      linarith
    have hS_open : ∀ t₀ ∈ S, ∃ ε > 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1, |t - t₀| < ε → t ∈ S := by
      intro t₀ ht₀
      have hft₀_pos : ∀ x ∈ Set.Icc r₀ (r₁ + 1), 0 < (f t₀).eval x := fun x hx ↦ by
        rcases eq_or_lt_of_le hx.1 with rfl | hlt
        · exact hf_r₀_pos t₀ ht₀.1
        · exact eval_pos_of_monic_splits_all_lt (hf_monic t₀)
            (hqs t₀ ⟨ht₀.1.1.le, ht₀.1.2⟩) ht₀.2 hlt
      have hIcc_ne : (Set.Icc r₀ (r₁ + 1)).Nonempty := ⟨r₀, le_rfl, by linarith⟩
      obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
        isCompact_Icc.exists_isMinOn hIcc_ne (f t₀).continuous.continuousOn
      have hm₀_pos : 0 < (f t₀).eval x_min := hft₀_pos x_min hx_min_mem
      obtain ⟨x_max, -, hx_max⟩ :=
        isCompact_Icc.exists_isMaxOn hIcc_ne
          (continuous_abs.comp (q₁ - q₀).continuous).continuousOn
      let B₀ : ℝ := |(q₁ - q₀).eval x_max| + 1
      have hB₀_pos : 0 < B₀ := by positivity
      refine ⟨(f t₀).eval x_min / B₀, div_pos hm₀_pos hB₀_pos, fun t ht hdist ↦ ⟨ht, fun r hr ↦ ?_⟩⟩
      by_contra hgt
      push Not at hgt
      have hroot : (f t).eval r = 0 := (Polynomial.mem_roots (hf_monic t).ne_zero).mp hr
      have hpos : 0 < (f t).eval r := by
        by_cases hmid : r ≤ r₁ + 1
        · have hdiff : (f t).eval r = (f t₀).eval r + (t - t₀) * (q₁ - q₀).eval r := by
            simp only [f, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_sub,
              smul_eq_mul]; ring
          have h1 : (f t₀).eval x_min ≤ (f t₀).eval r := hx_min ⟨hgt.le, hmid⟩
          have h2 : |(q₁ - q₀).eval r| ≤ B₀ := by
            have hmx : |(q₁ - q₀).eval r| ≤ |(q₁ - q₀).eval x_max| := hx_max ⟨hgt.le, hmid⟩
            dsimp only [B₀]; linarith
          have h3 : |t - t₀| * |(q₁ - q₀).eval r| < (f t₀).eval x_min :=
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_lt
              ((mul_lt_mul_of_pos_right hdist hB₀_pos).trans_eq (div_mul_cancel₀ _ hB₀_pos.ne'))
          have h4 : -(|t - t₀| * |(q₁ - q₀).eval r|) ≤ (t - t₀) * (q₁ - q₀).eval r := by
            rw [← abs_mul]; exact neg_abs_le _
          linarith
        · push Not at hmid
          have hq0p := eval_pos_of_monic_splits_all_lt hq₀m hq₀_splits hr₀_max (x := r)
            (by linarith)
          have hq1p := eval_pos_of_monic_splits_all_lt hq₁m hq₁_splits hr₁_max (x := r)
            (by linarith)
          have hfeval : (f t).eval r = (1 - t) * q₀.eval r + t * q₁.eval r := by simp [f]
          have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have ht1 : 0 < t := ht.1
          nlinarith
      linarith
    have hS_closed : ∀ t₀ ∈ Set.Ioc (0 : ℝ) 1, t₀ ∉ S →
        ∃ ε > 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1, |t - t₀| < ε → t ∉ S := by
      intro t₀ ht₀ ht₀_not
      by_contra hno
      push Not at hno
      choose tSeq htSeq_mem htSeq_dist htSeq_S using fun n : ℕ ↦
        hno (1 / ((n : ℝ) + 1)) (by positivity)
      have htSeq_tend : Tendsto tSeq atTop (𝓝 t₀) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        refine (htSeq_dist n).trans_le ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)
      have hcoeff_tend : ∀ k,
          Tendsto (fun n ↦ (f (tSeq n)).coeff k) atTop (𝓝 ((f t₀).coeff k)) := by
        intro k
        have heq : ∀ t, (f t).coeff k = (1 - t) * q₀.coeff k + t * q₁.coeff k := fun t ↦ by
          simp [f]
        simp_rw [heq]
        exact ((tendsto_const_nhds.sub htSeq_tend).mul_const _).add (htSeq_tend.mul_const _)
      exact ht₀_not ⟨ht₀, real_root_le_of_tendsto_monic (fun n ↦ hf_monic (tSeq n))
        (fun n ↦ hf_deg (tSeq n)) (fun n ↦ hqs (tSeq n) ⟨(htSeq_mem n).1.le, (htSeq_mem n).2⟩)
        (hf_monic t₀) (hf_deg t₀) hcoeff_tend (fun n ↦ (htSeq_S n).2)⟩
    let U : Set ℝ := ⋃ (t₀ : ℝ) (ht₀ : t₀ ∈ S), Metric.ball t₀ (Classical.choose (hS_open t₀ ht₀))
    let V : Set ℝ := ⋃ (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1 \ S),
      Metric.ball t₀ (Classical.choose (hS_closed t₀ ht₀.1 ht₀.2))
    have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hV_open : IsOpen V := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ U ∪ V := fun t ht ↦ by
      by_cases htS : t ∈ S
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, htS,
          Metric.mem_ball_self (Classical.choose_spec (hS_open t htS)).1⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨t, ⟨ht, htS⟩,
          Metric.mem_ball_self (Classical.choose_spec (hS_closed t ht htS)).1⟩)
    obtain ⟨tS, htS⟩ := hS_ne
    have hU_ne : (Set.Ioc (0 : ℝ) 1 ∩ U).Nonempty :=
      ⟨tS, htS.1, Set.mem_iUnion₂.mpr ⟨tS, htS,
        Metric.mem_ball_self (Classical.choose_spec (hS_open tS htS)).1⟩⟩
    have hV_ne : (Set.Ioc (0 : ℝ) 1 ∩ V).Nonempty :=
      ⟨1, ⟨zero_lt_one, le_rfl⟩, Set.mem_iUnion₂.mpr ⟨1, ⟨⟨zero_lt_one, le_rfl⟩, h1_not_S⟩,
        Metric.mem_ball_self
          (Classical.choose_spec (hS_closed 1 ⟨zero_lt_one, le_rfl⟩ h1_not_S)).1⟩⟩
    obtain ⟨t, ht_Ioc, htU, htV⟩ := isPreconnected_Ioc U V hU_open hV_open hsub hU_ne hV_ne
    obtain ⟨t₁, ht₁S, ht_ball₁⟩ := Set.mem_iUnion₂.mp htU
    obtain ⟨t₂, ht₂, ht_ball₂⟩ := Set.mem_iUnion₂.mp htV
    exact (Classical.choose_spec (hS_closed t₂ ht₂.1 ht₂.2)).2 t ht_Ioc
        (by simpa [Real.dist_eq] using ht_ball₂)
      ((Classical.choose_spec (hS_open t₁ ht₁S)).2 t ht_Ioc
        (by simpa [Real.dist_eq] using ht_ball₁))
  have hr₀_ne : p₀.roots.toFinset.Nonempty := ⟨a₀, Multiset.mem_toFinset.mpr ha₀_mem⟩
  have hr₁_ne : p₁.roots.toFinset.Nonempty := ⟨a₁, Multiset.mem_toFinset.mpr ha₁_mem⟩
  let r₀ : ℝ := p₀.roots.toFinset.max' hr₀_ne
  let r₁ : ℝ := p₁.roots.toFinset.max' hr₁_ne
  have hr₀_mem : r₀ ∈ p₀.roots := Multiset.mem_toFinset.mp (Finset.max'_mem _ hr₀_ne)
  have hr₁_mem : r₁ ∈ p₁.roots := Multiset.mem_toFinset.mp (Finset.max'_mem _ hr₁_ne)
  have hr₀_max : ∀ r ∈ p₀.roots, r ≤ r₀ :=
    fun r hr ↦ Finset.le_max' _ r (Multiset.mem_toFinset.mpr hr)
  have hr₁_max : ∀ r ∈ p₁.roots, r ≤ r₁ :=
    fun r hr ↦ Finset.le_max' _ r (Multiset.mem_toFinset.mpr hr)
  rcases le_total r₀ r₁ with h01 | h10
  · exact haux p₀ p₁ h0m h0d h1m h1d hs hM r₀ r₁ hr₀_mem hr₀_max hr₁_mem hr₁_max
      (ha₀_gt.trans_le (hr₀_max a₀ ha₀_mem)) h01
  · refine haux p₁ p₀ h1m h1d h0m h0d (fun t ht ↦ ?_) (by simpa [add_comm] using hM)
      r₁ r₀ hr₁_mem hr₁_max hr₀_mem hr₀_max (ha₁_gt.trans_le (hr₁_max a₁ ha₁_mem)) h10
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq : (1 - t) • p₁ + t • p₀ = (1 - (1 - t)) • p₀ + (1 - t) • p₁ := by
      rw [sub_sub_cancel, add_comm]
    rw [heq]
    exact hs (1 - t) h1t

end UnivariateInterlacing

end CslibFrontier.Foundations.LinearAlgebra.Matrix
