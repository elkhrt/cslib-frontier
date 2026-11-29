/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.Hyperbolic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Gårding Theorem, Hyperbolicity Cones, and Hyperbolic Norm Properties

This module proves Gårding theorem for hyperbolic polynomials, convexity of the open and closed
hyperbolicity cones, the triangle inequality and scaling laws for the hyperbolic norm, and
real-stability of linear restrictions along vectors in the hyperbolicity cone.
-/

namespace CslibFrontier

open scoped BigOperators Topology
open MvPolynomial Filter

public section

private noncomputable def cLinePoly {ι : Type*} (h : MvPolynomial ι ℝ)
    (a b : ι → ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
    (fun k => Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k)) h

private lemma eval_cLinePoly {ι : Type*} (h : MvPolynomial ι ℝ) (a b : ι → ℂ) (z : ℂ) :
    (cLinePoly h a b).eval z = MvPolynomial.aeval (fun k => z * a k + b k) h := by
  induction h using MvPolynomial.induction_on with
  | C c => simp [cLinePoly]
  | add p q hp hq =>
    simp only [cLinePoly, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p k hp =>
    simp only [cLinePoly, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, aeval_X] at hp ⊢
    rw [hp]
    ring

private lemma aeval_ofReal_eq_eval {ι : Type*} (h : MvPolynomial ι ℝ) (v : ι → ℝ) :
    MvPolynomial.aeval (fun k => (v k : ℂ)) h = (MvPolynomial.eval v h : ℂ) := by
  induction h using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Complex.ofReal_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, aeval_X, MvPolynomial.eval_X, Complex.ofReal_mul] at hp ⊢
    rw [hp]

private lemma continuous_finset_sum {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) {f : β → α → M}
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma norm_multiset_prod (m : Multiset ℂ) :
    ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma eval₂_lineRestrict_map {ι : Type*} (R : MvPolynomial ι ℝ)
    (w x : ι → ℝ) (z : ℂ) :
    ((lineRestrict R w x).map (algebraMap ℝ ℂ)).eval z =
      MvPolynomial.aeval (fun k => z * (w k : ℂ) - (x k : ℂ)) R := by
  rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_def]
  induction R using MvPolynomial.induction_on with
  | C r => simp [lineRestrict_C]
  | add p q hp hq =>
    rw [lineRestrict_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p k hp =>
    rw [lineRestrict_mul, lineRestrict_X, Polynomial.eval₂_mul, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_X, hp, map_mul, aeval_X]
    simp only [Polynomial.eval₂_C, Complex.coe_algebraMap]
    ring

private lemma aeval_smul_ofReal {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (c : ℂ) (v : ι → ℂ) :
    MvPolynomial.aeval (fun k => c * v k) h = c ^ d * MvPolynomial.aeval v h := by
  have hsum := h.as_sum
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, MvPolynomial.aeval_monomial, Finsupp.prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : ∑ k ∈ m.support, m k = d := by
    have hw := hh (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hw
  have hprod : ∏ k ∈ m.support, (c * v k) ^ m k =
      c ^ d * ∏ k ∈ m.support, v k ^ m k := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private lemma natDegree_cLinePoly_le_and_coeff {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    (hh : h.IsHomogeneous d) (a b : ι → ℂ) :
    (cLinePoly h a b).natDegree ≤ d ∧
      (cLinePoly h a b).coeff d = MvPolynomial.aeval a h := by
  classical
  have hsum : cLinePoly h a b = ∑ m ∈ h.support, Polynomial.C ((h.coeff m : ℝ) : ℂ) *
      ∏ k ∈ m.support, (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k)) ^ m k := by
    conv_lhs => rw [h.as_sum, cLinePoly, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, MvPolynomial.eval₂Hom_C, map_prod]
    simp only [RingHom.comp_apply, Complex.coe_algebraMap]
    apply congrArg (Polynomial.C (h.coeff m : ℂ) * ·)
    apply Finset.prod_congr rfl
    intro k _
    rw [map_pow, MvPolynomial.eval₂Hom_X']
  have hterm : ∀ m ∈ h.support,
      (Polynomial.C (h.coeff m : ℂ) *
        ∏ k ∈ m.support, (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k)) ^ m k).natDegree
          ≤ d ∧
      (Polynomial.C (h.coeff m : ℂ) *
        ∏ k ∈ m.support, (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k)) ^ m k).coeff d =
        (h.coeff m : ℂ) * ∏ k ∈ m.support, (a k) ^ (m k) := by
    intro m hm
    have hdegm : ∑ k ∈ m.support, m k = d := by
      have hw := hh (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    have hp := prod_natDegree_le_and_coeff m.support
      (fun k => Polynomial.C (a k) * Polynomial.X + Polynomial.C (b k)) m a (fun k _ => by
        refine ⟨?_, by simp⟩
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)))
    rw [hdegm] at hp
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hp.1, ?_⟩
    rw [Polynomial.coeff_C_mul, hp.2]
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (hterm m hm).1, ?_⟩
  rw [Polynomial.finsetSum_coeff]
  conv_rhs => rw [h.as_sum]
  simp only [map_sum, MvPolynomial.aeval_monomial, Finsupp.prod, Complex.coe_algebraMap]
  apply Finset.sum_congr rfl
  intro m hm
  exact (hterm m hm).2

private lemma continuous_coeff_cLinePoly {ι : Type*} (p : MvPolynomial ι ℝ)
    (a : ι → ℂ) (b : ℝ → ι → ℂ) (hb : ∀ k, Continuous (fun s => b s k)) :
    ∀ i : ℕ, Continuous (fun s => (cLinePoly p a (b s)).coeff i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro i
    simp only [cLinePoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    exact continuous_const
  | add p q hp hq =>
    intro i
    simp only [cLinePoly, map_add, Polynomial.coeff_add]
    exact (hp i).add (hq i)
  | mul_X p k hp =>
    intro i
    have hmul : ∀ s, cLinePoly (p * MvPolynomial.X k) a (b s) =
        cLinePoly p a (b s) * (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b s k)) :=
      fun s => by simp [cLinePoly]
    simp_rw [hmul]
    cases i with
    | zero =>
      have h0 : (fun s => (cLinePoly p a (b s) *
          (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b s k))).coeff 0) =
          fun s => (cLinePoly p a (b s)).coeff 0 * b s k := by
        funext s
        simp [Polynomial.coeff_zero_eq_eval_zero]
      rw [h0]
      exact (hp 0).mul (hb k)
    | succ j =>
      have hj : (fun s => (cLinePoly p a (b s) *
          (Polynomial.C (a k) * Polynomial.X + Polynomial.C (b s k))).coeff (j + 1)) =
          fun s => (cLinePoly p a (b s)).coeff j * a k +
            (cLinePoly p a (b s)).coeff (j + 1) * b s k := by
        funext s
        rw [mul_add, Polynomial.coeff_add, mul_comm (Polynomial.C (a k)) Polynomial.X,
          ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      rw [hj]
      exact ((hp j).mul continuous_const).add ((hp (j + 1)).mul (hb k))

private lemma continuous_coeff_lineRestrict {ι : Type*} (p : MvPolynomial ι ℝ)
    (w : ι → ℝ) (x : ℝ → ι → ℝ) (hx : ∀ k, Continuous (fun s => x s k)) :
    ∀ i : ℕ, Continuous (fun s => (lineRestrict p w (x s)).coeff i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro i
    simp only [lineRestrict_C]
    exact continuous_const
  | add p q hp hq =>
    intro i
    simp only [lineRestrict_add, Polynomial.coeff_add]
    exact (hp i).add (hq i)
  | mul_X p k hp =>
    intro i
    have hmul : ∀ s, lineRestrict (p * MvPolynomial.X k) w (x s) =
        lineRestrict p w (x s) * (Polynomial.C (w k) * Polynomial.X - Polynomial.C (x s k)) :=
      fun s => by simp [lineRestrict_mul, lineRestrict_X]
    simp_rw [hmul]
    cases i with
    | zero =>
      have h0 : (fun s => (lineRestrict p w (x s) *
          (Polynomial.C (w k) * Polynomial.X - Polynomial.C (x s k))).coeff 0) =
          fun s => -((lineRestrict p w (x s)).coeff 0 * x s k) := by
        funext s
        simp [Polynomial.coeff_zero_eq_eval_zero]
      rw [h0]
      exact ((hp 0).mul (hx k)).neg
    | succ j =>
      have hj : (fun s => (lineRestrict p w (x s) *
          (Polynomial.C (w k) * Polynomial.X - Polynomial.C (x s k))).coeff (j + 1)) =
          fun s => (lineRestrict p w (x s)).coeff j * w k -
            (lineRestrict p w (x s)).coeff (j + 1) * x s k := by
        funext s
        rw [mul_sub, Polynomial.coeff_sub, mul_comm (Polynomial.C (w k)) Polynomial.X,
          ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
      rw [hj]
      exact ((hp j).mul continuous_const).sub ((hp (j + 1)).mul (hx k))

private lemma continuous_aeval_pair {ι : Type*} (p : MvPolynomial ι ℝ)
    (f : ℝ × ℂ → ι → ℂ) (hf : ∀ k, Continuous (fun q => f q k)) :
    Continuous (fun q : ℝ × ℂ => MvPolynomial.aeval (f q) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p₁ p₂ h1 h2 =>
    simp only [map_add]
    exact h1.add h2
  | mul_X p₁ k h1 =>
    simp only [map_mul, aeval_X]
    exact h1.mul (hf k)

private lemma continuous_aeval_real {ι : Type*} (p : MvPolynomial ι ℝ)
    (f : ℝ → ι → ℂ) (hf : ∀ k, Continuous (fun c => f c k)) :
    Continuous (fun c : ℝ => MvPolynomial.aeval (f c) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p₁ p₂ h1 h2 =>
    simp only [map_add]
    exact h1.add h2
  | mul_X p₁ k h1 =>
    simp only [map_mul, aeval_X]
    exact h1.mul (hf k)

private lemma norm_root_le_cauchy_complex {p : Polynomial ℂ} {r : ℂ} (hr : r ∈ p.roots) :
    ‖r‖ ≤ 1 + (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) / ‖p.leadingCoeff‖ := by
  have hp0 : p ≠ 0 := Polynomial.ne_zero_of_mem_roots hr
  have hlc : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)
  by_cases hr1 : ‖r‖ ≤ 1
  · have hnn : 0 ≤ (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) / ‖p.leadingCoeff‖ :=
      div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hlc.le
    linarith
  push Not at hr1
  have hrpos : 0 < ‖r‖ := zero_lt_one.trans hr1
  have hdeg : 1 ≤ p.natDegree := by
    by_contra h0
    have hd0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.roots_C] at hr
    simp at hr
  have hev : p.eval r = 0 := (Polynomial.mem_roots hp0).mp hr
  have hsp : p.eval r = p.leadingCoeff * r ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, p.coeff i * r ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff, add_comm]
  rw [hev] at hsp
  have h1 : ‖p.leadingCoeff‖ * ‖r‖ ^ p.natDegree ≤
      ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖r‖ ^ i := by
    have heq : p.leadingCoeff * r ^ p.natDegree =
        -(∑ i ∈ Finset.range p.natDegree, p.coeff i * r ^ i) := eq_neg_of_add_eq_zero_left hsp.symm
    have hnorm := congrArg norm heq
    rw [norm_mul, norm_pow, norm_neg] at hnorm
    have hns := norm_sum_le (Finset.range p.natDegree) (fun i => p.coeff i * r ^ i)
    simp only [norm_mul, norm_pow] at hns
    exact hnorm.le.trans hns
  have h2 : ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖r‖ ^ i ≤
      (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖r‖ ^ (p.natDegree - 1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi_le : i ≤ p.natDegree - 1 := by
      have := Finset.mem_range.mp hi; omega
    gcongr
    exact hr1.le
  have hpow : ‖r‖ ^ p.natDegree = ‖r‖ * ‖r‖ ^ (p.natDegree - 1) := by
    conv_lhs => rw [show p.natDegree = (p.natDegree - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow] at h1
  have h3 : ‖p.leadingCoeff‖ * ‖r‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
    nlinarith [pow_pos hrpos (p.natDegree - 1)]
  have h4 : ‖r‖ ≤ (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) / ‖p.leadingCoeff‖ :=
    (le_div_iff₀' hlc).mpr h3
  linarith

private lemma gardings_cLinePoly_im_lt_zero {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ}
    {e w : ι → ℝ} (hh : IsHyperbolic h d e) (hw : w ∈ openCone h e)
    (hw_ne : MvPolynomial.eval w h ≠ 0) (_hd0 : d ≠ 0) (x : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (z : ℂ)
    (hz : (cLinePoly h (fun k => (w k : ℂ))
      (fun k => Complex.I * (c : ℂ) * (e k : ℂ) - (x k : ℂ))).eval z = 0) :
    z.im < 0 := by
  let R (s : ℝ) : Polynomial ℂ := cLinePoly h (fun k => (w k : ℂ))
    (fun k => Complex.I * (c : ℂ) * (e k : ℂ) - (s : ℂ) * (x k : ℂ))
  have hR_deg_lc : ∀ s : ℝ,
      (R s).natDegree = d ∧ (R s).leadingCoeff = (MvPolynomial.eval w h : ℂ) ∧ R s ≠ 0 := by
    intro s
    have hlc := natDegree_cLinePoly_le_and_coeff hh.1 (fun k => (w k : ℂ))
      (fun k => Complex.I * (c : ℂ) * (e k : ℂ) - (s : ℂ) * (x k : ℂ))
    rw [aeval_ofReal_eq_eval] at hlc
    have hwc : (MvPolynomial.eval w h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_ne
    have hnd : (R s).natDegree = d :=
      le_antisymm hlc.1 (Polynomial.le_natDegree_of_ne_zero (hlc.2.symm ▸ hwc))
    have hlead : (R s).leadingCoeff = (MvPolynomial.eval w h : ℂ) := by
      rw [Polynomial.leadingCoeff, hnd, hlc.2]
    have hne : R s ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hlead.symm ▸ hwc)
    exact ⟨hnd, hlead, hne⟩
  have hR_zero : ∀ ζ : ℂ, (R 0).eval ζ = 0 → ζ.im < 0 := by
    intro ζ hζ
    rw [eval_cLinePoly] at hζ
    have hζ_ne : ζ ≠ 0 := by
      intro h0
      subst h0
      simp only [zero_mul, Complex.ofReal_zero, sub_zero, zero_add] at hζ
      have hsm : (fun k => Complex.I * (c : ℂ) * (e k : ℂ)) =
          fun k => (Complex.I * (c : ℂ)) * (e k : ℂ) := by funext k; ring
      rw [hsm, aeval_smul_ofReal hh.1, aeval_ofReal_eq_eval] at hζ
      have hIc : Complex.I * (c : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
      have he0 : (MvPolynomial.eval e h : ℂ) = 0 :=
        (mul_eq_zero.mp hζ).resolve_left (pow_ne_zero d hIc)
      exact hh.2.1.ne' (Complex.ofReal_eq_zero.mp he0)
    have hsm : (fun k => ζ * (w k : ℂ) +
        (Complex.I * (c : ℂ) * (e k : ℂ) - ((0 : ℝ) : ℂ) * (x k : ℂ))) =
        fun k => (-ζ) * ((-(Complex.I * (c : ℂ)) / ζ) * (e k : ℂ) - (w k : ℂ)) := by
      funext k
      simp only [Complex.ofReal_zero, zero_mul, sub_zero]
      field_simp [hζ_ne]
      ring
    rw [hsm, aeval_smul_ofReal hh.1, ← eval₂_lineRestrict_map] at hζ
    have heval0 : ((lineRestrict h e w).map (algebraMap ℝ ℂ)).eval
        (-(Complex.I * (c : ℂ)) / ζ) = 0 :=
      (mul_eq_zero.mp hζ).resolve_left (pow_ne_zero d (neg_ne_zero.mpr hζ_ne))
    have hew_ne : (lineRestrict h e w).map (algebraMap ℝ ℂ) ≠ 0 :=
      Polynomial.map_ne_zero (lineRestrict_ne_zero hh.1 hh.2.1.ne' w)
    have hmem_c : -(Complex.I * (c : ℂ)) / ζ ∈
        ((lineRestrict h e w).map (algebraMap ℝ ℂ)).roots :=
      (Polynomial.mem_roots hew_ne).mpr heval0
    have hroots_eq : ((lineRestrict h e w).map (algebraMap ℝ ℂ)).roots =
        (lineRestrict h e w).roots.map (algebraMap ℝ ℂ) := by
      have h1 : (lineRestrict h e w).map (algebraMap ℝ ℂ) =
          Polynomial.C ((lineRestrict h e w).leadingCoeff : ℂ) *
            (((lineRestrict h e w).roots.map (algebraMap ℝ ℂ)).map
              fun r => Polynomial.X - Polynomial.C r).prod := by
        conv_lhs => rw [(hh.2.2 w).eq_prod_roots]
        simp [Polynomial.map_multiset_prod, Multiset.map_map]
      have hlc_c : ((lineRestrict h e w).leadingCoeff : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr
          (lineRestrict_ne_zero hh.1 hh.2.1.ne' w))
      rw [h1, Polynomial.roots_C_mul _ hlc_c, Polynomial.roots_multiset_prod_X_sub_C]
    rw [hroots_eq, Multiset.mem_map] at hmem_c
    obtain ⟨r, hr_mem, hr_eq⟩ := hmem_c
    have hr_pos : 0 < r := hw r hr_mem
    have hζ_eq : ζ = Complex.I * (-(c / r) : ℝ) := by
      have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      rw [Complex.coe_algebraMap] at hr_eq
      have hmul : (r : ℂ) * ζ = -(Complex.I * (c : ℂ)) := (eq_div_iff hζ_ne).mp hr_eq
      calc ζ = -(Complex.I * (c : ℂ)) / (r : ℂ) :=
            (eq_div_iff hr_c).mpr (by linear_combination hmul)
        _ = Complex.I * (-(c / r) : ℝ) := by
          push_cast; ring
    rw [hζ_eq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simp only [zero_mul, one_mul, zero_add]
    exact neg_neg_of_pos (div_pos hc hr_pos)
  have hR_real : ∀ s t : ℝ, (R s).eval (t : ℂ) ≠ 0 := by
    intro s t hev
    rw [eval_cLinePoly] at hev
    let y : ι → ℝ := fun k => (t * w k - s * x k) / c
    have hsm : (fun k => (t : ℂ) * (w k : ℂ) +
        (Complex.I * (c : ℂ) * (e k : ℂ) - (s : ℂ) * (x k : ℂ))) =
        fun k => (c : ℂ) * (Complex.I * (e k : ℂ) - ((-y k : ℝ) : ℂ)) := by
      funext k
      dsimp only [y]
      push_cast
      field_simp [hc.ne']
      ring
    rw [hsm, aeval_smul_ofReal hh.1, ← eval₂_lineRestrict_map] at hev
    have hI0 : ((lineRestrict h e (-y)).map (algebraMap ℝ ℂ)).eval Complex.I = 0 :=
      (mul_eq_zero.mp hev).resolve_left (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hc.ne'))
    have hne_y : lineRestrict h e (-y) ≠ 0 := lineRestrict_ne_zero hh.1 hh.2.1.ne' (-y)
    exact (splits_iff_no_upperHalfPlane_root hne_y).mp (hh.2.2 (-y)) Complex.I
      (by simp) hI0
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ ζ ∈ (R s).roots, ‖ζ‖ ≤ M := by
    let boundFn : ℝ → ℝ := fun s =>
      1 + (∑ i ∈ Finset.range d, ‖(R s).coeff i‖) / ‖(MvPolynomial.eval w h : ℂ)‖
    have hcont : Continuous boundFn := by
      refine continuous_const.add ((continuous_finset_sum _ fun i _ => ?_).div_const _)
      exact (continuous_coeff_cLinePoly h (fun k => (w k : ℂ))
        (fun s k => Complex.I * (c : ℂ) * (e k : ℂ) - (s : ℂ) * (x k : ℂ))
        (fun k => continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))
        i).norm
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.bddAbove_image hcont.continuousOn)
    refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right _ _), fun s hs ζ hζ => ?_⟩
    have hcauchy := norm_root_le_cauchy_complex hζ
    rw [(hR_deg_lc s).1, (hR_deg_lc s).2.1] at hcauchy
    exact hcauchy.trans ((hM₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _))
  obtain ⟨M, _, hM⟩ := hbdd
  let A : Set ℝ := { s ∈ Set.Icc (0 : ℝ) 1 | ∃ ζ : ℂ, (R s).eval ζ = 0 ∧ 0 ≤ ζ.im }
  by_contra hbad
  have hz1 : (R 1).eval z = 0 := by simpa [R] using hz
  have hz_mem : (1 : ℝ) ∈ A := ⟨⟨zero_le_one, le_rfl⟩, z, hz1, not_lt.mp hbad⟩
  have hAne : A.Nonempty := ⟨1, hz_mem⟩
  have hAbb : BddBelow A := ⟨0, fun _ hs => hs.1.1⟩
  set sStar : ℝ := sInf A
  have hsStar_ge0 : 0 ≤ sStar := le_csInf hAne fun _ hs => hs.1.1
  have hsStar_le1 : sStar ≤ 1 := csInf_le hAbb hz_mem
  have hseq : ∀ m : ℕ, ∃ s ∈ A, sStar ≤ s ∧ s < sStar + (m + 1 : ℝ)⁻¹ := by
    intro m
    have hpos_m : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨s, hsA, hslt⟩ := (csInf_lt_iff hAbb hAne).mp (lt_add_of_pos_right sStar hpos_m)
    exact ⟨s, hsA, csInf_le hAbb hsA, hslt⟩
  choose sm hsm_mem hsm_ge hsm_lt using hseq
  choose zm hzm_ev hzm_im using fun m => (hsm_mem m).2
  have hzm_ball : ∀ m, zm m ∈ Metric.closedBall (0 : ℂ) M := fun m => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM (sm m) (hsm_mem m).1 (zm m)
      ((Polynomial.mem_roots (hR_deg_lc (sm m)).2.2).mpr (hzm_ev m))
  obtain ⟨zStar, _, φ, hφ, hzφ⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hzm_ball
  have hsm_tend : Tendsto sm atTop (𝓝 sStar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hsm_ge
      (fun m => (hsm_lt m).le)
    have h0 : Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add h0
  have hsφ_tend : Tendsto (sm ∘ φ) atTop (𝓝 sStar) := hsm_tend.comp hφ.tendsto_atTop
  have hpair_tend : Tendsto (fun m => (sm (φ m), zm (φ m))) atTop (𝓝 (sStar, zStar)) :=
    hsφ_tend.prodMk_nhds hzφ
  have hev_cont : Continuous (fun q : ℝ × ℂ => (R q.1).eval q.2) := by
    simp_rw [R, eval_cLinePoly]
    exact continuous_aeval_pair h _ fun k =>
      (continuous_snd.mul continuous_const).add
        (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul
          continuous_const))
  have hev_star : (R sStar).eval zStar = 0 := by
    have htend := (hev_cont.tendsto (sStar, zStar)).comp hpair_tend
    have h0 : Tendsto (fun m => (R (sm (φ m))).eval (zm (φ m))) atTop (𝓝 0) := by
      have hconst : (fun m => (R (sm (φ m))).eval (zm (φ m))) = fun _ => 0 :=
        funext fun m => hzm_ev (φ m)
      rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htend h0
  have hzStar_im_nn : 0 ≤ zStar.im :=
    ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hzφ)
      (Eventually.of_forall fun m => hzm_im (φ m))
  have hzStar_im_pos : 0 < zStar.im := by
    refine lt_of_le_of_ne hzStar_im_nn (fun him0 => ?_)
    have hz_real : zStar = (zStar.re : ℂ) := by
      apply Complex.ext <;> simp [him0.symm]
    rw [hz_real] at hev_star
    exact hR_real sStar zStar.re hev_star
  have hsStar_pos : 0 < sStar := by
    refine lt_of_le_of_ne hsStar_ge0 (fun hs0 => ?_)
    rw [← hs0] at hev_star
    exact absurd (hR_zero zStar hev_star) (not_lt.mpr hzStar_im_nn)
  have hbelow : ∀ s ∈ Set.Ico 0 sStar,
      |MvPolynomial.eval w h| * zStar.im ^ d ≤ ‖(R s).eval zStar‖ := by
    intro s hs
    have hs_notA : s ∉ A := fun hsA => absurd (csInf_le hAbb hsA) (not_le.mpr hs.2)
    have hsp_s : (R s).Splits := IsAlgClosed.splits (R s)
    have hfac : (R s).eval zStar = (MvPolynomial.eval w h : ℂ) *
        ((R s).roots.map fun ζ => zStar - ζ).prod := by
      conv_lhs => rw [hsp_s.eq_prod_roots, (hR_deg_lc s).2.1]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map]
    rw [hfac, norm_mul, norm_multiset_prod, Multiset.map_map, Complex.norm_real,
      Real.norm_eq_abs]
    gcongr
    have hcard : (R s).roots.card = d :=
      hsp_s.natDegree_eq_card_roots.symm.trans (hR_deg_lc s).1
    have hprod_ge : ∀ m : Multiset ℂ, (∀ ζ ∈ m, ζ.im < 0) →
        zStar.im ^ m.card ≤ (m.map fun ζ => ‖zStar - ζ‖).prod := by
      intro m hm
      induction m using Multiset.induction with
      | empty => simp
      | cons a m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        have ha_lt : a.im < 0 := hm a (Multiset.mem_cons_self _ _)
        have ha_ge : zStar.im ≤ ‖zStar - a‖ := by
          have h1 : zStar.im ≤ zStar.im - a.im := by linarith
          have h2 : zStar.im - a.im = (zStar - a).im := by simp
          have h3 : |(zStar - a).im| ≤ ‖zStar - a‖ := Complex.abs_im_le_norm _
          exact h1.trans (h2 ▸ (le_abs_self _).trans h3)
        exact mul_le_mul ha_ge (ih fun ζ hζ => hm ζ (Multiset.mem_cons_of_mem hζ))
          (pow_nonneg hzStar_im_pos.le _) (norm_nonneg _)
    simpa [hcard] using hprod_ge (R s).roots fun ζ hζ => by
      by_contra him_ge
      push Not at him_ge
      apply hs_notA
      refine ⟨⟨hs.1, hs.2.le.trans hsStar_le1⟩, ζ, ?_, him_ge⟩
      exact (Polynomial.mem_roots (hR_deg_lc s).2.2).mp hζ
  let uk (k : ℕ) : ℝ := sStar * (1 - (k + 2 : ℝ)⁻¹)
  have huk_mem : ∀ k, uk k ∈ Set.Ico 0 sStar := fun k => by
    have hk2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by norm_cast; omega
    have hinv_lt1 : (k + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hinv_pos : 0 < (k + 2 : ℝ)⁻¹ := by positivity
    refine ⟨mul_nonneg hsStar_pos.le (sub_nonneg.mpr hinv_lt1.le), ?_⟩
    nlinarith
  have huk_tend : Tendsto uk atTop (𝓝 sStar) := by
    have h0 : Tendsto (fun k : ℕ => (k + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht := (tendsto_const_nhds (x := sStar)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    simpa [uk] using ht
  have hev_uk_tend : Tendsto (fun k => ‖(R (uk k)).eval zStar‖) atTop (𝓝 0) := by
    have hpair : Tendsto (fun k => (uk k, zStar)) atTop (𝓝 (sStar, zStar)) :=
      huk_tend.prodMk_nhds tendsto_const_nhds
    have ht := (hev_cont.norm.tendsto (sStar, zStar)).comp hpair
    change Tendsto (fun k => ‖(R (uk k)).eval zStar‖) atTop (𝓝 ‖(R sStar).eval zStar‖) at ht
    rw [hev_star, norm_zero] at ht
    exact ht
  have hpos_lb : 0 < |MvPolynomial.eval w h| * zStar.im ^ d :=
    mul_pos (abs_pos.mpr hw_ne) (pow_pos hzStar_im_pos d)
  have hlim_ge := ge_of_tendsto hev_uk_tend
    (Eventually.of_forall fun k => hbelow (uk k) (huk_mem k))
  linarith

private lemma gardings_hyperbolic {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e w : ι → ℝ}
    (hh : IsHyperbolic h d e) (hw : w ∈ openCone h e) :
    IsHyperbolic h d w := by
  have hw_pos : 0 < MvPolynomial.eval w h := eval_pos_of_mem_openCone hh hw
  have hw_ne : MvPolynomial.eval w h ≠ 0 := hw_pos.ne'
  refine ⟨hh.1, hw_pos, fun x => ?_⟩
  by_cases hd0 : d = 0
  · apply Polynomial.Splits.of_natDegree_le_one
    exact (natDegree_lineRestrict_le_and_coeff hh.1 w x).1.trans (by omega)
  rw [splits_iff_no_upperHalfPlane_root (lineRestrict_ne_zero hh.1 hw_ne x)]
  intro z₀ hz₀ hev0
  let ε (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (by positivity)
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Qn (n : ℕ) : Polynomial ℂ := cLinePoly h (fun k => (w k : ℂ))
    (fun k => Complex.I * (ε n : ℂ) * (e k : ℂ) - (x k : ℂ))
  have hQn_lb : ∀ n, |MvPolynomial.eval w h| * z₀.im ^ d ≤ ‖(Qn n).eval z₀‖ := by
    intro n
    have hlc := natDegree_cLinePoly_le_and_coeff hh.1 (fun k => (w k : ℂ))
      (fun k => Complex.I * (ε n : ℂ) * (e k : ℂ) - (x k : ℂ))
    rw [aeval_ofReal_eq_eval] at hlc
    have hwc : (MvPolynomial.eval w h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_ne
    have hnd : (Qn n).natDegree = d :=
      le_antisymm hlc.1 (Polynomial.le_natDegree_of_ne_zero (hlc.2.symm ▸ hwc))
    have hlead : (Qn n).leadingCoeff = (MvPolynomial.eval w h : ℂ) := by
      rw [Polynomial.leadingCoeff, hnd, hlc.2]
    have hne : Qn n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hlead.symm ▸ hwc)
    have hsp_n : (Qn n).Splits := IsAlgClosed.splits (Qn n)
    have hfac : (Qn n).eval z₀ = (MvPolynomial.eval w h : ℂ) *
        ((Qn n).roots.map fun ζ => z₀ - ζ).prod := by
      conv_lhs => rw [hsp_n.eq_prod_roots, hlead]
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map]
    rw [hfac, norm_mul, norm_multiset_prod, Multiset.map_map, Complex.norm_real,
      Real.norm_eq_abs]
    gcongr
    have hcard : (Qn n).roots.card = d := hsp_n.natDegree_eq_card_roots.symm.trans hnd
    have hprod_ge : ∀ m : Multiset ℂ, (∀ ζ ∈ m, ζ.im < 0) →
        z₀.im ^ m.card ≤ (m.map fun ζ => ‖z₀ - ζ‖).prod := by
      intro m hm
      induction m using Multiset.induction with
      | empty => simp
      | cons a m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        have ha_lt : a.im < 0 := hm a (Multiset.mem_cons_self _ _)
        have ha_ge : z₀.im ≤ ‖z₀ - a‖ := by
          have h1 : z₀.im ≤ z₀.im - a.im := by linarith
          have h2 : z₀.im - a.im = (z₀ - a).im := by simp
          exact h1.trans (h2 ▸ (le_abs_self _).trans (Complex.abs_im_le_norm _))
        exact mul_le_mul ha_ge (ih fun ζ hζ => hm ζ (Multiset.mem_cons_of_mem hζ))
          (pow_nonneg hz₀.le _) (norm_nonneg _)
    simpa [hcard] using hprod_ge (Qn n).roots fun ζ hζ =>
      gardings_cLinePoly_im_lt_zero hh hw hw_ne hd0 x (hε_pos n) ζ
        ((Polynomial.mem_roots hne).mp hζ)
  have hQn_tend : Tendsto (fun n => ‖(Qn n).eval z₀‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun c : ℝ =>
        MvPolynomial.aeval (fun k => z₀ * (w k : ℂ) +
          (Complex.I * (c : ℂ) * (e k : ℂ) - (x k : ℂ))) h) :=
      continuous_aeval_real h (fun c k => z₀ * (w k : ℂ) +
        (Complex.I * (c : ℂ) * (e k : ℂ) - (x k : ℂ))) fun k =>
        continuous_const.add
          (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).sub
            continuous_const)
    have hlim0 : MvPolynomial.aeval (fun k => z₀ * (w k : ℂ) +
        (Complex.I * ((0 : ℝ) : ℂ) * (e k : ℂ) - (x k : ℂ))) h = 0 := by
      rw [show (fun k => z₀ * (w k : ℂ) +
          (Complex.I * ((0 : ℝ) : ℂ) * (e k : ℂ) - (x k : ℂ))) =
          fun k => z₀ * (w k : ℂ) - (x k : ℂ) from by funext k; simp; ring,
        ← eval₂_lineRestrict_map]
      exact hev0
    have ht := (hcont.norm.tendsto 0).comp hε_tend
    dsimp only [Function.comp_def] at ht
    rw [hlim0, norm_zero] at ht
    simp_rw [Qn, eval_cLinePoly]
    exact ht
  have hpos_lb : 0 < |MvPolynomial.eval w h| * z₀.im ^ d :=
    mul_pos (abs_pos.mpr hw_ne) (pow_pos hz₀ d)
  have hlim_ge := ge_of_tendsto hQn_tend (Eventually.of_forall hQn_lb)
  linarith

private lemma gardings_openCone_subset {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e w : ι → ℝ}
    (hh : IsHyperbolic h d e) (hw : w ∈ openCone h e) (hhw : IsHyperbolic h d w) :
    openCone h e ⊆ openCone h w := by
  have hw_ne : MvPolynomial.eval w h ≠ 0 := hhw.2.1.ne'
  intro u hu
  let seg (s : ℝ) : ι → ℝ := (1 - s) • e + s • u
  have hseg_ne : ∀ s : ℝ, lineRestrict h w (seg s) ≠ 0 :=
    fun s => lineRestrict_ne_zero hh.1 hw_ne (seg s)
  have hseg_eval_ne0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (lineRestrict h w (seg s)).eval 0 ≠ 0 := by
    intro s hs
    rw [eval_lineRestrict]
    have hsm : (fun k => (0 : ℝ) * w k - seg s k) = (-1 : ℝ) • seg s := by funext k; simp
    rw [hsm, hh.1.eval_smul]
    exact mul_ne_zero (pow_ne_zero d (by norm_num))
      (eval_pos_of_mem_openCone hh (openCone_seg_e hh hu hs.1 hs.2)).ne'
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ r ∈ (lineRestrict h w (seg s)).roots, |r| ≤ M := by
    let boundFn : ℝ → ℝ := fun s =>
      1 + (∑ i ∈ Finset.range d, |(lineRestrict h w (seg s)).coeff i|) / |MvPolynomial.eval w h|
    have hcont : Continuous boundFn := by
      refine continuous_const.add ((continuous_finset_sum _ fun i _ => ?_).div_const _)
      exact (continuous_coeff_lineRestrict h w seg
        (fun k => ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)) i).abs
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.bddAbove_image hcont.continuousOn)
    refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right _ _), fun s hs r hr => ?_⟩
    have hcauchy := abs_root_le_cauchy hr
    rw [natDegree_lineRestrict_eq hh.1 hw_ne, leadingCoeff_lineRestrict hh.1 hw_ne] at hcauchy
    exact hcauchy.trans ((hM₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _))
  obtain ⟨M, _, hM⟩ := hbdd
  let B : Set ℝ :=
    { s ∈ Set.Icc (0 : ℝ) 1 | ∃ r : ℝ, (lineRestrict h w (seg s)).eval r = 0 ∧ r ≤ 0 }
  intro r₀ hr₀
  by_contra hle0
  push Not at hle0
  have h1B : (1 : ℝ) ∈ B := by
    refine ⟨⟨zero_le_one, le_rfl⟩, r₀, ?_, hle0⟩
    have hseg1 : seg 1 = u := by funext k; simp [seg]
    rw [hseg1]
    exact (Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hw_ne u)).mp hr₀
  have hBne : B.Nonempty := ⟨1, h1B⟩
  have hBbb : BddBelow B := ⟨0, fun _ hs => hs.1.1⟩
  set sStar : ℝ := sInf B
  have hsStar_ge0 : 0 ≤ sStar := le_csInf hBne fun _ hs => hs.1.1
  have hsStar_le1 : sStar ≤ 1 := csInf_le hBbb h1B
  have hseq : ∀ m : ℕ, ∃ s ∈ B, sStar ≤ s ∧ s < sStar + (m + 1 : ℝ)⁻¹ := by
    intro m
    have hpos_m : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨s, hsB, hslt⟩ := (csInf_lt_iff hBbb hBne).mp (lt_add_of_pos_right sStar hpos_m)
    exact ⟨s, hsB, csInf_le hBbb hsB, hslt⟩
  choose sm hsm_mem hsm_ge hsm_lt using hseq
  choose rm hrm_ev hrm_le using fun m => (hsm_mem m).2
  have hrm_ball : ∀ m, rm m ∈ Metric.closedBall (0 : ℝ) M := fun m => by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hM (sm m) (hsm_mem m).1 (rm m) ((Polynomial.mem_roots (hseg_ne (sm m))).mpr (hrm_ev m))
  obtain ⟨rStar, _, φ, hφ, hrφ⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hrm_ball
  have hsm_tend : Tendsto sm atTop (𝓝 sStar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hsm_ge
      (fun m => (hsm_lt m).le)
    have h0 : Tendsto (fun m : ℕ => (m + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add h0
  have hev_cont : Continuous (fun q : ℝ × ℝ => (lineRestrict h w (seg q.1)).eval q.2) := by
    have hsum_eval : ∀ q : ℝ × ℝ, (lineRestrict h w (seg q.1)).eval q.2 =
        ∑ i ∈ Finset.range (d + 1), (lineRestrict h w (seg q.1)).coeff i * q.2 ^ i := fun q => by
      rw [← Nat.succ_eq_add_one]
      exact (lineRestrict h w (seg q.1)).eval_eq_sum_range'
        (Nat.lt_succ_of_le (natDegree_lineRestrict_le_and_coeff hh.1 w (seg q.1)).1) q.2
    simp_rw [hsum_eval]
    refine continuous_finset_sum (M := ℝ) _ fun i _ => ?_
    have hc : Continuous (fun q : ℝ × ℝ => (lineRestrict h w (seg q.1)).coeff i) :=
      (continuous_coeff_lineRestrict h w seg
        (fun k => ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)) i).comp continuous_fst
    exact hc.mul (continuous_snd.pow i)
  have hev_star : (lineRestrict h w (seg sStar)).eval rStar = 0 := by
    have hpair : Tendsto (fun m => (sm (φ m), rm (φ m))) atTop (𝓝 (sStar, rStar)) :=
      (hsm_tend.comp hφ.tendsto_atTop).prodMk_nhds hrφ
    have htend := (hev_cont.tendsto (sStar, rStar)).comp hpair
    have h0 : Tendsto (fun m => (lineRestrict h w (seg (sm (φ m)))).eval (rm (φ m))) atTop
        (𝓝 0) := by
      have hconst : (fun m => (lineRestrict h w (seg (sm (φ m)))).eval (rm (φ m))) =
          fun _ => 0 := funext fun m => hrm_ev (φ m)
      rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htend h0
  have hrStar_le : rStar ≤ 0 :=
    le_of_tendsto hrφ (Eventually.of_forall fun m => hrm_le (φ m))
  have hrStar_neg : rStar < 0 := by
    refine lt_of_le_of_ne hrStar_le (fun hr0' => ?_)
    rw [hr0'] at hev_star
    exact hseg_eval_ne0 sStar ⟨hsStar_ge0, hsStar_le1⟩ hev_star
  have hsStar_pos : 0 < sStar := by
    refine lt_of_le_of_ne hsStar_ge0 (fun hs0 => ?_)
    rw [← hs0] at hev_star
    have hseg0 : seg 0 = e := by funext k; simp [seg]
    have hev_e : (lineRestrict h w e).eval rStar = 0 := hseg0 ▸ hev_star
    have hr_pos := self_mem_openCone_of_mem hh hw hw_ne rStar
      ((Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hw_ne e)).mpr hev_e)
    linarith
  have hbelow : ∀ s ∈ Set.Ico 0 sStar,
      |MvPolynomial.eval w h| * (-rStar) ^ d ≤ |(lineRestrict h w (seg s)).eval rStar| := by
    intro s hs
    have hs_notB : s ∉ B := fun hsB => absurd (csInf_le hBbb hsB) (not_le.mpr hs.2)
    have hsp_s := hhw.2.2 (seg s)
    have abs_multiset_prod : ∀ m : Multiset ℝ, |m.prod| = (m.map abs).prod := by
      intro m
      induction m using Multiset.induction with
      | empty => simp
      | cons a m ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, abs_mul, ih]
    rw [eval_eq_leadingCoeff_mul_prod_roots hsp_s rStar, leadingCoeff_lineRestrict hh.1 hw_ne,
      abs_mul, abs_multiset_prod, Multiset.map_map]
    gcongr
    have hcard : (lineRestrict h w (seg s)).roots.card = d :=
      hsp_s.natDegree_eq_card_roots.symm.trans (natDegree_lineRestrict_eq hh.1 hw_ne _)
    have hprod_ge : ∀ m : Multiset ℝ, (∀ r ∈ m, 0 < r) →
        (-rStar) ^ m.card ≤ (m.map fun r => |rStar - r|).prod := by
      intro m hm
      induction m using Multiset.induction with
      | empty => simp
      | cons a m ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
        have ha_pos := hm a (Multiset.mem_cons_self _ _)
        have ha_ge : -rStar ≤ |rStar - a| := by
          rw [abs_of_neg (by linarith)]
          linarith
        exact mul_le_mul ha_ge (ih fun r hr => hm r (Multiset.mem_cons_of_mem hr))
          (pow_nonneg (by linarith) _) (abs_nonneg _)
    simpa [hcard] using hprod_ge (lineRestrict h w (seg s)).roots fun r hr => by
      by_contra hr_le
      push Not at hr_le
      exact hs_notB ⟨⟨hs.1, hs.2.le.trans hsStar_le1⟩, r,
        (Polynomial.mem_roots (hseg_ne s)).mp hr, hr_le⟩
  let uk (k : ℕ) : ℝ := sStar * (1 - (k + 2 : ℝ)⁻¹)
  have huk_mem : ∀ k, uk k ∈ Set.Ico 0 sStar := fun k => by
    have hk2 : (2 : ℝ) ≤ (k + 2 : ℝ) := by norm_cast; omega
    have hinv_lt1 : (k + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    refine ⟨mul_nonneg hsStar_pos.le (sub_nonneg.mpr hinv_lt1.le), ?_⟩
    nlinarith [inv_pos.mpr (show (0 : ℝ) < k + 2 by positivity)]
  have huk_tend : Tendsto uk atTop (𝓝 sStar) := by
    have h0 : Tendsto (fun k : ℕ => (k + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht := (tendsto_const_nhds (x := sStar)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    simpa [uk] using ht
  have hev_uk_tend :
      Tendsto (fun k => |(lineRestrict h w (seg (uk k))).eval rStar|) atTop (𝓝 0) := by
    have hpair : Tendsto (fun k => (uk k, rStar)) atTop (𝓝 (sStar, rStar)) :=
      huk_tend.prodMk_nhds tendsto_const_nhds
    have ht := (hev_cont.abs.tendsto (sStar, rStar)).comp hpair
    change Tendsto (fun k => |(lineRestrict h w (seg (uk k))).eval rStar|) atTop
      (𝓝 |(lineRestrict h w (seg sStar)).eval rStar|) at ht
    rw [hev_star, abs_zero] at ht
    exact ht
  have hpos_lb : 0 < |MvPolynomial.eval w h| * (-rStar) ^ d :=
    mul_pos (abs_pos.mpr hw_ne) (pow_pos (by linarith) d)
  have hlim_ge :=
    ge_of_tendsto hev_uk_tend (Eventually.of_forall fun k => hbelow (uk k) (huk_mem k))
  linarith

/-- **Gårding's Theorem**: every vector `w` in the open hyperbolicity cone `openCone h e` is itself
a hyperbolic direction for `h` with identical open and closed hyperbolicity cones. -/
theorem gardings_theorem {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e w : ι → ℝ}
    (hh : IsHyperbolic h d e) (hw : w ∈ openCone h e) :
    IsHyperbolic h d w ∧ openCone h w = openCone h e ∧ closedCone h w = closedCone h e := by
  have hhw := gardings_hyperbolic hh hw
  have he_sub_w := gardings_openCone_subset hh hw hhw
  have he_in_w : e ∈ openCone h w := self_mem_openCone_of_mem hh hw hhw.2.1.ne'
  have hw_sub_e := gardings_openCone_subset hhw he_in_w hh
  have hopen : openCone h w = openCone h e := Set.Subset.antisymm hw_sub_e he_sub_w
  have hclosed_sub : ∀ {a b : ι → ℝ}, IsHyperbolic h d a → IsHyperbolic h d b →
      openCone h a = openCone h b → closedCone h a ⊆ closedCone h b := by
    intro a b ha hb hop x hx r hr
    by_cases hd0 : d = 0
    · subst hd0
      have hnd : (lineRestrict h b x).natDegree = 0 := natDegree_lineRestrict_eq hb.1 hb.2.1.ne' x
      rw [Polynomial.eq_C_of_natDegree_eq_zero hnd, Polynomial.roots_C] at hr
      simp at hr
    let yn (n : ℕ) : ι → ℝ := x + (n + 1 : ℝ)⁻¹ • a
    have hyn_mem : ∀ n, yn n ∈ closedCone h b := fun n =>
      openCone_subset_closedCone h b (hop ▸ mem_openCone_of_mem_closedCone_add_pos ha hx
        (inv_pos.mpr (by positivity)))
    have hf_conv : ∀ i ≤ d, Tendsto (fun n => (lineRestrict h b (yn n)).coeff i) atTop
        (𝓝 ((lineRestrict h b x).coeff i)) := by
      intro i _
      have hcont := continuous_coeff_lineRestrict h b
        (fun s => x + s • a) (fun k => continuous_const.add (continuous_id.mul continuous_const)) i
      have h0 : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim := (hcont.tendsto 0).comp h0
      rw [zero_smul, add_zero] at hlim
      exact hlim
    have hsr := splits_and_tendsto_sortedRoots (d := d)
      (fun n => hb.2.2 (yn n)) (fun n => natDegree_lineRestrict_eq hb.1 hb.2.1.ne' (yn n))
      (natDegree_lineRestrict_eq hb.1 hb.2.1.ne' x)
      (Polynomial.leadingCoeff_ne_zero.mpr (lineRestrict_ne_zero hb.1 hb.2.1.ne' x)) hf_conv
    have hr_mem : r ∈ (lineRestrict h b x).roots := hr
    rw [← sortedRoots_multiset_eq (hb.2.2 x) (natDegree_lineRestrict_eq hb.1 hb.2.1.ne' x),
      Multiset.mem_map] at hr_mem
    obtain ⟨j, _, rfl⟩ := hr_mem
    refine ge_of_tendsto (hsr.2 j) (Eventually.of_forall fun n => hyn_mem n _ ?_)
    rw [← sortedRoots_multiset_eq (hb.2.2 (yn n))
      (natDegree_lineRestrict_eq hb.1 hb.2.1.ne' (yn n))]
    exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ_val _, rfl⟩
  have hclosed : closedCone h w = closedCone h e :=
    Set.Subset.antisymm (hclosed_sub hhw hh hopen) (hclosed_sub hh hhw hopen.symm)
  exact ⟨hhw, hopen, hclosed⟩

theorem openCone_add {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {x y : ι → ℝ} (hx : x ∈ openCone h e) (hy : y ∈ openCone h e) :
    x + y ∈ openCone h e := by
  obtain ⟨hhy, hopen, _⟩ := gardings_theorem hh hy
  have hx_y : x ∈ openCone h y := hopen.symm ▸ hx
  have hxy_y : x + (1 : ℝ) • y ∈ openCone h y := mem_openCone_add_nonneg_smul hhy hx_y zero_le_one
  rw [one_smul] at hxy_y
  exact hopen ▸ hxy_y

theorem openCone_add_closedCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {x y : ι → ℝ} (hx : x ∈ openCone h e) (hy : y ∈ closedCone h e) :
    x + y ∈ openCone h e := by
  obtain ⟨hhx, hopen, hclosed⟩ := gardings_theorem hh hx
  have hy_x : y ∈ closedCone h x := hclosed.symm ▸ hy
  have hyx : y + (1 : ℝ) • x ∈ openCone h x :=
    mem_openCone_of_mem_closedCone_add_pos hhx hy_x zero_lt_one
  rw [one_smul, add_comm] at hyx
  exact hopen ▸ hyx

theorem closedCone_add {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) {x y : ι → ℝ} (hx : x ∈ closedCone h e) (hy : y ∈ closedCone h e) :
    x + y ∈ closedCone h e := by
  rw [mem_closedCone_iff_forall_pos_add_mem_openCone hh]
  intro s hs
  have hs2 : 0 < s / 2 := half_pos hs
  have hx' := mem_openCone_of_mem_closedCone_add_pos hh hx hs2
  have hy' := mem_openCone_of_mem_closedCone_add_pos hh hy hs2
  have hrew : (x + y) + s • e = (x + (s / 2) • e) + (y + (s / 2) • e) := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrew]
  exact openCone_add hh hx' hy'

theorem zero_mem_closedCone {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) : (0 : ι → ℝ) ∈ closedCone h e := by
  intro r hr
  rw [lineRestrict_zero hh.1 e, Polynomial.roots_C_mul _ hh.2.1.ne', Polynomial.roots_X_pow] at hr
  have hr0 : r = 0 := by simpa using (Multiset.mem_nsmul.mp hr).2
  linarith

theorem closedCone_sum {ι α : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (S : Finset α) (u : α → ι → ℝ)
    (hu : ∀ i ∈ S, u i ∈ closedCone h e) :
    ∑ i ∈ S, u i ∈ closedCone h e := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact zero_mem_closedCone hh
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact closedCone_add hh (hu a (Finset.mem_insert_self a s))
      (ih fun i hi => hu i (Finset.mem_insert_of_mem hi))

theorem hyperbolicNorm_nonneg {ι : Type*} (h : MvPolynomial ι ℝ) (e x : ι → ℝ) :
    0 ≤ hyperbolicNorm h e x := by
  by_cases hs : (lineRestrict h e x).roots.toFinset.Nonempty
  · rw [hyperbolicNorm_eq_sup' hs]
    obtain ⟨r, hr⟩ := hs
    exact (abs_nonneg r).trans (Finset.le_sup' abs hr)
  · rw [hyperbolicNorm_eq_zero_of_empty hs]

theorem hyperbolicNorm_zero {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) : hyperbolicNorm h e 0 = 0 := by
  refine le_antisymm ((hyperbolicNorm_le_iff_abs_roots h e 0 le_rfl).mpr fun t ht => ?_)
    (hyperbolicNorm_nonneg h e 0)
  rw [lineRestrict_zero hh.1 e, Polynomial.roots_C_mul _ hh.2.1.ne',
    Polynomial.roots_X_pow] at ht
  have ht0 : t = 0 := by simpa using (Multiset.mem_nsmul.mp ht).2
  simp [ht0]

theorem hyperbolicNorm_neg {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (x : ι → ℝ) :
    hyperbolicNorm h e (-x) = hyperbolicNorm h e x := by
  have hroots : (lineRestrict h e (-x)).roots = (lineRestrict h e x).roots.map Neg.neg := by
    rw [← lineRestrictAdd_eq_lineRestrict_neg, lineRestrictAdd_eq_comp_neg hh.1 e x,
      Polynomial.roots_C_mul _ (pow_ne_zero d (by norm_num))]
    exact roots_comp_neg_X (hh.2.2 x)
  have hfs : (lineRestrict h e (-x)).roots.toFinset =
      (lineRestrict h e x).roots.toFinset.image Neg.neg := by
    ext r
    simp [hroots, eq_comm]
  by_cases hs : (lineRestrict h e x).roots.toFinset.Nonempty
  · have hsi : ((lineRestrict h e x).roots.toFinset.image Neg.neg).Nonempty := by
      obtain ⟨r, hr⟩ := hs
      exact ⟨-r, Finset.mem_image_of_mem _ hr⟩
    have hsi' : (lineRestrict h e (-x)).roots.toFinset.Nonempty := by rwa [hfs]
    rw [hyperbolicNorm_eq_sup' hsi', hyperbolicNorm_eq_sup' hs]
    simp_rw [hfs, Finset.sup'_image]
    congr 1
    ext r
    simp [abs_neg]
  · have hsi : ¬(lineRestrict h e (-x)).roots.toFinset.Nonempty := by
      rw [hfs]
      simpa using hs
    rw [hyperbolicNorm_eq_zero_of_empty hsi, hyperbolicNorm_eq_zero_of_empty hs]

theorem hyperbolicNorm_le_iff_cones {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (x : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    hyperbolicNorm h e x ≤ s ↔ s • e - x ∈ closedCone h e ∧ s • e + x ∈ closedCone h e := by
  have hroots_sub : ∀ r : ℝ, r ∈ (lineRestrict h e (s • e - x)).roots ↔
      s - r ∈ (lineRestrict h e x).roots := by
    intro r
    rw [Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' _),
      Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' x),
      Polynomial.IsRoot.def, Polynomial.IsRoot.def, eval_lineRestrict, eval_lineRestrict]
    have hsm : (fun k => r * e k - (s • e - x) k) = (-1 : ℝ) • (fun k => (s - r) * e k - x k) := by
      funext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hsm, hh.1.eval_smul]
    constructor
    · intro h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero d (by norm_num))
    · intro h0
      rw [h0, mul_zero]
  have hroots_add : ∀ r : ℝ, r ∈ (lineRestrict h e (s • e + x)).roots ↔
      r - s ∈ (lineRestrict h e x).roots := by
    intro r
    rw [Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' _),
      Polynomial.mem_roots (lineRestrict_ne_zero hh.1 hh.2.1.ne' x),
      Polynomial.IsRoot.def, Polynomial.IsRoot.def, eval_lineRestrict, eval_lineRestrict]
    have hfeq : (fun k => r * e k - (s • e + x) k) = (fun k => (r - s) * e k - x k) := by
      funext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfeq]
  have hchar : (s • e - x ∈ closedCone h e ∧ s • e + x ∈ closedCone h e) ↔
      ∀ r ∈ (lineRestrict h e x).roots, |r| ≤ s := by
    constructor
    · rintro ⟨hsub, hadd⟩ r hr
      have h1 : 0 ≤ s - r := hsub (s - r) ((hroots_sub (s - r)).mpr (by simpa using hr))
      have h2 : 0 ≤ r + s := hadd (r + s) ((hroots_add (r + s)).mpr (by simpa using hr))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro hall
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · have := abs_le.mp (hall (s - r) ((hroots_sub r).mp hr))
        linarith
      · have := abs_le.mp (hall (r - s) ((hroots_add r).mp hr))
        linarith
  rw [hchar, ← hyperbolicNorm_le_iff_abs_roots h e x hs]

theorem hyperbolicNorm_add_le {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (x y : ι → ℝ) :
    hyperbolicNorm h e (x + y) ≤ hyperbolicNorm h e x + hyperbolicNorm h e y := by
  set a := hyperbolicNorm h e x
  set b := hyperbolicNorm h e y
  have ha : 0 ≤ a := hyperbolicNorm_nonneg h e x
  have hb : 0 ≤ b := hyperbolicNorm_nonneg h e y
  obtain ⟨hax1, hax2⟩ := (hyperbolicNorm_le_iff_cones hh x ha).mp le_rfl
  obtain ⟨hby1, hby2⟩ := (hyperbolicNorm_le_iff_cones hh y hb).mp le_rfl
  rw [hyperbolicNorm_le_iff_cones hh (x + y) (add_nonneg ha hb)]
  have h1 : (a + b) • e - (x + y) = (a • e - x) + (b • e - y) := by
    funext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : (a + b) • e + (x + y) = (a • e + x) + (b • e + y) := by
    funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h2]
  exact ⟨closedCone_add hh hax1 hby1, closedCone_add hh hax2 hby2⟩

theorem hyperbolicNorm_smul {ι : Type*} {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ}
    (hh : IsHyperbolic h d e) (c : ℝ) (x : ι → ℝ) :
    hyperbolicNorm h e (c • x) = |c| * hyperbolicNorm h e x := by
  by_cases hc : c = 0
  · subst hc
    rw [abs_zero, zero_mul, zero_smul, hyperbolicNorm_zero hh]
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  apply le_antisymm
  · rw [hyperbolicNorm_le_iff_cones hh (c • x)
      (mul_nonneg (abs_nonneg c) (hyperbolicNorm_nonneg h e x))]
    obtain ⟨hx1, hx2⟩ := (hyperbolicNorm_le_iff_cones hh x (hyperbolicNorm_nonneg h e x)).mp le_rfl
    constructor
    · by_cases h0 : 0 ≤ c
      · have : (|c| * hyperbolicNorm h e x) • e - c • x =
            |c| • (hyperbolicNorm h e x • e - x) := by
          funext k
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_of_nonneg h0]
          ring
        rw [this]
        exact closedCone_smul_nonneg hh hx1 (abs_nonneg c)
      · have h0' : c < 0 := not_le.mp h0
        have : (|c| * hyperbolicNorm h e x) • e - c • x =
            |c| • (hyperbolicNorm h e x • e + x) := by
          funext k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_of_neg h0']
          ring
        rw [this]
        exact closedCone_smul_nonneg hh hx2 (abs_nonneg c)
    · by_cases h0 : 0 ≤ c
      · have : (|c| * hyperbolicNorm h e x) • e + c • x =
            |c| • (hyperbolicNorm h e x • e + x) := by
          funext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_of_nonneg h0]
          ring
        rw [this]
        exact closedCone_smul_nonneg hh hx2 (abs_nonneg c)
      · have h0' : c < 0 := not_le.mp h0
        have : (|c| * hyperbolicNorm h e x) • e + c • x =
            |c| • (hyperbolicNorm h e x • e - x) := by
          funext k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_of_neg h0']
          ring
        rw [this]
        exact closedCone_smul_nonneg hh hx1 (abs_nonneg c)
  · refine (mul_le_mul_iff_of_pos_left (inv_pos.mpr hc_pos)).mp ?_
    have hinv : |c|⁻¹ * (|c| * hyperbolicNorm h e x) = hyperbolicNorm h e x := by
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    rw [hinv, hyperbolicNorm_le_iff_cones hh x (mul_nonneg (inv_nonneg.mpr hc_pos.le)
      (hyperbolicNorm_nonneg h e (c • x)))]
    obtain ⟨hc1, hc2⟩ := (hyperbolicNorm_le_iff_cones hh (c • x)
      (hyperbolicNorm_nonneg h e (c • x))).mp le_rfl
    constructor
    · by_cases h0 : 0 ≤ c
      · have : (|c|⁻¹ * hyperbolicNorm h e (c • x)) • e - x =
            |c|⁻¹ • (hyperbolicNorm h e (c • x) • e - c • x) := by
          funext k
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_of_nonneg h0]
          field_simp [show c ≠ 0 from hc]
        rw [this]
        exact closedCone_smul_nonneg hh hc1 (inv_nonneg.mpr hc_pos.le)
      · have h0' : c < 0 := not_le.mp h0
        have : (|c|⁻¹ * hyperbolicNorm h e (c • x)) • e - x =
            |c|⁻¹ • (hyperbolicNorm h e (c • x) • e + c • x) := by
          funext k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_of_neg h0']
          field_simp [show c ≠ 0 from hc]
          ring
        rw [this]
        exact closedCone_smul_nonneg hh hc2 (inv_nonneg.mpr hc_pos.le)
    · by_cases h0 : 0 ≤ c
      · have : (|c|⁻¹ * hyperbolicNorm h e (c • x)) • e + x =
            |c|⁻¹ • (hyperbolicNorm h e (c • x) • e + c • x) := by
          funext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_of_nonneg h0]
          field_simp [show c ≠ 0 from hc]
        rw [this]
        exact closedCone_smul_nonneg hh hc2 (inv_nonneg.mpr hc_pos.le)
      · have h0' : c < 0 := not_le.mp h0
        have : (|c|⁻¹ * hyperbolicNorm h e (c • x)) • e + x =
            |c|⁻¹ • (hyperbolicNorm h e (c • x) • e - c • x) := by
          funext k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_of_neg h0']
          field_simp [show c ≠ 0 from hc]
          ring
        rw [this]
        exact closedCone_smul_nonneg hh hc1 (inv_nonneg.mpr hc_pos.le)

/-- Linear restriction of a hyperbolic polynomial along a family `v : σ → ι → ℝ` in
`closedCone h e`, plus a base direction `v j₀ ∈ openCone h e` (or any positive combination), is
real-stable. -/
theorem isRealStable_hyperbolic_cone_sum {ι σ : Type*} [Fintype σ]
    {h : MvPolynomial ι ℝ} {d : ℕ} {e : ι → ℝ} (hh : IsHyperbolic h d e)
    (v : σ → ι → ℝ) (hv : ∀ j, v j ∈ closedCone h e)
    {j₀ : σ} (hj₀ : v j₀ ∈ openCone h e) :
    IsRealStable (MvPolynomial.eval₂Hom C (fun k => ∑ j : σ, C (v j k) * X j) h) := by
  classical
  let P := MvPolynomial.eval₂Hom C (fun k => ∑ j : σ, C (v j k) * X j) h
  rw [isRealStable_iff_lineRestrictMv]
  intro a b ha
  let dir : ι → ℝ := fun k => ∑ j : σ, a j * v j k
  have hdir_open : dir ∈ openCone h e := by
    have hsplit : dir = a j₀ • v j₀ + ∑ j ∈ Finset.univ.erase j₀, a j • v j := by
      funext k
      simp only [dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [← Finset.add_sum_erase Finset.univ (fun j => a j * v j k) (Finset.mem_univ j₀)]
    rw [hsplit]
    apply openCone_add_closedCone hh (openCone_smul_pos hh hj₀ (ha j₀))
    apply closedCone_sum hh
    intro j _
    exact closedCone_smul_nonneg hh (hv j) (ha j).le
  obtain ⟨hh_dir, _, _⟩ := gardings_theorem hh hdir_open
  let bvec : ι → ℝ := fun k => ∑ j : σ, b j * v j k
  have hline_eq : lineRestrictMv P a b = lineRestrictAdd h dir bvec := by
    apply Polynomial.funext
    intro t
    rw [eval_lineRestrictMv, eval_lineRestrictAdd]
    have hev : ∀ R : MvPolynomial ι ℝ,
        MvPolynomial.eval (fun j => a j * t + b j)
          (MvPolynomial.eval₂Hom C (fun k => ∑ j : σ, C (v j k) * X j) R) =
        MvPolynomial.eval (fun k => t * dir k + bvec k) R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
      | mul_X p k hp =>
        simp only [map_mul, MvPolynomial.eval₂Hom_X', map_sum, MvPolynomial.eval_C,
          MvPolynomial.eval_X, hp, dir, bvec]
        congr 1
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
    exact hev h
  rw [hline_eq]
  exact ⟨lineRestrictAdd_ne_zero hh_dir.1 hh_dir.2.1.ne' bvec, splits_lineRestrictAdd hh_dir bvec⟩

end

end CslibFrontier
