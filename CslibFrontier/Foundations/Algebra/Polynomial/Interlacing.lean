/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRooted

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interlacing Families of Real-Rooted Polynomials

This module proves the core interlacing-family theorems for univariate real-rooted polynomials:

1. `eval_derivative_pos_of_maxRoot_lt`: strict positivity of the derivative strictly above the
   largest root.
2. `card_roots_ge_le_one_of_convex_splits`: if every convex combination of two equal-degree
   positive-leading-coefficient polynomials splits over `ℝ`, then strictly above `maxRoot g`, the
   polynomial `f` has at most one root (counting multiplicity).
3. `interlacing_convex_comb`: for any convex combination `F = ∑ j ∈ s, c j • f j` of an
   interlacing family of equal-degree positive-leading-coefficient polynomials, there exists an
   active member `f j` with `maxRoot (f j) ≤ maxRoot F`, and for every threshold `τ > maxRoot F`,
   positivity of `(f j).eval τ` is equivalent to `maxRoot (f j) < τ` (giving the exact invariant
   for the deterministic threshold tree-walk algorithm).
-/

namespace CslibFrontier

open scoped BigOperators Topology
open Polynomial Filter Set

public section

/-- For a real-rooted polynomial `f` with positive leading coefficient and `x > maxRoot f`,
the derivative `f.derivative.eval x` is strictly positive whenever `0 < f.natDegree`. -/
theorem eval_derivative_pos_of_maxRoot_lt {f : ℝ[X]} (hf : f.Splits)
    (hlc : 0 < f.leadingCoeff) (hdeg : 0 < f.natDegree) {x : ℝ} (hx : maxRoot f < x) :
    0 < f.derivative.eval x := by
  have hpos_eval : 0 < f.eval x := eval_pos_of_maxRoot_lt hf hlc hx
  have hlog : f.derivative.eval x =
      f.eval x * (f.roots.map fun r => (x - r)⁻¹).sum := by
    have hgen : ∀ (s : Multiset ℝ), (∀ r ∈ s, x - r ≠ 0) →
        (s.map fun r => X - C r).prod.derivative.eval x =
        (s.map fun r => X - C r).prod.eval x * (s.map fun r => (x - r)⁻¹).sum := by
      intro s
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        intro hne
        have ha : x - a ≠ 0 := hne a (Multiset.mem_cons_self _ _)
        have hs : ∀ r ∈ s, x - r ≠ 0 := fun r hr => hne r (Multiset.mem_cons_of_mem hr)
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
          derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
          eval_add, eval_mul, eval_sub, eval_X, eval_C]
        rw [ih hs]
        field_simp [ha]
    have hne : ∀ r ∈ f.roots, x - r ≠ 0 := fun r hr =>
      (sub_pos.mpr ((le_maxRoot hr).trans_lt hx)).ne'
    have h1 : f.derivative.eval x =
        f.leadingCoeff * (f.roots.map fun r => X - C r).prod.derivative.eval x := by
      conv_lhs => rw [hf.eq_prod_roots]
      rw [derivative_C_mul, eval_mul, eval_C]
    have h2 : f.eval x = f.leadingCoeff * (f.roots.map fun r => X - C r).prod.eval x := by
      conv_lhs => rw [hf.eq_prod_roots]
      rw [eval_mul, eval_C]
    rw [h1, hgen f.roots hne, h2]
    ring
  rw [hlog]
  apply mul_pos hpos_eval
  have hmem : maxRoot f ∈ f.roots := maxRoot_mem_roots hf hdeg
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hmem
  rw [hs, Multiset.map_cons, Multiset.sum_cons]
  have h1 : 0 < (x - maxRoot f)⁻¹ := inv_pos.mpr (sub_pos.mpr hx)
  have h2 : 0 ≤ (s.map fun r => (x - r)⁻¹).sum := by
    apply Multiset.sum_nonneg
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    have hr_mem : r ∈ f.roots := by rw [hs]; exact Multiset.mem_cons_of_mem hr
    exact (inv_pos.mpr (sub_pos.mpr ((le_maxRoot hr_mem).trans_lt hx))).le
  linarith

private theorem card_roots_ge_le_one_case2 {f g : ℝ[X]} {D : ℕ} {L : ℝ}
    (hD : 0 < D) (hL : 0 < L) (hD2 : 2 ≤ D)
    (hf_sp : f.Splits) (hg_sp : g.Splits)
    (hf_deg : f.natDegree = D) (hf_lc : f.leadingCoeff = L) (hg_lc : g.leadingCoeff = L)
    (hconv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (C (1 - θ) * f + C θ * g).Splits)
    (hdeg_lc : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (C (1 - θ) * f + C θ * g).natDegree = D ∧ (C (1 - θ) * f + C θ * g).leadingCoeff = L)
    (h_tendsto : ∀ θ₀ ∈ Set.Icc (0 : ℝ) 1, ∀ (seq : ℕ → ℝ),
      (∀ k, seq k ∈ Set.Icc (0 : ℝ) 1) → Tendsto seq atTop (𝓝 θ₀) →
      ∀ i : Fin D, Tendsto (fun k => sortedRoots (C (1 - seq k) * f + C (seq k) * g) D i) atTop
        (𝓝 (sortedRoots (C (1 - θ₀) * f + C θ₀ * g) D i)))
    (hlt : sortedRoots f D ⟨1, by omega⟩ < sortedRoots f D ⟨0, hD⟩)
    (hg_lt_α₂ : maxRoot g < sortedRoots f D ⟨1, by omega⟩) : False := by
  let h (θ : ℝ) : ℝ[X] := C (1 - θ) * f + C θ * g
  set α₁ := sortedRoots f D ⟨0, hD⟩
  set α₂ := sortedRoots f D ⟨1, by omega⟩
  have hf_neg_mid : ∃ x₀ ∈ Set.Ioo α₂ α₁, f.eval x₀ < 0 := by
    refine ⟨(α₂ + α₁) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [eval_eq_leadingCoeff_mul_prod_sortedRoots hf_sp hf_deg, hf_lc]
    have hsplit_prod : ∏ i : Fin D, ((α₂ + α₁) / 2 - sortedRoots f D i) =
        ((α₂ + α₁) / 2 - α₁) *
          ∏ i ∈ Finset.univ.erase ⟨0, hD⟩, ((α₂ + α₁) / 2 - sortedRoots f D i) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
    rw [hsplit_prod]
    have hneg1 : (α₂ + α₁) / 2 - α₁ < 0 := by linarith
    have hpos_rest : 0 < ∏ i ∈ Finset.univ.erase ⟨0, hD⟩,
        ((α₂ + α₁) / 2 - sortedRoots f D i) := by
      apply Finset.prod_pos
      intro i hi
      have hi_ne : i ≠ ⟨0, hD⟩ := (Finset.mem_erase.mp hi).1
      have hi1 : (⟨1, by omega⟩ : Fin D) ≤ i := by
        change 1 ≤ i.1
        have : i.1 ≠ 0 := fun h0 => hi_ne (Fin.ext h0)
        omega
      have hle : sortedRoots f D i ≤ α₂ := sortedRoots_antitone hf_sp hf_deg hi1
      linarith
    exact mul_neg_of_pos_of_neg hL (mul_neg_of_neg_of_pos hneg1 hpos_rest)
  obtain ⟨x₀, hx₀, hfx₀⟩ := hf_neg_mid
  let S : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) 1 | ∃ y ∈ Set.Icc α₂ α₁, (h θ).eval y ≤ 0}
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, x₀, ⟨hx₀.1.le, hx₀.2.le⟩,
    by simp [h, hfx₀.le]⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hθ => hθ.1.2⟩
  set θs : ℝ := sSup S
  have hθs_pos : 0 < θs := by
    have hgx₀ : 0 < g.eval x₀ :=
      eval_pos_of_maxRoot_lt hg_sp (hg_lc.symm ▸ hL) (hg_lt_α₂.trans hx₀.1)
    set θ₁ : ℝ := (-f.eval x₀) / (2 * (g.eval x₀ - f.eval x₀))
    have hθ₁_pos : 0 < θ₁ := div_pos (by linarith) (by linarith)
    have hθ₁_le1 : θ₁ ≤ 1 := by
      dsimp [θ₁]
      rw [div_le_one (by linarith)]
      linarith
    have hθ₁_mem : θ₁ ∈ S := by
      refine ⟨⟨hθ₁_pos.le, hθ₁_le1⟩, x₀, ⟨hx₀.1.le, hx₀.2.le⟩, ?_⟩
      simp only [h, eval_add, eval_mul, eval_C]
      have hden : 0 < g.eval x₀ - f.eval x₀ := by linarith
      have hcalc : (1 - θ₁) * f.eval x₀ + θ₁ * g.eval x₀ = f.eval x₀ / 2 := by
        dsimp [θ₁]; field_simp [hden.ne']; ring
      linarith
    exact hθ₁_pos.trans_le (le_csSup hS_bdd hθ₁_mem)
  have hθs_lt1 : θs < 1 := by
    have hcomp : IsCompact (Set.Icc α₂ α₁) := isCompact_Icc
    have hne_I : (Set.Icc α₂ α₁).Nonempty := ⟨α₂, le_rfl, hlt.le⟩
    obtain ⟨ym, hym, hmin_g⟩ := hcomp.exists_isMinOn hne_I g.continuous.continuousOn
    obtain ⟨yM, _, hmax_f⟩ := hcomp.exists_isMaxOn hne_I f.continuous.neg.continuousOn
    have hgm : 0 < g.eval ym :=
      eval_pos_of_maxRoot_lt hg_sp (hg_lc.symm ▸ hL) (hg_lt_α₂.trans_le hym.1)
    set Mf : ℝ := max 1 (-f.eval yM)
    have hMf_pos : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set θ₂ : ℝ := Mf / (Mf + g.eval ym / 2)
    have hθ₂_lt1 : θ₂ < 1 := by
      dsimp [θ₂]; rw [div_lt_one (by linarith)]; linarith
    have hle_θ₂ : θs ≤ θ₂ := by
      apply csSup_le hS_ne
      intro θ hθ
      by_contra hgt
      push Not at hgt
      obtain ⟨y, hy, hy0⟩ := hθ.2
      have hgy : g.eval ym ≤ g.eval y := hmin_g hy
      have hfy : -Mf ≤ f.eval y := by
        have : -f.eval y ≤ -f.eval yM := hmax_f hy
        have : -f.eval yM ≤ Mf := le_max_right _ _
        linarith
      have hval : 0 < (h θ).eval y := by
        simp only [h, eval_add, eval_mul, eval_C]
        have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.1.2
        have h2 : (1 - θ) * f.eval y + θ * g.eval y ≥ (1 - θ) * (-Mf) + θ * g.eval ym := by
          nlinarith [hθ.1.1]
        have h3 : (1 - θ₂) * (-Mf) + θ₂ * g.eval ym > 0 := by
          have hden : 0 < Mf + g.eval ym / 2 := by linarith
          have hcalc : (1 - θ₂) * (-Mf) + θ₂ * g.eval ym =
              Mf * (g.eval ym / 2) / (Mf + g.eval ym / 2) := by
            dsimp [θ₂]; field_simp [hden.ne']; ring
          rw [hcalc]; positivity
        nlinarith
      linarith
    exact hle_θ₂.trans_lt hθ₂_lt1
  have hθs_mem : θs ∈ Set.Icc (0 : ℝ) 1 := ⟨hθs_pos.le, hθs_lt1.le⟩
  have h_gt_pos : ∀ θ ∈ Set.Ioc θs 1, ∀ y ∈ Set.Icc α₂ α₁, 0 < (h θ).eval y := by
    intro θ hθ y hy
    by_contra hle
    push Not at hle
    have hmemS : θ ∈ S := ⟨⟨hθs_pos.le.trans hθ.1.le, hθ.2⟩, y, hy, hle⟩
    exact hθ.1.not_ge (le_csSup hS_bdd hmemS)
  have hinv_add2_tend : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hex_y : ∃ y ∈ Set.Ioo α₂ α₁, (h θs).eval y = 0 := by
    have hex_seq : ∀ k : ℕ, ∃ θ ∈ S, θs - ((k + 1 : ℕ) : ℝ)⁻¹ < θ := fun k =>
      exists_lt_of_lt_csSup hS_ne (sub_lt_self θs (by positivity))
    let θseq (k : ℕ) : ℝ := Classical.choose (hex_seq k)
    have hθseq_S : ∀ k, θseq k ∈ S := fun k => (Classical.choose_spec (hex_seq k)).1
    have hθseq_gt : ∀ k, θs - ((k + 1 : ℕ) : ℝ)⁻¹ < θseq k :=
      fun k => (Classical.choose_spec (hex_seq k)).2
    have hθseq_le : ∀ k, θseq k ≤ θs := fun k => le_csSup hS_bdd (hθseq_S k)
    have hθseq_tend : Tendsto θseq atTop (𝓝 θs) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun k => (hθseq_gt k).le) hθseq_le
      have h0 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.sub h0
    let yseq (k : ℕ) : ℝ := Classical.choose (hθseq_S k).2
    have hyseq_mem : ∀ k, yseq k ∈ Set.Icc α₂ α₁ :=
      fun k => (Classical.choose_spec (hθseq_S k).2).1
    have hyseq_le0 : ∀ k, (h (θseq k)).eval (yseq k) ≤ 0 :=
      fun k => (Classical.choose_spec (hθseq_S k).2).2
    obtain ⟨y, hy_mem, ψ, hψ_mono, hy_tend⟩ := isCompact_Icc.tendsto_subseq hyseq_mem
    have hval_le0 : (h θs).eval y ≤ 0 := by
      have hconv_val : Tendsto (fun k => (h (θseq (ψ k))).eval (yseq (ψ k))) atTop
          (𝓝 ((h θs).eval y)) := by
        simp only [h, eval_add, eval_mul, eval_C]
        exact ((tendsto_const_nhds.sub (hθseq_tend.comp hψ_mono.tendsto_atTop)).mul
          (f.continuous.continuousAt.tendsto.comp hy_tend)).add
          ((hθseq_tend.comp hψ_mono.tendsto_atTop).mul
          (g.continuous.continuousAt.tendsto.comp hy_tend))
      exact le_of_tendsto hconv_val (Eventually.of_forall fun k => hyseq_le0 (ψ k))
    have hval_ge0 : 0 ≤ (h θs).eval y := by
      have hseq_r : ∀ k : ℕ, θs + (1 - θs) / ((k : ℝ) + 2) ∈ Set.Ioc θs 1 := by
        intro k
        have h1 : 0 < (1 - θs) / ((k : ℝ) + 2) := by positivity
        have h2 : (1 - θs) / ((k : ℝ) + 2) ≤ 1 - θs :=
          div_le_self (by linarith) (by linarith)
        exact ⟨by linarith, by linarith⟩
      have htend_r : Tendsto (fun k : ℕ => θs + (1 - θs) / ((k : ℝ) + 2)) atTop (𝓝 θs) := by
        have h0 : Tendsto (fun k : ℕ => (1 - θs) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 1 - θs)).mul hinv_add2_tend
        simpa using tendsto_const_nhds.add h0
      have hval_tend : Tendsto (fun k : ℕ => (h (θs + (1 - θs) / ((k : ℝ) + 2))).eval y) atTop
          (𝓝 ((h θs).eval y)) := by
        simp only [h, eval_add, eval_mul, eval_C]
        exact ((tendsto_const_nhds.sub htend_r).mul_const _).add (htend_r.mul_const _)
      exact ge_of_tendsto hval_tend
        (Eventually.of_forall fun k => (h_gt_pos _ (hseq_r k) y hy_mem).le)
    have hval0 : (h θs).eval y = 0 := le_antisymm hval_le0 hval_ge0
    have hf_endpoints : f.eval α₂ = 0 ∧ f.eval α₁ = 0 := by
      have hmem : ∀ i : Fin D, sortedRoots f D i ∈ f.roots := fun i => by
        rw [← sortedRoots_multiset_eq hf_sp hf_deg]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, rfl⟩
      have hfne : f ≠ 0 := by
        intro h0; rw [h0, leadingCoeff_zero] at hf_lc; exact hL.ne' hf_lc.symm
      exact ⟨(mem_roots hfne).mp (hmem ⟨1, by omega⟩), (mem_roots hfne).mp (hmem ⟨0, hD⟩)⟩
    have hy_ne2 : y ≠ α₂ := by
      intro heq; subst heq
      have hga : 0 < g.eval α₂ :=
        eval_pos_of_maxRoot_lt hg_sp (hg_lc.symm ▸ hL) hg_lt_α₂
      simp only [h, eval_add, eval_mul, eval_C, hf_endpoints.1, mul_zero, zero_add] at hval0
      exact (mul_pos hθs_pos hga).ne' hval0
    have hy_ne1 : y ≠ α₁ := by
      intro heq; subst heq
      have hga : 0 < g.eval α₁ :=
        eval_pos_of_maxRoot_lt hg_sp (hg_lc.symm ▸ hL) (hg_lt_α₂.trans hlt)
      simp only [h, eval_add, eval_mul, eval_C, hf_endpoints.2, mul_zero, zero_add] at hval0
      exact (mul_pos hθs_pos hga).ne' hval0
    exact ⟨y, ⟨lt_of_le_of_ne hy_mem.1 hy_ne2.symm, lt_of_le_of_ne hy_mem.2 hy_ne1⟩, hval0⟩
  obtain ⟨y, hy_oo, hy0⟩ := hex_y
  have hy_mem_roots : y ∈ (h θs).roots := by
    refine (mem_roots ?_).mpr hy0
    intro h0
    have := (hdeg_lc θs hθs_mem).2
    change (h θs).leadingCoeff = L at this
    rw [h0, leadingCoeff_zero] at this
    exact hL.ne' this.symm
  rw [← sortedRoots_multiset_eq (hconv θs hθs_mem) (hdeg_lc θs hθs_mem).1] at hy_mem_roots
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hy_mem_roots
  let seq : ℕ → ℝ := fun k => θs + (1 - θs) / ((k : ℝ) + 2)
  have hkpos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 2 := fun k =>
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_two
  have hkge1 : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 2 := fun k =>
    one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hseq_ioc : ∀ k, seq k ∈ Set.Ioc θs 1 := fun k =>
    ⟨lt_add_of_pos_right θs (div_pos (sub_pos.mpr hθs_lt1) (hkpos k)),
     add_le_of_le_sub_left (div_le_self (sub_nonneg.mpr hθs_lt1.le) (hkge1 k))⟩
  have hseq_icc : ∀ k, seq k ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨hθs_pos.le.trans (hseq_ioc k).1.le, (hseq_ioc k).2⟩
  have hseq_tend : Tendsto seq atTop (𝓝 θs) := by
    have h0 : Tendsto (fun k : ℕ => (1 - θs) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 1 - θs)).mul hinv_add2_tend
    simpa [seq] using tendsto_const_nhds.add h0
  have hri := h_tendsto θs hθs_mem seq hseq_icc hseq_tend i
  rw [hi] at hri
  obtain ⟨k, hk⟩ := (hri.eventually (Ioo_mem_nhds hy_oo.1 hy_oo.2)).exists
  have hrk_root : (h (seq k)).eval (sortedRoots (h (seq k)) D i) = 0 := by
    have hm : sortedRoots (h (seq k)) D i ∈ (h (seq k)).roots := by
      rw [← sortedRoots_multiset_eq (hconv _ (hseq_icc k)) (hdeg_lc _ (hseq_icc k)).1]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, rfl⟩
    exact (mem_roots (by
      intro h0
      have := (hdeg_lc _ (hseq_icc k)).2
      change (h (seq k)).leadingCoeff = L at this
      rw [h0, leadingCoeff_zero] at this
      exact hL.ne' this.symm)).mp hm
  exact (h_gt_pos (seq k) (hseq_ioc k) _ ⟨hk.1.le, hk.2.le⟩).ne' hrk_root

/-- **Two-polynomial interlacing bound**: if `f, g : ℝ[X]` have the same degree `D ≥ 1`, the same
positive leading coefficient `L > 0`, and every convex combination `(1 - θ) • f + θ • g`
(`θ ∈ [0, 1]`) splits over `ℝ`, then for every `x > maxRoot g`, `f` has at most one root
(counting multiplicity) in `[x, ∞)`. -/
theorem card_roots_ge_le_one_of_convex_splits {f g : ℝ[X]} {D : ℕ} {L : ℝ}
    (hD : 0 < D) (hL : 0 < L)
    (hf_deg : f.natDegree = D) (hg_deg : g.natDegree = D)
    (hf_lc : f.leadingCoeff = L) (hg_lc : g.leadingCoeff = L)
    (hconv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, (C (1 - θ) * f + C θ * g).Splits) :
    ∀ x : ℝ, maxRoot g < x → (f.roots.filter (fun r => x ≤ r)).card ≤ 1 := by
  have hf_sp : f.Splits := by simpa using hconv 0 ⟨le_rfl, zero_le_one⟩
  have hg_sp : g.Splits := by simpa using hconv 1 ⟨zero_le_one, le_rfl⟩
  have hdeg_lc : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (C (1 - θ) * f + C θ * g).natDegree = D ∧
      (C (1 - θ) * f + C θ * g).leadingCoeff = L := by
    intro θ _
    have hcoeffD : (C (1 - θ) * f + C θ * g).coeff D = L := by
      have hfD : f.coeff D = L := by rw [← hf_deg, coeff_natDegree, hf_lc]
      have hgD : g.coeff D = L := by rw [← hg_deg, coeff_natDegree, hg_lc]
      rw [coeff_add, coeff_C_mul, coeff_C_mul, hfD, hgD]
      ring
    have hle : (C (1 - θ) * f + C θ * g).natDegree ≤ D := by
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans hf_deg.le
      · exact (natDegree_C_mul_le _ _).trans hg_deg.le
    have hge : D ≤ (C (1 - θ) * f + C θ * g).natDegree :=
      le_natDegree_of_ne_zero (by rw [hcoeffD]; exact hL.ne')
    have hdeg := le_antisymm hle hge
    exact ⟨hdeg, by rw [leadingCoeff, hdeg, hcoeffD]⟩
  let h (θ : ℝ) : ℝ[X] := C (1 - θ) * f + C θ * g
  have h_tendsto : ∀ θ₀ ∈ Set.Icc (0 : ℝ) 1, ∀ (seq : ℕ → ℝ),
      (∀ k, seq k ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto seq atTop (𝓝 θ₀) →
      ∀ i : Fin D, Tendsto (fun k => sortedRoots (h (seq k)) D i) atTop
        (𝓝 (sortedRoots (h θ₀) D i)) := by
    intro θ₀ hθ₀ seq hseq hlim
    refine (splits_and_tendsto_sortedRoots (d := D) (f := fun k => h (seq k)) (g := h θ₀)
      (fun k => hconv _ (hseq k))
      (fun k => (hdeg_lc _ (hseq k)).1)
      (hdeg_lc _ hθ₀).1
      (by rw [(hdeg_lc _ hθ₀).2]; exact hL.ne')
      ?_).2
    intro i _
    simp only [h, coeff_add, coeff_C_mul]
    exact ((tendsto_const_nhds.sub hlim).mul_const _).add (hlim.mul_const _)
  intro x hx
  by_contra hge2
  push Not at hge2
  have hD2 : 2 ≤ D := by
    have hle : (f.roots.filter (fun r => x ≤ r)).card ≤ f.roots.card :=
      Multiset.card_le_card (Multiset.filter_le _ _)
    rw [card_roots_of_splits hf_sp, hf_deg] at hle
    omega
  set α₁ := sortedRoots f D ⟨0, hD⟩
  set α₂ := sortedRoots f D ⟨1, by omega⟩
  have hα_ord : α₂ ≤ α₁ := sortedRoots_antitone hf_sp hf_deg (by simp)
  have hx_le_α₂ : x ≤ α₂ := by
    by_contra hlt
    push Not at hlt
    have hcard : (f.roots.filter (fun r => x ≤ r)).card =
        (Finset.univ.filter (fun i : Fin D => x ≤ sortedRoots f D i)).card := by
      rw [← sortedRoots_multiset_eq hf_sp hf_deg, Multiset.filter_map, Multiset.card_map]
      rfl
    have hsub : Finset.univ.filter (fun i : Fin D => x ≤ sortedRoots f D i) ⊆ {⟨0, hD⟩} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_singleton]
      by_contra hi0
      have hi1 : (⟨1, by omega⟩ : Fin D) ≤ i := by
        change 1 ≤ i.1
        have : i.1 ≠ 0 := fun h0 => hi0 (Fin.ext h0)
        omega
      have := sortedRoots_antitone hf_sp hf_deg hi1
      linarith
    have hle1 : (f.roots.filter (fun r => x ≤ r)).card ≤ 1 := by
      rw [hcard]
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  have hg_lt_α₂ : maxRoot g < α₂ := hx.trans_le hx_le_α₂
  rcases eq_or_lt_of_le hα_ord with heq | hlt
  · -- Case 1: α₁ = α₂ > maxRoot g, so α₁ is a root of f of multiplicity m ≥ 2.
    set r := α₁
    set m := f.rootMultiplicity r
    have hr_gt_g : maxRoot g < r := heq ▸ hg_lt_α₂
    have hm2 : 2 ≤ m := by
      have hm_fin : m = (Finset.univ.filter (fun i : Fin D => sortedRoots f D i = r)).card := by
        dsimp [m]
        rw [← Polynomial.count_roots, ← sortedRoots_multiset_eq hf_sp hf_deg,
          Multiset.count_eq_card_filter_eq]
        simp only [Multiset.filter_map, Multiset.card_map]
        congr 1
        ext i
        simp [eq_comm]
      have hsub : ({⟨0, hD⟩, ⟨1, by omega⟩} : Finset (Fin D)) ⊆
          Finset.univ.filter (fun i : Fin D => sortedRoots f D i = r) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl
        · rfl
        · exact heq
      rw [hm_fin]
      have hcard2 : ({⟨0, hD⟩, ⟨1, by omega⟩} : Finset (Fin D)).card = 2 := by
        rw [Finset.card_pair]
        intro h01
        have := congrArg Fin.val h01
        simp at this
      exact hcard2 ▸ Finset.card_le_card hsub
    set q : ℝ[X] := C L * ((f.roots.filter (· ≠ r)).map (fun a => X - C a)).prod
    have hf_fac : f = (X - C r) ^ m * q := by
      have h1 : f = C L * (f.roots.map fun a => X - C a).prod := by
        simpa [hf_lc] using hf_sp.eq_prod_roots
      have hpart : f.roots = f.roots.filter (· = r) + f.roots.filter (· ≠ r) :=
        (Multiset.filter_add_not (· = r) f.roots).symm
      have heq_part : f.roots.filter (· = r) = Multiset.replicate m r := by
        ext a
        by_cases ha : a = r
        · subst ha
          rw [Multiset.count_filter_of_pos (by rfl), Multiset.count_replicate_self,
            Polynomial.count_roots]
        · rw [Multiset.count_filter_of_neg (by simpa using ha), Multiset.count_replicate]
          simp [Ne.symm ha]
      calc f = C L * (f.roots.map fun a => X - C a).prod := h1
        _ = C L * ((Multiset.replicate m r + f.roots.filter (· ≠ r)).map
              fun a => X - C a).prod := by rw [← heq_part, ← hpart]
        _ = (X - C r) ^ m * q := by
            rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
              Multiset.prod_replicate]
            simp only [q]
            ring
    have hq_pos : ∀ y, r ≤ y → 0 < q.eval y := by
      intro y hy
      simp only [q, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
      apply mul_pos hL
      apply Multiset.prod_pos
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨ha_root, ha_ne⟩ := Multiset.mem_filter.mp ha
      have ha_le : a ≤ r := by
        have := le_maxRoot ha_root
        rwa [← sortedRoots_zero_eq_maxRoot hf_sp hf_deg hD] at this
      have ha_lt : a < r := lt_of_le_of_ne ha_le ha_ne
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
      linarith
    have hcont_q : Continuous (fun y => q.eval y) := q.continuous
    have hcont_dq : Continuous (fun y => m * q.eval y + (y - r) * q.derivative.eval y) :=
      (continuous_const.mul hcont_q).add
        ((continuous_id.sub continuous_const).mul q.derivative.continuous)
    have hval0 : 0 < m * q.eval r + (r - r) * q.derivative.eval r := by
      have := hq_pos r le_rfl
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      simp only [sub_self, zero_mul, add_zero]
      exact mul_pos hm_pos this
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_q.continuousAt
      (q.eval r / 2) (half_pos (hq_pos r le_rfl))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_dq.continuousAt
      ((m * q.eval r + (r - r) * q.derivative.eval r) / 2) (half_pos hval0)
    set δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) ((r - maxRoot g) / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
      (half_pos (sub_pos.mpr hr_gt_g))
    have hδ_g : maxRoot g < r - δ := by
      have : δ ≤ (r - maxRoot g) / 2 := min_le_right _ _
      linarith
    have hq_ball : ∀ y ∈ Set.Icc (r - δ) (r + δ), 0 < q.eval y := by
      intro y hy
      have hdist : dist y r < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        constructor <;> linarith [hy.1, hy.2]
      have hdiff := hδ₁ hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith [hq_pos r le_rfl]
    have hdq_ball : ∀ y ∈ Set.Icc (r - δ) (r + δ),
        0 < m * q.eval y + (y - r) * q.derivative.eval y := by
      intro y hy
      have hdist : dist y r < δ₂ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        constructor <;> linarith [hy.1, hy.2]
      have hdiff := hδ₂ hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith [hval0]
    let seq : ℕ → ℝ := fun k => ((k + 2 : ℕ) : ℝ)⁻¹
    have hseq_mem : ∀ k, seq k ∈ Set.Icc (0 : ℝ) 1 := fun k =>
      ⟨by positivity, inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
    have hseq_pos : ∀ k, 0 < seq k := fun k => inv_pos.mpr (by positivity)
    have hseq_lt1 : ∀ k, seq k < 1 := fun k =>
      inv_lt_one_of_one_lt₀ (by norm_cast; omega)
    have hseq_tend : Tendsto seq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
    have h0_eq : h 0 = f := by simp [h]
    have hroot0 := h_tendsto 0 ⟨le_rfl, zero_le_one⟩ seq hseq_mem hseq_tend ⟨0, hD⟩
    have hroot1 := h_tendsto 0 ⟨le_rfl, zero_le_one⟩ seq hseq_mem hseq_tend ⟨1, by omega⟩
    rw [h0_eq] at hroot0 hroot1
    have hnbhd : Set.Ioo (r - δ) (r + δ) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
    have hev0 := hroot0.eventually hnbhd
    have hev1 : ∀ᶠ k in atTop, sortedRoots (h (seq k)) D ⟨1, by omega⟩ ∈
        Set.Ioo (r - δ) (r + δ) := by
      have : sortedRoots f D ⟨1, by omega⟩ = r := heq
      rw [this] at hroot1
      exact hroot1.eventually hnbhd
    obtain ⟨k, hk0, hk1⟩ := (hev0.and hev1).exists
    set θ := seq k
    have hθ_pos : 0 < θ := hseq_pos k
    have hθ_lt1 : θ < 1 := hseq_lt1 k
    have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := hseq_mem k
    have hθ_ne : h θ ≠ 0 := by
      intro h0
      have := (hdeg_lc θ hθ_mem).2
      change (h θ).leadingCoeff = L at this
      rw [h0, leadingCoeff_zero] at this
      exact hL.ne' this.symm
    have h_pos_right : ∀ y ∈ Set.Icc r (r + δ), 0 < (h θ).eval y := by
      intro y hy
      have hf_nn : 0 ≤ f.eval y := by
        rw [hf_fac, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
        exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hy.1) _) (hq_pos y hy.1).le
      have hg_p : 0 < g.eval y :=
        eval_pos_of_maxRoot_lt hg_sp (hg_lc.symm ▸ hL) (hr_gt_g.trans_le hy.1)
      simp only [h, eval_add, eval_mul, eval_C]
      nlinarith
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h_pos_all : ∀ y ∈ Set.Icc (r - δ) (r + δ), 0 < (h θ).eval y := by
        intro y hy
        have hf_nn : 0 ≤ f.eval y := by
          rw [hf_fac, eval_mul, eval_pow, eval_sub, eval_X, eval_C, ht, ← two_mul, pow_mul]
          exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (hq_ball y hy).le
        have hg_p : 0 < g.eval y :=
          eval_pos_of_maxRoot_lt hg_sp (hg_lc.symm ▸ hL) (hδ_g.trans_le hy.1)
        simp only [h, eval_add, eval_mul, eval_C]
        nlinarith
      have hr0_root : (h θ).eval (sortedRoots (h θ) D ⟨0, hD⟩) = 0 := by
        have hmem : sortedRoots (h θ) D ⟨0, hD⟩ ∈ (h θ).roots := by
          rw [← sortedRoots_multiset_eq (hconv θ hθ_mem) (hdeg_lc θ hθ_mem).1]
          exact Multiset.mem_map.mpr ⟨⟨0, hD⟩, Finset.mem_univ_val _, rfl⟩
        exact (mem_roots hθ_ne).mp hmem
      exact (h_pos_all _ ⟨hk0.1.le, hk0.2.le⟩).ne' hr0_root
    · have hderiv_pos : ∀ y ∈ Set.Ioo (r - δ) r, 0 < (h θ).derivative.eval y := by
        intro y hy
        have hfd : f.derivative.eval y =
            (y - r) ^ (2 * t) * (m * q.eval y + (y - r) * q.derivative.eval y) := by
          have hm1 : m - 1 = 2 * t := by omega
          conv_lhs => rw [hf_fac]
          rw [derivative_mul, derivative_pow]
          have hsub_d : (X - C r).derivative = 1 := by simp
          simp only [hsub_d, mul_one, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
          rw [hm1, ht, pow_succ]
          push_cast
          ring
        have hfd_pos : 0 < f.derivative.eval y := by
          rw [hfd]
          apply mul_pos
          · rw [pow_mul]
            exact pow_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.2.ne)) _
          · exact hdq_ball y ⟨hy.1.le, hy.2.le.trans (by linarith)⟩
        have hgd_pos : 0 < g.derivative.eval y :=
          eval_derivative_pos_of_maxRoot_lt hg_sp (hg_lc.symm ▸ hL) (hg_deg.symm ▸ hD)
            (hδ_g.trans hy.1)
        simp only [h, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
        nlinarith
      set r₀ := sortedRoots (h θ) D ⟨0, hD⟩
      set r₁ := sortedRoots (h θ) D ⟨1, by omega⟩
      have hr_eval : ∀ i : Fin D, (h θ).eval (sortedRoots (h θ) D i) = 0 := by
        intro i
        have hmem : sortedRoots (h θ) D i ∈ (h θ).roots := by
          rw [← sortedRoots_multiset_eq (hconv θ hθ_mem) (hdeg_lc θ hθ_mem).1]
          exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, rfl⟩
        exact (mem_roots hθ_ne).mp hmem
      have hr₀_lt : r₀ < r := by
        by_contra hge
        exact (h_pos_right r₀ ⟨not_lt.mp hge, hk0.2.le⟩).ne' (hr_eval ⟨0, hD⟩)
      have hr₁_lt : r₁ < r := by
        by_contra hge
        exact (h_pos_right r₁ ⟨not_lt.mp hge, hk1.2.le⟩).ne' (hr_eval ⟨1, by omega⟩)
      have hr₁_le_r₀ : r₁ ≤ r₀ :=
        sortedRoots_antitone (hconv θ hθ_mem) (hdeg_lc θ hθ_mem).1 (by simp)
      rcases eq_or_lt_of_le hr₁_le_r₀ with hr_eq | hr_lt
      · have hmult2 : 2 ≤ (h θ).rootMultiplicity r₀ := by
          have hm_fin : (h θ).rootMultiplicity r₀ =
              (Finset.univ.filter (fun i : Fin D => sortedRoots (h θ) D i = r₀)).card := by
            rw [← Polynomial.count_roots, ← sortedRoots_multiset_eq (hconv θ hθ_mem)
              (hdeg_lc θ hθ_mem).1, Multiset.count_eq_card_filter_eq]
            simp only [Multiset.filter_map, Multiset.card_map]
            congr 1
            ext i
            simp [h, eq_comm]
          have hsub : ({⟨0, hD⟩, ⟨1, by omega⟩} : Finset (Fin D)) ⊆
              Finset.univ.filter (fun i : Fin D => sortedRoots (h θ) D i = r₀) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hi with rfl | rfl
            · rfl
            · exact hr_eq
          have hcard2 : ({⟨0, hD⟩, ⟨1, by omega⟩} : Finset (Fin D)).card = 2 := by
            rw [Finset.card_pair]
            intro h01
            have := congrArg Fin.val h01
            simp at this
          rw [hm_fin]
          exact hcard2 ▸ Finset.card_le_card hsub
        have hd0 : (h θ).derivative.eval r₀ = 0 := by
          have hdvd : (X - C r₀) ^ 2 ∣ h θ :=
            (le_rootMultiplicity_iff hθ_ne).mp hmult2
          obtain ⟨u, hu⟩ := hdvd
          rw [hu, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
            sub_zero, mul_one]
          simp
        exact (hderiv_pos r₀ ⟨hk0.1, hr₀_lt⟩).ne' hd0
      · obtain ⟨c, ⟨hc1, hc2⟩, hdc⟩ := exists_deriv_eq_zero hr_lt (h θ).continuous.continuousOn
          ((hr_eval ⟨1, by omega⟩).trans (hr_eval ⟨0, hD⟩).symm)
        rw [Polynomial.deriv] at hdc
        exact (hderiv_pos c ⟨hk1.1.trans hc1, hc2.trans hr₀_lt⟩).ne' hdc
  · exact card_roots_ge_le_one_case2 hD hL hD2 hf_sp hg_sp hf_deg hf_lc hg_lc
      hconv hdeg_lc h_tendsto hlt hg_lt_α₂

/-- **Interlacing convex combination theorem (existential + threshold characterization)**:
Suppose `F = ∑ j ∈ s, C (c j) * f j` is a convex combination (`c j ≥ 0`, `∑ c j = 1`) of degree-`D`
polynomials with identical positive leading coefficient `L > 0`, such that every convex
combination of `{f j | j ∈ s}` splits over `ℝ`. Then:
1. There exists `j ∈ s` with `0 < c j` and `maxRoot (f j) ≤ maxRoot F`.
2. For any threshold `τ > maxRoot F`:
   - `0 < F.eval τ`,
   - for every `j ∈ s` with `0 < c j`, `0 < (f j).eval τ ↔ maxRoot (f j) < τ`,
   - there exists `j ∈ s` with `0 < c j`, `F.eval τ ≤ (f j).eval τ`, and `maxRoot (f j) < τ`. -/
theorem interlacing_convex_comb {ι : Type*} {s : Finset ι} {f : ι → ℝ[X]} {c : ι → ℝ}
    {D : ℕ} {L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (hc_nn : ∀ j ∈ s, 0 ≤ c j) (hc_sum : ∑ j ∈ s, c j = 1)
    (hf_deg : ∀ j ∈ s, (f j).natDegree = D)
    (hf_lc : ∀ j ∈ s, (f j).leadingCoeff = L)
    (hconv : ∀ w : ι → ℝ, (∀ j ∈ s, 0 ≤ w j) → (∑ j ∈ s, w j = 1) →
      (∑ j ∈ s, C (w j) * f j).Splits) :
    let F : ℝ[X] := ∑ j ∈ s, C (c j) * f j
    F.Splits ∧ F.natDegree = D ∧ F.leadingCoeff = L ∧
    (∃ j ∈ s, 0 < c j ∧ maxRoot (f j) ≤ maxRoot F) ∧
    (∀ τ : ℝ, maxRoot F < τ →
      0 < F.eval τ ∧
      (∀ j ∈ s, 0 < c j → (0 < (f j).eval τ ↔ maxRoot (f j) < τ)) ∧
      (∃ j ∈ s, 0 < c j ∧ F.eval τ ≤ (f j).eval τ ∧ maxRoot (f j) < τ)) := by
  intro F
  have hF_sp : F.Splits := hconv c hc_nn hc_sum
  have hF_coeffD : F.coeff D = L := by
    simp only [F, finsetSum_coeff, coeff_C_mul]
    calc ∑ j ∈ s, c j * (f j).coeff D
        = ∑ j ∈ s, c j * L := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [← hf_deg j hj, coeff_natDegree, hf_lc j hj]
      _ = (∑ j ∈ s, c j) * L := (Finset.sum_mul _ _ _).symm
      _ = L := by rw [hc_sum, one_mul]
  have hF_deg : F.natDegree = D := by
    apply le_antisymm
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      change Finset.sup s (fun j => (C (c j) * f j).natDegree) ≤ D
      rw [Finset.sup_le_iff]
      intro j hj
      exact (natDegree_C_mul_le _ _).trans (hf_deg j hj).le
    · exact le_natDegree_of_ne_zero (by rw [hF_coeffD]; exact hL.ne')
  have hF_lc : F.leadingCoeff = L := by rw [leadingCoeff, hF_deg, hF_coeffD]
  have hpair : ∀ j₁ ∈ s, ∀ j₂ ∈ s, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (C (1 - θ) * f j₁ + C θ * f j₂).Splits := by
    intro j₁ hj₁ j₂ hj₂ θ hθ
    classical
    by_cases h12 : j₁ = j₂
    · subst h12
      have : C (1 - θ) * f j₁ + C θ * f j₁ = f j₁ := by
        rw [← add_mul, ← C_add]; simp
      rw [this]
      let w : ι → ℝ := fun j => if j = j₁ then 1 else 0
      have hw := hconv w (fun j _ => by dsimp [w]; split_ifs <;> norm_num)
        (by simp [w, hj₁])
      simpa [w, hj₁] using hw
    · let w : ι → ℝ := fun j => if j = j₁ then 1 - θ else if j = j₂ then θ else 0
      have hw_nn : ∀ j ∈ s, 0 ≤ w j := fun j _ => by
        dsimp [w]; split_ifs <;> linarith [hθ.1, hθ.2]
      have hw_sum : ∑ j ∈ s, w j = 1 := by
        have hsum : ∑ j ∈ s, w j = (1 - θ) + θ := by
          rw [← Finset.add_sum_erase _ _ hj₁]
          have hj₂' : j₂ ∈ s.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, hj₂⟩
          rw [← Finset.add_sum_erase _ _ hj₂']
          have h0 : ∑ j ∈ (s.erase j₁).erase j₂, w j = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hne2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
            have hne1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            simp [w, hne1, hne2]
          simp [w, Ne.symm h12, h0]
        linarith
      have hsp := hconv w hw_nn hw_sum
      have heq : ∑ j ∈ s, C (w j) * f j = C (1 - θ) * f j₁ + C θ * f j₂ := by
        rw [← Finset.add_sum_erase _ _ hj₁]
        have hj₂' : j₂ ∈ s.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, hj₂⟩
        rw [← Finset.add_sum_erase _ _ hj₂']
        have h0 : ∑ j ∈ (s.erase j₁).erase j₂, C (w j) * f j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hne2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
          have hne1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [w, hne1, hne2]
        simp [w, Ne.symm h12, h0]
      rwa [heq] at hsp
  have hf_sp : ∀ j ∈ s, (f j).Splits := fun j hj => by
    simpa using hpair j hj j hj 0 ⟨le_rfl, zero_le_one⟩
  classical
  let sPos : Finset ι := s.filter fun j => 0 < c j
  have hsPos_ne : sPos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ j ∈ s, c j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hnot : j ∉ sPos := by rw [hemp]; exact Finset.notMem_empty j
      have hle : c j ≤ 0 := by
        simp only [sPos, Finset.mem_filter, hj, true_and, not_lt] at hnot
        exact hnot
      exact le_antisymm hle (hc_nn j hj)
    linarith
  obtain ⟨j₀, hj₀_pos, hj₀_min⟩ := Finset.exists_min_image sPos (fun j => maxRoot (f j)) hsPos_ne
  have hj₀_s : j₀ ∈ s := (Finset.mem_filter.mp hj₀_pos).1
  have hcj₀ : 0 < c j₀ := (Finset.mem_filter.mp hj₀_pos).2
  set rStar : ℝ := maxRoot (f j₀)
  have heval_le0 : ∀ j ∈ sPos, (f j).eval rStar ≤ 0 := by
    intro j hj
    have hj_s : j ∈ s := (Finset.mem_filter.mp hj).1
    have hr_le : rStar ≤ maxRoot (f j) := hj₀_min j hj
    by_cases hroot : rStar ∈ (f j).roots
    · have hfne : f j ≠ 0 := by
        intro h0; have := hf_lc j hj_s; rw [h0, leadingCoeff_zero] at this; exact hL.ne' this.symm
      rw [(mem_roots hfne).mp hroot]
    · have hr_lt : rStar < maxRoot (f j) :=
        lt_of_le_of_ne hr_le fun heq => hroot (heq ▸ maxRoot_mem_roots (hf_sp j hj_s)
          (hf_deg j hj_s ▸ hD))
      have hcard_gt : ((f j).roots.filter (fun r => rStar < r)).card ≤ 1 := by
        have hgt_ne : ((f j).roots.filter (fun r => rStar < r)).toFinset.Nonempty :=
          ⟨maxRoot (f j), Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
            ⟨maxRoot_mem_roots (hf_sp j hj_s) (hf_deg j hj_s ▸ hD), hr_lt⟩)⟩
        set m := ((f j).roots.filter (fun r => rStar < r)).toFinset.min' hgt_ne
        have hm_gt : rStar < m :=
          (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp (Finset.min'_mem _ hgt_ne))).2
        have hfilt_eq : (f j).roots.filter (fun r => rStar < r) =
            (f j).roots.filter (fun r => m ≤ r) := by
          apply Multiset.filter_congr
          intro r hr
          constructor
          · intro hlt
            exact Finset.min'_le _ r (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hr, hlt⟩))
          · intro hle
            exact hm_gt.trans_le hle
        rw [hfilt_eq]
        exact card_roots_ge_le_one_of_convex_splits hD hL (hf_deg j hj_s) (hf_deg j₀ hj₀_s)
          (hf_lc j hj_s) (hf_lc j₀ hj₀_s) (hpair j hj_s j₀ hj₀_s) m hm_gt
      have hmax_mem : maxRoot (f j) ∈ (f j).roots :=
        maxRoot_mem_roots (hf_sp j hj_s) (hf_deg j hj_s ▸ hD)
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hmax_mem
      have hrest_lt : ∀ r ∈ rest, r < rStar := by
        intro r hr
        have hne_rStar : r ≠ rStar := fun heq =>
          hroot (by rw [hrest]; exact Multiset.mem_cons_of_mem (heq ▸ hr))
        by_contra hge
        push Not at hge
        have hgt : rStar < r := lt_of_le_of_ne hge hne_rStar.symm
        have h2 : 2 ≤ ((f j).roots.filter (fun a => rStar < a)).card := by
          rw [hrest, Multiset.filter_cons_of_pos _ hr_lt, Multiset.card_cons]
          have hmem_f : r ∈ rest.filter (fun a => rStar < a) := Multiset.mem_filter.mpr ⟨hr, hgt⟩
          have hpos : 0 < (rest.filter (fun a => rStar < a)).card :=
            Multiset.card_pos_iff_exists_mem.mpr ⟨r, hmem_f⟩
          exact Nat.succ_le_succ hpos
        linarith [hcard_gt, h2]
      rw [eval_eq_leadingCoeff_mul_prod_roots (hf_sp j hj_s), hf_lc j hj_s, hrest,
        Multiset.map_cons, Multiset.prod_cons]
      have hneg1 : rStar - maxRoot (f j) < 0 := sub_neg.mpr hr_lt
      have hpos2 : 0 < (rest.map fun r => rStar - r).prod := by
        apply Multiset.prod_pos
        intro y hy
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
        exact sub_pos.mpr (hrest_lt r hr)
      exact (mul_neg_of_pos_of_neg hL (mul_neg_of_neg_of_pos hneg1 hpos2)).le
  have hF_eval_le0 : F.eval rStar ≤ 0 := by
    simp only [F, eval_finsetSum, eval_mul, eval_C]
    apply Finset.sum_nonpos
    intro j hj
    by_cases hcj : 0 < c j
    · exact mul_nonpos_of_nonneg_of_nonpos hcj.le (heval_le0 j (Finset.mem_filter.mpr ⟨hj, hcj⟩))
    · have hc0 : c j = 0 := le_antisymm (not_lt.mp hcj) (hc_nn j hj)
      simp [hc0]
  have hrStar_le : rStar ≤ maxRoot F :=
    maxRoot_ge_of_eval_nonpos hF_sp (hF_lc.symm ▸ hL) hF_eval_le0
  refine ⟨hF_sp, hF_deg, hF_lc, ⟨j₀, hj₀_s, hcj₀, hrStar_le⟩, ?_⟩
  intro τ hτ
  have hF_pos : 0 < F.eval τ :=
    eval_pos_of_maxRoot_lt hF_sp (hF_lc.symm ▸ hL) hτ
  have hiff : ∀ j ∈ s, 0 < c j → (0 < (f j).eval τ ↔ maxRoot (f j) < τ) := by
    intro j hj _
    constructor
    · intro hpos
      by_contra hge
      push Not at hge
      have hcard_ge := card_roots_ge_le_one_of_convex_splits hD hL
        (hf_deg j hj) (hf_deg j₀ hj₀_s) (hf_lc j hj) (hf_lc j₀ hj₀_s)
        (hpair j hj j₀ hj₀_s) τ (hrStar_le.trans_lt hτ)
      have hmax_mem : maxRoot (f j) ∈ (f j).roots :=
        maxRoot_mem_roots (hf_sp j hj) (hf_deg j hj ▸ hD)
      obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hmax_mem
      have hrest_lt : ∀ r ∈ rest, r < τ := by
        intro r hr
        by_contra hge2
        push Not at hge2
        have h2 : 2 ≤ ((f j).roots.filter (fun a => τ ≤ a)).card := by
          rw [hrest, Multiset.filter_cons_of_pos _ hge, Multiset.card_cons]
          have hmem_f : r ∈ rest.filter (fun a => τ ≤ a) := Multiset.mem_filter.mpr ⟨hr, hge2⟩
          have hpos' : 0 < (rest.filter (fun a => τ ≤ a)).card :=
            Multiset.card_pos_iff_exists_mem.mpr ⟨r, hmem_f⟩
          exact Nat.succ_le_succ hpos'
        linarith [hcard_ge, h2]
      rw [eval_eq_leadingCoeff_mul_prod_roots (hf_sp j hj), hf_lc j hj, hrest,
        Multiset.map_cons, Multiset.prod_cons] at hpos
      have hnonpos : τ - maxRoot (f j) ≤ 0 := sub_nonpos.mpr hge
      have hpos2 : 0 < (rest.map fun r => τ - r).prod := by
        apply Multiset.prod_pos
        intro y hy
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
        exact sub_pos.mpr (hrest_lt r hr)
      have hle0 : L * ((τ - maxRoot (f j)) * (rest.map fun r => τ - r).prod) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hL.le (mul_nonpos_of_nonpos_of_nonneg hnonpos hpos2.le)
      linarith
    · intro hlt
      exact eval_pos_of_maxRoot_lt (hf_sp j hj) (hf_lc j hj ▸ hL) hlt
  obtain ⟨jStar, hjStar_pos, hjStar_max⟩ :=
    Finset.exists_max_image sPos (fun j => (f j).eval τ) hsPos_ne
  have hjStar_s : jStar ∈ s := (Finset.mem_filter.mp hjStar_pos).1
  have hcjStar : 0 < c jStar := (Finset.mem_filter.mp hjStar_pos).2
  have hF_le : F.eval τ ≤ (f jStar).eval τ := by
    simp only [F, eval_finsetSum, eval_mul, eval_C]
    calc ∑ j ∈ s, c j * (f j).eval τ
        ≤ ∑ j ∈ s, c j * (f jStar).eval τ := by
          apply Finset.sum_le_sum
          intro j hj
          by_cases hcj : 0 < c j
          · exact mul_le_mul_of_nonneg_left
              (hjStar_max j (Finset.mem_filter.mpr ⟨hj, hcj⟩)) hcj.le
          · have hc0 : c j = 0 := le_antisymm (not_lt.mp hcj) (hc_nn j hj)
            simp [hc0]
      _ = (∑ j ∈ s, c j) * (f jStar).eval τ := (Finset.sum_mul _ _ _).symm
      _ = (f jStar).eval τ := by rw [hc_sum, one_mul]
  exact ⟨hF_pos, hiff, ⟨jStar, hjStar_s, hcjStar, hF_le,
    (hiff jStar hjStar_s hcjStar).mp (hF_pos.trans_le hF_le)⟩⟩

end

end CslibFrontier
