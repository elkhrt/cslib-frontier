/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import CslibFrontier.Foundations.Probability.SteinKernel
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berry–Esseen Theorem via Stein's Method

This module proves the quantitative Berry–Esseen theorem
unconditionally under standard Lean axioms via Chen–Shao concentration and Stein's method.
-/

public section

namespace CslibFrontier.Foundations.Probability

open Finset MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators NNReal ENNReal Topology

/-- Helper: Chen–Shao concentration inequality for partial sums `∑ j : Fin m, z j` of rescaled
i.i.d. summands. -/
private theorem berry_esseen_chen_shao_conc {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hν_int1 : Integrable (fun s : ℝ => s) ν)
    (hν_int2 : Integrable (fun s : ℝ => s ^ 2) ν)
    (hν_int3 : Integrable (fun s : ℝ => |s| ^ 3) ν)
    (hν1 : ∫ s, s ∂ν = 0)
    (hν2 : ∫ s, s ^ 2 ∂ν = ((m + 1 : ℕ) : ℝ)⁻¹)
    (hν3 : ∫ s, |s| ^ 3 ∂ν = γ / ((m + 1 : ℕ) : ℝ))
    (hsplit_int : ∀ (i : Fin (m + 1)) (F : ℝ → ℝ → ℝ),
      Integrable (fun p : ℝ × (Fin m → ℝ) => F p.1 (∑ j, p.2 j))
        (ν.prod (Measure.pi fun _ : Fin m => ν)) →
      ∫ y, F (y i) (∑ j ∈ Finset.univ.erase i, y j) ∂(Measure.pi fun _ : Fin (m + 1) => ν) =
        ∫ s, (∫ z, F s (∑ j, z j) ∂(Measure.pi fun _ : Fin m => ν)) ∂ν)
    (hcoord_int : ∀ i : Fin (m + 1),
      Integrable (fun y : Fin (m + 1) → ℝ => y i) (Measure.pi fun _ : Fin (m + 1) => ν))
    (hsum_L1 : ∫ y, |∑ i : Fin (m + 1), y i| ∂(Measure.pi fun _ : Fin (m + 1) => ν) ≤ 1)
    (u v : ℝ) (huv : u ≤ v) :
    (Measure.pi fun _ : Fin m => ν).real {z | ∑ j : Fin m, z j ∈ Icc u v} ≤
      (v - u) + 4 * γ := by
  set P : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ : Fin (m + 1) => ν
  set P' : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => ν
  have : IsProbabilityMeasure P := inferInstance
  have : IsProbabilityMeasure P' := inferInstance
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set δ : ℝ := 2 * γ
  have hδ_pos : 0 < δ := by positivity
  set L : ℝ := (v - u) / 2 + δ
  have hL_pos : 0 < L := by simp only [L]; linarith
  set mid : ℝ := (u + v) / 2
  let g : ℝ → ℝ := fun w => max (-L) (min L (w - mid))
  have hg_cont : Continuous g := by fun_prop
  have hg_mono : Monotone g := fun x y hxy =>
    max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have hg_bound : ∀ w, |g w| ≤ L := fun w => by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hg_id : ∀ w ∈ Icc (u - δ) (v + δ), g w = w - mid := by
    intro w hw
    have h1 : w - mid ≤ L := by simp only [mid, L]; linarith [hw.2]
    have h2 : -L ≤ w - mid := by simp only [mid, L]; linarith [hw.1]
    simp [g, min_eq_right h1, max_eq_right h2]
  have hWg_int : Integrable (fun y : Fin (m + 1) → ℝ => (∑ i, y i) * g (∑ i, y i)) P := by
    refine ((integrable_finsetSum Finset.univ fun i _ => hcoord_int i).abs.const_mul L).mono'
      (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bound _) (abs_nonneg _)
  have hupper : ∫ y, (∑ i, y i) * g (∑ i, y i) ∂P ≤ L := by
    calc ∫ y, (∑ i, y i) * g (∑ i, y i) ∂P
        ≤ ∫ y, L * |∑ i, y i| ∂P := by
          refine integral_mono hWg_int
            ((integrable_finsetSum _ fun i _ => hcoord_int i).abs.const_mul L) fun y => ?_
          calc (∑ i, y i) * g (∑ i, y i)
              ≤ |(∑ i, y i) * g (∑ i, y i)| := le_abs_self _
            _ = |∑ i, y i| * |g (∑ i, y i)| := abs_mul _ _
            _ ≤ |∑ i, y i| * L := mul_le_mul_of_nonneg_left (hg_bound _) (abs_nonneg _)
            _ = L * |∑ i, y i| := mul_comm _ _
      _ = L * ∫ y, |∑ i, y i| ∂P := integral_const_mul _ _
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hsum_L1 hL_pos.le
      _ = L := mul_one L
  have hF_int : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 * g (p.1 + ∑ j, p.2 j)) (ν.prod P') := by
    refine ((hν_int1.abs.const_mul L).comp_fst (ν := P')).mono' (by fun_prop)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bound _) (abs_nonneg _)
  have hF0_int : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 * g (∑ j, p.2 j)) (ν.prod P') := by
    refine ((hν_int1.abs.const_mul L).comp_fst (ν := P')).mono' (by fun_prop)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bound _) (abs_nonneg _)
  have hterm_int : ∀ i : Fin (m + 1),
      Integrable (fun y : Fin (m + 1) → ℝ => y i * g (∑ j, y j)) P := fun i => by
    refine ((hcoord_int i).abs.const_mul L).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hg_bound _) (abs_nonneg _)
  have hsum_eq : ∫ y, (∑ i, y i) * g (∑ i, y i) ∂P =
      ((m + 1 : ℕ) : ℝ) *
        ∫ s, (∫ z, s * (g (s + ∑ j, z j) - g (∑ j, z j)) ∂P') ∂ν := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => hterm_int i]
    have heach : ∀ i : Fin (m + 1),
        ∫ y, y i * g (∑ j, y j) ∂P =
          ∫ s, (∫ z, s * (g (s + ∑ j, z j) - g (∑ j, z j)) ∂P') ∂ν := by
      intro i
      have hrew : (fun y : Fin (m + 1) → ℝ => y i * g (∑ j, y j)) =
          fun y => y i * g (y i + ∑ j ∈ Finset.univ.erase i, y j) := by
        ext y
        rw [Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)]
      rw [hrew, hsplit_int i (fun s w => s * g (s + w)) hF_int]
      have hzero : ∫ s, (∫ z, s * g (∑ j, z j) ∂P') ∂ν = 0 := by
        have : ∫ s, (∫ z, s * g (∑ j, z j) ∂P') ∂ν =
            (∫ s, s ∂ν) * (∫ z, g (∑ j, z j) ∂P') := by
          simp_rw [integral_const_mul, integral_mul_const]
        rw [this, hν1, zero_mul]
      have hdiff := integral_sub hF_int.integral_prod_left hF0_int.integral_prod_left
      have hcongr : ∀ s : ℝ,
          (∫ z, s * g (s + ∑ j, z j) ∂P') - (∫ z, s * g (∑ j, z j) ∂P') =
            ∫ z, s * (g (s + ∑ j, z j) - g (∑ j, z j)) ∂P' := by
        intro s
        have h1 : Integrable (fun z : Fin m → ℝ => s * g (s + ∑ j, z j)) P' :=
          (integrable_const (|s| * L)).mono' (by fun_prop) (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hg_bound _) (abs_nonneg _))
        have h2 : Integrable (fun z : Fin m → ℝ => s * g (∑ j, z j)) P' :=
          (integrable_const (|s| * L)).mono' (by fun_prop) (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hg_bound _) (abs_nonneg _))
        rw [← integral_sub h1 h2]
        exact integral_congr_ae (ae_of_all _ fun z => by ring)
      simp_rw [← hcongr]
      linarith
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set A : Set ℝ := {s | |s| ≤ δ}
  set B : Set (Fin m → ℝ) := {z | ∑ j : Fin m, z j ∈ Icc u v}
  have hA_meas : MeasurableSet A := measurableSet_le continuous_abs.measurable measurable_const
  have hB_meas : MeasurableSet B := measurableSet_Icc.preimage (by fun_prop)
  have hlow_inner : ∀ s : ℝ,
      (if s ∈ A then s ^ 2 * P'.real B else 0) ≤
        ∫ z, s * (g (s + ∑ j, z j) - g (∑ j, z j)) ∂P' := by
    intro s
    have hint_s : Integrable (fun z : Fin m → ℝ => s * (g (s + ∑ j, z j) - g (∑ j, z j))) P' :=
      (integrable_const (|s| * (2 * L))).mono' (by fun_prop) (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        have hsub : |g (s + ∑ j, z j) - g (∑ j, z j)| ≤ 2 * L :=
          (abs_sub _ _).trans (by linarith [hg_bound (s + ∑ j, z j), hg_bound (∑ j, z j)])
        exact mul_le_mul_of_nonneg_left hsub (abs_nonneg _))
    have hnonneg : ∀ z : Fin m → ℝ, 0 ≤ s * (g (s + ∑ j, z j) - g (∑ j, z j)) := fun z => by
      rcases le_total 0 s with hs | hs
      · exact mul_nonneg hs (sub_nonneg.mpr (hg_mono (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr (hg_mono (by linarith)))
    split_ifs with hsA
    · have hpt : ∀ z : Fin m → ℝ,
          B.indicator (fun _ => s ^ 2) z ≤ s * (g (s + ∑ j, z j) - g (∑ j, z j)) := by
        intro z
        by_cases hz : z ∈ B
        · rw [Set.indicator_of_mem hz]
          have hw1 : ∑ j, z j ∈ Icc (u - δ) (v + δ) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
          have hw2 : s + ∑ j, z j ∈ Icc (u - δ) (v + δ) := by
            have habs := abs_le.mp (show |s| ≤ δ from hsA)
            exact ⟨by linarith [hz.1, habs.1], by linarith [hz.2, habs.2]⟩
          rw [hg_id _ hw2, hg_id _ hw1]
          ring_nf
          exact le_rfl
        · rw [Set.indicator_of_notMem hz]
          exact hnonneg z
      have hint_ind : Integrable (B.indicator fun _ : Fin m → ℝ => s ^ 2) P' :=
        (integrable_const (s ^ 2)).indicator hB_meas
      calc s ^ 2 * P'.real B
          = ∫ z, B.indicator (fun _ => s ^ 2) z ∂P' := by
            rw [integral_indicator_const _ hB_meas, smul_eq_mul, mul_comm]
        _ ≤ ∫ z, s * (g (s + ∑ j, z j) - g (∑ j, z j)) ∂P' :=
            integral_mono hint_ind hint_s hpt
    · exact integral_nonneg hnonneg
  have hlow_outer : (∫ s in A, s ^ 2 ∂ν) * P'.real B ≤
      ∫ s, (∫ z, s * (g (s + ∑ j, z j) - g (∑ j, z j)) ∂P') ∂ν := by
    have hrew : (∫ s in A, s ^ 2 ∂ν) * P'.real B =
        ∫ s, (if s ∈ A then s ^ 2 * P'.real B else 0) ∂ν := by
      rw [← integral_mul_const, ← integral_indicator hA_meas]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      by_cases hs : s ∈ A <;> simp [hs]
    rw [hrew]
    have hint_l : Integrable (fun s : ℝ => if s ∈ A then s ^ 2 * P'.real B else 0) ν := by
      have h := (hν_int2.mul_const (P'.real B)).indicator hA_meas
      exact h.congr (ae_of_all _ fun s => by by_cases hs : s ∈ A <;> simp [hs])
    have hint_r : Integrable (fun s : ℝ => ∫ z, s * (g (s + ∑ j, z j) - g (∑ j, z j)) ∂P') ν :=
      (hF_int.sub hF0_int).integral_prod_left.congr (ae_of_all _ fun s => by
        dsimp only
        exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [Pi.sub_apply]; ring))
    exact integral_mono hint_l hint_r hlow_inner
  have htail_sq : ∫ s in Aᶜ, s ^ 2 ∂ν ≤ (2 * (m + 1 : ℕ) : ℝ)⁻¹ := by
    have hpt : ∀ s ∈ Aᶜ, s ^ 2 ≤ δ⁻¹ * |s| ^ 3 := by
      intro s hs
      have hgt : δ < |s| := not_le.mp hs
      have hsq : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      rw [hsq, inv_mul_eq_div, le_div_iff₀ hδ_pos]
      nlinarith [sq_nonneg |s|]
    calc ∫ s in Aᶜ, s ^ 2 ∂ν
        ≤ ∫ s in Aᶜ, δ⁻¹ * |s| ^ 3 ∂ν :=
          setIntegral_mono_on hν_int2.integrableOn (hν_int3.const_mul δ⁻¹).integrableOn
            hA_meas.compl hpt
      _ ≤ ∫ s, δ⁻¹ * |s| ^ 3 ∂ν :=
          setIntegral_le_integral (hν_int3.const_mul δ⁻¹) (ae_of_all _ fun s => by positivity)
      _ = δ⁻¹ * (γ / ((m + 1 : ℕ) : ℝ)) := by rw [integral_const_mul, hν3]
      _ = (2 * (m + 1 : ℕ) : ℝ)⁻¹ := by
          simp only [δ]
          field_simp [hγ_pos.ne', hn_pos.ne']
  have hA_ge : (2 * (m + 1 : ℕ) : ℝ)⁻¹ ≤ ∫ s in A, s ^ 2 ∂ν := by
    have htot := integral_add_compl hA_meas hν_int2
    rw [hν2] at htot
    have hhalf : ((m + 1 : ℕ) : ℝ)⁻¹ = (2 * (m + 1 : ℕ) : ℝ)⁻¹ + (2 * (m + 1 : ℕ) : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']; ring
    linarith
  have hfinal : (1 / 2 : ℝ) * P'.real B ≤ L := by
    have h1 : (1 / 2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ∫ s in A, s ^ 2 ∂ν := by
      have := mul_le_mul_of_nonneg_left hA_ge hn_pos.le
      have hsimp : ((m + 1 : ℕ) : ℝ) * (2 * (m + 1 : ℕ) : ℝ)⁻¹ = 1 / 2 := by
        field_simp [hn_pos.ne']
      linarith
    calc (1 / 2 : ℝ) * P'.real B
        ≤ (((m + 1 : ℕ) : ℝ) * ∫ s in A, s ^ 2 ∂ν) * P'.real B :=
          mul_le_mul_of_nonneg_right h1 measureReal_nonneg
      _ = ((m + 1 : ℕ) : ℝ) * ((∫ s in A, s ^ 2 ∂ν) * P'.real B) := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * ∫ s, (∫ z, s * (g (s + ∑ j, z j) - g (∑ j, z j)) ∂P') ∂ν :=
          mul_le_mul_of_nonneg_left hlow_outer hn_pos.le
      _ = ∫ y, (∑ i, y i) * g (∑ i, y i) ∂P := hsum_eq.symm
      _ ≤ L := hupper
  have hL_eq : L = (v - u) / 2 + 2 * γ := rfl
  linarith

/-- Helper: second-term Taylor/Fubini bound in Stein's method Berry–Esseen proof. -/
private theorem berry_esseen_term2_bound {m : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {a γ : ℝ} (hν_int2 : Integrable (fun s : ℝ => s ^ 2) ν)
    (hν_int3 : Integrable (fun s : ℝ => |s| ^ 3) ν)
    (hν2 : ∫ s, s ^ 2 ∂ν = ((m + 1 : ℕ) : ℝ)⁻¹)
    (hν3 : ∫ s, |s| ^ 3 ∂ν = γ / ((m + 1 : ℕ) : ℝ))
    (hmeas_df : Measurable (steinDeriv a))
    (hdf_shift : ∀ h : ℝ,
      ∫ z, |steinDeriv a ((∑ j : Fin m, z j) + h) - steinDeriv a (∑ j : Fin m, z j)|
          ∂(Measure.pi fun _ : Fin m => ν) ≤ 6 * |h| + 4 * γ)
    (hT2_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      p.1 * (steinSol a (p.1 + ∑ j, p.2 j) - steinSol a (∑ j, p.2 j) -
        p.1 * steinDeriv a (∑ j, p.2 j))) (ν.prod (Measure.pi fun _ : Fin m => ν))) :
    ((m + 1 : ℕ) : ℝ) *
      |∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
        s * steinDeriv a (∑ j, z j)) ∂(Measure.pi fun _ : Fin m => ν)) ∂ν| ≤ 7 * γ := by
  set P' : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => ν
  have : IsProbabilityMeasure P' := inferInstance
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hinner : ∀ s : ℝ,
      |∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
        s * steinDeriv a (∑ j, z j)) ∂P'| ≤ 3 * |s| ^ 3 + 4 * γ * s ^ 2 := by
    intro s
    have hftc : ∀ z : Fin m → ℝ,
        steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) - s * steinDeriv a (∑ j, z j) =
          ∫ t in (0 : ℝ)..s, (steinDeriv a ((∑ j, z j) + t) - steinDeriv a (∑ j, z j)) := by
      intro z
      rw [add_comm s, steinSol_sub_eq_integral a (∑ j, z j) ((∑ j, z j) + s)]
      have hcomp : ∫ t in (0 : ℝ)..s, steinDeriv a ((∑ j, z j) + t) =
          ∫ u in (∑ j, z j)..((∑ j, z j) + s), steinDeriv a u := by
        simp
      have hint_comp : IntervalIntegrable (fun t => steinDeriv a ((∑ j, z j) +
        t)) volume 0 s := by
        simpa using (intervalIntegrable_steinDeriv a (∑ j, z j) ((∑ j, z j) + s)).comp_add_left
          (∑ j, z j)
      rw [intervalIntegral.integral_sub hint_comp intervalIntegrable_const, hcomp,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpt_abs : ∀ z : Fin m → ℝ,
        |s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
          s * steinDeriv a (∑ j, z j))| ≤
          |s| * ∫ t in (0 : ℝ)..|s|,
            |steinDeriv a ((∑ j, z j) + (if 0 ≤ s then t else -t)) -
              steinDeriv a (∑ j, z j)| := by
      intro z
      rw [hftc z, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
      by_cases hs : 0 ≤ s
      · simp only [hs, ↓reduceIte, abs_of_nonneg hs]
        exact intervalIntegral.abs_integral_le_integral_abs hs
      · have hlt : s < 0 := not_le.mp hs
        simp only [hs, ↓reduceIte]
        rw [abs_of_neg hlt, intervalIntegral.integral_symm, abs_neg]
        have hcomp : ∫ t in (0 : ℝ)..(-s),
            |steinDeriv a ((∑ j, z j) + -t) - steinDeriv a (∑ j, z j)| =
            ∫ u in s..(0 : ℝ), |steinDeriv a ((∑ j, z j) + u) - steinDeriv a (∑ j, z j)| := by
          have h := intervalIntegral.integral_comp_neg
            (f := fun u => |steinDeriv a ((∑ j, z j) + u) - steinDeriv a (∑ j, z j)|)
            (a := (0 : ℝ)) (b := -s)
          simpa using h
        rw [hcomp]
        exact intervalIntegral.abs_integral_le_integral_abs hlt.le
    set sgn : ℝ := if 0 ≤ s then 1 else -1
    have hsgn_abs : ∀ t : ℝ, |sgn * t| = |t| := fun t => by
      rw [abs_mul]; simp only [sgn]; split_ifs <;> simp
    have hFub_int : Integrable (fun q : (Fin m → ℝ) × ℝ =>
        |steinDeriv a ((∑ j, q.1 j) + sgn * q.2) - steinDeriv a (∑ j, q.1 j)|)
        (P'.prod (volume.restrict (Ioc 0 |s|))) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) |s|)) :=
        ⟨by simp [Real.volume_Ioc]⟩
      refine (integrable_const (4 : ℝ)).mono' ?_ (ae_of_all _ fun q => ?_)
      · exact (continuous_abs.measurable.comp ((hmeas_df.comp (by fun_prop)).sub
          (hmeas_df.comp (by fun_prop)))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (abs_nonneg _)]
        have h1 := abs_steinDeriv_le_two a ((∑ j, q.1 j) + sgn * q.2)
        have h2 := abs_steinDeriv_le_two a (∑ j, q.1 j)
        exact (abs_sub _ _).trans (by linarith)
    have hinner_int : Integrable (fun z : Fin m → ℝ =>
        s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
          s * steinDeriv a (∑ j, z j))) P' := by
      refine (integrable_const (4 * s ^ 2)).mono'
        (measurable_const.mul
          ((((continuous_steinSol a).measurable.comp (by fun_prop)).sub
            ((continuous_steinSol a).measurable.comp (by fun_prop))).sub
            (measurable_const.mul (hmeas_df.comp (by fun_prop))))).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_steinSol_sub_le a (∑ j, z j) (s + ∑ j, z j)
      rw [add_sub_cancel_right] at h1
      have h2 : |s * steinDeriv a (∑ j, z j)| ≤ 2 * |s| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_steinDeriv_le_two _ _) (abs_nonneg _)
      have h3 : |steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
          s * steinDeriv a (∑ j, z j)| ≤ 4 * |s| := (abs_sub _ _).trans (by linarith)
      calc |s| * |steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
              s * steinDeriv a (∑ j, z j)|
          ≤ |s| * (4 * |s|) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = 4 * s ^ 2 := by rw [← sq_abs s]; ring
    calc |∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
            s * steinDeriv a (∑ j, z j)) ∂P'|
        ≤ ∫ z, |s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
            s * steinDeriv a (∑ j, z j))| ∂P' := abs_integral_le_integral_abs
      _ ≤ ∫ z, |s| * (∫ t in Ioc (0 : ℝ) |s|,
            |steinDeriv a ((∑ j, z j) + sgn * t) - steinDeriv a (∑ j, z j)|) ∂P' := by
          refine integral_mono hinner_int.abs
            (hFub_int.integral_prod_left.const_mul |s|) fun z => ?_
          have hstep := hpt_abs z
          rw [intervalIntegral.integral_of_le (abs_nonneg s)] at hstep
          refine hstep.trans_eq ?_
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
          simp only [sgn]; split_ifs <;> ring_nf
      _ = |s| * ∫ z, (∫ t in Ioc (0 : ℝ) |s|,
            |steinDeriv a ((∑ j, z j) + sgn * t) - steinDeriv a (∑ j, z j)|) ∂P' :=
          integral_const_mul _ _
      _ = |s| * ∫ t in Ioc (0 : ℝ) |s|,
            (∫ z, |steinDeriv a ((∑ j, z j) + sgn * t) - steinDeriv a (∑ j, z j)| ∂P') := by
          congr 1
          exact integral_integral_swap hFub_int
      _ ≤ |s| * ∫ t in Ioc (0 : ℝ) |s|, (6 * t + 4 * γ) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
          refine setIntegral_mono_on hFub_int.integral_prod_right
            (by fun_prop : Continuous (fun t : ℝ => 6 * t + 4 * γ)).integrableOn_Ioc
            measurableSet_Ioc fun t ht => ?_
          have hst := hdf_shift (sgn * t)
          rwa [hsgn_abs t, abs_of_pos ht.1] at hst
      _ = |s| * (3 * |s| ^ 2 + 4 * γ * |s|) := by
          congr 1
          rw [← intervalIntegral.integral_of_le (abs_nonneg s),
            intervalIntegral.integral_add
              ((by fun_prop : Continuous fun t : ℝ => 6 * t).intervalIntegrable _ _)
              intervalIntegrable_const,
            intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
            sub_zero, smul_eq_mul]
          ring
      _ = 3 * |s| ^ 3 + 4 * γ * s ^ 2 := by
          rw [← sq_abs s]
          ring
  have houter : |∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
      s * steinDeriv a (∑ j, z j)) ∂P') ∂ν| ≤ 3 * (γ / ((m + 1 : ℕ) : ℝ)) +
      4 * γ * ((m + 1 : ℕ) : ℝ)⁻¹ := by
    calc |∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
            s * steinDeriv a (∑ j, z j)) ∂P') ∂ν|
        ≤ ∫ s, |∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
            s * steinDeriv a (∑ j, z j)) ∂P'| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ s, (3 * |s| ^ 3 + 4 * γ * s ^ 2) ∂ν :=
          integral_mono hT2_int.integral_prod_left.abs
            (((hν_int3.const_mul 3).add (hν_int2.const_mul (4 * γ))).congr
              (ae_of_all _ fun _ => rfl)) hinner
      _ = 3 * (γ / ((m + 1 : ℕ) : ℝ)) + 4 * γ * ((m + 1 : ℕ) : ℝ)⁻¹ := by
          rw [integral_add (hν_int3.const_mul 3) (hν_int2.const_mul (4 * γ)),
            integral_const_mul, integral_const_mul, hν3, hν2]
  calc ((m + 1 : ℕ) : ℝ) *
        |∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
          s * steinDeriv a (∑ j, z j)) ∂P') ∂ν|
      ≤ ((m + 1 : ℕ) : ℝ) *
        (3 * (γ / ((m + 1 : ℕ) : ℝ)) + 4 * γ * ((m + 1 : ℕ) : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left houter hn_pos.le
    _ = 7 * γ := by field_simp [hn_pos.ne']; ring

/-- **Berry–Esseen Theorem**:
For i.i.d. real random variables `X₁, …, Xₙ` with law `μ` having mean `0`, variance `1`, and
finite third moment, `|Pr[(∑ Xᵢ) / √n < a] - Pr[Z < a]| ≤ 17 * E[|X|³] / √n` uniformly for all
`a ∈ ℝ`. -/
theorem berry_esseen_iid {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) (h₁ : ∫ x, x ∂μ = 0) (h₂ : ∫ x, x ^ 2 ∂μ = 1)
    {n : ℕ} (hn : 0 < n) (a : ℝ) :
    |(Measure.pi (fun _ : Fin n => μ)).real {x | (∑ i, x i) / √(n : ℝ) < a} -
        (gaussianReal 0 1).real (Iio a)| ≤
      17 * (∫ x, |x| ^ 3 ∂μ) / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hρ_ge : 1 ≤ ∫ x, |x| ^ 3 ∂μ := by
    have hmem2 : Integrable (fun x : ℝ => x ^ 2) μ := by
      have h2' := hμ.mono_exponent (show (2 : ℝ≥0∞) ≤ 3 by norm_num)
      simpa using h2'.integrable_norm_rpow (by norm_num) (by norm_num)
    have hmem3 : Integrable (fun x : ℝ => |x| ^ 3) μ := by
      simpa [Real.norm_eq_abs] using hμ.integrable_norm_rpow (by norm_num) (by norm_num)
    have hpt : ∀ x : ℝ, 3 * x ^ 2 ≤ 2 * |x| ^ 3 + 1 := fun x => by
      have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hsq]
      nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
    have hint := integral_mono (hmem2.const_mul 3)
      ((hmem3.const_mul 2).add (integrable_const 1)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, h₂, integral_add (hmem3.const_mul 2) (integrable_const 1),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul] at hint
    linarith
  set ρ : ℝ := ∫ x, |x| ^ 3 ∂μ
  set γ : ℝ := ρ / √(n : ℝ)
  have hγ_pos : 0 < γ := div_pos (by linarith) hsqn_pos
  have hgauss_Iio : (gaussianReal 0 1).real (Iio a) = cdf (gaussianReal 0 1) a := by
    rw [cdf_eq_real]
    have hno : (gaussianReal 0 1).real {a} = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      simp [Measure.real]
    have hsplit : Iic a = Iio a ∪ {a} := Iio_union_right.symm
    rw [hsplit, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl a))
      (measurableSet_singleton a), hno, add_zero]
  rw [hgauss_Iio]
  by_cases htriv : 1 ≤ 17 * γ
  · have hp1 : 0 ≤ (Measure.pi (fun _ : Fin n => μ)).real {x | (∑ i, x i) / √(n : ℝ) < a} :=
      measureReal_nonneg
    have hp2 : (Measure.pi (fun _ : Fin n => μ)).real {x | (∑ i, x i) / √(n : ℝ) < a} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hq1 := cdf_nonneg (gaussianReal 0 1) a
    have hq2 := cdf_le_one (gaussianReal 0 1) a
    have habs : |(Measure.pi (fun _ : Fin n => μ)).real {x | (∑ i, x i) / √(n : ℝ) < a} -
        cdf (gaussianReal 0 1) a| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ 1 := habs
      _ ≤ 17 * γ := htriv
      _ = 17 * ρ / √(n : ℝ) := by ring
  push Not at htriv
  -- Therefore `n ≥ 2` (since `ρ ≥ 1`, `n = 1` would give `17 * γ ≥ 17 > 1`).
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    simp only [Nat.cast_one, Real.sqrt_one, div_one, γ] at htriv
    linarith
  -- Rescale `ν = μ.map (· / √n)`.
  set c : ℝ := (√(n : ℝ))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hsqn_pos
  set ν : Measure ℝ := μ.map (fun x => c * x)
  have : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (measurable_const_mul c) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  set P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ν)
  have : IsProbabilityMeasure P := inferInstance
  have hmem1 : Integrable (fun x : ℝ => x) μ := by
    have h1' := hμ.mono_exponent (show (1 : ℝ≥0∞) ≤ 3 by norm_num)
    exact memLp_one_iff_integrable.mp h1'
  have hmem2 : Integrable (fun x : ℝ => x ^ 2) μ := by
    have h2' := hμ.mono_exponent (show (2 : ℝ≥0∞) ≤ 3 by norm_num)
    simpa using h2'.integrable_norm_rpow (by norm_num) (by norm_num)
  have hmem3 : Integrable (fun x : ℝ => |x| ^ 3) μ := by
    simpa [Real.norm_eq_abs] using hμ.integrable_norm_rpow (by norm_num) (by norm_num)
  have hν_int1 : Integrable (fun s : ℝ => s) ν := by
    rw [integrable_map_measure (by fun_prop) (measurable_const_mul c).aemeasurable]
    exact hmem1.const_mul c
  have hν_int2 : Integrable (fun s : ℝ => s ^ 2) ν := by
    rw [integrable_map_measure (by fun_prop) (measurable_const_mul c).aemeasurable]
    exact (hmem2.const_mul (c ^ 2)).congr (ae_of_all _ fun x => by simp [mul_pow])
  have hν_int3 : Integrable (fun s : ℝ => |s| ^ 3) ν := by
    rw [integrable_map_measure (by fun_prop) (measurable_const_mul c).aemeasurable]
    exact (hmem3.const_mul (c ^ 3)).congr (ae_of_all _ fun x => by
      simp [abs_mul, abs_of_pos hc_pos, mul_pow])
  have hν1 : ∫ s, s ∂ν = 0 := by
    rw [integral_map (measurable_const_mul c).aemeasurable (by fun_prop),
      integral_const_mul, h₁, mul_zero]
  have hν2 : ∫ s, s ^ 2 ∂ν = (n : ℝ)⁻¹ := by
    rw [integral_map (measurable_const_mul c).aemeasurable (by fun_prop)]
    simp only [mul_pow, integral_const_mul, h₂, mul_one, c, inv_pow, Real.sq_sqrt hn_pos.le]
  have hν3 : ∫ s, |s| ^ 3 ∂ν = γ / (n : ℝ) := by
    rw [integral_map (measurable_const_mul c).aemeasurable (by fun_prop)]
    have heq : (fun x : ℝ => |c * x| ^ 3) = fun x => c ^ 3 * |x| ^ 3 := by
      ext x; rw [abs_mul, abs_of_pos hc_pos, mul_pow]
    rw [heq, integral_const_mul]
    have hc3 : c ^ 3 = ((n : ℝ) * √(n : ℝ))⁻¹ := by
      simp only [c, inv_pow]
      congr 1
      calc √(n : ℝ) ^ 3 = √(n : ℝ) ^ 2 * √(n : ℝ) := by ring
        _ = (n : ℝ) * √(n : ℝ) := by rw [Real.sq_sqrt hn_pos.le]
    rw [hc3]
    simp only [γ, ρ]
    ring
  have hprob_eq : (Measure.pi (fun _ : Fin n => μ)).real {x | (∑ i, x i) / √(n : ℝ) < a} =
      P.real {y | ∑ i, y i < a} := by
    have hmap : P = (Measure.pi (fun _ : Fin n => μ)).map (fun x i => c * x i) := by
      exact (Measure.pi_map_pi fun _ : Fin n => (measurable_const_mul c).aemeasurable).symm
    rw [hmap, map_measureReal_apply (by fun_prop) (measurableSet_lt (by fun_prop) measurable_const)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← Finset.mul_sum, c, div_eq_inv_mul]
  rw [hprob_eq]
  -- Write `n = m + 1` so `Fin n = Fin (m + 1)` cleanly splits via `piFinSuccAbove`.
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst hm
  set P' : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => ν)
  have : IsProbabilityMeasure P' := inferInstance
  -- Leave-one-out expectation splitting helper via `measurePreserving_piFinSuccAbove`.
  have hsplit_int : ∀ (i : Fin (m + 1)) (F : ℝ → ℝ → ℝ),
      Integrable (fun p : ℝ × (Fin m → ℝ) => F p.1 (∑ j, p.2 j)) (ν.prod P') →
      ∫ y, F (y i) (∑ j ∈ Finset.univ.erase i, y j) ∂P =
        ∫ s, (∫ z, F s (∑ j, z j) ∂P') ∂ν := by
    intro i F hF
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i
    have hrew : (fun y : Fin (m + 1) → ℝ => F (y i) (∑ j ∈ Finset.univ.erase i, y j)) =
        fun y => (fun p : ℝ × (Fin m → ℝ) => F p.1 (∑ j, p.2 j))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i y) := by
      ext y
      simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth]
      congr 1
      have hsum := Fin.sum_univ_succAbove y i
      have hadd := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
      linarith
    rw [hrew, hmp.integral_comp' (g := fun p : ℝ × (Fin m → ℝ) => F p.1 (∑ j, p.2 j)),
      integral_prod _ hF]
  -- L² bound on `∑ y i` and `∑ z j`.
  have hcoord_sq : ∀ i : Fin (m + 1), Integrable (fun y : Fin (m + 1) → ℝ => y i ^ 2) P := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin (m + 1) => ν) i
    exact hmp.integrable_comp_of_integrable hν_int2
  have hcoord_int : ∀ i : Fin (m + 1), Integrable (fun y : Fin (m + 1) → ℝ => y i) P := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin (m + 1) => ν) i
    exact hmp.integrable_comp_of_integrable hν_int1
  have hsum_L2 : ∫ y, (∑ i : Fin (m + 1), y i) ^ 2 ∂P = 1 := by
    have hcross : ∀ i j : Fin (m + 1), i ≠ j → ∫ y, y i * y j ∂P = 0 := by
      intro i j hij
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
      have hrew : (fun y : Fin (m + 1) → ℝ => y i * y (i.succAbove j')) =
          fun y => (fun p : ℝ × (Fin m → ℝ) => p.1 * p.2 j')
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i y) := by
        ext y; simp [Fin.removeNth]
      rw [hrew, hmp.integral_comp' (g := fun p : ℝ × (Fin m → ℝ) => p.1 * p.2 j'),
        integral_prod_mul (f := fun x : ℝ => x) (g := fun z : Fin m → ℝ => z j'), hν1, zero_mul]
    have hsq_exp : ∀ y : Fin (m + 1) → ℝ,
        (∑ i, y i) ^ 2 = ∑ i, y i ^ 2 + ∑ i, ∑ j ∈ Finset.univ.erase i, y i * y j := by
      intro y
      rw [sq, Finset.sum_mul]
      have h1 : ∀ i, y i * ∑ j, y j = y i ^ 2 + ∑ j ∈ Finset.univ.erase i, y i * y j := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      simp_rw [h1, Finset.sum_add_distrib]
    simp_rw [hsq_exp]
    have hint_prod : ∀ i j : Fin (m + 1), i ≠ j → Integrable (fun y : Fin (m + 1) →
      ℝ => y i * y j) P := by
      intro i j hij
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
      have hrew : (fun y : Fin (m + 1) → ℝ => y i * y (i.succAbove j')) =
          (fun p : ℝ × (Fin m → ℝ) => p.1 * p.2 j') ∘
            MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i := by
        ext y; simp [Fin.removeNth]
      rw [hrew]
      have hInt' : Integrable (fun z : Fin m → ℝ => z j') P' :=
        (measurePreserving_eval (fun _ : Fin m => ν) j').integrable_comp_of_integrable hν_int1
      exact hmp.integrable_comp_of_integrable (hν_int1.mul_prod hInt')
    rw [integral_add (integrable_finsetSum _ fun i _ => hcoord_sq i)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
        hint_prod i j (Finset.ne_of_mem_erase hj).symm),
      integral_finsetSum _ fun i _ => hcoord_sq i,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
        hint_prod i j (Finset.ne_of_mem_erase hj).symm]
    have hdiag : ∑ i : Fin (m + 1), ∫ y, y i ^ 2 ∂P = 1 := by
      have heach : ∀ i : Fin (m + 1), ∫ y, y i ^ 2 ∂P = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        intro i
        rw [← hν2, ← (measurePreserving_eval (fun _ : Fin (m + 1) => ν) i).map_eq,
          integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn_pos.ne'
    have hoff : ∑ i : Fin (m + 1), ∫ y, ∑ j ∈ Finset.univ.erase i, y i * y j ∂P = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum _ fun j hj => hint_prod i j (Finset.ne_of_mem_erase hj).symm]
      exact Finset.sum_eq_zero fun j hj => hcross i j (Finset.ne_of_mem_erase hj).symm
    linarith
  have hcs_fin : ∀ {k : ℕ} (v : Fin k → ℝ), (∑ i, v i) ^ 2 ≤ (k : ℝ) * ∑ i, v i ^ 2 := by
    intro k v
    have hnn : (0 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, (v i - v j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin k, ∑ j : Fin k, (v i - v j) ^ 2 =
        2 * (k : ℝ) * (∑ i, v i ^ 2) - 2 * (∑ i, v i) ^ 2 := by
      have h1 : ∀ i j : Fin k, (v i - v j) ^ 2 = v i ^ 2 - 2 * v i * v j + v j ^ 2 :=
        fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum, sq]
      ring
    linarith
  have hsum_L1 : ∫ y, |∑ i : Fin (m + 1), y i| ∂P ≤ 1 := by
    have hsq_int : Integrable (fun y : Fin (m + 1) → ℝ => (∑ i, y i) ^ 2) P := by
      have hsq_bound : ∀ y : Fin (m + 1) → ℝ,
          (∑ i, y i) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ∑ i, y i ^ 2 := fun y => hcs_fin y
      refine ((integrable_finsetSum Finset.univ fun i _ => hcoord_sq i).const_mul
        ((m + 1 : ℕ) : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq_bound y
    have habs_le : ∀ y : Fin (m + 1) → ℝ, |∑ i, y i| ≤ ((∑ i, y i) ^ 2 + 1) / 2 := fun y => by
      have hsq : (∑ i, y i) ^ 2 = |∑ i, y i| ^ 2 := (sq_abs _).symm
      rw [hsq]
      nlinarith [sq_nonneg (|∑ i, y i| - 1)]
    have hint_abs : Integrable (fun y : Fin (m + 1) → ℝ => |∑ i, y i|) P :=
      (integrable_finsetSum _ fun i _ => hcoord_int i).abs
    have hmono := integral_mono hint_abs ((hsq_int.add (integrable_const 1)).div_const 2) habs_le
    simp only [Pi.add_apply] at hmono
    rw [integral_div, integral_add hsq_int (integrable_const 1), hsum_L2, integral_const,
      probReal_univ, smul_eq_mul] at hmono
    linarith
  have hsum'_L1 : ∫ z, |∑ j : Fin m, z j| ∂P' ≤ 1 := by
    have hcoord'_int : ∀ j : Fin m, Integrable (fun z : Fin m → ℝ => z j) P' := fun j =>
      (measurePreserving_eval (fun _ : Fin m => ν) j).integrable_comp_of_integrable hν_int1
    have hcoord'_sq : ∀ j : Fin m, Integrable (fun z : Fin m → ℝ => z j ^ 2) P' := fun j =>
      (measurePreserving_eval (fun _ : Fin m => ν) j).integrable_comp_of_integrable hν_int2
    have hL2' : ∫ z, (∑ j : Fin m, z j) ^ 2 ∂P' ≤ 1 := by
      have hm_pos : 0 < m := by omega
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hcross' : ∀ i j : Fin m, i ≠ j → ∫ z, z i * z j ∂P' = 0 := by
        intro i j hij
        subst hm'
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => ν) i
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
        have hrew : (fun z : Fin (m' + 1) → ℝ => z i * z (i.succAbove j')) =
            fun z => (fun p : ℝ × (Fin m' → ℝ) => p.1 * p.2 j')
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) i z) := by
          ext z; simp [Fin.removeNth]
        rw [hrew, hmp.integral_comp' (g := fun p : ℝ × (Fin m' → ℝ) => p.1 * p.2 j'),
          integral_prod_mul (f := fun x : ℝ => x) (g := fun z : Fin m' → ℝ => z j'), hν1, zero_mul]
      have hint_prod' : ∀ i j : Fin m, i ≠ j → Integrable (fun z : Fin m → ℝ => z i * z j) P' := by
        intro i j hij
        subst hm'
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => ν) i
        obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
        have hrew : (fun z : Fin (m' + 1) → ℝ => z i * z (i.succAbove j')) =
            (fun p : ℝ × (Fin m' → ℝ) => p.1 * p.2 j') ∘
              MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) i := by
          ext z; simp [Fin.removeNth]
        rw [hrew]
        have hInt'' : Integrable (fun w : Fin m' → ℝ => w j') (Measure.pi fun _ : Fin m' => ν) :=
          (measurePreserving_eval (fun _ : Fin m' => ν) j').integrable_comp_of_integrable hν_int1
        exact hmp.integrable_comp_of_integrable (hν_int1.mul_prod hInt'')
      have hsq_exp : ∀ z : Fin m → ℝ,
          (∑ i, z i) ^ 2 = ∑ i, z i ^ 2 + ∑ i, ∑ j ∈ Finset.univ.erase i, z i * z j := by
        intro z
        rw [sq, Finset.sum_mul]
        have h1 : ∀ i, z i * ∑ j, z j = z i ^ 2 + ∑ j ∈ Finset.univ.erase i, z i * z j := by
          intro i
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
        simp_rw [h1, Finset.sum_add_distrib]
      simp_rw [hsq_exp]
      rw [integral_add (integrable_finsetSum _ fun i _ => hcoord'_sq i)
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
          hint_prod' i j (Finset.ne_of_mem_erase hj).symm),
        integral_finsetSum _ fun i _ => hcoord'_sq i,
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
          hint_prod' i j (Finset.ne_of_mem_erase hj).symm]
      have hdiag' : ∑ i : Fin m, ∫ z, z i ^ 2 ∂P' = (m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ := by
        have heach : ∀ i : Fin m, ∫ z, z i ^ 2 ∂P' = ((m + 1 : ℕ) : ℝ)⁻¹ := by
          intro i
          rw [← hν2, ← (measurePreserving_eval (fun _ : Fin m => ν) i).map_eq,
            integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
        simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hoff' : ∑ i : Fin m, ∫ z, ∑ j ∈ Finset.univ.erase i, z i * z j ∂P' = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_finsetSum _ fun j hj => hint_prod' i j (Finset.ne_of_mem_erase hj).symm]
        exact Finset.sum_eq_zero fun j hj => hcross' i j (Finset.ne_of_mem_erase hj).symm
      rw [hdiag', hoff', add_zero, ← div_eq_mul_inv, div_le_one hn_pos]
      exact_mod_cast Nat.le_succ m
    have hsq_int' : Integrable (fun z : Fin m → ℝ => (∑ j, z j) ^ 2) P' := by
      refine ((integrable_finsetSum Finset.univ fun j _ => hcoord'_sq j).const_mul (m : ℝ)).mono'
        (by fun_prop) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hcs_fin z
    have hint_abs' : Integrable (fun z : Fin m → ℝ => |∑ j, z j|) P' :=
      (integrable_finsetSum _ fun j _ => hcoord'_int j).abs
    have hmono := integral_mono hint_abs' ((hsq_int'.add (integrable_const 1)).div_const 2)
      (fun z => by
        simp only [Pi.add_apply]
        have hsq : (∑ j, z j) ^ 2 = |∑ j, z j| ^ 2 := (sq_abs _).symm
        rw [hsq]; nlinarith [sq_nonneg (|∑ j, z j| - 1)])
    simp only [Pi.add_apply] at hmono
    rw [integral_div, integral_add hsq_int' (integrable_const 1), integral_const,
      probReal_univ, smul_eq_mul] at hmono
    linarith
  -- Step 1: Chen–Shao concentration inequality for `W' = ∑_{j : Fin m} z j`.
  have hconc : ∀ u v : ℝ, u ≤ v →
      P'.real {z | ∑ j : Fin m, z j ∈ Icc u v} ≤ (v - u) + 4 * γ :=
    berry_esseen_chen_shao_conc hγ_pos hν_int1 hν_int2 hν_int3 hν1 hν2 hν3
      hsplit_int hcoord_int hsum_L1
  -- Step 2: Stein's identity and expectation estimate.
  have hν_abs1 : ∫ s, |s| ∂ν ≤ γ := by
    have h1 : ∫ s, |s| ∂ν ≤ √(∫ s, s ^ 2 ∂ν) := by
      -- Cauchy–Schwarz: `(∫ |s|)^2 ≤ ∫ s^2` on a probability measure.
      have hsq : ∀ s : ℝ, |s| ≤ √((m + 1 : ℕ) : ℝ) * s ^ 2 / 2 +
          (2 * √((m + 1 : ℕ) : ℝ))⁻¹ := fun s => by
        have : 0 ≤ (√((m + 1 : ℕ) : ℝ) * |s| - 1) ^ 2 := sq_nonneg _
        have h2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
        rw [h2]
        field_simp [hsqn_pos.ne']
        nlinarith [Real.sq_sqrt hn_pos.le]
      have hmono := integral_mono hν_int1.abs
        (((hν_int2.const_mul √((m + 1 : ℕ) : ℝ)).div_const 2).add (integrable_const _)) hsq
      simp only [Pi.add_apply] at hmono
      rw [integral_add ((hν_int2.const_mul √((m + 1 : ℕ) : ℝ)).div_const 2) (integrable_const _),
        integral_div, integral_const_mul, hν2, integral_const, probReal_univ, smul_eq_mul,
        one_mul] at hmono
      have hrew : √((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹ / 2 +
          (2 * √((m + 1 : ℕ) : ℝ))⁻¹ = (√((m + 1 : ℕ) : ℝ))⁻¹ := by
        have hsqn : √((m + 1 : ℕ) : ℝ) * √((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
          Real.mul_self_sqrt hn_pos.le
        field_simp [hsqn_pos.ne', hn_pos.ne']
        linarith
      rw [hrew] at hmono
      have hsqrt_inv : √(((m + 1 : ℕ) : ℝ)⁻¹) = (√((m + 1 : ℕ) : ℝ))⁻¹ := by
        rw [Real.sqrt_inv]
      rwa [hν2, hsqrt_inv]
    have hinv_le : (√((m + 1 : ℕ) : ℝ))⁻¹ ≤ γ := by
      simp only [γ]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hρ_ge hsqn_pos.le
    rw [hν2, Real.sqrt_inv] at h1
    exact h1.trans hinv_le
  -- Bound the pointwise difference `E_{W'}[|df(W' + h) - df(W')|] ≤ 6 |h| + 4 γ`.
  have hdf_shift : ∀ h : ℝ,
      ∫ z, |steinDeriv a ((∑ j : Fin m, z j) + h) - steinDeriv a (∑ j : Fin m, z j)| ∂P' ≤
        6 * |h| + 4 * γ := by
    intro h
    have hint_lhs : Integrable
        (fun z : Fin m → ℝ =>
          |steinDeriv a ((∑ j, z j) + h) - steinDeriv a (∑ j, z j)|) P' := by
      refine (integrable_const (4 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
      · have hmeas_d : Measurable (steinDeriv a) := measurable_steinDeriv a
        have hsum_m : Measurable (fun z : Fin m → ℝ => ∑ j, z j) := by fun_prop
        exact (continuous_abs.measurable.comp ((hmeas_d.comp (hsum_m.add measurable_const)).sub
          (hmeas_d.comp hsum_m))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (abs_nonneg _)]
        calc |steinDeriv a ((∑ j, z j) + h) - steinDeriv a (∑ j, z j)|
            ≤ |steinDeriv a ((∑ j, z j) + h)| + |steinDeriv a (∑ j, z j)| := abs_sub _ _
          _ ≤ 2 + 2 := add_le_add (abs_steinDeriv_le_two _ _) (abs_steinDeriv_le_two _ _)
          _ = 4 := by norm_num
    have hsum'_abs_int : Integrable (fun z : Fin m → ℝ => |∑ j : Fin m, z j|) P' :=
      (integrable_finsetSum _ fun j _ =>
        (measurePreserving_eval (fun _ : Fin m => ν) j).integrable_comp_of_integrable hν_int1).abs
    set S_h : Set (Fin m → ℝ) := {z | ∑ j : Fin m, z j ∈ Icc (a - |h|) (a + |h|)}
    have hSh_meas : MeasurableSet S_h := measurableSet_Icc.preimage (by fun_prop)
    have hint_lin : Integrable (fun z : Fin m → ℝ => 2 * (1 + |∑ j, z j|) * |h|) P' :=
      ((((integrable_const 1).add hsum'_abs_int).const_mul 2).mul_const |h|).congr
        (ae_of_all _ fun _ => rfl)
    have hint_rhs : Integrable (fun z : Fin m → ℝ =>
        2 * (1 + |∑ j, z j|) * |h| + S_h.indicator (fun _ => (1 : ℝ)) z) P' :=
      (hint_lin.add ((integrable_const 1).indicator hSh_meas)).congr (ae_of_all _ fun _ => rfl)
    have hpt : ∀ z : Fin m → ℝ,
        |steinDeriv a ((∑ j, z j) + h) - steinDeriv a (∑ j, z j)| ≤
          2 * (1 + |∑ j, z j|) * |h| + S_h.indicator (fun _ => (1 : ℝ)) z := fun z => by
      have hb := abs_steinDeriv_sub_le a (∑ j, z j) h
      by_cases hz : ∑ j, z j ∈ Icc (a - |h|) (a + |h|)
      · rw [Set.indicator_of_mem (show z ∈ S_h from hz)]
        simp only [hz, ↓reduceIte] at hb
        exact hb
      · rw [Set.indicator_of_notMem (show z ∉ S_h from hz)]
        simp only [hz, ↓reduceIte] at hb
        exact hb
    have hmono := integral_mono hint_lhs hint_rhs hpt
    rw [integral_add hint_lin ((integrable_const 1).indicator hSh_meas),
      integral_mul_const, integral_const_mul, integral_add (integrable_const 1) hsum'_abs_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_indicator_const _ hSh_meas, smul_eq_mul, mul_one] at hmono
    have hconc_h := hconc (a - |h|) (a + |h|) (by linarith [abs_nonneg h])
    have hlin : 2 * (1 + ∫ z, |∑ j, z j| ∂P') * |h| ≤ 4 * |h| := by
      have : 1 + ∫ z, |∑ j, z j| ∂P' ≤ 2 := by linarith
      nlinarith [abs_nonneg h]
    linarith
  -- Now write the Stein identity `P{W < a} - Φ(a) = E[df(W) - W f(W)]`.
  have hmeas_df : Measurable (steinDeriv a) := measurable_steinDeriv a
  have hdf_P_int : Integrable (fun y : Fin (m + 1) → ℝ => steinDeriv a (∑ i, y i)) P :=
    (integrable_const 2).mono' (hmeas_df.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two a _)
  have hWf_P_int : Integrable (fun y : Fin (m + 1) → ℝ =>
      (∑ i, y i) * steinSol a (∑ i, y i)) P :=
    (integrable_const 1).mono'
      ((by fun_prop : Measurable fun y : Fin (m + 1) → ℝ => ∑ i, y i).mul
        ((continuous_steinSol a).measurable.comp (by fun_prop))).aestronglyMeasurable
      (ae_of_all _ fun y => by
        simpa [Real.norm_eq_abs] using abs_mul_steinSol_le_one a _)
  have hstein_id : P.real {y | ∑ i, y i < a} - cdf (gaussianReal 0 1) a =
      ∫ y, (steinDeriv a (∑ i, y i) - (∑ i, y i) * steinSol a (∑ i, y i)) ∂P := by
    have hpt : ∀ y : Fin (m + 1) → ℝ,
        steinDeriv a (∑ i, y i) - (∑ i, y i) * steinSol a (∑ i, y i) =
          ({y' : Fin (m + 1) → ℝ | ∑ i, y' i < a}).indicator (fun _ => (1 : ℝ)) y -
            cdf (gaussianReal 0 1) a := fun y => by
      rw [steinDeriv_eq]
      by_cases hy : ∑ i, y i < a
      · have hmem : y ∈ {y' : Fin (m + 1) → ℝ | ∑ i, y' i < a} := hy
        simp only [hy, ↓reduceIte, Set.indicator_of_mem hmem]
        ring
      · have hnot : y ∉ {y' : Fin (m + 1) → ℝ | ∑ i, y' i < a} := hy
        simp only [hy, ↓reduceIte, Set.indicator_of_notMem hnot]
        ring
    simp_rw [hpt]
    have hmeas_set : MeasurableSet {y' : Fin (m + 1) → ℝ | ∑ i, y' i < a} :=
      measurableSet_lt (by fun_prop) measurable_const
    rw [integral_sub ((integrable_const 1).indicator hmeas_set) (integrable_const _),
      integral_indicator_const _ hmeas_set, smul_eq_mul, mul_one,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  -- Decompose `E[df(W) - W f(W)] = Term1 + Term2` over the `m + 1` i.i.d. coordinates.
  have hT1_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      steinDeriv a (p.1 + ∑ j, p.2 j) - steinDeriv a (∑ j, p.2 j)) (ν.prod P') :=
    (integrable_const 4).mono' ((hmeas_df.comp (by fun_prop)).sub
      (hmeas_df.comp (by fun_prop))).aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        have h1 := abs_steinDeriv_le_two a (p.1 + ∑ j, p.2 j)
        have h2 := abs_steinDeriv_le_two a (∑ j, p.2 j)
        exact (abs_sub _ _).trans (by linarith))
  have hT2_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      p.1 * (steinSol a (p.1 + ∑ j, p.2 j) - steinSol a (∑ j, p.2 j) -
        p.1 * steinDeriv a (∑ j, p.2 j))) (ν.prod P') := by
    refine ((hν_int2.const_mul 4).comp_fst (ν := P')).mono'
      (measurable_fst.mul
        ((((continuous_steinSol a).measurable.comp (by fun_prop)).sub
          ((continuous_steinSol a).measurable.comp (by fun_prop))).sub
          (measurable_fst.mul (hmeas_df.comp (by fun_prop))))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_steinSol_sub_le a (∑ j, p.2 j) (p.1 + ∑ j, p.2 j)
    rw [add_sub_cancel_right] at h1
    have h2 : |p.1 * steinDeriv a (∑ j, p.2 j)| ≤ 2 * |p.1| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_steinDeriv_le_two _ _) (abs_nonneg _)
    have h3 : |steinSol a (p.1 + ∑ j, p.2 j) - steinSol a (∑ j, p.2 j) -
        p.1 * steinDeriv a (∑ j, p.2 j)| ≤ 4 * |p.1| :=
      (abs_sub _ _).trans (by linarith)
    calc |p.1| * |steinSol a (p.1 + ∑ j, p.2 j) - steinSol a (∑ j, p.2 j) -
            p.1 * steinDeriv a (∑ j, p.2 j)|
        ≤ |p.1| * (4 * |p.1|) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ = 4 * p.1 ^ 2 := by rw [← sq_abs p.1]; ring
  have hdecomp : P.real {y | ∑ i, y i < a} - cdf (gaussianReal 0 1) a =
      (∫ s, (∫ z, (steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)) ∂P') ∂ν) -
      ((m + 1 : ℕ) : ℝ) *
        ∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
          s * steinDeriv a (∑ j, z j)) ∂P') ∂ν := by
    rw [hstein_id, integral_sub hdf_P_int hWf_P_int]
    -- Rewrite `∫ df(W)` using `i = 0` via `hsplit_int`.
    have h0 : Fin (m + 1) := 0
    have hdf_eq : ∫ y, steinDeriv a (∑ i, y i) ∂P =
        ∫ s, (∫ z, steinDeriv a (s + ∑ j, z j) ∂P') ∂ν := by
      have hrew : (fun y : Fin (m + 1) → ℝ => steinDeriv a (∑ i, y i)) =
          fun y => steinDeriv a (y h0 + ∑ j ∈ Finset.univ.erase h0, y j) := by
        ext y; rw [Finset.add_sum_erase Finset.univ y (Finset.mem_univ h0)]
      rw [hrew]
      refine hsplit_int h0 (fun s w => steinDeriv a (s + w)) ?_
      exact (integrable_const 2).mono' (hmeas_df.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two a _)
    -- Rewrite `∫ W f(W)` as `(m + 1) * ∫ s, ∫ z, s * f(s + W')`.
    have hterm_f_int : ∀ i : Fin (m + 1),
        Integrable (fun y : Fin (m + 1) → ℝ => y i * steinSol a (∑ j, y j)) P := fun i =>
      ((hcoord_int i).abs.const_mul 2).mono'
        ((by fun_prop : Measurable fun y : Fin (m + 1) → ℝ => y i).mul
          ((continuous_steinSol a).measurable.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (steinSol_nonneg _ _), mul_comm]
          exact mul_le_mul_of_nonneg_right (steinSol_le_two _ _) (abs_nonneg _))
    have hWf_eq : ∫ y, (∑ i, y i) * steinSol a (∑ i, y i) ∂P =
        ((m + 1 : ℕ) : ℝ) * ∫ s, (∫ z, s * steinSol a (s + ∑ j, z j) ∂P') ∂ν := by
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ fun i _ => hterm_f_int i]
      have heach : ∀ i : Fin (m + 1),
          ∫ y, y i * steinSol a (∑ j, y j) ∂P =
            ∫ s, (∫ z, s * steinSol a (s + ∑ j, z j) ∂P') ∂ν := by
        intro i
        have hrew : (fun y : Fin (m + 1) → ℝ => y i * steinSol a (∑ j, y j)) =
            fun y => y i * steinSol a (y i + ∑ j ∈ Finset.univ.erase i, y j) := by
          ext y; rw [Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)]
        rw [hrew]
        refine hsplit_int i (fun s w => s * steinSol a (s + w)) ?_
        exact ((hν_int1.abs.const_mul 2).comp_fst (ν := P')).mono'
          (measurable_fst.mul
            ((continuous_steinSol a).measurable.comp (by fun_prop))).aestronglyMeasurable
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (steinSol_nonneg _ _), mul_comm]
            exact mul_le_mul_of_nonneg_right (steinSol_le_two _ _) (abs_nonneg _))
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Zero mean and variance identities on `ν × P'`.
    have hzero_f : ∫ s, (∫ z, s * steinSol a (∑ j, z j) ∂P') ∂ν = 0 := by
      simp_rw [integral_const_mul, integral_mul_const, hν1, zero_mul]
    have hvar_df : ((m + 1 : ℕ) : ℝ) *
        ∫ s, (∫ z, s ^ 2 * steinDeriv a (∑ j, z j) ∂P') ∂ν =
        ∫ z, steinDeriv a (∑ j, z j) ∂P' := by
      simp_rw [integral_const_mul, integral_mul_const, hν2]
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    have hconst_df : ∫ s, (∫ z, steinDeriv a (∑ j, z j) ∂P') ∂ν =
        ∫ z, steinDeriv a (∑ j, z j) ∂P' := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hI1_int : Integrable (fun p : ℝ × (Fin m → ℝ) => steinDeriv a (p.1 + ∑ j, p.2 j))
        (ν.prod P') :=
      (integrable_const 2).mono' (hmeas_df.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two a _)
    have hI2_int : Integrable (fun p : ℝ × (Fin m → ℝ) => steinDeriv a (∑ j, p.2 j)) (ν.prod P') :=
      (integrable_const 2).mono' (hmeas_df.comp (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using abs_steinDeriv_le_two a _)
    have hI3_int : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 * steinSol a (p.1 + ∑ j, p.2 j))
        (ν.prod P') :=
      ((hν_int1.abs.const_mul 2).comp_fst (ν := P')).mono'
        (measurable_fst.mul
          ((continuous_steinSol a).measurable.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (steinSol_nonneg _ _), mul_comm]
          exact mul_le_mul_of_nonneg_right (steinSol_le_two _ _) (abs_nonneg _))
    have hI4_int : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 * steinSol a (∑ j, p.2 j))
        (ν.prod P') :=
      ((hν_int1.abs.const_mul 2).comp_fst (ν := P')).mono'
        (measurable_fst.mul
          ((continuous_steinSol a).measurable.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (steinSol_nonneg _ _), mul_comm]
          exact mul_le_mul_of_nonneg_right (steinSol_le_two _ _) (abs_nonneg _))
    have hI5_int : Integrable (fun p : ℝ × (Fin m → ℝ) => p.1 ^ 2 * steinDeriv a (∑ j, p.2 j))
        (ν.prod P') :=
      ((hν_int2.const_mul 2).comp_fst (ν := P')).mono'
        ((measurable_fst.pow_const 2).mul (hmeas_df.comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right (abs_steinDeriv_le_two _ _) (sq_nonneg _))
    have hsub1 : ∫ s, (∫ z, (steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)) ∂P') ∂ν =
        (∫ s, (∫ z, steinDeriv a (s + ∑ j, z j) ∂P') ∂ν) -
        (∫ s, (∫ z, steinDeriv a (∑ j, z j) ∂P') ∂ν) := by
      rw [← integral_prod _ hT1_int, integral_sub hI1_int hI2_int,
        integral_prod _ hI1_int, integral_prod _ hI2_int]
    have hsub2 : ∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
          s * steinDeriv a (∑ j, z j)) ∂P') ∂ν =
        (∫ s, (∫ z, s * steinSol a (s + ∑ j, z j) ∂P') ∂ν) -
        (∫ s, (∫ z, s * steinSol a (∑ j, z j) ∂P') ∂ν) -
        (∫ s, (∫ z, s ^ 2 * steinDeriv a (∑ j, z j) ∂P') ∂ν) := by
      rw [← integral_prod _ hT2_int]
      have hfn : (fun p : ℝ × (Fin m → ℝ) => p.1 * (steinSol a (p.1 + ∑ j, p.2 j) -
            steinSol a (∑ j, p.2 j) - p.1 * steinDeriv a (∑ j, p.2 j))) =
          fun p => (p.1 * steinSol a (p.1 + ∑ j, p.2 j) - p.1 * steinSol a (∑ j, p.2 j)) -
            p.1 ^ 2 * steinDeriv a (∑ j, p.2 j) := by
        ext p; ring
      have hI34_int : Integrable (fun p : ℝ × (Fin m → ℝ) =>
          p.1 * steinSol a (p.1 + ∑ j, p.2 j) - p.1 * steinSol a (∑ j, p.2 j)) (ν.prod P') :=
        (hI3_int.sub hI4_int).congr (ae_of_all _ fun _ => rfl)
      rw [hfn, integral_sub hI34_int hI5_int, integral_sub hI3_int hI4_int,
        integral_prod _ hI3_int, integral_prod _ hI4_int, integral_prod _ hI5_int]
    rw [hdf_eq, hWf_eq, hsub1, hsub2, hzero_f, hconst_df]
    linarith
  -- Bound Term 1 by `10 * γ`.
  have hbound1 : |∫ s, (∫ z, (steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)) ∂P') ∂ν| ≤
      10 * γ := by
    calc |∫ s, (∫ z, (steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)) ∂P') ∂ν|
        ≤ ∫ s, |∫ z, (steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)) ∂P'| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s, (6 * |s| + 4 * γ) ∂ν := by
          refine integral_mono hT1_int.integral_prod_left.abs
            (((hν_int1.abs.const_mul 6).add (integrable_const (4 * γ))).congr
              (ae_of_all _ fun _ => rfl)) fun s => ?_
          calc |∫ z, (steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)) ∂P'|
              ≤ ∫ z, |steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)| ∂P' :=
                abs_integral_le_integral_abs
            _ = ∫ z, |steinDeriv a ((∑ j, z j) + s) - steinDeriv a (∑ j, z j)| ∂P' := by
                simp_rw [add_comm s]
            _ ≤ 6 * |s| + 4 * γ := hdf_shift s
      _ = 6 * (∫ s, |s| ∂ν) + 4 * γ := by
          rw [integral_add (hν_int1.abs.const_mul 6) (integrable_const (4 * γ)),
            integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ 10 * γ := by linarith
  -- Bound Term 2 by `7 * γ`.
  have hbound2 : ((m + 1 : ℕ) : ℝ) *
      |∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
        s * steinDeriv a (∑ j, z j)) ∂P') ∂ν| ≤ 7 * γ :=
    berry_esseen_term2_bound hν_int2 hν_int3 hν2 hν3 hmeas_df hdf_shift hT2_int
  rw [hdecomp]
  calc |(∫ s, (∫ z, (steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)) ∂P') ∂ν) -
        ((m + 1 : ℕ) : ℝ) *
          ∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
            s * steinDeriv a (∑ j, z j)) ∂P') ∂ν|
      ≤ |∫ s, (∫ z, (steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)) ∂P') ∂ν| +
        |((m + 1 : ℕ) : ℝ) *
          ∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
            s * steinDeriv a (∑ j, z j)) ∂P') ∂ν| := abs_sub _ _
    _ = |∫ s, (∫ z, (steinDeriv a (s + ∑ j, z j) - steinDeriv a (∑ j, z j)) ∂P') ∂ν| +
        ((m + 1 : ℕ) : ℝ) *
          |∫ s, (∫ z, s * (steinSol a (s + ∑ j, z j) - steinSol a (∑ j, z j) -
            s * steinDeriv a (∑ j, z j)) ∂P') ∂ν| := by
        rw [abs_mul, abs_of_pos hn_pos]
    _ ≤ 10 * γ + 7 * γ := add_le_add hbound1 hbound2
    _ = 17 * ρ / √((m + 1 : ℕ) : ℝ) := by simp only [γ]; ring

/-- Closed-interval Berry–Esseen bound (`≤ a` instead of `< a`), obtained directly by continuity
of the Gaussian CDF. -/
theorem berry_esseen_iid_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 3 μ) (h₁ : ∫ x, x ∂μ = 0) (h₂ : ∫ x, x ^ 2 ∂μ = 1)
    {n : ℕ} (hn : 0 < n) (a : ℝ) :
    |(Measure.pi (fun _ : Fin n => μ)).real {x | (∑ i, x i) / √(n : ℝ) ≤ a} -
        cdf (gaussianReal 0 1) a| ≤
      17 * (∫ x, |x| ^ 3 ∂μ) / √(n : ℝ) := by
  set P := Measure.pi (fun _ : Fin n => μ)
  have hgauss_Iio : ∀ b : ℝ, (gaussianReal 0 1).real (Iio b) = cdf (gaussianReal 0 1) b :=
    fun b => by
    rw [cdf_eq_real]
    have hno : (gaussianReal 0 1).real {b} = 0 := by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      simp [Measure.real]
    have hsplit : Iic b = Iio b ∪ {b} := Iio_union_right.symm
    rw [hsplit, measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl b))
      (measurableSet_singleton b), hno, add_zero]
  have hcont_cdf : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cdf_gaussianReal x).continuousAt
  have hlim_cdf : Tendsto (fun k : ℕ => cdf (gaussianReal 0 1) (a + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (cdf (gaussianReal 0 1) a)) := by
    have hseq : Tendsto (fun k : ℕ => a + 1 / ((k : ℝ) + 1)) atTop (𝓝 a) := by
      have h := (tendsto_const_nhds (x := a)).add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h
      exact h
    exact (hcont_cdf.tendsto a).comp hseq
  have hlim_prob : Tendsto
      (fun k : ℕ => P.real {x | (∑ i, x i) / √(n : ℝ) < a + 1 / ((k : ℝ) + 1)}) atTop
      (𝓝 (P.real {x | (∑ i, x i) / √(n : ℝ) ≤ a})) := by
    have hanti : Antitone (fun k : ℕ => {x : Fin n →
      ℝ | (∑ i, x i) / √(n : ℝ) < a + 1 / ((k : ℝ) + 1)}) := by
      intro k₁ k₂ hle x hx
      change (∑ i, x i) / √(n : ℝ) < a + 1 / ((k₂ : ℝ) + 1) at hx
      change (∑ i, x i) / √(n : ℝ) < a + 1 / ((k₁ : ℝ) + 1)
      have hdiv : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
      linarith
    have hinter : (⋂ k : ℕ, {x : Fin n → ℝ | (∑ i, x i) / √(n : ℝ) < a + 1 / ((k : ℝ) + 1)}) =
        {x : Fin n → ℝ | (∑ i, x i) / √(n : ℝ) ≤ a} := by
      ext x
      simp only [mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_contra hgt
        push Not at hgt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        have := h k
        linarith
      · intro hle k
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [← hinter]
    have hmeas : ∀ k : ℕ, NullMeasurableSet
        {x : Fin n → ℝ | (∑ i, x i) / √(n : ℝ) < a + 1 / ((k : ℝ) + 1)} P := fun k =>
      (measurableSet_lt (by fun_prop) measurable_const).nullMeasurableSet
    have ht := MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top P _⟩
    exact (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht
  refine le_of_tendsto (hlim_prob.sub hlim_cdf).abs (Eventually.of_forall fun k => ?_)
  have hb := berry_esseen_iid hμ h₁ h₂ hn (a + 1 / ((k : ℝ) + 1))
  rwa [hgauss_Iio] at hb


end CslibFrontier.Foundations.Probability
