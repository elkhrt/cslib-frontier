module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CslibFrontier.Foundations.Analysis.GrothendieckInequality

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pietsch--Grothendieck Dual Matrix Factorization

This module proves the Pietsch--Grothendieck weighted quadratic inequality and dual matrix
factorization for finite real matrices bounded as bilinear forms on the Boolean hypercube, deduced
from the real Grothendieck inequality and geometric Hahn--Banach separation under standard Lean
axioms.

## Main results

* `CslibFrontier.Foundations.Analysis.exists_grothendieck_weights`: existence of probability
  weights `p, q` giving the weighted quadratic bound for a hypercube-bounded real bilinear form.
* `CslibFrontier.Foundations.Analysis.exists_grothendieck_factorization`: factorization
  `A i j = √(p i) * B i j * √(q j)` with probability weights `p, q` and Euclidean operator norm
  `‖B‖ ≤ krivineConstant * M`.
-/

public section

namespace CslibFrontier.Foundations.Analysis

open Finset
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

/-- **Pietsch--Grothendieck weighted quadratic bound**: if a real matrix `A : Matrix ι κ ℝ`
satisfies `|∑ i, ∑ j, A i j * x i * y j| ≤ M` on `{-1, 1}` with `0 < M`, then there exist
probability weights `p : ι → ℝ`, `q : κ → ℝ` such that
`|(∑ i, ∑ j, A i j * x i * y j)| ≤ (K * M) * √(∑ i, p i * x i ^ 2) * √(∑ j, q j * y j ^ 2)`
for all real vectors `x : ι → ℝ`, `y : κ → ℝ`, where `K = krivineConstant`. -/
theorem exists_grothendieck_weights
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) {M : ℝ} (hMpos : 0 < M)
    (hM : ∀ (x : ι → ℝ) (y : κ → ℝ),
      (∀ i, x i = 1 ∨ x i = -1) → (∀ j, y j = 1 ∨ y j = -1) →
      |∑ i, ∑ j, A i j * x i * y j| ≤ M) :
    ∃ (p : ι → ℝ) (q : κ → ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧
      ∀ (x : ι → ℝ) (y : κ → ℝ),
        |∑ i, ∑ j, A i j * x i * y j| ≤
          (krivineConstant * M) *
            Real.sqrt (∑ i, p i * x i ^ 2) * Real.sqrt (∑ j, q j * y j ^ 2) := by
  classical
  by_cases hA0 : A = 0
  · refine ⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, fun _ ↦ (Fintype.card κ : ℝ)⁻¹,
      fun _ ↦ by positivity, ?_, fun _ ↦ by positivity, ?_, fun x y ↦ ?_⟩
    · simp [Finset.sum_const, Fintype.card_ne_zero]
    · simp [Finset.sum_const, Fintype.card_ne_zero]
    · subst hA0
      simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero]
      have hK := krivineConstant_pos
      positivity
  set K := krivineConstant * M
  have hKpos : 0 < K := mul_pos krivineConstant_pos hMpos
  let U : Set ((ι → ℝ) × (κ → ℝ)) :=
    {z | (∀ i, z.1 i < K⁻¹) ∧ (∀ j, z.2 j < K⁻¹)}
  let C : Set ((ι → ℝ) × (κ → ℝ)) :=
    {z | ∃ (d : ℕ) (u : ι → EuclideanSpace ℝ (Fin d)) (v : κ → EuclideanSpace ℝ (Fin d)),
      (∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ = 1) ∧
      (∀ i, ‖u i‖ ^ 2 ≤ z.1 i) ∧ (∀ j, ‖v j‖ ^ 2 ≤ z.2 j)}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {a : ι → ℝ | ∀ i, a i < K⁻¹} := by
      have heq : {a : ι → ℝ | ∀ i, a i < K⁻¹} = ⋂ i : ι, {a : ι → ℝ | a i < K⁻¹} := by
        ext a; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
    have h2 : IsOpen {b : κ → ℝ | ∀ j, b j < K⁻¹} := by
      have heq : {b : κ → ℝ | ∀ j, b j < K⁻¹} = ⋂ j : κ, {b : κ → ℝ | b j < K⁻¹} := by
        ext b; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (continuous_apply j) continuous_const
    exact h1.prod h2
  have hU_conv : Convex ℝ U := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hz₁.1 i
      have h2 := hz₂.1 i
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [zero_mul, zero_add, hb1, one_mul]; exact h2
      · have h1' : a * z₁.1 i < a * K⁻¹ := mul_lt_mul_of_pos_left h1 ha'
        have h2' : b * z₂.1 i ≤ b * K⁻¹ := mul_le_mul_of_nonneg_left (le_of_lt h2) hb
        have hsum : a * K⁻¹ + b * K⁻¹ = K⁻¹ := by rw [← add_mul, hab, one_mul]
        linarith
    · simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hz₁.2 j
      have h2 := hz₂.2 j
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [zero_mul, zero_add, hb1, one_mul]; exact h2
      · have h1' : a * z₁.2 j < a * K⁻¹ := mul_lt_mul_of_pos_left h1 ha'
        have h2' : b * z₂.2 j ≤ b * K⁻¹ := mul_le_mul_of_nonneg_left (le_of_lt h2) hb
        have hsum : a * K⁻¹ + b * K⁻¹ = K⁻¹ := by rw [← add_mul, hab, one_mul]
        linarith
  have hC_conv : Convex ℝ C := by
    rintro z₁ ⟨d₁, u₁, v₁, hs₁, hu₁, hv₁⟩ z₂ ⟨d₂, u₂, v₂, hs₂, hu₂, hv₂⟩ a b ha hb hab
    refine ⟨d₁ + d₂,
      fun i ↦ WithLp.toLp 2 (Fin.append (fun k ↦ Real.sqrt a * (u₁ i).ofLp k)
        (fun k ↦ Real.sqrt b * (u₂ i).ofLp k)),
      fun j ↦ WithLp.toLp 2 (Fin.append (fun k ↦ Real.sqrt a * (v₁ j).ofLp k)
        (fun k ↦ Real.sqrt b * (v₂ j).ofLp k)),
      ?_, ?_, ?_⟩
    · have hinner_app : ∀ i j,
          ⟪WithLp.toLp 2 (Fin.append (fun k ↦ Real.sqrt a * (u₁ i).ofLp k)
              (fun k ↦ Real.sqrt b * (u₂ i).ofLp k)),
            WithLp.toLp 2 (Fin.append (fun k ↦ Real.sqrt a * (v₁ j).ofLp k)
              (fun k ↦ Real.sqrt b * (v₂ j).ofLp k))⟫_ℝ =
            a * ⟪u₁ i, v₁ j⟫_ℝ + b * ⟪u₂ i, v₂ j⟫_ℝ := by
        intro i j
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
          Fin.sum_univ_add, Fin.append_left, Fin.append_right]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have := Real.mul_self_sqrt ha
          calc
            Real.sqrt a * (v₁ j).ofLp k * (Real.sqrt a * (u₁ i).ofLp k)
                = (Real.sqrt a * Real.sqrt a) * ((v₁ j).ofLp k * (u₁ i).ofLp k) := by ring
            _ = a * ((v₁ j).ofLp k * (u₁ i).ofLp k) := by rw [this]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have := Real.mul_self_sqrt hb
          calc
            Real.sqrt b * (v₂ j).ofLp k * (Real.sqrt b * (u₂ i).ofLp k)
                = (Real.sqrt b * Real.sqrt b) * ((v₂ j).ofLp k * (u₂ i).ofLp k) := by ring
            _ = b * ((v₂ j).ofLp k * (u₂ i).ofLp k) := by rw [this]
      simp_rw [hinner_app, mul_add, Finset.sum_add_distrib]
      have h1 : ∑ i, ∑ j, A i j * (a * ⟪u₁ i, v₁ j⟫_ℝ) = a * ∑ i, ∑ j, A i j * ⟪u₁ i, v₁ j⟫_ℝ := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
      have h2 : ∑ i, ∑ j, A i j * (b * ⟪u₂ i, v₂ j⟫_ℝ) = b * ∑ i, ∑ j, A i j * ⟪u₂ i, v₂ j⟫_ℝ := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, hs₁, hs₂]
      linarith
    · intro i
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Prod.smul_fst, Prod.fst_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ k : Fin d₁, (Real.sqrt a * (u₁ i).ofLp k) ^ 2 = a * ‖u₁ i‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt ha]
      have h2 : ∑ k : Fin d₂, (Real.sqrt b * (u₂ i).ofLp k) ^ 2 = b * ‖u₂ i‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt hb]
      rw [h1, h2]
      nlinarith [hu₁ i, hu₂ i]
    · intro j
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Prod.smul_snd, Prod.snd_add,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : ∑ k : Fin d₁, (Real.sqrt a * (v₁ j).ofLp k) ^ 2 = a * ‖v₁ j‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt ha]
      have h2 : ∑ k : Fin d₂, (Real.sqrt b * (v₂ j).ofLp k) ^ 2 = b * ‖v₂ j‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt hb]
      rw [h1, h2]
      nlinarith [hv₁ j, hv₂ j]
  have hdisj : Disjoint U C := by
    rw [Set.disjoint_left]
    rintro z hzU ⟨d, u, v, hs, hu, hv⟩
    have hsr : 0 < Real.sqrt K := Real.sqrt_pos.mpr hKpos
    obtain ⟨ρ, hρpos, hρlt, huρ, hvρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        (∀ i, ‖Real.sqrt K • u i‖ ≤ ρ) ∧ (∀ j, ‖Real.sqrt K • v j‖ ≤ ρ) := by
      let m1 := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖Real.sqrt K • u i‖)
      let m2 := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖Real.sqrt K • v j‖)
      have hm1 : m1 < 1 := by
        rw [Finset.sup'_lt_iff]
        intro i _
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hsr)]
        have hlt : ‖u i‖ ^ 2 < K⁻¹ := lt_of_le_of_lt (hu i) (hzU.1 i)
        have hsq : (Real.sqrt K * ‖u i‖) ^ 2 < 1 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hKpos)]
          have := (mul_lt_mul_iff_right₀ hKpos).mpr hlt
          rwa [mul_inv_cancel₀ (ne_of_gt hKpos)] at this
        nlinarith [norm_nonneg (u i)]
      have hm2 : m2 < 1 := by
        rw [Finset.sup'_lt_iff]
        intro j _
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hsr)]
        have hlt : ‖v j‖ ^ 2 < K⁻¹ := lt_of_le_of_lt (hv j) (hzU.2 j)
        have hsq : (Real.sqrt K * ‖v j‖) ^ 2 < 1 := by
          rw [mul_pow, Real.sq_sqrt (le_of_lt hKpos)]
          have := (mul_lt_mul_iff_right₀ hKpos).mpr hlt
          rwa [mul_inv_cancel₀ (ne_of_gt hKpos)] at this
        nlinarith [norm_nonneg (v j)]
      refine ⟨(max (max m1 m2) 0 + 1) / 2, ?_, ?_, ?_, ?_⟩
      · have : 0 ≤ max (max m1 m2) 0 := le_max_right _ _
        linarith
      · have : max (max m1 m2) 0 < 1 := max_lt (max_lt hm1 hm2) (by norm_num)
        linarith
      · intro i
        have hle : ‖Real.sqrt K • u i‖ ≤ m1 :=
          Finset.le_sup' (f := fun i ↦ ‖Real.sqrt K • u i‖) (Finset.mem_univ i)
        have h1 : m1 ≤ max (max m1 m2) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
        have h2 : max (max m1 m2) 0 < 1 := max_lt (max_lt hm1 hm2) (by norm_num)
        linarith
      · intro j
        have hle : ‖Real.sqrt K • v j‖ ≤ m2 :=
          Finset.le_sup' (f := fun j ↦ ‖Real.sqrt K • v j‖) (Finset.mem_univ j)
        have h1 : m2 ≤ max (max m1 m2) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
        have h2 : max (max m1 m2) 0 < 1 := max_lt (max_lt hm1 hm2) (by norm_num)
        linarith
    have hgr := grothendieck_inequality_real A hM
      (fun i ↦ (ρ⁻¹ * Real.sqrt K) • u i) (fun j ↦ (ρ⁻¹ * Real.sqrt K) • v j)
      (fun i ↦ by
        rw [mul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (inv_mul_le_iff₀ hρpos).mpr (by simpa using huρ i))
      (fun j ↦ by
        rw [mul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (inv_mul_le_iff₀ hρpos).mpr (by simpa using hvρ j))
    have hval : ∑ i, ∑ j, A i j * ⟪(ρ⁻¹ * Real.sqrt K) • u i, (ρ⁻¹ * Real.sqrt K) • v j⟫_ℝ =
        K / ρ ^ 2 := by
      simp only [real_inner_smul_left, inner_smul_right]
      have hpull : ∑ i, ∑ j, A i j * (ρ⁻¹ * Real.sqrt K * (ρ⁻¹ * Real.sqrt K * ⟪u i, v j⟫_ℝ)) =
          (ρ⁻¹ * Real.sqrt K) ^ 2 * ∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpull, hs, mul_one, mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hKpos)]
      ring
    rw [hval, abs_of_pos (by positivity)] at hgr
    have hlt1 : K < K / ρ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have hρsq : ρ ^ 2 < 1 := by nlinarith
      nlinarith
    linarith
  obtain ⟨L, thr, hLU, hLC⟩ := geometric_hahn_banach_open hU_conv hU_open hC_conv hdisj
  let p₀ : ι → ℝ := fun i ↦ L (Pi.single i 1, 0)
  let q₀ : κ → ℝ := fun j ↦ L (0, Pi.single j 1)
  have hL_eq : ∀ z : (ι → ℝ) × (κ → ℝ), L z = (∑ i, p₀ i * z.1 i) + ∑ j, q₀ j * z.2 j := by
    rintro ⟨a, b⟩
    have hdecomp : (a, b) = (∑ i : ι, a i • (Pi.single i 1, (0 : κ → ℝ))) +
        ∑ j : κ, b j • ((0 : ι → ℝ), Pi.single j 1) := by
      apply Prod.ext
      · funext i
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · funext j
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]
  have hp₀_nonneg : ∀ i, 0 ≤ p₀ i := by
    intro i
    by_contra hneg
    push Not at hneg
    let t : ℝ := max 0 ((thr + 1) / (-p₀ i))
    have ht0 : 0 ≤ t := le_max_left _ _
    let z : (ι → ℝ) × (κ → ℝ) := (Pi.single i (-t), 0)
    have hzU : z ∈ U := by
      refine ⟨fun i' ↦ ?_, fun _ ↦ inv_pos.mpr hKpos⟩
      simp only [z, Pi.single_apply]
      split_ifs
      · linarith [inv_pos.mpr hKpos]
      · exact inv_pos.mpr hKpos
    have hlt := hLU z hzU
    rw [hL_eq] at hlt
    simp only [z, Pi.single_apply, Pi.zero_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero, add_zero] at hlt
    have ht_ge : (thr + 1) / (-p₀ i) ≤ t := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at ht_ge
    nlinarith
  have hq₀_nonneg : ∀ j, 0 ≤ q₀ j := by
    intro j
    by_contra hneg
    push Not at hneg
    let t : ℝ := max 0 ((thr + 1) / (-q₀ j))
    have ht0 : 0 ≤ t := le_max_left _ _
    let z : (ι → ℝ) × (κ → ℝ) := (0, Pi.single j (-t))
    have hzU : z ∈ U := by
      refine ⟨fun _ ↦ inv_pos.mpr hKpos, fun j' ↦ ?_⟩
      simp only [z, Pi.single_apply]
      split_ifs
      · linarith [inv_pos.mpr hKpos]
      · exact inv_pos.mpr hKpos
    have hlt := hLU z hzU
    rw [hL_eq] at hlt
    simp only [z, Pi.single_apply, Pi.zero_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_add] at hlt
    have ht_ge : (thr + 1) / (-q₀ j) ≤ t := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at ht_ge
    nlinarith
  set P := ∑ i, p₀ i
  set Q := ∑ j, q₀ j
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ ↦ hp₀_nonneg i
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ ↦ hq₀_nonneg j
  have hthr_ge : (P + Q) / K ≤ thr := by
    by_contra hlt
    push Not at hlt
    by_cases hPQ0 : P + Q = 0
    · have hzeroU : ((0 : ι → ℝ), (0 : κ → ℝ)) ∈ U :=
        ⟨fun _ ↦ inv_pos.mpr hKpos, fun _ ↦ inv_pos.mpr hKpos⟩
      have h0lt : L 0 < thr := hLU (0, 0) hzeroU
      rw [map_zero] at h0lt
      rw [hPQ0, zero_div] at hlt
      linarith
    · have hPQpos : 0 < P + Q := lt_of_le_of_ne (by linarith) (Ne.symm hPQ0)
      let ε := (P + Q - K * thr) / (2 * (P + Q) * K)
      have hε_pos : 0 < ε := by
        have h1 : thr * K < P + Q := (lt_div_iff₀ hKpos).mp hlt
        have h2 : 0 < P + Q - K * thr := by linarith
        positivity
      let z : (ι → ℝ) × (κ → ℝ) := (fun _ ↦ K⁻¹ - ε, fun _ ↦ K⁻¹ - ε)
      have hzU : z ∈ U := ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      have hLz := hLU z hzU
      rw [hL_eq] at hLz
      have hval : (∑ i, p₀ i * (K⁻¹ - ε)) + ∑ j, q₀ j * (K⁻¹ - ε) = (P + Q) * (K⁻¹ - ε) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        ring
      rw [hval] at hLz
      have hcalc : (P + Q) * (K⁻¹ - ε) = ((P + Q) / K + thr) / 2 := by
        dsimp [ε]
        field_simp
        ring
      linarith
  have hA_entry : ∃ i₀ j₀, A i₀ j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hA0 (Matrix.ext h)
  obtain ⟨i₀, j₀, hAij⟩ := hA_entry
  have hC_ineq : ∀ (x : ι → ℝ) (y : κ → ℝ),
      ∑ i, ∑ j, A i j * x i * y j = 1 →
      (P + Q) / K ≤ (∑ i, p₀ i * x i ^ 2) + ∑ j, q₀ j * y j ^ 2 := by
    intro x y hxy
    let u : ι → EuclideanSpace ℝ (Fin 1) := fun i ↦ WithLp.toLp 2 (fun _ ↦ x i)
    let v : κ → EuclideanSpace ℝ (Fin 1) := fun j ↦ WithLp.toLp 2 (fun _ ↦ y j)
    have hzC : (fun i ↦ x i ^ 2, fun j ↦ y j ^ 2) ∈ C := by
      refine ⟨1, u, v, ?_, ?_, ?_⟩
      · simpa [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_assoc,
          mul_comm, mul_left_comm] using hxy
      · intro i; simp [u, EuclideanSpace.real_norm_sq_eq]
      · intro j; simp [v, EuclideanSpace.real_norm_sq_eq]
    have hle := hLC _ hzC
    rw [hL_eq] at hle
    exact le_trans hthr_ge hle
  have hPQ_pos : 0 < P + Q := by
    by_contra hle
    have hPzero : P = 0 := by linarith
    have hQzero : Q = 0 := by linarith
    have hpz : ∀ i, p₀ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hp₀_nonneg k).mp hPzero i (Finset.mem_univ i)
    have hqz : ∀ j, q₀ j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hq₀_nonneg k).mp hQzero j (Finset.mem_univ j)
    have hL0 : ∀ z, L z = 0 := fun z ↦ by simp [hL_eq, hpz, hqz]
    have h0U : ((0 : ι → ℝ), (0 : κ → ℝ)) ∈ U :=
      ⟨fun _ ↦ inv_pos.mpr hKpos, fun _ ↦ inv_pos.mpr hKpos⟩
    have hlt0 : 0 < thr := by simpa [hL0] using hLU (0, 0) h0U
    let x0 : ι → ℝ := Pi.single i₀ (A i₀ j₀)⁻¹
    let y0 : κ → ℝ := Pi.single j₀ 1
    have hxy0 : ∑ i, ∑ j, A i j * x0 i * y0 j = 1 := by
      simp [x0, y0, Pi.single_apply, hAij]
    have hzC : (fun i ↦ x0 i ^ 2, fun j ↦ y0 j ^ 2) ∈ C := by
      refine ⟨1, fun i ↦ WithLp.toLp 2 (fun _ ↦ x0 i), fun j ↦ WithLp.toLp 2 (fun _ ↦ y0 j),
        ?_, fun i ↦ by simp [EuclideanSpace.real_norm_sq_eq],
        fun j ↦ by simp [EuclideanSpace.real_norm_sq_eq]⟩
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_assoc, mul_comm,
        mul_left_comm] using hxy0
    have hge0 : thr ≤ 0 := by simpa [hL0] using hLC _ hzC
    linarith
  have hgm : ∀ (x : ι → ℝ) (y : κ → ℝ),
      ∑ i, ∑ j, A i j * x i * y j = 1 →
      (P + Q) / K ≤ 2 * Real.sqrt (∑ i, p₀ i * x i ^ 2) * Real.sqrt (∑ j, q₀ j * y j ^ 2) := by
    intro x y hxy
    set a := ∑ i, p₀ i * x i ^ 2
    set b := ∑ j, q₀ j * y j ^ 2
    have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp₀_nonneg i) (sq_nonneg _)
    have hb0 : 0 ≤ b := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq₀_nonneg j) (sq_nonneg _)
    have hscale : ∀ t : ℝ, 0 < t → (P + Q) / K ≤ t ^ 2 * a + t⁻¹ ^ 2 * b := by
      intro t ht
      have hxy' : ∑ i, ∑ j, A i j * (t * x i) * (t⁻¹ * y j) = 1 := by
        have h1 : ∀ i j, A i j * (t * x i) * (t⁻¹ * y j) = A i j * x i * y j := by
          intro i j
          have htne : t ≠ 0 := ne_of_gt ht
          field_simp
        simp_rw [h1]
        exact hxy
      have h := hC_ineq (fun i ↦ t * x i) (fun j ↦ t⁻¹ * y j) hxy'
      have ha' : ∑ i, p₀ i * (t * x i) ^ 2 = t ^ 2 * a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hb' : ∑ j, q₀ j * (t⁻¹ * y j) ^ 2 = t⁻¹ ^ 2 * b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hhalf_pos : 0 < (P + Q) / (2 * K) := by positivity
    have hhalf_eq : (P + Q) / K = 2 * ((P + Q) / (2 * K)) := by
      have hKne : K ≠ 0 := ne_of_gt hKpos
      field_simp
    have ha_pos : 0 < a := by
      by_contra ha_le
      have ha_eq : a = 0 := le_antisymm (not_lt.mp ha_le) ha0
      let t : ℝ := max 1 (Real.sqrt (2 * b * K / (P + Q) + 1))
      have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h := hscale t ht
      rw [ha_eq, mul_zero, zero_add] at h
      have htsq : 2 * b * K / (P + Q) + 1 ≤ t ^ 2 := by
        have h1 : Real.sqrt (2 * b * K / (P + Q) + 1) ≤ t := le_max_right _ _
        have h2 : 0 ≤ 2 * b * K / (P + Q) + 1 := by positivity
        nlinarith [Real.sq_sqrt h2, Real.sqrt_nonneg (2 * b * K / (P + Q) + 1)]
      have hinv : t⁻¹ ^ 2 * b ≤ (P + Q) / (2 * K) := by
        rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left htsq (le_of_lt hhalf_pos)
        have hsimp : (P + Q) / (2 * K) * (2 * b * K / (P + Q) + 1) =
            b + (P + Q) / (2 * K) := by
          have hPQne : P + Q ≠ 0 := ne_of_gt hPQ_pos
          have hKne : K ≠ 0 := ne_of_gt hKpos
          field_simp
        linarith
      linarith
    have hb_pos : 0 < b := by
      by_contra hb_le
      have hb_eq : b = 0 := le_antisymm (not_lt.mp hb_le) hb0
      let s : ℝ := max 1 (Real.sqrt (2 * a * K / (P + Q) + 1))
      have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have h := hscale s⁻¹ (inv_pos.mpr hs)
      rw [hb_eq, mul_zero, add_zero] at h
      have hssq : 2 * a * K / (P + Q) + 1 ≤ s ^ 2 := by
        have h1 : Real.sqrt (2 * a * K / (P + Q) + 1) ≤ s := le_max_right _ _
        have h2 : 0 ≤ 2 * a * K / (P + Q) + 1 := by positivity
        nlinarith [Real.sq_sqrt h2, Real.sqrt_nonneg (2 * a * K / (P + Q) + 1)]
      have hinv : s⁻¹ ^ 2 * a ≤ (P + Q) / (2 * K) := by
        rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hssq (le_of_lt hhalf_pos)
        have hsimp : (P + Q) / (2 * K) * (2 * a * K / (P + Q) + 1) =
            a + (P + Q) / (2 * K) := by
          have hPQne : P + Q ≠ 0 := ne_of_gt hPQ_pos
          have hKne : K ≠ 0 := ne_of_gt hKpos
          field_simp
        linarith
      linarith
    let t := Real.sqrt (Real.sqrt b / Real.sqrt a)
    have ht : 0 < t :=
      Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hb_pos) (Real.sqrt_pos.mpr ha_pos))
    have h := hscale t ht
    have htsq : t ^ 2 = Real.sqrt b / Real.sqrt a := Real.sq_sqrt (by positivity)
    have htinv : t⁻¹ ^ 2 = Real.sqrt a / Real.sqrt b := by
      rw [inv_pow, htsq, inv_div]
    rw [htsq, htinv] at h
    have h1 : Real.sqrt b / Real.sqrt a * a = Real.sqrt a * Real.sqrt b := by
      have ha' : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ha_pos)
      have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0
      field_simp
      nlinarith
    have h2 : Real.sqrt a / Real.sqrt b * b = Real.sqrt a * Real.sqrt b := by
      have hb' : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb_pos)
      have hsqb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb0
      field_simp
      nlinarith
    linarith
  have hP_pos : 0 < P := by
    by_contra hPle
    have hPz : P = 0 := le_antisymm (not_lt.mp hPle) hP0
    have hpz : ∀ i, p₀ i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hp₀_nonneg k).mp hPz i (Finset.mem_univ i)
    let x0 : ι → ℝ := Pi.single i₀ (A i₀ j₀)⁻¹
    let y0 : κ → ℝ := Pi.single j₀ 1
    have h := hgm x0 y0 (by simp [x0, y0, Pi.single_apply, hAij])
    simp only [hpz, zero_mul, Finset.sum_const_zero, Real.sqrt_zero, mul_zero, zero_mul] at h
    linarith [div_pos hPQ_pos hKpos]
  have hQ_pos : 0 < Q := by
    by_contra hQle
    have hQz : Q = 0 := le_antisymm (not_lt.mp hQle) hQ0
    have hqz : ∀ j, q₀ j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hq₀_nonneg k).mp hQz j (Finset.mem_univ j)
    let x0 : ι → ℝ := Pi.single i₀ (A i₀ j₀)⁻¹
    let y0 : κ → ℝ := Pi.single j₀ 1
    have h := hgm x0 y0 (by simp [x0, y0, Pi.single_apply, hAij])
    simp only [hqz, zero_mul, Finset.sum_const_zero, Real.sqrt_zero, mul_zero] at h
    linarith [div_pos hPQ_pos hKpos]
  refine ⟨fun i ↦ p₀ i / P, fun j ↦ q₀ j / Q,
    fun i ↦ div_nonneg (hp₀_nonneg i) (le_of_lt hP_pos), ?_,
    fun j ↦ div_nonneg (hq₀_nonneg j) (le_of_lt hQ_pos), ?_,
    fun x y ↦ ?_⟩
  · rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)]
  · rw [← Finset.sum_div, div_self (ne_of_gt hQ_pos)]
  · set S := ∑ i, ∑ j, A i j * x i * y j
    by_cases hS0 : S = 0
    · rw [hS0, abs_zero]
      positivity
    · have habs : 0 < |S| := abs_pos.mpr hS0
      let x' : ι → ℝ := fun i ↦ (S⁻¹) * x i
      have hxy' : ∑ i, ∑ j, A i j * x' i * y j = 1 := by
        have h1 : ∑ i, ∑ j, A i j * (S⁻¹ * x i) * y j = S⁻¹ * S := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, inv_mul_cancel₀ hS0]
      have h := hgm x' y hxy'
      have hpx' : ∑ i, p₀ i * x' i ^ 2 = P * (S⁻¹ ^ 2 * ∑ i, (p₀ i / P) * x i ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hPne : P ≠ 0 := ne_of_gt hP_pos
        dsimp [x']
        field_simp
      have hqy : ∑ j, q₀ j * y j ^ 2 = Q * ∑ j, (q₀ j / Q) * y j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hQne : Q ≠ 0 := ne_of_gt hQ_pos
        field_simp
      rw [hpx', hqy, Real.sqrt_mul (le_of_lt hP_pos), Real.sqrt_mul (sq_nonneg S⁻¹),
        Real.sqrt_sq_eq_abs, abs_inv, Real.sqrt_mul (le_of_lt hQ_pos)] at h
      have hamgm : 2 * Real.sqrt P * Real.sqrt Q ≤ P + Q := by
        have hsq : 0 ≤ (Real.sqrt P - Real.sqrt Q) ^ 2 := sq_nonneg _
        nlinarith [Real.sq_sqrt (le_of_lt hP_pos), Real.sq_sqrt (le_of_lt hQ_pos)]
      have hsqrtPQ_pos : 0 < 2 * Real.sqrt P * Real.sqrt Q := by positivity
      have hstep1 : (2 * Real.sqrt P * Real.sqrt Q) / K ≤
          (2 * Real.sqrt P * Real.sqrt Q) *
            (|S|⁻¹ * Real.sqrt (∑ i, p₀ i / P * x i ^ 2) *
              Real.sqrt (∑ j, q₀ j / Q * y j ^ 2)) := by
        have h1 : (2 * Real.sqrt P * Real.sqrt Q) / K ≤ (P + Q) / K :=
          div_le_div_of_nonneg_right hamgm (le_of_lt hKpos)
        linarith
      have hstep2 : K⁻¹ ≤ |S|⁻¹ * Real.sqrt (∑ i, p₀ i / P * x i ^ 2) *
          Real.sqrt (∑ j, q₀ j / Q * y j ^ 2) := by
        have hrew : (2 * Real.sqrt P * Real.sqrt Q) / K =
            (2 * Real.sqrt P * Real.sqrt Q) * K⁻¹ := by ring
        rw [hrew] at hstep1
        exact le_of_mul_le_mul_left hstep1 hsqrtPQ_pos
      have hmul := mul_le_mul_of_nonneg_left hstep2 (le_of_lt (mul_pos hKpos habs))
      have hlhs : K * |S| * K⁻¹ = |S| := by field_simp
      have hrhs : K * |S| * (|S|⁻¹ * Real.sqrt (∑ i, p₀ i / P * x i ^ 2) *
          Real.sqrt (∑ j, q₀ j / Q * y j ^ 2)) =
          K * Real.sqrt (∑ i, p₀ i / P * x i ^ 2) *
            Real.sqrt (∑ j, q₀ j / Q * y j ^ 2) := by
        have hSne : |S| ≠ 0 := ne_of_gt habs
        field_simp
      linarith

/-- **Pietsch--Grothendieck dual matrix factorization**: if a real matrix `A : Matrix ι κ ℝ`
satisfies `|∑ i, ∑ j, A i j * x i * y j| ≤ M` on `{-1, 1}` with `0 < M`, then there exist
probability weights `p : ι → ℝ`, `q : κ → ℝ` and a real matrix `B : Matrix ι κ ℝ` with Euclidean
operator norm `‖B‖ ≤ krivineConstant * M` such that `A i j = √(p i) * B i j * √(q j)`. -/
theorem exists_grothendieck_factorization
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (A : Matrix ι κ ℝ) {M : ℝ} (hMpos : 0 < M)
    (hM : ∀ (x : ι → ℝ) (y : κ → ℝ),
      (∀ i, x i = 1 ∨ x i = -1) → (∀ j, y j = 1 ∨ y j = -1) →
      |∑ i, ∑ j, A i j * x i * y j| ≤ M) :
    ∃ (p : ι → ℝ) (q : κ → ℝ) (B : Matrix ι κ ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ j, 0 ≤ q j) ∧ (∑ j, q j = 1) ∧
      ‖B‖ ≤ krivineConstant * M ∧
      ∀ i j, A i j = Real.sqrt (p i) * B i j * Real.sqrt (q j) := by
  classical
  have hKpos : 0 < krivineConstant * M := mul_pos krivineConstant_pos hMpos
  obtain ⟨p, q, hp0, hp1, hq0, hq1, hbd⟩ := exists_grothendieck_weights A hMpos hM
  let B : Matrix ι κ ℝ := Matrix.of fun i j ↦
    if p i = 0 ∨ q j = 0 then 0 else A i j / (Real.sqrt (p i) * Real.sqrt (q j))
  have hfac : ∀ i j, A i j = Real.sqrt (p i) * B i j * Real.sqrt (q j) := by
    intro i j
    simp only [B, Matrix.of_apply]
    split_ifs with h0
    · simp only [mul_zero, zero_mul]
      have h := hbd (Pi.single i 1) (Pi.single j 1)
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, sq] at h
      rcases h0 with hpz | hqz
      · simp only [hpz, zero_mul, Real.sqrt_zero, mul_zero] at h
        exact abs_nonpos_iff.mp h
      · simp only [hqz, Real.sqrt_zero, mul_zero] at h
        exact abs_nonpos_iff.mp h
    · push Not at h0
      have hsp : Real.sqrt (p i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hp0 i) (Ne.symm h0.1)))
      have hsq : Real.sqrt (q j) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hq0 j) (Ne.symm h0.2)))
      field_simp
  have hBnorm : ‖B‖ ≤ krivineConstant * M := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hKpos) fun v ↦ ?_
    set w : EuclideanSpace ℝ ι := B.toEuclideanLin v
    change ‖w‖ ≤ krivineConstant * M * ‖v‖
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have hinner_eq : ‖w‖ ^ 2 = ∑ i, ∑ j, w.ofLp i * B i j * v.ofLp j := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hwi : w.ofLp i = ∑ j, B i j * v.ofLp j := by
          simp [w, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        conv_lhs => arg 2; rw [hwi]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      let x : ι → ℝ := fun i ↦ if p i = 0 then 0 else w.ofLp i / Real.sqrt (p i)
      let y : κ → ℝ := fun j ↦ if q j = 0 then 0 else v.ofLp j / Real.sqrt (q j)
      have hsum_eq : ∑ i, ∑ j, w.ofLp i * B i j * v.ofLp j = ∑ i, ∑ j, A i j * x i * y j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [B, Matrix.of_apply, x, y]
        by_cases hpi : p i = 0
        · simp [hpi]
        · by_cases hqj : q j = 0
          · simp [hqj]
          · simp only [hpi, hqj, or_self, ↓reduceIte]
            have hsp : Real.sqrt (p i) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hp0 i) (Ne.symm hpi)))
            have hsq : Real.sqrt (q j) ≠ 0 :=
              ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (hq0 j) (Ne.symm hqj)))
            field_simp
      have hx_sq : ∑ i, p i * x i ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [x]
        split_ifs with hpi
        · simp [hpi, sq_nonneg]
        · rw [div_pow, Real.sq_sqrt (hp0 i), mul_div_cancel₀ _ hpi]
      have hy_sq : ∑ j, q j * y j ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        simp only [y]
        split_ifs with hqj
        · simp [hqj, sq_nonneg]
        · rw [div_pow, Real.sq_sqrt (hq0 j), mul_div_cancel₀ _ hqj]
      have hle : ‖w‖ ^ 2 ≤ krivineConstant * M * ‖w‖ * ‖v‖ := by
        calc
          ‖w‖ ^ 2 = ∑ i, ∑ j, A i j * x i * y j := by rw [hinner_eq, hsum_eq]
          _ ≤ |∑ i, ∑ j, A i j * x i * y j| := le_abs_self _
          _ ≤ krivineConstant * M * Real.sqrt (∑ i, p i * x i ^ 2) *
                Real.sqrt (∑ j, q j * y j ^ 2) := hbd x y
          _ ≤ krivineConstant * M * Real.sqrt (‖w‖ ^ 2) * Real.sqrt (‖v‖ ^ 2) := by
                have hK0 : 0 ≤ krivineConstant * M := le_of_lt hKpos
                have hs1 : Real.sqrt (∑ i, p i * x i ^ 2) ≤ Real.sqrt (‖w‖ ^ 2) :=
                  Real.sqrt_le_sqrt hx_sq
                have hs2 : Real.sqrt (∑ j, q j * y j ^ 2) ≤ Real.sqrt (‖v‖ ^ 2) :=
                  Real.sqrt_le_sqrt hy_sq
                gcongr
          _ = krivineConstant * M * ‖w‖ * ‖v‖ := by
                rw [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (norm_nonneg v)]
      have : ‖w‖ * ‖w‖ ≤ ‖w‖ * (krivineConstant * M * ‖v‖) := by linarith
      exact le_of_mul_le_mul_left this hw_pos
  exact ⟨p, q, B, hp0, hp1, hq0, hq1, hBnorm, hfac⟩

end CslibFrontier.Foundations.Analysis
