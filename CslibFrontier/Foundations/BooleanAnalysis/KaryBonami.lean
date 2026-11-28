module


public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import CslibFrontier.Foundations.BooleanAnalysis.KaryFourier

import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Moments
import CslibFrontier.Foundations.Probability.Multilinear.Bonami
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# `k`-ary Coordinate Ensembles and Bonami Fourth-Moment Hypercontractivity

Defines the shared coordinate-ensemble abstraction `IsKaryEnsemble` (covering both the discrete
`k`-ary Helmert law `karyCoordMeasure k` and the standard Gaussian law `gaussCoordMeasure (k - 1)`),
establishes `L⁴` integrability and Parseval for `k`-ary multilinear polynomials under any product
of coordinate ensembles, and proves the fourth-moment `k`-ary Bonami inequality without assuming
vanishing third moments.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.IsKaryEnsemble`: `C`-hypercontractive orthonormal
  coordinate law.
* `CslibFrontier.Foundations.BooleanAnalysis.uniformFin`, `karyCoordMeasure`, `gaussCoordMeasure`:
  discrete and
  Gaussian coordinate laws.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.karyCoordMeasure_isKaryEnsemble`,
  `CslibFrontier.Foundations.BooleanAnalysis.gaussCoordMeasure_isKaryEnsemble`: both ensembles
  satisfy
  `IsKaryEnsemble (k - 1) (max 9 k)`.
* `CslibFrontier.Foundations.BooleanAnalysis.integral_karyPolyEval`,
  `CslibFrontier.Foundations.BooleanAnalysis.integral_karyPolyEval_sq`: expectation and Parseval.
* `CslibFrontier.Foundations.BooleanAnalysis.integral_karyPolyEval_pow_four_le`: `k`-ary Bonami
  inequality.
* `CslibFrontier.Foundations.BooleanAnalysis.integral_sum_karyDeriv_sq_sq_le`: fourth-moment
  derivative bound.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal NNReal

private theorem memLp_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p P) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hEq : (fun ω => ∑ i ∈ insert a s, f i ω) = fun ω => f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Coordinate ensemble abstraction (`IsKaryEnsemble`) -/

/-- A probability law `μ` on `Fin m → ℝ` is a `C`-hypercontractive orthonormal coordinate ensemble
if its coordinates are in `L⁴`, have mean `0` and orthonormal covariance `E[v_r v_s] = δ_{r, s}`,
and every linear combination satisfies `E[(∑ w_r v_r)⁴] ≤ C (∑ w_r²)²`. -/
structure IsKaryEnsemble (m : ℕ) (C : ℝ) (μ : Measure (Fin m → ℝ)) : Prop where
  isProb : IsProbabilityMeasure μ
  memLp_four : ∀ r : Fin m, MemLp (fun v => v r) 4 μ
  integral_coord : ∀ r : Fin m, ∫ v, v r ∂μ = 0
  integral_coord_mul : ∀ r s : Fin m, ∫ v, v r * v s ∂μ = if r = s then 1 else 0
  integral_lin_pow_four_le : ∀ w : Fin m → ℝ,
    ∫ v, (∑ r : Fin m, w r * v r) ^ 4 ∂μ ≤ C * (∑ r : Fin m, w r ^ 2) ^ 2

theorem IsKaryEnsemble.mono {m : ℕ} {C₁ C₂ : ℝ} {μ : Measure (Fin m → ℝ)}
    (h : IsKaryEnsemble m C₁ μ) (hC : C₁ ≤ C₂) : IsKaryEnsemble m C₂ μ :=
  ⟨h.isProb, h.memLp_four, h.integral_coord, h.integral_coord_mul, fun w =>
    (h.integral_lin_pow_four_le w).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩

theorem IsKaryEnsemble.memLp_lin {m : ℕ} {C : ℝ} {μ : Measure (Fin m → ℝ)}
    (h : IsKaryEnsemble m C μ) (w : Fin m → ℝ) :
    MemLp (fun v : Fin m → ℝ => ∑ r : Fin m, w r * v r) 4 μ := by
  have := h.isProb
  exact memLp_finsetSum Finset.univ fun r _ => (h.memLp_four r).const_mul (w r)

theorem IsKaryEnsemble.integral_lin {m : ℕ} {C : ℝ} {μ : Measure (Fin m → ℝ)}
    (h : IsKaryEnsemble m C μ) (w : Fin m → ℝ) :
    ∫ v, (∑ r : Fin m, w r * v r) ∂μ = 0 := by
  have := h.isProb
  rw [integral_finsetSum _ fun r _ => ((h.memLp_four r).integrable (by norm_num)).const_mul (w r)]
  exact Finset.sum_eq_zero fun r _ => by rw [integral_const_mul, h.integral_coord r, mul_zero]

theorem IsKaryEnsemble.integral_lin_sq {m : ℕ} {C : ℝ} {μ : Measure (Fin m → ℝ)}
    (h : IsKaryEnsemble m C μ) (w : Fin m → ℝ) :
    ∫ v, (∑ r : Fin m, w r * v r) ^ 2 ∂μ = ∑ r : Fin m, w r ^ 2 := by
  have := h.isProb
  have hmul_int : ∀ r s : Fin m, Integrable (fun v : Fin m → ℝ => w r * w s * (v r * v s)) μ :=
    fun r s => (((h.memLp_four r).mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num)).integrable_mul
      ((h.memLp_four s).mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num))).const_mul (w r * w s)
  have hexp : ∀ v : Fin m → ℝ, (∑ r : Fin m, w r * v r) ^ 2 =
      ∑ r : Fin m, ∑ s : Fin m, w r * w s * (v r * v s) := fun v => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hmul_int r s]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun s _ => hmul_int r s]
  have hterm : ∀ s : Fin m, ∫ v, w r * w s * (v r * v s) ∂μ = if r = s then w r ^ 2 else 0 := by
    intro s
    rw [integral_const_mul, h.integral_coord_mul r s]
    split_ifs with hrs
    · subst hrs; ring
    · ring
  simp_rw [hterm]
  simp

/-- Uniform probability measure on `Fin k`. -/
noncomputable def uniformFin (k : ℕ) : Measure (Fin k) :=
  ((k : ℝ≥0∞)⁻¹) • Measure.count

instance instIsProbabilityMeasure_uniformFin (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (uniformFin k) where
  measure_univ := by
    unfold uniformFin
    simp only [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne k) (ENNReal.natCast_ne_top k)

theorem uniformFin_real_singleton {k : ℕ} (a : Fin k) :
    (uniformFin k).real {a} = (k : ℝ)⁻¹ := by
  unfold uniformFin
  simp [Measure.real, ENNReal.toReal_inv]

/-- Discrete `k`-ary coordinate law on `Fin (k - 1) → ℝ` induced by `karyVec k` on
`uniformFin k`. -/
noncomputable def karyCoordMeasure (k : ℕ) : Measure (Fin (k - 1) → ℝ) :=
  (uniformFin k).map (karyVec k)

/-- Standard `m`-dimensional Gaussian coordinate law on `Fin m → ℝ`. -/
@[expose] noncomputable def gaussCoordMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m => gaussianReal 0 1

theorem gaussCoordMeasure_eq_pi (m : ℕ) :
    gaussCoordMeasure m = Measure.pi fun _ : Fin m => gaussianReal 0 1 := rfl

/-- Pushforward of a probability measure along an a.e.-measurable map is a probability measure. -/
theorem isProbabilityMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

instance instIsProbabilityMeasure_karyCoordMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (karyCoordMeasure k) :=
  isProbabilityMeasure_map_of_aemeasurable (measurable_of_countable _).aemeasurable

instance instIsProbabilityMeasure_gaussCoordMeasure (m : ℕ) :
    IsProbabilityMeasure (gaussCoordMeasure m) := by
  unfold gaussCoordMeasure; infer_instance

theorem integral_karyCoordMeasure {k : ℕ} [NeZero k] {F : (Fin (k - 1) → ℝ) → ℝ}
    (hF : Measurable F) :
    ∫ v, F v ∂karyCoordMeasure k = (k : ℝ)⁻¹ * ∑ a : Fin k, F (karyVec k a) := by
  unfold karyCoordMeasure
  rw [integral_map (measurable_of_countable _).aemeasurable hF.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp_rw [uniformFin_real_singleton, smul_eq_mul, ← Finset.mul_sum]

/-- Discrete `k`-ary expectation equals the product-measure integral under `karyCoordMeasure k`. -/
theorem integral_karyCoordMeasure_pi {L k : ℕ} [NeZero k] {F : (Fin L → Fin (k - 1) → ℝ) → ℝ}
    (hF : Measurable F) :
    ∫ z, F z ∂Measure.pi (fun _ : Fin L => karyCoordMeasure k) =
      ((k : ℝ)⁻¹ ^ L) * ∑ x : Fin L → Fin k, F (fun i => karyVec k (x i)) := by
  have hpi : Measure.pi (fun _ : Fin L => karyCoordMeasure k) =
      (Measure.pi (fun _ : Fin L => uniformFin k)).map
        (fun x : Fin L → Fin k => fun i => karyVec k (x i)) := by
    unfold karyCoordMeasure
    exact (Measure.pi_map_pi fun _ => (measurable_of_countable _).aemeasurable).symm
  rw [hpi, integral_map (measurable_of_countable _).aemeasurable hF.aestronglyMeasurable]
  have hfin : ∀ x : Fin L → Fin k,
      (Measure.pi (fun _ : Fin L => uniformFin k)).real {x} = (k : ℝ)⁻¹ ^ L := fun x => by
    rw [Measure.real, show ({x} : Set (Fin L → Fin k)) = Set.univ.pi (fun i => {x i}) by
        ext y; simp [funext_iff],
      Measure.pi_pi]
    have h1 : ∀ i : Fin L, uniformFin k {x i} = (k : ℝ≥0∞)⁻¹ := fun i => by
      simp [uniformFin]
    simp_rw [h1]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [integral_fintype Integrable.of_finite]
  simp_rw [hfin, smul_eq_mul, ← Finset.mul_sum]

/-- The discrete `k`-ary Helmert ensemble satisfies `IsKaryEnsemble (k - 1) (max 9 k)`. -/
theorem karyCoordMeasure_isKaryEnsemble (k : ℕ) [NeZero k] :
    IsKaryEnsemble (k - 1) (max 9 (k : ℝ)) (karyCoordMeasure k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast NeZero.pos k
  have hbase : IsKaryEnsemble (k - 1) (k : ℝ) (karyCoordMeasure k) := by
    refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
    · intro r
      have hbd : ∀ a : Fin k, ‖karyVec k a r‖ ≤ √(k : ℝ) := fun a => by
        rw [Real.norm_eq_abs]
        have hsq : karyVec k a r ^ 2 ≤ (k : ℝ) := by
          have hle : karyVec k a r ^ 2 ≤ ∑ r' : Fin (k - 1), karyVec k a r' ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
          rw [sum_karyVec_sq] at hle; linarith
        exact Real.abs_le_sqrt hsq
      refine MemLp.of_bound (continuous_apply r).aestronglyMeasurable (√(k : ℝ)) ?_
      unfold karyCoordMeasure
      have hset : MeasurableSet {v : Fin (k - 1) → ℝ | ‖v r‖ ≤ √(k : ℝ)} :=
        measurableSet_le (continuous_apply r).norm.measurable measurable_const
      exact (ae_map_iff (measurable_of_countable _).aemeasurable hset).2 (ae_of_all _ hbd)
    · intro r
      rw [integral_karyCoordMeasure (continuous_apply r).measurable,
        sum_karyVec_eq_zero r, mul_zero]
    · intro r s
      have hm : Measurable (fun v : Fin (k - 1) → ℝ => v r * v s) := by fun_prop
      rw [integral_karyCoordMeasure hm, sum_karyVec_mul_karyVec r s]
      split_ifs
      · exact inv_mul_cancel₀ hk_pos.ne'
      · ring
    · intro w
      have hmeas : Measurable (fun v : Fin (k - 1) → ℝ => (∑ r : Fin (k - 1), w r * v r) ^ 4) := by
        fun_prop
      rw [integral_karyCoordMeasure hmeas]
      have hpt : ∀ a : Fin k, (∑ r : Fin (k - 1), w r * karyVec k a r) ^ 2 ≤
          (k : ℝ) * ∑ r : Fin (k - 1), w r ^ 2 := fun a => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (karyVec k a)
        rw [sum_karyVec_sq a] at hcs
        have hsum_nn : 0 ≤ ∑ r : Fin (k - 1), w r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hsq_eq : (k : ℝ)⁻¹ * ∑ a : Fin k, (∑ r : Fin (k - 1), w r * karyVec k a r) ^ 2 =
          ∑ r : Fin (k - 1), w r ^ 2 := by
        have hhexp : ∀ a : Fin k, (∑ r : Fin (k - 1), w r * karyVec k a r) ^ 2 =
            ∑ r : Fin (k - 1), ∑ s : Fin (k - 1), w r * w s * (karyVec k a r * karyVec k a s) :=
          fun a => by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
        simp_rw [hhexp]
        rw [Finset.sum_comm]
        have hswap : ∀ r : Fin (k - 1),
            ∑ a : Fin k, ∑ s : Fin (k - 1), w r * w s * (karyVec k a r * karyVec k a s) =
            ∑ s : Fin (k - 1), ∑ a : Fin k, w r * w s * (karyVec k a r * karyVec k a s) :=
          fun _ => Finset.sum_comm
        simp_rw [hswap]
        have hinner : ∀ r s : Fin (k - 1),
            ∑ a : Fin k, w r * w s * (karyVec k a r * karyVec k a s) =
              if r = s then (k : ℝ) * w r ^ 2 else 0 := fun r s => by
          rw [← Finset.mul_sum, sum_karyVec_mul_karyVec r s]
          split_ifs with hrs
          · subst hrs; ring
          · ring
        simp_rw [hinner]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
          ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
      calc (k : ℝ)⁻¹ * ∑ a : Fin k, (∑ r : Fin (k - 1), w r * karyVec k a r) ^ 4
          = (k : ℝ)⁻¹ * ∑ a : Fin k, ((∑ r : Fin (k - 1), w r * karyVec k a r) ^ 2) *
              ((∑ r : Fin (k - 1), w r * karyVec k a r) ^ 2) := by
            congr 1; refine Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (k : ℝ)⁻¹ * ∑ a : Fin k, ((k : ℝ) * ∑ r : Fin (k - 1), w r ^ 2) *
              ((∑ r : Fin (k - 1), w r * karyVec k a r) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right (hpt a) (sq_nonneg _)) (by positivity)
        _ = ((k : ℝ) * ∑ r : Fin (k - 1), w r ^ 2) *
              ((k : ℝ)⁻¹ * ∑ a : Fin k, (∑ r : Fin (k - 1), w r * karyVec k a r) ^ 2) := by
            rw [← Finset.mul_sum]; ring
        _ = (k : ℝ) * (∑ r : Fin (k - 1), w r ^ 2) ^ 2 := by rw [hsq_eq]; ring
  exact hbase.mono (le_max_right 9 _)

/-- The standard Gaussian coordinate law on `Fin m → ℝ` satisfies `IsKaryEnsemble m 9`. -/
theorem gaussCoordMeasure_isKaryEnsemble (m : ℕ) :
    IsKaryEnsemble m 9 (gaussCoordMeasure m) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro r
    have hmp : MeasurePreserving (fun v : Fin m → ℝ => v r) (gaussCoordMeasure m)
        (gaussianReal 0 1) := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) r
    have hid : MemLp id 4 (gaussianReal 0 1) := by exact_mod_cast memLp_id_gaussianReal 4
    exact hid.comp_measurePreserving hmp
  · intro r
    have hmp : MeasurePreserving (fun v : Fin m → ℝ => v r) (gaussCoordMeasure m)
        (gaussianReal 0 1) := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) r
    have h : ∫ x : ℝ, x ∂(gaussCoordMeasure m).map (fun v : Fin m → ℝ => v r) =
        ∫ v : Fin m → ℝ, v r ∂gaussCoordMeasure m :=
      integral_map (measurable_pi_apply r).aemeasurable continuous_id.aestronglyMeasurable
    rw [hmp.map_eq, integral_id_gaussianReal] at h
    exact h.symm
  · intro r s
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      have hmp : MeasurePreserving (fun v : Fin m → ℝ => v r) (gaussCoordMeasure m)
          (gaussianReal 0 1) := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) r
      have h : ∫ x : ℝ, x ^ 2 ∂(gaussCoordMeasure m).map (fun v : Fin m → ℝ => v r) =
          ∫ v : Fin m → ℝ, v r ^ 2 ∂gaussCoordMeasure m :=
        integral_map (measurable_pi_apply r).aemeasurable (continuous_pow 2).aestronglyMeasurable
      rw [hmp.map_eq, integral_sq_gaussianReal] at h
      simpa [sq] using h.symm
    · simp only [hrs, ↓reduceIte]
      have hmp := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) r
      have hmp2 := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) s
      have hid : MemLp id 2 (gaussianReal 0 1) := by exact_mod_cast memLp_id_gaussianReal 2
      have hint : Integrable (fun v : Fin m → ℝ => v r * v s)
          (Measure.pi fun _ : Fin m => gaussianReal 0 1) :=
        (hid.comp_measurePreserving hmp).integrable_mul (hid.comp_measurePreserving hmp2)
      unfold gaussCoordMeasure
      rw [← integral_integral_update (fun _ : Fin m => gaussianReal 0 1) hint r]
      have hinner : ∀ v : Fin m → ℝ, ∫ z, Function.update v r z r * Function.update v r z s
          ∂gaussianReal 0 1 = 0 := fun v => by
        simp only [Function.update_self, Function.update_of_ne (Ne.symm hrs)]
        rw [integral_mul_const, integral_id_gaussianReal, zero_mul]
      simp_rw [hinner]
      simp
  · intro w
    let c : Finset (Fin m) → ℝ := fun S =>
      if h : S.card = 1 then w (Finset.card_eq_one.1 h).choose else 0
    have hc_eval : ∀ v : Fin m → ℝ, multilinearEval c v = ∑ r : Fin m, w r * v r := fun v => by
      rw [multilinearEval_def]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin m) => S.card = 1)]
      have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => ¬ S.card = 1),
          c S * ∏ i ∈ S, v i = 0 :=
        Finset.sum_eq_zero fun S hS => by simp [c, (Finset.mem_filter.1 hS).2]
      rw [hzero, add_zero]
      refine (Finset.sum_bij (fun r _ => ({r} : Finset (Fin m))) ?_ ?_ ?_ ?_).symm
      · intro r _; simp
      · intro r₁ _ r₂ _ h; exact Finset.singleton_injective h
      · intro S hS
        obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hS).2
        exact ⟨r, Finset.mem_univ _, rfl⟩
      · intro r _
        have h1 : ({r} : Finset (Fin m)).card = 1 := Finset.card_singleton r
        simp [c, h1]
    have hc_deg : ∀ S : Finset (Fin m), 1 < S.card → c S = 0 := fun S hS => by
      have hne : S.card ≠ 1 := by omega
      simp [c, hne]
    have hc_sum : ∑ S : Finset (Fin m), c S ^ 2 = ∑ r : Fin m, w r ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin m) => S.card = 1)]
      have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => ¬ S.card = 1), c S ^ 2 = 0 :=
        Finset.sum_eq_zero fun S hS => by simp [c, (Finset.mem_filter.1 hS).2]
      rw [hzero, add_zero]
      refine (Finset.sum_bij (fun r _ => ({r} : Finset (Fin m))) ?_ ?_ ?_ ?_).symm
      · intro r _; simp
      · intro r₁ _ r₂ _ h; exact Finset.singleton_injective h
      · intro S hS
        obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hS).2
        exact ⟨r, Finset.mem_univ _, rfl⟩
      · intro r _
        have h1 : ({r} : Finset (Fin m)).card = 1 := Finset.card_singleton r
        simp [c, h1]
    have hbon := integral_multilinearEval_pow_four_le (fun _ : Fin m => gaussianReal 0 1)
      (fun _ => hasInvarianceMoments_gaussianReal) (k := 1) hc_deg
    simpa [gaussCoordMeasure, hc_eval, hc_sum] using hbon

/-! ### `L⁴` integrability, Parseval, and `k`-ary Bonami hypercontractivity -/

section ProductEnsemble

variable {L m : ℕ} (μ : Fin L → Measure (Fin m → ℝ))

theorem memLp_karyPolyEval {C : ℝ} (hμ : ∀ i, IsKaryEnsemble m C (μ i))
    (c : (Fin L → Option (Fin m)) → ℝ) :
    MemLp (karyPolyEval c) 4 (Measure.pi μ) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProb
  have hpe : karyPolyEval c = fun z => ∑ α : Fin L → Option (Fin m), c α * ∏ i : Fin L,
      match α i with | none => 1 | some r => z i r := funext (karyPolyEval_eq_sum c)
  rw [hpe]
  refine memLp_finsetSum Finset.univ fun α _ => ?_
  refine MemLp.const_mul ?_ (c α)
  suffices ∀ S : Finset (Fin L),
      MemLp (fun z : Fin L → Fin m → ℝ =>
        ∏ i ∈ S, match α i with | none => (1 : ℝ) | some r => z i r) 4 (Measure.pi μ) from
    this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using memLp_const (1 : ℝ)
  | insert t S ht ih =>
    have hEq : (fun z : Fin L → Fin m → ℝ =>
        ∏ i ∈ insert t S, match α i with | none => (1 : ℝ) | some r => z i r) =
      fun z => (match α t with | none => (1 : ℝ) | some r => z t r) *
        ∏ i ∈ S, match α i with | none => (1 : ℝ) | some r => z i r := by
      funext z; exact Finset.prod_insert ht
    rw [hEq]
    cases hαt : α t with
    | none => simpa using ih
    | some r =>
      have hf_meas : AEStronglyMeasurable (fun z : Fin L → Fin m → ℝ => z t r) (Measure.pi μ) :=
        ((continuous_apply r).comp (continuous_apply t)).aestronglyMeasurable
      have hg_meas : AEStronglyMeasurable
          (fun z : Fin L → Fin m → ℝ =>
            ∏ i ∈ S, match α i with | none => (1 : ℝ) | some r' => z i r') (Measure.pi μ) :=
        ih.aestronglyMeasurable
      have hprod_meas : AEStronglyMeasurable
          (fun z : Fin L → Fin m → ℝ => z t r *
            ∏ i ∈ S, match α i with | none => (1 : ℝ) | some r' => z i r') (Measure.pi μ) :=
        hf_meas.mul hg_meas
      dsimp only
      rw [memLp_iff]
      have h4_ne : (4 : ℝ≥0∞) ≠ 0 := by norm_num
      have h4_top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h4_ne h4_top hprod_meas]
      have hfin_f : ∫⁻ v, ‖v r‖ₑ ^ (4 : ℝ) ∂μ t < ⊤ := by
        have h := memLp_iff.1 ((hμ t).memLp_four r)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h4_ne h4_top
          ((hμ t).memLp_four r).aestronglyMeasurable] at h
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).1 (by simpa using h)
      have hfin_g : ∫⁻ z, ‖∏ i ∈ S, match α i with | none => (1 : ℝ) | some r' => z i r'‖ₑ ^ (4 : ℝ)
          ∂Measure.pi μ < ⊤ := by
        have h := memLp_iff.1 ih
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h4_ne h4_top hg_meas] at h
        exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 4)).1 (by simpa using h)
      have hfactor : ∫⁻ z, ‖z t r * ∏ i ∈ S, match α i with
            | none => (1 : ℝ) | some r' => z i r'‖ₑ ^ (4 : ℝ) ∂Measure.pi μ =
          (∫⁻ v, ‖v r‖ₑ ^ (4 : ℝ) ∂μ t) *
            ∫⁻ z, ‖∏ i ∈ S, match α i with | none => (1 : ℝ) | some r' => z i r'‖ₑ ^ (4 : ℝ)
              ∂Measure.pi μ := by
        have hmp := measurePreserving_update μ t
        have hmeas_int : Measurable fun z : Fin L → Fin m → ℝ =>
            ‖z t r * ∏ i ∈ S, match α i with | none => (1 : ℝ) | some r' => z i r'‖ₑ ^ (4 : ℝ) := by
          have hm1 : Measurable fun z : Fin L → Fin m → ℝ => z t r := by fun_prop
          have hm2 : Measurable fun z : Fin L → Fin m → ℝ =>
              ∏ i ∈ S, match α i with | none => (1 : ℝ) | some r' => z i r' := by
            refine Finset.measurable_prod S fun i _ => ?_
            cases α i with
            | none => exact measurable_const
            | some r' => fun_prop
          exact ((hm1.mul hm2).eNorm).pow_const (4 : ℝ)
        rw [← hmp.lintegral_comp hmeas_int]
        have hprod := lintegral_prod (μ := Measure.pi μ) (ν := μ t) _
          (hmeas_int.comp hmp.measurable).aemeasurable
        dsimp only [Function.comp_apply] at hprod
        rw [hprod]
        have hstep : ∀ z : Fin L → Fin m → ℝ,
            ∫⁻ v, ‖Function.update z t v t r *
              ∏ i ∈ S, match α i with | none => (1 : ℝ) | some r' => Function.update z t v i r'‖ₑ ^
                (4 : ℝ) ∂μ t =
            (∫⁻ v, ‖v r‖ₑ ^ (4 : ℝ) ∂μ t) *
              ‖∏ i ∈ S, match α i with | none => (1 : ℝ) | some r' => z i r'‖ₑ ^ (4 : ℝ) := by
          intro z
          have hprod_ind : ∀ v : Fin m → ℝ, ∏ i ∈ S, (match α i with
                | none => (1 : ℝ) | some r' => Function.update z t v i r') =
              ∏ i ∈ S, (match α i with | none => (1 : ℝ) | some r' => z i r') := fun v =>
            Finset.prod_congr rfl fun i hi => by
              have hne : i ≠ t := fun heq => ht (heq ▸ hi)
              cases α i <;> simp [Function.update_of_ne hne]
          simp_rw [Function.update_self, hprod_ind, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _
            (by norm_num : (0 : ℝ) ≤ 4)]
          rw [lintegral_mul_const _ ((continuous_apply r).measurable.eNorm.pow_const _)]
        simp_rw [hstep]
        rw [lintegral_const_mul _ (by
          refine ((Finset.measurable_prod S fun i _ => ?_).eNorm).pow_const _
          cases α i with
          | none => exact measurable_const
          | some r' => fun_prop)]
      simp only [ENNReal.toReal_ofNat]
      rw [hfactor]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top hfin_f hfin_g).ne

theorem integrable_karyPolyEval_pow {C : ℝ} (hμ : ∀ i, IsKaryEnsemble m C (μ i))
    (c : (Fin L → Option (Fin m)) → ℝ) {j : ℕ} (hj : j ≤ 4) :
    Integrable (fun z => karyPolyEval c z ^ j) (Measure.pi μ) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProb
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have hmem := (memLp_karyPolyEval μ hμ c).mono_exponent (show (j : ℝ≥0∞) ≤ 4 by exact_mod_cast hj)
  refine (hmem.integrable_norm_pow hj0.ne').mono'
    ((continuous_karyPolyEval c).pow j).aestronglyMeasurable
    (ae_of_all _ fun z => by simp [norm_pow])

theorem integrable_abs_karyPolyEval_pow {C : ℝ} (hμ : ∀ i, IsKaryEnsemble m C (μ i))
    (c : (Fin L → Option (Fin m)) → ℝ) {j : ℕ} (hj : j ≤ 4) :
    Integrable (fun z => |karyPolyEval c z| ^ j) (Measure.pi μ) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProb
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  have hmem := (memLp_karyPolyEval μ hμ c).mono_exponent (show (j : ℝ≥0∞) ≤ 4 by exact_mod_cast hj)
  simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow hj0.ne'

/-- Expectation of a `k`-ary multilinear polynomial equals its constant coefficient. -/
theorem integral_karyPolyEval {C : ℝ} (hμ : ∀ i, IsKaryEnsemble m C (μ i))
    (c : (Fin L → Option (Fin m)) → ℝ) :
    ∫ z, karyPolyEval c z ∂Measure.pi μ = c (fun _ => none) := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProb
  suffices ∀ T : Finset (Fin L), ∀ c : (Fin L → Option (Fin m)) → ℝ,
      (∀ α, ¬ karySupp α ⊆ T → c α = 0) →
      ∫ z, karyPolyEval c z ∂Measure.pi μ = c (fun _ => none) from
    this Finset.univ c (fun _ h => absurd (Finset.subset_univ _) h)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro c hc
    have hc' : ∀ α, α ≠ (fun _ => none) → c α = 0 := fun α hne => by
      refine hc α fun hsub => hne (funext fun i => ?_)
      by_contra hi
      exact Finset.notMem_empty i (hsub (by simp [mem_karySupp, Option.isSome_iff_ne_none, hi]))
    simp [karyPolyEval_eq_of_eq_none hc']
  | insert t T ht ih =>
    intro c hc
    have hint1 : Integrable (karyPolyEval c) (Measure.pi μ) := by
      simpa using integrable_karyPolyEval_pow μ hμ c (j := 1) (by norm_num)
    rw [← integral_integral_update μ hint1 t]
    have hinner : ∀ z : Fin L → Fin m → ℝ,
        ∫ v, karyPolyEval c (Function.update z t v) ∂μ t =
          karyPolyEval (karyExpectCoeff c t) z := fun z => by
      simp_rw [karyPolyEval_update c t z]
      have hlin_int : Integrable (fun v : Fin m → ℝ =>
          ∑ r : Fin m, v r * karyPolyEval (karyDerivCoeff c t r) z) (μ t) :=
        integrable_finsetSum _ fun r _ =>
          (((hμ t).memLp_four r).integrable (by norm_num)).mul_const _
      rw [integral_add (integrable_const _) hlin_int, integral_const, probReal_univ, one_smul,
        integral_finsetSum _ fun r _ =>
          (((hμ t).memLp_four r).integrable (by norm_num)).mul_const _]
      have hzero : ∑ r : Fin m, ∫ v, v r * karyPolyEval (karyDerivCoeff c t r) z ∂μ t = 0 :=
        Finset.sum_eq_zero fun r _ => by
          rw [integral_mul_const, (hμ t).integral_coord r, zero_mul]
      rw [hzero, add_zero]
    simp_rw [hinner]
    rw [ih _ (karyExpectCoeff_eq_zero_of_not_subset hc)]
    simp [karyExpectCoeff_eq_ite]

private theorem integral_update_karyPolyEval_sq {C : ℝ} (hμ : ∀ i, IsKaryEnsemble m C (μ i))
    (c : (Fin L → Option (Fin m)) → ℝ) (t : Fin L) (z : Fin L → Fin m → ℝ) :
    ∫ v, karyPolyEval c (Function.update z t v) ^ 2 ∂μ t =
      karyPolyEval (karyExpectCoeff c t) z ^ 2 +
        ∑ r : Fin m, karyPolyEval (karyDerivCoeff c t r) z ^ 2 := by
  have := (hμ t).isProb
  let a := karyPolyEval (karyExpectCoeff c t) z
  let w : Fin m → ℝ := fun r => karyPolyEval (karyDerivCoeff c t r) z
  let s : (Fin m → ℝ) → ℝ := fun v => ∑ r : Fin m, w r * v r
  have hrew : ∀ v : Fin m → ℝ, karyPolyEval c (Function.update z t v) ^ 2 =
      (a ^ 2 + 2 * a * s v) + s v ^ 2 := fun v => by
    rw [karyPolyEval_update c t z v]
    have hcomm : ∑ r : Fin m, v r * w r = s v := Finset.sum_congr rfl fun r _ => mul_comm _ _
    change (a + ∑ r : Fin m, v r * w r) ^ 2 = _
    rw [hcomm]; ring
  have hlin := (hμ t).memLp_lin w
  have hlin1 : Integrable (fun v : Fin m → ℝ => 2 * a * s v) (μ t) :=
    (hlin.integrable (by norm_num)).const_mul (2 * a)
  have hlin2 : Integrable (fun v : Fin m → ℝ => s v ^ 2) (μ t) :=
    (hlin.mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num)).integrable_sq
  have hadd1 : ∫ v, ((a ^ 2 + 2 * a * s v) + s v ^ 2) ∂μ t =
      (∫ v, (a ^ 2 + 2 * a * s v) ∂μ t) + ∫ v, s v ^ 2 ∂μ t :=
    integral_add ((integrable_const _).add hlin1) hlin2
  have hadd2 : ∫ v, (a ^ 2 + 2 * a * s v) ∂μ t =
      (∫ _v, a ^ 2 ∂μ t) + ∫ v, 2 * a * s v ∂μ t :=
    integral_add (integrable_const _) hlin1
  rw [integral_congr_ae (ae_of_all _ hrew), hadd1, hadd2, integral_const, probReal_univ, one_smul,
    integral_const_mul, (hμ t).integral_lin w, mul_zero, add_zero, (hμ t).integral_lin_sq w]

/-- **Parseval / orthonormality** for `k`-ary multilinear polynomials under `IsKaryEnsemble`. -/
theorem integral_karyPolyEval_sq {C : ℝ} (hμ : ∀ i, IsKaryEnsemble m C (μ i))
    (c : (Fin L → Option (Fin m)) → ℝ) :
    ∫ z, karyPolyEval c z ^ 2 ∂Measure.pi μ = ∑ α : Fin L → Option (Fin m), c α ^ 2 := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProb
  suffices ∀ T : Finset (Fin L), ∀ c : (Fin L → Option (Fin m)) → ℝ,
      (∀ α, ¬ karySupp α ⊆ T → c α = 0) →
      ∫ z, karyPolyEval c z ^ 2 ∂Measure.pi μ = ∑ α : Fin L → Option (Fin m), c α ^ 2 from
    this Finset.univ c (fun _ h => absurd (Finset.subset_univ _) h)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro c hc
    have hc' : ∀ α, α ≠ (fun _ => none) → c α = 0 := fun α hne => by
      refine hc α fun hsub => hne (funext fun i => ?_)
      by_contra hi
      exact Finset.notMem_empty i (hsub (by simp [mem_karySupp, Option.isSome_iff_ne_none, hi]))
    rw [Finset.sum_eq_single (fun _ => none)]
    · simp [karyPolyEval_eq_of_eq_none hc']
    · intro α _ hne; simp [hc' α hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | insert t T ht ih =>
    intro c hc
    have hint2 := integrable_karyPolyEval_pow μ hμ c (j := 2) (by norm_num)
    rw [← integral_integral_update μ hint2 t]
    simp_rw [integral_update_karyPolyEval_sq μ hμ c t]
    rw [integral_add (integrable_karyPolyEval_pow μ hμ _ (j := 2) (by norm_num))
      (integrable_finsetSum _ fun r _ => integrable_karyPolyEval_pow μ hμ _ (j := 2) (by norm_num)),
      integral_finsetSum _ fun r _ => integrable_karyPolyEval_pow μ hμ _ (j := 2) (by norm_num),
      ih _ (karyExpectCoeff_eq_zero_of_not_subset hc)]
    have hderiv_ih : ∑ r : Fin m, ∫ z, karyPolyEval (karyDerivCoeff c t r) z ^ 2 ∂Measure.pi μ =
        karyInfluence c t := by
      rw [karyInfluence_eq_sum_deriv]
      exact Finset.sum_congr rfl fun r _ => ih _ (karyDerivCoeff_eq_zero_of_not_subset hc r)
    rw [hderiv_ih]
    have hE_sum : ∑ α : Fin L → Option (Fin m), karyExpectCoeff c t α ^ 2 =
        ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin m) => α t = none), c α ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : Fin L → Option (Fin m) =>
        α t = none)]
      have hz : ∑ α ∈ Finset.univ.filter (fun α : Fin L → Option (Fin m) => ¬ α t = none),
          karyExpectCoeff c t α ^ 2 = 0 :=
        Finset.sum_eq_zero fun α hα => by simp [karyExpectCoeff_eq_ite, (Finset.mem_filter.1 hα).2]
      rw [hz, add_zero]
      exact Finset.sum_congr rfl fun α hα => by
        simp [karyExpectCoeff_eq_ite, (Finset.mem_filter.1 hα).2]
    rw [hE_sum]
    rw [karyInfluence_eq_sum]
    have hcomp : Finset.univ.filter (fun α : Fin L → Option (Fin m) => (α t).isSome) =
        Finset.univ.filter (fun α : Fin L → Option (Fin m) => ¬ α t = none) := by
      ext α; simp [Option.isSome_iff_ne_none]
    rw [hcomp, Finset.sum_filter_add_sum_filter_not]

private theorem add_pow_four_le_no_cube (a s : ℝ) :
    (a + s) ^ 4 ≤ a ^ 4 + 4 * a ^ 3 * s + 8 * a ^ 2 * s ^ 2 + 3 * s ^ 4 := by
  nlinarith [sq_nonneg (a * s - s ^ 2)]

private theorem kary_bonami_step_le {B C a₂ b₂ X Y Z : ℝ} {d : ℕ}
    (hB16 : 16 ≤ B) (hB3C : 3 * C ≤ B) (hC0 : 0 ≤ C)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hX : X ≤ B ^ (d + 1) * a₂ ^ 2) (hYd : Y ≤ B ^ d * b₂ ^ 2) (hCS : Z ^ 2 ≤ X * Y) :
    X + 8 * Z + 3 * C * Y ≤ B ^ (d + 1) * (a₂ + b₂) ^ 2 := by
  have hB0 : 0 ≤ B := by linarith
  have hZ4 : 4 * Z ≤ B ^ (d + 1) * a₂ * b₂ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (4 * Z) ^ 2 = 16 * Z ^ 2 := by ring
      _ ≤ 16 * ((B ^ (d + 1) * a₂ ^ 2) * (B ^ d * b₂ ^ 2)) := by
          gcongr; exact hCS.trans (by gcongr)
      _ ≤ B * ((B ^ (d + 1) * a₂ ^ 2) * (B ^ d * b₂ ^ 2)) := by gcongr
      _ = (B ^ (d + 1) * a₂ * b₂) ^ 2 := by ring
  have h3CY : 3 * C * Y ≤ B ^ (d + 1) * b₂ ^ 2 := by
    calc 3 * C * Y ≤ 3 * C * (B ^ d * b₂ ^ 2) := mul_le_mul_of_nonneg_left hYd (by linarith)
      _ ≤ B * (B ^ d * b₂ ^ 2) := mul_le_mul_of_nonneg_right hB3C (by positivity)
      _ = B ^ (d + 1) * b₂ ^ 2 := by ring
  nlinarith

private theorem integral_sum_sq_sq_le {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] {P : Measure Ω} {m : ℕ} (D : Fin m → Ω → ℝ)
    (hD_cont : ∀ r, Continuous (D r)) (hD4 : ∀ r, Integrable (fun ω => D r ω ^ 4) P) :
    ∫ ω, (∑ r : Fin m, D r ω ^ 2) ^ 2 ∂P ≤
      (∑ r : Fin m, √(∫ ω, D r ω ^ 4 ∂P)) ^ 2 := by
  have hpair : ∀ r s : Fin m, Integrable (fun ω => D r ω ^ 2 * D s ω ^ 2) P := fun r s =>
    (((hD4 r).add (hD4 s)).div_const 2).mono'
      ((((hD_cont r).pow 2).mul ((hD_cont s).pow 2)).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
        nlinarith [sq_nonneg (D r ω ^ 2 - D s ω ^ 2)])
  have hexp : ∀ ω, (∑ r : Fin m, D r ω ^ 2) ^ 2 =
      ∑ r : Fin m, ∑ s : Fin m, D r ω ^ 2 * D s ω ^ 2 := fun ω => by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hpair r s]
  calc ∑ r : Fin m, ∫ ω, (∑ s : Fin m, D r ω ^ 2 * D s ω ^ 2) ∂P
      = ∑ r : Fin m, ∑ s : Fin m, ∫ ω, D r ω ^ 2 * D s ω ^ 2 ∂P :=
        Finset.sum_congr rfl fun r _ => integral_finsetSum _ fun s _ => hpair r s
    _ ≤ ∑ r : Fin m, ∑ s : Fin m, √(∫ ω, D r ω ^ 4 ∂P) * √(∫ ω, D s ω ^ 4 ∂P) := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
        have hcs := sq_integral_mul_le (P := P) (f := fun ω => D r ω ^ 2)
          (g := fun ω => D s ω ^ 2) (by simpa only [← pow_mul] using hD4 r)
          (by simpa only [← pow_mul] using hD4 s) (hpair r s)
        simp only [← pow_mul, Nat.reduceMul] at hcs
        rw [← Real.sqrt_mul (integral_nonneg fun _ => by positivity)]
        exact Real.le_sqrt_of_sq_le hcs
    _ = (∑ r : Fin m, √(∫ ω, D r ω ^ 4 ∂P)) ^ 2 := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm

/-- **`k`-ary Bonami Fourth-Moment Hypercontractivity**: for any `C`-hypercontractive coordinate
ensemble `μ` and any `k`-ary multilinear polynomial `Q` of degree at most `d`,
`E[Q⁴] ≤ (max 16 (3 * C)) ^ d * (E[Q²])²`. -/
theorem integral_karyPolyEval_pow_four_le {C : ℝ} (hC0 : 0 ≤ C)
    (hμ : ∀ i, IsKaryEnsemble m C (μ i)) {d : ℕ} {c : (Fin L → Option (Fin m)) → ℝ}
    (hc : ∀ α, d < karyDeg α → c α = 0) :
    ∫ z, karyPolyEval c z ^ 4 ∂Measure.pi μ ≤
      (max 16 (3 * C)) ^ d * (∑ α : Fin L → Option (Fin m), c α ^ 2) ^ 2 := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProb
  let B := max (16 : ℝ) (3 * C)
  have hB16 : 16 ≤ B := le_max_left _ _
  have hB3C : 3 * C ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := by linarith
  rw [← integral_karyPolyEval_sq μ hμ c]
  suffices ∀ T : Finset (Fin L), ∀ (d : ℕ) (c : (Fin L → Option (Fin m)) → ℝ),
      (∀ α, ¬ karySupp α ⊆ T → c α = 0) → (∀ α, d < karyDeg α → c α = 0) →
      ∫ z, karyPolyEval c z ^ 4 ∂Measure.pi μ ≤
        B ^ d * (∫ z, karyPolyEval c z ^ 2 ∂Measure.pi μ) ^ 2 from
    this Finset.univ d c (fun _ h => absurd (Finset.subset_univ _) h) hc
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro d c hc _
    have hc' : ∀ α, α ≠ (fun _ => none) → c α = 0 := fun α hne => by
      refine hc α fun hsub => hne (funext fun i => ?_)
      by_contra hi
      exact Finset.notMem_empty i (hsub (by simp [mem_karySupp, Option.isSome_iff_ne_none, hi]))
    simp only [karyPolyEval_eq_of_eq_none hc', integral_const, probReal_univ, one_smul]
    have h1 : (1 : ℝ) ≤ B ^ d := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg (c (fun _ => none) ^ 2)]
  | insert t T ht ih =>
    intro d c hc hd
    let P := Measure.pi μ
    let E := karyPolyEval (karyExpectCoeff c t)
    let D : Fin m → (Fin L → Fin m → ℝ) → ℝ := fun r => karyPolyEval (karyDerivCoeff c t r)
    let W : (Fin L → Fin m → ℝ) → ℝ := fun z => ∑ r : Fin m, D r z ^ 2
    have hE4 : Integrable (fun z => E z ^ 4) P := integrable_karyPolyEval_pow μ hμ _ le_rfl
    have hD4 : ∀ r, Integrable (fun z => D r z ^ 4) P :=
      fun r => integrable_karyPolyEval_pow μ hμ _ le_rfl
    have hW2 : Integrable (fun z => W z ^ 2) P := by
      have hpair : ∀ r s : Fin m, Integrable (fun z => D r z ^ 2 * D s z ^ 2) P := fun r s =>
        (((hD4 r).add (hD4 s)).div_const 2).mono'
          ((((continuous_karyPolyEval _).pow 2).mul
            ((continuous_karyPolyEval _).pow 2)).aestronglyMeasurable)
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
            nlinarith [sq_nonneg (D r z ^ 2 - D s z ^ 2)])
      have hexp : (fun z => W z ^ 2) =
          fun z => ∑ r : Fin m, ∑ s : Fin m, D r z ^ 2 * D s z ^ 2 := by
        funext z; simp only [W, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
      rw [hexp]
      exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hpair r s
    have hW_cont : Continuous W := by
      unfold W
      suffices ∀ s : Finset (Fin m), Continuous (fun z => ∑ r ∈ s, D r z ^ 2) from this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert r s hr ihs =>
        have hEq : (fun z => ∑ r' ∈ insert r s, D r' z ^ 2) =
            fun z => D r z ^ 2 + ∑ r' ∈ s, D r' z ^ 2 := by
          funext z; exact Finset.sum_insert hr
        rw [hEq]
        exact ((continuous_karyPolyEval _).pow 2).add ihs
    have hEW : Integrable (fun z => E z ^ 2 * W z) P :=
      ((hE4.add hW2).div_const 2).mono'
        ((((continuous_karyPolyEval _).pow 2).mul hW_cont).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          have hWnn : 0 ≤ W z := Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hWnn), Pi.add_apply]
          nlinarith [sq_nonneg (E z ^ 2 - W z)])
    have hstep_pt : ∀ z : Fin L → Fin m → ℝ,
        ∫ v, karyPolyEval c (Function.update z t v) ^ 4 ∂μ t ≤
          E z ^ 4 + 8 * (E z ^ 2 * W z) + 3 * C * W z ^ 2 := fun z => by
      let w : Fin m → ℝ := fun r => D r z
      let s : (Fin m → ℝ) → ℝ := fun v => ∑ r : Fin m, w r * v r
      have hlin := (hμ t).memLp_lin w
      have hpt : ∀ v, karyPolyEval c (Function.update z t v) ^ 4 ≤
          E z ^ 4 + 4 * E z ^ 3 * s v + 8 * E z ^ 2 * s v ^ 2 + 3 * s v ^ 4 := fun v => by
        have hEq : karyPolyEval c (Function.update z t v) = E z + s v := by
          rw [karyPolyEval_update c t z v]
          congr 1; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [hEq]; exact add_pow_four_le_no_cube (E z) (s v)
      have hint_lhs : Integrable (fun v => karyPolyEval c (Function.update z t v) ^ 4) (μ t) := by
        have hEq : (fun v => karyPolyEval c (Function.update z t v)) = fun v => E z + s v := by
          funext v; rw [karyPolyEval_update c t z v]
          congr 1; exact Finset.sum_congr rfl fun r _ => mul_comm _ _
        rw [show (fun v => karyPolyEval c (Function.update z t v) ^ 4) =
            fun v => (E z + s v) ^ 4 by funext v; rw [congrFun hEq v]]
        have hm : MemLp (fun v => E z + s v) ((4 : ℕ) : ℝ≥0∞) (μ t) :=
          (memLp_const _).add (by exact_mod_cast hlin)
        refine (hm.integrable_norm_pow (by norm_num)).congr (ae_of_all _ fun v => ?_)
        simp only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
      have hs1 : Integrable (fun v => 4 * E z ^ 3 * s v) (μ t) :=
        (hlin.integrable (by norm_num)).const_mul _
      have hs2 : Integrable (fun v => 8 * E z ^ 2 * s v ^ 2) (μ t) :=
        ((hlin.mono_exponent (show (2 : ℝ≥0∞) ≤ 4 by norm_num)).integrable_sq).const_mul _
      have hs4 : Integrable (fun v => 3 * s v ^ 4) (μ t) := by
        have hlin' : MemLp s ((4 : ℕ) : ℝ≥0∞) (μ t) := by exact_mod_cast hlin
        refine ((hlin'.integrable_norm_pow (by norm_num)).const_mul 3).congr
          (ae_of_all _ fun v => ?_)
        simp only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
      calc ∫ v, karyPolyEval c (Function.update z t v) ^ 4 ∂μ t
          ≤ ∫ v, (E z ^ 4 + 4 * E z ^ 3 * s v + 8 * E z ^ 2 * s v ^ 2 + 3 * s v ^ 4) ∂μ t :=
            integral_mono hint_lhs (((integrable_const _).add hs1).add hs2 |>.add hs4) hpt
        _ = E z ^ 4 + 8 * E z ^ 2 * W z + 3 * ∫ v, s v ^ 4 ∂μ t := by
            rw [integral_add
                (f := fun v => E z ^ 4 + 4 * E z ^ 3 * s v + 8 * E z ^ 2 * s v ^ 2)
                (g := fun v => 3 * s v ^ 4) (((integrable_const _).add hs1).add hs2) hs4,
              integral_add (f := fun v => E z ^ 4 + 4 * E z ^ 3 * s v)
                (g := fun v => 8 * E z ^ 2 * s v ^ 2) ((integrable_const _).add hs1) hs2,
              integral_add (f := fun _ => E z ^ 4) (g := fun v => 4 * E z ^ 3 * s v)
                (integrable_const _) hs1,
              integral_const, probReal_univ, one_smul,
              integral_const_mul, (hμ t).integral_lin w, mul_zero, add_zero,
              integral_const_mul, (hμ t).integral_lin_sq w, integral_const_mul]
        _ ≤ E z ^ 4 + 8 * (E z ^ 2 * W z) + 3 * C * W z ^ 2 := by
            have h4le := (hμ t).integral_lin_pow_four_le w
            linarith
    have h4_le : ∫ z, karyPolyEval c z ^ 4 ∂P ≤
        (∫ z, E z ^ 4 ∂P) + 8 * (∫ z, E z ^ 2 * W z ∂P) + 3 * C * (∫ z, W z ^ 2 ∂P) := by
      rw [← integral_integral_update μ (integrable_karyPolyEval_pow μ hμ c le_rfl) t]
      have hdom := (hE4.add (hEW.const_mul 8)).add (hW2.const_mul (3 * C))
      have hint_in : Integrable (fun z => ∫ v, karyPolyEval c (Function.update z t v) ^ 4 ∂μ t) P :=
        integrable_integral_update_measure μ t (μ t)
          (by simpa using integrable_karyPolyEval_pow μ hμ c le_rfl)
      calc ∫ z, ∫ v, karyPolyEval c (Function.update z t v) ^ 4 ∂μ t ∂P
          ≤ ∫ z, (E z ^ 4 + 8 * (E z ^ 2 * W z) + 3 * C * W z ^ 2) ∂P :=
            integral_mono hint_in hdom hstep_pt
        _ = (∫ z, E z ^ 4 ∂P) + 8 * (∫ z, E z ^ 2 * W z ∂P) + 3 * C * (∫ z, W z ^ 2 ∂P) := by
            rw [integral_add (f := fun z => E z ^ 4 + 8 * (E z ^ 2 * W z))
                (g := fun z => 3 * C * W z ^ 2) (hE4.add (hEW.const_mul 8)) (hW2.const_mul (3 * C)),
              integral_add (f := fun z => E z ^ 4) (g := fun z => 8 * (E z ^ 2 * W z))
                hE4 (hEW.const_mul 8), integral_const_mul, integral_const_mul]
    have h2_eq : ∫ z, karyPolyEval c z ^ 2 ∂P = (∫ z, E z ^ 2 ∂P) + ∫ z, W z ∂P := by
      have hint2 := integrable_karyPolyEval_pow μ hμ c (j := 2) (by norm_num)
      rw [← integral_integral_update μ hint2 t]
      simp_rw [integral_update_karyPolyEval_sq μ hμ c t]
      exact integral_add (integrable_karyPolyEval_pow μ hμ _ (j := 2) (by norm_num))
        (integrable_finsetSum _ fun r _ =>
          integrable_karyPolyEval_pow μ hμ _ (j := 2) (by norm_num))
    have hX := ih d _ (karyExpectCoeff_eq_zero_of_not_subset hc)
      (karyExpectCoeff_eq_zero_of_deg_gt hd t)
    rcases d with _ | d
    · have hDz : ∀ r z, D r z = 0 := fun r z => by
        simp [D, karyDerivCoeff_eq_zero_of_deg_zero hd t r, karyPolyEval_eq_sum]
      have hWz : ∀ z, W z = 0 := fun z => Finset.sum_eq_zero fun r _ => by simp [hDz r z]
      have hEWz : (∫ z, E z ^ 2 * W z ∂P) = 0 := by simp [hWz]
      have hW2z : (∫ z, W z ^ 2 ∂P) = 0 := by simp [hWz]
      have hW1z : (∫ z, W z ∂P) = 0 := by simp [hWz]
      rw [h2_eq, hW1z, add_zero]
      rw [hEWz, hW2z] at h4_le
      linarith
    · have hW_int : ∫ z, W z ∂P = ∑ r : Fin m, ∫ z, D r z ^ 2 ∂P :=
        integral_finsetSum _ fun r _ => integrable_karyPolyEval_pow μ hμ _ (j := 2) (by norm_num)
      have hYd : ∫ z, W z ^ 2 ∂P ≤ B ^ d * (∫ z, W z ∂P) ^ 2 := by
        have hsqrt_le : ∀ r : Fin m, √(∫ z, D r z ^ 4 ∂P) ≤
            √(B ^ d) * ∫ z, D r z ^ 2 ∂P := fun r => by
          have hr_ih := ih d _ (karyDerivCoeff_eq_zero_of_not_subset hc r)
            (karyDerivCoeff_eq_zero_of_deg_gt hd t r)
          calc √(∫ z, D r z ^ 4 ∂P)
              ≤ √(B ^ d * (∫ z, D r z ^ 2 ∂P) ^ 2) := Real.sqrt_le_sqrt hr_ih
            _ = √(B ^ d) * √((∫ z, D r z ^ 2 ∂P) ^ 2) := Real.sqrt_mul (by positivity) _
            _ = √(B ^ d) * ∫ z, D r z ^ 2 ∂P := by
                rw [Real.sqrt_sq (integral_nonneg fun _ => sq_nonneg _)]
        calc ∫ z, W z ^ 2 ∂P
            ≤ (∑ r : Fin m, √(∫ z, D r z ^ 4 ∂P)) ^ 2 :=
              integral_sum_sq_sq_le D (fun r => continuous_karyPolyEval _) hD4
          _ ≤ (∑ r : Fin m, √(B ^ d) * ∫ z, D r z ^ 2 ∂P) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
                (Finset.sum_le_sum fun r _ => hsqrt_le r) 2
          _ = (√(B ^ d) * ∑ r : Fin m, ∫ z, D r z ^ 2 ∂P) ^ 2 := by rw [← Finset.mul_sum]
          _ = B ^ d * (∫ z, W z ∂P) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), hW_int]
      have hCS := sq_integral_mul_le (P := P) (f := fun z => E z ^ 2) (g := W)
        (by simpa only [← pow_mul] using hE4) hW2 hEW
      simp only [← pow_mul, Nat.reduceMul] at hCS
      rw [h2_eq]
      exact h4_le.trans (kary_bonami_step_le hB16 hB3C hC0
        (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ =>
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        hX hYd hCS)

/-- Bound on the second moment of `W_t(z) = ∑_r (D_{t, r} Q(z))²` via `k`-ary Bonami. -/
theorem integral_sum_karyDeriv_sq_sq_le {C : ℝ} (hC0 : 0 ≤ C)
    (hμ : ∀ i, IsKaryEnsemble m C (μ i)) {d : ℕ} {c : (Fin L → Option (Fin m)) → ℝ}
    (hc : ∀ α, d < karyDeg α → c α = 0) (t : Fin L) :
    ∫ z, (∑ r : Fin m, karyPolyEval (karyDerivCoeff c t r) z ^ 2) ^ 2 ∂Measure.pi μ ≤
      (max 16 (3 * C)) ^ (d - 1) * karyInfluence c t ^ 2 := by
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => (hμ i).isProb
  let B := max (16 : ℝ) (3 * C)
  have hB0 : 0 ≤ B := by positivity
  rcases d with _ | d
  · have hDz : ∀ r z, karyPolyEval (karyDerivCoeff c t r) z = 0 := fun r z => by
      simp [karyDerivCoeff_eq_zero_of_deg_zero hc t r, karyPolyEval_eq_sum]
    simp [hDz, karyInfluence_nonneg]
  · simp only [Nat.add_sub_cancel]
    let D : Fin m → (Fin L → Fin m → ℝ) → ℝ := fun r => karyPolyEval (karyDerivCoeff c t r)
    have hD4 : ∀ r, Integrable (fun z => D r z ^ 4) (Measure.pi μ) :=
      fun r => integrable_karyPolyEval_pow μ hμ _ le_rfl
    have hsqrt_le : ∀ r : Fin m, √(∫ z, D r z ^ 4 ∂Measure.pi μ) ≤
        √(B ^ d) * ∑ α, karyDerivCoeff c t r α ^ 2 := fun r => by
      have hbon := integral_karyPolyEval_pow_four_le μ hC0 hμ
        (karyDerivCoeff_eq_zero_of_deg_gt hc t r)
      calc √(∫ z, D r z ^ 4 ∂Measure.pi μ)
          ≤ √(B ^ d * (∑ α, karyDerivCoeff c t r α ^ 2) ^ 2) := Real.sqrt_le_sqrt hbon
        _ = √(B ^ d) * √((∑ α, karyDerivCoeff c t r α ^ 2) ^ 2) := Real.sqrt_mul (by positivity) _
        _ = √(B ^ d) * ∑ α, karyDerivCoeff c t r α ^ 2 := by
            rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∫ z, (∑ r : Fin m, D r z ^ 2) ^ 2 ∂Measure.pi μ
        ≤ (∑ r : Fin m, √(∫ z, D r z ^ 4 ∂Measure.pi μ)) ^ 2 :=
          integral_sum_sq_sq_le D (fun r => continuous_karyPolyEval _) hD4
      _ ≤ (∑ r : Fin m, √(B ^ d) * ∑ α, karyDerivCoeff c t r α ^ 2) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
            (Finset.sum_le_sum fun r _ => hsqrt_le r) 2
      _ = (√(B ^ d) * karyInfluence c t) ^ 2 := by
          rw [← Finset.mul_sum, karyInfluence_eq_sum_deriv]
      _ = B ^ d * karyInfluence c t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]

end ProductEnsemble

end CslibFrontier.Foundations.BooleanAnalysis

end
