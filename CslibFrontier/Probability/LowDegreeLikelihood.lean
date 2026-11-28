module

public import CslibFrontier.Probability.Minimax.LeCam
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Degree Likelihood Ratio, Neyman–Pearson Optimality, and Pseudo-Calibration

This module formalizes finite-domain binary hypothesis testing, Neyman–Pearson optimality of the
likelihood-ratio test, optimality of the normalized low-degree likelihood ratio over orthonormal
function bases, and the pseudo-calibration variance identity connecting truncated pseudo-calibrated
expectations to the low-degree likelihood ratio norm.

## Main definitions

* `CslibFrontier.Probability.likelihoodRatio`, `avgTestError`, `likelihoodRatioTest`: likelihood
  ratio and binary hypothesis testing error on finite probability mass functions.
* `CslibFrontier.Probability.OrthonormalPolyBasis`, `lowDegProj`, `lowDegLRSqNorm`: orthonormal
  function basis under a null distribution `H₀`, orthogonal projection, and squared norm of the
  centered low-degree likelihood ratio.
* `CslibFrontier.Probability.pcalOne`: truncated pseudo-calibrated constant expectation.

## Main results

* `CslibFrontier.Probability.neyman_pearson_optimal`: the likelihood-ratio test minimizes
  average binary hypothesis testing error.
* `CslibFrontier.Probability.avgTestError_ge_tvDist`: total-variation lower bound on testing error.
* `CslibFrontier.Probability.best_degree_D_distinguisher_le` and
  `CslibFrontier.Probability.best_degree_D_distinguisher_attained`: exact optimality of the
  normalized low-degree likelihood ratio among unit-variance, zero-mean distinguishers.
* `CslibFrontier.Probability.pcal_to_ldlr`: `E_{H₀}[pcalOne] = 1` and
  `Var_{H₀}(pcalOne) = lowDegLRSqNorm B H₁`.
* `CslibFrontier.Probability.pcal_vanishes_on_planted_constraints`: planted-support constraints
  vanish identically under pseudo-calibration.
-/

public section

namespace CslibFrontier.Probability

open BigOperators Finset

/-- Likelihood ratio `LR(x) = Pr_{H₁}(x) / Pr_{H₀}(x)` for discrete probability distributions. -/
noncomputable def likelihoodRatio {α : Type*} (H₀ H₁ : PMF α) (x : α) : ℝ :=
  (H₁ x).toReal / (H₀ x).toReal

/-- Average binary hypothesis testing error `(1 / 2)(Pr_{H₀}[f x = true] + Pr_{H₁}[f x = false])`
for a test `f : α → Bool`. -/
noncomputable def avgTestError {α : Type*} [Fintype α] (H₀ H₁ : PMF α) (f : α → Bool) : ℝ :=
  (1 / 2 : ℝ) * ((∑ x : α, if f x then (H₀ x).toReal else 0) +
    (∑ x : α, if !f x then (H₁ x).toReal else 0))

/-- Likelihood-ratio test: output `true` iff `Pr_{H₁}(x) > Pr_{H₀}(x)`. -/
noncomputable def likelihoodRatioTest {α : Type*} (H₀ H₁ : PMF α) (x : α) : Bool :=
  by classical exact decide ((H₀ x).toReal < (H₁ x).toReal)

/-- Neyman–Pearson optimality: the likelihood-ratio test minimizes average hypothesis testing error
over all deterministic tests `f : α → Bool`. -/
theorem neyman_pearson_optimal {α : Type*} [Fintype α] (H₀ H₁ : PMF α) (f : α → Bool) :
    avgTestError H₀ H₁ (likelihoodRatioTest H₀ H₁) ≤ avgTestError H₀ H₁ f := by
  classical
  simp only [avgTestError, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
  dsimp only [likelihoodRatioTest]
  by_cases h : (H₀ x).toReal < (H₁ x).toReal <;> cases hf : f x <;> simp [h] <;> linarith

/-- Connection between `avgTestError` and total variation distance:
the testing error is at least `(1 - tvDist H₀.toMeasure H₁.toMeasure / 2) / 2`. -/
theorem avgTestError_ge_tvDist {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (H₀ H₁ : PMF α) (f : α → Bool) :
    (1 - MeasureTheory.tvDist H₀.toMeasure H₁.toMeasure / 2) / 2 ≤ avgTestError H₀ H₁ f := by
  let A : Set α := {x | f x = false}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  have hnp := Cslib.Probability.neymanPearson_measureReal_compl_add_ge H₀.toMeasure H₁.toMeasure hA
  have h0 : H₀.toMeasure.real Aᶜ = ∑ x : α, if f x then (H₀ x).toReal else 0 := by
    rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun x _ ↦ by
        rw [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases hf : f x <;> simp [A, hf]
  have h1 : H₁.toMeasure.real A = ∑ x : α, if !f x then (H₁ x).toReal else 0 := by
    rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun x _ ↦ by
        rw [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases hf : f x <;> simp [A, hf]
  rw [h0, h1] at hnp
  dsimp only [avgTestError]
  linarith

/-- Expectation of `f : α → ℝ` under a finite distribution `H : PMF α`. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (H : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (H x).toReal * f x

/-- Inner product `⟨f, g⟩_{H₀} = E_{H₀}[f · g]` on functions over a finite probability space. -/
noncomputable def pmfInner {α : Type*} [Fintype α] (H₀ : PMF α) (f g : α → ℝ) : ℝ :=
  pmfExpect H₀ fun x ↦ f x * g x

/-- An orthonormal basis `χ₀, χ₁, …, χ_t` of a low-degree function space under `H₀`,
with `χ₀ ≡ 1`. -/
structure OrthonormalPolyBasis {α : Type*} [Fintype α] (H₀ : PMF α) (t : ℕ) where
  /-- Basis functions `χ₀, …, χ_t`. -/
  basis : Fin (t + 1) → α → ℝ
  /-- `χ₀` is the constant `1` function. -/
  basis_zero : ∀ x, basis 0 x = 1
  /-- Orthonormality under `H₀`. -/
  orthonormal : ∀ i j : Fin (t + 1), pmfInner H₀ (basis i) (basis j) = if i = j then 1 else 0

/-- Orthogonal projection `f^{≤ D}(x) = ∑ i, ⟨f, χ_i⟩_{H₀} χ_i(x)`. -/
noncomputable def lowDegProj {α : Type*} [Fintype α] {H₀ : PMF α} {t : ℕ}
    (B : OrthonormalPolyBasis H₀ t) (f : α → ℝ) (x : α) : ℝ :=
  ∑ i : Fin (t + 1), pmfInner H₀ f (B.basis i) * B.basis i x

/-- Squared `L²(H₀)`-norm of `LR^{≤ D} - 1`, equal to `∑_{i=1}^t (E_{H₁}[χ_i])²`. -/
noncomputable def lowDegLRSqNorm {α : Type*} [Fintype α] {H₀ : PMF α} {t : ℕ}
    (B : OrthonormalPolyBasis H₀ t) (H₁ : PMF α) : ℝ :=
  ∑ i : Fin t, (pmfExpect H₁ (B.basis i.succ)) ^ 2

/-- Change of measure via the likelihood ratio: if `H₁ ≪ H₀` (`H₀ x = 0 → H₁ x = 0`),
then `⟨LR, g⟩_{H₀} = E_{H₁}[g]`. -/
theorem pmfInner_likelihoodRatio_eq {α : Type*} [Fintype α] {H₀ H₁ : PMF α}
    (habs : ∀ x, H₀ x = 0 → H₁ x = 0) (g : α → ℝ) :
    pmfInner H₀ (likelihoodRatio H₀ H₁) g = pmfExpect H₁ g := by
  simp only [pmfInner, pmfExpect, likelihoodRatio]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h0 : H₀ x = 0
  · simp [h0, habs x h0]
  · have hpos : (H₀ x).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨h0, PMF.apply_ne_top H₀ x⟩
    field_simp [hpos]

private theorem pmfExpect_sq_linearComb {α : Type*} [Fintype α] {H₀ : PMF α} {t : ℕ}
    (B : OrthonormalPolyBasis H₀ t) (c : Fin (t + 1) → ℝ) :
    pmfExpect H₀ (fun x ↦ (∑ i, c i * B.basis i x) ^ 2) = ∑ i : Fin (t + 1), c i ^ 2 := by
  have h1 : pmfExpect H₀ (fun x ↦ (∑ i, c i * B.basis i x) ^ 2) =
      ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
        (c i * c j) * pmfInner H₀ (B.basis i) (B.basis j) := by
    calc pmfExpect H₀ (fun x ↦ (∑ i, c i * B.basis i x) ^ 2)
        = ∑ x : α, ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
            (H₀ x).toReal * ((c i * B.basis i x) * (c j * B.basis j x)) := by
          simp only [pmfExpect]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [pow_two, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i : Fin (t + 1), ∑ x : α, ∑ j : Fin (t + 1),
            (H₀ x).toReal * ((c i * B.basis i x) * (c j * B.basis j x)) := Finset.sum_comm
      _ = ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
            ∑ x : α, (H₀ x).toReal * ((c i * B.basis i x) * (c j * B.basis j x)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
            (c i * c j) * pmfInner H₀ (B.basis i) (B.basis j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [pmfInner, pmfExpect, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [B.orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, pow_two]

/-- Upper bound for low-degree distinguishers: for any function `f = ∑ i, c_i χ_i` in the span of
`B` normalized to `E_{H₀}[f] = 0` and `E_{H₀}[f²] = 1`, `E_{H₁}[f] ≤ √(lowDegLRSqNorm B H₁)`. -/
theorem best_degree_D_distinguisher_le {α : Type*} [Fintype α] {H₀ H₁ : PMF α} {t : ℕ}
    (B : OrthonormalPolyBasis H₀ t) (c : Fin (t + 1) → ℝ)
    (hmean : pmfExpect H₀ (fun x ↦ ∑ i, c i * B.basis i x) = 0)
    (hvar : pmfExpect H₀ (fun x ↦ (∑ i, c i * B.basis i x) ^ 2) = 1) :
    pmfExpect H₁ (fun x ↦ ∑ i, c i * B.basis i x) ≤ Real.sqrt (lowDegLRSqNorm B H₁) := by
  have hc0 : c 0 = 0 := by
    have h1 : pmfExpect H₀ (fun x ↦ ∑ i, c i * B.basis i x) = c 0 := by
      have hrew : pmfExpect H₀ (fun x ↦ ∑ i, c i * B.basis i x) =
          ∑ i : Fin (t + 1), c i * pmfInner H₀ (B.basis i) (B.basis 0) := by
        simp only [pmfExpect, pmfInner, B.basis_zero, mul_one, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hrew]
      simp [B.orthonormal]
    linarith
  have hcsq : ∑ i : Fin t, c i.succ ^ 2 = 1 := by
    rw [pmfExpect_sq_linearComb B c, Fin.sum_univ_succ, hc0, zero_pow two_ne_zero, zero_add] at hvar
    exact hvar
  have hexp_eq : pmfExpect H₁ (fun x ↦ ∑ i, c i * B.basis i x) =
      ∑ i : Fin t, c i.succ * pmfExpect H₁ (B.basis i.succ) := by
    simp only [pmfExpect, Finset.mul_sum]
    rw [Finset.sum_comm, Fin.sum_univ_succ, hc0]
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hexp_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun i : Fin t ↦ c i.succ) (g := fun i : Fin t ↦ pmfExpect H₁ (B.basis i.succ))
  rw [hcsq, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Attainment of the low-degree distinguisher bound: assuming `H₁ ≪ H₀` and
`lowDegLRSqNorm B H₁ > 0`, the normalized low-degree likelihood ratio
`g = (LR^{≤ D} - 1) / ‖LR^{≤ D} - 1‖` satisfies `E_{H₀}[g] = 0`, `E_{H₀}[g²] = 1`, and
`E_{H₁}[g] = √(lowDegLRSqNorm B H₁)`. -/
theorem best_degree_D_distinguisher_attained {α : Type*} [Fintype α] {H₀ H₁ : PMF α} {t : ℕ}
    (B : OrthonormalPolyBasis H₀ t)
    (habs : ∀ x, H₀ x = 0 → H₁ x = 0)
    (hpos : 0 < lowDegLRSqNorm B H₁) :
    let g : α → ℝ := fun x ↦
      (lowDegProj B (likelihoodRatio H₀ H₁) x - 1) / Real.sqrt (lowDegLRSqNorm B H₁)
    pmfExpect H₀ g = 0 ∧ pmfExpect H₀ (fun x ↦ g x ^ 2) = 1 ∧
      pmfExpect H₁ g = Real.sqrt (lowDegLRSqNorm B H₁) := by
  intro g
  have hsq_pos : 0 < Real.sqrt (lowDegLRSqNorm B H₁) := Real.sqrt_pos.mpr hpos
  have hH1_sum : ∑ x : α, (H₁ x).toReal = 1 := by
    have hts := H₁.tsum_coe
    rw [tsum_fintype] at hts
    have hto := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top H₁ x), ENNReal.toReal_one] at hto
    exact hto
  have hLR0 : pmfInner H₀ (likelihoodRatio H₀ H₁) (B.basis 0) = 1 := by
    rw [pmfInner_likelihoodRatio_eq habs]
    simp only [pmfExpect, B.basis_zero, mul_one, hH1_sum]
  have hsub1 : ∀ x, lowDegProj B (likelihoodRatio H₀ H₁) x - 1 =
      ∑ i : Fin t, pmfExpect H₁ (B.basis i.succ) * B.basis i.succ x := by
    intro x
    simp only [lowDegProj, Fin.sum_univ_succ, hLR0, B.basis_zero, mul_one, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pmfInner_likelihoodRatio_eq habs]
  let c : Fin (t + 1) → ℝ := Fin.cons 0 fun i : Fin t ↦
    pmfExpect H₁ (B.basis i.succ) / Real.sqrt (lowDegLRSqNorm B H₁)
  have hg_eq : ∀ x, g x = ∑ i : Fin (t + 1), c i * B.basis i x := by
    intro x
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, g, hsub1 x, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨?_, ?_, ?_⟩
  · have hrew : pmfExpect H₀ g = ∑ i : Fin (t + 1), c i * pmfInner H₀ (B.basis i) (B.basis 0) := by
      simp only [pmfExpect, hg_eq, pmfInner, B.basis_zero, mul_one, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hrew]
    simp [B.orthonormal, c]
  · have hrew : pmfExpect H₀ (fun x ↦ g x ^ 2) = ∑ i : Fin (t + 1), c i ^ 2 := by
      simpa only [hg_eq] using pmfExpect_sq_linearComb B c
    rw [hrew, Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, zero_pow two_ne_zero, zero_add, Fin.cons_succ, div_pow,
      ← Finset.sum_div, Real.sq_sqrt hpos.le]
    exact div_self hpos.ne'
  · have hrew : pmfExpect H₁ g = ∑ i : Fin t,
        (pmfExpect H₁ (B.basis i.succ)) ^ 2 / Real.sqrt (lowDegLRSqNorm B H₁) := by
      simp only [pmfExpect, hg_eq, Finset.mul_sum]
      rw [Finset.sum_comm, Fin.sum_univ_succ]
      simp only [c, Fin.cons_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
        Fin.cons_succ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfactor : ∑ x : α, (H₁ x).toReal *
          (pmfExpect H₁ (B.basis i.succ) / Real.sqrt (lowDegLRSqNorm B H₁) * B.basis i.succ x) =
          (pmfExpect H₁ (B.basis i.succ) / Real.sqrt (lowDegLRSqNorm B H₁)) *
            ∑ x : α, (H₁ x).toReal * B.basis i.succ x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hfactor]
      dsimp only [pmfExpect]
      ring
    rw [hrew, ← Finset.sum_div]
    change lowDegLRSqNorm B H₁ / Real.sqrt (lowDegLRSqNorm B H₁) = Real.sqrt (lowDegLRSqNorm B H₁)
    rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hpos.le]

/-- Truncated pseudo-calibrated constant expectation `1 + ∑_{i=1}^t E_{H₁}[χ_i] χ_i(x)`. -/
noncomputable def pcalOne {α : Type*} [Fintype α] {H₀ : PMF α} {t : ℕ}
    (B : OrthonormalPolyBasis H₀ t) (H₁ : PMF α) (x : α) : ℝ :=
  1 + ∑ i : Fin t, pmfExpect H₁ (B.basis i.succ) * B.basis i.succ x

/-- Pseudo-calibration variance identity: `pcalOne B H₁` has mean `1` under `H₀` and
variance `lowDegLRSqNorm B H₁`. -/
theorem pcal_to_ldlr {α : Type*} [Fintype α] {H₀ H₁ : PMF α} {t : ℕ}
    (B : OrthonormalPolyBasis H₀ t) :
    pmfExpect H₀ (pcalOne B H₁) = 1 ∧
      pmfExpect H₀ (fun x ↦ (pcalOne B H₁ x - 1) ^ 2) = lowDegLRSqNorm B H₁ := by
  let c : Fin (t + 1) → ℝ := Fin.cons 0 fun i : Fin t ↦ pmfExpect H₁ (B.basis i.succ)
  have hsub : ∀ x, pcalOne B H₁ x - 1 = ∑ i : Fin (t + 1), c i * B.basis i x := by
    intro x
    rw [Fin.sum_univ_succ]
    simp [pcalOne, c]
  have hH0_sum : ∑ x : α, (H₀ x).toReal = 1 := by
    have hts := H₀.tsum_coe
    rw [tsum_fintype] at hts
    have hto := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top H₀ x), ENNReal.toReal_one] at hto
    exact hto
  refine ⟨?_, ?_⟩
  · have hadd : pmfExpect H₀ (pcalOne B H₁) =
        1 + ∑ i : Fin (t + 1), c i * pmfInner H₀ (B.basis i) (B.basis 0) := by
      have h1 : ∀ x, pcalOne B H₁ x = 1 + ∑ i : Fin (t + 1), c i * B.basis i x := fun x ↦ by
        linarith [hsub x]
      simp only [pmfExpect, h1, mul_add, mul_one, Finset.sum_add_distrib, hH0_sum]
      congr 1
      simp only [pmfInner, pmfExpect, B.basis_zero, mul_one, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hadd]
    simp [B.orthonormal, c]
  · have hrew : pmfExpect H₀ (fun x ↦ (pcalOne B H₁ x - 1) ^ 2) = ∑ i : Fin (t + 1), c i ^ 2 := by
      simpa only [hsub] using pmfExpect_sq_linearComb B c
    rw [hrew, Fin.sum_univ_succ]
    simp [c, lowDegLRSqNorm]

/-- Pseudo-calibration preserves planted-support polynomial constraints: if `p(v)` vanishes on the
support of a joint planted distribution `μ` on `(v, d)`, then every pseudo-calibrated coefficient
`E_{(v, d) ~ μ}[p(v) · χ_i(d)]` vanishes. -/
theorem pcal_vanishes_on_planted_constraints {Ω_v Ω_d : Type*} [Fintype Ω_v] [Fintype Ω_d]
    (μ : PMF (Ω_v × Ω_d)) {t : ℕ} (χ : Fin t → Ω_d → ℝ) (p : Ω_v → ℝ)
    (hzero : ∀ v d, μ (v, d) ≠ 0 → p v = 0) (d : Ω_d) :
    ∑ i : Fin t, (pmfExpect μ fun vd ↦ p vd.1 * χ i vd.2) * χ i d = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  suffices hcoef : pmfExpect μ (fun vd ↦ p vd.1 * χ i vd.2) = 0 by rw [hcoef, zero_mul]
  refine Finset.sum_eq_zero fun vd _ ↦ ?_
  by_cases hμ : μ vd = 0
  · simp [hμ]
  · simp [hzero vd.1 vd.2 hμ]

end CslibFrontier.Probability

end
