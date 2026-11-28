/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Anti-Concentration of Hermitian Quadratic Forms on the Complex Unit Sphere

This module constructs the unitarily invariant uniform probability measure `complexSphereMeasure`
on the complex unit sphere `S(ℂ^ι) ⊆ EuclideanSpace ℂ ι` as the radial normalization of a standard
circularly symmetric complex Gaussian vector, and proves an explicit anti-concentration inequality
for Hermitian quadratic forms: for every nonzero Hermitian matrix `σ` on `ℂ^ι` (with `d = |ι|`)
and every `ε > 0`,

`Pr_{v ~ complexSphereMeasure ι} [ |⟨v, σ v⟩| ≤ ε ‖σ‖_2 / d ] ≤ 4 √ε + exp(-d)`.

## Main definitions

* `CslibFrontier.Probability.Concentration.spectralNorm`: operator `ℓ₂ → ℓ₂` spectral norm of a
  complex matrix.
* `CslibFrontier.Probability.Concentration.complexSphereMeasure`: unitarily invariant uniform
  probability measure on the complex unit sphere `S(ℂ^ι)`.

## Main results

* `CslibFrontier.Probability.Concentration.IsHermitian.spectralNorm_eq_sup_abs_eigenvalues`: the
  spectral norm of a Hermitian matrix equals its maximum absolute eigenvalue.
* `CslibFrontier.Probability.Concentration.complexSphereMeasure_unit_sphere`: full support of
  `complexSphereMeasure` on `{v | ‖v‖ = 1}`.
* `CslibFrontier.Probability.Concentration.complexSphereMeasure_map_unitary`: unitary invariance
  of `complexSphereMeasure`.
* `CslibFrontier.Probability.Concentration.hermitian_quadForm_anticonc_explicit`: explicit bound
  `Pr_v [ |⟨v, σ v⟩| ≤ ε ‖σ‖_2 / |ι| ] ≤ 4 √ε + exp(-|ι|)`.
* `CslibFrontier.Probability.Concentration.hermitian_quadForm_anticonc`: existential-constant
  form of the spherical Hermitian quadratic-form anti-concentration bound.
-/

public section

namespace CslibFrontier.Probability.Concentration

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

section SpectralNorm

/-- Spectral (operator $\ell_2 \to \ell_2$) norm of a complex matrix `M : Matrix ι ι ℂ`,
defined as `‖M.toEuclideanLin.toContinuousLinearMap‖`. -/
noncomputable def spectralNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap M.toEuclideanLin‖

theorem spectralNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    spectralNorm (0 : Matrix ι ι ℂ) = 0 := by
  unfold spectralNorm
  simp

theorem spectralNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    0 ≤ spectralNorm M :=
  norm_nonneg _

theorem abs_quadForm_le_spectralNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    ‖inner ℂ v (M.toEuclideanLin v)‖ ≤ spectralNorm M * ‖v‖ ^ 2 := by
  calc ‖inner ℂ v (M.toEuclideanLin v)‖
      ≤ ‖v‖ * ‖M.toEuclideanLin v‖ := norm_inner_le_norm v _
    _ ≤ ‖v‖ * (spectralNorm M * ‖v‖) := by
        gcongr
        exact (LinearMap.toContinuousLinearMap M.toEuclideanLin).le_opNorm v
    _ = spectralNorm M * ‖v‖ ^ 2 := by ring

theorem abs_quadForm_le_spectralNorm_of_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    ‖inner ℂ v (M.toEuclideanLin v)‖ ≤ spectralNorm M := by
  simpa [hv] using abs_quadForm_le_spectralNorm M v

theorem IsHermitian.abs_eigenvalue_le_spectralNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (i : ι) :
    |hM.eigenvalues i| ≤ spectralNorm M := by
  let v := hM.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
  have hmv : M.toEuclideanLin v = (hM.eigenvalues i : ℂ) • v := by
    ext j
    change (M *ᵥ v.ofLp) j = (hM.eigenvalues i : ℂ) * v.ofLp j
    simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hM.mulVec_eigenvectorBasis i) j
  have h1 := abs_quadForm_le_spectralNorm_of_unit M hv
  rw [hmv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv] at h1
  simpa [Complex.norm_real] using h1

theorem IsHermitian.spectralNorm_eq_sup_abs_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    spectralNorm M =
      Finset.univ.sup' Finset.univ_nonempty (fun i => |hM.eigenvalues i|) := by
  set B := Finset.univ.sup' Finset.univ_nonempty (fun i => |hM.eigenvalues i|)
  have hB : 0 ≤ B := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i => |hM.eigenvalues i|) (Finset.mem_univ (Classical.arbitrary ι)))
  refine le_antisymm ?_ ?_
  · unfold spectralNorm
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
    let b := hM.eigenvectorBasis
    have hx : ‖x‖ ^ 2 = ∑ i, ‖inner ℂ (b i) x‖ ^ 2 := by
      have := b.sum_sq_norm_inner_right x
      linarith
    have hMx : M.toEuclideanLin x = ∑ i, ((hM.eigenvalues i : ℂ) * inner ℂ (b i) x) • b i := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have hmv : M.toEuclideanLin (b i) = (hM.eigenvalues i : ℂ) • b i := by
        ext j
        change (M *ᵥ (b i).ofLp) j = (hM.eigenvalues i : ℂ) * (b i).ofLp j
        simpa [Pi.smul_apply, Complex.real_smul] using congrFun (hM.mulVec_eigenvectorBasis i) j
      rw [hmv, smul_smul, mul_comm]
    have hnorm :
        ‖M.toEuclideanLin x‖ ^ 2 = ∑ i, (hM.eigenvalues i) ^ 2 * ‖inner ℂ (b i) x‖ ^ 2 := by
      have hrepr : b.repr (M.toEuclideanLin x) =
          WithLp.toLp 2 (fun i => (hM.eigenvalues i : ℂ) * inner ℂ (b i) x) := by
        rw [hMx, map_sum]
        ext j
        simp only [WithLp.ofLp_sum, Finset.sum_apply, LinearIsometryEquiv.map_smul,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, OrthonormalBasis.repr_self,
          PiLp.single_apply]
        simp
      have hnm := b.repr.norm_map (M.toEuclideanLin x)
      rw [← hnm, hrepr, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hle : ‖M.toEuclideanLin x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
      rw [hnorm, mul_pow, hx, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |hM.eigenvalues i| ≤ B :=
        Finset.le_sup' (fun j => |hM.eigenvalues j|) (Finset.mem_univ i)
      have hisq : (hM.eigenvalues i) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      exact mul_le_mul_of_nonneg_right hisq (sq_nonneg _)
    change ‖M.toEuclideanLin x‖ ≤ B * ‖x‖
    nlinarith [norm_nonneg (M.toEuclideanLin x), mul_nonneg hB (norm_nonneg x)]
  · exact Finset.sup'_le _ _ fun i _ => IsHermitian.abs_eigenvalue_le_spectralNorm hM i

end SpectralNorm

section ComplexSphere

/-- Real-to-complex coordinate isomorphism `(ι × Bool → ℝ) → EuclideanSpace ℂ ι` pairing
`false` with the real part and `true` with the imaginary part. -/
noncomputable def complexOfRealPair {ι : Type*} (x : ι × Bool → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => ⟨x (i, false), x (i, true)⟩

/-- Real linear isometry equivalence `EuclideanSpace ℝ (ι × Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι`
representing complex vectors by their real and imaginary coordinates. -/
noncomputable def realPairEquivComplex (ι : Type*) [Fintype ι] :
    EuclideanSpace ℝ (ι × Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι where
  toFun x := WithLp.toLp 2 fun i => ⟨x.ofLp (i, false), x.ofLp (i, true)⟩
  invFun v := WithLp.toLp 2 fun p => cond p.2 (v.ofLp p.1).im (v.ofLp p.1).re
  map_add' x y := by
    ext i
    apply Complex.ext <;> simp
  map_smul' r x := by
    ext i
    apply Complex.ext <;> simp
  left_inv x := by
    ext ⟨i, b⟩
    cases b <;> rfl
  right_inv v := by
    ext i
    apply Complex.ext <;> rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    have hsq : ‖(⟨x.ofLp (i, false), x.ofLp (i, true)⟩ : ℂ)‖ ^ 2 =
        x.ofLp (i, false) ^ 2 + x.ofLp (i, true) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    change ‖(⟨x.ofLp (i, false), x.ofLp (i, true)⟩ : ℂ)‖ ^ 2 =
      ‖x.ofLp (i, true)‖ ^ 2 + ‖x.ofLp (i, false)‖ ^ 2
    rw [hsq]
    simp only [Real.norm_eq_abs, sq_abs]
    ring

/-- Normalization map `v ↦ v / ‖v‖` on `EuclideanSpace ℂ ι` (sending `0 ↦ 0`). -/
noncomputable def normalizeVec {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- Standard real-coordinate Gaussian measure on `ι × Bool → ℝ`. -/
noncomputable def stdComplexGaussPi (ι : Type*) [Fintype ι] : Measure (ι × Bool → ℝ) :=
  Measure.pi fun _ : ι × Bool => gaussianReal 0 1

/-- Standard circularly symmetric complex Gaussian measure on `EuclideanSpace ℂ ι`. -/
noncomputable def stdComplexGaussian (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℂ ι) :=
  (stdComplexGaussPi ι).map complexOfRealPair

/-- Uniform (unitarily invariant) probability measure on the complex unit sphere `S(ℂ^ι)`,
constructed as the normalization of `stdComplexGaussian ι`. -/
noncomputable def complexSphereMeasure (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℂ ι) :=
  (stdComplexGaussian ι).map normalizeVec

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem continuous_complexOfRealPair : Continuous (complexOfRealPair (ι := ι)) := by
  have h : complexOfRealPair (ι := ι) =
      (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) ∘
        fun x i => (x (i, false) : ℂ) + (x (i, true) : ℂ) * Complex.I := by
    funext x
    ext i
    apply Complex.ext <;> simp [complexOfRealPair]
  rw [h]
  refine Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : ι => ℂ))
    (continuous_pi fun i => ?_)
  exact (Complex.continuous_ofReal.comp (continuous_apply (i, false))).add
    ((Complex.continuous_ofReal.comp (continuous_apply (i, true))).mul continuous_const)

omit [Fintype ι] in
private theorem measurable_complexOfRealPair [Finite ι] :
    Measurable (complexOfRealPair (ι := ι)) :=
  continuous_complexOfRealPair.measurable

private theorem measurable_normalizeVec : Measurable (normalizeVec (ι := ι)) := by
  unfold normalizeVec
  fun_prop

private theorem stdComplexGaussian_eq_map_stdGaussian :
    stdComplexGaussian ι = (stdGaussian (EuclideanSpace ℝ (ι × Bool))).map
      (realPairEquivComplex ι) := by
  unfold stdComplexGaussian stdComplexGaussPi
  rw [← map_pi_eq_stdGaussian, Measure.map_map (realPairEquivComplex ι).continuous.measurable
    (PiLp.continuous_toLp (p := 2) (β := fun _ : ι × Bool => ℝ)).measurable]
  rfl

instance isProbabilityMeasure_stdComplexGaussPi : IsProbabilityMeasure (stdComplexGaussPi ι) := by
  unfold stdComplexGaussPi
  infer_instance

instance isProbabilityMeasure_stdComplexGaussian :
    IsProbabilityMeasure (stdComplexGaussian ι) := by
  unfold stdComplexGaussian
  exact (Measure.isProbabilityMeasure_map_iff measurable_complexOfRealPair.aemeasurable).mpr
    inferInstance

instance isProbabilityMeasure_complexSphereMeasure :
    IsProbabilityMeasure (complexSphereMeasure ι) := by
  unfold complexSphereMeasure
  exact (Measure.isProbabilityMeasure_map_iff measurable_normalizeVec.aemeasurable).mpr
    inferInstance

/-- Every unitary matrix `U ∈ unitaryGroup ι ℂ` induces a real linear isometry equivalence on
`EuclideanSpace ℝ (ι × Bool)` via `realPairEquivComplex`. -/
private noncomputable def unitaryRealIsometry [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    EuclideanSpace ℝ (ι × Bool) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Bool) := by
  have hnorm : ∀ v : EuclideanSpace ℂ ι, ‖U.toEuclideanLin v‖ = ‖v‖ :=
    (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).mp hU
  have hU'U : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
  let eC : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι :=
    { toFun := fun v => U.toEuclideanLin v
      invFun := fun v => Uᴴ.toEuclideanLin v
      map_add' := fun x y => map_add U.toEuclideanLin x y
      map_smul' := fun r x => by
        change U.toEuclideanLin ((r : ℂ) • x) = (r : ℂ) • U.toEuclideanLin x
        exact map_smul U.toEuclideanLin (r : ℂ) x
      left_inv := fun v => by
        change (Uᴴ.toEuclideanLin.comp U.toEuclideanLin) v = v
        have hc : Uᴴ.toEuclideanLin.comp U.toEuclideanLin = (Uᴴ * U).toEuclideanLin := by
          change Matrix.toLpLin 2 2 Uᴴ ∘ₗ Matrix.toLpLin 2 2 U = Matrix.toLpLin 2 2 (Uᴴ * U)
          exact (toLpLin_mul_same 2 Uᴴ U).symm
        rw [hc, hU'U]
        ext i
        change ((1 : Matrix ι ι ℂ) *ᵥ v.ofLp) i = v.ofLp i
        rw [one_mulVec]
      right_inv := fun v => by
        change (U.toEuclideanLin.comp Uᴴ.toEuclideanLin) v = v
        have hc : U.toEuclideanLin.comp Uᴴ.toEuclideanLin = (U * Uᴴ).toEuclideanLin := by
          change Matrix.toLpLin 2 2 U ∘ₗ Matrix.toLpLin 2 2 Uᴴ = Matrix.toLpLin 2 2 (U * Uᴴ)
          exact (toLpLin_mul_same 2 U Uᴴ).symm
        rw [hc, hUU]
        ext i
        change ((1 : Matrix ι ι ℂ) *ᵥ v.ofLp) i = v.ofLp i
        rw [one_mulVec]
      norm_map' := hnorm }
  exact (realPairEquivComplex ι).trans (eC.trans (realPairEquivComplex ι).symm)

/-- The standard complex Gaussian measure is invariant under unitary transformations. -/
theorem stdComplexGaussian_map_unitary [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    (stdComplexGaussian ι).map (fun v => U.toEuclideanLin v) = stdComplexGaussian ι := by
  have hUm : Measurable (fun v : EuclideanSpace ℂ ι => U.toEuclideanLin v) :=
    (LinearMap.toContinuousLinearMap U.toEuclideanLin).continuous.measurable
  rw [stdComplexGaussian_eq_map_stdGaussian,
    Measure.map_map hUm (realPairEquivComplex ι).continuous.measurable]
  have hcomp : (fun v => U.toEuclideanLin v) ∘ ⇑(realPairEquivComplex ι) =
      ⇑(realPairEquivComplex ι) ∘ ⇑(unitaryRealIsometry U hU) := by
    ext x i
    simp [unitaryRealIsometry]
    rfl
  rw [hcomp, ← Measure.map_map (realPairEquivComplex ι).continuous.measurable
    (unitaryRealIsometry U hU).continuous.measurable, stdGaussian_map (unitaryRealIsometry U hU)]

/-- The uniform complex sphere measure is invariant under every unitary matrix `U`. -/
theorem complexSphereMeasure_map_unitary [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    (complexSphereMeasure ι).map (fun v => U.toEuclideanLin v) = complexSphereMeasure ι := by
  have hnorm : ∀ v : EuclideanSpace ℂ ι, ‖U.toEuclideanLin v‖ = ‖v‖ :=
    (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU
  have hUm : Measurable (fun v : EuclideanSpace ℂ ι => U.toEuclideanLin v) :=
    (LinearMap.toContinuousLinearMap U.toEuclideanLin).continuous.measurable
  have hcomm : (fun v => U.toEuclideanLin v) ∘ normalizeVec =
      normalizeVec ∘ (fun v => U.toEuclideanLin v) := by
    ext v
    simp only [Function.comp_apply, normalizeVec, map_smul, hnorm v]
  unfold complexSphereMeasure
  rw [Measure.map_map hUm measurable_normalizeVec, hcomm,
    ← Measure.map_map measurable_normalizeVec hUm, stdComplexGaussian_map_unitary U hU]

/-- On a nonempty complex vector space, `0` has measure zero under `stdComplexGaussian`. -/
theorem stdComplexGaussian_zero_eq_zero [Nonempty ι] :
    stdComplexGaussian ι {0} = 0 := by
  unfold stdComplexGaussian stdComplexGaussPi
  rw [Measure.map_apply measurable_complexOfRealPair (measurableSet_singleton 0)]
  have hpre : complexOfRealPair ⁻¹' ({0} : Set (EuclideanSpace ℂ ι)) = {0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      funext ⟨i, b⟩
      have hi := congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp i) hx
      simp only [complexOfRealPair, WithLp.ofLp_zero, Pi.zero_apply] at hi
      cases b
      · simpa using congrArg Complex.re hi
      · simpa using congrArg Complex.im hi
    · intro hx
      subst hx
      ext i
      apply Complex.ext <;> simp [complexOfRealPair]
  rw [hpre, Measure.pi_singleton]
  have i0 : ι := Classical.arbitrary ι
  have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact withDensity_absolutelyContinuous volume (gaussianPDF 0 1) (by simp)
  exact Finset.prod_eq_zero (Finset.mem_univ (i0, false)) h0

/-- The complex sphere measure gives probability `1` to the unit sphere `{v | ‖v‖ = 1}`. -/
theorem complexSphereMeasure_unit_sphere [Nonempty ι] :
    complexSphereMeasure ι {v : EuclideanSpace ℂ ι | ‖v‖ = 1} = 1 := by
  have hm : MeasurableSet ({v : EuclideanSpace ℂ ι | ‖v‖ = 1}) :=
    isClosed_eq continuous_norm continuous_const |>.measurableSet
  unfold complexSphereMeasure
  rw [Measure.map_apply measurable_normalizeVec hm]
  have hsup : ({0} : Set (EuclideanSpace ℂ ι))ᶜ ⊆
      normalizeVec ⁻¹' {v : EuclideanSpace ℂ ι | ‖v‖ = 1} := by
    intro v hv
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, normalizeVec, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  have hle1 : stdComplexGaussian ι (normalizeVec ⁻¹' {v | ‖v‖ = 1}) ≤ 1 :=
    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have hge1 : 1 ≤ stdComplexGaussian ι (normalizeVec ⁻¹' {v | ‖v‖ = 1}) := by
    have hc : stdComplexGaussian ι ({0} : Set (EuclideanSpace ℂ ι))ᶜ = 1 := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _),
        measure_univ, stdComplexGaussian_zero_eq_zero, tsub_zero]
    rw [← hc]
    exact measure_mono hsup
  exact le_antisymm hle1 hge1

/-! ### 1D Gaussian Anti-Concentration and Chi-Squared Upper Tail -/

/-- One-dimensional Gaussian anti-concentration for a shifted square:
for every `s : ℝ` and `r ≥ 0`, `Pr_{X ~ N(0, 1)}[|X² + s| ≤ r] ≤ (2 / √π) √r`. -/
private theorem gaussianReal_abs_sq_add_le (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real {t : ℝ | |t ^ 2 + s| ≤ r} ≤ 2 / Real.sqrt Real.pi * Real.sqrt r := by
  let a := max 0 (-s - r)
  let b := max 0 (-s + r)
  have ha : 0 ≤ a := le_max_left _ _
  have hb : 0 ≤ b := le_max_left _ _
  have hab : a ≤ b := max_le_max_left 0 (by linarith)
  have hba : b - a ≤ 2 * r := by
    dsimp only [a, b]
    rcases le_total 0 (-s + r) with h1 | h1
    · rw [max_eq_right h1]
      have h2 : -s - r ≤ max 0 (-s - r) := le_max_right _ _
      linarith
    · rw [max_eq_left h1]
      have h2 : 0 ≤ max 0 (-s - r) := le_max_left _ _
      linarith
  have hsub : {t : ℝ | |t ^ 2 + s| ≤ r} ⊆
      Set.Icc (Real.sqrt a) (Real.sqrt b) ∪ Set.Icc (-Real.sqrt b) (-Real.sqrt a) := by
    intro t ht
    rw [Set.mem_ofPred_eq, abs_le] at ht
    have hsq_ge : a ≤ t ^ 2 := max_le (sq_nonneg t) (by linarith)
    have hsq_le : t ^ 2 ≤ b := le_trans (by linarith) (le_max_right _ _)
    have habs_ge : Real.sqrt a ≤ |t| := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_ge
    have habs_le : |t| ≤ Real.sqrt b := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    rcases le_total 0 t with ht0 | ht0
    · left
      rw [abs_of_nonneg ht0] at habs_ge habs_le
      exact ⟨habs_ge, habs_le⟩
    · right
      rw [abs_of_nonpos ht0] at habs_ge habs_le
      exact ⟨by linarith, by linarith⟩
  have hpdf_le : ∀ t : ℝ, gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro t
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp : Real.exp (-(t ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    simpa [neg_div] using mul_le_mul_of_nonneg_left hexp hinv_nn
  have hIcc (u v : ℝ) (huv : u ≤ v) :
      (gaussianReal 0 1).real (Set.Icc u v) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (v - u) := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero]
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ =>
      gaussianPDFReal_nonneg 0 1 x)]
    calc ∫ x in Set.Icc u v, gaussianPDFReal 0 1 x
        ≤ ∫ _ in Set.Icc u v, (Real.sqrt (2 * Real.pi))⁻¹ := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Icc
            fun x _ => hpdf_le x
          exact (integrable_gaussianPDFReal 0 1).integrableOn
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * (v - u) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Real.volume_real_Icc_of_le huv]
  have hmeas_union :
      (gaussianReal 0 1).real {t : ℝ | |t ^ 2 + s| ≤ r} ≤
        (gaussianReal 0 1).real (Set.Icc (Real.sqrt a) (Real.sqrt b)) +
        (gaussianReal 0 1).real (Set.Icc (-Real.sqrt b) (-Real.sqrt a)) :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hsq_le : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have h1 := hIcc (Real.sqrt a) (Real.sqrt b) hsq_le
  have h2 := hIcc (-Real.sqrt b) (-Real.sqrt a) (by linarith)
  have hdiff_sqrt : Real.sqrt b - Real.sqrt a ≤ Real.sqrt (2 * r) := by
    have hba' : Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : Real.sqrt a * Real.sqrt a ≤ Real.sqrt a * Real.sqrt b :=
        mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg a)
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.mul_self_sqrt ha]
    exact hba'.trans (Real.sqrt_le_sqrt hba)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcomb : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt b - Real.sqrt a) +
      (Real.sqrt (2 * Real.pi))⁻¹ * (-Real.sqrt a - -Real.sqrt b) =
      2 * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt b - Real.sqrt a) := by ring
  have hstep : 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * r) =
      2 / Real.sqrt Real.pi * Real.sqrt r := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    field_simp [h2, hpi]
  calc (gaussianReal 0 1).real {t : ℝ | |t ^ 2 + s| ≤ r}
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt b - Real.sqrt a) +
        (Real.sqrt (2 * Real.pi))⁻¹ * (-Real.sqrt a - -Real.sqrt b) := by linarith
    _ = 2 * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt b - Real.sqrt a) := hcomb
    _ ≤ 2 * (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * r) :=
        mul_le_mul_of_nonneg_left hdiff_sqrt (by positivity)
    _ = 2 / Real.sqrt Real.pi * Real.sqrt r := hstep

/-- Exponential moment `∫ exp (t² / 4) dN(0, 1) = √2`. -/
private theorem lintegral_exp_quarter_sq_gaussianReal :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (t ^ 2 / 4)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hfn : ∀ t : ℝ, gaussianPDF 0 1 t * ENNReal.ofReal (Real.exp (t ^ 2 / 4)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) := by
    intro t
    rw [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t)]
    congr 1
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [Pi.mul_apply, hfn]
  have hint : Integrable (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun t => by positivity),
    integral_const_mul, integral_gaussian]
  congr 1
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi' : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [h2, hpi']
  linarith

/-- Product factorization of `lintegral` over a finite product of identical probability measures. -/
private theorem lintegral_pi_prod_const {α : Type*} [Fintype α]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : α → ℝ, ∏ i : α, f (x i) ∂(Measure.pi fun _ : α => ν) =
      (∫⁻ t : ℝ, f t ∂ν) ^ Fintype.card α := by
  have hfin : ∀ n : ℕ,
      ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, f (x i) ∂(Measure.pi fun _ : Fin n => ν) =
        (∫⁻ t : ℝ, f t ∂ν) ^ n := by
    intro n
    induction n with
    | zero =>
      have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => ν) := inferInstance
      simp
    | succ n ih =>
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmeas_rhs : Measurable fun p : ℝ × (Fin n → ℝ) => f p.1 * ∏ i : Fin n, f (p.2 i) :=
        (hf.comp measurable_fst).mul
          (Finset.measurable_prod _ fun i _ =>
            hf.comp ((measurable_pi_apply i).comp measurable_snd))
      have heq : (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f (x i)) =
          fun x => (fun p : ℝ × (Fin n → ℝ) => f p.1 * ∏ i : Fin n, f (p.2 i)) (e x) := by
        funext x
        simp [e, Fin.prod_univ_succ, Fin.tail]
      have hg : AEMeasurable (fun y : Fin n → ℝ => ∏ i : Fin n, f (y i))
          (Measure.pi fun _ : Fin n => ν) :=
        (Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)).aemeasurable
      rw [heq, ← lintegral_map hmeas_rhs e.measurable, hmp.map_eq,
        lintegral_prod_mul hf.aemeasurable hg, ih, pow_succ']
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eM := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card α) => ℝ) e
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card α) => ν) e
  have hmeas_fin : Measurable fun y : Fin (Fintype.card α) → ℝ => ∏ j, f (y j) :=
    Finset.measurable_prod _ fun j _ => hf.comp (measurable_pi_apply j)
  have heq : (fun x : α → ℝ => ∏ i : α, f (x i)) =
      fun x => (fun y : Fin (Fintype.card α) → ℝ => ∏ j, f (y j)) (eM x) := by
    funext x
    refine Fintype.prod_equiv e (fun i => f (x i)) (fun j => f (eM x j)) fun i => ?_
    simp [eM, MeasurableEquiv.piCongrLeft]
  rw [heq, ← lintegral_map hmeas_fin eM.measurable, hmp.map_eq, hfin]

/-- Upper tail bound on `∑_{p : ι × Bool} x_p²` under `stdComplexGaussPi`:
`Pr[∑ x_p² ≥ 10 d] ≤ exp(-d)`. -/
private theorem stdComplexGaussPi_sum_sq_tail :
    (stdComplexGaussPi ι).real {x : ι × Bool → ℝ | (10 * Fintype.card ι : ℝ) ≤ ∑ p, x p ^ 2} ≤
      Real.exp (-(Fintype.card ι : ℝ)) := by
  let d : ℕ := Fintype.card ι
  let S : Set (ι × Bool → ℝ) := {x | (10 * d : ℝ) ≤ ∑ p, x p ^ 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun p _ =>
      (measurable_pi_apply p).pow_const 2)
  let g : (ι × Bool → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp ((∑ p, x p ^ 2) / 4))
  have hmarkov : ENNReal.ofReal (Real.exp (5 / 2 * d)) * stdComplexGaussPi ι S ≤
      ∫⁻ x, g x ∂stdComplexGaussPi ι := by
    calc ENNReal.ofReal (Real.exp (5 / 2 * d)) * stdComplexGaussPi ι S
        = ∫⁻ _ in S, ENNReal.ofReal (Real.exp (5 / 2 * d)) ∂stdComplexGaussPi ι := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S, g x ∂stdComplexGaussPi ι := by
          refine setLIntegral_mono' hS_meas fun x hx => ?_
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          rw [Set.mem_ofPred_eq] at hx
          linarith
      _ ≤ ∫⁻ x, g x ∂stdComplexGaussPi ι := setLIntegral_le_lintegral S g
  have hprod_eval : ∫⁻ x, g x ∂stdComplexGaussPi ι = ENNReal.ofReal ((2 : ℝ) ^ d) := by
    have hg_eq : g = fun x => ∏ p : ι × Bool, ENNReal.ofReal (Real.exp (x p ^ 2 / 4)) := by
      funext x
      dsimp only [g]
      rw [Finset.sum_div, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun p _ => by positivity]
    rw [hg_eq, stdComplexGaussPi]
    dsimp only
    rw [lintegral_pi_prod_const (gaussianReal 0 1)
      (fun t => ENNReal.ofReal (Real.exp (t ^ 2 / 4)))
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp ((measurable_id.pow_const 2).div_const 4)))]
    rw [lintegral_exp_quarter_sq_gaussianReal, Fintype.card_prod, Fintype.card_bool,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), pow_mul', Real.sq_sqrt (by norm_num)]
  rw [hprod_eval] at hmarkov
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  have hexp_pos : 0 < Real.exp (5 / 2 * d) := Real.exp_pos _
  have hbound : (stdComplexGaussPi ι).real S ≤ (2 : ℝ) ^ d / Real.exp (5 / 2 * d) := by
    rw [le_div_iff₀' hexp_pos]
    exact hreal
  refine hbound.trans ?_
  have h2_le : (2 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
    have h1 := Real.add_one_le_exp (3 / 2 : ℝ)
    linarith
  have hpow : (2 : ℝ) ^ d ≤ (Real.exp (3 / 2 : ℝ)) ^ d :=
    pow_le_pow_left₀ (by norm_num) h2_le d
  rw [← Real.exp_nat_mul] at hpow
  rw [div_le_iff₀ hexp_pos, ← Real.exp_add]
  have heq : -(d : ℝ) + 5 / 2 * d = (d : ℝ) * (3 / 2) := by ring
  rw [heq]
  exact hpow

/-- Diagonal Hermitian anti-concentration bound under `stdComplexGaussPi`:
for real eigenvalues `λ : ι → ℝ` with `max_i |λ i| = M > 0` and any `ε > 0`,
`Pr[|∑ i, λ i (x_{i,0}² + x_{i,1}²)| ≤ 10 ε M] ≤ 4 √ε`. -/
private theorem stdComplexGaussPi_quadForm_le
    (lam : ι → ℝ) {M ε : ℝ} (hM_pos : 0 < M) (hε : 0 < ε)
    (hattain : ∃ i₀ : ι, |lam i₀| = M) :
    (stdComplexGaussPi ι).real
        {x : ι × Bool → ℝ |
          |∑ i : ι, lam i * (x (i, false) ^ 2 + x (i, true) ^ 2)| ≤ 10 * ε * M} ≤
      4 * Real.sqrt ε := by
  classical
  obtain ⟨i₀, hi₀⟩ := hattain
  let p₀ : ι × Bool := (i₀, false)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι × Bool => ℝ) (fun p => p = p₀)
  let e1 : ({p : ι × Bool // p = p₀} → ℝ) ≃ᵐ ℝ :=
    { toFun := fun f => f ⟨p₀, rfl⟩
      invFun := fun t _ => t
      left_inv := fun f => by ext ⟨p, hp⟩; subst hp; rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_id }
  let e' : (ι × Bool → ℝ) ≃ᵐ ℝ × ({p : ι × Bool // p ≠ p₀} → ℝ) :=
    e.trans (MeasurableEquiv.prodCongr e1 (MeasurableEquiv.refl _))
  let νrest : Measure ({p : ι × Bool // p ≠ p₀} → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have hmp : MeasurePreserving e' (stdComplexGaussPi ι) ((gaussianReal 0 1).prod νrest) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι × Bool => gaussianReal 0 1)
      (fun p => p = p₀)
    have h2 : MeasurePreserving e1
        (@Measure.pi {p : ι × Bool // p = p₀} _ (Subtype.fintype _) _
          (fun _ => gaussianReal 0 1))
        (gaussianReal 0 1) := by
      have huniq := @measurePreserving_eval {p : ι × Bool // p = p₀} (fun _ => ℝ)
        (Subtype.fintype _) _ (fun _ => gaussianReal 0 1) _ ⟨p₀, rfl⟩
      exact huniq
    convert (h2.prod (MeasurePreserving.id νrest)).comp h1
    · ext x <;> rfl
    · rfl
  let Q : (ι × Bool → ℝ) → ℝ := fun x => ∑ i : ι, lam i * (x (i, false) ^ 2 + x (i, true) ^ 2)
  let A : Set (ι × Bool → ℝ) := {x | |Q x| ≤ 10 * ε * M}
  have hA_meas : MeasurableSet A := by
    have hQ : Measurable Q := Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (((measurable_pi_apply (i, false)).pow_const 2).add
        ((measurable_pi_apply (i, true)).pow_const 2))
    exact measurableSet_le (continuous_abs.measurable.comp hQ) measurable_const
  let B : Set (ℝ × ({p : ι × Bool // p ≠ p₀} → ℝ)) := e'.symm ⁻¹' A
  have hB_meas : MeasurableSet B := hA_meas.preimage e'.symm.measurable
  have hmeas_eq : stdComplexGaussPi ι A = ((gaussianReal 0 1).prod νrest) B := by
    rw [← hmp.map_eq, Measure.map_apply e'.measurable hB_meas]
    congr 1
    ext x
    simp [B]
  -- Slice bound for each fixed `y : {p // p ≠ p₀} → ℝ`.
  have hslice : ∀ y : {p : ι × Bool // p ≠ p₀} → ℝ,
      gaussianReal 0 1 {t : ℝ | (t, y) ∈ B} ≤
        ENNReal.ofReal (4 * Real.sqrt ε) := by
    intro y
    have hlam_ne : lam i₀ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hi₀
      linarith
    -- Compute `Q (e'.symm (t, y)) = lam i₀ * t ^ 2 + Q (e'.symm (0, y))`.
    have hQ_decomp : ∀ t : ℝ, Q (e'.symm (t, y)) = lam i₀ * t ^ 2 + Q (e'.symm (0, y)) := by
      intro t
      have hcoord : ∀ p : ι × Bool,
          e'.symm (t, y) p = if p = p₀ then t else e'.symm (0, y) p := by
        intro p
        change (e.symm (e1.symm t, y)) p = if p = p₀ then t else (e.symm (e1.symm 0, y)) p
        by_cases hp : p = p₀
        · subst hp
          simp [e, e1, MeasurableEquiv.piEquivPiSubtypeProd]
        · simp [hp, e, e1, MeasurableEquiv.piEquivPiSubtypeProd]
      have hcoord0 : e'.symm (0, y) p₀ = 0 := by
        change (e.symm (e1.symm 0, y)) p₀ = 0
        simp [e, e1, MeasurableEquiv.piEquivPiSubtypeProd]
      dsimp only [Q]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hother : ∑ i ∈ Finset.univ.erase i₀,
            lam i * (e'.symm (t, y) (i, false) ^ 2 + e'.symm (t, y) (i, true) ^ 2) =
          ∑ i ∈ Finset.univ.erase i₀,
            lam i * (e'.symm (0, y) (i, false) ^ 2 + e'.symm (0, y) (i, true) ^ 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have h1 : (i, false) ≠ p₀ := by simp [p₀, hne]
        have h2 : (i, true) ≠ p₀ := by simp [p₀]
        simp [hcoord (i, false), hcoord (i, true), h1, h2]
      rw [hother]
      have h1 : e'.symm (t, y) (i₀, false) = t := by simpa [p₀] using hcoord p₀
      have h2 : e'.symm (t, y) (i₀, true) = e'.symm (0, y) (i₀, true) := by
        have hne : (i₀, true) ≠ p₀ := by simp [p₀]
        simp [hcoord (i₀, true), hne]
      have h3 : e'.symm (0, y) (i₀, false) = 0 := hcoord0
      rw [h1, h2, h3]
      ring
    have hset : {t : ℝ | (t, y) ∈ B} =
        {t : ℝ | |t ^ 2 + Q (e'.symm (0, y)) / lam i₀| ≤ 10 * ε} := by
      ext t
      simp only [B, A, Set.mem_ofPred_eq, Set.mem_preimage, hQ_decomp t]
      have hfac : |lam i₀ * t ^ 2 + Q (e'.symm (0, y))| =
          M * |t ^ 2 + Q (e'.symm (0, y)) / lam i₀| := by
        rw [← hi₀, ← abs_mul]
        congr 1
        field_simp [hlam_ne]
      rw [hfac, show 10 * ε * M = M * (10 * ε) by ring, mul_le_mul_iff_right₀ hM_pos]
    rw [hset]
    have h1d := gaussianReal_abs_sq_add_le
      (Q (e'.symm (0, y)) / lam i₀) (by positivity : 0 ≤ 10 * ε)
    have hc4 : 2 / Real.sqrt Real.pi * Real.sqrt (10 * ε) ≤ 4 * Real.sqrt ε := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 10)]
      have hcoef : 2 / Real.sqrt Real.pi * Real.sqrt 10 ≤ 4 := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hsq : (2 * Real.sqrt 10) ^ 2 ≤ (4 * Real.sqrt Real.pi) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
          linarith
        have hle : 2 * Real.sqrt 10 ≤ 4 * Real.sqrt Real.pi := by
          nlinarith [Real.sqrt_nonneg 10, Real.sqrt_nonneg Real.pi]
        rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
        exact hle
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg ε)
    have hreal_le : (gaussianReal 0 1).real
        {t : ℝ | |t ^ 2 + Q (e'.symm (0, y)) / lam i₀| ≤ 10 * ε} ≤ 4 * Real.sqrt ε :=
      h1d.trans hc4
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  -- Integrate the slice bound over `νrest` using Tonelli (`Measure.prod_apply_symm`).
  have hprod_le : ((gaussianReal 0 1).prod νrest) B ≤ ENNReal.ofReal (4 * Real.sqrt ε) := by
    rw [Measure.prod_apply_symm hB_meas]
    calc ∫⁻ y, gaussianReal 0 1 {t : ℝ | (t, y) ∈ B} ∂νrest
        ≤ ∫⁻ _y, ENNReal.ofReal (4 * Real.sqrt ε) ∂νrest := lintegral_mono hslice
      _ = ENNReal.ofReal (4 * Real.sqrt ε) * νrest Set.univ := lintegral_const _
      _ = ENNReal.ofReal (4 * Real.sqrt ε) := by
          have : IsProbabilityMeasure νrest := by unfold νrest; infer_instance
          rw [measure_univ, mul_one]
  rw [Measure.real, hmeas_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Explicit-constant anti-concentration bound for Hermitian quadratic forms on the complex
unit sphere:
for any nonzero Hermitian matrix `σ` on `ℂ^ι` (`d = |ι| ≥ 1`) and any `ε > 0`,
`Pr_{v ~ complexSphereMeasure ι}[|⟨v, σ v⟩| ≤ ε ‖σ‖_2 / d] ≤ 4 √ε + exp(-d)`. -/
theorem hermitian_quadForm_anticonc_explicit [DecidableEq ι] [Nonempty ι]
    {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (hσ_ne : σ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (complexSphereMeasure ι).real
        {v : EuclideanSpace ℂ ι |
          ‖inner ℂ v (σ.toEuclideanLin v)‖ ≤ ε * spectralNorm σ / Fintype.card ι} ≤
      4 * Real.sqrt ε + Real.exp (-(Fintype.card ι : ℝ)) := by
  let U : Matrix ι ι ℂ := hσ.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hσ.eigenvectorUnitary.2
  let lam : ι → ℝ := hσ.eigenvalues
  let d : ℕ := Fintype.card ι
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: Rotate by `U` so `σ` becomes diagonal `diag(lam)`.
  let E : Set (EuclideanSpace ℂ ι) :=
    {v | ‖inner ℂ v (σ.toEuclideanLin v)‖ ≤ ε * spectralNorm σ / d}
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous fun v : EuclideanSpace ℂ ι => ‖inner ℂ v (σ.toEuclideanLin v)‖ :=
      (continuous_id.inner (LinearMap.toContinuousLinearMap σ.toEuclideanLin).continuous).norm
    exact measurableSet_le hcont.measurable measurable_const
  have hrot_inner : ∀ v : EuclideanSpace ℂ ι,
      inner ℂ (U.toEuclideanLin v) (σ.toEuclideanLin (U.toEuclideanLin v)) =
        ∑ i : ι, (lam i : ℂ) * (‖v.ofLp i‖ ^ 2 : ℝ) := by
    intro v
    have hdiag : Uᴴ * σ * U = diagonal (fun i => (lam i : ℂ)) := by
      have h := hσ.conjStarAlgAut_star_eigenvectorUnitary
      simpa [Unitary.conjStarAlgAut_apply, U, lam, star_eq_conjTranspose, Function.comp_def]
        using h
    have hadj : inner ℂ (U.toEuclideanLin v) (σ.toEuclideanLin (U.toEuclideanLin v)) =
        inner ℂ v ((Uᴴ * σ * U).toEuclideanLin v) := by
      rw [← LinearMap.adjoint_inner_right U.toEuclideanLin,
        ← toEuclideanLin_conjTranspose_eq_adjoint]
      change inner ℂ v
        ((Matrix.toLpLin 2 2 Uᴴ) ((Matrix.toLpLin 2 2 σ) ((Matrix.toLpLin 2 2 U) v))) = _
      have h1 : (Matrix.toLpLin 2 2 Uᴴ) ((Matrix.toLpLin 2 2 σ) ((Matrix.toLpLin 2 2 U) v)) =
          (Matrix.toLpLin 2 2 (Uᴴ * σ * U)) v := by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, toLpLin_mul_same 2, toLpLin_mul_same 2]
      rw [h1]
    rw [hadj, hdiag, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((diagonal (fun j => (lam j : ℂ)) *ᵥ v.ofLp) i) * star (v.ofLp i) = _
    rw [mulVec_diagonal]
    have hcc : v.ofLp i * star (v.ofLp i) = ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (lam i : ℂ) * v.ofLp i * star (v.ofLp i)
        = (lam i : ℂ) * (v.ofLp i * star (v.ofLp i)) := by ring
      _ = (lam i : ℂ) * ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by rw [hcc]
  have hrot : (complexSphereMeasure ι).real E =
      (stdComplexGaussPi ι).real
        {x : ι × Bool → ℝ |
          ‖inner ℂ (U.toEuclideanLin (normalizeVec (complexOfRealPair x)))
            (σ.toEuclideanLin (U.toEuclideanLin (normalizeVec (complexOfRealPair x))))‖ ≤
            ε * spectralNorm σ / d} := by
    have hU_meas : Measurable (U.toEuclideanLin : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι) :=
      (LinearMap.toContinuousLinearMap U.toEuclideanLin).continuous.measurable
    rw [← complexSphereMeasure_map_unitary U hU, Measure.real,
      Measure.map_apply hU_meas hE_meas]
    unfold complexSphereMeasure stdComplexGaussian
    rw [Measure.map_apply measurable_normalizeVec (hE_meas.preimage hU_meas),
      Measure.map_apply measurable_complexOfRealPair
        ((hE_meas.preimage hU_meas).preimage measurable_normalizeVec)]
    rfl
  rw [hrot]
  -- Step 2: Reduce via union bound to `|Q(x)| ≤ 10 ε ‖σ‖_2` or `∑ x_p² ≥ 10 d` (or `x = 0`).
  let Q : (ι × Bool → ℝ) → ℝ := fun x => ∑ i : ι, lam i * (x (i, false) ^ 2 + x (i, true) ^ 2)
  let N : (ι × Bool → ℝ) → ℝ := fun x => ∑ p : ι × Bool, x p ^ 2
  have hsub :
      {x : ι × Bool → ℝ |
          ‖inner ℂ (U.toEuclideanLin (normalizeVec (complexOfRealPair x)))
            (σ.toEuclideanLin (U.toEuclideanLin (normalizeVec (complexOfRealPair x))))‖ ≤
            ε * spectralNorm σ / d} ⊆
        {x | |Q x| ≤ 10 * ε * spectralNorm σ} ∪ {x | 10 * (d : ℝ) ≤ N x} := by
    intro x hx
    rw [Set.mem_ofPred_eq, hrot_inner] at hx
    by_cases hN : 10 * (d : ℝ) ≤ N x
    · exact Or.inr hN
    · left
      push Not at hN
      rw [Set.mem_ofPred_eq]
      by_cases hx0 : complexOfRealPair x = 0
      · have hQ0 : Q x = 0 := by
          dsimp only [Q]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi := congrArg (fun v : EuclideanSpace ℂ ι => v.ofLp i) hx0
          simp only [complexOfRealPair, WithLp.ofLp_zero, Pi.zero_apply] at hi
          have hr : x (i, false) = 0 := by simpa using congrArg Complex.re hi
          have him : x (i, true) = 0 := by simpa using congrArg Complex.im hi
          simp [hr, him]
        rw [hQ0, abs_zero]
        exact mul_nonneg (by positivity) (spectralNorm_nonneg σ)
      · have hnorm_sq : ‖complexOfRealPair x‖ ^ 2 = N x := by
          rw [EuclideanSpace.norm_sq_eq]
          dsimp only [N]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_bool]
          simp only [complexOfRealPair, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          ring
        have hN_pos : 0 < N x := hnorm_sq ▸ sq_pos_of_pos (norm_pos_iff.mpr hx0)
        have hscale :
            ∑ i : ι, (lam i : ℂ) * (‖(normalizeVec (complexOfRealPair x)).ofLp i‖ ^ 2 : ℝ) =
            ((Q x / N x : ℝ) : ℂ) := by
          have hterm : ∀ i : ι,
              ‖(normalizeVec (complexOfRealPair x)).ofLp i‖ ^ 2 =
                (x (i, false) ^ 2 + x (i, true) ^ 2) / N x := by
            intro i
            simp only [normalizeVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              mul_pow, inv_pow, hnorm_sq]
            have hci : ‖(complexOfRealPair x).ofLp i‖ ^ 2 =
                x (i, false) ^ 2 + x (i, true) ^ 2 := by
              simp only [complexOfRealPair, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              ring
            rw [hci, div_eq_inv_mul]
          simp_rw [hterm, ← Complex.ofReal_mul]
          rw [← Complex.ofReal_sum]
          congr 1
          dsimp only [Q]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hscale, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos,
          div_le_iff₀ hN_pos] at hx
        have hmul : ε * spectralNorm σ / d * N x ≤ 10 * ε * spectralNorm σ := by
          have h1 : ε * spectralNorm σ / d * N x ≤ ε * spectralNorm σ / d * (10 * d) :=
            mul_le_mul_of_nonneg_left hN.le (div_nonneg (mul_nonneg hε.le (spectralNorm_nonneg _))
              hd_pos.le)
          refine h1.trans_eq ?_
          field_simp [hd_pos.ne']
        exact hx.trans hmul
  -- Step 3: Find the maximal eigenvalue `i₀` achieving `spectralNorm σ > 0`.
  have hM_pos : 0 < spectralNorm σ := by
    have hne : ∃ i : ι, lam i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : hσ.eigenvalues = 0 := funext hall
      exact hσ_ne (hσ.eigenvalues_eq_zero_iff.mp h0)
    obtain ⟨i, hi⟩ := hne
    exact (abs_pos.mpr hi).trans_le (IsHermitian.abs_eigenvalue_le_spectralNorm hσ i)
  have hattain : ∃ i₀ : ι, |lam i₀| = spectralNorm σ := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |lam i|)
    refine ⟨i₀, ?_⟩
    rw [IsHermitian.spectralNorm_eq_sup_abs_eigenvalues hσ]
    exact hi₀.symm
  calc (stdComplexGaussPi ι).real _
      ≤ (stdComplexGaussPi ι).real
          ({x | |Q x| ≤ 10 * ε * spectralNorm σ} ∪ {x | 10 * (d : ℝ) ≤ N x}) :=
        measureReal_mono hsub
    _ ≤ (stdComplexGaussPi ι).real {x | |Q x| ≤ 10 * ε * spectralNorm σ} +
        (stdComplexGaussPi ι).real {x | 10 * (d : ℝ) ≤ N x} :=
        measureReal_union_le _ _
    _ ≤ 4 * Real.sqrt ε + Real.exp (-(d : ℝ)) :=
        add_le_add (stdComplexGaussPi_quadForm_le lam hM_pos hε hattain)
          (stdComplexGaussPi_sum_sq_tail (ι := ι))

/-- Anti-concentration bound for Hermitian quadratic forms on the complex unit sphere:
there exists an absolute constant `c > 0` such that for every finite nonempty dimension `ι`,
nonzero Hermitian operator `σ` on `ℂ^ι`, and `ε > 0`,
`Pr_v[|⟨v, σ v⟩| ≤ ε ‖σ‖_2 / |ι|] ≤ c √ε + exp(-|ι|)`. -/
theorem hermitian_quadForm_anticonc :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (σ : Matrix ι ι ℂ), σ.IsHermitian → σ ≠ 0 → ∀ ε : ℝ, 0 < ε →
        (complexSphereMeasure ι).real
            {v : EuclideanSpace ℂ ι |
              ‖inner ℂ v (σ.toEuclideanLin v)‖ ≤ ε * spectralNorm σ / Fintype.card ι} ≤
          c * Real.sqrt ε + Real.exp (-(Fintype.card ι : ℝ)) :=
  ⟨4, by norm_num, fun σ hσ hne _ hε => hermitian_quadForm_anticonc_explicit hσ hne hε⟩

end ComplexSphere

end CslibFrontier.Probability.Concentration
