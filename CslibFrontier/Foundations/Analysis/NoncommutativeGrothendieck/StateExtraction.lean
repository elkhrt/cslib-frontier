/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.NoncommutativeGrothendieck.MatrixSpectral
public import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hahn–Banach state extraction duality on Hermitian matrix algebras

This module defines canonical trace functionals, the maximally mixed state, and state-induced
GNS seminorms on finite-dimensional complex Hermitian matrix algebras, and proves the Hahn–Banach
state extraction theorem for real bilinear forms on Hermitian matrices: if a real bilinear form
`W` on `selfAdjoint (Matrix m m ℂ) × selfAdjoint (Matrix n n ℂ)` satisfies
`|∑ k, W (A k) (B k)| ≤ C` for every finite family of Hermitian matrices with
`∑ k, (A k)^2 ≤ 1` and `∑ k, (B k)^2 ≤ 1`, then there exist density matrices `ρ` and `σ` such that
`|W A B| ≤ C * √(Re Tr(ρ A²)) * √(Re Tr(σ B²))` for all Hermitian `A, B`.

## Main definitions

* `Cslib.Analysis.Grothendieck.maxMixedState`: maximally mixed state `|p|⁻¹ • 1` on `Matrix p p ℂ`.
* `Cslib.Analysis.Grothendieck.hermTraceFunctional`: the `ℝ`-linear functional `H ↦ Re Tr(R H)` on
  `selfAdjoint (Matrix m m ℂ)`.
* `Cslib.Analysis.Grothendieck.hermStateSeminorm`: state-induced GNS seminorm `√(Re Tr(ρ A²))`.

## Main results

* `Cslib.Analysis.Grothendieck.isDensityMatrix_maxMixedState`: `maxMixedState p` is a density
  matrix on any nonempty finite index set.
* `Cslib.Analysis.Grothendieck.exists_hermitian_trace_repr`: Riesz representation of every
  `ℝ`-linear functional on `selfAdjoint (Matrix m m ℂ)` by `hermTraceFunctional R`.
* `Cslib.Analysis.Grothendieck.hermTraceFunctional_injective`: uniqueness of the Hermitian Riesz
  representative.
* `Cslib.Analysis.Grothendieck.hermTraceFunctional_posSemidef_iff`: self-duality of the positive
  semidefinite cone under the Hermitian trace pairing.
* `Cslib.Analysis.Grothendieck.exists_density_dominance_of_sum_sq_le`: Hahn–Banach separation
  extracting density matrices `ρ, σ` dominating `|W A B|`.
* `Cslib.Analysis.Grothendieck.hermStateSeminorm_maxMixedState_one`: concrete normalization witness
  on `2 × 2` matrices.
-/

@[expose] public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix Cslib.Quantum
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section StateExtraction

private theorem conjTranspose_single_one {m : Type*} [DecidableEq m] (i j : m) :
    (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i (1 : ℂ) := by
  ext a b
  simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]

private theorem selfAdjoint_coe_sum {m ι : Type*} (s : Finset ι)
    (f : ι → selfAdjoint (Matrix m m ℂ)) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add, ih]

private theorem selfAdjoint_coe_smul {m : Type*} (r : ℝ) (H : selfAdjoint (Matrix m m ℂ)) :
    (r • H).1 = (r : ℂ) • H.1 := by
  ext i j
  change r • H.1 i j = (r : ℂ) * H.1 i j
  exact Complex.real_smul

/-- The maximally mixed quantum state `(|p|⁻¹ : ℂ) • 1` on `Matrix p p ℂ`. -/
noncomputable def maxMixedState (p : Type*) [Fintype p] [DecidableEq p] : Matrix p p ℂ :=
  (((Fintype.card p : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix p p ℂ)

/-- The maximally mixed state is a density matrix on every nonempty finite index set. -/
theorem isDensityMatrix_maxMixedState {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p] :
    IsDensityMatrix (maxMixedState p) := by
  refine ⟨Matrix.PosSemidef.one.smul (complex_ofReal_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))),
    ?_⟩
  simp only [maxMixedState, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have hcard : (Fintype.card p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hcard, Complex.ofReal_one]

/-- The real-linear trace functional `H ↦ Re Tr(R H)` on Hermitian matrices. -/
def hermTraceFunctional {m : Type*} [Fintype m] (R : Matrix m m ℂ) :
    selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] ℝ where
  toFun H := (R * H.1).trace.re
  map_add' H₁ H₂ := by
    rw [AddSubgroup.coe_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' r H := by
    rw [selfAdjoint_coe_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul]

@[simp]
theorem hermTraceFunctional_apply {m : Type*} [Fintype m] (R : Matrix m m ℂ)
    (H : selfAdjoint (Matrix m m ℂ)) :
    hermTraceFunctional R H = (R * H.1).trace.re :=
  rfl

/-- State-induced GNS seminorm `√(Re Tr(ρ A²))` of a Hermitian matrix `A` relative to `ρ`. -/
noncomputable def hermStateSeminorm {m : Type*} [Fintype m] (ρ : Matrix m m ℂ)
    (A : selfAdjoint (Matrix m m ℂ)) : ℝ :=
  √((ρ * (A.1 * A.1)).trace.re)

/-- Concrete normalization witness: the identity matrix has unit `hermStateSeminorm` under the
maximally mixed state on `2 × 2` matrices. -/
theorem hermStateSeminorm_maxMixedState_one :
    hermStateSeminorm (maxMixedState Bool) ⟨1, Matrix.isHermitian_one⟩ = 1 := by
  simp only [hermStateSeminorm, Matrix.mul_one,
    isDensityMatrix_maxMixedState (p := Bool) |>.trace_eq_one, Complex.one_re, Real.sqrt_one]

private noncomputable def hermReBasis {m : Type*} [DecidableEq m] (i j : m) :
    selfAdjoint (Matrix m m ℂ) :=
  ⟨((1 / 2 : ℝ) : ℂ) • (Matrix.single i j (1 : ℂ) + Matrix.single j i (1 : ℂ)), by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_add, conjTranspose_single_one,
      conjTranspose_single_one, add_comm]⟩

private noncomputable def hermImBasis {m : Type*} [DecidableEq m] (i j : m) :
    selfAdjoint (Matrix m m ℂ) :=
  ⟨((1 / 2 : ℝ) : ℂ) • (Complex.I • Matrix.single i j (1 : ℂ) -
      Complex.I • Matrix.single j i (1 : ℂ)), by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_single_one, conjTranspose_single_one, Complex.star_def, Complex.conj_I,
      neg_smul, neg_smul, sub_neg_eq_add]
    congr 1
    abel⟩

private theorem herm_eq_sum_basis {m : Type*} [Fintype m] [DecidableEq m]
    (H : selfAdjoint (Matrix m m ℂ)) :
    H = ∑ i : m, ∑ j : m, ((H.1 i j).re • hermReBasis i j + (H.1 i j).im • hermImBasis i j) := by
  have hH : H.1.IsHermitian := H.2
  apply Subtype.ext
  ext p q
  simp only [selfAdjoint_coe_sum, AddSubgroup.coe_add, selfAdjoint_coe_smul,
    Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, hermReBasis, hermImBasis,
    smul_eq_mul, Matrix.sub_apply, Matrix.single_apply]
  have hsum_re : (∑ i : m, ∑ j : m,
      ((H.1 i j).re : ℂ) * (((1 / 2 : ℝ) : ℂ) *
        ((if i = p ∧ j = q then (1 : ℂ) else 0) +
          (if j = p ∧ i = q then (1 : ℂ) else 0)))) =
      ((H.1 p q).re : ℂ) := by
    have hsplit : ∀ i j : m,
        ((H.1 i j).re : ℂ) * (((1 / 2 : ℝ) : ℂ) *
          ((if i = p ∧ j = q then (1 : ℂ) else 0) +
            (if j = p ∧ i = q then (1 : ℂ) else 0))) =
        (if i = p ∧ j = q then ((H.1 i j).re : ℂ) * ((1 / 2 : ℝ) : ℂ) else 0) +
        (if j = p ∧ i = q then ((H.1 i j).re : ℂ) * ((1 / 2 : ℝ) : ℂ) else 0) :=
      fun i j => by split_ifs <;> ring
    simp_rw [hsplit, sum_add_distrib]
    have h1 : (∑ i : m, ∑ j : m,
        if i = p ∧ j = q then ((H.1 i j).re : ℂ) * ((1 / 2 : ℝ) : ℂ) else 0) =
        ((H.1 p q).re : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single p (fun i _ hip => sum_eq_zero fun j _ => by simp [hip])
        (fun h => absurd (mem_univ p) h)]
      rw [Finset.sum_eq_single q (fun j _ hjq => by simp [hjq])
        (fun h => absurd (mem_univ q) h)]
      simp
    have h2 : (∑ i : m, ∑ j : m,
        if j = p ∧ i = q then ((H.1 i j).re : ℂ) * ((1 / 2 : ℝ) : ℂ) else 0) =
        ((H.1 q p).re : ℂ) * ((1 / 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single q (fun i _ hiq => sum_eq_zero fun j _ => by simp [hiq])
        (fun h => absurd (mem_univ q) h)]
      rw [Finset.sum_eq_single p (fun j _ hjp => by simp [hjp])
        (fun h => absurd (mem_univ p) h)]
      simp
    have hre : (H.1 q p).re = (H.1 p q).re := by
      have h := congrArg Complex.re (hH.apply p q)
      simpa using h
    rw [h1, h2, hre]
    push_cast; ring
  have hsum_im : (∑ i : m, ∑ j : m,
      ((H.1 i j).im : ℂ) * (((1 / 2 : ℝ) : ℂ) *
        (Complex.I * (if i = p ∧ j = q then (1 : ℂ) else 0) -
          Complex.I * (if j = p ∧ i = q then (1 : ℂ) else 0)))) =
      ((H.1 p q).im : ℂ) * Complex.I := by
    have hsplit : ∀ i j : m,
        ((H.1 i j).im : ℂ) * (((1 / 2 : ℝ) : ℂ) *
          (Complex.I * (if i = p ∧ j = q then (1 : ℂ) else 0) -
            Complex.I * (if j = p ∧ i = q then (1 : ℂ) else 0))) =
        (if i = p ∧ j = q then ((H.1 i j).im : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I else 0) -
        (if j = p ∧ i = q then ((H.1 i j).im : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I else 0) :=
      fun i j => by split_ifs <;> ring
    simp_rw [hsplit, sum_sub_distrib]
    have h1 : (∑ i : m, ∑ j : m,
        if i = p ∧ j = q then ((H.1 i j).im : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I else 0) =
        ((H.1 p q).im : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Finset.sum_eq_single p (fun i _ hip => sum_eq_zero fun j _ => by simp [hip])
        (fun h => absurd (mem_univ p) h)]
      rw [Finset.sum_eq_single q (fun j _ hjq => by simp [hjq])
        (fun h => absurd (mem_univ q) h)]
      simp
    have h2 : (∑ i : m, ∑ j : m,
        if j = p ∧ i = q then ((H.1 i j).im : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I else 0) =
        ((H.1 q p).im : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [Finset.sum_eq_single q (fun i _ hiq => sum_eq_zero fun j _ => by simp [hiq])
        (fun h => absurd (mem_univ q) h)]
      rw [Finset.sum_eq_single p (fun j _ hjp => by simp [hjp])
        (fun h => absurd (mem_univ p) h)]
      simp
    have him : (H.1 q p).im = -(H.1 p q).im := by
      have h := congrArg Complex.im (hH.apply p q)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    rw [h1, h2, him]
    push_cast; ring
  simp_rw [sum_add_distrib]
  rw [hsum_re, hsum_im, Complex.re_add_im]

/-- Every `ℝ`-linear functional on Hermitian matrices is represented by `H ↦ (R * H).trace.re`
for a Hermitian matrix `R`. -/
theorem exists_hermitian_trace_repr {m : Type*} [Fintype m]
    (φ : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] ℝ) :
    ∃ R : Matrix m m ℂ, R.IsHermitian ∧
      ∀ H : selfAdjoint (Matrix m m ℂ), φ H = (R * H.1).trace.re := by
  classical
  let R : Matrix m m ℂ :=
    Matrix.of fun q p => (φ (hermReBasis p q) : ℂ) - (φ (hermImBasis p q) : ℂ) * Complex.I
  have hR_herm : R.IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, R, Matrix.of_apply, Complex.star_def, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
    have hre : hermReBasis p q = hermReBasis q p := by
      apply Subtype.ext; simp [hermReBasis, add_comm]
    have him : hermImBasis p q = -hermImBasis q p := by
      apply Subtype.ext; simp only [hermImBasis, AddSubgroup.coe_neg, ← smul_neg, neg_sub]
    rw [hre, him, map_neg]
    push_cast; ring
  refine ⟨R, hR_herm, fun H => ?_⟩
  conv_lhs => rw [herm_eq_sum_basis H]
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [R, Matrix.of_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private theorem posSemidef_of_forall_trace_pureState_nonneg {m : Type*} [Fintype m]
    {R : Matrix m m ℂ} (hR : R.IsHermitian)
    (h : ∀ v : EuclideanSpace ℂ m, 0 ≤ (R * pureState v).trace.re) : R.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hR, fun x => ?_⟩
  let v : EuclideanSpace ℂ m := WithLp.toLp 2 x
  have htr : (R * pureState v).trace = star x ⬝ᵥ (R *ᵥ x) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, dotProduct, mulVec,
      Pi.star_apply, mul_sum, v]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hself : star (star x ⬝ᵥ (R *ᵥ x)) = star x ⬝ᵥ (R *ᵥ x) := by
    conv_lhs => rw [star_dotProduct, star_star, star_mulVec, hR.eq, ← dotProduct_mulVec]
  have him : (star x ⬝ᵥ (R *ᵥ x)).im = 0 := by
    have := congrArg Complex.im hself
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have hre : 0 ≤ (star x ⬝ᵥ (R *ᵥ x)).re := by
    rw [← htr]
    exact h v
  rw [Complex.nonneg_iff]
  exact ⟨hre, him.symm⟩

/-- **Uniqueness of Hermitian trace representation**: two Hermitian matrices inducing the same
`hermTraceFunctional` are equal. -/
theorem hermTraceFunctional_injective {m : Type*} [Fintype m] {R₁ R₂ : Matrix m m ℂ}
    (hR₁ : R₁.IsHermitian) (hR₂ : R₂.IsHermitian)
    (heq : hermTraceFunctional R₁ = hermTraceFunctional R₂) :
    R₁ = R₂ := by
  let D : Matrix m m ℂ := R₁ - R₂
  have hD : D.IsHermitian := hR₁.sub hR₂
  have hre0 : (D * D).trace.re = 0 := by
    have h := congrArg (fun f => f ⟨D, hD⟩) heq
    simp only [hermTraceFunctional_apply] at h
    have hsub : (D * D).trace.re = (R₁ * D).trace.re - (R₂ * D).trace.re := by
      simp only [D, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    linarith
  have hpsd : (Dᴴ * D).PosSemidef := posSemidef_conjTranspose_mul_self D
  have htr0 : (Dᴴ * D).trace = 0 := by
    refine Complex.ext ?_ ?_
    · rw [hD.eq]; exact hre0
    · exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
  have hD0 : D = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr0
  exact sub_eq_zero.mp hD0

/-- **Self-duality of the positive semidefinite cone**: a Hermitian matrix `R` is positive
semidefinite if and only if `Re Tr(R H) ≥ 0` for every positive semidefinite `H`. -/
theorem hermTraceFunctional_posSemidef_iff {m : Type*} [Fintype m] {R : Matrix m m ℂ}
    (hR : R.IsHermitian) :
    R.PosSemidef ↔ ∀ H : selfAdjoint (Matrix m m ℂ), H.1.PosSemidef →
      0 ≤ hermTraceFunctional R H := by
  constructor
  · intro hR_psd H hH
    exact (Complex.nonneg_iff.mp (hR_psd.trace_mul_nonneg hH)).1
  · intro h
    refine posSemidef_of_forall_trace_pureState_nonneg hR fun v => ?_
    exact h ⟨pureState v, (posSemidef_pureState v).isHermitian⟩ (posSemidef_pureState v)

private theorem isOpen_posDef_sub_herm {m : Type*} [Finite m] [DecidableEq m] [Nonempty m]
    (t : ℝ) :
    IsOpen {H : selfAdjoint (Matrix m m ℂ) | ((t : ℂ) • (1 : Matrix m m ℂ) - H.1).PosDef} := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [Metric.isOpen_iff]
  intro H hH
  let M : Matrix m m ℂ := (t : ℂ) • (1 : Matrix m m ℂ) - H.1
  have hM : M.PosDef := hH
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hM.eigenvalues_pos i
  refine ⟨δ, hδ_pos, fun K hK => ?_⟩
  have hdist : ‖K.1 - H.1‖ < δ := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hK
  have hKH : (K.1 - H.1).IsHermitian := (show K.1.IsHermitian from K.2).sub H.2
  have hM_ge : (δ : ℂ) • (1 : Matrix m m ℂ) ≤ M := by
    have h1 : (δ : ℂ) • (1 : Matrix m m ℂ) = hermitianSpectralMap (fun _ => δ) hM.isHermitian := by
      have h0 := hermitianSpectralMap_const_one hM.isHermitian
      have hsm := hermitianSpectralMap_smul δ (fun _ => 1) hM.isHermitian
      simp only [mul_one] at hsm
      rw [← h0, hsm]
    have hsub := hermitianSpectralMap_sub id (fun _ => δ) hM.isHermitian
    rw [hermitianSpectralMap_id hM.isHermitian, ← h1] at hsub
    rw [Matrix.le_iff, hsub]
    unfold hermitianSpectralMap
    rw [star_eq_conjTranspose]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i => complex_ofReal_nonneg ?_)
      |>.mul_mul_conjTranspose_same _
    exact sub_nonneg.mpr (Finset.inf'_le _ (mem_univ i))
  have hKH_lt : ((δ : ℂ) • (1 : Matrix m m ℂ) - (K.1 - H.1)).PosDef := by
    have hdiff_eq : (δ : ℂ) • (1 : Matrix m m ℂ) - (K.1 - H.1) =
        hermitianSpectralMap (fun s => δ - s) hKH := by
      have h1 : (δ : ℂ) • (1 : Matrix m m ℂ) = hermitianSpectralMap (fun _ => δ) hKH := by
        have h0 := hermitianSpectralMap_const_one hKH
        have hsm := hermitianSpectralMap_smul δ (fun _ => 1) hKH
        simp only [mul_one] at hsm
        rw [← h0, hsm]
      have hsub := hermitianSpectralMap_sub (fun _ => δ) id hKH
      rw [hermitianSpectralMap_id hKH, ← h1] at hsub
      exact hsub
    rw [hdiff_eq]
    unfold hermitianSpectralMap
    have hdiag_pd : (diagonal (fun i => ((δ - hKH.eigenvalues i : ℝ) : ℂ))).PosDef := by
      rw [Matrix.posDef_diagonal_iff]
      intro i
      refine complex_ofReal_pos (sub_pos.mpr ?_)
      have heig : |hKH.eigenvalues i| ≤ ‖K.1 - H.1‖ := by
        have hv : (K.1 - H.1) *ᵥ (hKH.eigenvectorBasis i).ofLp =
            (hKH.eigenvalues i : ℂ) • (hKH.eigenvectorBasis i).ofLp := by
          simpa using hKH.mulVec_eigenvectorBasis i
        have hnorm_v : ‖hKH.eigenvectorBasis i‖ = 1 :=
          hKH.eigenvectorBasis.orthonormal.1 i
        have hop := Matrix.l2_opNorm_mulVec (K.1 - H.1) (hKH.eigenvectorBasis i)
        have hlhs :
            ‖(EuclideanSpace.equiv m ℂ).symm ((K.1 - H.1) *ᵥ (hKH.eigenvectorBasis i).ofLp)‖ =
            |hKH.eigenvalues i| := by
          rw [hv]
          change ‖(hKH.eigenvalues i : ℂ) • hKH.eigenvectorBasis i‖ = |hKH.eigenvalues i|
          rw [norm_smul, hnorm_v, mul_one, Complex.norm_real, Real.norm_eq_abs]
        rw [hlhs, hnorm_v, mul_one] at hop
        exact hop
      exact (le_abs_self _).trans_lt (heig.trans_lt hdist)
    rw [star_eq_conjTranspose]
    refine hdiag_pd.mul_mul_conjTranspose_same fun v₁ v₂ hv => ?_
    have h1 : (v₁ ᵥ* (hKH.eigenvectorUnitary : Matrix m m ℂ)) ᵥ*
        star (hKH.eigenvectorUnitary : Matrix m m ℂ) =
        (v₂ ᵥ* (hKH.eigenvectorUnitary : Matrix m m ℂ)) ᵥ*
        star (hKH.eigenvectorUnitary : Matrix m m ℂ) := congrArg (· ᵥ* _) hv
    simpa only [Matrix.vecMul_vecMul, Unitary.mul_star_self_of_mem hKH.eigenvectorUnitary.2,
      Matrix.vecMul_one] using h1
  have hfinal : (t : ℂ) • (1 : Matrix m m ℂ) - K.1 =
      ((δ : ℂ) • (1 : Matrix m m ℂ) - (K.1 - H.1)) + (M - (δ : ℂ) • (1 : Matrix m m ℂ)) := by
    simp only [M]; abel
  rw [Set.mem_ofPred_eq, hfinal]
  exact hKH_lt.add_posSemidef (Matrix.le_iff.mp hM_ge)

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Hahn–Banach state extraction duality** for Hermitian matrix bilinear forms: if every finite
family of Hermitian matrices `(A_k, B_k)` with `∑ A_k^2 ≤ 1` and `∑ B_k^2 ≤ 1` satisfies
`|∑ W(A_k, B_k)| ≤ C`, then there exist density matrices `ρ, σ` such that
`|W(A, B)| ≤ C * √(Re Tr(ρ A²)) * √(Re Tr(σ B²))` for all Hermitian `A, B`. -/
theorem exists_density_dominance_of_sum_sq_le [Nonempty m] [Nonempty n]
    (W : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hsum : ∀ (r : ℕ) (A : Fin r → selfAdjoint (Matrix m m ℂ))
        (B : Fin r → selfAdjoint (Matrix n n ℂ)),
      (∑ k : Fin r, (A k).1 * (A k).1) ≤ 1 →
      (∑ k : Fin r, (B k).1 * (B k).1) ≤ 1 →
      |∑ k : Fin r, W (A k) (B k)| ≤ C) :
    ∃ (ρ : Matrix m m ℂ) (σ : Matrix n n ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      ∀ (A : selfAdjoint (Matrix m m ℂ)) (B : selfAdjoint (Matrix n n ℂ)),
        |W A B| ≤ C * √((ρ * (A.1 * A.1)).trace.re) * √((σ * (B.1 * B.1)).trace.re) := by
  by_cases hW0 : ∀ A B, W A B = 0
  · refine ⟨maxMixedState m, maxMixedState n, isDensityMatrix_maxMixedState,
      isDensityMatrix_maxMixedState, fun A B => ?_⟩
    rw [hW0 A B, abs_zero]
    positivity
  have hC_pos : 0 < C := by
    rcases eq_or_lt_of_le hC with rfl | hpos
    · exfalso
      apply hW0
      intro A B
      have hA_le : ‖A.1‖ ≤ ‖A.1‖ + 1 := by linarith
      have hB_le : ‖B.1‖ ≤ ‖B.1‖ + 1 := by linarith
      let sA : ℝ := (‖A.1‖ + 1)⁻¹
      let sB : ℝ := (‖B.1‖ + 1)⁻¹
      have hsA : 0 < sA := inv_pos.mpr (by linarith [norm_nonneg A.1])
      have hsB : 0 < sB := inv_pos.mpr (by linarith [norm_nonneg B.1])
      have hsqA : (sA • A).1 * (sA • A).1 ≤ 1 := by
        refine hermitian_sq_le_one_of_norm_le_one (sA • A).2 ?_
        rw [selfAdjoint_coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsA]
        exact inv_mul_le_one_of_le₀ hA_le (by linarith [norm_nonneg A.1])
      have hsqB : (sB • B).1 * (sB • B).1 ≤ 1 := by
        refine hermitian_sq_le_one_of_norm_le_one (sB • B).2 ?_
        rw [selfAdjoint_coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsB]
        exact inv_mul_le_one_of_le₀ hB_le (by linarith [norm_nonneg B.1])
      have h0 := hsum 1 (fun _ => sA • A) (fun _ => sB • B)
        (by simpa using hsqA) (by simpa using hsqB)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_smul,
        LinearMap.smul_apply, smul_eq_mul] at h0
      have heq0 : sB * (sA * W A B) = 0 := abs_nonpos_iff.mp h0
      rcases mul_eq_zero.mp heq0 with h1 | h2
      · exact absurd h1 hsB.ne'
      · rcases mul_eq_zero.mp h2 with h3 | h4
        · exact absurd h3 hsA.ne'
        · exact h4
    · exact hpos
  have hhom : ∀ (r : ℕ) (A : Fin r → selfAdjoint (Matrix m m ℂ))
      (B : Fin r → selfAdjoint (Matrix n n ℂ)) (t₁ t₂ : ℝ),
      (∑ k : Fin r, (A k).1 * (A k).1) ≤ (t₁ : ℂ) • 1 →
      (∑ k : Fin r, (B k).1 * (B k).1) ≤ (t₂ : ℂ) • 1 →
      ∑ k : Fin r, W (A k) (B k) ≤ (C / 2) * (t₁ + t₂) := by
    intro r A B t₁ t₂ ht₁ ht₂
    have ht1_nn : 0 ≤ t₁ := by
      have h0 : (0 : Matrix m m ℂ) ≤ ∑ k : Fin r, (A k).1 * (A k).1 := by
        rw [Matrix.nonneg_iff_posSemidef]
        exact Matrix.posSemidef_sum univ fun k _ => by
          have h := posSemidef_conjTranspose_mul_self (A k).1
          rwa [show (A k).1ᴴ = (A k).1 from (A k).2] at h
      have htr := (Matrix.le_iff.mp (h0.trans ht₁)).trace_nonneg
      rw [sub_zero, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.nonneg_iff] at htr
      have hre : 0 ≤ t₁ * (Fintype.card m : ℝ) := by simpa using htr.1
      exact nonneg_of_mul_nonneg_left hre (by positivity)
    have ht2_nn : 0 ≤ t₂ := by
      have h0 : (0 : Matrix n n ℂ) ≤ ∑ k : Fin r, (B k).1 * (B k).1 := by
        rw [Matrix.nonneg_iff_posSemidef]
        exact Matrix.posSemidef_sum univ fun k _ => by
          have h := posSemidef_conjTranspose_mul_self (B k).1
          rwa [show (B k).1ᴴ = (B k).1 from (B k).2] at h
      have htr := (Matrix.le_iff.mp (h0.trans ht₂)).trace_nonneg
      rw [sub_zero, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Complex.nonneg_iff] at htr
      have hre : 0 ≤ t₂ * (Fintype.card n : ℝ) := by simpa using htr.1
      exact nonneg_of_mul_nonneg_left hre (by positivity)
    suffices h_eps : ∀ ε : ℝ, 0 < ε →
        ∑ k : Fin r, W (A k) (B k) ≤ (C / 2) * (t₁ + t₂ + 2 * ε) by
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (∑ k : Fin r, W (A k) (B k) - (C / 2) * (t₁ + t₂)) / (2 * C)
      have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
      have hbd := h_eps ε hε
      have hcalc : (C / 2) * (t₁ + t₂ + 2 * ε) =
          (C / 2) * (t₁ + t₂) + (∑ k : Fin r, W (A k) (B k) - (C / 2) * (t₁ + t₂)) / 2 := by
        dsimp only [ε]; field_simp [hC_pos.ne']
      linarith
    intro ε hε
    let u₁ : ℝ := √(t₁ + ε)
    let u₂ : ℝ := √(t₂ + ε)
    have hu1 : 0 < u₁ := Real.sqrt_pos.mpr (by linarith)
    have hu2 : 0 < u₂ := Real.sqrt_pos.mpr (by linarith)
    have hA' : ∑ k : Fin r, (u₁⁻¹ • A k).1 * (u₁⁻¹ • A k).1 ≤ 1 := by
      have hrew : ∑ k : Fin r, (u₁⁻¹ • A k).1 * (u₁⁻¹ • A k).1 =
          (((t₁ + ε)⁻¹ : ℝ) : ℂ) • ∑ k : Fin r, (A k).1 * (A k).1 := by
        rw [smul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by linarith)]
      rw [hrew, Matrix.le_iff]
      have hle : ∑ k : Fin r, (A k).1 * (A k).1 ≤ ((t₁ + ε : ℝ) : ℂ) • (1 : Matrix m m ℂ) := by
        refine ht₁.trans ?_
        rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub, show t₁ + ε - t₁ = ε by ring]
        exact Matrix.PosSemidef.one.smul (complex_ofReal_nonneg hε.le)
      have hpsd := (Matrix.le_iff.mp hle).smul (a := (((t₁ + ε)⁻¹ : ℝ) : ℂ))
        (complex_ofReal_nonneg (by positivity))
      have hinv : (((t₁ + ε)⁻¹ : ℝ) : ℂ) * ((t₁ + ε : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith : t₁ + ε ≠ 0), Complex.ofReal_one]
      rw [smul_sub, smul_smul, hinv, one_smul] at hpsd
      exact hpsd
    have hB' : ∑ k : Fin r, (u₂⁻¹ • B k).1 * (u₂⁻¹ • B k).1 ≤ 1 := by
      have hrew : ∑ k : Fin r, (u₂⁻¹ • B k).1 * (u₂⁻¹ • B k).1 =
          (((t₂ + ε)⁻¹ : ℝ) : ℂ) • ∑ k : Fin r, (B k).1 * (B k).1 := by
        rw [smul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by linarith)]
      rw [hrew, Matrix.le_iff]
      have hle : ∑ k : Fin r, (B k).1 * (B k).1 ≤ ((t₂ + ε : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
        refine ht₂.trans ?_
        rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub, show t₂ + ε - t₂ = ε by ring]
        exact Matrix.PosSemidef.one.smul (complex_ofReal_nonneg hε.le)
      have hpsd := (Matrix.le_iff.mp hle).smul (a := (((t₂ + ε)⁻¹ : ℝ) : ℂ))
        (complex_ofReal_nonneg (by positivity))
      have hinv : (((t₂ + ε)⁻¹ : ℝ) : ℂ) * ((t₂ + ε : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by linarith : t₂ + ε ≠ 0), Complex.ofReal_one]
      rw [smul_sub, smul_smul, hinv, one_smul] at hpsd
      exact hpsd
    have hbd := (le_abs_self _).trans
      (hsum r (fun k => u₁⁻¹ • A k) (fun k => u₂⁻¹ • B k) hA' hB')
    have hWscale : ∑ k : Fin r, W (u₁⁻¹ • A k) (u₂⁻¹ • B k) =
        (u₁⁻¹ * u₂⁻¹) * ∑ k : Fin r, W (A k) (B k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hWscale] at hbd
    have hmul := mul_le_mul_of_nonneg_left hbd (mul_pos hu1 hu2).le
    have hcancel : (u₁ * u₂) * (u₁⁻¹ * u₂⁻¹) = 1 := by field_simp [hu1.ne', hu2.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    have hamgm : u₁ * u₂ ≤ (t₁ + t₂ + 2 * ε) / 2 := by
      have hsq : u₁ ^ 2 + u₂ ^ 2 = t₁ + t₂ + 2 * ε := by
        dsimp only [u₁, u₂]
        rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        ring
      nlinarith [sq_nonneg (u₁ - u₂)]
    calc ∑ k : Fin r, W (A k) (B k) ≤ u₁ * u₂ * C := hmul
      _ ≤ ((t₁ + t₂ + 2 * ε) / 2) * C := mul_le_mul_of_nonneg_right hamgm hC
      _ = (C / 2) * (t₁ + t₂ + 2 * ε) := by ring
  let E := selfAdjoint (Matrix m m ℂ) × selfAdjoint (Matrix n n ℂ)
  let sqPair (A : selfAdjoint (Matrix m m ℂ)) (B : selfAdjoint (Matrix n n ℂ)) : E :=
    (⟨A.1 * A.1, by rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_mul,
        show A.1ᴴ = A.1 from A.2]⟩,
     ⟨B.1 * B.1, by rw [selfAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_mul,
        show B.1ᴴ = B.1 from B.2]⟩)
  let s : Set E := {p | ∃ t₁ t₂ : ℝ,
    ((t₁ : ℂ) • (1 : Matrix m m ℂ) - p.1.1).PosDef ∧
    ((t₂ : ℂ) • (1 : Matrix n n ℂ) - p.2.1).PosDef ∧
    t₁ + t₂ < 2 / C}
  let gen : Set E := {p | ∃ A B, 1 ≤ W A B ∧ p = sqPair A B}
  let t : Set E := convexHull ℝ gen
  have hs_conv : Convex ℝ s := by
    rintro ⟨H₁, K₁⟩ ⟨a₁, b₁, ha1, hb1, hab1⟩ ⟨H₂, K₂⟩ ⟨a₂, b₂, ha2, hb2, hab2⟩ u v hu hv huv
    have hsum_lt : u * a₁ + v * a₂ + (u * b₁ + v * b₂) < 2 / C := by
      have hrew : u * a₁ + v * a₂ + (u * b₁ + v * b₂) = u * (a₁ + b₁) + v * (a₂ + b₂) := by ring
      rw [hrew]
      rcases eq_or_lt_of_le hu with rfl | hu'
      · have hv1 : v = 1 := by linarith
        subst hv1; linarith
      · rcases eq_or_lt_of_le hv with rfl | hv'
        · have hu1 : u = 1 := by linarith
          subst hu1; linarith
        · have h1 := mul_lt_mul_of_pos_left hab1 hu'
          have h2 := mul_lt_mul_of_pos_left hab2 hv'
          have h3 : u * (2 / C) + v * (2 / C) = 2 / C := by
            rw [← add_mul, huv, one_mul]
          linarith
    refine ⟨u * a₁ + v * a₂, u * b₁ + v * b₂, ?_, ?_, hsum_lt⟩
    · change (((u * a₁ + v * a₂ : ℝ) : ℂ) • (1 : Matrix m m ℂ) - (u • H₁ + v • H₂).1).PosDef
      have heq : ((u * a₁ + v * a₂ : ℝ) : ℂ) • (1 : Matrix m m ℂ) - (u • H₁ + v • H₂).1 =
          ((u : ℂ) • ((a₁ : ℂ) • 1 - H₁.1)) + ((v : ℂ) • ((a₂ : ℂ) • 1 - H₂.1)) := by
        rw [AddSubgroup.coe_add, selfAdjoint_coe_smul, selfAdjoint_coe_smul]
        push_cast; simp only [add_smul, smul_sub, smul_smul]; abel
      rw [heq]
      rcases eq_or_lt_of_le hu with rfl | hu'
      · have hv1 : v = 1 := by linarith
        subst hv1; simpa using ha2
      · rcases eq_or_lt_of_le hv with rfl | hv'
        · have hu1 : u = 1 := by linarith
          subst hu1; simpa using ha1
        · exact (ha1.smul (complex_ofReal_pos hu')).add (ha2.smul (complex_ofReal_pos hv'))
    · change (((u * b₁ + v * b₂ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (u • K₁ + v • K₂).1).PosDef
      have heq : ((u * b₁ + v * b₂ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (u • K₁ + v • K₂).1 =
          ((u : ℂ) • ((b₁ : ℂ) • 1 - K₁.1)) + ((v : ℂ) • ((b₂ : ℂ) • 1 - K₂.1)) := by
        rw [AddSubgroup.coe_add, selfAdjoint_coe_smul, selfAdjoint_coe_smul]
        push_cast; simp only [add_smul, smul_sub, smul_smul]; abel
      rw [heq]
      rcases eq_or_lt_of_le hu with rfl | hu'
      · have hv1 : v = 1 := by linarith
        subst hv1; simpa using hb2
      · rcases eq_or_lt_of_le hv with rfl | hv'
        · have hu1 : u = 1 := by linarith
          subst hu1; simpa using hb1
        · exact (hb1.smul (complex_ofReal_pos hu')).add (hb2.smul (complex_ofReal_pos hv'))
  have hs_open : IsOpen s := by
    have heq : s = ⋃ (p : {p : ℝ × ℝ // p.1 + p.2 < 2 / C}),
        ({H : selfAdjoint (Matrix m m ℂ) | ((p.1.1 : ℂ) • (1 : Matrix m m ℂ) - H.1).PosDef} ×ˢ
         {K : selfAdjoint (Matrix n n ℂ) | ((p.1.2 : ℂ) • (1 : Matrix n n ℂ) - K.1).PosDef}) := by
      ext ⟨H, K⟩
      simp only [s, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Prod.exists]
      constructor
      · rintro ⟨t₁, t₂, h1, h2, hlt⟩
        exact ⟨t₁, t₂, hlt, h1, h2⟩
      · rintro ⟨t₁, t₂, hlt, h1, h2⟩
        exact ⟨t₁, t₂, h1, h2, hlt⟩
    rw [heq]
    exact isOpen_iUnion fun p => (isOpen_posDef_sub_herm p.1.1).prod (isOpen_posDef_sub_herm p.1.2)
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro p ⟨t₁, t₂, ht₁, ht₂, hsumt⟩ hpt
    dsimp only [t] at hpt
    rw [_root_.convexHull_eq] at hpt
    rcases hpt with ⟨ι', S', w, z, hw0, hw1, hz, hpz⟩
    let e := S'.equivFin
    let r := S'.card
    have hw_nn (k : Fin r) : 0 ≤ w (e.symm k).1 := hw0 _ (e.symm k).2
    let A' (k : Fin r) : selfAdjoint (Matrix m m ℂ) :=
      √(w (e.symm k).1) • (Classical.choose (hz _ (e.symm k).2))
    let B' (k : Fin r) : selfAdjoint (Matrix n n ℂ) :=
      √(w (e.symm k).1) • (Classical.choose (Classical.choose_spec (hz _ (e.symm k).2)))
    have hAB_spec (k : Fin r) :
        1 ≤ W (Classical.choose (hz _ (e.symm k).2))
            (Classical.choose (Classical.choose_spec (hz _ (e.symm k).2))) ∧
        z (e.symm k).1 = sqPair (Classical.choose (hz _ (e.symm k).2))
            (Classical.choose (Classical.choose_spec (hz _ (e.symm k).2))) :=
      Classical.choose_spec (Classical.choose_spec (hz _ (e.symm k).2))
    have hW_ge : 1 ≤ ∑ k : Fin r, W (A' k) (B' k) := by
      calc (1 : ℝ) = ∑ i ∈ S', w i := hw1.symm
        _ = ∑ k : Fin r, w (e.symm k).1 := by
            rw [← Finset.sum_attach S' w]
            exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm
        _ ≤ ∑ k : Fin r, w (e.symm k).1 *
              W (Classical.choose (hz _ (e.symm k).2))
                (Classical.choose (Classical.choose_spec (hz _ (e.symm k).2))) :=
            sum_le_sum fun k _ => le_mul_of_one_le_right (hw_nn k) (hAB_spec k).1
        _ = ∑ k : Fin r, W (A' k) (B' k) := by
            refine sum_congr rfl fun k _ => ?_
            simp only [A', B', map_smul, LinearMap.smul_apply, smul_eq_mul]
            rw [← mul_assoc, Real.mul_self_sqrt (hw_nn k)]
    have hA_eq : ∑ k : Fin r, (A' k).1 * (A' k).1 = p.1.1 := by
      have hp1 : p.1 = ∑ i ∈ S', w i • (z i).1 := by
        have h := congrArg (LinearMap.fst ℝ (selfAdjoint (Matrix m m ℂ))
          (selfAdjoint (Matrix n n ℂ))) hpz.symm
        rw [Finset.centerMass, hw1, inv_one, one_smul, map_sum] at h
        simpa only [map_smul, LinearMap.fst_apply] using h
      rw [hp1, selfAdjoint_coe_sum, ← Finset.sum_coe_sort S']
      refine (Fintype.sum_equiv e.symm _ _ fun k => ?_).trans rfl
      rw [selfAdjoint_coe_smul, selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (hw_nn k)]
      exact congrArg (fun x : E => ((w (e.symm k).1 : ℝ) : ℂ) • x.1.1) (hAB_spec k).2.symm
    have hB_eq : ∑ k : Fin r, (B' k).1 * (B' k).1 = p.2.1 := by
      have hp2 : p.2 = ∑ i ∈ S', w i • (z i).2 := by
        have h := congrArg (LinearMap.snd ℝ (selfAdjoint (Matrix m m ℂ))
          (selfAdjoint (Matrix n n ℂ))) hpz.symm
        rw [Finset.centerMass, hw1, inv_one, one_smul, map_sum] at h
        simpa only [map_smul, LinearMap.snd_apply] using h
      rw [hp2, selfAdjoint_coe_sum, ← Finset.sum_coe_sort S']
      refine (Fintype.sum_equiv e.symm _ _ fun k => ?_).trans rfl
      rw [selfAdjoint_coe_smul, selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (hw_nn k)]
      exact congrArg (fun x : E => ((w (e.symm k).1 : ℝ) : ℂ) • x.2.1) (hAB_spec k).2.symm
    have hbd := hhom r A' B' t₁ t₂ (by rw [hA_eq, Matrix.le_iff]; exact ht₁.posSemidef)
      (by rw [hB_eq, Matrix.le_iff]; exact ht₂.posSemidef)
    have hlt : (C / 2) * (t₁ + t₂) < 1 := by
      have := mul_lt_mul_of_pos_left hsumt (by positivity : (0 : ℝ) < C / 2)
      have hc : (C / 2) * (2 / C) = 1 := by field_simp [hC_pos.ne']
      linarith
    linarith
  obtain ⟨f, u, hfs, hft⟩ :=
    geometric_hahn_banach_open hs_conv hs_open (convex_convexHull ℝ gen) hdisj
  let f₁ : selfAdjoint (Matrix m m ℂ) →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp (LinearMap.inl ℝ _ _)
  let f₂ : selfAdjoint (Matrix n n ℂ) →ₗ[ℝ] ℝ :=
    f.toLinearMap.comp (LinearMap.inr ℝ _ _)
  obtain ⟨R, hR_herm, hR_eq⟩ := exists_hermitian_trace_repr f₁
  obtain ⟨S, hS_herm, hS_eq⟩ := exists_hermitian_trace_repr f₂
  have hf_eq (H : selfAdjoint (Matrix m m ℂ)) (K : selfAdjoint (Matrix n n ℂ)) :
      f (H, K) = (R * H.1).trace.re + (S * K.1).trace.re := by
    have hp : (H, K) = (H, 0) + (0, K) := by ext <;> simp
    rw [hp, map_add]
    exact congrArg₂ (· + ·) (hR_eq H) (hS_eq K)
  have h0_mem : (0 : E) ∈ s := by
    refine ⟨1 / (2 * C), 1 / (2 * C), ?_, ?_, ?_⟩
    · simpa using Matrix.PosDef.one.smul
        (complex_ofReal_pos (by positivity : (0 : ℝ) < 1 / (2 * C)))
    · simpa using Matrix.PosDef.one.smul
        (complex_ofReal_pos (by positivity : (0 : ℝ) < 1 / (2 * C)))
    · have : 1 / (2 * C) + 1 / (2 * C) = 1 / C := by field_simp [hC_pos.ne']; ring
      rw [this]; exact div_lt_div_of_pos_right one_lt_two hC_pos
  have hu_pos : 0 < u := by
    have := hfs 0 h0_mem
    rwa [map_zero] at this
  have hR_psd : R.PosSemidef := by
    refine posSemidef_of_forall_trace_pureState_nonneg hR_herm fun v => ?_
    by_contra hlt
    push Not at hlt
    let P : selfAdjoint (Matrix m m ℂ) := ⟨pureState v, (posSemidef_pureState v).isHermitian⟩
    let lam : ℝ := (|u| + 1) / (-(R * pureState v).trace.re)
    have hlam : 0 < lam := div_pos (by positivity) (by linarith)
    have hmem : (-(lam • P), (0 : selfAdjoint (Matrix n n ℂ))) ∈ s := by
      refine ⟨1 / (2 * C), 1 / (2 * C), ?_, ?_, ?_⟩
      · have heq : ((1 / (2 * C) : ℝ) : ℂ) • (1 : Matrix m m ℂ) - (-(lam • P)).1 =
            ((1 / (2 * C) : ℝ) : ℂ) • 1 + ((lam : ℝ) : ℂ) • pureState v := by
          rw [AddSubgroup.coe_neg, selfAdjoint_coe_smul]
          dsimp only [P]; abel
        rw [heq]
        exact (Matrix.PosDef.one.smul (complex_ofReal_pos (by positivity))).add_posSemidef
          ((posSemidef_pureState v).smul (complex_ofReal_nonneg hlam.le))
      · simpa using Matrix.PosDef.one.smul
          (complex_ofReal_pos (by positivity : (0 : ℝ) < 1 / (2 * C)))
      · have : 1 / (2 * C) + 1 / (2 * C) = 1 / C := by field_simp [hC_pos.ne']; ring
        rw [this]; exact div_lt_div_of_pos_right one_lt_two hC_pos
    have hlt_u := hfs _ hmem
    rw [hf_eq] at hlt_u
    have hval : (R * (-(lam • P)).1).trace.re = |u| + 1 := by
      rw [AddSubgroup.coe_neg, selfAdjoint_coe_smul]
      dsimp only [P]
      rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
        Complex.neg_re, Complex.re_ofReal_mul]
      dsimp only [lam]
      have hne : (R * pureState v).trace.re ≠ 0 := hlt.ne
      field_simp [hne]
    simp only [ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
      add_zero, hval] at hlt_u
    linarith [le_abs_self u]
  have hS_psd : S.PosSemidef := by
    refine posSemidef_of_forall_trace_pureState_nonneg hS_herm fun v => ?_
    by_contra hlt
    push Not at hlt
    let P : selfAdjoint (Matrix n n ℂ) := ⟨pureState v, (posSemidef_pureState v).isHermitian⟩
    let lam : ℝ := (|u| + 1) / (-(S * pureState v).trace.re)
    have hlam : 0 < lam := div_pos (by positivity) (by linarith)
    have hmem : ((0 : selfAdjoint (Matrix m m ℂ)), -(lam • P)) ∈ s := by
      refine ⟨1 / (2 * C), 1 / (2 * C), ?_, ?_, ?_⟩
      · simpa using Matrix.PosDef.one.smul
          (complex_ofReal_pos (by positivity : (0 : ℝ) < 1 / (2 * C)))
      · have heq : ((1 / (2 * C) : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (-(lam • P)).1 =
            ((1 / (2 * C) : ℝ) : ℂ) • 1 + ((lam : ℝ) : ℂ) • pureState v := by
          rw [AddSubgroup.coe_neg, selfAdjoint_coe_smul]
          dsimp only [P]; abel
        rw [heq]
        exact (Matrix.PosDef.one.smul (complex_ofReal_pos (by positivity))).add_posSemidef
          ((posSemidef_pureState v).smul (complex_ofReal_nonneg hlam.le))
      · have : 1 / (2 * C) + 1 / (2 * C) = 1 / C := by field_simp [hC_pos.ne']; ring
        rw [this]; exact div_lt_div_of_pos_right one_lt_two hC_pos
    have hlt_u := hfs _ hmem
    rw [hf_eq] at hlt_u
    have hval : (S * (-(lam • P)).1).trace.re = |u| + 1 := by
      rw [AddSubgroup.coe_neg, selfAdjoint_coe_smul]
      dsimp only [P]
      rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
        Complex.neg_re, Complex.re_ofReal_mul]
      dsimp only [lam]
      have hne : (S * pureState v).trace.re ≠ 0 := hlt.ne
      field_simp [hne]
    simp only [ZeroMemClass.coe_zero, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re,
      zero_add, hval] at hlt_u
    linarith [le_abs_self u]
  let I_m : selfAdjoint (Matrix m m ℂ) := ⟨1, Matrix.isHermitian_one⟩
  let I_n : selfAdjoint (Matrix n n ℂ) := ⟨1, Matrix.isHermitian_one⟩
  have htr_bound : ∀ a b : ℝ, a + b < 2 / C → a * R.trace.re + b * S.trace.re ≤ u := by
    intro a b hab
    let δ : ℝ := (2 / C - (a + b)) / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hmem : (a • I_m, b • I_n) ∈ s := by
      refine ⟨a + δ, b + δ, ?_, ?_, by dsimp only [δ]; linarith⟩
      · have heq : ((a + δ : ℝ) : ℂ) • (1 : Matrix m m ℂ) - (a • I_m).1 =
            ((δ : ℝ) : ℂ) • 1 := by
          rw [selfAdjoint_coe_smul]; dsimp only [I_m]
          rw [← sub_smul, ← Complex.ofReal_sub, add_sub_cancel_left]
        rw [heq]; exact Matrix.PosDef.one.smul (complex_ofReal_pos hδ)
      · have heq : ((b + δ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (b • I_n).1 =
            ((δ : ℝ) : ℂ) • 1 := by
          rw [selfAdjoint_coe_smul]; dsimp only [I_n]
          rw [← sub_smul, ← Complex.ofReal_sub, add_sub_cancel_left]
        rw [heq]; exact Matrix.PosDef.one.smul (complex_ofReal_pos hδ)
    have hlt := hfs _ hmem
    rw [hf_eq] at hlt
    have h1 : (R * (a • I_m).1).trace.re = a * R.trace.re := by
      rw [selfAdjoint_coe_smul]; dsimp only [I_m]
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have h2 : (S * (b • I_n).1).trace.re = b * S.trace.re := by
      rw [selfAdjoint_coe_smul]; dsimp only [I_n]
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    linarith
  have htr_eq : R.trace.re = S.trace.re := by
    by_contra hne
    let d : ℝ := R.trace.re - S.trace.re
    have hd : d ≠ 0 := sub_ne_zero.mpr hne
    let lam : ℝ := (|u| + 1) / d
    have h1 := htr_bound lam (-lam) (by rw [add_neg_cancel]; positivity)
    have hcalc : lam * R.trace.re + (-lam) * S.trace.re = |u| + 1 := by
      have : lam * R.trace.re + (-lam) * S.trace.re = lam * d := by dsimp only [d]; ring
      rw [this]; dsimp only [lam]; field_simp [hd]
    linarith [le_abs_self u]
  have htr_le : R.trace.re ≤ (C / 2) * u := by
    have hlim : ∀ ε : ℝ, 0 < ε → (2 / C - ε) * R.trace.re ≤ u := fun ε hε => by
      have := htr_bound (2 / C - ε) 0 (by linarith)
      linarith
    have h2C : (2 / C) * R.trace.re ≤ u := by
      by_contra hlt
      push Not at hlt
      have hRnn : 0 ≤ R.trace.re := (Complex.nonneg_iff.mp hR_psd.trace_nonneg).1
      rcases eq_or_lt_of_le hRnn with h0 | hRpos
      · rw [← h0, mul_zero] at hlt; linarith
      · let ε : ℝ := ((2 / C) * R.trace.re - u) / (2 * R.trace.re)
        have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
        have hbd := hlim ε hε
        have hcalc : (2 / C - ε) * R.trace.re =
            (2 / C) * R.trace.re - ((2 / C) * R.trace.re - u) / 2 := by
          dsimp only [ε]; field_simp [hRpos.ne']
        linarith
    have := mul_le_mul_of_nonneg_left h2C (by positivity : (0 : ℝ) ≤ C / 2)
    have hc : (C / 2) * (2 / C) = 1 := by field_simp [hC_pos.ne']
    rwa [← mul_assoc, hc, one_mul] at this
  obtain ⟨A₀, B₀, hW₀⟩ : ∃ A B, W A B ≠ 0 := by
    push Not at hW0; exact hW0
  let A₁ : selfAdjoint (Matrix m m ℂ) := (W A₀ B₀)⁻¹ • A₀
  have hW₁ : W A₁ B₀ = 1 := by
    simp [A₁, map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hW₀]
  have hu_le : u ≤ (R * (A₁.1 * A₁.1)).trace.re + (S * (B₀.1 * B₀.1)).trace.re := by
    have hmem : sqPair A₁ B₀ ∈ t := subset_convexHull ℝ gen ⟨A₁, B₀, hW₁.ge, rfl⟩
    have := hft _ hmem
    rwa [hf_eq] at this
  have hR_tr_pos : 0 < R.trace.re := by
    have hRnn : 0 ≤ R.trace.re := (Complex.nonneg_iff.mp hR_psd.trace_nonneg).1
    rcases eq_or_lt_of_le hRnn with h0 | hpos
    · exfalso
      have hR0 : R = 0 := by
        have htr0 : R.trace = 0 :=
          Complex.ext h0.symm (Complex.nonneg_iff.mp hR_psd.trace_nonneg).2.symm
        have h1 := (hR_psd.trace_mul_eq_zero_iff Matrix.PosSemidef.one).mp (by simpa using htr0)
        simpa using h1
      have hS0 : S = 0 := by
        have htr0 : S.trace = 0 := Complex.ext (htr_eq.symm.trans h0.symm)
          (Complex.nonneg_iff.mp hS_psd.trace_nonneg).2.symm
        have h1 := (hS_psd.trace_mul_eq_zero_iff Matrix.PosSemidef.one).mp (by simpa using htr0)
        simpa using h1
      simp only [hR0, hS0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, add_zero] at hu_le
      linarith
    · exact hpos
  let ρ : Matrix m m ℂ := ((R.trace.re⁻¹ : ℝ) : ℂ) • R
  let σ : Matrix n n ℂ := ((S.trace.re⁻¹ : ℝ) : ℂ) • S
  have hρ_dens : IsDensityMatrix ρ := by
    refine ⟨hR_psd.smul (complex_ofReal_nonneg (by positivity)), ?_⟩
    have him : R.trace.im = 0 := (Complex.nonneg_iff.mp hR_psd.trace_nonneg).2.symm
    have htr : R.trace = (R.trace.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [Matrix.trace_smul, smul_eq_mul]
    calc ((R.trace.re⁻¹ : ℝ) : ℂ) * R.trace
        = ((R.trace.re⁻¹ : ℝ) : ℂ) * (R.trace.re : ℂ) := congrArg _ htr
      _ = ((R.trace.re⁻¹ * R.trace.re : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hR_tr_pos.ne', Complex.ofReal_one]
  have hσ_dens : IsDensityMatrix σ := by
    have hS_tr_pos : 0 < S.trace.re := htr_eq ▸ hR_tr_pos
    refine ⟨hS_psd.smul (complex_ofReal_nonneg (by positivity)), ?_⟩
    have him : S.trace.im = 0 := (Complex.nonneg_iff.mp hS_psd.trace_nonneg).2.symm
    have htr : S.trace = (S.trace.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [Matrix.trace_smul, smul_eq_mul]
    calc ((S.trace.re⁻¹ : ℝ) : ℂ) * S.trace
        = ((S.trace.re⁻¹ : ℝ) : ℂ) * (S.trace.re : ℂ) := congrArg _ htr
      _ = ((S.trace.re⁻¹ * S.trace.re : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hS_tr_pos.ne', Complex.ofReal_one]
  have hadd_bd : ∀ (A : selfAdjoint (Matrix m m ℂ)) (B : selfAdjoint (Matrix n n ℂ)),
      |W A B| ≤ (C / 2) * ((ρ * (A.1 * A.1)).trace.re + (σ * (B.1 * B.1)).trace.re) := by
    intro A B
    have htrA_nn : 0 ≤ (ρ * (A.1 * A.1)).trace.re := by
      have hA2 : (A.1 * A.1).PosSemidef := by
        have h := posSemidef_conjTranspose_mul_self A.1
        rwa [show A.1ᴴ = A.1 from A.2] at h
      exact (Complex.nonneg_iff.mp (hρ_dens.posSemidef.trace_mul_nonneg hA2)).1
    have htrB_nn : 0 ≤ (σ * (B.1 * B.1)).trace.re := by
      have hB2 : (B.1 * B.1).PosSemidef := by
        have h := posSemidef_conjTranspose_mul_self B.1
        rwa [show B.1ᴴ = B.1 from B.2] at h
      exact (Complex.nonneg_iff.mp (hσ_dens.posSemidef.trace_mul_nonneg hB2)).1
    by_cases hWab : W A B = 0
    · rw [hWab, abs_zero]; positivity
    · let sgn : ℝ := if 0 ≤ W A B then 1 else -1
      have hsgn_sq : sgn * sgn = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hpos_val : 0 < |W A B| := abs_pos.mpr hWab
      let r_sc : ℝ := (|W A B|)⁻¹
      let A' : selfAdjoint (Matrix m m ℂ) := (sgn * √r_sc) • A
      let B' : selfAdjoint (Matrix n n ℂ) := √r_sc • B
      have hW' : W A' B' = 1 := by
        simp only [A', B', map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hmul : √r_sc * (sgn * √r_sc * W A B) = (sgn * W A B) * r_sc := by
          have : √r_sc * √r_sc = r_sc := Real.mul_self_sqrt (by positivity)
          linear_combination (sgn * W A B) * this
        rw [hmul]
        have hsg : sgn * W A B = |W A B| := by
          dsimp only [sgn]
          split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · push Not at h; rw [neg_one_mul, abs_of_neg h]
        rw [hsg]; exact mul_inv_cancel₀ hpos_val.ne'
      have hmem : sqPair A' B' ∈ t := subset_convexHull ℝ gen ⟨A', B', hW'.ge, rfl⟩
      have hge := hft _ hmem
      rw [hf_eq] at hge
      have hA'sq : (R * (A'.1 * A'.1)).trace.re =
          r_sc * R.trace.re * (ρ * (A.1 * A.1)).trace.re := by
        have h1 : A'.1 * A'.1 = ((r_sc : ℝ) : ℂ) • (A.1 * A.1) := by
          rw [selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            ← Complex.ofReal_mul]
          congr 2
          have : √r_sc * √r_sc = r_sc := Real.mul_self_sqrt (by positivity)
          calc sgn * √r_sc * (sgn * √r_sc) = (sgn * sgn) * (√r_sc * √r_sc) := by ring
            _ = r_sc := by rw [hsgn_sq, this, one_mul]
        rw [h1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        dsimp only [ρ]
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        field_simp [hR_tr_pos.ne']
      have hB'sq : (S * (B'.1 * B'.1)).trace.re =
          r_sc * R.trace.re * (σ * (B.1 * B.1)).trace.re := by
        have h1 : B'.1 * B'.1 = ((r_sc : ℝ) : ℂ) • (B.1 * B.1) := by
          rw [selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
        rw [h1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        dsimp only [σ]
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← htr_eq]
        field_simp [hR_tr_pos.ne']
      rw [hA'sq, hB'sq] at hge
      have hge2 : u ≤ r_sc * ((C / 2) * u) *
          ((ρ * (A.1 * A.1)).trace.re + (σ * (B.1 * B.1)).trace.re) := by
        calc u ≤ r_sc * R.trace.re *
              ((ρ * (A.1 * A.1)).trace.re + (σ * (B.1 * B.1)).trace.re) := by linarith
          _ ≤ r_sc * ((C / 2) * u) *
              ((ρ * (A.1 * A.1)).trace.re + (σ * (B.1 * B.1)).trace.re) := by gcongr
      have hcancel_u : 1 ≤ r_sc * (C / 2) *
          ((ρ * (A.1 * A.1)).trace.re + (σ * (B.1 * B.1)).trace.re) := by
        have : u * 1 ≤ u * (r_sc * (C / 2) *
            ((ρ * (A.1 * A.1)).trace.re + (σ * (B.1 * B.1)).trace.re)) := by linarith
        exact le_of_mul_le_mul_left this hu_pos
      have := mul_le_mul_of_nonneg_left hcancel_u hpos_val.le
      dsimp only [r_sc] at this
      have hc : |W A B| * |W A B|⁻¹ = 1 := mul_inv_cancel₀ hpos_val.ne'
      linarith [show |W A B| * (|W A B|⁻¹ * (C / 2) *
          ((ρ * (A.1 * A.1)).trace.re + (σ * (B.1 * B.1)).trace.re)) =
          (C / 2) * ((ρ * (A.1 * A.1)).trace.re + (σ * (B.1 * B.1)).trace.re) by
        rw [← mul_assoc, ← mul_assoc, hc, one_mul]]
  refine ⟨ρ, σ, hρ_dens, hσ_dens, fun A B => ?_⟩
  set a : ℝ := (ρ * (A.1 * A.1)).trace.re
  set b : ℝ := (σ * (B.1 * B.1)).trace.re
  have ha : 0 ≤ a := by
    have hA2 : (A.1 * A.1).PosSemidef := by
      have h := posSemidef_conjTranspose_mul_self A.1
      rwa [show A.1ᴴ = A.1 from A.2] at h
    exact (Complex.nonneg_iff.mp (hρ_dens.posSemidef.trace_mul_nonneg hA2)).1
  have hb : 0 ≤ b := by
    have hB2 : (B.1 * B.1).PosSemidef := by
      have h := posSemidef_conjTranspose_mul_self B.1
      rwa [show B.1ᴴ = B.1 from B.2] at h
    exact (Complex.nonneg_iff.mp (hσ_dens.posSemidef.trace_mul_nonneg hB2)).1
  have hscaled : ∀ lam : ℝ, 0 < lam → |W A B| ≤ (C / 2) * (lam ^ 2 * a + lam⁻¹ ^ 2 * b) := by
    intro lam hlam
    have h := hadd_bd (lam • A) (lam⁻¹ • B)
    have hW : W (lam • A) (lam⁻¹ • B) = W A B := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hlam.ne', one_mul]
    have hA' : (ρ * ((lam • A).1 * (lam • A).1)).trace.re = lam ^ 2 * a := by
      have h1 : (lam • A).1 * (lam • A).1 = ((lam ^ 2 : ℝ) : ℂ) • (A.1 * A.1) := by
        rw [selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← Complex.ofReal_mul, sq]
      rw [h1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have hB' : (σ * ((lam⁻¹ • B).1 * (lam⁻¹ • B).1)).trace.re = lam⁻¹ ^ 2 * b := by
      have h1 : (lam⁻¹ • B).1 * (lam⁻¹ • B).1 = ((lam⁻¹ ^ 2 : ℝ) : ℂ) • (B.1 * B.1) := by
        rw [selfAdjoint_coe_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← Complex.ofReal_mul, sq]
      rw [h1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rwa [hW, hA', hB'] at h
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · rw [← ha0, Real.sqrt_zero, mul_zero, zero_mul]
    by_contra hpos
    push Not at hpos
    let lam : ℝ := √((C * b + 1) / |W A B|)
    have hlam : 0 < lam := Real.sqrt_pos.mpr (by positivity)
    have hbd := hscaled lam hlam
    rw [← ha0, mul_zero, zero_add, inv_pow, Real.sq_sqrt (by positivity)] at hbd
    have hcalc : (C / 2) * (((C * b + 1) / |W A B|)⁻¹ * b) =
        |W A B| * (C * b / (2 * (C * b + 1))) := by
      have hcb : C * b + 1 ≠ 0 := by positivity
      field_simp [hpos.ne', hcb]
    rw [hcalc] at hbd
    have hlt1 : C * b / (2 * (C * b + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    nlinarith
  · rcases eq_or_lt_of_le hb with hb0 | hb_pos
    · rw [← hb0, Real.sqrt_zero, mul_zero]
      by_contra hpos
      push Not at hpos
      let lam : ℝ := (√((C * a + 1) / |W A B|))⁻¹
      have hlam : 0 < lam := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
      have hbd := hscaled lam hlam
      rw [← hb0, mul_zero, add_zero] at hbd
      have hlsq : lam ^ 2 = |W A B| / (C * a + 1) := by
        dsimp only [lam]
        rw [inv_pow, Real.sq_sqrt (by positivity), inv_div]
      rw [hlsq] at hbd
      have hcalc : (C / 2) * (|W A B| / (C * a + 1) * a) =
          |W A B| * (C * a / (2 * (C * a + 1))) := by
        have hca : C * a + 1 ≠ 0 := by positivity
        field_simp [hca]
      rw [hcalc] at hbd
      have hlt1 : C * a / (2 * (C * a + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith
      nlinarith
    · let lam : ℝ := √(√b / √a)
      have hlam : 0 < lam := Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hb_pos)
        (Real.sqrt_pos.mpr ha_pos))
      have hbd := hscaled lam hlam
      have hsq1 : lam ^ 2 * a = √a * √b := by
        have hna : √a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        calc lam ^ 2 * a
            = (√b / √a) * (√a * √a) := by
              dsimp only [lam]
              rw [Real.sq_sqrt (by positivity), Real.mul_self_sqrt ha]
          _ = √a * √b := by field_simp [hna]
      have hsq2 : lam⁻¹ ^ 2 * b = √a * √b := by
        have hnb : √b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
        calc lam⁻¹ ^ 2 * b
            = (√a / √b) * (√b * √b) := by
              dsimp only [lam]
              rw [inv_pow, Real.sq_sqrt (by positivity), inv_div, Real.mul_self_sqrt hb]
          _ = √a * √b := by field_simp [hnb]
      rw [hsq1, hsq2] at hbd
      linarith

end StateExtraction

end Cslib.Analysis.Grothendieck
