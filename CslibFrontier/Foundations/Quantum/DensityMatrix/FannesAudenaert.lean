/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.LinearAlgebra.Lagrange

/-!
# Spectral perturbation, Fannes–Audenaert continuity, and quantum Pinsker inequality

This module establishes fundamental spectral and quantum information inequalities for finite-
dimensional Hermitian matrices and density operators:

* **Weyl monotonicity** (`eigenvalues₀_mono`): Loewner order `A ≤ B` implies `λ_k(A) ≤ λ_k(B)`
  for decreasingly ordered eigenvalues of Hermitian matrices.
* **Mirsky `L₁` perturbation bound** (`sum_abs_eigenvalues₀_sub_le_traceNorm`):
  `∑ k, |λ_k(A) - λ_k(B)| ≤ ‖A - B‖_Tr`.
* **Classical Fannes–Audenaert continuity** (`abs_entropy_sub_le`): sharp continuity of Shannon
  entropy in statistical distance.
* **Quantum Fannes–Audenaert continuity** (`abs_vonNeumannEntropy_sub_le`,
  `abs_vonNeumannEntropy_sub_le_sqrt_sharp`, `abs_vonNeumannEntropy_sub_le_sqrt`): sharp and
  square-root continuity bounds for von Neumann entropy in trace distance.
* **Quantum Pinsker inequality** (`half_traceNorm_sq_le_relativeEntropyReal`):
  `(1 / 2) ‖ρ - σ‖_Tr² ≤ S(ρ ‖ σ)` for density matrices, proved via measurement data processing
  and classical Pinsker.
* **Block-diagonal trace norm additivity** (`traceNorm_blockDiag_eq_sum`): the trace norm of a
  block-diagonal matrix equals the sum of the trace norms of its diagonal blocks.

## Main results

* `CslibFrontier.Quantum.eigenvalues₀_mono`: Weyl eigenvalue monotonicity.
* `CslibFrontier.Quantum.sum_eigenvalues₀_eq_trace_re`: trace equals sum of ordered eigenvalues.
* `CslibFrontier.Quantum.sum_abs_eigenvalues₀_sub_le_traceNorm`: Mirsky `L₁` perturbation bound.
* `CslibFrontier.Quantum.binEntropy_div_log_two_le_two_mul_sqrt`: binary entropy upper bound
  `h₂(x) / ln 2 ≤ 2 √x`.
* `CslibFrontier.Quantum.binEntropy_mono_on_Icc_half`: monotonicity of `Real.binEntropy` on
  `[0, 1 / 2]`.
* `CslibFrontier.Quantum.abs_entropy_sub_le`: classical Fannes–Audenaert inequality.
* `CslibFrontier.Quantum.abs_vonNeumannEntropy_sub_le`: sharp quantum Fannes–Audenaert inequality.
* `CslibFrontier.Quantum.abs_vonNeumannEntropy_sub_le_sqrt_sharp`: square-root quantum continuity
  bound.
* `CslibFrontier.Quantum.abs_vonNeumannEntropy_sub_le_sqrt`: simplified square-root continuity
  bound.
* `CslibFrontier.Quantum.half_traceNorm_sq_le_relativeEntropyReal`: quantum Pinsker inequality.
* `CslibFrontier.Quantum.traceNorm_blockDiag_eq_sum`: block-diagonal trace norm additivity.
-/

public section

namespace CslibFrontier.Quantum

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder ComplexOrder Kronecker

section QuantumInfoInequalities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Weyl monotonicity** for Hermitian matrices: if `A ≤ B` in the Loewner order, then their
decreasingly ordered eigenvalues satisfy `λ_k(A) ≤ λ_k(B)` for every `k`. -/
theorem eigenvalues₀_mono {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : A ≤ B) (k : Fin (Fintype.card ι)) : hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  let d := Fintype.card ι
  let hAsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hBsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  let eA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι) :=
    hAsym.eigenvectorBasis finrank_euclideanSpace
  let eB : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι) :=
    hBsym.eigenvectorBasis finrank_euclideanSpace
  have hAeig : ∀ i : Fin d, toEuclideanLin A (eA i) = ((hA.eigenvalues₀ i : ℝ) : ℂ) • eA i :=
    fun i => by simp [eA, IsHermitian.eigenvalues₀]
  have hBeig : ∀ j : Fin d, toEuclideanLin B (eB j) = ((hB.eigenvalues₀ j : ℝ) : ℂ) • eB j :=
    fun j => by simp [eB, IsHermitian.eigenvalues₀]
  let sA : Finset (Fin d) := Finset.univ.filter fun i : Fin d => i ≤ k
  let sB : Finset (Fin d) := Finset.univ.filter fun j : Fin d => k ≤ j
  have hsA_card : sA.card = k.val + 1 := by
    have h1 : sA = Finset.Iic k := by ext i; simp [sA]
    rw [h1, Fin.card_Iic]
  have hsB_card : sB.card = d - k.val := by
    have h1 : sB = Finset.Ici k := by ext j; simp [sB]
    rw [h1, Fin.card_Ici]
  let U : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (eA '' (sA : Set (Fin d)))
  let W : Submodule ℂ (EuclideanSpace ℂ ι) := Submodule.span ℂ (eB '' (sB : Set (Fin d)))
  have hU_dim : Module.finrank ℂ U = sA.card := by
    have hrange : Set.range (fun i : sA => eA i.1) = eA '' (sA : Set (Fin d)) := by
      ext y; simp
    have hU_eq : U = Submodule.span ℂ (Set.range fun i : sA => eA i.1) :=
      congrArg (Submodule.span ℂ) hrange.symm
    have hli : LinearIndependent ℂ (fun i : sA => eA i.1) :=
      eA.toBasis.linearIndependent.comp (fun i : sA => i.1) Subtype.val_injective
    have hdim := finrank_span_eq_card hli
    have hcongr := congrArg (fun S : Submodule ℂ (EuclideanSpace ℂ ι) => Module.finrank ℂ S) hU_eq
    simpa [Fintype.card_coe] using hcongr.trans hdim
  have hW_dim : Module.finrank ℂ W = sB.card := by
    have hrange : Set.range (fun j : sB => eB j.1) = eB '' (sB : Set (Fin d)) := by
      ext y; simp
    have hW_eq : W = Submodule.span ℂ (Set.range fun j : sB => eB j.1) :=
      congrArg (Submodule.span ℂ) hrange.symm
    have hli : LinearIndependent ℂ (fun j : sB => eB j.1) :=
      eB.toBasis.linearIndependent.comp (fun j : sB => j.1) Subtype.val_injective
    have hdim := finrank_span_eq_card hli
    have hcongr := congrArg (fun S : Submodule ℂ (EuclideanSpace ℂ ι) => Module.finrank ℂ S) hW_eq
    simpa [Fintype.card_coe] using hcongr.trans hdim
  have hinf_pos : 0 < Module.finrank ℂ ↥(U ⊓ W) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hle : Module.finrank ℂ ↥(U ⊔ W) ≤ d := by
      simpa [d, finrank_euclideanSpace] using Submodule.finrank_le (U ⊔ W)
    have hklt : k.val < d := k.isLt
    omega
  have hinf_ne : (U ⊓ W : Submodule ℂ (EuclideanSpace ℂ ι)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨x, hxUW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
  have hxU : x ∈ U := hxUW.1
  have hxW : x ∈ W := hxUW.2
  have hinner_quad : ∀ (M : Matrix ι ι ℂ),
      inner ℂ x (toEuclideanLin M x) = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
    intro M
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hquad_basis : ∀ (M : Matrix ι ι ℂ) (e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ ι))
      (lam : Fin d → ℝ),
      (∀ i, toEuclideanLin M (e i) = ((lam i : ℝ) : ℂ) • e i) →
      (inner ℂ x (toEuclideanLin M x)).re = ∑ i : Fin d, lam i * ‖inner ℂ (e i) x‖ ^ 2 := by
    intro M e lam heig
    have hx_eq : x = ∑ i : Fin d, inner ℂ (e i) x • e i := (e.sum_repr' x).symm
    have hMx : toEuclideanLin M x =
        ∑ j : Fin d, (inner ℂ (e j) x * ((lam j : ℝ) : ℂ)) • e j := by
      conv_lhs => rw [hx_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, heig j, smul_smul]
    have hfull : inner ℂ x (toEuclideanLin M x) =
        ∑ i : Fin d, ((lam i : ℝ) : ℂ) * ((‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
      have hstart : inner ℂ x (toEuclideanLin M x) =
          inner ℂ (∑ i : Fin d, inner ℂ (e i) x • e i)
            (∑ j : Fin d, (inner ℂ (e j) x * ((lam j : ℝ) : ℂ)) • e j) := by
        rw [← hx_eq, ← hMx]
      rw [hstart]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · have hunit : inner ℂ (e i) (e i) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
        rw [inner_smul_left, inner_smul_right, hunit, mul_one]
        have hsq : star (inner ℂ (e i) x) * inner ℂ (e i) x =
            ((‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hst : (starRingEnd ℂ) (inner ℂ (e i) x) = star (inner ℂ (e i) x) := rfl
        rw [hst]
        calc star (inner ℂ (e i) x) * (inner ℂ (e i) x * ((lam i : ℝ) : ℂ))
            = ((lam i : ℝ) : ℂ) * (star (inner ℂ (e i) x) * inner ℂ (e i) x) := by ring
          _ = ((lam i : ℝ) : ℂ) * ((‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
      · intro j _ hji
        rw [inner_smul_left, inner_smul_right, e.orthonormal.2 (Ne.symm hji), mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hfull, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hxA_zero : ∀ i : Fin d, i ∉ sA → inner ℂ (eA i) x = 0 := by
    intro i hi
    refine Submodule.span_induction (p := fun y _ => inner ℂ (eA i) y = 0) ?_ ?_ ?_ ?_ hxU
    · rintro y ⟨j, hj, rfl⟩
      have hne : i ≠ j := fun h => hi (h ▸ hj)
      exact eA.orthonormal.2 hne
    · exact inner_zero_right _
    · intro u v _ _ hu hv; rw [inner_add_right, hu, hv, add_zero]
    · intro c u _ hu; rw [inner_smul_right, hu, mul_zero]
  have hxB_zero : ∀ j : Fin d, j ∉ sB → inner ℂ (eB j) x = 0 := by
    intro j hj
    refine Submodule.span_induction (p := fun y _ => inner ℂ (eB j) y = 0) ?_ ?_ ?_ ?_ hxW
    · rintro y ⟨i, hi, rfl⟩
      have hne : j ≠ i := fun h => hj (h ▸ hi)
      exact eB.orthonormal.2 hne
    · exact inner_zero_right _
    · intro u v _ _ hu hv; rw [inner_add_right, hu, hv, add_zero]
    · intro c u _ hu; rw [inner_smul_right, hu, mul_zero]
  have hlo : hA.eigenvalues₀ k * ‖x‖ ^ 2 ≤ (inner ℂ x (toEuclideanLin A x)).re := by
    rw [hquad_basis A eA hA.eigenvalues₀ hAeig, ← eA.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ sA
    · have hik : i ≤ k := (Finset.mem_filter.mp hi).2
      exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hik) (sq_nonneg _)
    · rw [hxA_zero i hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hhi : (inner ℂ x (toEuclideanLin B x)).re ≤ hB.eigenvalues₀ k * ‖x‖ ^ 2 := by
    rw [hquad_basis B eB hB.eigenvalues₀ hBeig, ← eB.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ sB
    · have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
      exact mul_le_mul_of_nonneg_right (hB.eigenvalues₀_antitone hkj) (sq_nonneg _)
    · rw [hxB_zero j hj, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  have hAB_quad : (inner ℂ x (toEuclideanLin A x)).re ≤ (inner ℂ x (toEuclideanLin B x)).re := by
    have hpsd := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg x.ofLp
    have hre := (Complex.nonneg_iff.mp hpsd).1
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re] at hre
    rw [hinner_quad A, hinner_quad B]
    linarith
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  exact le_of_mul_le_mul_right (hlo.trans (hAB_quad.trans hhi)) hnorm_pos

/-- Sum of `eigenvalues₀` equals the real part of the trace for any Hermitian matrix. -/
theorem sum_eigenvalues₀_eq_trace_re {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∑ k : Fin (Fintype.card ι), hA.eigenvalues₀ k = A.trace.re := by
  have h1 : ∑ i : ι, hA.eigenvalues i = A.trace.re := by
    have htr := hA.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  rw [← h1]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine Fintype.sum_equiv e _ _ fun k => ?_
  dsimp only [e]
  simp only [IsHermitian.eigenvalues, Equiv.symm_apply_apply]

/-- **Mirsky `L₁` eigenvalue perturbation bound**: for any Hermitian matrices `A, B`,
`∑ k, |λ_k(A) - λ_k(B)| ≤ ‖A - B‖_Tr`. -/
theorem sum_abs_eigenvalues₀_sub_le_traceNorm {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ k : Fin (Fintype.card ι), |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ (A - B).traceNorm := by
  have hH : (A - B).IsHermitian := hA.sub hB
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let P : Matrix ι ι ℂ := U * diagonal (fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  let Q : Matrix ι ι ℂ := U * diagonal (fun i => ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ)) * Uᴴ
  have hP_psd : P.PosSemidef := by
    have hd : (diagonal (fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ))).PosSemidef :=
      PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
    exact hd.mul_mul_conjTranspose_same U
  have hQ_psd : Q.PosSemidef := by
    have hd : (diagonal (fun i => ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ))).PosSemidef :=
      PosSemidef.diagonal fun i => Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
    exact hd.mul_mul_conjTranspose_same U
  have hPQ_eq : P - Q = A - B := by
    have hspec : A - B = U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      have hs := hH.spectral_theorem
      have hdiag : diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
          diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
        congr 1
      rw [hdiag, Unitary.conjStarAlgAut_apply] at hs
      simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using hs
    rw [hspec]
    calc P - Q
        = U * (diagonal (fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ)) -
            diagonal (fun i => ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ))) * Uᴴ := by
          simp only [P, Q, Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.sub_apply, diagonal_apply]
          split_ifs
          · rw [← Complex.ofReal_sub]; congr 1
            rcases le_total (hH.eigenvalues i) 0 with hle | hge
            · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
            · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
          · simp
  let M : Matrix ι ι ℂ := B + P
  have hM_eq : M = A + Q := by
    dsimp only [M]
    apply eq_add_of_sub_eq'
    calc B + P - A = P - (A - B) := by abel
      _ = P - (P - Q) := by rw [← hPQ_eq]
      _ = Q := by abel
  have hM : M.IsHermitian := hB.add hP_psd.isHermitian
  have hAM : A ≤ M := by
    rw [Matrix.le_iff, hM_eq, add_sub_cancel_left]; exact hQ_psd
  have hBM : B ≤ M := by
    rw [Matrix.le_iff]; dsimp only [M]; rw [add_sub_cancel_left]; exact hP_psd
  have hmax_le : ∀ k, max (hA.eigenvalues₀ k) (hB.eigenvalues₀ k) ≤ hM.eigenvalues₀ k := fun k =>
    max_le (eigenvalues₀_mono hA hM hAM k) (eigenvalues₀_mono hB hM hBM k)
  have habs_eq : ∀ a b : ℝ, |a - b| = 2 * max a b - a - b := fun a b => by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring
  have hU_unit : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hP_tr : P.trace.re = ∑ i : ι, max (hH.eigenvalues i) 0 := by
    have h1 : P.trace = (diagonal (fun i => ((max (hH.eigenvalues i) 0 : ℝ) : ℂ))).trace := by
      dsimp only [P]
      rw [trace_mul_comm, ← Matrix.mul_assoc, hU_unit, Matrix.one_mul]
    rw [h1, trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
  have hQ_tr : Q.trace.re = ∑ i : ι, max (-hH.eigenvalues i) 0 := by
    have h1 : Q.trace = (diagonal (fun i => ((max (-hH.eigenvalues i) 0 : ℝ) : ℂ))).trace := by
      dsimp only [Q]
      rw [trace_mul_comm, ← Matrix.mul_assoc, hU_unit, Matrix.one_mul]
    rw [h1, trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
  have htr_M : 2 * M.trace.re - A.trace.re - B.trace.re = P.trace.re + Q.trace.re := by
    have h1 : M.trace.re = B.trace.re + P.trace.re := by simp [M, trace_add]
    have h2 : M.trace.re = A.trace.re + Q.trace.re := by rw [hM_eq]; simp [trace_add]
    linarith
  calc ∑ k : Fin (Fintype.card ι), |hA.eigenvalues₀ k - hB.eigenvalues₀ k|
      = 2 * (∑ k, max (hA.eigenvalues₀ k) (hB.eigenvalues₀ k)) -
          (∑ k, hA.eigenvalues₀ k) - (∑ k, hB.eigenvalues₀ k) := by
        simp_rw [habs_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (∑ k, hM.eigenvalues₀ k) - A.trace.re - B.trace.re := by
        rw [sum_eigenvalues₀_eq_trace_re hA, sum_eigenvalues₀_eq_trace_re hB]
        have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (Fintype.card ι))))
          fun k _ => hmax_le k
        linarith
    _ = P.trace.re + Q.trace.re := by
        rw [sum_eigenvalues₀_eq_trace_re hM, htr_M]
    _ = ∑ i : ι, (max (hH.eigenvalues i) 0 + max (-hH.eigenvalues i) 0) := by
        rw [hP_tr, hQ_tr, ← Finset.sum_add_distrib]
    _ = ∑ i : ι, |hH.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases le_total (hH.eigenvalues i) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    _ = (A - B).traceNorm := hH.traceNorm_eq_sum_abs_eigenvalues.symm

/-- Elementary binary entropy bound `h₂(x) / ln 2 ≤ 2 √x` for all `x ∈ [0, 1]`. -/
theorem binEntropy_div_log_two_le_two_mul_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.binEntropy x / Real.log 2 ≤ 2 * Real.sqrt x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : x = 0
  · subst h0; simp [Real.binEntropy_zero]
  by_cases h1 : x = 1
  · subst h1; simp [Real.binEntropy_one]
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
  have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 h1
  have h1mx_pos : 0 < 1 - x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_inv_x : Real.log (1 / x) ≤ 1 / Real.sqrt x + (2 * Real.log 2 - 2) := by
    have hsplit : 1 / x = (2 : ℝ) ^ 2 * (1 / (2 * Real.sqrt x)) ^ 2 := by
      have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
      field_simp [hx_pos.ne', hsqrt_pos.ne']
      linarith
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt x))
    rw [hsplit, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    have h2 : 2 * (1 / (2 * Real.sqrt x) - 1) = 1 / Real.sqrt x - 2 := by
      field_simp [hsqrt_pos.ne']
    linarith
  have hterm1 : Real.negMulLog x ≤ Real.sqrt x + (2 * Real.log 2 - 2) * x := by
    have heq : Real.negMulLog x = x * Real.log (1 / x) := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    rw [heq]
    calc x * Real.log (1 / x)
        ≤ x * (1 / Real.sqrt x + (2 * Real.log 2 - 2)) :=
          mul_le_mul_of_nonneg_left hlog_inv_x hx0
      _ = Real.sqrt x + (2 * Real.log 2 - 2) * x := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
          field_simp [hsqrt_pos.ne']; linarith
  have hterm2 : Real.negMulLog (1 - x) ≤ x := by
    have heq : Real.negMulLog (1 - x) = (1 - x) * Real.log (1 / (1 - x)) := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    rw [heq]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (1 - x))
    calc (1 - x) * Real.log (1 / (1 - x))
        ≤ (1 - x) * (1 / (1 - x) - 1) := mul_le_mul_of_nonneg_left hlog h1mx_pos.le
      _ = x := by field_simp [h1mx_pos.ne']; ring
  have h2log2_ge1 : 1 ≤ 2 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hx_le_sqrt : x ≤ Real.sqrt x := by
    have hle1 : Real.sqrt x ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
    calc x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0).symm
      _ ≤ Real.sqrt x * 1 := mul_le_mul_of_nonneg_left hle1 hsqrt_pos.le
      _ = Real.sqrt x := mul_one _
  have hbin : Real.binEntropy x ≤ 2 * Real.log 2 * Real.sqrt x := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hlin : (2 * Real.log 2 - 1) * x ≤ (2 * Real.log 2 - 1) * Real.sqrt x :=
      mul_le_mul_of_nonneg_left hx_le_sqrt (by linarith)
    linarith
  rw [div_le_iff₀ hlog2_pos]
  linarith

/-- Binary entropy is monotonically nondecreasing on `[0, 1 / 2]`. -/
theorem binEntropy_mono_on_Icc_half {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hTh : T ≤ 1 / 2) :
    Real.binEntropy t ≤ Real.binEntropy T := by
  by_cases hteq : t = 1 / 2
  · have hTeq : T = 1 / 2 := by linarith
    rw [hteq, hTeq]
  have ht_lt : t < 1 / 2 := lt_of_le_of_ne (htT.trans hTh) hteq
  have hden : 0 < 1 - 2 * t := by linarith
  let α : ℝ := (1 - t - T) / (1 - 2 * t)
  let β : ℝ := (T - t) / (1 - 2 * t)
  have hα : 0 ≤ α := div_nonneg (by linarith) hden.le
  have hβ : 0 ≤ β := div_nonneg (by linarith) hden.le
  have hαβ : α + β = 1 := by
    dsimp only [α, β]; rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
  have hcomb : α • t + β • (1 - t) = T := by
    simp only [smul_eq_mul, α, β]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hden.ne']; ring
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.binEntropy := by
    have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
      Real.concaveOn_negMulLog.subset (fun _ hx => hx.1) (convex_Icc 0 1)
    have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => Real.negMulLog (1 - p)) := by
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
      dsimp only
      have harg : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
        simp only [smul_eq_mul]; nlinarith
      rw [harg]
      exact Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (by linarith [hx.2]))
        (Set.mem_Ici.mpr (by linarith [hy.2])) ha hb hab
    have heq : Real.binEntropy = fun p => Real.negMulLog p + Real.negMulLog (1 - p) := by
      funext p; exact Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p
    rw [heq]
    exact h1.add h2
  have hineq := hconc.2 (x := t) (y := 1 - t) ⟨ht0, by linarith⟩ ⟨by linarith, by linarith⟩
    hα hβ hαβ
  rw [hcomb, Real.binEntropy_one_sub] at hineq
  simp only [smul_eq_mul] at hineq
  have h1 : α * Real.binEntropy t + β * Real.binEntropy t = Real.binEntropy t := by
    rw [← add_mul, hαβ, one_mul]
  linarith

/-- Classical Fannes–Audenaert / Fano continuity of Shannon entropy via maximal coupling:
for any two `PMF`s on a finite type `α`,
`|H(p) - H(q)| ≤ h₂(d_TV(p, q)) / ln 2 + d_TV(p, q) · log₂(|α| - 1)`. -/
theorem abs_entropy_sub_le {α : Type*} [Fintype α] (p q : PMF α) :
    |entropy p - entropy q| ≤
      Real.binEntropy (dist p q) / Real.log 2 +
        dist p q * Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
  classical
  have hone_dir : ∀ (μ ν : PMF α),
      entropy ν - entropy μ ≤
        Real.binEntropy (dist μ ν) / Real.log 2 +
          dist μ ν * Real.logb 2 ((Fintype.card α : ℝ) - 1) := by
    intro μ ν
    by_cases hdist0 : dist μ ν = 0
    · have hEq : μ = ν := dist_eq_zero.mp hdist0
      subst hEq
      simp [Real.binEntropy_zero]
    have ht_pos : 0 < dist μ ν := lt_of_le_of_ne dist_nonneg (Ne.symm hdist0)
    set t := dist μ ν
    have hsum_pos1 : ∑ a : α, max ((μ a).toReal - (ν a).toReal) 0 = t := by
      have h1 := dist_eq_sum_filter_lt μ ν
      rw [show t = dist μ ν from rfl, h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hlt : (ν a).toReal < (μ a).toReal
      · simp [hlt, max_eq_left (by linarith : (0 : ℝ) ≤ (μ a).toReal - (ν a).toReal)]
      · simp [hlt, max_eq_right (by linarith : (μ a).toReal - (ν a).toReal ≤ 0)]
    have hsum_pos2 : ∑ b : α, max ((ν b).toReal - (μ b).toReal) 0 = t := by
      have h1 := dist_eq_sum_filter_lt ν μ
      rw [show t = dist ν μ from dist_comm μ ν, h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hlt : (μ b).toReal < (ν b).toReal
      · simp [hlt, max_eq_left (by linarith : (0 : ℝ) ≤ (ν b).toReal - (μ b).toReal)]
      · simp [hlt, max_eq_right (by linarith : (ν b).toReal - (μ b).toReal ≤ 0)]
    let f : α × α → ℝ := fun z =>
      (if z.1 = z.2 then min (μ z.1).toReal (ν z.1).toReal else 0) +
        max ((μ z.1).toReal - (ν z.1).toReal) 0 * max ((ν z.2).toReal - (μ z.2).toReal) 0 / t
    have hf_nn : ∀ z, 0 ≤ f z := fun z => by
      dsimp only [f]
      have h1 : 0 ≤ if z.1 = z.2 then min (μ z.1).toReal (ν z.1).toReal else 0 := by
        split_ifs
        · exact le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        · exact le_rfl
      have h2 : 0 ≤ max ((μ z.1).toReal - (ν z.1).toReal) 0 *
          max ((ν z.2).toReal - (μ z.2).toReal) 0 / t :=
        div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) ht_pos.le
      linarith
    have hmarg1 : ∀ a : α, ∑ b : α, f (a, b) = (μ a).toReal := fun a => by
      simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.sum_div, ← Finset.mul_sum, hsum_pos2, mul_div_cancel_right₀ _ ht_pos.ne']
      rcases le_total (μ a).toReal (ν a).toReal with h | h
      · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    have hmarg2 : ∀ b : α, ∑ a : α, f (a, b) = (ν b).toReal := fun b => by
      simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_div, ← Finset.sum_mul, hsum_pos1, mul_div_cancel_left₀ _ ht_pos.ne']
      rcases le_total (μ b).toReal (ν b).toReal with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith), add_zero]
    have hsum_f : ∑ z : α × α, f z = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [hmarg1]
      exact sum_toReal μ
    have hhasSum : HasSum (fun z : α × α => ENNReal.ofReal (f z)) 1 := by
      have h := hasSum_fintype (fun z : α × α => ENNReal.ofReal (f z))
      rwa [← ENNReal.ofReal_sum_of_nonneg (fun z _ => hf_nn z), hsum_f, ENNReal.ofReal_one] at h
    let joint : PMF (α × α) := ⟨fun z => ENNReal.ofReal (f z), hhasSum⟩
    have hjoint_fst : joint.map Prod.fst = μ := by
      ext a
      rw [map_fst_apply, tsum_fintype]
      change ∑ b : α, ENNReal.ofReal (f (a, b)) = μ a
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => hf_nn (a, b)), hmarg1 a,
        ENNReal.ofReal_toReal (μ.apply_ne_top a)]
    have hjoint_snd : joint.map Prod.snd = ν := by
      ext b
      rw [PMF.map_apply, tsum_fintype]
      have h1 : ∑ z : α × α, (if b = z.2 then joint z else 0) = ∑ a : α, joint (a, b) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [Finset.sum_ite_eq]
      have h2 : ∑ z : α × α, (if b = z.2 then joint z else 0) = ν b := by
        rw [h1]
        change ∑ a : α, ENNReal.ofReal (f (a, b)) = ν b
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hf_nn (a, b)), hmarg2 b,
          ENNReal.ofReal_toReal (ν.apply_ne_top b)]
      refine (Finset.sum_congr rfl fun z _ => ?_).trans h2
      split_ifs <;> rfl
    have hdisagree : (joint.toOuterMeasure {z : α × α | id z.1 ≠ z.2}).toReal = t := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      have hsum_ne : ∑ z : α × α, Set.indicator {z : α × α | z.1 ≠ z.2} joint z =
          ENNReal.ofReal (∑ z ∈ Finset.univ.filter (fun z : α × α => z.1 ≠ z.2), f z) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => hf_nn z), Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hne : z.1 ≠ z.2
        · simp [hne, joint]; rfl
        · simp [hne]
      have hsum_eq : ∑ z ∈ Finset.univ.filter (fun z : α × α => z.1 = z.2), f z = 1 - t := by
        have hdiag : ∀ a : α, f (a, a) = min (μ a).toReal (ν a).toReal := fun a => by
          dsimp only [f]
          simp only [ite_true]
          have hzero : max ((μ a).toReal - (ν a).toReal) 0 *
              max ((ν a).toReal - (μ a).toReal) 0 = 0 := by
            rcases le_total (μ a).toReal (ν a).toReal with h | h
            · rw [max_eq_right (by linarith : (μ a).toReal - (ν a).toReal ≤ 0), zero_mul]
            · rw [max_eq_right (by linarith : (ν a).toReal - (μ a).toReal ≤ 0), mul_zero]
          rw [hzero, zero_div, add_zero]
        have hbij : ∑ z ∈ Finset.univ.filter (fun z : α × α => z.1 = z.2), f z =
            ∑ a : α, f (a, a) := by
          symm
          refine Finset.sum_nbij (fun a : α => (a, a))
            (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            (fun a1 _ a2 _ h => (Prod.mk.inj h).1)
            (fun z hz => ⟨z.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hz).2⟩)
            (fun _ _ => rfl)
        rw [hbij]
        simp_rw [hdiag]
        exact sum_min_toReal μ ν
      have hne_val : ∑ z ∈ Finset.univ.filter (fun z : α × α => z.1 ≠ z.2), f z = t := by
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (α × α)))
          (p := fun z : α × α => z.1 = z.2) f
        have hnot : Finset.univ.filter (fun z : α × α => ¬ z.1 = z.2) =
            Finset.univ.filter (fun z : α × α => z.1 ≠ z.2) := rfl
        rw [hnot, hsum_eq, hsum_f] at hpart
        linarith
      change (∑ z : α × α, Set.indicator {z : α × α | z.1 ≠ z.2} joint z).toReal = t
      rw [hsum_ne, hne_val, ENNReal.toReal_ofReal ht_pos.le]
    have hfano := conditionalEntropy_le_binEntropy_add_mul_logb joint id
    rw [hdisagree] at hfano
    have hle : entropy ν - entropy μ ≤ conditionalEntropy joint := by
      rw [conditionalEntropy, hjoint_fst, ← hjoint_snd]
      linarith [entropy_map_le joint Prod.snd]
    exact hle.trans hfano
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h := hone_dir p q
    linarith
  · have h := hone_dir q p
    rw [dist_comm] at h
    linarith

/-- Helper: build the eigenvalue `PMF` on `Fin (Fintype.card ι)` of a density matrix. -/
private noncomputable def eigPMF {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    PMF (Fin (Fintype.card ι)) := by
  have hH := hρ.posSemidef.isHermitian
  have hnn : ∀ k, 0 ≤ hH.eigenvalues₀ k := fun k => by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have h1 : hH.eigenvalues (e k) = hH.eigenvalues₀ k := by
      dsimp only [e]; simp [IsHermitian.eigenvalues]
    rw [← h1]
    exact hρ.posSemidef.eigenvalues_nonneg (e k)
  have hsum : ∑ k : Fin (Fintype.card ι), hH.eigenvalues₀ k = 1 := by
    rw [sum_eigenvalues₀_eq_trace_re hH, hρ.trace_eq_one, Complex.one_re]
  refine ⟨fun k => ENNReal.ofReal (hH.eigenvalues₀ k), ?_⟩
  have h := hasSum_fintype (fun k : Fin (Fintype.card ι) => ENNReal.ofReal (hH.eigenvalues₀ k))
  rwa [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn k), hsum, ENNReal.ofReal_one] at h

private theorem eigPMF_toReal {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (k : Fin (Fintype.card ι)) :
    (eigPMF hρ k).toReal = hρ.posSemidef.isHermitian.eigenvalues₀ k := by
  have hnn : 0 ≤ hρ.posSemidef.isHermitian.eigenvalues₀ k := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    have h1 : hρ.posSemidef.isHermitian.eigenvalues (e k) =
        hρ.posSemidef.isHermitian.eigenvalues₀ k := by
      dsimp only [e]; simp [IsHermitian.eigenvalues]
    rw [← h1]
    exact hρ.posSemidef.eigenvalues_nonneg (e k)
  exact ENNReal.toReal_ofReal hnn

private theorem entropy_eigPMF {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    entropy (eigPMF hρ) = vonNeumannEntropy ρ := by
  rw [entropy_eq_sum, vonNeumannEntropy_eq_sum_eigenvalues hρ.posSemidef.isHermitian]
  congr 1
  simp_rw [eigPMF_toReal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine Fintype.sum_equiv e _ _ fun k => ?_
  dsimp only [e]
  simp [IsHermitian.eigenvalues]

private theorem dist_eigPMF_le_traceDistance {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    dist (eigPMF hρ) (eigPMF hσ) ≤ traceDistance ρ σ := by
  have h2dist : 2 * dist (eigPMF hρ) (eigPMF hσ) =
      ∑ k : Fin (Fintype.card ι),
        |hρ.posSemidef.isHermitian.eigenvalues₀ k - hσ.posSemidef.isHermitian.eigenvalues₀ k| := by
    have h1 : dist (eigPMF hρ) (eigPMF hσ) =
        ∑ k, max ((eigPMF hρ k).toReal - (eigPMF hσ k).toReal) 0 := by
      rw [dist_eq_sum_filter_lt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hlt : (eigPMF hσ k).toReal < (eigPMF hρ k).toReal
      · simp [hlt,
          max_eq_left (by linarith : (0 : ℝ) ≤ (eigPMF hρ k).toReal - (eigPMF hσ k).toReal)]
      · simp [hlt, max_eq_right (by linarith : (eigPMF hρ k).toReal - (eigPMF hσ k).toReal ≤ 0)]
    have h2 : dist (eigPMF hρ) (eigPMF hσ) =
        ∑ k, max ((eigPMF hσ k).toReal - (eigPMF hρ k).toReal) 0 := by
      rw [dist_comm, dist_eq_sum_filter_lt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hlt : (eigPMF hρ k).toReal < (eigPMF hσ k).toReal
      · simp [hlt,
          max_eq_left (by linarith : (0 : ℝ) ≤ (eigPMF hσ k).toReal - (eigPMF hρ k).toReal)]
      · simp [hlt, max_eq_right (by linarith : (eigPMF hσ k).toReal - (eigPMF hρ k).toReal ≤ 0)]
    calc 2 * dist (eigPMF hρ) (eigPMF hσ)
        = (∑ k, max ((eigPMF hρ k).toReal - (eigPMF hσ k).toReal) 0) +
            (∑ k, max ((eigPMF hσ k).toReal - (eigPMF hρ k).toReal) 0) := by linarith
      _ = ∑ k, (max ((eigPMF hρ k).toReal - (eigPMF hσ k).toReal) 0 +
            max ((eigPMF hσ k).toReal - (eigPMF hρ k).toReal) 0) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ k,
            |hρ.posSemidef.isHermitian.eigenvalues₀ k -
              hσ.posSemidef.isHermitian.eigenvalues₀ k| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [eigPMF_toReal, eigPMF_toReal]
          rcases le_total (hρ.posSemidef.isHermitian.eigenvalues₀ k)
              (hσ.posSemidef.isHermitian.eigenvalues₀ k) with h | h
          · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
            ring
          · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
            ring
  have hmirsky :=
    sum_abs_eigenvalues₀_sub_le_traceNorm hρ.posSemidef.isHermitian hσ.posSemidef.isHermitian
  rw [traceDistance]
  linarith

/-- **Fannes–Audenaert inequality**: for any density matrices `ρ, σ` on `ℂ^ι` with trace distance
`T = (1 / 2) ‖ρ - σ‖_Tr`, `|S(ρ) - S(σ)| ≤ h₂(min T (1 / 2)) / ln 2 + T · log₂(|ι| - 1)`. -/
theorem abs_vonNeumannEntropy_sub_le {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |vonNeumannEntropy ρ - vonNeumannEntropy σ| ≤
      Real.binEntropy (min (traceDistance ρ σ) (1 / 2)) / Real.log 2 +
        traceDistance ρ σ * Real.logb 2 ((Fintype.card ι : ℝ) - 1) := by
  have hcl := abs_entropy_sub_le (eigPMF hρ) (eigPMF hσ)
  rw [entropy_eigPMF, entropy_eigPMF, Fintype.card_fin] at hcl
  have hdist_le : dist (eigPMF hρ) (eigPMF hσ) ≤ traceDistance ρ σ :=
    dist_eigPMF_le_traceDistance hρ hσ
  have hbin_le : Real.binEntropy (dist (eigPMF hρ) (eigPMF hσ)) ≤
      Real.binEntropy (min (traceDistance ρ σ) (1 / 2)) := by
    by_cases hTh : traceDistance ρ σ ≤ 1 / 2
    · rw [min_eq_left hTh]
      exact binEntropy_mono_on_Icc_half dist_nonneg hdist_le hTh
    · rw [min_eq_right (le_of_not_ge hTh)]
      have hhalf : Real.binEntropy (1 / 2 : ℝ) = Real.log 2 := by
        simp [one_div]
      rw [hhalf]
      exact Real.binEntropy_le_log_two
  have hlog_nn : 0 ≤ Real.logb 2 ((Fintype.card ι : ℝ) - 1) := by
    by_cases hcard : Fintype.card ι ≤ 1
    · have h0 : (Fintype.card ι : ℝ) - 1 ≤ 0 := by
        have : (Fintype.card ι : ℝ) ≤ 1 := by exact_mod_cast hcard
        linarith
      rcases eq_or_lt_of_le h0 with heq | hlt
      · rw [heq, Real.logb_zero]
      · have hlt1 : (Fintype.card ι : ℝ) < 1 := by linarith
        have hlt1_nat : Fintype.card ι < 1 := by exact_mod_cast hlt1
        have hcard0 : Fintype.card ι = 0 := by omega
        have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
        exfalso
        have htr := hρ.trace_eq_one
        simp [Matrix.trace] at htr
    · have hge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
        have h2 : 2 ≤ Fintype.card ι := by omega
        have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast h2
        linarith
      exact Real.logb_nonneg (by norm_num) hge1
  refine hcl.trans (add_le_add ?_ ?_)
  · exact div_le_div_of_nonneg_right hbin_le (Real.log_pos (by norm_num)).le
  · exact mul_le_mul_of_nonneg_right hdist_le hlog_nn

/-- Square-root Fannes–Audenaert bound valid for all density matrices `ρ, σ` without any
dimension or distance threshold:
`|S(ρ) - S(σ)| ≤ traceDistance ρ σ · log₂(|ι| - 1) + 2 √(traceDistance ρ σ)`. -/
theorem abs_vonNeumannEntropy_sub_le_sqrt_sharp {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |vonNeumannEntropy ρ - vonNeumannEntropy σ| ≤
      traceDistance ρ σ * Real.logb 2 ((Fintype.card ι : ℝ) - 1) +
        2 * Real.sqrt (traceDistance ρ σ) := by
  have h := abs_vonNeumannEntropy_sub_le hρ hσ
  have hmin_nn : 0 ≤ min (traceDistance ρ σ) (1 / 2) :=
    le_min (traceDistance_nonneg ρ σ) (by norm_num)
  have hmin_le1 : min (traceDistance ρ σ) (1 / 2) ≤ 1 :=
    (min_le_right _ _).trans (by norm_num)
  have hb := binEntropy_div_log_two_le_two_mul_sqrt hmin_nn hmin_le1
  have hsq : Real.sqrt (min (traceDistance ρ σ) (1 / 2)) ≤ Real.sqrt (traceDistance ρ σ) :=
    Real.sqrt_le_sqrt (min_le_left _ _)
  linarith

/-- Simplified Fannes–Audenaert continuity bound using `log₂ |ι|` and `2 √T`. -/
theorem abs_vonNeumannEntropy_sub_le_sqrt {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    |vonNeumannEntropy ρ - vonNeumannEntropy σ| ≤
      traceDistance ρ σ * Real.logb 2 (Fintype.card ι) +
        2 * Real.sqrt (traceDistance ρ σ) := by
  have h := abs_vonNeumannEntropy_sub_le_sqrt_sharp hρ hσ
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra hc
    have h0 : Fintype.card ι = 0 := by omega
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have htr := hρ.trace_eq_one
    simp [Matrix.trace] at htr
  have hlog_le : Real.logb 2 ((Fintype.card ι : ℝ) - 1) ≤ Real.logb 2 (Fintype.card ι) := by
    by_cases h1 : Fintype.card ι = 1
    · simp [h1]
    · have hgt : 0 < (Fintype.card ι : ℝ) - 1 := by
        have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 2 ≤ Fintype.card ι by omega)
        linarith
      exact Real.logb_le_logb_of_le (by norm_num) hgt (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog_le (traceDistance_nonneg ρ σ)
  linarith

/-- Helper: real continuous functional calculus on a real diagonal matrix. -/
private theorem cfc_diagonal_real {κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ℝ → ℝ) (d : κ → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  classical
  let D : Matrix κ κ ℂ := diagonal fun i => (d i : ℂ)
  have hD : D.IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    ext i; simp
  let T : Set ℝ := spectrum ℝ D ∪ Set.range d
  have hT : T.Finite := D.finite_real_spectrum.union (Set.finite_range d)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hc : cfc f D = Polynomial.aeval D P := by
    rw [← cfc_polynomial P D hD.isSelfAdjoint]
    exact cfc_congr fun r hr => (hp r (Or.inl hr)).symm
  have haeval (Q : Polynomial ℝ) :
      Polynomial.aeval D Q = diagonal fun i => ((Q.eval (d i) : ℝ) : ℂ) := by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, ihp, ihq]
      ext i j
      by_cases hij : i = j <;> simp [hij, Polynomial.eval_add]
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, Polynomial.eval_monomial,
          Complex.real_smul]
      · simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, hij]
  rw [hc, haeval P]
  congr 1; funext i
  exact congrArg Complex.ofReal (hp (d i) (Or.inr ⟨i, rfl⟩))

/-- **Quantum Pinsker inequality**: for any density matrices `ρ, σ` with `SupportLE ρ σ`,
`(1 / 2) ‖ρ - σ‖_Tr² ≤ S(ρ ‖ σ)` (in nats). -/
theorem half_traceNorm_sq_le_relativeEntropyReal {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hs : SupportLE ρ σ) :
    (1 / 2 : ℝ) * (ρ - σ).traceNorm ^ 2 ≤ relativeEntropyReal ρ σ := by
  have hH : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  let e := hH.eigenvectorBasis
  let lam := hH.eigenvalues
  let K : ι → Matrix Bool ι ℂ := fun i =>
    Matrix.of fun b j => if b = decide (0 ≤ lam i) then star ((e i).ofLp j) else 0
  have hK : ∑ i : ι, (K i)ᴴ * K i = 1 := by
    ext j k
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hterm : ∀ i : ι, ((K i)ᴴ * K i) j k = (e i).ofLp j * star ((e i).ofLp k) := fun i => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (decide (0 ≤ lam i))]
      · simp [K, conjTranspose_apply]
      · intro b _ hb; simp [K, conjTranspose_apply, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm]
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU : U * Uᴴ = 1 := by
      simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hjk := congrFun (congrFun hU j) k
    simpa only [Matrix.mul_apply, conjTranspose_apply, U, IsHermitian.eigenvectorUnitary_apply,
      Matrix.one_apply] using hjk
  have hPhi : ∀ M : Matrix ι ι ℂ, ∑ i : ι, K i * M * (K i)ᴴ =
      diagonal fun b : Bool =>
        ∑ i ∈ Finset.univ.filter (fun i => decide (0 ≤ lam i) = b),
          star (e i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp) := by
    intro M
    ext b b'
    rw [Matrix.sum_apply, diagonal_apply]
    have hterm : ∀ i : ι, (K i * M * (K i)ᴴ) b b' =
        if b = decide (0 ≤ lam i) ∧ b' = decide (0 ≤ lam i) then
          star (e i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp)
        else 0 := fun i => by
      simp only [Matrix.mul_apply, K, Matrix.of_apply, conjTranspose_apply, dotProduct, mulVec]
      by_cases hb : b = decide (0 ≤ lam i)
      · by_cases hb' : b' = decide (0 ≤ lam i)
        · simp only [hb, hb', and_self, ite_true, star_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
            rw [Pi.star_apply]; ring
        · simp [hb, hb']
      · simp [hb]
    simp_rw [hterm]
    by_cases hbb' : b = b'
    · subst hbb'
      simp only [and_self, ite_true, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : decide (0 ≤ lam i) = b
      · simp [h]
      · simp [h, Ne.symm h]
    · simp only [hbb', ite_false]
      exact Finset.sum_eq_zero fun i _ => by
        have : ¬ (b = decide (0 ≤ lam i) ∧ b' = decide (0 ≤ lam i)) :=
          fun ⟨h1, h2⟩ => hbb' (h1.trans h2.symm)
        simp [this]
  have hsum_quad : ∀ (M : Matrix ι ι ℂ),
      ∑ i : ι, star (e i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp) = M.trace := by
    intro M
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU : U * Uᴴ = 1 := by
      simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have h1 : (Uᴴ * M * U).trace = M.trace := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [← h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, U,
      IsHermitian.eigenvectorUnitary_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      dsimp only [e]; rw [Pi.star_apply]; ring
  let p : ℝ := ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ lam i),
    (star (e i).ofLp ⬝ᵥ (ρ *ᵥ (e i).ofLp)).re
  let q : ℝ := ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ lam i),
    (star (e i).ofLp ⬝ᵥ (σ *ᵥ (e i).ofLp)).re
  have hquad_nn : ∀ {M : Matrix ι ι ℂ}, M.PosSemidef → ∀ i,
      0 ≤ (star (e i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp)).re ∧
      (star (e i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp)).im = 0 := fun hM i => by
    have h := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg (e i).ofLp)
    exact ⟨h.1, h.2.symm⟩
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun i _ => (hquad_nn hρ.posSemidef i).1, ?_⟩
    have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter (fun i => 0 ≤ lam i))
      (f := fun i => (star (e i).ofLp ⬝ᵥ (ρ *ᵥ (e i).ofLp)).re)
      (fun i => (hquad_nn hρ.posSemidef i).1)
    have htot : ∑ i : ι, (star (e i).ofLp ⬝ᵥ (ρ *ᵥ (e i).ofLp)).re = 1 := by
      rw [← Complex.re_sum, hsum_quad, hρ.trace_eq_one, Complex.one_re]
    linarith
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg fun i _ => (hquad_nn hσ.posSemidef i).1, ?_⟩
    have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter (fun i => 0 ≤ lam i))
      (f := fun i => (star (e i).ofLp ⬝ᵥ (σ *ᵥ (e i).ofLp)).re)
      (fun i => (hquad_nn hσ.posSemidef i).1)
    have htot : ∑ i : ι, (star (e i).ofLp ⬝ᵥ (σ *ᵥ (e i).ofLp)).re = 1 := by
      rw [← Complex.re_sum, hsum_quad, hσ.trace_eq_one, Complex.one_re]
    linarith
  let cP : PMF Bool := coin ⟨p, hp_mem⟩
  let cQ : PMF Bool := coin ⟨q, hq_mem⟩
  have hPhi_diag : ∀ {M : Matrix ι ι ℂ} (hM : IsDensityMatrix M)
      (r : ℝ) (hr : r = ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ lam i),
        (star (e i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp)).re) (hrm : r ∈ Set.Icc (0 : ℝ) 1),
      ∑ i : ι, K i * M * (K i)ᴴ =
        diagonal fun b : Bool => (((coin ⟨r, hrm⟩ b).toReal : ℝ) : ℂ) := by
    intro M hM r hr hrm
    rw [hPhi M]
    congr 1; funext b
    rw [coin_apply_toReal]
    have him : ∀ s : Finset ι,
        (∑ i ∈ s, star (e i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp)).im = 0 := fun s => by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => (hquad_nn hM.posSemidef i).2
    apply Complex.ext
    · rw [Complex.ofReal_re, Complex.re_sum]
      cases b with
      | true =>
        simp only [ite_true, hr]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have htot : ∑ i : ι, (star (e i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp)).re = 1 := by
          rw [← Complex.re_sum, hsum_quad, hM.trace_eq_one, Complex.one_re]
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
          (p := fun i => 0 ≤ lam i) (fun i => (star (e i).ofLp ⬝ᵥ (M *ᵥ (e i).ofLp)).re)
        have hf : Finset.univ.filter (fun i => decide (0 ≤ lam i) = false) =
            Finset.univ.filter (fun i => ¬ 0 ≤ lam i) := by
          ext i; simp
        rw [hf]; linarith
    · rw [Complex.ofReal_im, him]
  have hPhi_ρ := hPhi_diag hρ p rfl hp_mem
  have hPhi_σ := hPhi_diag hσ q rfl hq_mem
  have hdpi := relativeEntropy_kraus_le Finset.univ K hK hρ.posSemidef hσ.posSemidef
  rw [hPhi_ρ, hPhi_σ, relativeEntropy_of_supportLE hs] at hdpi
  have hsup_diag : SupportLE (diagonal fun b : Bool => ((cP b).toReal : ℂ))
      (diagonal fun b : Bool => ((cQ b).toReal : ℂ)) := by
    by_contra hns
    rw [relativeEntropy_of_not_supportLE hns] at hdpi
    exact WithTop.coe_ne_top (top_le_iff.mp hdpi)
  rw [relativeEntropy_of_supportLE hsup_diag, WithTop.coe_le_coe] at hdpi
  have hsupp_sub : cP.support ⊆ cQ.support := by
    intro b hb
    by_contra hnb
    have hQb0 : (cQ b).toReal = 0 := by
      have h0 : cQ b = 0 := (cQ.apply_eq_zero_iff b).mpr hnb
      simp [h0]
    have hker : (diagonal fun b' : Bool => ((cQ b').toReal : ℂ)) *ᵥ Pi.single b (1 : ℂ) = 0 := by
      ext b'
      by_cases hb' : b' = b
      · subst hb'; simp [mulVec_diagonal, hQb0]
      · simp [mulVec_diagonal, hb']
    have hP0 := hsup_diag (Pi.single b (1 : ℂ)) hker
    have hPb0 : ((cP b).toReal : ℂ) = 0 := by
      have := congrFun hP0 b
      simpa [mulVec_diagonal] using this
    have hPb_pos : 0 < (cP b).toReal := ENNReal.toReal_pos hb (cP.apply_ne_top b)
    exact hPb_pos.ne' (Complex.ofReal_eq_zero.mp hPb0)
  have hrel_diag : relativeEntropyReal (diagonal fun b : Bool => ((cP b).toReal : ℂ))
      (diagonal fun b : Bool => ((cQ b).toReal : ℂ)) =
      ∑ b : Bool, (cP b).toReal * Real.log ((cP b).toReal / (cQ b).toReal) := by
    let DP := diagonal fun b : Bool => ((cP b).toReal : ℂ)
    let DQ := diagonal fun b : Bool => ((cQ b).toReal : ℂ)
    have hcfcP : cfc Real.log DP = diagonal fun b : Bool => ((Real.log (cP b).toReal : ℝ) : ℂ) :=
      cfc_diagonal_real Real.log (fun b => (cP b).toReal)
    have hcfcQ : cfc Real.log DQ = diagonal fun b : Bool => ((Real.log (cQ b).toReal : ℝ) : ℂ) :=
      cfc_diagonal_real Real.log (fun b => (cQ b).toReal)
    unfold relativeEntropyReal
    change (DP * (cfc Real.log DP - cfc Real.log DQ)).trace.re = _
    rw [Matrix.mul_sub, hcfcP, hcfcQ, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_sub,
      trace_diagonal, trace_diagonal, Complex.sub_re, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
    by_cases hb : b ∈ cP.support
    · have hPb : (cP b).toReal ≠ 0 := (ENNReal.toReal_pos hb (cP.apply_ne_top b)).ne'
      have hQb : (cQ b).toReal ≠ 0 :=
        (ENNReal.toReal_pos (hsupp_sub hb) (cQ.apply_ne_top b)).ne'
      rw [Real.log_div hPb hQb]; ring
    · have h0 : (cP b).toReal = 0 := by simp [(cP.apply_eq_zero_iff b).mpr hb]
      simp [h0]
  have hcl_pinsker := two_mul_dist_sq_le_sum_mul_log_div hsupp_sub
  have hdist_coin : dist cP cQ = |p - q| := by
    have h1 := dist_eq_sum_filter_lt cP cQ
    rw [h1, Finset.sum_filter, Fintype.sum_bool]
    simp only [cP, cQ, coin_apply_toReal, ite_true, Bool.false_eq_true, ite_false]
    rcases le_total p q with hle | hge
    · have hnot : ¬ q < p := by linarith
      rcases eq_or_lt_of_le hle with hpq | hlt
      · rw [hpq]; simp
      · have hlt2 : 1 - q < 1 - p := by linarith
        simp [hnot, hlt2, abs_of_neg (by linarith : p - q < 0)]
    · rcases eq_or_lt_of_le hge with hqp | hlt
      · rw [hqp]; simp
      · have hnot2 : ¬ 1 - q < 1 - p := by linarith
        simp [hlt, hnot2, abs_of_pos (by linarith : 0 < p - q)]
  have hpq_tr : p - q = (ρ - σ).traceNorm / 2 := by
    have hsub_quad : ∀ i : ι,
        (star (e i).ofLp ⬝ᵥ (ρ *ᵥ (e i).ofLp)).re - (star (e i).ofLp ⬝ᵥ (σ *ᵥ (e i).ofLp)).re =
          lam i := fun i => by
      have h1 : (star (e i).ofLp ⬝ᵥ (ρ *ᵥ (e i).ofLp)) - (star (e i).ofLp ⬝ᵥ (σ *ᵥ (e i).ofLp)) =
          star (e i).ofLp ⬝ᵥ ((ρ - σ) *ᵥ (e i).ofLp) := by
        rw [sub_mulVec, dotProduct_sub]
      rw [← Complex.sub_re, h1]
      have heig : (ρ - σ) *ᵥ (e i).ofLp = ((lam i : ℝ) : ℂ) • (e i).ofLp := by
        dsimp only [e, lam]
        rw [hH.mulVec_eigenvectorBasis i]
        funext j; simp [Pi.smul_apply, Complex.real_smul]
      rw [heig, dotProduct_smul, smul_eq_mul]
      have hunit : star (e i).ofLp ⬝ᵥ (e i).ofLp = 1 := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
        simp
      rw [hunit, mul_one, Complex.ofReal_re]
    have hpq_eq : p - q = ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ lam i), lam i := by
      dsimp only [p, q]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => hsub_quad i
    have hsum_lam0 : ∑ i : ι, lam i = 0 := by
      have htr := congrArg Complex.re hH.trace_eq_sum_eigenvalues
      rw [trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self, Complex.zero_re,
        Complex.re_sum] at htr
      simpa [lam] using htr.symm
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i => 0 ≤ lam i) lam
    have hneg_sum : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ lam i), (-lam i) = p - q := by
      rw [Finset.sum_neg_distrib]; linarith
    have habs_sum : ∑ i : ι, |lam i| = 2 * (p - q) := by
      have hpart2 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
        (p := fun i => 0 ≤ lam i) (fun i => |lam i|)
      have hpos_part : ∑ i ∈ Finset.univ.filter (fun i => 0 ≤ lam i), |lam i| = p - q := by
        rw [hpq_eq]
        exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
      have hneg_part : ∑ i ∈ Finset.univ.filter (fun i => ¬ 0 ≤ lam i), |lam i| = p - q := by
        rw [← hneg_sum]
        exact Finset.sum_congr rfl fun i hi =>
          abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2)
      linarith
    rw [hH.traceNorm_eq_sum_abs_eigenvalues]
    change p - q = (∑ i : ι, |lam i|) / 2
    linarith
  have hdist_eq : dist cP cQ = (ρ - σ).traceNorm / 2 := by
    rw [hdist_coin, hpq_tr, abs_of_nonneg (div_nonneg (traceNorm_nonneg _) (by norm_num))]
  rw [hdist_eq] at hcl_pinsker
  rw [← hrel_diag] at hcl_pinsker
  linarith [hcl_pinsker.trans hdpi]

/-- Block-diagonal trace norm equals the sum of block trace norms. -/
theorem traceNorm_blockDiag_eq_sum {K V : Type*} [Fintype K] [DecidableEq K]
    [Fintype V] [DecidableEq V] (B : K → Matrix V V ℂ) :
    (Matrix.of (fun (p q : V × K) => if p.2 = q.2 then B p.2 p.1 q.1 else 0)).traceNorm =
      ∑ k : K, (B k).traceNorm := by
  let M : Matrix (V × K) (V × K) ℂ :=
    Matrix.of fun p q => if p.2 = q.2 then B p.2 p.1 q.1 else 0
  have hle : M.traceNorm ≤ ∑ k : K, (B k).traceNorm := by
    let emb : K → Matrix (V × K) V ℂ := fun k =>
      Matrix.of fun p i => if p.2 = k ∧ p.1 = i then 1 else 0
    have hemb_iso : ∀ k : K, (emb k)ᴴ * emb k = 1 := fun k => by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, k)]
      · simp [emb, conjTranspose_apply]
      · intro p _ hp
        have : ¬ (p.2 = k ∧ p.1 = i) := fun ⟨h2, h1⟩ => hp (Prod.ext h1 h2)
        simp [emb, conjTranspose_apply, this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM_sum : M = ∑ k : K, emb k * B k * (emb k)ᴴ := by
      ext ⟨i, k⟩ ⟨j, k'⟩
      rw [Matrix.sum_apply]
      have hterm : ∀ r : K, (emb r * B r * (emb r)ᴴ) (i, k) (j, k') =
          if k = r ∧ k' = r then B r i j else 0 := fun r => by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · by_cases hk : k = r <;> by_cases hk' : k' = r <;>
              simp [emb, conjTranspose_apply, hk, hk']
          · intro a _ ha; simp [emb, Ne.symm ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; simp [emb, conjTranspose_apply, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hterm]
      by_cases hkk' : k = k'
      · subst hkk'
        simp only [M, Matrix.of_apply, ite_true, and_self, Finset.sum_ite_eq, Finset.mem_univ]
      · simp only [M, Matrix.of_apply, hkk', ite_false]
        symm
        exact Finset.sum_eq_zero fun r _ => by
          have : ¬ (k = r ∧ k' = r) := fun ⟨h1, h2⟩ => hkk' (h1.trans h2.symm)
          simp [this]
    have htri : ∀ s : Finset K, (∑ k ∈ s, emb k * B k * (emb k)ᴴ).traceNorm ≤
        ∑ k ∈ s, (emb k * B k * (emb k)ᴴ).traceNorm := fun s => by
      induction s using Finset.cons_induction with
      | empty => simp [traceNorm_zero]
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)
    rw [hM_sum]
    refine (htri Finset.univ).trans_eq ?_
    exact Finset.sum_congr rfl fun k _ => traceNorm_isometry_conj (hemb_iso k) (B k)
  have hge : ∑ k : K, (B k).traceNorm ≤ M.traceNorm := by
    have hU : ∀ k : K, ∃ Uk ∈ unitaryGroup V ℂ, (Ukᴴ * B k).trace.re = (B k).traceNorm := fun k =>
      let ⟨Uk, hUk, heq, _⟩ := traceNorm_eq_max_re_trace (B k)
      ⟨Uk, hUk, heq⟩
    choose Uk hUk hUk_eq using hU
    let U : Matrix (V × K) (V × K) ℂ :=
      Matrix.of fun p q => if p.2 = q.2 then Uk p.2 p.1 q.1 else 0
    have hU_mem : U ∈ unitaryGroup (V × K) ℂ := by
      rw [mem_unitaryGroup_iff]
      ext ⟨i, k⟩ ⟨j, k'⟩
      rw [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose]
      by_cases hkk' : k = k'
      · subst hkk'
        have h1 : ∑ p : V × K, U (i, k) p * Uᴴ p (j, k) =
            ∑ a : V, Uk k i a * (Uk k)ᴴ a j := by
          rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
          · refine Finset.sum_congr rfl fun a _ => by simp [U, conjTranspose_apply]
          · intro r _ hr
            exact Finset.sum_eq_zero fun a _ => by simp [U, Ne.symm hr]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1]
        have hUk_unit : Uk k * (Uk k)ᴴ = 1 := (mem_unitaryGroup_iff).mp (hUk k)
        have hij := congrFun (congrFun hUk_unit i) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using hij
      · simp only [Prod.mk.injEq, hkk', and_false, ite_false]
        exact Finset.sum_eq_zero fun p _ => by
          by_cases hp : k = p.2
          · have : ¬ k' = p.2 := fun h => hkk' (hp.trans h.symm)
            simp [U, this]
          · simp [U, hp]
    have htr_re : (Uᴴ * M).trace.re = ∑ k : K, (B k).traceNorm := by
      have htr : (Uᴴ * M).trace = ∑ k : K, ((Uk k)ᴴ * B k).trace := by
        rw [Matrix.trace, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [diag_apply, Matrix.mul_apply, Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun a _ => by simp [U, M, conjTranspose_apply]
        · intro r _ hr
          exact Finset.sum_eq_zero fun a _ => by simp [M, hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htr, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => hUk_eq k
    rw [← htr_re]
    exact re_trace_conjTranspose_mul_le_traceNorm M U hU_mem
  exact le_antisymm hle hge

end QuantumInfoInequalities

end CslibFrontier.Quantum
