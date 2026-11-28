module

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.PosDef

/-!
# Squared Quantum Fidelity, Bures Metric, and Computational-Basis Sparsity

This module develops reusable properties of squared Jozsa–Uhlmann mixed-state fidelity, Bures
distance, isometric fidelity scaling, and computational-basis sparsity of pure and mixed quantum
states on top of `Cslib.Quantum` and `CslibFrontier.Foundations.Quantum`.

## Main definitions

* `CslibFrontier.Foundations.Quantum.DensityMatrix.fidelity`: squared mixed-state fidelity
  `F(ρ, σ) = rootFidelity(ρ, σ)²`.
* `CslibFrontier.Foundations.Quantum.DensityMatrix.buresDist`: Bures distance
  `√(2 * (1 - rootFidelity(ρ, σ)))`.
* `CslibFrontier.Foundations.Quantum.DensityMatrix.basisProjector`: diagonal projector `Π_S` onto
  a computational-basis subset `S : Finset ι`.
* `CslibFrontier.Foundations.Quantum.DensityMatrix.IsSparsePureState`: unit pure state supported on
  at most `k` computational-basis coordinates.
* `CslibFrontier.Foundations.Quantum.DensityMatrix.IsSparseDensityMatrix`: density matrix invariant
  under conjugation by a computational-basis projector of cardinality at most `k`.

## Main results

* `fidelity_eq_sq_trace_sqrt`: equivalence with `(tr √(√ρ σ √ρ))²` for positive semidefinite `σ`.
* `norm_inner_sq_le_fidelity_partialTraceRight`: Uhlmann's squared-overlap inequality for
  arbitrary purifications.
* `fidelity_pureState`: pure-state fidelity `F(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = ‖⟪ψ, φ⟫_ℂ‖²`.
* `buresDist_triangle`: triangle inequality for `buresDist` on density matrices.
* `fidelity_conj_isometry_scaling`: isometric fidelity scaling
  `F(V ρ Vᴴ, σ̂) = tr((V Vᴴ) σ̂).re * F(ρ, q⁻¹ • (Vᴴ σ̂ V))` for `Vᴴ V = 1`.
* `isSparseDensityMatrix_iff_diag_card_le`: equivalence between projector support `Π_S ρ Π_S = ρ`
  (`|S| ≤ k`) and computational-basis measurement support `#{i | ρ i i ≠ 0} ≤ k`.
* `isSparsePureState_of_partialTraceRight_eq`: every purification in `ℂ^{ι × κ}` of a `k`-sparse
  density matrix is `(k * |κ|)`-sparse in the computational basis.
-/

public section

namespace CslibFrontier.Foundations.Quantum.DensityMatrix

open Matrix Cslib.Quantum
open scoped ComplexOrder Kronecker MatrixOrder

section FidelityAndBures

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Squared mixed-state fidelity `F(ρ, σ) = rootFidelity(ρ, σ)²`. -/
@[expose] noncomputable def fidelity (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Cslib.Quantum.rootFidelity ρ σ ^ 2

/-- Bures distance `P(ρ, σ) = √(2 * (1 - rootFidelity(ρ, σ)))` between quantum states. -/
@[expose] noncomputable def buresDist (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (2 * (1 - Cslib.Quantum.rootFidelity ρ σ))

theorem rootFidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ rootFidelity ρ σ := by
  rw [rootFidelity]
  exact Matrix.traceNorm_nonneg _

theorem fidelity_nonneg (ρ σ : Matrix ι ι ℂ) : 0 ≤ fidelity ρ σ :=
  sq_nonneg _

theorem rootFidelity_comm (ρ σ : Matrix ι ι ℂ) : rootFidelity ρ σ = rootFidelity σ ρ := by
  have hρ_herm : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hσ_herm : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  rw [rootFidelity, rootFidelity, ← Matrix.traceNorm_conjTranspose (CFC.sqrt ρ * CFC.sqrt σ),
    conjTranspose_mul, hρ_herm, hσ_herm]

theorem fidelity_comm (ρ σ : Matrix ι ι ℂ) : fidelity ρ σ = fidelity σ ρ := by
  rw [fidelity, fidelity, rootFidelity_comm]

theorem fidelity_eq_sq_trace_sqrt (ρ : Matrix ι ι ℂ) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    fidelity ρ σ = (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re ^ 2 := by
  have hρ_herm : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hσ_herm : (CFC.sqrt σ)ᴴ = CFC.sqrt σ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq
  have hσ_sq : CFC.sqrt σ * CFC.sqrt σ = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  rw [fidelity, rootFidelity_comm, rootFidelity, Matrix.traceNorm]
  congr 2
  rw [conjTranspose_mul, hρ_herm, hσ_herm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt σ) (CFC.sqrt σ), hσ_sq, ← Matrix.mul_assoc]

private noncomputable def sqrtPurification (ρ : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun pq ↦ CFC.sqrt ρ pq.1 pq.2

private lemma partialTraceRight_pureState_sqrtPurification {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) :
    partialTraceRight (pureState (sqrtPurification ρ)) = ρ := by
  have hS_herm : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hS_sq : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  rw [partialTraceRight_pureState_eq_coefficients,
    show coefficients (sqrtPurification ρ) = CFC.sqrt ρ from rfl, hS_herm, hS_sq]

private lemma norm_sqrtPurification {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ‖sqrtPurification ρ‖ = 1 := by
  have hsq : ‖sqrtPurification ρ‖ ^ 2 = 1 := by
    have htr := congrArg Complex.re (trace_pureState (sqrtPurification ρ))
    have hpt := trace_partialTraceRight (pureState (sqrtPurification ρ))
    rw [partialTraceRight_pureState_sqrtPurification hρ.posSemidef, hρ.trace_eq_one] at hpt
    rw [← hpt, Complex.one_re, Complex.ofReal_re] at htr
    exact htr.symm
  nlinarith [norm_nonneg (sqrtPurification ρ)]

theorem rootFidelity_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    rootFidelity ρ σ ≤ 1 := by
  let Ψ := sqrtPurification ρ
  let Φ := sqrtPurification σ
  obtain ⟨U, hU, heq⟩ := exists_localUnitary_inner_re_eq_rootFidelity Ψ Φ
  rw [partialTraceRight_pureState_sqrtPurification hρ.posSemidef,
    partialTraceRight_pureState_sqrtPurification hσ.posSemidef] at heq
  rw [← heq]
  have h1 : (1 : Matrix ι ι ℂ) ⊗ₖ U ∈ unitaryGroup (ι × ι) ℂ :=
    kronecker_mem_unitary (one_mem _) hU
  let Ψ' : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ Ψ.ofLp)
  have hn : ‖Ψ'‖ = ‖Ψ‖ := by
    change ‖toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ U) Ψ‖ = ‖Ψ‖
    exact (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp h1 Ψ
  calc
    (inner ℂ Ψ' Φ).re ≤ ‖inner ℂ Ψ' Φ‖ := Complex.re_le_norm _
    _ ≤ ‖Ψ'‖ * ‖Φ‖ := norm_inner_le_norm Ψ' Φ
    _ = 1 := by rw [hn, norm_sqrtPurification hρ, norm_sqrtPurification hσ, mul_one]

theorem fidelity_le_one {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    fidelity ρ σ ≤ 1 := by
  have hle := rootFidelity_le_one hρ hσ
  have hnn := rootFidelity_nonneg ρ σ
  rw [fidelity]
  nlinarith

@[simp]
theorem rootFidelity_self {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    rootFidelity ρ ρ = 1 := by
  let Ψ := sqrtPurification ρ
  have hle := rootFidelity_le_one hρ hρ
  have hge := inner_localUnitary_re_le_rootFidelity Ψ Ψ 1 (one_mem _)
  rw [partialTraceRight_pureState_sqrtPurification hρ.posSemidef] at hge
  have hid : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ Ψ.ofLp) = Ψ := by
    rw [one_kronecker_one, Matrix.one_mulVec]
  rw [hid, inner_self_eq_norm_sq_to_K, norm_sqrtPurification hρ] at hge
  norm_num at hge
  linarith

@[simp]
theorem fidelity_self {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    fidelity ρ ρ = 1 := by
  simp [fidelity, rootFidelity_self hρ]

omit [DecidableEq κ] in
theorem norm_inner_le_rootFidelity_partialTraceRight (ψ φ : EuclideanSpace ℂ (ι × κ)) :
    ‖inner ℂ ψ φ‖ ≤
      rootFidelity (partialTraceRight (pureState ψ)) (partialTraceRight (pureState φ)) := by
  classical
  set z : ℂ := inner ℂ ψ φ
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    exact rootFidelity_nonneg _ _
  · let c : ℂ := z / (‖z‖ : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      simp [c, div_eq_mul_inv, norm_ne_zero_iff.mpr hz]
    have hc_unit : c • (1 : Matrix κ κ ℂ) ∈ unitaryGroup κ ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
        smul_mul_smul_comm, mul_one, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hc_norm, one_pow, Complex.ofReal_one, one_smul]
    have hub := inner_localUnitary_re_le_rootFidelity ψ φ (c • (1 : Matrix κ κ ℂ)) hc_unit
    have hvec : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (c • (1 : Matrix κ κ ℂ))) *ᵥ ψ.ofLp) =
        c • ψ := by
      ext p
      rw [kronecker_smul, one_kronecker_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hvec, inner_smul_left] at hub
    have hcz : (starRingEnd ℂ c * z).re = ‖z‖ := by
      have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
      have h1 : starRingEnd ℂ c * z = (‖z‖ : ℂ) := by
        dsimp only [c]
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul',
          pow_two, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
      rw [h1, Complex.ofReal_re]
    linarith

omit [DecidableEq κ] in
theorem norm_inner_sq_le_fidelity_partialTraceRight (ψ φ : EuclideanSpace ℂ (ι × κ)) :
    ‖inner ℂ ψ φ‖ ^ 2 ≤
      fidelity (partialTraceRight (pureState ψ)) (partialTraceRight (pureState φ)) := by
  rw [fidelity]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_rootFidelity_partialTraceRight ψ φ) 2

theorem rootFidelity_pureState (ψ φ : EuclideanSpace ℂ ι) :
    rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ := by
  let Ψ : EuclideanSpace ℂ (ι × Fin 1) := prodState ψ (ket 0)
  let Φ : EuclideanSpace ℂ (ι × Fin 1) := prodState φ (ket 0)
  have hΨ : partialTraceRight (pureState Ψ) = pureState ψ := by
    ext i j
    simp [Ψ, partialTraceRight_apply, pureState_apply, prodState_apply, ket_apply]
  have hΦ : partialTraceRight (pureState Φ) = pureState φ := by
    ext i j
    simp [Φ, partialTraceRight_apply, pureState_apply, prodState_apply, ket_apply]
  obtain ⟨U, hU, heq⟩ := exists_localUnitary_inner_eq_rootFidelity Ψ Φ
  rw [hΨ, hΦ] at heq
  have hu_norm : ‖U 0 0‖ = 1 := by
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) 0) 0
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
      Fin.sum_univ_one, Matrix.one_apply_eq] at h1
    have hnorm1 := congrArg Norm.norm h1
    simp only [norm_mul, norm_star, norm_one] at hnorm1
    nlinarith [norm_nonneg (U 0 0)]
  have hact : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ Ψ.ofLp) = U 0 0 • Ψ := by
    ext ⟨i, k⟩
    fin_cases k
    change (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ Ψ.ofLp) (i, 0) = _
    rw [one_kronecker_mulVec_apply]
    simp [Matrix.mulVec, dotProduct, Ψ, prodState_apply, ket_apply, mul_comm]
  have hket0 : inner ℂ (ket (0 : Fin 1)) (ket (0 : Fin 1)) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ket]
    norm_num
  rw [hact, inner_smul_left, inner_prodState, hket0, mul_one] at heq
  have hnorm_eq := congrArg Norm.norm heq
  rw [norm_mul, RCLike.norm_conj, hu_norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (rootFidelity_nonneg _ _)] at hnorm_eq
  exact hnorm_eq.symm

@[simp]
theorem fidelity_pureState (ψ φ : EuclideanSpace ℂ ι) :
    fidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ ^ 2 := by
  rw [fidelity, rootFidelity_pureState]

theorem buresDist_triangle {ρ σ τ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (hτ : IsDensityMatrix τ) :
    buresDist ρ τ ≤ buresDist ρ σ + buresDist σ τ := by
  let Ψ := sqrtPurification ρ
  let Φ := sqrtPurification σ
  let Χ := sqrtPurification τ
  have hΨn := norm_sqrtPurification hρ
  have hΦn := norm_sqrtPurification hσ
  have hΧn := norm_sqrtPurification hτ
  obtain ⟨U₁, hU₁, hd₁⟩ := exists_localUnitary_norm_sub_sq_eq Ψ Φ hΨn hΦn
  obtain ⟨U₂, hU₂, hd₂⟩ := exists_localUnitary_norm_sub_sq_eq Χ Φ hΧn hΦn
  rw [partialTraceRight_pureState_sqrtPurification hρ.posSemidef,
    partialTraceRight_pureState_sqrtPurification hσ.posSemidef] at hd₁
  rw [partialTraceRight_pureState_sqrtPurification hτ.posSemidef,
    partialTraceRight_pureState_sqrtPurification hσ.posSemidef, rootFidelity_comm τ σ] at hd₂
  let Ψ' : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U₁) *ᵥ Ψ.ofLp)
  let Χ' : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U₂) *ᵥ Χ.ofLp)
  have hb₁ : buresDist ρ σ = ‖Ψ' - Φ‖ := by
    rw [buresDist, ← hd₁, Real.sqrt_sq (norm_nonneg _)]
  have hb₂ : buresDist σ τ = ‖Χ' - Φ‖ := by
    rw [buresDist, ← hd₂, Real.sqrt_sq (norm_nonneg _)]
  let U : Matrix ι ι ℂ := U₂ᴴ * U₁
  have hU_mem : U ∈ unitaryGroup ι ℂ := by
    have hU₂_inv : U₂ᴴ ∈ unitaryGroup ι ℂ := by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact mem_unitaryGroup_iff'.mp hU₂
    exact Submonoid.mul_mem _ hU₂_inv hU₁
  let Ψ'' : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ Ψ.ofLp)
  have hU₂_kr : (1 : Matrix ι ι ℂ) ⊗ₖ U₂ ∈ unitaryGroup (ι × ι) ℂ :=
    kronecker_mem_unitary (one_mem _) hU₂
  have himg : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U₂) *ᵥ (Ψ'' - Χ).ofLp) = Ψ' - Χ' := by
    ext p
    change (((1 : Matrix ι ι ℂ) ⊗ₖ U₂) *ᵥ (Ψ''.ofLp - Χ.ofLp)) p = _
    dsimp only [Ψ'', Ψ', Χ']
    have hU₂U : U₂ * U = U₁ := by
      dsimp only [U]
      rw [← Matrix.mul_assoc, show U₂ * U₂ᴴ = 1 from mem_unitaryGroup_iff.mp hU₂, Matrix.one_mul]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, hU₂U]
    rfl
  have hnorm_eq : ‖Ψ' - Χ'‖ = ‖Ψ'' - Χ‖ := by
    rw [← himg]
    change ‖toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ U₂) (Ψ'' - Χ)‖ = ‖Ψ'' - Χ‖
    exact (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU₂_kr (Ψ'' - Χ)
  have hΨ''_norm : ‖Ψ''‖ = 1 := by
    have hU_kr : (1 : Matrix ι ι ℂ) ⊗ₖ U ∈ unitaryGroup (ι × ι) ℂ :=
      kronecker_mem_unitary (one_mem _) hU_mem
    have hn : ‖Ψ''‖ = ‖Ψ‖ := by
      change ‖toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ U) Ψ‖ = ‖Ψ‖
      exact (mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU_kr Ψ
    exact hn.trans hΨn
  have hub := inner_localUnitary_re_le_rootFidelity Ψ Χ U hU_mem
  rw [partialTraceRight_pureState_sqrtPurification hρ.posSemidef,
    partialTraceRight_pureState_sqrtPurification hτ.posSemidef] at hub
  have hdist_le : buresDist ρ τ ≤ ‖Ψ'' - Χ‖ := by
    have hsq : 2 * (1 - rootFidelity ρ τ) ≤ ‖Ψ'' - Χ‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hΨ''_norm, hΧn]
      have hub' : RCLike.re (inner ℂ Ψ'' Χ) ≤ rootFidelity ρ τ := hub
      linarith
    rw [buresDist, ← Real.sqrt_sq (norm_nonneg (Ψ'' - Χ))]
    exact Real.sqrt_le_sqrt hsq
  calc
    buresDist ρ τ ≤ ‖Ψ'' - Χ‖ := hdist_le
    _ = ‖Ψ' - Χ'‖ := hnorm_eq.symm
    _ = ‖(Ψ' - Φ) + (Φ - Χ')‖ := by abel_nf
    _ ≤ ‖Ψ' - Φ‖ + ‖Φ - Χ'‖ := norm_add_le _ _
    _ = buresDist ρ σ + buresDist σ τ := by rw [hb₁, hb₂, norm_sub_rev Φ Χ']

end FidelityAndBures

section IsometricScaling

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem fidelity_conj_isometry_scaling {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {σHat : Matrix κ κ ℂ} (hσ : σHat.PosSemidef) :
    let q := ((V * Vᴴ) * σHat).trace.re
    (0 ≤ q ∧ q ≤ σHat.trace.re) ∧
    (q = 0 → fidelity (V * ρ * Vᴴ) σHat = 0) ∧
    (0 < q → IsDensityMatrix (q⁻¹ • (Vᴴ * σHat * V)) ∧
      fidelity (V * ρ * Vᴴ) σHat = q * fidelity ρ (q⁻¹ • (Vᴴ * σHat * V))) := by
  intro q
  have hcfc_conj : ∀ {A : Matrix ι ι ℂ}, A.PosSemidef →
      CFC.sqrt (V * A * Vᴴ) = V * CFC.sqrt A * Vᴴ := fun {A} hA ↦ by
    have hVA : 0 ≤ V * A * Vᴴ :=
      Matrix.nonneg_iff_posSemidef.mpr (hA.mul_mul_conjTranspose_same V)
    have hV_rhs : 0 ≤ V * CFC.sqrt A * Vᴴ :=
      Matrix.nonneg_iff_posSemidef.mpr
        ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).mul_mul_conjTranspose_same V)
    rw [CFC.sqrt_eq_iff (V * A * Vᴴ) (V * CFC.sqrt A * Vᴴ) hVA hV_rhs]
    calc
      (V * CFC.sqrt A * Vᴴ) * (V * CFC.sqrt A * Vᴴ)
          = V * (CFC.sqrt A * (Vᴴ * V) * CFC.sqrt A) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (CFC.sqrt A * CFC.sqrt A) * Vᴴ := by rw [hV, Matrix.mul_one]
      _ = V * A * Vᴴ := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hproj_tr : (Vᴴ * σHat * V).trace = (V * Vᴴ * σHat).trace := by
    calc
      (Vᴴ * σHat * V).trace = (Vᴴ * (σHat * V)).trace := by rw [Matrix.mul_assoc]
      _ = ((σHat * V) * Vᴴ).trace := Matrix.trace_mul_comm _ _
      _ = (σHat * (V * Vᴴ)).trace := by rw [Matrix.mul_assoc]
      _ = (V * Vᴴ * σHat).trace := Matrix.trace_mul_comm _ _
  have hsub_psd : (Vᴴ * σHat * V).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hσ.mul_mul_conjTranspose_same Vᴴ
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    rw [← hproj_tr]
    exact (Complex.nonneg_iff.mp hsub_psd.trace_nonneg).1
  have hcompl_psd : ((1 - V * Vᴴ) * σHat * (1 - V * Vᴴ)ᴴ).PosSemidef :=
    hσ.mul_mul_conjTranspose_same (1 - V * Vᴴ)
  have hq_le : q ≤ σHat.trace.re := by
    have hidemp : (1 - V * Vᴴ)ᴴ * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_assoc V Vᴴ (V * Vᴴ), ← Matrix.mul_assoc Vᴴ V Vᴴ, hV, Matrix.one_mul]
      abel
    have htr_compl : ((1 - V * Vᴴ) * σHat * (1 - V * Vᴴ)ᴴ).trace =
        σHat.trace - (V * Vᴴ * σHat).trace := by
      rw [Matrix.trace_mul_cycle, hidemp, Matrix.sub_mul, Matrix.one_mul, trace_sub]
    have hnn := (Complex.nonneg_iff.mp hcompl_psd.trace_nonneg).1
    rw [htr_compl, Complex.sub_re] at hnn
    dsimp only [q]
    linarith
  have hcore_eq : CFC.sqrt (V * ρ * Vᴴ) * σHat * CFC.sqrt (V * ρ * Vᴴ) =
      V * (CFC.sqrt ρ * (Vᴴ * σHat * V) * CFC.sqrt ρ) * Vᴴ := by
    rw [hcfc_conj hρ]
    simp only [Matrix.mul_assoc]
  have htrace_V (M : Matrix ι ι ℂ) : (V * M * Vᴴ).trace = M.trace := by
    rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  refine ⟨⟨hq_nn, hq_le⟩, ?_, ?_⟩
  · intro hq0
    have hzero : Vᴴ * σHat * V = 0 := by
      have htr_re : (Vᴴ * σHat * V).trace.re = 0 := by rw [hproj_tr]; exact hq0
      have htr_im : (Vᴴ * σHat * V).trace.im = 0 :=
        (Complex.nonneg_iff.mp hsub_psd.trace_nonneg).2.symm
      have htr0 : (Vᴴ * σHat * V).trace = 0 := Complex.ext htr_re htr_im
      exact (PosSemidef.trace_eq_zero_iff hsub_psd).mp htr0
    rw [fidelity_eq_sq_trace_sqrt _ hσ, hcore_eq, hzero]
    simp
  · intro hq_pos
    have hρHat_psd : (q⁻¹ • (Vᴴ * σHat * V)).PosSemidef :=
      hsub_psd.smul (inv_nonneg.mpr hq_pos.le)
    have hρHat_dm : IsDensityMatrix (q⁻¹ • (Vᴴ * σHat * V)) := by
      refine ⟨hρHat_psd, ?_⟩
      have htr_im : (Vᴴ * σHat * V).trace.im = 0 :=
        (Complex.nonneg_iff.mp hsub_psd.trace_nonneg).2.symm
      have htr_eq : (Vᴴ * σHat * V).trace = (q : ℂ) := by
        refine Complex.ext ?_ htr_im
        rw [hproj_tr, Complex.ofReal_re]
      rw [trace_smul, htr_eq, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
      exact Complex.ofReal_ne_zero.mpr hq_pos.ne'
    refine ⟨hρHat_dm, ?_⟩
    have hinner_psd : (CFC.sqrt ρ * (q⁻¹ • (Vᴴ * σHat * V)) * CFC.sqrt ρ).PosSemidef := by
      have hρ_herm : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
      simpa only [hρ_herm] using hρHat_psd.mul_mul_conjTranspose_same (CFC.sqrt ρ)
    have hcfc_smul : CFC.sqrt (q • (CFC.sqrt ρ * (q⁻¹ • (Vᴴ * σHat * V)) * CFC.sqrt ρ)) =
        Real.sqrt q • CFC.sqrt (CFC.sqrt ρ * (q⁻¹ • (Vᴴ * σHat * V)) * CFC.sqrt ρ) := by
      set B := CFC.sqrt ρ * (q⁻¹ • (Vᴴ * σHat * V)) * CFC.sqrt ρ
      have hqB : 0 ≤ q • B := Matrix.nonneg_iff_posSemidef.mpr (hinner_psd.smul hq_pos.le)
      have hrhs : 0 ≤ Real.sqrt q • CFC.sqrt B :=
        Matrix.nonneg_iff_posSemidef.mpr
          ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).smul (Real.sqrt_nonneg q))
      rw [CFC.sqrt_eq_iff (q • B) (Real.sqrt q • CFC.sqrt B) hqB hrhs,
        smul_mul_smul_comm, Real.mul_self_sqrt hq_pos.le,
          CFC.sqrt_mul_sqrt_self B hinner_psd.nonneg]
    have hrewrite_smul : CFC.sqrt ρ * (Vᴴ * σHat * V) * CFC.sqrt ρ =
        q • (CFC.sqrt ρ * (q⁻¹ • (Vᴴ * σHat * V)) * CFC.sqrt ρ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
    rw [fidelity_eq_sq_trace_sqrt _ hσ, fidelity_eq_sq_trace_sqrt _ hρHat_psd,
      hcore_eq, hrewrite_smul, hcfc_conj (hinner_psd.smul hq_pos.le),
      htrace_V, hcfc_smul, trace_smul,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_pow, Real.sq_sqrt hq_pos.le]

end IsometricScaling

section Sparsity

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Orthogonal projector `Π_S = ∑_{x ∈ S} |x⟩⟨x|` onto computational-basis subset `S`. -/
def basisProjector (S : Finset ι) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ if i ∈ S then 1 else 0

omit [Fintype ι] in
theorem basisProjector_apply (S : Finset ι) (i j : ι) :
    basisProjector S i j = if i = j then (if i ∈ S then 1 else 0) else 0 := by
  by_cases h : i = j
  · subst h; simp [basisProjector]
  · simp [basisProjector, h]

theorem basisProjector_mulVec_apply (S : Finset ι) (v : ι → ℂ) (i : ι) :
    (basisProjector S *ᵥ v) i = if i ∈ S then v i else 0 := by
  simp [basisProjector, Matrix.mulVec_diagonal]

omit [Fintype ι] in
theorem isHermitian_basisProjector (S : Finset ι) : (basisProjector S).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hi : i ∈ S <;> simp [basisProjector, hi]
  · simp [basisProjector, h, Ne.symm h]

@[simp]
theorem basisProjector_mul_self (S : Finset ι) :
    basisProjector S * basisProjector S = basisProjector S := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hi : i ∈ S <;> simp [basisProjector, hi]
  · simp [basisProjector, h]

def IsSparsePureState {ν : Type*} [Fintype ν] (k : ℕ) (ψ : EuclideanSpace ℂ ν) : Prop :=
  ‖ψ‖ = 1 ∧ ∃ S : Finset ν, S.card ≤ k ∧ ∀ x, x ∉ S → ψ.ofLp x = 0

theorem isSparsePureState_iff {ν : Type*} [Fintype ν] (k : ℕ) (ψ : EuclideanSpace ℂ ν) :
    IsSparsePureState k ψ ↔
      ‖ψ‖ = 1 ∧ ∃ S : Finset ν, S.card ≤ k ∧ ∀ x, x ∉ S → ψ.ofLp x = 0 :=
  Iff.rfl

def IsSparseDensityMatrix (k : ℕ) (ρ : Matrix ι ι ℂ) : Prop :=
  IsDensityMatrix ρ ∧ ∃ S : Finset ι, S.card ≤ k ∧ basisProjector S * ρ * basisProjector S = ρ

theorem basisProjector_conj_eq_self_iff_diag_zero {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (S : Finset ι) :
    basisProjector S * ρ * basisProjector S = ρ ↔ ∀ i, i ∉ S → ρ i i = 0 := by
  constructor
  · intro h i hiS
    have hii := congrFun (congrFun h i) i
    simp [basisProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, hiS] at hii
    exact hii.symm
  · intro hdiag
    have hcol_zero : ∀ i, i ∉ S → ∀ j, ρ j i = 0 := by
      intro i hiS j
      let e_i : ι → ℂ := Pi.single i 1
      have hdot : star e_i ⬝ᵥ (ρ *ᵥ e_i) = 0 := by
        simp [e_i, hdiag i hiS]
      have hmul := (hρ.dotProduct_mulVec_zero_iff).mp hdot
      have hj := congrFun hmul j
      simpa [e_i, Matrix.mulVec_single, mul_one] using hj
    have hrow_zero : ∀ i, i ∉ S → ∀ j, ρ i j = 0 := by
      intro i hiS j
      have hh := congrFun (congrFun hρ.isHermitian.eq i) j
      rw [← hh, conjTranspose_apply, hcol_zero i hiS j, star_zero]
    ext i j
    simp only [basisProjector, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [hi, hj]
    · simp [hi, hj, hcol_zero j hj i]
    · simp [hi, hj, hrow_zero i hi j]
    · simp [hi, hj, hrow_zero i hi j]

theorem isSparseDensityMatrix_iff_diag_card_le (k : ℕ) (ρ : Matrix ι ι ℂ) :
    IsSparseDensityMatrix k ρ ↔
      IsDensityMatrix ρ ∧ (Finset.univ.filter (fun i ↦ ρ i i ≠ 0)).card ≤ k := by
  constructor
  · rintro ⟨hρ, S, hScard, hproj⟩
    have hzero := (basisProjector_conj_eq_self_iff_diag_zero hρ.posSemidef S).mp hproj
    refine ⟨hρ, le_trans (Finset.card_le_card fun i hi ↦ ?_) hScard⟩
    by_contra hiS
    exact (Finset.mem_filter.mp hi).2 (hzero i hiS)
  · rintro ⟨hρ, hcard⟩
    refine ⟨hρ, Finset.univ.filter (fun i ↦ ρ i i ≠ 0), hcard, ?_⟩
    rw [basisProjector_conj_eq_self_iff_diag_zero hρ.posSemidef]
    intro i hi
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)

theorem IsSparseDensityMatrix.rank_le {k : ℕ} {ρ : Matrix ι ι ℂ}
    (h : IsSparseDensityMatrix k ρ) : ρ.rank ≤ k := by
  rcases h with ⟨_, S, hScard, hproj⟩
  have hrproj : (basisProjector S).rank ≤ S.card := by
    rw [basisProjector, Matrix.rank_diagonal]
    have hsub : (Finset.univ.filter fun i : ι ↦ (if i ∈ S then (1 : ℂ) else 0) ≠ 0) = S := by
      ext i; by_cases hi : i ∈ S <;> simp [hi]
    rw [Fintype.card_subtype, hsub]
  rw [← hproj, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left (basisProjector S) (ρ * basisProjector S)).trans
    (hrproj.trans hScard)

theorem IsSparsePureState.isSparseDensityMatrix {k : ℕ} {ψ : EuclideanSpace ℂ ι}
    (hψ : IsSparsePureState k ψ) : IsSparseDensityMatrix k (pureState ψ) := by
  rcases hψ with ⟨hnorm, S, hScard, hzero⟩
  refine ⟨isDensityMatrix_pureState hnorm, S, hScard, ?_⟩
  rw [basisProjector_conj_eq_self_iff_diag_zero (posSemidef_pureState ψ)]
  intro i hiS
  simp [pureState_apply, hzero i hiS]

theorem isSparsePureState_of_partialTraceRight_eq {k : ℕ}
    {ρ : Matrix ι ι ℂ} (hρ : IsSparseDensityMatrix k ρ)
    {ψ : EuclideanSpace ℂ (ι × κ)} (hψ_norm : ‖ψ‖ = 1)
    (hpur : partialTraceRight (pureState ψ) = ρ) :
    IsSparsePureState (k * Fintype.card κ) ψ := by
  rcases hρ with ⟨hρ_dm, S, hScard, hproj⟩
  have hdiag0 := (basisProjector_conj_eq_self_iff_diag_zero hρ_dm.posSemidef S).mp hproj
  refine ⟨hψ_norm, S ×ˢ Finset.univ, ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ hScard
  · intro ⟨i, j⟩ hij
    have hiS : i ∉ S := fun hi ↦ hij (Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩)
    have hsum_eq : ∑ j' : κ, ‖ψ.ofLp (i, j')‖ ^ 2 = 0 := by
      have hpt := congrArg Complex.re (congrFun (congrFun hpur i) i)
      rw [hdiag0 i hiS, Complex.zero_re, partialTraceRight_apply, Complex.re_sum] at hpt
      have hterm (j' : κ) : (pureState ψ (i, j') (i, j')).re = ‖ψ.ofLp (i, j')‖ ^ 2 := by
        rw [pureState_apply, mul_comm, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hterm] at hpt
      exact hpt
    have hsq0 : ‖ψ.ofLp (i, j)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sq_nonneg _).mp hsum_eq j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end Sparsity

end CslibFrontier.Foundations.Quantum.DensityMatrix
