module
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
public import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gentle Measurement Lemma, Sequential Postselection, and Majority POVM Amplification

Trace-distance perturbation bounds for gentle two-outcome quantum measurements (both in the
unitary-plus-ancilla dilation model and for general 2-outcome POVMs), together with sequential
postselection trace lower bounds and tensor-power majority-vote POVM error amplification.

## Main results

* `almostAsGoodAsNew_unitary`: trace-distance bound `≤ √ε` for gentle unitary-ancilla measurements.
* `almostAsGoodAsNew_povm`: trace-distance bound `≤ √ε` for gentle 2-outcome POVM measurements.
* `trace_seqPostselect_ge`, `trace_seqPostselect_maxMixed_ge`: sequential postselection survival
  probability lower bounds.
* `one_sub_le_densityProb_majorityPOVM`: exponential error reduction for tensor-power majority
  POVM amplification.
-/

public section

namespace CslibFrontier.Foundations.Quantum.DensityMatrix

open Cslib.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Pure-State Decoherence Trace Distance -/

/-- The trace distance between a pure state `ψ = v₀ + v₁` (with `v₀ ⊥ v₁` and `‖ψ‖ = 1`) and
its decohered mixture `pureState v₀ + pureState v₁` is `‖v₀‖ * ‖v₁‖`. -/
theorem traceDistance_decohere_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v₀ v₁ : EuclideanSpace ℂ ι) (horth : inner ℂ v₀ v₁ = 0) :
    traceDistance (pureState v₀ + pureState v₁) (pureState (v₀ + v₁)) = ‖v₀‖ * ‖v₁‖ := by
  have hpure0 : pureState (0 : EuclideanSpace ℂ ι) = 0 := by
    ext i j; simp [pureState_apply]
  by_cases h0 : v₀ = 0
  · subst h0; simp [hpure0]
  by_cases h1 : v₁ = 0
  · subst h1; simp [hpure0]
  have hn0 : 0 < ‖v₀‖ := norm_pos_iff.mpr h0
  have hn1 : 0 < ‖v₁‖ := norm_pos_iff.mpr h1
  set φ₀ : EuclideanSpace ℂ ι := ((‖v₀‖ : ℂ)⁻¹) • v₀
  set φ₁ : EuclideanSpace ℂ ι := ((‖v₁‖ : ℂ)⁻¹) • v₁
  have hφ0 : ‖φ₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn0.le, inv_mul_cancel₀ hn0.ne']
  have hφ1 : ‖φ₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn1.le, inv_mul_cancel₀ hn1.ne']
  have hφorth : star φ₀.ofLp ⬝ᵥ φ₁.ofLp = 0 := by
    have hi : inner ℂ φ₀ φ₁ = 0 := by
      simp only [φ₀, φ₁, inner_smul_left, inner_smul_right, horth, mul_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hi
    exact hi
  have hφorth' : star φ₁.ofLp ⬝ᵥ φ₀.ofLp = 0 := by
    have h1 := congrArg star hφorth
    rw [star_dotProduct, star_star, star_zero] at h1
    exact h1
  have hφ0dot : star φ₀.ofLp ⬝ᵥ φ₀.ofLp = 1 := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) φ₀
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hφ0] at hi
    simpa using hi
  have hφ1dot : star φ₁.ofLp ⬝ᵥ φ₁.ofLp = 1 := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) φ₁
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hφ1] at hi
    simpa using hi
  set r : ℝ := ‖v₀‖ * ‖v₁‖
  have hr : 0 ≤ r := mul_nonneg hn0.le hn1.le
  set Δ : Matrix ι ι ℂ := (pureState v₀ + pureState v₁) - pureState (v₀ + v₁)
  have hΔ : Δ = (-(r : ℂ)) • (vecMulVec φ₀.ofLp (star φ₁.ofLp) +
      vecMulVec φ₁.ofLp (star φ₀.ofLp)) := by
    ext i j
    have hn0c : (‖v₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0.ne'
    have hn1c : (‖v₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1.ne'
    have hv0 : ∀ k, v₀.ofLp k = (‖v₀‖ : ℂ) * φ₀.ofLp k := fun k => by
      simp only [φ₀, PiLp.smul_apply, smul_eq_mul]
      field_simp [hn0c]
    have hv1 : ∀ k, v₁.ofLp k = (‖v₁‖ : ℂ) * φ₁.ofLp k := fun k => by
      simp only [φ₁, PiLp.smul_apply, smul_eq_mul]
      field_simp [hn1c]
    have hv0j : star (v₀.ofLp j) = (‖v₀‖ : ℂ) * star (φ₀.ofLp j) := by
      have := congrArg star (hv0 j)
      simpa [mul_comm] using this
    have hv1j : star (v₁.ofLp j) = (‖v₁‖ : ℂ) * star (φ₁.ofLp j) := by
      have := congrArg star (hv1 j)
      simpa [mul_comm] using this
    simp only [Δ, Matrix.sub_apply, Matrix.add_apply, pureState_apply, PiLp.add_apply,
      star_add, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply, r,
      Complex.ofReal_mul]
    rw [hv0 i, hv0j, hv1 i, hv1j]
    ring
  set P : Matrix ι ι ℂ := pureState φ₀ + pureState φ₁
  have hP_psd : P.PosSemidef := (posSemidef_pureState φ₀).add (posSemidef_pureState φ₁)
  have hP_mul : P * P = P := by
    have hp0 : pureState φ₀ = vecMulVec φ₀.ofLp (star φ₀.ofLp) := by
      ext i j; exact pureState_apply φ₀ i j
    have hp1 : pureState φ₁ = vecMulVec φ₁.ofLp (star φ₁.ofLp) := by
      ext i j; exact pureState_apply φ₁ i j
    have h01 : pureState φ₀ * pureState φ₁ = 0 := by
      rw [hp0, hp1, vecMulVec_mul_vecMulVec, hφorth, zero_smul]; ext i j; simp
    have h10 : pureState φ₁ * pureState φ₀ = 0 := by
      rw [hp0, hp1, vecMulVec_mul_vecMulVec, hφorth', zero_smul]; ext i j; simp
    rw [show P = pureState φ₀ + pureState φ₁ from rfl, add_mul, mul_add, mul_add,
      pureState_mul_self_of_norm_eq_one φ₀ hφ0, pureState_mul_self_of_norm_eq_one φ₁ hφ1,
      h01, h10, add_zero, zero_add]
  have hΔH : Δᴴ = Δ := by
    have h1 : (pureState v₀).IsHermitian := (posSemidef_pureState v₀).isHermitian
    have h2 : (pureState v₁).IsHermitian := (posSemidef_pureState v₁).isHermitian
    have h3 : (pureState (v₀ + v₁)).IsHermitian := (posSemidef_pureState (v₀ + v₁)).isHermitian
    simp only [Δ, conjTranspose_sub, conjTranspose_add, h1.eq, h2.eq, h3.eq]
  have hΔsq : Δᴴ * Δ = ((r ^ 2 : ℝ) : ℂ) • P := by
    rw [hΔH, hΔ, smul_mul_smul_comm]
    have hcoeff : (-(r : ℂ)) * (-(r : ℂ)) = ((r ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcoeff]
    congr 1
    rw [add_mul, mul_add, mul_add,
      vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
      vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
      hφorth, hφorth', hφ0dot, hφ1dot]
    ext i j
    simp [P, pureState_apply, vecMulVec_apply]
  have hsqrt : CFC.sqrt (Δᴴ * Δ) = (r : ℂ) • P := by
    have hnonneg : (0 : Matrix ι ι ℂ) ≤ (r : ℂ) • P :=
      Matrix.nonneg_iff_posSemidef.mpr (hP_psd.smul (Complex.nonneg_iff.mpr ⟨hr, rfl⟩))
    have hsq : ((r : ℂ) • P) * ((r : ℂ) • P) = Δᴴ * Δ := by
      rw [hΔsq, smul_mul_smul_comm, hP_mul]
      congr 1
      push_cast; ring
    exact (CFC.sqrt_eq_iff (Δᴴ * Δ) ((r : ℂ) • P)
      (Matrix.nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self Δ)) hnonneg).mpr hsq
  have hP_tr : P.trace = 2 := by
    rw [Matrix.trace_add, trace_pureState, trace_pureState, hφ0, hφ1]
    norm_num
  have hnorm : Δ.traceNorm = 2 * r := by
    unfold Matrix.traceNorm
    rw [hsqrt, Matrix.trace_smul, hP_tr, smul_eq_mul, mul_comm (r : ℂ) 2,
      show (2 : ℂ) * (r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  unfold traceDistance
  change Δ.traceNorm / 2 = r
  rw [hnorm]
  ring

/-- Exact trace distance `√(ε (1 - ε))` for decohering an orthogonal superposition:
if `ψ = α|φ₀⟩ + β|φ₁⟩`
with orthonormal `φ₀, φ₁` and `‖α‖² = 1 - ε`, `‖β‖² = ε`, then
`‖((1 - ε)|φ₀⟩⟨φ₀| + ε|φ₁⟩⟨φ₁|) - |ψ⟩⟨ψ|‖_tr = √(ε (1 - ε))`. -/
theorem traceDistance_decohere_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ₀ φ₁ : EuclideanSpace ℂ ι) (hφ0 : ‖φ₀‖ = 1) (hφ1 : ‖φ₁‖ = 1)
    (horth : inner ℂ φ₀ φ₁ = 0) (α β : ℂ) {ε : ℝ}
    (hα : ‖α‖ ^ 2 = 1 - ε) (hβ : ‖β‖ ^ 2 = ε) :
    traceDistance (((1 - ε : ℝ) : ℂ) • pureState φ₀ + (ε : ℂ) • pureState φ₁)
      (pureState (α • φ₀ + β • φ₁)) = Real.sqrt (ε * (1 - ε)) := by
  have h1 : ((1 - ε : ℝ) : ℂ) • pureState φ₀ = pureState (α • φ₀) := by
    rw [pureState_smul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hα]
  have h2 : (ε : ℂ) • pureState φ₁ = pureState (β • φ₁) := by
    rw [pureState_smul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hβ]
  rw [h1, h2, traceDistance_decohere_orth (α • φ₀) (β • φ₁)
    (by simp [inner_smul_left, inner_smul_right, horth])]
  rw [norm_smul, norm_smul, hφ0, hφ1, mul_one, mul_one,
    ← Real.sqrt_sq (norm_nonneg α), ← Real.sqrt_sq (norm_nonneg β),
    ← Real.sqrt_mul (sq_nonneg _), hα, hβ, mul_comm]

/-! ### Canonical Purification -/

/-- Canonical purification `|ψ⟩ ∈ ℂ^{ι × ι}` of any density matrix `ρ`, with coordinates
`ψ(i, j) = (√ρ)_{i, j}`. -/
noncomputable def canonicalPurification {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 fun p => (CFC.sqrt ρ) p.1 p.2

/-- The right partial trace of the canonical purification recovers `ρ`. -/
theorem partialTraceRight_canonicalPurification {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    partialTraceRight (pureState (canonicalPurification ρ)) = ρ := by
  rw [partialTraceRight_pureState_eq_coefficients]
  have hcoeff : coefficients (canonicalPurification ρ) = CFC.sqrt ρ := rfl
  have hH : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  rw [hcoeff, hH, CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)]

/-- The canonical purification of a density matrix is a unit vector. -/
theorem norm_canonicalPurification {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ‖canonicalPurification ρ‖ = 1 := by
  have hsq : ‖canonicalPurification ρ‖ ^ 2 = 1 := by
    have htr : (pureState (canonicalPurification ρ)).trace = 1 := by
      rw [← trace_partialTraceRight, partialTraceRight_canonicalPurification hρ.posSemidef,
        hρ.trace_eq_one]
    rw [trace_pureState] at htr
    exact_mod_cast htr
  nlinarith [norm_nonneg (canonicalPurification ρ)]

/-! ### Gentle Measurement Lemma -/

/-- Orthogonal projection matrix onto a Boolean predicate `P : ι → Bool`. -/
@[expose] def outcomeProj {ι : Type*} [DecidableEq ι] (P : ι → Bool) (b : Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if P i = b then 1 else 0

theorem outcomeProj_conjTranspose {ι : Type*} [DecidableEq ι] (P : ι → Bool) (b : Bool) :
    (outcomeProj P b)ᴴ = outcomeProj P b := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [conjTranspose_apply, outcomeProj, diagonal_apply_eq]; split_ifs <;> simp
  · simp [conjTranspose_apply, outcomeProj, diagonal_apply_ne _ (Ne.symm hij),
      diagonal_apply_ne _ hij]

theorem outcomeProj_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Bool) (b : Bool) :
    outcomeProj P b * outcomeProj P b = outcomeProj P b := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [outcomeProj, diagonal_mul_diagonal, diagonal_apply_eq]; split_ifs <;> simp
  · simp [outcomeProj, diagonal_apply_ne _ hij]

theorem outcomeProj_add {ι : Type*} [DecidableEq ι] (P : ι → Bool) :
    outcomeProj P false + outcomeProj P true = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, outcomeProj, diagonal_apply_eq, one_apply_eq]
    cases P i <;> simp
  · simp [Matrix.add_apply, outcomeProj, diagonal_apply_ne _ hij, one_apply_ne hij]

theorem outcomeProj_mul_compl {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Bool) (b : Bool) :
    outcomeProj P b * outcomeProj P (!b) = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [outcomeProj, diagonal_mul_diagonal, diagonal_apply_eq]
    cases P i <;> cases b <;> simp
  · simp [outcomeProj, diagonal_apply_ne _ hij]

/-- Gentle measurement lemma (unitary + ancilla form): suppose a 2-outcome computational
measurement `P` applied after a unitary `U` on `ρ ⊗ |a₀⟩⟨a₀|` yields outcome `false` with
probability `1 - ε`. Applying `Uᴴ` to the post-measurement mixture and tracing out the ancilla
recovers a state `ρ'` with `‖ρ' - ρ‖_tr ≤ √(ε (1 - ε)) ≤ √ε`. -/
theorem almostAsGoodAsNew_unitary {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (a₀ : κ)
    {U : Matrix (ι × κ) (ι × κ) ℂ} (hU : U ∈ unitaryGroup (ι × κ) ℂ)
    (P : ι × κ → Bool) {ε : ℝ}
    (hprob : (outcomeProj P false * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ)).trace.re = 1 - ε) :
    let σ₀ := outcomeProj P false * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ) * outcomeProj P false +
              outcomeProj P true * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ) * outcomeProj P true
    let ρ' := partialTraceRight (Uᴴ * σ₀ * U)
    IsDensityMatrix ρ' ∧ traceDistance ρ' ρ ≤ Real.sqrt (ε * (1 - ε)) ∧
      traceDistance ρ' ρ ≤ Real.sqrt ε := by
  intro σ₀ ρ'
  -- Purify `ρ` to `ψ` on `ι × ι`, and attach the ancilla `|a₀⟩` as `Ψ` on `(ι × κ) × ι`.
  let ψ := canonicalPurification ρ
  let Ψ : EuclideanSpace ℂ ((ι × κ) × ι) :=
    WithLp.toLp 2 fun q => ψ.ofLp (q.1.1, q.2) * (if q.1.2 = a₀ then 1 else 0)
  have hΨ_pt : partialTraceRight (pureState Ψ) = ρ ⊗ₖ pureState (ket a₀) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [partialTraceRight_apply, pureState_apply, Ψ,
      Matrix.kroneckerMap_apply, ket_apply]
    have hρ_eq : ρ i₁ i₂ = ∑ r : ι, ψ.ofLp (i₁, r) * star (ψ.ofLp (i₂, r)) := by
      have h := congrFun (congrFun (partialTraceRight_canonicalPurification hρ.posSemidef) i₁) i₂
      simpa [partialTraceRight_apply, pureState_apply, ψ] using h.symm
    rw [hρ_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  have hΨ_norm : ‖Ψ‖ = 1 := by
    have htr : (pureState Ψ).trace = 1 := by
      rw [← trace_partialTraceRight, hΨ_pt, Matrix.trace_kronecker, hρ.trace_eq_one,
        trace_pureState, norm_ket, one_pow, Complex.ofReal_one, one_mul]
    rw [trace_pureState] at htr
    have hsq : ‖Ψ‖ ^ 2 = 1 := by exact_mod_cast htr
    nlinarith [norm_nonneg Ψ]
  -- Apply `U ⊗ I` to `Ψ` and split orthogonally by `P`.
  let Uext : Matrix ((ι × κ) × ι) ((ι × κ) × ι) ℂ := U ⊗ₖ (1 : Matrix ι ι ℂ)
  have hUext : Uext ∈ unitaryGroup ((ι × κ) × ι) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      show Uᴴ * U = 1 from Matrix.mem_unitaryGroup_iff'.mp hU, one_kronecker_one]
  let Φ : EuclideanSpace ℂ ((ι × κ) × ι) := WithLp.toLp 2 (Uext *ᵥ Ψ.ofLp)
  have hΦ_pure : pureState Φ = Uext * pureState Ψ * Uextᴴ := by
    ext p q
    simp only [pureState_apply, Φ, Matrix.mul_apply, mulVec, dotProduct,
      conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  have hΦ_pt : partialTraceRight (pureState Φ) = U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ := by
    rw [hΦ_pure, ← hΨ_pt]
    ext a b
    simp only [partialTraceRight_apply, Matrix.mul_apply, Uext, Matrix.kroneckerMap_apply,
      Matrix.one_apply, conjTranspose_apply]
    have h1 : ∀ r : ι,
        ∑ p : (ι × κ) × ι,
          (∑ q : (ι × κ) × ι, (U a q.1 * (if r = q.2 then 1 else 0)) * pureState Ψ q p) *
            star (U b p.1 * (if r = p.2 then 1 else 0)) =
        ∑ c : ι × κ, (∑ d : ι × κ, U a d * pureState Ψ (d, r) (c, r)) * star (U b c) := by
      intro r
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single r (fun s _ hs => by simp [Ne.symm hs]) (by simp)]
      simp only [ite_true, mul_one]
      congr 1
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single r (fun t _ ht => by simp [Ne.symm ht]) (by simp)]
      simp
    refine (Finset.sum_congr rfl fun r _ => h1 r).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum]
  let v₀ : EuclideanSpace ℂ ((ι × κ) × ι) :=
    WithLp.toLp 2 fun q => if P q.1 = false then Φ.ofLp q else 0
  let v₁ : EuclideanSpace ℂ ((ι × κ) × ι) :=
    WithLp.toLp 2 fun q => if P q.1 = true then Φ.ofLp q else 0
  have hv_add : v₀ + v₁ = Φ := by
    ext q
    simp only [PiLp.add_apply, v₀, v₁]
    cases P q.1 <;> simp
  have hv_orth : inner ℂ v₀ v₁ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun q _ => ?_
    simp only [Pi.star_apply, v₀, v₁]
    cases P q.1 <;> simp
  have hpt_dec : partialTraceRight (pureState v₀ + pureState v₁) = σ₀ := by
    have h0 : partialTraceRight (pureState v₀) =
        outcomeProj P false * partialTraceRight (pureState Φ) * outcomeProj P false := by
      ext a b
      simp only [partialTraceRight_apply, pureState_apply, v₀,
        outcomeProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases ha : P a = false <;> by_cases hb : P b = false <;> simp [ha, hb]
    have h1 : partialTraceRight (pureState v₁) =
        outcomeProj P true * partialTraceRight (pureState Φ) * outcomeProj P true := by
      ext a b
      simp only [partialTraceRight_apply, pureState_apply, v₁,
        outcomeProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases ha : P a = true <;> by_cases hb : P b = true <;> simp [ha, hb]
    rw [partialTraceRight_add, h0, h1, hΦ_pt]
  -- Compute `‖v₀‖² = 1 - ε` and `‖v₁‖² = ε`.
  have hv0_sq : ‖v₀‖ ^ 2 = 1 - ε := by
    have htr : (pureState v₀).trace =
        (outcomeProj P false * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ)).trace := by
      rw [← trace_partialTraceRight]
      have h0 : partialTraceRight (pureState v₀) =
          outcomeProj P false * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ) * outcomeProj P false := by
        rw [← hΦ_pt]
        ext a b
        simp only [partialTraceRight_apply, pureState_apply, v₀,
          outcomeProj, Matrix.diagonal_mul, Matrix.mul_diagonal]
        by_cases ha : P a = false <;> by_cases hb : P b = false <;> simp [ha, hb]
      rw [h0, Matrix.trace_mul_cycle, outcomeProj_mul_self]
    have hre := congrArg Complex.re htr
    rw [trace_pureState, Complex.ofReal_re, hprob] at hre
    exact hre
  have hΦ_norm : ‖Φ‖ = 1 := by
    have hsq : ‖Φ‖ ^ 2 = 1 := by
      have htr : (pureState Φ).trace = 1 := by
        rw [hΦ_pure, Matrix.trace_mul_cycle,
          show Uextᴴ * Uext = 1 from Matrix.mem_unitaryGroup_iff'.mp hUext, Matrix.one_mul,
          trace_pureState, hΨ_norm, one_pow, Complex.ofReal_one]
      rw [trace_pureState] at htr
      exact_mod_cast htr
    nlinarith [norm_nonneg Φ]
  have hv_sum_sq : ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = 1 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v₀ v₁ hv_orth
    rw [hv_add, hΦ_norm] at this
    nlinarith
  have hv1_sq : ‖v₁‖ ^ 2 = ε := by linarith
  have hε0 : 0 ≤ ε := by rw [← hv1_sq]; positivity
  have hε1 : ε ≤ 1 := by linarith [sq_nonneg ‖v₀‖, hv0_sq]
  -- Density matrix property for `ρ'`.
  have hσ₀_dm : IsDensityMatrix σ₀ := by
    rw [← hpt_dec]
    refine ⟨posSemidef_partialTraceRight
      ((posSemidef_pureState v₀).add (posSemidef_pureState v₁)), ?_⟩
    rw [trace_partialTraceRight, Matrix.trace_add, trace_pureState, trace_pureState,
      ← Complex.ofReal_add, hv_sum_sq, Complex.ofReal_one]
  have hρ'_dm : IsDensityMatrix ρ' := by
    refine ⟨posSemidef_partialTraceRight ?_, ?_⟩
    · have hU' : Uᴴ ∈ unitaryGroup (ι × κ) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff.mp hU
      simpa [conjTranspose_conjTranspose] using (hσ₀_dm.conj_unitary hU').posSemidef
    · have hU' : Uᴴ ∈ unitaryGroup (ι × κ) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff.mp hU
      rw [trace_partialTraceRight]
      simpa [conjTranspose_conjTranspose] using (hσ₀_dm.conj_unitary hU').trace_eq_one
  -- Trace distance chain: `ρ'` vs `ρ`.
  have hρ_eq : ρ = partialTraceRight (Uᴴ * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ) * U) := by
    have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hconj : Uᴴ * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ) * U = ρ ⊗ₖ pureState (ket a₀) := by
      calc Uᴴ * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ) * U
          = (Uᴴ * U) * (ρ ⊗ₖ pureState (ket a₀)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = ρ ⊗ₖ pureState (ket a₀) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    rw [hconj, partialTraceRight_kronecker, trace_pureState, norm_ket, one_pow, Complex.ofReal_one,
      one_smul]
  have htd : traceDistance ρ' ρ ≤ Real.sqrt (ε * (1 - ε)) := by
    calc traceDistance ρ' ρ
        = traceDistance (partialTraceRight (Uᴴ * σ₀ * U))
            (partialTraceRight (Uᴴ * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ) * U)) := by
          rw [← hρ_eq]
      _ ≤ traceDistance (Uᴴ * σ₀ * U) (Uᴴ * (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ) * U) :=
          traceDistance_partialTraceRight_le _ _
      _ = traceDistance σ₀ (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ) := by
          have hU' : Uᴴ ∈ unitaryGroup (ι × κ) ℂ := by
            rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_conjTranspose]
            exact Matrix.mem_unitaryGroup_iff.mp hU
          simpa [conjTranspose_conjTranspose] using
            traceDistance_conj_unitary hU' σ₀ (U * (ρ ⊗ₖ pureState (ket a₀)) * Uᴴ)
      _ = traceDistance (partialTraceRight (pureState v₀ + pureState v₁))
            (partialTraceRight (pureState Φ)) := by rw [hpt_dec, hΦ_pt]
      _ ≤ traceDistance (pureState v₀ + pureState v₁) (pureState Φ) :=
          traceDistance_partialTraceRight_le _ _
      _ = ‖v₀‖ * ‖v₁‖ := by rw [← hv_add, traceDistance_decohere_orth v₀ v₁ hv_orth]
      _ = Real.sqrt (ε * (1 - ε)) := by
          rw [← Real.sqrt_sq (norm_nonneg v₀), ← Real.sqrt_sq (norm_nonneg v₁),
            ← Real.sqrt_mul (sq_nonneg _), hv0_sq, hv1_sq, mul_comm]
  refine ⟨hρ'_dm, htd, htd.trans (Real.sqrt_le_sqrt ?_)⟩
  nlinarith

/-! ### Explicit Naimark Dilation Unitary and POVM Gentle Measurement -/

/-- The explicit Naimark dilation unitary on `ι × Bool` for a 2-outcome POVM `M`:
`U = [[√E₀, -√E₁], [√E₁, √E₀]]`. -/
noncomputable def povmDilationUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.of fun p q =>
    match p.2, q.2 with
    | false, false => CFC.sqrt (M.effect false) p.1 q.1
    | false, true => -CFC.sqrt (M.effect true) p.1 q.1
    | true, false => CFC.sqrt (M.effect true) p.1 q.1
    | true, true => CFC.sqrt (M.effect false) p.1 q.1

/-- The two effects of a 2-outcome POVM commute, hence so do their positive square roots. -/
theorem povm_sqrt_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : POVM Bool ι) :
    CFC.sqrt (M.effect false) * CFC.sqrt (M.effect true) =
      CFC.sqrt (M.effect true) * CFC.sqrt (M.effect false) := by
  have hsum : M.effect false + M.effect true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using M.sum_effect
  have he1 : M.effect true = 1 - M.effect false := eq_sub_of_add_eq' hsum
  have hH := (M.posSemidef false).isHermitian
  set lam : ι → ℝ := hH.eigenvalues
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitaryGroup ι ℂ := hH.eigenvectorUnitary.prop
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hspec : M.effect false = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ :=
    hH.spectral_theorem
  have heig0 : ∀ i, 0 ≤ lam i := (M.posSemidef false).eigenvalues_nonneg
  have heig1 : ∀ i, lam i ≤ 1 := by
    intro i
    have h1 : (1 - M.effect false).PosSemidef := he1 ▸ M.posSemidef true
    have hdiag : (Uᴴ * (1 - M.effect false) * U).PosSemidef := by
      have := h1.mul_mul_conjTranspose_same Uᴴ
      rwa [conjTranspose_conjTranspose] at this
    have heq : Uᴴ * (1 - M.effect false) * U =
        Matrix.diagonal fun j => ((1 - lam j : ℝ) : ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU', hspec]
      simp only [Matrix.mul_assoc, hUU', Matrix.mul_one]
      rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul]
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
    rw [heq, Matrix.posSemidef_diagonal_iff] at hdiag
    have hi := (Complex.nonneg_iff.mp (hdiag i)).1
    simp only [Complex.ofReal_re] at hi
    linarith
  let S₀ : Matrix ι ι ℂ := U * Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ)) * Uᴴ
  let S₁ : Matrix ι ι ℂ :=
    U * Matrix.diagonal (fun i => (Real.sqrt (1 - lam i) : ℂ)) * Uᴴ
  have hS₀_psd : S₀.PosSemidef :=
    (Matrix.posSemidef_diagonal_iff.mpr fun i =>
      Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩).mul_mul_conjTranspose_same U
  have hS₁_psd : S₁.PosSemidef :=
    (Matrix.posSemidef_diagonal_iff.mpr fun i =>
      Complex.nonneg_iff.mpr ⟨Real.sqrt_nonneg _, rfl⟩).mul_mul_conjTranspose_same U
  have hS₀_sq : S₀ * S₀ = M.effect false := by
    simp only [S₀, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i => (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ)) =
        fun i => (lam i : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (heig0 i)]
    rw [hdiag, ← Matrix.mul_assoc, hspec]
  have hS₁_sq : S₁ * S₁ = M.effect true := by
    simp only [S₁, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      Matrix.diagonal_mul_diagonal]
    have hdiag : (fun i => (Real.sqrt (1 - lam i) : ℂ) * (Real.sqrt (1 - lam i) : ℂ)) =
        fun i => ((1 - lam i : ℝ) : ℂ) := by
      funext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [heig1 i])]
    rw [hdiag, ← Matrix.mul_assoc, he1, hspec]
    have h1 : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    conv_rhs => rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
  have hA : CFC.sqrt (M.effect false) = S₀ :=
    (CFC.sqrt_eq_iff (M.effect false) S₀
      (Matrix.nonneg_iff_posSemidef.mpr (M.posSemidef false))
      (Matrix.nonneg_iff_posSemidef.mpr hS₀_psd)).mpr hS₀_sq
  have hB : CFC.sqrt (M.effect true) = S₁ :=
    (CFC.sqrt_eq_iff (M.effect true) S₁
      (Matrix.nonneg_iff_posSemidef.mpr (M.posSemidef true))
      (Matrix.nonneg_iff_posSemidef.mpr hS₁_psd)).mpr hS₁_sq
  rw [hA, hB]
  simp only [S₀, S₁, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), ← Matrix.mul_assoc (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  ext a b
  by_cases hab : a = b
  · subst hab; simp [mul_comm]
  · simp [Matrix.diagonal_apply_ne _ hab]

/-- The Naimark dilation block matrix is unitary. -/
theorem povmDilationUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) :
    povmDilationUnitary M ∈ unitaryGroup (ι × Bool) ℂ := by
  set A := CFC.sqrt (M.effect false)
  set B := CFC.sqrt (M.effect true)
  have hAH : Aᴴ = A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hBH : Bᴴ = B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hAsq : A * A = M.effect false :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (M.posSemidef false))
  have hBsq : B * B = M.effect true :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (M.posSemidef true))
  have hsum : A * A + B * B = 1 := by
    rw [hAsq, hBsq]
    simpa [Fintype.sum_bool, add_comm] using M.sum_effect
  have hcomm : A * B = B * A := povm_sqrt_comm M
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext ⟨i, bi⟩ ⟨j, bj⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    povmDilationUnitary, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  cases bi <;> cases bj
  · have h : (Aᴴ * A + Bᴴ * B) i j = (1 : Matrix ι ι ℂ) i j := by rw [hAH, hBH, hsum]
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    rw [Finset.sum_add_distrib, add_comm]
    simpa [A, B] using h
  · have h : (Bᴴ * A - Aᴴ * B) i j = 0 := by rw [hAH, hBH, hcomm, sub_self, Matrix.zero_apply]
    simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply] at h
    simp only [Bool.false_eq_true, and_false, ↓reduceIte, mul_neg, ← sub_eq_add_neg,
      Finset.sum_sub_distrib]
    simpa [A, B] using h
  · have h : (Aᴴ * B - Bᴴ * A) i j = 0 := by rw [hAH, hBH, hcomm, sub_self, Matrix.zero_apply]
    simp only [Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply] at h
    simp only [Bool.true_eq_false, and_false, ↓reduceIte, star_neg, neg_mul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    simpa [A, B] using h
  · have h : (Aᴴ * A + Bᴴ * B) i j = (1 : Matrix ι ι ℂ) i j := by rw [hAH, hBH, hsum]
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    simp only [and_true, mul_neg, Finset.sum_add_distrib]
    simpa [A, B] using h

/-- The gentle post-measurement unnormalized state conditioned on outcome `b` of a 2-outcome
POVM `M`, implemented via the Naimark dilation unitary `povmDilationUnitary M` and uncomputation. -/
noncomputable def povmBranchState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) (b : Bool) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let U := povmDilationUnitary M
  let P := outcomeProj (fun p : ι × Bool => p.2) b
  partialTraceRight (Uᴴ * (P * (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ) * P) * U)

/-- The trace of `povmBranchState M b ρ` equals `M.densityProb ρ b`. -/
theorem trace_povmBranchState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) (b : Bool) (ρ : Matrix ι ι ℂ) :
    (povmBranchState M b ρ).trace.re = M.densityProb ρ b := by
  set U := povmDilationUnitary M
  have hU : U ∈ unitaryGroup (ι × Bool) ℂ := povmDilationUnitary_mem_unitaryGroup M
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  set P := outcomeProj (fun p : ι × Bool => p.2) b
  have htr : (povmBranchState M b ρ).trace =
      (P * (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ)).trace := by
    change (partialTraceRight
      (Uᴴ * (P * (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ) * P) * U)).trace = _
    rw [trace_partialTraceRight, Matrix.trace_mul_cycle, hUU, Matrix.one_mul,
      Matrix.trace_mul_cycle, outcomeProj_mul_self]
  rw [htr]
  have hcalc : (P * (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ)).trace = (M.effect b * ρ).trace := by
    set A := CFC.sqrt (M.effect b)
    have hAH : Aᴴ = A :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have hAsq : A * A = M.effect b :=
      CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (M.posSemidef b))
    have hblock : ∀ i j : ι,
        (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ) (i, b) (j, b) = (A * ρ * Aᴴ) i j := by
      intro i j
      have hUb : ∀ x y : ι, U (x, b) (y, false) = A x y := by
        intro x y; cases b <;> rfl
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
        Matrix.kroneckerMap_apply, pureState_apply, ket_apply, conjTranspose_apply,
        Bool.true_eq_false, ↓reduceIte, hUb, star_zero, star_one, mul_zero, zero_mul, mul_one,
        zero_add, Finset.sum_const_zero]
    have htr1 : (P * (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ)).trace = (A * ρ * Aᴴ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fintype.sum_bool,
        P, outcomeProj, Matrix.diagonal_mul]
      cases b
      · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, one_mul, zero_add]
        exact Finset.sum_congr rfl fun i _ => hblock i i
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, add_zero]
        exact Finset.sum_congr rfl fun i _ => hblock i i
    rw [htr1, Matrix.trace_mul_cycle, hAH, hAsq]
  rw [hcalc]
  rfl

/-- `povmBranchState` preserves positive semidefiniteness. -/
theorem posSemidef_povmBranchState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) (b : Bool) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (povmBranchState M b ρ).PosSemidef := by
  set U := povmDilationUnitary M
  set P := outcomeProj (fun p : ι × Bool => p.2) b
  have h1 : (ρ ⊗ₖ pureState (ket false)).PosSemidef :=
    hρ.kronecker (posSemidef_pureState (ket false))
  have h2 : (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ).PosSemidef :=
    h1.mul_mul_conjTranspose_same U
  have h3 : (P * (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ) * P).PosSemidef := by
    have := h2.mul_mul_conjTranspose_same P
    rwa [outcomeProj_conjTranspose] at this
  have h4 : (Uᴴ * (P * (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ) * P) * U).PosSemidef := by
    have := h3.mul_mul_conjTranspose_same Uᴴ
    rwa [conjTranspose_conjTranspose] at this
  exact posSemidef_partialTraceRight h4

/-- `povmBranchState` is additive and `ℝ`-homogeneous in `ρ`. -/
theorem povmBranchState_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) (b : Bool) (ρ σ : Matrix ι ι ℂ) :
    povmBranchState M b (ρ + σ) = povmBranchState M b ρ + povmBranchState M b σ := by
  simp only [povmBranchState, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul,
    partialTraceRight_add]

theorem povmBranchState_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) (b : Bool) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    povmBranchState M b (c • ρ) = c • povmBranchState M b ρ := by
  simp only [povmBranchState, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
    partialTraceRight_smul]

/-- The full (non-postselected) gentle measurement channel for a 2-outcome POVM `M`:
`Φ_M(ρ) = povmBranchState M false ρ + povmBranchState M true ρ`. -/
noncomputable def povmChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  povmBranchState M false ρ + povmBranchState M true ρ

/-- `povmChannel M` is contractive in trace distance. -/
theorem traceDistance_povmChannel_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM Bool ι) (ρ σ : Matrix ι ι ℂ) :
    traceDistance (povmChannel M ρ) (povmChannel M σ) ≤ traceDistance ρ σ := by
  set U := povmDilationUnitary M
  have hU : U ∈ unitaryGroup (ι × Bool) ℂ := povmDilationUnitary_mem_unitaryGroup M
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hK : ∑ b : Bool, (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U)ᴴ *
      (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U) = 1 := by
    rw [Fintype.sum_bool]
    have hterm : ∀ b : Bool,
        (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U)ᴴ *
          (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U) =
        Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U := by
      intro b
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, outcomeProj_conjTranspose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul,
        ← Matrix.mul_assoc (outcomeProj _ b), outcomeProj_mul_self]
    rw [hterm true, hterm false, ← Matrix.add_mul, ← Matrix.mul_add,
      add_comm (outcomeProj _ true), outcomeProj_add, Matrix.mul_one, hUU']
  have hch : ∀ τ : Matrix ι ι ℂ,
      povmChannel M τ = partialTraceRight
        (∑ b : Bool, (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U) *
          (τ ⊗ₖ pureState (ket false)) *
          (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U)ᴴ) := by
    intro τ
    rw [povmChannel, povmBranchState, povmBranchState, ← partialTraceRight_add, Fintype.sum_bool,
      add_comm]
    congr 1
    simp only [U, conjTranspose_mul, conjTranspose_conjTranspose, outcomeProj_conjTranspose,
      Matrix.mul_assoc]
  rw [hch ρ, hch σ]
  calc traceDistance _ _
      ≤ traceDistance
          (∑ b : Bool, (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U) *
            (ρ ⊗ₖ pureState (ket false)) *
            (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U)ᴴ)
          (∑ b : Bool, (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U) *
            (σ ⊗ₖ pureState (ket false)) *
            (Uᴴ * outcomeProj (fun p : ι × Bool => p.2) b * U)ᴴ) :=
        traceDistance_partialTraceRight_le _ _
    _ ≤ traceDistance (ρ ⊗ₖ pureState (ket false)) (σ ⊗ₖ pureState (ket false)) :=
        traceDistance_kraus_le Finset.univ _ hK _ _
    _ = traceDistance ρ σ := by
        let V : Matrix (ι × Bool) ι ℂ := Matrix.of fun p j =>
          if p.1 = j ∧ p.2 = false then 1 else 0
        have hV : Vᴴ * V = 1 := by
          ext i j
          simp only [Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply,
            Fintype.sum_prod_type, Fintype.sum_bool, Matrix.one_apply]
          simp [eq_comm]
        have hVconj : ∀ τ : Matrix ι ι ℂ, densityConj V τ = τ ⊗ₖ pureState (ket false) := by
          intro τ
          ext ⟨i, bi⟩ ⟨j, bj⟩
          simp only [densityConj_apply, Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply,
            Matrix.kroneckerMap_apply, pureState_apply, ket_apply]
          cases bi <;> cases bj <;> simp
        rw [← hVconj ρ, ← hVconj σ, traceDistance_densityConj hV]

/-- Gentle measurement lemma (POVM form): for any 2-outcome POVM `M` and mixed state `ρ`
yielding outcome `b` with probability at least `1 - ε`, the recovered state `povmChannel M ρ`
satisfies `‖povmChannel M ρ - ρ‖_tr ≤ √ε`. -/
theorem almostAsGoodAsNew_povm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (M : POVM Bool ι) (b : Bool) {ε : ℝ}
    (hprob : 1 - ε ≤ M.densityProb ρ b) :
    IsDensityMatrix (povmChannel M ρ) ∧ traceDistance (povmChannel M ρ) ρ ≤ Real.sqrt ε := by
  set ε' := 1 - M.densityProb ρ b
  have hε'_le : ε' ≤ ε := by linarith
  have hε'_eq : M.densityProb ρ b = 1 - ε' := by ring
  set U := povmDilationUnitary M
  have hU : U ∈ unitaryGroup (ι × Bool) ℂ := povmDilationUnitary_mem_unitaryGroup M
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let P : ι × Bool → Bool := fun p => p.2 ^^ b
  have hP_false : outcomeProj P false = outcomeProj (fun p : ι × Bool => p.2) b := by
    ext p q
    simp only [outcomeProj, P]
    by_cases hpq : p = q
    · subst hpq; cases p.2 <;> cases b <;> simp
    · simp [diagonal_apply_ne _ hpq]
  have hP_true : outcomeProj P true = outcomeProj (fun p : ι × Bool => p.2) (!b) := by
    ext p q
    simp only [outcomeProj, P]
    by_cases hpq : p = q
    · subst hpq; cases p.2 <;> cases b <;> simp
    · simp [diagonal_apply_ne _ hpq]
  have htr : (outcomeProj P false * (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ)).trace.re = 1 - ε' := by
    rw [hP_false, ← hε'_eq, ← trace_povmBranchState M b ρ]
    change _ = (partialTraceRight (Uᴴ * (outcomeProj (fun p : ι × Bool => p.2) b *
      (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ) *
      outcomeProj (fun p : ι × Bool => p.2) b) * U)).trace.re
    congr 1
    rw [trace_partialTraceRight, Matrix.trace_mul_cycle, hUU, Matrix.one_mul,
      Matrix.trace_mul_cycle, outcomeProj_mul_self]
  have hres := almostAsGoodAsNew_unitary hρ false hU P htr
  have heq : partialTraceRight (Uᴴ * (outcomeProj P false *
      (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ) * outcomeProj P false + outcomeProj P true *
      (U * (ρ ⊗ₖ pureState (ket false)) * Uᴴ) * outcomeProj P true) * U) = povmChannel M ρ := by
    rw [hP_false, hP_true, Matrix.mul_add, Matrix.add_mul, partialTraceRight_add]
    cases b
    · rfl
    · rw [add_comm]; rfl
  dsimp only at hres
  rw [heq] at hres
  exact ⟨hres.1, hres.2.2.trans (Real.sqrt_le_sqrt hε'_le)⟩

/-! ### Sequential Postselection and Quantum Union Bound -/

/-- Sequentially apply postselected gentle POVM branches `[(M₁, b₁), …, (M_t, b_t)]` to a matrix
`σ`. Its trace is the joint probability of observing `(b₁, …, b_t)` sequentially on `σ`. -/
noncomputable def seqPostselect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (steps : List (POVM Bool ι × Bool)) (σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  steps.foldl (fun acc step => povmBranchState step.1 step.2 acc) σ

@[simp] theorem seqPostselect_nil {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ) :
    seqPostselect [] σ = σ := by
  simp [seqPostselect]

@[simp] theorem seqPostselect_concat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (steps : List (POVM Bool ι × Bool)) (step : POVM Bool ι × Bool) (σ : Matrix ι ι ℂ) :
    seqPostselect (steps ++ [step]) σ = povmBranchState step.1 step.2 (seqPostselect steps σ) := by
  simp [seqPostselect, List.foldl_append]

theorem posSemidef_seqPostselect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (steps : List (POVM Bool ι × Bool)) {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    (seqPostselect steps σ).PosSemidef := by
  induction steps using List.reverseRecOn with
  | nil => exact hσ
  | append_singleton l s ih =>
    rw [seqPostselect_concat]
    exact posSemidef_povmBranchState s.1 s.2 ih

theorem seqPostselect_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (steps : List (POVM Bool ι × Bool)) (ρ σ : Matrix ι ι ℂ) :
    seqPostselect steps (ρ + σ) = seqPostselect steps ρ + seqPostselect steps σ := by
  induction steps using List.reverseRecOn with
  | nil => rfl
  | append_singleton l s ih =>
    simp only [seqPostselect_concat, ih, povmBranchState_add]

theorem seqPostselect_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (steps : List (POVM Bool ι × Bool)) (c : ℂ) (σ : Matrix ι ι ℂ) :
    seqPostselect steps (c • σ) = c • seqPostselect steps σ := by
  induction steps using List.reverseRecOn with
  | nil => rfl
  | append_singleton l s ih =>
    simp only [seqPostselect_concat, ih, povmBranchState_smul]

/-- Monotonicity of sequential postselection probability in the Loewner order: if `σ - ρ` is
positive semidefinite, then `Tr(seqPostselect steps ρ) ≤ Tr(seqPostselect steps σ)`. -/
theorem trace_seqPostselect_le_of_posSemidef_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (steps : List (POVM Bool ι × Bool)) {ρ σ : Matrix ι ι ℂ}
    (hsub : (σ - ρ).PosSemidef) :
    (seqPostselect steps ρ).trace.re ≤ (seqPostselect steps σ).trace.re := by
  have h1 : seqPostselect steps σ = seqPostselect steps ρ + seqPostselect steps (σ - ρ) := by
    rw [← seqPostselect_add, add_sub_cancel]
  have h2 : (seqPostselect steps (σ - ρ)).PosSemidef := posSemidef_seqPostselect steps hsub
  have htr : 0 ≤ (seqPostselect steps (σ - ρ)).trace.re :=
    (Complex.nonneg_iff.mp h2.trace_nonneg).1
  rw [h1, Matrix.trace_add, Complex.add_re]
  linarith

/-- For any density matrix `ρ` on `ι`, the identity `1` dominates `ρ` in the Loewner order:
`(1 - ρ).PosSemidef`. -/
theorem posSemidef_one_sub_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (1 - ρ).PosSemidef := by
  have hH := hρ.posSemidef.isHermitian
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitaryGroup ι ℂ := hH.eigenvectorUnitary.prop
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hspec : ρ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ :=
    hH.spectral_theorem
  have heig : ∀ i, hH.eigenvalues i ≤ 1 := by
    intro i
    have hnonneg : ∀ j, 0 ≤ hH.eigenvalues j := hρ.posSemidef.eigenvalues_nonneg
    have hsum : ∑ j, hH.eigenvalues j = 1 := by
      have ht : (∑ j, (hH.eigenvalues j : ℂ)) = 1 := by
        calc ∑ j, (hH.eigenvalues j : ℂ)
            = (Matrix.diagonal fun j => (hH.eigenvalues j : ℂ)).trace :=
              (Matrix.trace_diagonal _).symm
          _ = (U * Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * Uᴴ).trace := by
              rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
          _ = ρ.trace := by rw [← hspec]
          _ = 1 := hρ.trace_eq_one
      exact_mod_cast ht
    exact (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans_eq hsum
  have h1 : (1 - ρ) = U * Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have hI : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    conv_lhs => rw [hI, hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab]
  rw [h1]
  exact (Matrix.posSemidef_diagonal_iff.mpr fun i =>
    Complex.nonneg_iff.mpr ⟨by simp; linarith [heig i], by simp⟩).mul_mul_conjTranspose_same U

/-- **Sequential Quantum Union Bound:** If each 2-outcome POVM `M_t` in `steps` outputs `b_t` on
`ρ` with probability at least `1 - ε`, then applying all `T = steps.length` gentle measurements
sequentially to `ρ` succeeds simultaneously with probability at least
`1 - T * ε - T^2 * √ε`. -/
theorem trace_seqPostselect_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (steps : List (POVM Bool ι × Bool)) {ε : ℝ}
    (hsteps : ∀ s ∈ steps, 1 - ε ≤ s.1.densityProb ρ s.2) :
    1 - (steps.length : ℝ) * ε - (steps.length : ℝ) ^ 2 * Real.sqrt ε ≤
      (seqPostselect steps ρ).trace.re := by
  -- Track both the unnormalized postselected state `σ_t` and the full sequentially-evolved
  -- density matrix `τ_t` (without postselection).
  suffices h : ∃ τ : Matrix ι ι ℂ,
      IsDensityMatrix τ ∧
      traceDistance τ ρ ≤ (steps.length : ℝ) * Real.sqrt ε ∧
      (τ - seqPostselect steps ρ).PosSemidef ∧
      1 - (steps.length : ℝ) * ε - (steps.length : ℝ) ^ 2 * Real.sqrt ε ≤
        (seqPostselect steps ρ).trace.re by
    obtain ⟨_, _, _, _, htr⟩ := h
    exact htr
  induction steps using List.reverseRecOn with
  | nil =>
    refine ⟨ρ, hρ, by simp [traceDistance_self], ?_, ?_⟩
    · simp only [seqPostselect_nil, sub_self]; exact PosSemidef.zero
    · simp [hρ.trace_eq_one]
  | append_singleton l s ih =>
    rcases s with ⟨M, b⟩
    have hl : ∀ t ∈ l, 1 - ε ≤ t.1.densityProb ρ t.2 := fun t ht =>
      hsteps t (List.mem_append_left _ ht)
    have hs : 1 - ε ≤ M.densityProb ρ b := hsteps (M, b) (List.mem_append_right _ (by simp))
    obtain ⟨τ, hτ_dm, hτ_dist, hτ_sub, hσ_tr⟩ := ih hl
    set τ' := povmChannel M τ
    have hgent := almostAsGoodAsNew_povm hρ M b hs
    -- `τ'` is a density matrix (channel preserves density matrices).
    have hτ'_dm : IsDensityMatrix τ' := by
      have h0 := posSemidef_povmBranchState M false hτ_dm.posSemidef
      have h1 := posSemidef_povmBranchState M true hτ_dm.posSemidef
      refine ⟨h0.add h1, ?_⟩
      have htr_re : τ'.trace.re = 1 := by
        rw [show τ' = povmBranchState M false τ + povmBranchState M true τ from rfl,
          Matrix.trace_add, Complex.add_re, trace_povmBranchState, trace_povmBranchState]
        have := M.sum_densityProb τ
        rw [Fintype.sum_bool, add_comm, hτ_dm.trace_eq_one, Complex.one_re] at this
        exact this
      have htr_im : τ'.trace.im = 0 :=
        ((Complex.nonneg_iff.mp (h0.add h1).trace_nonneg).2).symm
      exact Complex.ext htr_re htr_im
    -- Trace distance grows by at most `√ε`.
    have hτ'_dist : traceDistance τ' ρ ≤ ((l ++ [(M, b)]).length : ℝ) * Real.sqrt ε := by
      have hlen : ((l ++ [(M, b)]).length : ℝ) = (l.length : ℝ) + 1 := by simp
      rw [hlen, add_mul, one_mul]
      calc traceDistance (povmChannel M τ) ρ
          ≤ traceDistance (povmChannel M τ) (povmChannel M ρ) +
              traceDistance (povmChannel M ρ) ρ := traceDistance_triangle _ _ _
        _ ≤ traceDistance τ ρ + Real.sqrt ε :=
            add_le_add (traceDistance_povmChannel_le M τ ρ) hgent.2
        _ ≤ (l.length : ℝ) * Real.sqrt ε + Real.sqrt ε := by linarith
    -- `τ' - seqPostselect (l ++ [(M, b)]) ρ` is PSD.
    have hτ'_sub : (τ' - seqPostselect (l ++ [(M, b)]) ρ).PosSemidef := by
      rw [seqPostselect_concat]
      have hsplit : τ' - povmBranchState M b (seqPostselect l ρ) =
          povmBranchState M b (τ - seqPostselect l ρ) + povmBranchState M (!b) τ := by
        have hch : τ' = povmBranchState M b τ + povmBranchState M (!b) τ := by
          cases b <;> simp [τ', povmChannel, add_comm]
        have hadd : povmBranchState M b τ =
            povmBranchState M b (seqPostselect l ρ) +
              povmBranchState M b (τ - seqPostselect l ρ) := by
          rw [← povmBranchState_add, add_sub_cancel]
        rw [hch, hadd]; abel
      rw [hsplit]
      exact (posSemidef_povmBranchState M b hτ_sub).add
        (posSemidef_povmBranchState M (!b) hτ_dm.posSemidef)
    -- Lower bound the trace of `seqPostselect (l ++ [(M, b)]) ρ`.
    have hdrop : (seqPostselect l ρ).trace.re - (seqPostselect (l ++ [(M, b)]) ρ).trace.re ≤
        ε + (l.length : ℝ) * Real.sqrt ε := by
      rw [seqPostselect_concat]
      have hstep_sum : (seqPostselect l ρ).trace.re =
          (povmBranchState M b (seqPostselect l ρ)).trace.re +
            (povmBranchState M (!b) (seqPostselect l ρ)).trace.re := by
        rw [trace_povmBranchState, trace_povmBranchState]
        have := M.sum_densityProb (seqPostselect l ρ)
        rw [Fintype.sum_bool] at this
        cases b <;> simp at this ⊢ <;> linarith
      have hfail_le : (povmBranchState M (!b) (seqPostselect l ρ)).trace.re ≤
          M.densityProb τ (!b) := by
        rw [trace_povmBranchState]
        have hsub_tr : 0 ≤ (povmBranchState M (!b) (τ - seqPostselect l ρ)).trace.re :=
          (Complex.nonneg_iff.mp
            (posSemidef_povmBranchState M (!b) hτ_sub).trace_nonneg).1
        rw [trace_povmBranchState] at hsub_tr
        have hlin : M.densityProb τ (!b) =
            M.densityProb (seqPostselect l ρ) (!b) +
              M.densityProb (τ - seqPostselect l ρ) (!b) := by
          rw [← POVM.densityProb_add, add_sub_cancel]
        linarith
      have hfail_ρ : M.densityProb ρ (!b) ≤ ε := by
        have := M.sum_densityProb ρ
        rw [Fintype.sum_bool, hρ.trace_eq_one, Complex.one_re] at this
        cases b <;> simp at hs ⊢ <;> linarith
      have hdiff : |M.densityProb τ (!b) - M.densityProb ρ (!b)| ≤ traceDistance τ ρ := by
        simpa [Finset.sum_singleton] using
          POVM.abs_sum_densityProb_sub_le_traceDistance M {(!b)} hτ_dm hρ
      have hfail_τ : M.densityProb τ (!b) ≤ ε + (l.length : ℝ) * Real.sqrt ε := by
        linarith [(abs_le.mp hdiff).2, hfail_ρ, hτ_dist]
      linarith
    have hlen : ((l ++ [(M, b)]).length : ℝ) = (l.length : ℝ) + 1 := by simp
    refine ⟨τ', hτ'_dm, hτ'_dist, hτ'_sub, ?_⟩
    rw [hlen]
    have hsqrt_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    nlinarith

/-- **Maximally Mixed State Postselection Lower Bound:** If a pure/mixed state `ρ` on `K` qubits
passes every step in `steps` with probability at least `1 - ε`, then running `steps` sequentially
on the maximally mixed state `2^{-K} • 1` yields all outcomes simultaneously with probability at
least `(1 - T * ε - T^2 * √ε) / 2^K`. -/
theorem trace_seqPostselect_maxMixed_ge {K : ℕ}
    {ρ : Matrix (Fin K → Bool) (Fin K → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (steps : List (POVM Bool (Fin K → Bool) × Bool)) {ε : ℝ}
    (hsteps : ∀ s ∈ steps, 1 - ε ≤ s.1.densityProb ρ s.2) :
    (1 - (steps.length : ℝ) * ε - (steps.length : ℝ) ^ 2 * Real.sqrt ε) / (2 : ℝ) ^ K ≤
      (seqPostselect steps
        ((((2 : ℝ) ^ K)⁻¹ : ℂ) • (1 : Matrix (Fin K → Bool) (Fin K → Bool) ℂ))).trace.re := by
  have h1 := trace_seqPostselect_le_of_posSemidef_sub steps
    (posSemidef_one_sub_of_isDensityMatrix hρ)
  have h2 := trace_seqPostselect_ge hρ steps hsteps
  have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  rw [seqPostselect_smul, Matrix.trace_smul, smul_eq_mul]
  have hcast : ((((2 : ℝ) ^ K)⁻¹ : ℂ) * (seqPostselect steps 1).trace).re =
      ((2 : ℝ) ^ K)⁻¹ * (seqPostselect steps 1).trace.re := by
    have hEq : ((((2 : ℝ) ^ K)⁻¹ : ℂ)) = ((((2 : ℝ) ^ K)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hEq, Complex.re_ofReal_mul]
  rw [hcast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h2.trans h1) (inv_nonneg.mpr hpos.le)

/-! ### Parallel Tensor-Power POVM Amplification -/

/-- The `r`-fold Kronecker tensor power of a matrix `A` on `Fin k → Bool`, reindexed to
`Fin (r * k) → Bool`. -/
noncomputable def matrixTensorPower {k : ℕ} (r : ℕ)
    (A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin (r * k) → Bool) (Fin (r * k) → Bool) ℂ :=
  Matrix.of fun u v =>
    ∏ j : Fin r, A (fun i : Fin k => u ⟨j.1 * k + i.1, by nlinarith [j.2, i.2]⟩)
                   (fun i : Fin k => v ⟨j.1 * k + i.1, by nlinarith [j.2, i.2]⟩)

/-- Reindexing `Fin (r * k) → Bool` to `Fin r → Fin k → Bool`. -/
def blockEquiv (r k : ℕ) : (Fin (r * k) → Bool) ≃ (Fin r → Fin k → Bool) where
  toFun u j i := u ⟨j.1 * k + i.1, by nlinarith [j.2, i.2]⟩
  invFun f p := f ⟨p.1 / k, Nat.div_lt_of_lt_mul (by linarith [p.2, mul_comm r k])⟩
                  ⟨p.1 % k, Nat.mod_lt p.1 (by
                    rcases Nat.eq_zero_or_pos k with rfl | hk
                    · exact absurd p.2 (by simp)
                    · exact hk)⟩
  left_inv u := by
    funext ⟨p, hp⟩
    dsimp only
    congr 1
    exact Fin.ext (Nat.div_add_mod' p k)
  right_inv f := by
    funext j i
    dsimp only
    have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    have h1 : (j.1 * k + i.1) / k = j.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt i.2, zero_add]
    have h2 : (j.1 * k + i.1) % k = i.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    congr 1
    · exact Fin.ext h1
    · exact Fin.ext h2

/-- Helper: finite-family tensor product of PSD matrices is PSD. -/
theorem posSemidef_piTensor {r : ℕ} {ι : Type*}
    (A : Fin r → Matrix ι ι ℂ) (hA : ∀ j, (A j).PosSemidef) :
    (Matrix.of fun u v : Fin r → ι => ∏ j : Fin r, A j (u j) (v j)).PosSemidef := by
  induction r with
  | zero =>
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext u v; simp
    · simp only [dotProduct, mulVec, Matrix.of_apply, Finset.univ_eq_empty, Finset.prod_empty,
        one_mul, Pi.star_apply]
      have h : ∀ u : Fin 0 → ι, star (x u) * x u = ((Complex.normSq (x u) : ℝ) : ℂ) := fun u => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have huniv : (Finset.univ : Finset (Fin 0 → ι)) = {default} := by
        ext f; simp [Subsingleton.elim f default]
      rw [huniv, Finset.sum_singleton, Finset.sum_singleton, h]
      exact Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩
  | succ r ih =>
    let e : (Fin (r + 1) → ι) ≃ ι × (Fin r → ι) := (Fin.consEquiv (fun _ => ι)).symm
    have hsub : (Matrix.of fun u v : Fin (r + 1) → ι => ∏ j : Fin (r + 1), A j (u j) (v j)) =
        (A 0 ⊗ₖ Matrix.of fun u v : Fin r → ι => ∏ j : Fin r, A j.succ (u j) (v j)).submatrix
          e e := by
      ext u v
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Fin.prod_univ_succ]
      rfl
    rw [hsub]
    exact ((hA 0).kronecker (ih (fun j => A j.succ) (fun j => hA j.succ))).submatrix e

theorem posSemidef_matrixTensorPower {k : ℕ} (r : ℕ)
    {A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (hA : A.PosSemidef) :
    (matrixTensorPower r A).PosSemidef := by
  have hsub : matrixTensorPower r A =
      (Matrix.of fun u v : Fin r → Fin k → Bool => ∏ j : Fin r, A (u j) (v j)).submatrix
        (blockEquiv r k) (blockEquiv r k) := by
    ext u v; rfl
  rw [hsub]
  exact (posSemidef_piTensor (fun _ => A) (fun _ => hA)).submatrix (blockEquiv r k)

theorem trace_matrixTensorPower {k : ℕ} (r : ℕ)
    (A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    (matrixTensorPower r A).trace = A.trace ^ r := by
  rw [Matrix.trace]
  calc ∑ u : Fin (r * k) → Bool, (matrixTensorPower r A) u u
      = ∑ f : Fin r → Fin k → Bool, ∏ j : Fin r, A (f j) (f j) :=
        Fintype.sum_equiv (blockEquiv r k) _ _ (fun _ => rfl)
    _ = ∏ _j : Fin r, ∑ x : Fin k → Bool, A x x :=
        (Fintype.prod_sum (fun (_ : Fin r) (x : Fin k → Bool) => A x x)).symm
    _ = A.trace ^ r := by simp [Matrix.trace]

theorem isDensityMatrix_matrixTensorPower {k : ℕ} (r : ℕ)
    {ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (matrixTensorPower r ρ) :=
  ⟨posSemidef_matrixTensorPower r hρ.posSemidef, by
    rw [trace_matrixTensorPower, hρ.trace_eq_one, one_pow]⟩

/-- The `2 r`-fold majority-vote POVM constructed from a 2-outcome POVM `M`: outcome `true`
occurs when strictly more than `r` of the `2 r` copies yield `true`. -/
noncomputable def majorityPOVM {k : ℕ} (r : ℕ) (M : POVM Bool (Fin k → Bool)) :
    POVM Bool (Fin ((2 * r) * k) → Bool) where
  effect b :=
    ∑ s ∈ Finset.univ.filter (fun s : Fin (2 * r) → Bool =>
        decide (r < (Finset.univ.filter fun j => s j = true).card) = b),
      (Matrix.of fun u v : Fin (2 * r) → Fin k → Bool =>
        ∏ j : Fin (2 * r), M.effect (s j) (u j) (v j)).submatrix
        (blockEquiv (2 * r) k) (blockEquiv (2 * r) k)
  posSemidef b :=
    posSemidef_sum _ fun s _ =>
      (posSemidef_piTensor (fun j => M.effect (s j)) (fun j => M.posSemidef (s j))).submatrix _
  sum_effect := by
    rw [Fintype.sum_bool, ← Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by
      rw [h1] at h2; exact Bool.noConfusion h2))]
    have hunion :
        Finset.univ.filter (fun s : Fin (2 * r) → Bool =>
          decide (r < (Finset.univ.filter fun j => s j = true).card) = true) ∪
        Finset.univ.filter (fun s : Fin (2 * r) → Bool =>
          decide (r < (Finset.univ.filter fun j => s j = true).card) = false) = Finset.univ := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases decide (r < (Finset.univ.filter fun j => s j = true).card) <;> simp
    rw [hunion]
    ext u v
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← Fintype.prod_sum (fun j b => M.effect b (blockEquiv (2 * r) k u j)
      (blockEquiv (2 * r) k v j))]
    have hsum : ∀ j : Fin (2 * r),
        ∑ b : Bool, M.effect b (blockEquiv (2 * r) k u j) (blockEquiv (2 * r) k v j) =
          if blockEquiv (2 * r) k u j = blockEquiv (2 * r) k v j then 1 else 0 := by
      intro j
      have h := congrFun (congrFun M.sum_effect (blockEquiv (2 * r) k u j))
        (blockEquiv (2 * r) k v j)
      simpa [Matrix.sum_apply, Matrix.one_apply] using h
    simp_rw [hsum]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : blockEquiv (2 * r) k u ≠ blockEquiv (2 * r) k v :=
        fun h => huv ((blockEquiv (2 * r) k).injective h)
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      rw [ite_eq_right_iff.mpr (fun h => absurd h huv),
        Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h => absurd h hj)]

/-- The exact acceptance probability of `majorityPOVM r M` on `matrixTensorPower (2 * r) ρ`
is the binomial tail sum over bit strings of weight `> r` (when `ρ` is positive semidefinite). -/
theorem densityProb_majorityPOVM_eq {k : ℕ} (r : ℕ) (M : POVM Bool (Fin k → Bool))
    {ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (hρ : ρ.PosSemidef) (b : Bool) :
    (majorityPOVM r M).densityProb (matrixTensorPower (2 * r) ρ) b =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (2 * r) → Bool =>
          decide (r < (Finset.univ.filter fun j => s j = true).card) = b),
        ∏ j : Fin (2 * r), M.densityProb ρ (s j) := by
  simp only [POVM.densityProb, majorityPOVM, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have htr : (((Matrix.of fun u v : Fin (2 * r) → Fin k → Bool =>
        ∏ j : Fin (2 * r), M.effect (s j) (u j) (v j)).submatrix
        (blockEquiv (2 * r) k) (blockEquiv (2 * r) k)) *
      matrixTensorPower (2 * r) ρ).trace =
      ∏ j : Fin (2 * r), (M.effect (s j) * ρ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.of_apply, matrixTensorPower]
    calc ∑ u : Fin ((2 * r) * k) → Bool, ∑ w : Fin ((2 * r) * k) → Bool,
            (∏ j : Fin (2 * r), M.effect (s j) (blockEquiv (2 * r) k u j)
              (blockEquiv (2 * r) k w j)) *
            (∏ j : Fin (2 * r), ρ (blockEquiv (2 * r) k w j) (blockEquiv (2 * r) k u j))
        = ∑ u : Fin (2 * r) → Fin k → Bool, ∑ w : Fin (2 * r) → Fin k → Bool,
            ∏ j : Fin (2 * r), M.effect (s j) (u j) (w j) * ρ (w j) (u j) := by
          refine Fintype.sum_equiv (blockEquiv (2 * r) k) _ _ fun u => ?_
          refine Fintype.sum_equiv (blockEquiv (2 * r) k) _ _ fun w => ?_
          rw [← Finset.prod_mul_distrib]
      _ = ∑ u : Fin (2 * r) → Fin k → Bool, ∏ j : Fin (2 * r),
            ∑ w : Fin k → Bool, M.effect (s j) (u j) w * ρ w (u j) := by
          refine Finset.sum_congr rfl fun u _ =>
            (Fintype.prod_sum (fun j w => M.effect (s j) (u j) w * ρ w (u j))).symm
      _ = ∏ j : Fin (2 * r), ∑ u : Fin k → Bool,
            ∑ w : Fin k → Bool, M.effect (s j) u w * ρ w u :=
          (Fintype.prod_sum
            (fun j u => ∑ w : Fin k → Bool, M.effect (s j) u w * ρ w u)).symm
      _ = ∏ j : Fin (2 * r), (M.effect (s j) * ρ).trace := by
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [htr]
  have hreal : ∀ j : Fin (2 * r), (M.effect (s j) * ρ).trace =
      ((M.densityProb ρ (s j) : ℝ) : ℂ) := by
    intro j
    have hnn := (M.posSemidef (s j)).trace_mul_nonneg hρ
    exact Complex.ext (Complex.ofReal_re _).symm (by
      rw [Complex.ofReal_im]; exact ((Complex.nonneg_iff.mp hnn).2).symm)
  simp_rw [hreal, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- If `M` yields outcome `b` on density matrix `ρ` with probability at least `2 / 3`, then
`majorityPOVM r M` yields `b` on `ρ^{⊗ 2r}` with probability at least `1 - (8 / 9) ^ r`. -/
theorem one_sub_le_densityProb_majorityPOVM {k : ℕ} (r : ℕ)
    (M : POVM Bool (Fin k → Bool)) {ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (b : Bool) (hprob : 2 / 3 ≤ M.densityProb ρ b) :
    1 - (8 / 9 : ℝ) ^ r ≤ (majorityPOVM r M).densityProb (matrixTensorPower (2 * r) ρ) b := by
  have hdm := isDensityMatrix_matrixTensorPower (2 * r) hρ
  have hsum_maj : (majorityPOVM r M).densityProb (matrixTensorPower (2 * r) ρ) true +
      (majorityPOVM r M).densityProb (matrixTensorPower (2 * r) ρ) false = 1 := by
    have := (majorityPOVM r M).sum_densityProb (matrixTensorPower (2 * r) ρ)
    rwa [Fintype.sum_bool, hdm.trace_eq_one, Complex.one_re] at this
  have hq_nn : ∀ c : Bool, 0 ≤ M.densityProb ρ c := fun c => M.densityProb_nonneg hρ.posSemidef c
  have hq_sum : ∑ c : Bool, M.densityProb ρ c = 1 := by
    rw [M.sum_densityProb, hρ.trace_eq_one, Complex.one_re]
  cases b
  · have hfail : (majorityPOVM r M).densityProb (matrixTensorPower (2 * r) ρ) true ≤
        (8 / 9 : ℝ) ^ r := by
      rw [densityProb_majorityPOVM_eq r M hρ.posSemidef true]
      set S1 := Finset.univ.filter (fun s : Fin (2 * r) → Bool =>
        decide (r < (Finset.univ.filter fun j => s j = true).card) = true)
      set S2 := Finset.univ.filter (fun s : Fin (2 * r) → Bool =>
        (Finset.univ.filter fun j => s j ∈ ({false} : Finset Bool)).card ≤ r)
      have hsub : S1 ⊆ S2 := by
        intro s hs
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_singleton] at hs ⊢
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * r)))) (fun j => s j = true)
        rw [Finset.card_univ, Fintype.card_fin] at htot
        have heq : (Finset.univ.filter fun j : Fin (2 * r) => s j = false) =
            Finset.univ.filter fun j => ¬(s j = true) := by
          ext j; cases s j <;> simp
        rw [heq]; omega
      have hle1 : ∑ s ∈ S1, ∏ j, M.densityProb ρ (s j) ≤
          ∑ s ∈ S2, ∏ j, M.densityProb ρ (s j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => hq_nn _
      have hle2 : ∑ s ∈ S2, ∏ j, M.densityProb ρ (s j) ≤ (8 / 9 : ℝ) ^ r :=
        Cslib.sum_prod_le_of_card_filter_le (M.densityProb ρ) hq_nn hq_sum {false}
          (by simp only [Finset.sum_singleton]; linarith) r
      exact hle1.trans hle2
    linarith
  · have hfail : (majorityPOVM r M).densityProb (matrixTensorPower (2 * r) ρ) false ≤
        (8 / 9 : ℝ) ^ r := by
      rw [densityProb_majorityPOVM_eq r M hρ.posSemidef false]
      set S1 := Finset.univ.filter (fun s : Fin (2 * r) → Bool =>
        decide (r < (Finset.univ.filter fun j => s j = true).card) = false)
      set S2 := Finset.univ.filter (fun s : Fin (2 * r) → Bool =>
        (Finset.univ.filter fun j => s j ∈ ({true} : Finset Bool)).card ≤ r)
      have hsub : S1 ⊆ S2 := by
        intro s hs
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
          not_lt, Finset.mem_singleton] at hs ⊢
        exact hs
      have hle1 : ∑ s ∈ S1, ∏ j, M.densityProb ρ (s j) ≤
          ∑ s ∈ S2, ∏ j, M.densityProb ρ (s j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => hq_nn _
      have hle2 : ∑ s ∈ S2, ∏ j, M.densityProb ρ (s j) ≤ (8 / 9 : ℝ) ^ r :=
        Cslib.sum_prod_le_of_card_filter_le (M.densityProb ρ) hq_nn hq_sum {true}
          (by simp only [Finset.sum_singleton]; linarith) r
      exact hle1.trans hle2
    linarith

/-- `(8 / 9) ^ (6 * s) ≤ 2 ^ (-s)` for all `s : ℕ`. -/
theorem eight_ninths_pow_six_mul_le (s : ℕ) : ((8 : ℝ) / 9) ^ (6 * s) ≤ ((2 : ℝ) ^ s)⁻¹ := by
  rw [pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) s

end CslibFrontier.Foundations.Quantum.DensityMatrix
