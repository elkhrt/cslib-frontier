module

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Exact Pure-State Root Fidelity and Trace Distance

Establishes the exact pure-state root-fidelity and trace-distance identities on finite-dimensional
complex Euclidean spaces under standard Lean axioms.

## Main results

- `rootFidelity_pureState`: `rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖`.
- `traceDistance_pureState_eq`: for unit vectors `ψ, φ`,
  `traceDistance (pureState ψ) (pureState φ) = Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2)`.
-/

public section

namespace CslibFrontier.Foundations.Quantum

open Matrix Finset Cslib.Quantum
open scoped Kronecker BigOperators ComplexOrder

/-- The `rootFidelity` between two pure states `|ψ⟩⟨ψ|` and `|φ⟩⟨φ|` equals `|⟨ψ | φ⟩|`. -/
theorem rootFidelity_pureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ : EuclideanSpace ℂ ι) :
    rootFidelity (pureState ψ) (pureState φ) = ‖inner ℂ ψ φ‖ := by
  let ψ' : EuclideanSpace ℂ (ι × Unit) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodPUnit ι).symm ψ
  let φ' : EuclideanSpace ℂ (ι × Unit) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodPUnit ι).symm φ
  have hptψ : partialTraceRight (pureState ψ') = pureState ψ := by
    ext i j
    simp [partialTraceRight_apply, pureState_apply, ψ']
  have hptφ : partialTraceRight (pureState φ') = pureState φ := by
    ext i j
    simp [partialTraceRight_apply, pureState_apply, φ']
  rw [← hptψ, ← hptφ]
  have hle : ‖inner ℂ ψ φ‖ ≤
      rootFidelity (partialTraceRight (pureState ψ')) (partialTraceRight (pureState φ')) := by
    by_cases hz : inner ℂ ψ φ = 0
    · rw [hz, norm_zero]
      have h1 := inner_localUnitary_re_le_rootFidelity ψ' φ' (1 : Matrix Unit Unit ℂ) (one_mem _)
      have h0 : inner ℂ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ
          ψ'.ofLp)) φ' = 0 := by
        have hid : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ ψ'.ofLp) =
            ψ' := by
          ext p; simp
        rw [hid]
        simpa [ψ', φ', LinearIsometryEquiv.inner_map_map] using hz
      rw [h0, Complex.zero_re] at h1
      exact h1
    · let c : ℂ := inner ℂ ψ φ / (‖inner ℂ ψ φ‖ : ℂ)
      have hc_norm : ‖c‖ = 1 := by
        simp only [c, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        exact div_self (norm_ne_zero_iff.mpr hz)
      let U : Matrix Unit Unit ℂ := Matrix.of fun _ _ => c
      have hU : U ∈ unitaryGroup Unit ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        ext _ _
        simp only [Matrix.mul_apply, Fintype.sum_unique, star_eq_conjTranspose,
          Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply, ite_true, U]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]
        norm_num
      have hbound := inner_localUnitary_re_le_rootFidelity ψ' φ' U hU
      have hvec : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ'.ofLp) = c • ψ' := by
        ext ⟨i, u⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Matrix.of_apply, U, PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
          Fintype.sum_unique, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
      rw [hvec, inner_smul_left] at hbound
      have hin : inner ℂ ψ' φ' = inner ℂ ψ φ := by
        simp [ψ', φ', LinearIsometryEquiv.inner_map_map]
      rw [hin] at hbound
      have hcalc : (starRingEnd ℂ c * inner ℂ ψ φ).re = ‖inner ℂ ψ φ‖ := by
        have hne : (‖inner ℂ ψ φ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        simp only [c, map_div₀, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hne, Complex.ofReal_re]
      linarith
  have hge :
      rootFidelity (partialTraceRight (pureState ψ')) (partialTraceRight (pureState φ')) ≤
        ‖inner ℂ ψ φ‖ := by
    obtain ⟨U, hU, heq⟩ := exists_localUnitary_inner_re_eq_rootFidelity ψ' φ'
    have hc_norm : ‖U () ()‖ = 1 := by
      have hm := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) ()) ()
      simp only [Matrix.mul_apply, Fintype.sum_unique, star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq] at hm
      have hsq : ‖U () ()‖ ^ 2 = 1 := by exact_mod_cast hm
      nlinarith [norm_nonneg (U () ())]
    have hvec : WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ U) *ᵥ ψ'.ofLp) = (U () ()) • ψ' := by
      ext ⟨i, u⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
        PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_unique,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hvec, inner_smul_left] at heq
    have hin : inner ℂ ψ' φ' = inner ℂ ψ φ := by
      simp [ψ', φ', LinearIsometryEquiv.inner_map_map]
    rw [hin] at heq
    rw [← heq]
    calc
      (starRingEnd ℂ (U () ()) * inner ℂ ψ φ).re
          ≤ ‖starRingEnd ℂ (U () ()) * inner ℂ ψ φ‖ := Complex.re_le_norm _
      _ = ‖inner ℂ ψ φ‖ := by rw [norm_mul, Complex.norm_conj, hc_norm, one_mul]
  exact le_antisymm hge hle

/-- Exact trace distance between two unit pure states:
`traceDistance (pureState ψ) (pureState φ) = √(1 - |⟨ψ | φ⟩|²)`. -/
theorem traceDistance_pureState_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ φ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) = Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  have hub : traceDistance (pureState ψ) (pureState φ) ≤ Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
    rw [← rootFidelity_pureState ψ φ]
    exact traceDistance_le_sqrt_one_sub_rootFidelity_sq
      (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
  have hlb : Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) ≤ traceDistance (pureState ψ) (pureState φ) := by
    let M : Matrix ι ι ℂ := pureState ψ - pureState φ
    have hM_herm : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub,
        (posSemidef_pureState ψ).isHermitian.eq, (posSemidef_pureState φ).isHermitian.eq]
    have htr_M2 : (M * M).trace = ((2 * (1 - ‖inner ℂ ψ φ‖ ^ 2) : ℝ) : ℂ) := by
      have hpp : ∀ x y : EuclideanSpace ℂ ι,
          (pureState x * pureState y).trace = inner ℂ y x * inner ℂ x y := fun x y => by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Complex.star_def]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hself : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 → (pureState x * pureState x).trace = 1 := by
        intro x hx
        rw [hpp, inner_self_eq_norm_sq_to_K, hx]
        norm_num
      have hcross : (pureState ψ * pureState φ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hpp, ← inner_conj_symm φ ψ, Complex.conj_mul']
        push_cast; rfl
      have hcross' : (pureState φ * pureState ψ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.trace_mul_comm, hcross]
      simp only [M, sub_mul, mul_sub, Matrix.trace_sub, hself ψ hψ, hself φ hφ, hcross, hcross']
      push_cast
      ring
    have heig_le : ∀ i : ι, |hM_herm.eigenvalues i| ≤ Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
      intro i
      set v : EuclideanSpace ℂ ι := hM_herm.eigenvectorBasis i
      have hv : ‖v‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 i
      have hMv : M *ᵥ v.ofLp = (hM_herm.eigenvalues i : ℂ) • v.ofLp := by
        simpa [v, Complex.real_smul] using hM_herm.mulVec_eigenvectorBasis i
      have hnorm_Mv : ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ = |hM_herm.eigenvalues i| := by
        have hvec : WithLp.toLp 2 (M *ᵥ v.ofLp) = (hM_herm.eigenvalues i : ℂ) • v := by
          ext j; simp [hMv]
        rw [hvec, norm_smul, Complex.norm_real, hv, mul_one]
        rfl
      have hMv_eq : WithLp.toLp 2 (M *ᵥ v.ofLp) = inner ℂ ψ v • ψ - inner ℂ φ v • φ := by
        ext j
        change ((pureState ψ - pureState φ) *ᵥ v.ofLp) j = _
        rw [Matrix.sub_mulVec]
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, pureState_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply,
          Complex.star_def]
        have hfactor : ∀ x : EuclideanSpace ℂ ι,
            ∑ k : ι, x.ofLp j * starRingEnd ℂ (x.ofLp k) * v.ofLp k =
              (∑ k : ι, v.ofLp k * starRingEnd ℂ (x.ofLp k)) * x.ofLp j := fun x => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfactor ψ, hfactor φ]
      have hbound_sq : ‖inner ℂ ψ v • ψ - inner ℂ φ v • φ‖ ^ 2 ≤ 1 - ‖inner ℂ ψ φ‖ ^ 2 := by
        by_cases hcol : ‖inner ℂ ψ φ‖ = 1
        · have hzero : ‖φ - inner ℂ ψ φ • ψ‖ ^ 2 = 0 := by
            rw [@norm_sub_sq ℂ, hφ, norm_smul, hψ, mul_one, hcol]
            have hre : RCLike.re (inner ℂ φ (inner ℂ ψ φ • ψ)) = 1 := by
              rw [inner_smul_right, ← inner_conj_symm φ ψ, Complex.mul_conj', hcol]
              norm_num
            rw [hre]
            norm_num
          have hφ_eq : φ = inner ℂ ψ φ • ψ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
          have hM0 : inner ℂ ψ v • ψ - inner ℂ φ v • φ = 0 := by
            rw [hφ_eq, inner_smul_left, smul_smul]
            have hc1 : starRingEnd ℂ (inner ℂ ψ φ) * inner ℂ ψ φ = 1 := by
              rw [Complex.conj_mul', hcol]
              norm_num
            have hcoeff : starRingEnd ℂ (inner ℂ ψ φ) * inner ℂ ψ v * inner ℂ ψ φ =
                inner ℂ ψ v := by
              calc starRingEnd ℂ (inner ℂ ψ φ) * inner ℂ ψ v * inner ℂ ψ φ
                  = (starRingEnd ℂ (inner ℂ ψ φ) * inner ℂ ψ φ) * inner ℂ ψ v := by ring
                _ = inner ℂ ψ v := by rw [hc1, one_mul]
            rw [hcoeff, sub_self]
          rw [hM0, norm_zero, hcol]
          norm_num
        · set c : ℂ := inner ℂ ψ φ
          have hc_lt : ‖c‖ < 1 := lt_of_le_of_ne
            (by simpa [hψ, hφ] using norm_inner_le_norm ψ φ) hcol
          have hs_pos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
          set s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
          let e₂ : EuclideanSpace ℂ ι := ((s⁻¹ : ℝ) : ℂ) • (φ - c • ψ)
          have h_orth : inner ℂ ψ e₂ = 0 := by
            simp only [e₂, inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, hψ]
            simp [c]
          have hφ_sub_norm : ‖φ - c • ψ‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
            have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • ψ) (φ - c • ψ)
              (by
                rw [inner_smul_left, inner_sub_right, inner_smul_right,
                  inner_self_eq_norm_sq_to_K, hψ]
                simp [c])
            have hadd : c • ψ + (φ - c • ψ) = φ := by abel
            rw [hadd, hφ, norm_smul, hψ, mul_one] at hpyth
            nlinarith
          have he₂_norm : ‖e₂‖ = 1 := by
            rw [norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              ← Real.sqrt_sq (norm_nonneg (φ - c • ψ)), hφ_sub_norm,
              inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hs_pos)]
          have hφ_eq : φ = c • ψ + (s : ℂ) • e₂ := by
            simp only [e₂, smul_smul]
            have hmul : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hs_pos)]
              rfl
            rw [hmul, one_smul]
            abel
          set α : ℂ := inner ℂ ψ v
          set β : ℂ := inner ℂ e₂ v
          have hbessel : ‖α‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 := by
            let vPerp := v - α • ψ - β • e₂
            have h1 : inner ℂ ψ vPerp = 0 := by
              simp [vPerp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ,
                h_orth, α]
            have h2 : inner ℂ e₂ vPerp = 0 := by
              have h0 : inner ℂ e₂ ψ = 0 := by rw [← inner_conj_symm, h_orth, map_zero]
              simp [vPerp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₂_norm,
                h0, β]
            have hpyth1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (α • ψ) (β • e₂)
              (by rw [inner_smul_left, inner_smul_right, h_orth, mul_zero, mul_zero])
            have hpyth2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
              (α • ψ + β • e₂) vPerp
              (show inner ℂ (α • ψ + β • e₂) vPerp = 0 by
                rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp)
            have hadd : α • ψ + β • e₂ + vPerp = v := by simp [vPerp]
            rw [hadd, hv, hpyth1, norm_smul, hψ, mul_one, norm_smul, he₂_norm, mul_one] at hpyth2
            nlinarith [sq_nonneg ‖vPerp‖]
          have hφv : inner ℂ φ v = starRingEnd ℂ c * α + (s : ℂ) * β := by
            rw [hφ_eq, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal]
          have hvec_eq : inner ℂ ψ v • ψ - inner ℂ φ v • φ =
              ((s ^ 2 : ℝ) • α - (s : ℂ) * c * β) • ψ +
                (-((s : ℂ) * starRingEnd ℂ c * α + (s ^ 2 : ℝ) • β)) • e₂ := by
            rw [hφv]
            conv_lhs => rw [hφ_eq]
            have hc2 : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [smul_add, smul_smul, smul_smul]
            have hcoeff1 : α - (starRingEnd ℂ c * α + (s : ℂ) * β) * c =
                ((s ^ 2 : ℝ) : ℂ) * α - (s : ℂ) * c * β := by
              have hsc : ((s ^ 2 : ℝ) : ℂ) = 1 - c * starRingEnd ℂ c := by
                rw [hc2, Real.sq_sqrt hs_pos.le]
                push_cast; ring
              rw [hsc]; ring
            have hcoeff2 : -((starRingEnd ℂ c * α + (s : ℂ) * β) * (s : ℂ)) =
                -((s : ℂ) * starRingEnd ℂ c * α + ((s ^ 2 : ℝ) : ℂ) * β) := by
              have hsc : ((s ^ 2 : ℝ) : ℂ) = (s : ℂ) * (s : ℂ) := by push_cast; ring
              rw [hsc]; ring
            rw [← sub_sub, ← sub_smul, hcoeff1, sub_eq_add_neg, ← neg_smul, hcoeff2]
            simp only [Complex.real_smul]
          rw [hvec_eq]
          have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
            (((s ^ 2 : ℝ) • α - (s : ℂ) * c * β) • ψ)
            ((-((s : ℂ) * starRingEnd ℂ c * α + (s ^ 2 : ℝ) • β)) • e₂)
            (by rw [inner_smul_left, inner_smul_right, h_orth, mul_zero, mul_zero])
          rw [sq, hpyth, ← sq, ← sq, norm_smul, hψ, mul_one, norm_smul, he₂_norm, mul_one, norm_neg]
          have hnorm_id :
              ‖(s ^ 2 : ℝ) • α - (s : ℂ) * c * β‖ ^ 2 +
                ‖(s : ℂ) * starRingEnd ℂ c * α + (s ^ 2 : ℝ) • β‖ ^ 2 =
              s ^ 2 * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
            have hs2 : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt hs_pos.le
            have hsqC : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * starRingEnd ℂ z).re := fun z => by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            rw [hsqC, hsqC, hsqC, hsqC]
            simp only [Complex.real_smul, map_sub, map_add, map_mul, Complex.conj_ofReal,
              Complex.conj_conj, ← Complex.add_re]
            have halg :
                (((s ^ 2 : ℝ) : ℂ) * α - (s : ℂ) * c * β) *
                    (((s ^ 2 : ℝ) : ℂ) * starRingEnd ℂ α -
                      (s : ℂ) * starRingEnd ℂ c * starRingEnd ℂ β) +
                  ((s : ℂ) * starRingEnd ℂ c * α + ((s ^ 2 : ℝ) : ℂ) * β) *
                    ((s : ℂ) * c * starRingEnd ℂ α +
                      ((s ^ 2 : ℝ) : ℂ) * starRingEnd ℂ β) =
                ((s ^ 2 : ℝ) : ℂ) * (((s ^ 2 : ℝ) : ℂ) + c * starRingEnd ℂ c) *
                  (α * starRingEnd ℂ α + β * starRingEnd ℂ β) := by
              have hsc : ((s ^ 2 : ℝ) : ℂ) = (s : ℂ) * (s : ℂ) := by push_cast; ring
              rw [hsc]; ring
            rw [halg]
            have hsum1 : ((s ^ 2 : ℝ) : ℂ) + c * starRingEnd ℂ c = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs2]
              push_cast; ring
            rw [hsum1, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.add_re]
          rw [hnorm_id, Real.sq_sqrt hs_pos.le]
          nlinarith
      rw [← hnorm_Mv, hMv_eq]
      exact Real.le_sqrt_of_sq_le hbound_sq
    have htr_eig : (∑ i : ι, (hM_herm.eigenvalues i) ^ 2) = 2 * (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
      have hspec := hM_herm.spectral_theorem
      have hM2_spec : (M * M).trace = ∑ i : ι, ((hM_herm.eigenvalues i : ℂ) ^ 2) := by
        let U := hM_herm.eigenvectorUnitary
        let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hM_herm.eigenvalues)
        have hM_eq : M = (U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ := by
          simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hspec
        have hUU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
        have hM2 : M * M = (U : Matrix ι ι ℂ) * (D * D) * (U : Matrix ι ι ℂ)ᴴ := by
          rw [hM_eq]
          calc
            (U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ *
                ((U : Matrix ι ι ℂ) * D * (U : Matrix ι ι ℂ)ᴴ)
                = (U : Matrix ι ι ℂ) * D * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *
                    D * (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
            _ = (U : Matrix ι ι ℂ) * (D * D) * (U : Matrix ι ι ℂ)ᴴ := by
              simp only [hUU, Matrix.mul_one, Matrix.mul_assoc]
        rw [hM2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
        simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, sq]
      have hre := congrArg Complex.re (hM2_spec.symm.trans htr_M2)
      simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre
    have htd_eq : 2 * traceDistance (pureState ψ) (pureState φ) =
        ∑ i : ι, |hM_herm.eigenvalues i| := by
      rw [traceDistance, mul_div_cancel₀ _ (by norm_num)]
      exact hM_herm.traceNorm_eq_sum_abs_eigenvalues
    have hsum_le : ∑ i : ι, (hM_herm.eigenvalues i) ^ 2 ≤
        Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) * ∑ i : ι, |hM_herm.eigenvalues i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs (hM_herm.eigenvalues i), sq]
      exact mul_le_mul_of_nonneg_right (heig_le i) (abs_nonneg _)
    rw [htr_eig, ← htd_eq] at hsum_le
    by_cases hs0 : Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) = 0
    · rw [hs0]
      exact traceDistance_nonneg _ _
    · have hs_pos : 0 < Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have hsq : Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) ^ 2 = 1 - ‖inner ℂ ψ φ‖ ^ 2 := by
        refine Real.sq_sqrt ?_
        have := @norm_inner_le_norm ℂ _ _ _ _ ψ φ
        rw [hψ, hφ, mul_one] at this
        nlinarith [norm_nonneg (inner ℂ ψ φ)]
      nlinarith [hsum_le, hsq, hs_pos]
  exact le_antisymm hub hlb

end CslibFrontier.Foundations.Quantum
