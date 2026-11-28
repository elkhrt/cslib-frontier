module

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Orthogonality Lemma for Quantum State Discrimination

Proves that a family of density matrices (and, in particular, pure states) admits a POVM
distinguishing each pair in a given graph's adjacency relation with zero error if and only if
adjacent states have orthogonal supports (`ρ_u * ρ_v = 0`, or `⟨φ_u, φ_v⟩ = 0` for pure states).
-/

public section

namespace CslibFrontier.Foundations.Quantum

open Finset Matrix Cslib.Quantum
open scoped ComplexOrder Kronecker MatrixOrder

section OrthogonalityLemma

variable {ι κ : Type*} [Fintype κ]

/-- If `A` and `B` are positive semidefinite and `Tr(A B) = 0`, then `A * B = 0`. -/
theorem mul_eq_zero_of_posSemidef_trace_mul_eq_zero {A B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) : A * B = 0 := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose] at hX hY
  let M : Matrix κ κ ℂ := X * Yᴴ
  have hMtr : (Mᴴ * M).trace = 0 := by
    have h1 : (Mᴴ * M).trace = (Y * (Xᴴ * X * Yᴴ)).trace := by
      simp only [M, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm Y (Xᴴ * X * Yᴴ)]
    have h2 : Xᴴ * X * Yᴴ * Y = A * B := by
      rw [hX, hY]; simp only [Matrix.mul_assoc]
    rw [← h2] at htr
    simpa only [Matrix.mul_assoc] using htr
  have hMsum : ∑ j : κ, ∑ i : κ, ‖M i j‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hMtr
    rw [Matrix.trace, Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hM0 : M = 0 := by
    ext i j
    have hj : ∑ i' : κ, ‖M i' j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun r _ ↦ sq_nonneg _).mp hMsum j (Finset.mem_univ j)
    have hij : ‖M i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hj i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  calc
    A * B = Xᴴ * (X * Yᴴ) * Y := by rw [hX, hY]; simp only [Matrix.mul_assoc]
    _ = Xᴴ * M * Y := rfl
    _ = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]

/-- The linear map on `EuclideanSpace ℂ κ` induced by matrix multiplication `v ↦ A *ᵥ v`. -/
private def matToEuclidLin (A : Matrix κ κ ℂ) : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ κ where
  toFun v := WithLp.toLp 2 (A *ᵥ v.ofLp)
  map_add' v w := by ext i; simp [Matrix.mulVec_add]
  map_smul' c v := by ext i; simp [Matrix.mulVec_smul]

/-- The matrix representing the orthogonal projection onto a submodule `S` of `ℂ^κ`. -/
private noncomputable def projMatrix [DecidableEq κ] (S : Submodule ℂ (EuclideanSpace ℂ κ)) :
    Matrix κ κ ℂ :=
  Matrix.of fun r c ↦ (S.starProjection (EuclideanSpace.single c 1)).ofLp r

private theorem projMatrix_mulVec [DecidableEq κ] (S : Submodule ℂ (EuclideanSpace ℂ κ))
    (v : EuclideanSpace ℂ κ) :
    projMatrix S *ᵥ v.ofLp = (S.starProjection v).ofLp := by
  have hv : v = ∑ c : κ, v.ofLp c • EuclideanSpace.single c (1 : ℂ) := by
    ext r
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply]
  ext r
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [WithLp.ofLp_sum, map_smul, WithLp.ofLp_smul, projMatrix, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _

private theorem projMatrix_posSemidef [DecidableEq κ] (S : Submodule ℂ (EuclideanSpace ℂ κ)) :
    (projMatrix S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext r c
    simp only [Matrix.conjTranspose_apply, projMatrix, Matrix.of_apply]
    have h1 : (S.starProjection (EuclideanSpace.single c 1)).ofLp r =
        inner ℂ (EuclideanSpace.single r 1) (S.starProjection (EuclideanSpace.single c 1)) := by
      rw [EuclideanSpace.inner_single_left]; simp
    have h2 : (S.starProjection (EuclideanSpace.single r 1)).ofLp c =
        inner ℂ (EuclideanSpace.single c 1) (S.starProjection (EuclideanSpace.single r 1)) := by
      rw [EuclideanSpace.inner_single_left]; simp
    rw [h1, h2, ← inner_conj_symm]
    simp only [Complex.star_def, starRingEnd_self_apply]
    exact S.starProjection_isSymmetric _ _
  · intro x
    let v : EuclideanSpace ℂ κ := WithLp.toLp 2 x
    have hmul : projMatrix S *ᵥ x = (S.starProjection v).ofLp := projMatrix_mulVec S v
    rw [hmul]
    have hinner : star x ⬝ᵥ (S.starProjection v).ofLp = inner ℂ v (S.starProjection v) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner]
    have hidem : inner ℂ v (S.starProjection v) =
        inner ℂ (S.starProjection v) (S.starProjection v) := by
      have hsq : S.starProjection (S.starProjection v) = S.starProjection v :=
        Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v)
      conv_lhs => rw [← hsq]
      exact (S.starProjection_isSymmetric _ _).symm
    rw [hidem, inner_self_eq_norm_sq_to_K]
    change (0 : ℂ) ≤ (‖S.starProjection v‖ : ℂ) ^ 2
    rw [← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (sq_nonneg ‖S.starProjection v‖)

/-- **Orthogonality Lemma**: a finite collection of positive semidefinite matrices
`ρ_i ∈ ℂ^{κ × κ}` satisfies `ρ_i ρ_j = 0` for all `i ≠ j` if and only if there exists a POVM
`{P_i} ∪ {P_⊥}` distinguishing them with certainty. -/
theorem orthogonality_lemma [Fintype ι] [DecidableEq ι] [DecidableEq κ] (ρ : ι → Matrix κ κ ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef) :
    (∀ i j, i ≠ j → ρ i * ρ j = 0) ↔
      ∃ (P : ι → Matrix κ κ ℂ) (Pperp : Matrix κ κ ℂ),
        (∀ i, (P i).PosSemidef) ∧ Pperp.PosSemidef ∧
        (∑ i, P i) + Pperp = 1 ∧
        (∀ i j, (P i * ρ j).trace = if i = j then (ρ j).trace else 0) ∧
        (∀ j, (Pperp * ρ j).trace = 0) := by
  constructor
  · intro horth
    let S : ι → Submodule ℂ (EuclideanSpace ℂ κ) :=
      fun i ↦ LinearMap.range (matToEuclidLin (ρ i))
    let P : ι → Matrix κ κ ℂ := fun i ↦ projMatrix (S i)
    let Pperp : Matrix κ κ ℂ := 1 - ∑ i, P i
    have hSorth : ∀ i j, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, inner ℂ u v = 0 := by
      rintro i j hij _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      have h1 : inner ℂ (matToEuclidLin (ρ i) a) (matToEuclidLin (ρ j) b) =
          inner ℂ a (matToEuclidLin (ρ i * ρ j) b) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        have hHi : (ρ i)ᴴ = ρ i := (hρ i).isHermitian.eq
        change (ρ j *ᵥ b.ofLp) ⬝ᵥ star (ρ i *ᵥ a.ofLp) =
          ((ρ i * ρ j) *ᵥ b.ofLp) ⬝ᵥ star a.ofLp
        rw [dotProduct_comm, Matrix.star_mulVec, hHi, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, dotProduct_comm]
      have h0 : matToEuclidLin (ρ i * ρ j) b = 0 := by
        ext k; simp [matToEuclidLin, horth i j hij]
      rw [h1, h0, inner_zero_right]
    have hPmul : ∀ i j, (P i * ρ j) = if i = j then ρ j else 0 := by
      intro i j
      ext r c
      have hcol_mem : WithLp.toLp 2 (fun k ↦ ρ j k c) ∈ S j := by
        refine ⟨EuclideanSpace.single c 1, ?_⟩
        ext k
        simp [matToEuclidLin, PiLp.ofLp_single]
      have hent : (P i * ρ j) r c = (P i *ᵥ fun k ↦ ρ j k c) r := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hent, projMatrix_mulVec (S i) (WithLp.toLp 2 fun k ↦ ρ j k c)]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Submodule.starProjection_eq_self_iff.mpr hcol_mem]
      · simp only [hij, ↓reduceIte, Matrix.zero_apply]
        have hmem_perp : WithLp.toLp 2 (fun k ↦ ρ j k c) ∈ (S i)ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          exact hSorth i j hij u hu _ hcol_mem
        rw [(S i).starProjection_apply_eq_zero_iff.mpr hmem_perp]; rfl
    have hPperp_psd : Pperp.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · have hH : (∑ i, P i)ᴴ = ∑ i, P i := by
          rw [Matrix.conjTranspose_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (projMatrix_posSemidef (S i)).isHermitian.eq
        dsimp only [Pperp]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
      · intro x
        let v : EuclideanSpace ℂ κ := WithLp.toLp 2 x
        let w : EuclideanSpace ℂ κ := v - ∑ i, (S i).starProjection v
        have horth_sum : ∀ i j, i ≠ j →
            inner ℂ ((S i).starProjection v) ((S j).starProjection v) = 0 := fun i j hij ↦
          hSorth i j hij _ ((S i).starProjection_apply_mem v) _ ((S j).starProjection_apply_mem v)
        have hw_orth : ∀ i, inner ℂ w ((S i).starProjection v) = 0 := fun i ↦ by
          rw [inner_sub_left, sum_inner]
          rw [Finset.sum_eq_single i (fun j _ hj ↦ horth_sum j i hj) (by simp)]
          have hself : inner ℂ v ((S i).starProjection v) =
              inner ℂ ((S i).starProjection v) ((S i).starProjection v) := by
            have hsq : (S i).starProjection ((S i).starProjection v) = (S i).starProjection v :=
              Submodule.starProjection_eq_self_iff.mpr ((S i).starProjection_apply_mem v)
            conv_lhs => rw [← hsq]
            exact ((S i).starProjection_isSymmetric _ _).symm
          rw [hself, sub_self]
        have hnorm_eq : inner ℂ v w = inner ℂ w w := by
          have hv : v = w + ∑ i, (S i).starProjection v := by simp [w]
          conv_lhs => rw [hv]
          rw [inner_add_left, sum_inner]
          have h0 : ∑ i, inner ℂ ((S i).starProjection v) w = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by rw [← inner_conj_symm, hw_orth i, map_zero]
          rw [h0, add_zero]
        have hmul : Pperp *ᵥ x = w.ofLp := by
          ext r
          simp only [Pperp, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Pi.sub_apply,
            Finset.sum_apply, w, WithLp.ofLp_sub, WithLp.ofLp_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ congrFun (projMatrix_mulVec (S i) v) r
        rw [hmul]
        have hdot : star x ⬝ᵥ w.ofLp = inner ℂ v w := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hdot, hnorm_eq, inner_self_eq_norm_sq_to_K]
        change (0 : ℂ) ≤ (‖w‖ : ℂ) ^ 2
        rw [← Complex.ofReal_pow]
        exact Complex.zero_le_real.mpr (sq_nonneg ‖w‖)
    refine ⟨P, Pperp, fun i ↦ projMatrix_posSemidef (S i), hPperp_psd, by simp [Pperp],
      fun i j ↦ ?_, fun j ↦ ?_⟩
    · rw [hPmul i j]; split_ifs <;> simp
    · have hmul0 : Pperp * ρ j = 0 := by
        simp only [Pperp, Matrix.sub_mul, Matrix.one_mul, Finset.sum_mul]
        simp_rw [hPmul]
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
        simp
      rw [hmul0, Matrix.trace_zero]
  · rintro ⟨P, Pperp, hP, hPperp, hsum, htr, htrp⟩ i j hij
    have hPij0 : P i * ρ j = 0 := by
      refine mul_eq_zero_of_posSemidef_trace_mul_eq_zero (hP i) (hρ j) ?_
      rw [htr i j]; simp [hij]
    let Q : Matrix κ κ ℂ := 1 - P i
    have hQeq : Q = (∑ k ∈ Finset.univ.erase i, P k) + Pperp := by
      have hsplit : ∑ k, P k = P i + ∑ k ∈ Finset.univ.erase i, P k :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [hsplit] at hsum
      simp only [Q]
      rw [← hsum]; abel
    have hQpsd : Q.PosSemidef := by
      rw [hQeq]
      exact (Matrix.posSemidef_sum _ fun k _ ↦ hP k).add hPperp
    have hQtr : (Q * ρ i).trace = 0 := by
      rw [show Q * ρ i = ρ i - P i * ρ i by simp [Q, Matrix.sub_mul], Matrix.trace_sub,
        htr i i]; simp
    have hPiρi : P i * ρ i = ρ i := by
      have h0 := mul_eq_zero_of_posSemidef_trace_mul_eq_zero hQpsd (hρ i) hQtr
      rw [show Q * ρ i = ρ i - P i * ρ i by simp [Q, Matrix.sub_mul]] at h0
      exact (sub_eq_zero.mp h0).symm
    calc
      ρ i * ρ j = (P i * ρ i)ᴴ * ρ j := by rw [hPiρi, (hρ i).isHermitian.eq]
      _ = (ρ i)ᴴ * (P i)ᴴ * ρ j := by rw [Matrix.conjTranspose_mul]
      _ = ρ i * (P i * ρ j) := by
        rw [(hρ i).isHermitian.eq, (hP i).isHermitian.eq, Matrix.mul_assoc]
      _ = 0 := by rw [hPij0, Matrix.mul_zero]

/-- Pure-state product orthogonality characterization. -/
theorem pureState_mul_eq_zero_iff (φ ψ : EuclideanSpace ℂ κ) :
    pureState φ * pureState ψ = 0 ↔ inner ℂ φ ψ = 0 := by
  have hmul : pureState φ * pureState ψ =
      (inner ℂ φ ψ) • Matrix.vecMulVec φ.ofLp (star ψ.ofLp) := by
    ext r c
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [pureState_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.star_apply]; ring
  constructor
  · intro h
    by_cases hφ : φ = 0
    · rw [hφ, inner_zero_left]
    by_cases hψ : ψ = 0
    · rw [hψ, inner_zero_right]
    have hφ' : ∃ r, φ.ofLp r ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ (WithLp.ofLp_injective 2 (funext hall))
    have hψ' : ∃ c, ψ.ofLp c ≠ 0 := by
      by_contra hall; push Not at hall; exact hψ (WithLp.ofLp_injective 2 (funext hall))
    obtain ⟨r, hr⟩ := hφ'
    obtain ⟨c, hc⟩ := hψ'
    have hent := congrFun (congrFun (hmul.symm.trans h) r) c
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Matrix.zero_apply, mul_eq_zero] at hent
    rcases hent with h0 | h0 | h0
    · exact h0
    · exact absurd h0 hr
    · exact absurd (star_eq_zero.mp h0) hc
  · intro h
    rw [hmul, h, zero_smul]

/-- **Pure-state Orthogonality Lemma** (the result, pure-state part): unit pure states are
perfectly distinguishable by a quantum measurement iff they are pairwise orthogonal. -/
theorem orthogonality_lemma_pure [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (φ : ι → EuclideanSpace ℂ κ) (hφ : ∀ i, ‖φ i‖ = 1) :
    (∀ i j, i ≠ j → inner ℂ (φ i) (φ j) = 0) ↔
      ∃ (P : ι → Matrix κ κ ℂ) (Pperp : Matrix κ κ ℂ),
        (∀ i, (P i).PosSemidef) ∧ Pperp.PosSemidef ∧
        (∑ i, P i) + Pperp = 1 ∧
        (∀ i j, (P i * pureState (φ j)).trace = if i = j then 1 else 0) ∧
        (∀ j, (Pperp * pureState (φ j)).trace = 0) := by
  have htr : ∀ j, (pureState (φ j)).trace = 1 := fun j ↦ by
    rw [trace_pureState, hφ j]; norm_num
  have hiff := orthogonality_lemma (fun i ↦ pureState (φ i)) (fun i ↦ posSemidef_pureState _)
  simp_rw [pureState_mul_eq_zero_iff, htr] at hiff
  exact hiff

end OrthogonalityLemma

end CslibFrontier.Foundations.Quantum
