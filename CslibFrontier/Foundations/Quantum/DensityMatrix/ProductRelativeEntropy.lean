module

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDomination
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.Matrix.Order
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator Partial-Trace Domination and Product Classical–Quantum Relative Entropy

This module establishes fundamental Loewner-order domination inequalities for bipartite positive
semidefinite operators, classical–quantum block-diagonal domination, coordinate-wise
superadditivity of Umegaki relative entropy against product classical references, and a
Euclidean upper bound on pure-state trace distance.

## Main definitions

* `Cslib.Quantum.maxMixed`: the maximally mixed density matrix `|ι|⁻¹ • 1` on a finite register.
* `Cslib.Quantum.cqMarginalGiven`: conditional quantum state given a first classical label.
* `Cslib.Quantum.coordinateQuantumMarginal`: conditional quantum state given a single coordinate
  of a finite classical tuple.

## Main results

* `Cslib.Quantum.posSemidef_le_card_smul_one_kronecker_partialTraceLeft` and
  `Cslib.Quantum.posSemidef_le_card_smul_partialTraceRight_kronecker_one`:
  operator partial-trace domination `T ≤ |ι| • (1 ⊗ₖ Tr_L T)` and
  `T ≤ |κ| • (Tr_R T ⊗ₖ 1)` for every positive semidefinite bipartite matrix `T`.
* `Cslib.Quantum.posSemidef_le_card_sq_smul_partialTraceRight_kronecker_maxMixed`:
  normalized density-matrix form `T ≤ |κ|^2 • (Tr_R T ⊗ₖ maxMixed κ)`.
* `Cslib.Quantum.classicalQuantumState_le_card_smul`:
  block-diagonal domination `ρ_{Q X} ≤ |X| • (ρ_Q ⊗ π_X)`.
* `Cslib.Quantum.relativeEntropy_classicalQuantumState_prod_superadd` and
  `Cslib.Quantum.sum_relativeEntropy_coordinate_le`:
  coordinate-wise superadditivity of classical–quantum relative entropy against product classical
  references.
* `Cslib.Quantum.traceDistance_pureState_le_norm_sub`:
  pure-state trace distance bounded by state-vector Euclidean distance.
-/

public section

namespace Cslib.Quantum

open Cslib Cslib.Probability Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder

/-! ### Operator partial-trace domination and classical block-diagonal domination -/

private theorem isHermitian_im_dotProduct_mulVec {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (v : n → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : star (A j i) = A i j := by
      have h := congrFun (congrFun hA.eq i) j
      simpa [Matrix.conjTranspose_apply] using h
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

/-- For any positive semidefinite bipartite matrix `T` on `ι × κ`,
`T ≤ |ι| • (1 ⊗ₖ partialTraceLeft T)` in the Loewner order. -/
theorem posSemidef_le_card_smul_one_kronecker_partialTraceLeft {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Finite κ]
    {T : Matrix (ι × κ) (ι × κ) ℂ} (hT : T.PosSemidef) :
    T ≤ (Fintype.card ι : ℝ) • ((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft T) := by
  classical
  have := Fintype.ofFinite κ
  rw [Matrix.le_iff]
  have hL : (partialTraceLeft T).PosSemidef := posSemidef_partialTraceLeft hT
  have h1L : ((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft T).PosSemidef :=
    Matrix.PosSemidef.one.kronecker hL
  have hHerm :
      ((Fintype.card ι : ℝ) • ((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft T) - T).IsHermitian :=
    (h1L.smul (Nat.cast_nonneg _)).isHermitian.sub hT.isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun v => ?_⟩
  have hquad :
      star v ⬝ᵥ (((Fintype.card ι : ℝ) • ((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft T) - T) *ᵥ v) =
      ((Fintype.card ι : ℝ) : ℂ) * (star v ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft T) *ᵥ v)) -
        star v ⬝ᵥ (T *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  rw [hquad]
  have hT_nn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2
  have hre_T : (star v ⬝ᵥ (T *ᵥ v)).im = 0 := isHermitian_im_dotProduct_mulVec hT.isHermitian v
  have hre_L : (star v ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft T) *ᵥ v)).im = 0 :=
    isHermitian_im_dotProduct_mulVec h1L.isHermitian v
  rw [Complex.le_def]
  refine ⟨?_, ?_⟩
  · simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg]
    let S : Matrix (ι × κ) (ι × κ) ℂ := CFC.sqrt T
    have hTnonneg : (0 : Matrix (ι × κ) (ι × κ) ℂ) ≤ T := Matrix.nonneg_iff_posSemidef.mpr hT
    have hSnonneg : (0 : Matrix (ι × κ) (ι × κ) ℂ) ≤ S := CFC.sqrt_nonneg T
    have hSpsd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp hSnonneg
    have hSS : Sᴴ * S = T := by
      rw [hSpsd.isHermitian.eq]
      exact CFC.sqrt_mul_sqrt_self T hTnonneg
    have hquad_norm : ∀ w : ι × κ → ℂ,
        (star w ⬝ᵥ (T *ᵥ w)).re = ‖WithLp.toLp 2 (S *ᵥ w)‖ ^ 2 := by
      intro w
      rw [← hSS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    let slice (i : ι) : ι × κ → ℂ := fun p => if p.1 = i then v p else 0
    have hv_sum : v = ∑ i : ι, slice i := by
      funext ⟨i, k⟩
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [slice]
      · intro j _ hj; simp [slice, Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcs : (star v ⬝ᵥ (T *ᵥ v)).re ≤
        (Fintype.card ι : ℝ) * ∑ i : ι, (star (slice i) ⬝ᵥ (T *ᵥ slice i)).re := by
      rw [hquad_norm v]
      have hSv : WithLp.toLp 2 (S *ᵥ v) = ∑ i : ι, WithLp.toLp 2 (S *ᵥ slice i) := by
        ext p
        change (S *ᵥ v) p = _
        rw [hv_sum, Matrix.mulVec_sum, Finset.sum_apply]
        simp
      rw [hSv]
      calc ‖∑ i : ι, WithLp.toLp 2 (S *ᵥ slice i)‖ ^ 2
          ≤ (∑ i : ι, ‖WithLp.toLp 2 (S *ᵥ slice i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖WithLp.toLp 2 (S *ᵥ slice i)‖ ^ 2 := by
            simpa [Finset.card_univ] using
              sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
                (f := fun i => ‖WithLp.toLp 2 (S *ᵥ slice i)‖)
        _ = (Fintype.card ι : ℝ) * ∑ i : ι, (star (slice i) ⬝ᵥ (T *ᵥ slice i)).re := by
            simp_rw [hquad_norm]
    let shift (i j : ι) : ι × κ → ℂ := fun p => if p.1 = j then v (i, p.2) else 0
    have hL_eq : (star v ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft T) *ᵥ v)).re =
        ∑ i : ι, ∑ j : ι, (star (shift i j) ⬝ᵥ (T *ᵥ shift i j)).re := by
      have hcomplex : star v ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft T) *ᵥ v) =
          ∑ i : ι, ∑ j : ι, star (shift i j) ⬝ᵥ (T *ᵥ shift i j) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, partialTraceLeft_apply]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : ∀ k : κ,
            (∑ x : ι × κ, (if i = x.1 then (1 : ℂ) else 0) * (∑ j : ι, T (j, k) (j, x.2)) * v x) =
              ∑ j : ι, ∑ k' : κ, T (j, k) (j, k') * v (i, k') := by
          intro k
          rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
          · simp only [↓reduceIte, one_mul, Finset.sum_mul]
            rw [Finset.sum_comm]
          · intro i' _ hi'; simp [Ne.symm hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [shift, ↓reduceIte]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun k' _ => by simp
          · intro j' _ hj'; simp [hj']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j' _ hj'; simp [shift, hj']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcomplex, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Complex.re_sum _ _
    have hdiag : ∑ i : ι, (star (slice i) ⬝ᵥ (T *ᵥ slice i)).re ≤
        ∑ i : ι, ∑ j : ι, (star (shift i j) ⬝ᵥ (T *ᵥ shift i j)).re := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsh : shift i i = slice i := by
        funext ⟨j, k⟩
        by_cases hj : j = i <;> simp [shift, slice, hj]
      rw [← hsh]
      refine Finset.single_le_sum (f := fun j => (star (shift i j) ⬝ᵥ (T *ᵥ shift i j)).re)
        (fun j _ => ?_) (Finset.mem_univ i)
      exact (Complex.le_def.mp (hT_nn (shift i j))).1
    calc (star v ⬝ᵥ (T *ᵥ v)).re
        ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (star (slice i) ⬝ᵥ (T *ᵥ slice i)).re := hcs
      _ ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ∑ j : ι,
            (star (shift i j) ⬝ᵥ (T *ᵥ shift i j)).re :=
          mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)
      _ = (Fintype.card ι : ℝ) *
            (star v ⬝ᵥ (((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft T) *ᵥ v)).re := by
          rw [hL_eq]
  · simp [hre_T, hre_L]

/-- Symmetric operator partial-trace domination on the right factor:
`T ≤ |κ| • (partialTraceRight T ⊗ₖ 1)`. -/
theorem posSemidef_le_card_smul_partialTraceRight_kronecker_one {ι κ : Type*}
    [Finite ι] [Fintype κ] [DecidableEq κ]
    {T : Matrix (ι × κ) (ι × κ) ℂ} (hT : T.PosSemidef) :
    T ≤ (Fintype.card κ : ℝ) • (partialTraceRight T ⊗ₖ (1 : Matrix κ κ ℂ)) := by
  classical
  have := Fintype.ofFinite ι
  let e := Equiv.prodComm ι κ
  let T' : Matrix (κ × ι) (κ × ι) ℂ := T.submatrix e.symm e.symm
  have hT' : T'.PosSemidef := hT.submatrix e.symm
  have hle := posSemidef_le_card_smul_one_kronecker_partialTraceLeft hT'
  have hsub : T' ≤ (Fintype.card κ : ℝ) • ((1 : Matrix κ κ ℂ) ⊗ₖ partialTraceRight T) := by
    have hpt : partialTraceLeft T' = partialTraceRight T := by
      ext i j
      simp [T', e, partialTraceLeft_apply, partialTraceRight_apply]
    rwa [hpt] at hle
  rw [Matrix.le_iff] at hsub ⊢
  have hback : ((Fintype.card κ : ℝ) • (partialTraceRight T ⊗ₖ (1 : Matrix κ κ ℂ)) - T) =
      ((Fintype.card κ : ℝ) • ((1 : Matrix κ κ ℂ) ⊗ₖ partialTraceRight T) - T').submatrix e e := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp [T', e, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, mul_comm]
  rw [hback]
  exact hsub.submatrix e

/-- Maximally mixed density matrix `π_ι = (1 / |ι|) • 1` on a finite register `ι`. -/
@[expose] noncomputable def maxMixed (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℝ)⁻¹) • (1 : Matrix ι ι ℂ)

/-- The maximally mixed matrix on a nonempty finite register is a density matrix. -/
theorem isDensityMatrix_maxMixed (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityMatrix (maxMixed ι) where
  posSemidef := Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  trace_eq_one := by
    have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [maxMixed, Matrix.trace_smul, Complex.real_smul, hcard]

/-- Density-matrix form of partial-trace domination on the right factor:
`T ≤ |κ|^2 • (partialTraceRight T ⊗ₖ maxMixed κ)`. -/
theorem posSemidef_le_card_sq_smul_partialTraceRight_kronecker_maxMixed {ι κ : Type*}
    [Finite ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {T : Matrix (ι × κ) (ι × κ) ℂ} (hT : T.PosSemidef) :
    T ≤ ((Fintype.card κ : ℝ) ^ 2) • (partialTraceRight T ⊗ₖ maxMixed κ) := by
  have heq : ((Fintype.card κ : ℝ) ^ 2) • (partialTraceRight T ⊗ₖ maxMixed κ) =
      (Fintype.card κ : ℝ) • (partialTraceRight T ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    simp only [maxMixed, Matrix.smul_apply, Matrix.kroneckerMap_apply, Complex.real_smul]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := κ))]
  rw [heq]
  exact posSemidef_le_card_smul_partialTraceRight_kronecker_one hT

/-- Classical block-diagonal domination: any classical–quantum state `ρ_{Q X}` satisfies
`ρ_{Q X} ≤ |X| • (ρ_Q ⊗ π_X)`. -/
theorem classicalQuantumState_le_card_smul {ι X : Type*}
    [Finite ι] [Fintype X] [DecidableEq X] [Nonempty X]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, (ρ x).PosSemidef) :
    classicalQuantumState p ρ ≤
      (Fintype.card X : ℝ) •
        classicalQuantumState (Probability.PMF.uniformOfFintype X)
          (fun _ => partialTraceRight (classicalQuantumState p ρ)) := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrhs : (Fintype.card X : ℝ) •
      classicalQuantumState (Probability.PMF.uniformOfFintype X)
        (fun _ => partialTraceRight (classicalQuantumState p ρ)) =
      Matrix.blockDiagonal (fun _ : X => partialTraceRight (classicalQuantumState p ρ)) := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [classicalQuantumState, Matrix.smul_apply, Matrix.blockDiagonal_apply,
      Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Complex.real_smul]
      rw [← mul_assoc]
      have hc : ((Fintype.card X : ℝ) : ℂ) * (((Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hcard, Complex.ofReal_one]
      rw [hc, one_mul]
    · simp [hxy]
  rw [hrhs]
  have hpt : partialTraceRight (classicalQuantumState p ρ) = ∑ x' : X, (p x').toReal • ρ x' :=
    partialTraceRight_classicalQuantumState p ρ
  rw [hpt]
  change Matrix.blockDiagonal (fun x => (p x).toReal • ρ x) ≤
    Matrix.blockDiagonal (fun _ : X => ∑ x' : X, (p x').toReal • ρ x')
  refine Matrix.blockDiagonal_mono fun x => ?_
  rw [Matrix.le_iff]
  have hdiff : (∑ x' : X, (p x').toReal • ρ x') - (p x).toReal • ρ x =
      ∑ x' ∈ Finset.univ.erase x, (p x').toReal • ρ x' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), add_sub_cancel_left]
  rw [hdiff]
  exact Matrix.nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg fun x' _ =>
      Matrix.nonneg_iff_posSemidef.mpr ((hρ x').smul ENNReal.toReal_nonneg))

/-! ### Superadditivity of CQ relative entropy against product classical references -/

/-- Explicit conditional quantum marginal given the first classical label `x : X`. -/
@[expose] noncomputable def cqMarginalGiven {ι X Y : Type*} [Fintype Y]
    (p : PMF (X × Y)) (ρ : X × Y → Matrix ι ι ℂ) (x : X) : Matrix ι ι ℂ :=
  ∑ y : Y, (Probability.PMF.conditionalSnd p x y).toReal • ρ (x, y)

/-- `cqMarginalGiven` equals the right partial trace of the conditioned CQ state. -/
theorem cqMarginalGiven_eq_partialTraceRight {ι X Y : Type*} [Fintype Y] [DecidableEq Y]
    (p : PMF (X × Y)) (ρ : X × Y → Matrix ι ι ℂ) (x : X) :
    partialTraceRight
        (classicalQuantumState (Probability.PMF.conditionalSnd p x) fun y => ρ (x, y)) =
      cqMarginalGiven p ρ x :=
  partialTraceRight_classicalQuantumState _ _

/-- `cqMarginalGiven` preserves the density-matrix property. -/
theorem isDensityMatrix_cqMarginalGiven {ι X Y : Type*} [Fintype ι] [Fintype Y]
    (p : PMF (X × Y)) {ρ : X × Y → Matrix ι ι ℂ} (hρ : ∀ z, IsDensityMatrix (ρ z)) (x : X) :
    IsDensityMatrix (cqMarginalGiven p ρ x) := by
  classical
  rw [← cqMarginalGiven_eq_partialTraceRight]
  exact (isDensityMatrix_classicalQuantumState _ fun y => hρ (x, y)).partialTraceRight

/-- Averaging `cqMarginalGiven` over the first marginal recovers the overall quantum marginal. -/
theorem partialTraceRight_cqMarginalGiven {ι X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y]
    (p : PMF (X × Y)) (ρ : X × Y → Matrix ι ι ℂ) :
    partialTraceRight (classicalQuantumState (p.map Prod.fst) (cqMarginalGiven p ρ)) =
      partialTraceRight (classicalQuantumState p ρ) := by
  rw [partialTraceRight_classicalQuantumState, partialTraceRight_classicalQuantumState,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cqMarginalGiven, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_smul, ← ENNReal.toReal_mul, Probability.PMF.marginal_mul_conditionalSnd]

private theorem mutualInformation_cq_prod {ι X Y : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : PMF (X × Y)) {ρ : X × Y → Matrix ι ι ℂ} (hρ : ∀ z, IsDensityMatrix (ρ z)) :
    mutualInformation (classicalQuantumState p ρ) =
      mutualInformation (classicalQuantumState (p.map Prod.fst) (cqMarginalGiven p ρ)) +
        ∑ x : X, (((p.map Prod.fst) x).toReal : WithTop ℝ) *
          mutualInformation
            (classicalQuantumState (Probability.PMF.conditionalSnd p x) fun y => ρ (x, y)) := by
  let μ := partialTraceRight (classicalQuantumState p ρ)
  let ν := p.map Prod.fst
  let μx := cqMarginalGiven p ρ
  have hμx (x : X) : IsDensityMatrix (μx x) := isDensityMatrix_cqMarginalGiven p hρ x
  have hsplit (x : X) (hx : x ∈ ν.support) :
      (∑ y, (Probability.PMF.conditionalSnd p x y).toReal * relativeEntropyReal (ρ (x, y)) μ) =
        relativeEntropyReal (μx x) μ +
          ∑ y, (Probability.PMF.conditionalSnd p x y).toReal *
            relativeEntropyReal (ρ (x, y)) (μx x) := by
    have hs (y : Y) (hy : y ∈ (Probability.PMF.conditionalSnd p x).support) :
        SupportLE (ρ (x, y)) μ :=
      supportLE_partialTraceRight_classicalQuantumState p hρ
        ((Probability.PMF.mem_support_conditionalSnd_iff p x hx y).mp hy)
    have hm : SupportLE (μx x) μ := by
      intro v hv
      rw [show μx x = ∑ y, (Probability.PMF.conditionalSnd p x y).toReal • ρ (x, y) from rfl,
        Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : y ∈ (Probability.PMF.conditionalSnd p x).support
      · rw [Matrix.smul_mulVec, hs y hy v hv, smul_zero]
      · simp [(PMF.apply_eq_zero_iff _ y).mpr hy]
    have h := sum_weighted_relativeEntropy_eq_mutualInformation_add
      (Probability.PMF.conditionalSnd p x) (fun y => hρ (x, y)) μ
    have hsum_coe : (∑ y : Y, ((Probability.PMF.conditionalSnd p x y).toReal : WithTop ℝ) *
        relativeEntropy (ρ (x, y)) μ) =
        ((∑ y : Y, (Probability.PMF.conditionalSnd p x y).toReal *
          relativeEntropyReal (ρ (x, y)) μ : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ (Probability.PMF.conditionalSnd p x).support
      · rw [relativeEntropy_of_supportLE (hs y hy), ← WithTop.coe_mul]
      · have h0 : (Probability.PMF.conditionalSnd p x y).toReal = 0 := by
          simp [(PMF.apply_eq_zero_iff _ y).mpr hy]
        rw [h0]; simp
    rw [hsum_coe, mutualInformation_classicalQuantumState_eq_coe_sum _ (fun y => hρ (x, y)),
      cqMarginalGiven_eq_partialTraceRight p ρ x,
      relativeEntropy_of_supportLE hm, ← WithTop.coe_add] at h
    exact (WithTop.coe_injective h).trans (add_comm _ _)
  rw [mutualInformation_classicalQuantumState_eq_coe_sum p hρ,
    mutualInformation_classicalQuantumState_eq_coe_sum (p.map Prod.fst) hμx,
    partialTraceRight_cqMarginalGiven]
  simp_rw [mutualInformation_classicalQuantumState_eq_coe_sum (Probability.PMF.conditionalSnd p _)
      (fun y => hρ (_, y)),
    cqMarginalGiven_eq_partialTraceRight p ρ,
    ← WithTop.coe_mul, ← WithTop.coe_sum, ← WithTop.coe_add]
  apply congrArg ((↑) : ℝ → WithTop ℝ)
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (∑ y, (p (x, y)).toReal * relativeEntropyReal (ρ (x, y)) μ) =
    (ν x).toReal * relativeEntropyReal (μx x) μ +
      (ν x).toReal * ∑ y, (Probability.PMF.conditionalSnd p x y).toReal *
        relativeEntropyReal (ρ (x, y)) (μx x)
  have he : (∑ y, (p (x, y)).toReal * relativeEntropyReal (ρ (x, y)) μ) =
      (ν x).toReal * ∑ y, (Probability.PMF.conditionalSnd p x y).toReal *
        relativeEntropyReal (ρ (x, y)) μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← ENNReal.toReal_mul, Probability.PMF.marginal_mul_conditionalSnd]
  rw [he, ← mul_add]
  by_cases hx : x ∈ ν.support
  · rw [hsplit x hx]
  · have h0 : (ν x).toReal = 0 := by simp [(PMF.apply_eq_zero_iff _ x).mpr hx]
    rw [h0, zero_mul, zero_mul]

private theorem klDiv_prod_eq {X Y : Type*} [Fintype X] [Finite Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF (X × Y)) (qX : PMF X) (qY : PMF Y)
    (hsupp : p.support ⊆ (qX.bind fun x => qY.map (x, ·)).support) :
    let q := qX.bind fun x => qY.map (x, ·)
    (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal =
      (InformationTheory.klDiv (p.map Prod.fst).toMeasure qX.toMeasure).toReal +
        ∑ x : X, ((p.map Prod.fst) x).toReal *
          (InformationTheory.klDiv (Probability.PMF.conditionalSnd p x).toMeasure
            qY.toMeasure).toReal := by
  classical
  have := Fintype.ofFinite Y
  intro q
  have hq_apply : ∀ x y, q (x, y) = qX x * qY y := fun x y =>
    Probability.PMF.bind_map_prodMk_apply qX (fun _ => qY) (x, y)
  have hsuppX : (p.map Prod.fst).support ⊆ qX.support := by
    intro x hx
    rw [PMF.mem_support_map_iff] at hx
    obtain ⟨⟨x', y⟩, hxy, rfl⟩ := hx
    have hq : q (x', y) ≠ 0 := hsupp hxy
    rw [hq_apply] at hq
    exact left_ne_zero_of_mul hq
  have hsuppY : ∀ x ∈ (p.map Prod.fst).support,
      (Probability.PMF.conditionalSnd p x).support ⊆ qY.support := by
    intro x hx y hy
    have hxy : (x, y) ∈ p.support :=
      (Probability.PMF.mem_support_conditionalSnd_iff p x hx y).mp hy
    have hq : q (x, y) ≠ 0 := hsupp hxy
    rw [hq_apply] at hq
    exact right_ne_zero_of_mul hq
  rw [Probability.PMF.klDiv_toMeasure_eq_ofReal hsupp,
    ENNReal.toReal_ofReal (Probability.PMF.sum_mul_log_div_nonneg hsupp),
    Probability.PMF.klDiv_toMeasure_eq_ofReal hsuppX,
    ENNReal.toReal_ofReal (Probability.PMF.sum_mul_log_div_nonneg hsuppX),
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ (p.map Prod.fst).support
  · rw [Probability.PMF.klDiv_toMeasure_eq_ofReal (hsuppY x hx),
      ENNReal.toReal_ofReal (Probability.PMF.sum_mul_log_div_nonneg (hsuppY x hx))]
    have hpx_pos : 0 < ((p.map Prod.fst) x).toReal :=
      ENNReal.toReal_pos hx ((p.map Prod.fst).apply_ne_top x)
    have hqx_pos : 0 < (qX x).toReal :=
      ENNReal.toReal_pos (hsuppX hx) (qX.apply_ne_top x)
    have hcond_sum : ∑ y : Y, (Probability.PMF.conditionalSnd p x y).toReal = 1 :=
      Probability.PMF.sum_toReal _
    calc ∑ y : Y, (p (x, y)).toReal * Real.log ((p (x, y)).toReal / (q (x, y)).toReal)
        = ∑ y : Y, ((p.map Prod.fst) x).toReal * (Probability.PMF.conditionalSnd p x y).toReal *
            (Real.log (((p.map Prod.fst) x).toReal / (qX x).toReal) +
              Real.log ((Probability.PMF.conditionalSnd p x y).toReal / (qY y).toReal)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have hfac : (p (x, y)).toReal =
              ((p.map Prod.fst) x).toReal * (Probability.PMF.conditionalSnd p x y).toReal := by
            rw [← ENNReal.toReal_mul, Probability.PMF.marginal_mul_conditionalSnd]
          by_cases hy : y ∈ (Probability.PMF.conditionalSnd p x).support
          · have hpy_pos : 0 < (Probability.PMF.conditionalSnd p x y).toReal :=
              ENNReal.toReal_pos hy ((Probability.PMF.conditionalSnd p x).apply_ne_top y)
            have hqy_pos : 0 < (qY y).toReal :=
              ENNReal.toReal_pos (hsuppY x hx hy) (qY.apply_ne_top y)
            have hqfac : (q (x, y)).toReal = (qX x).toReal * (qY y).toReal := by
              rw [hq_apply, ENNReal.toReal_mul]
            rw [hfac, hqfac]
            congr 1
            rw [mul_div_mul_comm, Real.log_mul (div_pos hpx_pos hqx_pos).ne'
              (div_pos hpy_pos hqy_pos).ne']
          · have hpy0 : (Probability.PMF.conditionalSnd p x y).toReal = 0 := by
              simp [(PMF.apply_eq_zero_iff _ y).mpr hy]
            rw [hfac, hpy0]; simp
      _ = ((p.map Prod.fst) x).toReal * Real.log (((p.map Prod.fst) x).toReal / (qX x).toReal) *
            (∑ y : Y, (Probability.PMF.conditionalSnd p x y).toReal) +
          ((p.map Prod.fst) x).toReal *
            ∑ y : Y, (Probability.PMF.conditionalSnd p x y).toReal *
              Real.log ((Probability.PMF.conditionalSnd p x y).toReal / (qY y).toReal) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun y _ => by ring
          · refine Finset.sum_congr rfl fun y _ => by ring
      _ = ((p.map Prod.fst) x).toReal * Real.log (((p.map Prod.fst) x).toReal / (qX x).toReal) +
          ((p.map Prod.fst) x).toReal *
            ∑ y : Y, (Probability.PMF.conditionalSnd p x y).toReal *
              Real.log ((Probability.PMF.conditionalSnd p x y).toReal / (qY y).toReal) := by
          rw [hcond_sum, mul_one]
  · have hpx0 : ((p.map Prod.fst) x).toReal = 0 := by
      simp [(PMF.apply_eq_zero_iff _ x).mpr hx]
    have hpxy0 : ∀ y, (p (x, y)).toReal = 0 := fun y => by
      have h0 := (PMF.apply_eq_zero_iff _ x).mpr hx
      have hle := Probability.PMF.apply_le_map_fst p x y
      rw [h0, nonpos_iff_eq_zero] at hle
      simp [hle]
    rw [hpx0]
    simp_rw [hpxy0, zero_mul, Finset.sum_const_zero, add_zero]

/-- Two-coordinate superadditivity of classical–quantum relative entropy against a product
classical reference `qX × qY` and quantum marginal `μ`. -/
theorem relativeEntropy_classicalQuantumState_prod_superadd {ι X Y : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : PMF (X × Y)) (qX : PMF X) (qY : PMF Y)
    {ρ : X × Y → Matrix ι ι ℂ} (hρ : ∀ z, IsDensityMatrix (ρ z)) :
    let μ := partialTraceRight (classicalQuantumState p ρ)
    let q := qX.bind fun x => qY.map (x, ·)
    relativeEntropy (classicalQuantumState (p.map Prod.fst) (cqMarginalGiven p ρ))
        (classicalQuantumState qX (fun _ => μ)) +
      relativeEntropy
        (classicalQuantumState (p.map Prod.snd)
          (cqMarginalGiven (p.map Prod.swap) (ρ ∘ Prod.swap)))
        (classicalQuantumState qY (fun _ => μ)) ≤
      relativeEntropy (classicalQuantumState p ρ) (classicalQuantumState q (fun _ => μ)) := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let : MeasurableSpace Y := ⊤
  let : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  intro μ q
  have hμ : IsDensityMatrix μ := (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
  have hμx : ∀ x, IsDensityMatrix (cqMarginalGiven p ρ x) :=
    isDensityMatrix_cqMarginalGiven p hρ
  by_cases hsupp : p.support ⊆ q.support
  · have hq_apply : ∀ x y, q (x, y) = qX x * qY y := fun x y =>
      Probability.PMF.bind_map_prodMk_apply qX (fun _ => qY) (x, y)
    have hsuppX : (p.map Prod.fst).support ⊆ qX.support := by
      intro x hx
      rw [PMF.mem_support_map_iff] at hx
      obtain ⟨⟨x', y⟩, hxy, rfl⟩ := hx
      have hq : q (x', y) ≠ 0 := hsupp hxy
      rw [hq_apply] at hq
      exact left_ne_zero_of_mul hq
    have hsuppY : ∀ x ∈ (p.map Prod.fst).support,
        (Probability.PMF.conditionalSnd p x).support ⊆ qY.support := by
      intro x hx y hy
      have hxy := (Probability.PMF.mem_support_conditionalSnd_iff p x hx y).mp hy
      have hq : q (x, y) ≠ 0 := hsupp hxy
      rw [hq_apply] at hq
      exact right_ne_zero_of_mul hq
    have hchain :
        relativeEntropy (classicalQuantumState p ρ) (classicalQuantumState q (fun _ => μ)) =
          relativeEntropy (classicalQuantumState (p.map Prod.fst) (cqMarginalGiven p ρ))
              (classicalQuantumState qX (fun _ => μ)) +
            ∑ x : X, (((p.map Prod.fst) x).toReal : WithTop ℝ) *
              relativeEntropy
                (classicalQuantumState (Probability.PMF.conditionalSnd p x) (fun y => ρ (x, y)))
                (classicalQuantumState qY (fun _ => cqMarginalGiven p ρ x)) := by
      have hLHS : relativeEntropy (classicalQuantumState p ρ)
            (classicalQuantumState q (fun _ => μ)) =
          (((InformationTheory.klDiv p.toMeasure q.toMeasure).toReal : ℝ) : WithTop ℝ) +
            mutualInformation (classicalQuantumState p ρ) := by
        rw [relativeEntropy_classicalQuantumState p q hρ (fun _ => hμ),
          sum_weighted_relativeEntropy_eq_mutualInformation_add p hρ μ,
          relativeEntropy_self, add_zero,
          ite_eq_right (Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr hsupp)]
      have hX : relativeEntropy (classicalQuantumState (p.map Prod.fst) (cqMarginalGiven p ρ))
            (classicalQuantumState qX (fun _ => μ)) =
          (((InformationTheory.klDiv (p.map Prod.fst).toMeasure qX.toMeasure).toReal : ℝ) :
              WithTop ℝ) +
            mutualInformation
              (classicalQuantumState (p.map Prod.fst) (cqMarginalGiven p ρ)) := by
        rw [relativeEntropy_classicalQuantumState (p.map Prod.fst) qX hμx (fun _ => hμ),
          sum_weighted_relativeEntropy_eq_mutualInformation_add (p.map Prod.fst) hμx μ,
          partialTraceRight_cqMarginalGiven, relativeEntropy_self, add_zero,
          ite_eq_right (Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr hsuppX)]
      have hY : ∀ x : X,
          (((p.map Prod.fst) x).toReal : WithTop ℝ) *
            relativeEntropy
              (classicalQuantumState (Probability.PMF.conditionalSnd p x) (fun y => ρ (x, y)))
              (classicalQuantumState qY (fun _ => cqMarginalGiven p ρ x)) =
          (((p.map Prod.fst) x).toReal : WithTop ℝ) *
            (((InformationTheory.klDiv (Probability.PMF.conditionalSnd p x).toMeasure
                qY.toMeasure).toReal : ℝ) : WithTop ℝ) +
          (((p.map Prod.fst) x).toReal : WithTop ℝ) *
            mutualInformation
              (classicalQuantumState (Probability.PMF.conditionalSnd p x) (fun y => ρ (x, y))) := by
        intro x
        by_cases hx : x ∈ (p.map Prod.fst).support
        · rw [relativeEntropy_classicalQuantumState _ qY (fun y => hρ (x, y)) (fun _ => hμx x),
            sum_weighted_relativeEntropy_eq_mutualInformation_add _ (fun y => hρ (x, y)),
            cqMarginalGiven_eq_partialTraceRight p ρ x,
            relativeEntropy_self, add_zero,
            ite_eq_right (Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr (hsuppY x hx))]
          rw [mutualInformation_classicalQuantumState_eq_coe_sum _ (fun y => hρ (x, y))]
          norm_cast
          ring
        · have h0 : ((p.map Prod.fst) x).toReal = 0 := by
            simp [(PMF.apply_eq_zero_iff _ x).mpr hx]
          rw [h0]
          simp
      rw [hLHS, hX, mutualInformation_cq_prod p hρ, klDiv_prod_eq p qX qY hsupp]
      simp_rw [hY, Finset.sum_add_distrib]
      rw [WithTop.coe_add, WithTop.coe_sum]
      simp_rw [WithTop.coe_mul]
      abel
    have hconv :
        relativeEntropy
          (classicalQuantumState (p.map Prod.snd)
            (cqMarginalGiven (p.map Prod.swap) (ρ ∘ Prod.swap)))
          (classicalQuantumState qY (fun _ => μ)) ≤
        ∑ x : X, (((p.map Prod.fst) x).toReal : WithTop ℝ) *
          relativeEntropy
            (classicalQuantumState (Probability.PMF.conditionalSnd p x) (fun y => ρ (x, y)))
            (classicalQuantumState qY (fun _ => cqMarginalGiven p ρ x)) := by
      have havg1 : ∑ x : X, ((p.map Prod.fst) x).toReal •
          classicalQuantumState (Probability.PMF.conditionalSnd p x) (fun y => ρ (x, y)) =
          classicalQuantumState (p.map Prod.snd)
            (cqMarginalGiven (p.map Prod.swap) (ρ ∘ Prod.swap)) := by
        ext ⟨i, y⟩ ⟨j, y'⟩
        simp only [classicalQuantumState, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.blockDiagonal_apply]
        by_cases hy : y = y'
        · subst hy
          simp only [↓reduceIte, cqMarginalGiven, Matrix.sum_apply, Matrix.smul_apply,
            Complex.real_smul, Function.comp_apply, Prod.swap_prod_mk, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hlhs : ((p.map Prod.fst) x).toReal * (Probability.PMF.conditionalSnd p x y).toReal =
              (p (x, y)).toReal := by
            rw [← ENNReal.toReal_mul, Probability.PMF.marginal_mul_conditionalSnd]
          have hrhs : ((p.map Prod.snd) y).toReal *
              (Probability.PMF.conditionalSnd (p.map Prod.swap) y x).toReal =
              (p (x, y)).toReal := by
            have hm : (p.map Prod.swap).map Prod.fst = p.map Prod.snd := by
              rw [PMF.map_comp]; rfl
            rw [← hm, ← ENNReal.toReal_mul, Probability.PMF.marginal_mul_conditionalSnd]
            have heq : (p.map Prod.swap) (y, x) = p (x, y) := by
              simpa [Prod.swap] using Probability.PMF.map_equiv_apply p (Equiv.prodComm X Y) (y, x)
            rw [heq]
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          norm_cast
          rw [hlhs, hrhs]
        · simp [hy]
      have havg2 : ∑ x : X, ((p.map Prod.fst) x).toReal •
          classicalQuantumState qY (fun _ => cqMarginalGiven p ρ x) =
          classicalQuantumState qY (fun _ => μ) := by
        ext ⟨i, y⟩ ⟨j, y'⟩
        simp only [classicalQuantumState, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.blockDiagonal_apply]
        by_cases hy : y = y'
        · subst hy
          simp only [↓reduceIte, Complex.real_smul]
          have hμ_eq : μ = ∑ x : X, ((p.map Prod.fst) x).toReal • cqMarginalGiven p ρ x := by
            change partialTraceRight (classicalQuantumState p ρ) = _
            rw [← partialTraceRight_cqMarginalGiven p ρ, partialTraceRight_classicalQuantumState]
          rw [hμ_eq, Matrix.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            simp only [Matrix.smul_apply, Complex.real_smul]; ring
        · simp [hy]
      rw [← havg1, ← havg2]
      exact relativeEntropy_sum_smul_le (κ := X) (fun x => ((p.map Prod.fst) x).toReal)
        (fun _ => ENNReal.toReal_nonneg)
        (fun x => classicalQuantumState (Probability.PMF.conditionalSnd p x) (fun y => ρ (x, y)))
        (fun x => classicalQuantumState qY (fun _ => cqMarginalGiven p ρ x))
        (fun x => (isDensityMatrix_classicalQuantumState _ fun y => hρ (x, y)).posSemidef)
        (fun x => (isDensityMatrix_classicalQuantumState _ fun _ => hμx x).posSemidef)
    rw [hchain]
    exact add_le_add_right hconv _
  · have hnsupp : ¬ SupportLE (classicalQuantumState p ρ) (classicalQuantumState q (fun _ => μ)) :=
      fun h => hsupp ((supportLE_classicalQuantumState_iff p q hρ).mp h).1
    rw [relativeEntropy_of_not_supportLE hnsupp]
    exact le_top

/-- Dropping an arbitrary quantum reference `σ` to the quantum marginal `μ` only decreases the
classical–quantum relative entropy. -/
theorem relativeEntropy_classicalQuantumState_marginal_le {ι X : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (p q : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    relativeEntropy (classicalQuantumState p ρ)
        (classicalQuantumState q (fun _ => partialTraceRight (classicalQuantumState p ρ))) ≤
      relativeEntropy (classicalQuantumState p ρ) (classicalQuantumState q (fun _ => σ)) := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have hμ : IsDensityMatrix (partialTraceRight (classicalQuantumState p ρ)) :=
    (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
  rw [relativeEntropy_classicalQuantumState p q hρ (fun _ => hμ),
    relativeEntropy_classicalQuantumState p q hρ (fun _ => hσ),
    sum_weighted_relativeEntropy_eq_mutualInformation_add p hρ,
    sum_weighted_relativeEntropy_eq_mutualInformation_add p hρ,
    relativeEntropy_self, add_zero]
  exact add_le_add_right (le_add_of_nonneg_right (relativeEntropy_nonneg hμ hσ)) _

private def splitCoordEquiv {m : ℕ} (X : Fin m → Type*) (i : Fin m) :
    (∀ j, X j) ≃ X i × (∀ j : {j : Fin m // j ≠ i}, X j.1) where
  toFun x := (x i, fun j => x j.1)
  invFun p j := if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext (by simp) ?_
    funext ⟨j, hj⟩
    simp [hj]

/-- Conditional quantum state given a single coordinate `x_i : X i` of a classical tuple. -/
noncomputable def coordinateQuantumMarginal {ι : Type*} {m : ℕ}
    {X : Fin m → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i, X i)) (ρ : (∀ i, X i) → Matrix ι ι ℂ) (i : Fin m) (a : X i) :
    Matrix ι ι ℂ :=
  cqMarginalGiven (p.map (splitCoordEquiv X i)) (ρ ∘ (splitCoordEquiv X i).symm) a

/-- `coordinateQuantumMarginal` preserves the density-matrix property. -/
theorem isDensityMatrix_coordinateQuantumMarginal {ι : Type*} [Fintype ι] {m : ℕ}
    {X : Fin m → Type*} [∀ i, Fintype (X i)]
    (p : PMF (∀ i, X i)) {ρ : (∀ i, X i) → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (i : Fin m) (a : X i) :
    IsDensityMatrix (coordinateQuantumMarginal p ρ i a) :=
  isDensityMatrix_cqMarginalGiven _ (fun _ => hρ _) a

private theorem mul_cqMarginalGiven_split_apply {ι : Type*} {m : ℕ}
    {X : Fin m → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Z : Type*} [Fintype Z]
    (p : PMF (∀ i, X i)) (ρ : (∀ i, X i) → Matrix ι ι ℂ) (i : Fin m)
    (e' : (∀ j, X j) ≃ X i × Z) (he' : ∀ x, (e' x).1 = x i)
    (a : X i) (u v : ι) :
    (((p.map fun x => x i) a).toReal : ℂ) *
      (cqMarginalGiven (p.map e') (ρ ∘ e'.symm) a u v) =
    ∑ x : ∀ j, X j, if x i = a then ((p x).toReal : ℂ) * (ρ x) u v else 0 := by
  have hm' : (p.map e').map Prod.fst = p.map fun x => x i := by
    rw [PMF.map_comp]; congr 1; funext x; exact he' x
  rw [cqMarginalGiven, Matrix.sum_apply, Finset.mul_sum]
  calc ∑ z : Z, (((p.map fun x => x i) a).toReal : ℂ) *
          (((Probability.PMF.conditionalSnd (p.map e') a z).toReal • ρ (e'.symm (a, z))) u v)
      = ∑ z : Z, (((p.map e') (a, z)).toReal : ℂ) * (ρ (e'.symm (a, z))) u v := by
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [Matrix.smul_apply, Complex.real_smul]
        rw [← mul_assoc]; congr 1; norm_cast
        rw [← hm', ← ENNReal.toReal_mul, Probability.PMF.marginal_mul_conditionalSnd]
    _ = ∑ z : Z, ((p (e'.symm (a, z))).toReal : ℂ) * (ρ (e'.symm (a, z))) u v := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Probability.PMF.map_equiv_apply]
    _ = ∑ x : ∀ j, X j, if x i = a then ((p x).toReal : ℂ) * (ρ x) u v else 0 := by
        symm
        let f : X i × Z → ℂ := fun w =>
          if (e'.symm w) i = a then ((p (e'.symm w)).toReal : ℂ) * (ρ (e'.symm w)) u v else 0
        have hcomp : (∑ x : ∀ j, X j, if x i = a then ((p x).toReal : ℂ) * (ρ x) u v else 0) =
            ∑ w : X i × Z, f w := by
          simpa [f] using (e'.symm.sum_comp (fun x =>
            if x i = a then ((p x).toReal : ℂ) * (ρ x) u v else 0)).symm
        rw [hcomp, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun z _ => ?_
          have h1 : (e'.symm (a, z)) i = a := by
            have := he' (e'.symm (a, z))
            simpa using this.symm
          simp [f, h1]
        · intro b _ hb
          refine Finset.sum_eq_zero fun z _ => ?_
          have h1 : (e'.symm (b, z)) i = b := by
            have := he' (e'.symm (b, z))
            simpa using this.symm
          simp [f, h1, hb]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Entrywise weighted formula for `coordinateQuantumMarginal`. -/
theorem mul_coordinateQuantumMarginal_apply {ι : Type*} {m : ℕ}
    {X : Fin m → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (p : PMF (∀ i, X i)) (ρ : (∀ i, X i) → Matrix ι ι ℂ) (i : Fin m)
    (a : X i) (u v : ι) :
    (((p.map fun x => x i) a).toReal : ℂ) *
      (coordinateQuantumMarginal p ρ i a u v) =
    ∑ x : ∀ j, X j, if x i = a then ((p x).toReal : ℂ) * (ρ x) u v else 0 :=
  mul_cqMarginalGiven_split_apply p ρ i (splitCoordEquiv X i) (fun _ => rfl) a u v

private theorem classicalQuantumState_coord_eq {ι : Type*}
    {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Y : Type*} [Fintype Y]
    (p : PMF (∀ i, X i)) (ρ : (∀ i, X i) → Matrix ι ι ℂ)
    (i : Fin m) (e : (∀ j, X j) ≃ X i × Y) (he : ∀ x, (e x).1 = x i) :
    classicalQuantumState (p.map fun x => x i) (coordinateQuantumMarginal p ρ i) =
      classicalQuantumState ((p.map e).map Prod.fst) (cqMarginalGiven (p.map e) (ρ ∘ e.symm)) := by
  have hm : (p.map e).map Prod.fst = p.map fun x => x i := by
    rw [PMF.map_comp]; congr 1; funext x; exact he x
  rw [hm]
  ext ⟨u, a⟩ ⟨v, a'⟩
  simp only [classicalQuantumState, Matrix.blockDiagonal_apply]
  by_cases ha : a = a'
  · subst ha
    simp only [↓reduceIte, Matrix.smul_apply, Complex.real_smul]
    exact (mul_cqMarginalGiven_split_apply p ρ i (splitCoordEquiv X i) (fun _ => rfl) a u v).trans
      (mul_cqMarginalGiven_split_apply p ρ i e he a u v).symm
  · simp [ha]

private def splitZeroEquiv {m : ℕ} (X : Fin (m + 1) → Type*) :
    (∀ j : Fin (m + 1), X j) ≃ X 0 × (∀ j : Fin m, X j.succ) where
  toFun x := (x 0, fun j => x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by
    funext j
    refine Fin.cases ?_ (fun _ => rfl) j
    rfl
  right_inv p := Prod.ext rfl (funext fun _ => rfl)

/-- Superadditivity of classical–quantum relative entropy against product classical references:
for any `m`-coordinate CQ state `ρ_{Q, X_1...X_m}` and any product classical reference `∏ i, q i`
and quantum reference `σ`,
`∑ i : Fin m, D(ρ_{Q, X_i} || ρ_Q ⊗ q i) ≤ D(ρ_{Q, X} || σ ⊗ (∏ i, q i))`. -/
theorem sum_relativeEntropy_coordinate_le {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {m : ℕ} {X : Fin m → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (p : PMF (∀ i, X i)) (q : ∀ i, PMF (X i))
      {ρ : (∀ i, X i) → Matrix ι ι ℂ}, (∀ x, IsDensityMatrix (ρ x)) →
      ∀ {σ : Matrix ι ι ℂ}, IsDensityMatrix σ →
      ∑ i : Fin m,
        relativeEntropy
          (classicalQuantumState (p.map fun x => x i) (coordinateQuantumMarginal p ρ i))
          (classicalQuantumState (q i) (fun _ => partialTraceRight (classicalQuantumState p ρ))) ≤
        relativeEntropy (classicalQuantumState p ρ)
          (classicalQuantumState (Probability.PMF.pi q) (fun _ => σ))
  | 0, _, _, _, p, q, ρ, hρ, σ, hσ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact relativeEntropy_nonneg (isDensityMatrix_classicalQuantumState p hρ)
      (isDensityMatrix_classicalQuantumState _ fun _ => hσ)
  | m + 1, X, _, _, p, q, ρ, hρ, σ, hσ => by
    let μ := partialTraceRight (classicalQuantumState p ρ)
    have hμ : IsDensityMatrix μ := (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
    refine le_trans ?_ (relativeEntropy_classicalQuantumState_marginal_le p
      (Probability.PMF.pi q) hρ hσ)
    let e := splitZeroEquiv X
    have he0 : ∀ x, (e x).1 = x 0 := fun _ => rfl
    have heq_pi : (Probability.PMF.pi q).map e =
        (q 0).bind fun a => (Probability.PMF.pi fun j : Fin m => q j.succ).map (a, ·) := by
      ext ⟨a, rest⟩
      rw [Probability.PMF.map_equiv_apply, Probability.PMF.bind_map_prodMk_apply,
        Probability.PMF.pi_apply, Probability.PMF.pi_apply, Fin.prod_univ_succ]
      rfl
    have hreindex :
        relativeEntropy (classicalQuantumState p ρ)
            (classicalQuantumState (Probability.PMF.pi q) (fun _ => μ)) =
          relativeEntropy (classicalQuantumState (p.map e) (ρ ∘ e.symm))
            (classicalQuantumState ((Probability.PMF.pi q).map e) (fun _ => μ)) := by
      let f : (ι × (∀ j, X j)) ≃ (ι × (X 0 × (∀ j : Fin m, X j.succ))) :=
        (Equiv.refl ι).prodCongr e
      have hf : ∀ (r : PMF (∀ j, X j)) (M : (∀ j, X j) → Matrix ι ι ℂ),
          Matrix.reindex f f (classicalQuantumState r M) =
            classicalQuantumState (r.map e) (M ∘ e.symm) := by
        intro r M
        ext ⟨u, z⟩ ⟨v, z'⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, classicalQuantumState,
          Matrix.blockDiagonal_apply, f, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
          Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, Function.comp_apply]
        have hiff : e.symm z = e.symm z' ↔ z = z' := e.symm.injective.eq_iff
        by_cases hz : z = z'
        · subst hz
          rw [Probability.PMF.map_equiv_apply]
          simp
        · have hz' : e.symm z ≠ e.symm z' := fun h => hz (hiff.mp h)
          simp [hz, hz']
      rw [← relativeEntropy_reindex f
        (isDensityMatrix_classicalQuantumState p hρ).posSemidef.isHermitian
        (isDensityMatrix_classicalQuantumState _ fun _ => hμ).posSemidef,
        hf p ρ, hf (Probability.PMF.pi q) (fun _ => μ)]
      rfl
    have hμ_e : partialTraceRight (classicalQuantumState (p.map e) (ρ ∘ e.symm)) = μ := by
      simp only [μ, partialTraceRight_classicalQuantumState]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Probability.PMF.map_equiv_apply]
      simp
    let pTail : PMF (∀ j : Fin m, X j.succ) := (p.map e).map Prod.snd
    let ρTail : (∀ j : Fin m, X j.succ) → Matrix ι ι ℂ :=
      cqMarginalGiven ((p.map e).map Prod.swap) ((ρ ∘ e.symm) ∘ Prod.swap)
    have hρTail : ∀ y, IsDensityMatrix (ρTail y) :=
      fun y => isDensityMatrix_cqMarginalGiven _ (fun _ => hρ _) y
    have hμ_tail : partialTraceRight (classicalQuantumState pTail ρTail) = μ := by
      have hm : ((p.map e).map Prod.swap).map Prod.fst = pTail := by
        rw [PMF.map_comp]; rfl
      rw [← hm, partialTraceRight_cqMarginalGiven]
      simp only [partialTraceRight_classicalQuantumState, ← hμ_e]
      rw [← (Equiv.prodComm (X 0) (∀ j : Fin m, X j.succ)).sum_comp]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : ((p.map e).map Prod.swap) (Equiv.prodComm _ _ z) = (p.map e) z := by
        simp [Equiv.prodComm]
      change (((p.map e).map Prod.swap) (Equiv.prodComm _ _ z)).toReal •
          (ρ ∘ e.symm) (Prod.swap (Equiv.prodComm _ _ z)) =
        ((p.map e) z).toReal • (ρ ∘ e.symm) z
      rw [h1]
      rfl
    have hstep := relativeEntropy_classicalQuantumState_prod_superadd (p.map e) (q 0)
      (Probability.PMF.pi fun j : Fin m => q j.succ) (ρ := ρ ∘ e.symm) (fun z => hρ (e.symm z))
    dsimp only at hstep
    rw [hμ_e, ← heq_pi, ← hreindex] at hstep
    have hih := sum_relativeEntropy_coordinate_le (m := m) pTail (fun j => q j.succ) hρTail hμ
    rw [hμ_tail] at hih
    rw [Fin.sum_univ_succ]
    have hcoord0 : classicalQuantumState (p.map fun x => x 0) (coordinateQuantumMarginal p ρ 0) =
        classicalQuantumState ((p.map e).map Prod.fst)
          (cqMarginalGiven (p.map e) (ρ ∘ e.symm)) :=
      classicalQuantumState_coord_eq p ρ 0 e he0
    have hcoordSucc : ∀ j : Fin m,
        classicalQuantumState (p.map fun x => x j.succ) (coordinateQuantumMarginal p ρ j.succ) =
          classicalQuantumState (pTail.map fun y => y j)
            (coordinateQuantumMarginal pTail ρTail j) := by
      intro j
      have hm_eq : pTail.map (fun y => y j) = p.map (fun x => x j.succ) := by
        simp only [pTail, PMF.map_comp]; rfl
      rw [hm_eq]
      ext ⟨u, a⟩ ⟨v, a'⟩
      simp only [classicalQuantumState, Matrix.blockDiagonal_apply]
      by_cases ha : a = a'
      · subst ha
        simp only [↓reduceIte, Matrix.smul_apply, Complex.real_smul]
        have hlhs := mul_cqMarginalGiven_split_apply p ρ j.succ (splitCoordEquiv X j.succ)
          (fun _ => rfl) a u v
        have hrhs : (((p.map fun x => x j.succ) a).toReal : ℂ) *
            (coordinateQuantumMarginal pTail ρTail j a u v) =
            ∑ x : ∀ k : Fin (m + 1), X k,
              if x j.succ = a then ((p x).toReal : ℂ) * (ρ x) u v else 0 := by
          have h1 := mul_cqMarginalGiven_split_apply pTail ρTail j
            (splitCoordEquiv (fun k : Fin m => X k.succ) j) (fun _ => rfl) a u v
          rw [hm_eq] at h1
          refine h1.trans ?_
          have h2 : ∀ y : ∀ k : Fin m, X k.succ,
              ((pTail y).toReal : ℂ) * (ρTail y) u v =
              ∑ x₀ : X 0, (((p.map e) (x₀, y)).toReal : ℂ) * (ρ (e.symm (x₀, y))) u v := by
            intro y
            dsimp only [ρTail]
            rw [cqMarginalGiven, Matrix.sum_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₀ _ => ?_
            simp only [Matrix.smul_apply, Complex.real_smul, Function.comp_apply,
              Prod.swap_prod_mk]
            rw [← mul_assoc]; congr 1; norm_cast
            have hswap : ((p.map e).map Prod.swap).map Prod.fst = pTail := by
              rw [PMF.map_comp]; rfl
            rw [← hswap, ← ENNReal.toReal_mul, Probability.PMF.marginal_mul_conditionalSnd]
            have hsw : ((p.map e).map Prod.swap) (y, x₀) = (p.map e) (x₀, y) := by
              simpa [Equiv.prodComm] using
                Probability.PMF.map_equiv_apply (p.map e) (Equiv.prodComm _ _) (y, x₀)
            rw [hsw]
          simp_rw [h2]
          symm
          let f : X 0 × (∀ k : Fin m, X k.succ) → ℂ := fun w =>
            if (e.symm w) j.succ = a then ((p (e.symm w)).toReal : ℂ) * (ρ (e.symm w)) u v else 0
          have hcomp :
              (∑ x : ∀ k : Fin (m + 1), X k,
                if x j.succ = a then ((p x).toReal : ℂ) * (ρ x) u v else 0) =
              ∑ w : X 0 × (∀ k : Fin m, X k.succ), f w := by
            simpa [f] using (e.symm.sum_comp (fun x =>
              if x j.succ = a then ((p x).toReal : ℂ) * (ρ x) u v else 0)).symm
          rw [hcomp, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y j = a
          · simp only [hy, ↓reduceIte]
            refine Finset.sum_congr rfl fun x₀ _ => ?_
            have hjeq : (e.symm (x₀, y)) j.succ = a := by simpa [e, splitZeroEquiv] using hy
            simp only [f, hjeq, ↓reduceIte, Probability.PMF.map_equiv_apply]
          · simp only [hy, ↓reduceIte]
            refine Finset.sum_eq_zero fun x₀ _ => ?_
            have hjne : (e.symm (x₀, y)) j.succ ≠ a := by simpa [e, splitZeroEquiv] using hy
            simp [f, hjne]
        exact hlhs.trans hrhs.symm
      · simp [ha]
    rw [hcoord0]
    simp_rw [hcoordSucc]
    exact (add_le_add_right hih _).trans hstep

/-! ### Pure-state trace-distance bound -/

/-- Trace distance between two normalized pure states is bounded above by the Euclidean distance
between their state vectors: `traceDistance (pureState ψ) (pureState φ) ≤ ‖ψ - φ‖`. -/
theorem traceDistance_pureState_le_norm_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) ≤ ‖ψ - φ‖ := by
  have htd := traceDistance_le_sqrt_one_sub_rootFidelity_sq
    (isDensityMatrix_pureState hψ) (isDensityMatrix_pureState hφ)
  refine htd.trans ?_
  have hnorm_sq : ‖ψ - φ‖ ^ 2 = 2 - 2 * (inner ℂ ψ φ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), hψ, hφ]
    change 1 ^ 2 - 2 * (inner ℂ ψ φ).re + 1 ^ 2 = 2 - 2 * (inner ℂ ψ φ).re
    ring
  have hF_ge : (inner ℂ ψ φ).re ≤ rootFidelity (pureState ψ) (pureState φ) := by
    let e : ι ≃ ι × Unit := (Equiv.prodPUnit ι).symm
    let ψ' : EuclideanSpace ℂ (ι × Unit) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e ψ
    let φ' : EuclideanSpace ℂ (ι × Unit) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e φ
    have hptψ : partialTraceRight (pureState ψ') = pureState ψ := by
      ext i j
      simp [partialTraceRight_apply, pureState_apply, ψ', e]
    have hptφ : partialTraceRight (pureState φ') = pureState φ := by
      ext i j
      simp [partialTraceRight_apply, pureState_apply, φ', e]
    have hin : inner ℂ (WithLp.toLp 2 (((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *ᵥ ψ'.ofLp))
        φ' = inner ℂ ψ φ := by
      rw [one_kronecker_one, Matrix.one_mulVec, WithLp.toLp_ofLp]
      exact LinearIsometryEquiv.inner_map_map _ ψ φ
    have hle := inner_localUnitary_re_le_rootFidelity ψ' φ' (1 : Matrix Unit Unit ℂ)
      (one_mem (unitaryGroup Unit ℂ))
    rwa [hin, hptψ, hptφ] at hle
  have hF_nonneg : 0 ≤ rootFidelity (pureState ψ) (pureState φ) := by
    let e : ι ≃ ι × Unit := (Equiv.prodPUnit ι).symm
    let ψ' : EuclideanSpace ℂ (ι × Unit) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e ψ
    let φ' : EuclideanSpace ℂ (ι × Unit) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e φ
    have hptψ : partialTraceRight (pureState ψ') = pureState ψ := by
      ext i j; simp [partialTraceRight_apply, pureState_apply, ψ', e]
    have hptφ : partialTraceRight (pureState φ') = pureState φ := by
      ext i j; simp [partialTraceRight_apply, pureState_apply, φ', e]
    rw [← hptψ, ← hptφ, ← traceNorm_coefficients_cross]
    exact Matrix.traceNorm_nonneg _
  have hsq : 1 - rootFidelity (pureState ψ) (pureState φ) ^ 2 ≤ ‖ψ - φ‖ ^ 2 := by
    rw [hnorm_sq]
    by_cases hre : 0 ≤ (inner ℂ ψ φ).re
    · have hle1 : (inner ℂ ψ φ).re ≤ 1 := by
        calc (inner ℂ ψ φ).re ≤ ‖inner ℂ ψ φ‖ := Complex.re_le_norm _
          _ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
          _ = 1 := by rw [hψ, hφ, mul_one]
      have hsq_le : (inner ℂ ψ φ).re ^ 2 ≤ rootFidelity (pureState ψ) (pureState φ) ^ 2 :=
        pow_le_pow_left₀ hre hF_ge 2
      nlinarith
    · have hlt : (inner ℂ ψ φ).re < 0 := not_le.mp hre
      have hF2 : 0 ≤ rootFidelity (pureState ψ) (pureState φ) ^ 2 := sq_nonneg _
      linarith
  calc Real.sqrt (1 - rootFidelity (pureState ψ) (pureState φ) ^ 2)
      ≤ Real.sqrt (‖ψ - φ‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖ψ - φ‖ := Real.sqrt_sq (norm_nonneg _)

end Cslib.Quantum
