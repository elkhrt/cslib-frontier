/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.DeterminantalComplexity
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import CslibFrontier.Init
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

/-!
# Affine Matrix Pencils and Border Determinantal Complexity Models

Core definitions for affine matrix pencils, exact and symmetric determinantal representations,
algebraic polynomial degenerations, Laurent-series border approximation via
`Cslib.Circuits.Arithmetic.Approximates`, Euclidean closure over `ℂ`, and Zariski closure over an
arbitrary field `K`, together with the 1-to-1 bridge to
`Cslib.Circuits.Arithmetic.HasDeterminantalRepresentation` and
`Cslib.Circuits.Arithmetic.determinantalComplexity`.

## Main definitions & results

* `zariskiClosure`, `AffineMatrixPencil`, `HasDetRep`, `HasSymDetRep`, `HasBorderDetRep`,
  `HasBorderSymDetRep`, `HasLaurentBorderDetRep`, `HasLaurentBorderSymDetRep`,
  `InEuclideanClosureDetRep`, `InEuclideanClosureSymDetRep`, `InZariskiClosureDetRep`,
  `InZariskiClosureSymDetRep`, and the corresponding `ℕ∞` complexity functions.
* `powerSum`, `critFlagSys`, `polyJacobian`, `conormalFlagBound`, `border_rank_closure`.
* `hasDetRep_iff_hasDeterminantalRepresentation` and the full hierarchy of model inclusions.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

/-- The Zariski closure of `S ⊆ (σ → K)`: points annihilated by all polynomials vanishing on `S`. -/
@[expose] def zariskiClosure (K : Type*) [Field K] {σ : Type*} (S : Set (σ → K)) : Set (σ → K) :=
  { v | ∀ Q : MvPolynomial σ K, (∀ y ∈ S, MvPolynomial.aeval y Q = 0) → MvPolynomial.aeval v Q = 0 }

/-- Membership characterization of `zariskiClosure`. -/
theorem mem_zariskiClosure_iff {K : Type*} [Field K] {σ : Type*} {S : Set (σ → K)} {v : σ → K} :
    v ∈ zariskiClosure K S ↔
      ∀ Q : MvPolynomial σ K, (∀ y ∈ S, MvPolynomial.aeval y Q = 0) →
        MvPolynomial.aeval v Q = 0 := Iff.rfl

/-- Every set is contained in its Zariski closure. -/
theorem subset_zariskiClosure {K : Type*} [Field K] {σ : Type*} (S : Set (σ → K)) :
    S ⊆ zariskiClosure K S := fun _ hv _ hQ ↦ hQ _ hv

/-- Zariski closure is monotone under set inclusion. -/
theorem zariskiClosure_mono {K : Type*} [Field K] {σ : Type*} {S T : Set (σ → K)} (h : S ⊆ T) :
    zariskiClosure K S ⊆ zariskiClosure K T := fun _ hv Q hQ ↦ hv Q fun y hy ↦ hQ y (h hy)


open scoped Matrix LaurentSeries

/-! ## 1. Affine Matrix Pencils -/

/-- An `r × r` matrix of affine-linear forms `A₀ + ∑_{i < n} x_i A_i` over `R`. -/
@[ext]
structure AffineMatrixPencil (R : Type*) (n r : ℕ) where
  /-- Constant-term `r × r` matrix `A₀`. -/
  constMat : Matrix (Fin r) (Fin r) R
  /-- Coefficient `r × r` matrices `A_i` for the linear variables `x_i`. -/
  varMat : Fin n → Matrix (Fin r) (Fin r) R

/-- Evaluation of an `AffineMatrixPencil` as an `r × r` matrix over `MvPolynomial (Fin n) R`. -/
@[expose]
noncomputable def AffineMatrixPencil.toPolyMatrix {R : Type*} [CommRing R] {n r : ℕ}
    (P : AffineMatrixPencil R n r) : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) R) :=
  P.constMat.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) +
    ∑ i : Fin n,
      (MvPolynomial.X i : MvPolynomial (Fin n) R) •
        (P.varMat i).map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)

/-- Determinant polynomial `det(A₀ + ∑_i x_i A_i) ∈ R[x_0,..., x_{n-1}]`. -/
@[expose]
noncomputable def AffineMatrixPencil.evalPoly {R : Type*} [CommRing R] {n r : ℕ}
    (P : AffineMatrixPencil R n r) : MvPolynomial (Fin n) R :=
  P.toPolyMatrix.det

/-- An affine matrix pencil is symmetric if its constant matrix and all variable matrices
are symmetric. -/
@[expose]
def AffineMatrixPencil.IsSymmetric {R : Type*} {n r : ℕ}
    (P : AffineMatrixPencil R n r) : Prop :=
  P.constMat.IsSymm ∧ ∀ i : Fin n, (P.varMat i).IsSymm

/-- Base-change of an `AffineMatrixPencil` along a ring homomorphism `φ: R →+* S`. -/
@[expose]
noncomputable def AffineMatrixPencil.map {R S : Type*} [CommRing R] [CommRing S] {n r : ℕ}
    (φ : R →+* S) (P : AffineMatrixPencil R n r) : AffineMatrixPencil S n r where
  constMat := P.constMat.map φ
  varMat i := (P.varMat i).map φ

/-- Scalar multiplication of every matrix in an `AffineMatrixPencil` by `c ∈ R`, scaling
`evalPoly` by `c ^ r`. -/
@[expose]
noncomputable def AffineMatrixPencil.scale {R : Type*} [CommRing R] {n r : ℕ}
    (c : R) (P : AffineMatrixPencil R n r) : AffineMatrixPencil R n r where
  constMat := c • P.constMat
  varMat i := c • P.varMat i

/-- Pointwise evaluation of an `AffineMatrixPencil` at `x: Fin n → R`. -/
@[expose]
noncomputable def AffineMatrixPencil.evalAt {R : Type*} [CommRing R] {n r : ℕ}
    (B : AffineMatrixPencil R n r) (x : Fin n → R) : Matrix (Fin r) (Fin r) R :=
  B.constMat + ∑ i : Fin n, x i • B.varMat i

/-- Congruence of an `AffineMatrixPencil` by `P` (`M ↦ Pᵀ * M * P`), preserving symmetry and
multiplying `evalPoly` by `(P.det)^2`. -/
@[expose]
noncomputable def AffineMatrixPencil.congrSym {R : Type*} [CommRing R] {n r : ℕ}
    (P : Matrix (Fin r) (Fin r) R) (B : AffineMatrixPencil R n r) :
    AffineMatrixPencil R n r where
  constMat := P.transpose * B.constMat * P
  varMat i := P.transpose * B.varMat i * P

/-- Affine hyperplane slice `X_{m - 1} ↦ 1` on an `AffineMatrixPencil R m r` (`1 ≤ m`). -/
@[expose]
noncomputable def AffineMatrixPencil.sliceLastOne {R : Type*} [CommRing R] {m r : ℕ}
    (hm : 1 ≤ m) (B : AffineMatrixPencil R m r) : AffineMatrixPencil R (m - 1) r where
  constMat := B.constMat + B.varMat ⟨m - 1, by omega⟩
  varMat j := B.varMat ⟨j.val, by omega⟩

/-- Ring homomorphism specializing `X_{m - 1} ↦ 1` and `X_j ↦ X_j` (`j < m - 1`). -/
@[expose]
noncomputable def sliceLastOneHom (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (Fin m) R →+* MvPolynomial (Fin (m - 1)) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin m ↦
    if hi : i.val < m - 1 then MvPolynomial.X ⟨i.val, hi⟩ else 1

/-- Homogenization of an `AffineMatrixPencil R n r` to a linear matrix pencil
`x₀ A₀ + ∑_{i=1}^n x_i A_i` in `n + 1` variables. -/
@[expose]
noncomputable def AffineMatrixPencil.homogenize {R : Type*} [CommRing R] {n r : ℕ}
    (P : AffineMatrixPencil R n r) : AffineMatrixPencil R (n + 1) r where
  constMat := 0
  varMat := Fin.cases P.constMat P.varMat

/-- Base-change preserves symmetry of an affine matrix pencil. -/
theorem AffineMatrixPencil.isSymmetric_map {R S : Type*} [CommRing R] [CommRing S] {n r : ℕ}
    (φ : R →+* S) {P : AffineMatrixPencil R n r} (hsym : P.IsSymmetric) :
    (P.map φ).IsSymmetric := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext a b
    simp [AffineMatrixPencil.map, Matrix.transpose_apply, hsym.1.apply]
  · ext a b
    simp [AffineMatrixPencil.map, Matrix.transpose_apply, (hsym.2 i).apply]

/-- Scalar multiplication preserves symmetry of an affine matrix pencil. -/
theorem AffineMatrixPencil.isSymmetric_scale {R : Type*} [CommRing R] {n r : ℕ}
    (c : R) {P : AffineMatrixPencil R n r} (hsym : P.IsSymmetric) :
    (P.scale c).IsSymmetric := by
  refine ⟨?_, fun i ↦ ?_⟩
  · ext a b
    simp [AffineMatrixPencil.scale, Matrix.transpose_apply, hsym.1.apply]
  · ext a b
    simp [AffineMatrixPencil.scale, Matrix.transpose_apply, (hsym.2 i).apply]

/-- Homogenization preserves symmetry of an affine matrix pencil. -/
theorem AffineMatrixPencil.isSymmetric_homogenize {R : Type*} [CommRing R] {n r : ℕ}
    {P : AffineMatrixPencil R n r} (hsym : P.IsSymmetric) :
    P.homogenize.IsSymmetric := by
  refine ⟨Matrix.isSymm_zero, fun i ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact hsym.1
  · exact hsym.2 j

/-- Base-change commutes with `toPolyMatrix`. -/
theorem AffineMatrixPencil.toPolyMatrix_map {R S : Type*} [CommRing R] [CommRing S] {n r : ℕ}
    (φ : R →+* S) (P : AffineMatrixPencil R n r) :
    (P.map φ).toPolyMatrix = P.toPolyMatrix.map (MvPolynomial.map φ) := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [AffineMatrixPencil.toPolyMatrix, AffineMatrixPencil.map, Matrix.add_apply,
    Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sum,
    map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

/-- Base-change commutes with `evalPoly`. -/
theorem AffineMatrixPencil.evalPoly_map {R S : Type*} [CommRing R] [CommRing S] {n r : ℕ}
    (φ : R →+* S) (P : AffineMatrixPencil R n r) :
    (P.map φ).evalPoly = MvPolynomial.map φ P.evalPoly := by
  unfold AffineMatrixPencil.evalPoly
  rw [P.toPolyMatrix_map φ]
  exact (RingHom.map_det (MvPolynomial.map φ) P.toPolyMatrix).symm

/-- Scaling multiplies `toPolyMatrix` by `C c`. -/
theorem AffineMatrixPencil.toPolyMatrix_scale {R : Type*} [CommRing R] {n r : ℕ}
    (c : R) (P : AffineMatrixPencil R n r) :
    (P.scale c).toPolyMatrix = (MvPolynomial.C c : MvPolynomial (Fin n) R) • P.toPolyMatrix := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [AffineMatrixPencil.toPolyMatrix, AffineMatrixPencil.scale, Matrix.add_apply,
    Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Scaling multiplies `evalPoly` by `C (c ^ r)`. -/
theorem AffineMatrixPencil.evalPoly_scale {R : Type*} [CommRing R] {n r : ℕ}
    (c : R) (P : AffineMatrixPencil R n r) :
    (P.scale c).evalPoly = MvPolynomial.C (c ^ r) * P.evalPoly := by
  unfold AffineMatrixPencil.evalPoly
  rw [AffineMatrixPencil.toPolyMatrix_scale c P, Matrix.det_smul, Fintype.card_fin, ← map_pow]

/-- Pointwise evaluation preserves symmetry. -/
theorem AffineMatrixPencil.isSymm_evalAt {R : Type*} [CommRing R] {n r : ℕ}
    {B : AffineMatrixPencil R n r} (hsym : B.IsSymmetric) (x : Fin n → R) :
    (B.evalAt x).IsSymm := by
  ext a b
  simp only [AffineMatrixPencil.evalAt, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, hsym.1.apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hsym.2 i).apply]

/-- Pointwise determinant of `B.evalAt x` equals evaluation of `B.evalPoly` at `x`. -/
theorem AffineMatrixPencil.evalAt_det {R : Type*} [CommRing R] {n r : ℕ}
    (B : AffineMatrixPencil R n r) (x : Fin n → R) :
    (B.evalAt x).det = MvPolynomial.eval x B.evalPoly := by
  unfold AffineMatrixPencil.evalPoly
  have hmap : B.toPolyMatrix.map (MvPolynomial.eval x) = B.evalAt x := by
    ext a b
    simp [AffineMatrixPencil.toPolyMatrix, AffineMatrixPencil.evalAt, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← hmap]
  exact (RingHom.map_det (MvPolynomial.eval x) B.toPolyMatrix).symm

/-- Congruence preserves symmetry of an affine matrix pencil. -/
theorem AffineMatrixPencil.isSymmetric_congrSym {R : Type*} [CommRing R] {n r : ℕ}
    (P : Matrix (Fin r) (Fin r) R) {B : AffineMatrixPencil R n r} (hsym : B.IsSymmetric) :
    (B.congrSym P).IsSymmetric := by
  have hmat_symm : ∀ A : Matrix (Fin r) (Fin r) R, A.IsSymm →
      (P.transpose * A * P).IsSymm := by
    intro A hA
    change (P.transpose * A * P).transpose = P.transpose * A * P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq, mul_assoc]
  exact ⟨hmat_symm B.constMat hsym.1, fun i ↦ hmat_symm (B.varMat i) (hsym.2 i)⟩

/-- Pointwise evaluation commutes with congruence. -/
theorem AffineMatrixPencil.evalAt_congrSym {R : Type*} [CommRing R] {n r : ℕ}
    (P : Matrix (Fin r) (Fin r) R) (B : AffineMatrixPencil R n r) (x : Fin n → R) :
    (B.congrSym P).evalAt x = P.transpose * B.evalAt x * P := by
  unfold AffineMatrixPencil.congrSym AffineMatrixPencil.evalAt
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Congruence multiplies `evalPoly` by `(P.det)^2`. -/
theorem AffineMatrixPencil.evalPoly_congrSym {R : Type*} [CommRing R] {n r : ℕ}
    (P : Matrix (Fin r) (Fin r) R) (B : AffineMatrixPencil R n r) :
    (B.congrSym P).evalPoly = MvPolynomial.C (P.det * P.det) * B.evalPoly := by
  unfold AffineMatrixPencil.evalPoly
  let PC : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) R) := P.map MvPolynomial.C
  have hmap_congr : ∀ A : Matrix (Fin r) (Fin r) R,
      (P.transpose * A * P).map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) =
        PC.transpose * A.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) * PC := by
    intro A
    refine Matrix.ext fun a b ↦ ?_
    simp only [PC, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, map_sum, map_mul]
  have hto : (B.congrSym P).toPolyMatrix = PC.transpose * B.toPolyMatrix * PC := by
    unfold AffineMatrixPencil.congrSym AffineMatrixPencil.toPolyMatrix
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, hmap_congr B.constMat]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hmap_congr (B.varMat i)]
  have hdetP : PC.det = MvPolynomial.C P.det := by
    dsimp only [PC]
    exact (RingHom.map_det MvPolynomial.C P).symm
  rw [hto, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetP, map_mul]
  ring

/-- Slicing `X_{m - 1} ↦ 1` preserves symmetry of an affine matrix pencil. -/
theorem AffineMatrixPencil.isSymmetric_sliceLastOne {R : Type*} [CommRing R] {m r : ℕ}
    (hm : 1 ≤ m) {B : AffineMatrixPencil R m r} (hsym : B.IsSymmetric) :
    (B.sliceLastOne hm).IsSymmetric :=
  ⟨hsym.1.add (hsym.2 _), fun j ↦ hsym.2 ⟨j.val, by omega⟩⟩

/-- Slicing `X_{m - 1} ↦ 1` commutes with `evalPoly`. -/
theorem AffineMatrixPencil.evalPoly_sliceLastOne {R : Type*} [CommRing R] {m r : ℕ}
    (hm : 1 ≤ m) (B : AffineMatrixPencil R m r) :
    (B.sliceLastOne hm).evalPoly = sliceLastOneHom R m B.evalPoly := by
  unfold AffineMatrixPencil.evalPoly
  let φ := sliceLastOneHom R m
  have hmat : (B.sliceLastOne hm).toPolyMatrix = φ.mapMatrix B.toPolyMatrix := by
    refine Matrix.ext fun a b ↦ ?_
    change (B.sliceLastOne hm).toPolyMatrix a b = φ (B.toPolyMatrix a b)
    let lastIdx : Fin m := ⟨m - 1, by omega⟩
    have hb_entry : B.toPolyMatrix a b =
        MvPolynomial.C (B.constMat a b) +
          ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (B.varMat i a b) := by
      simp only [AffineMatrixPencil.toPolyMatrix, Matrix.add_apply, Matrix.map_apply,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hs_entry : (B.sliceLastOne hm).toPolyMatrix a b =
        (MvPolynomial.C (B.constMat a b) + MvPolynomial.C (B.varMat lastIdx a b)) +
          ∑ j : Fin (m - 1),
            MvPolynomial.X j * MvPolynomial.C (B.varMat ⟨j.val, by omega⟩ a b) := by
      simp only [AffineMatrixPencil.toPolyMatrix, AffineMatrixPencil.sliceLastOne, lastIdx,
        Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        map_add]
    rw [hs_entry, hb_entry, map_add, map_sum]
    have hφ_C : ∀ x : R, φ (MvPolynomial.C x) = MvPolynomial.C x := fun x ↦ by
      simp [φ, sliceLastOneHom]
    rw [hφ_C, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx)]
    have hlast_term : φ (MvPolynomial.X lastIdx * MvPolynomial.C (B.varMat lastIdx a b)) =
        MvPolynomial.C (B.varMat lastIdx a b) := by
      rw [map_mul, hφ_C]
      have hX : φ (MvPolynomial.X lastIdx) = 1 := by
        simp only [φ, sliceLastOneHom, MvPolynomial.eval₂Hom_X', lastIdx]
        rw [dite_eq_right (by omega)]
      rw [hX, one_mul]
    have hrest_sum : (∑ i ∈ Finset.univ.erase lastIdx,
        φ (MvPolynomial.X i * MvPolynomial.C (B.varMat i a b))) =
        ∑ j : Fin (m - 1), MvPolynomial.X j * MvPolynomial.C (B.varMat ⟨j.val, by omega⟩ a b) := by
      symm
      refine Finset.sum_bij
        (fun (j : Fin (m - 1)) _ ↦ (⟨j.val, by have := j.2; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
      · intro j _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h; have hv := congrArg Fin.val h; dsimp [lastIdx] at hv; omega
      · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
      · intro i hi
        have hne : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
        have hlt : i.val < m - 1 := by
          by_contra hge; apply hne; ext; dsimp [lastIdx]; omega
        exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro j _
        rw [map_mul, hφ_C]
        simp [φ, sliceLastOneHom, j.2]
    rw [hlast_term, hrest_sum, add_assoc]
  rw [hmat]
  exact (RingHom.map_det φ B.toPolyMatrix).symm

/-- `sliceLastOneHom` commutes with coefficient base-change `MvPolynomial.map`. -/
theorem sliceLastOneHom_map {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (m : ℕ)
    (ψ : R₁ →+* R₂) (P : MvPolynomial (Fin m) R₁) :
    MvPolynomial.map ψ (sliceLastOneHom R₁ m P) =
      sliceLastOneHom R₂ m (MvPolynomial.map ψ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sliceLastOneHom]
  | add f g ihf ihg => simp [map_add, ihf, ihg]
  | mul_X f i ihf =>
    rw [map_mul, map_mul, ihf]
    conv_rhs => rw [map_mul, MvPolynomial.map_X, map_mul]
    congr 1
    simp only [sliceLastOneHom, MvPolynomial.eval₂Hom_X']
    split_ifs with hi <;> simp

/-- Every entry of `P.toPolyMatrix` has total degree at most `1`. -/
theorem AffineMatrixPencil.totalDegree_toPolyMatrix_le_one {R : Type*} [CommRing R] {n r : ℕ}
    (P : AffineMatrixPencil R n r) (a b : Fin r) :
    (P.toPolyMatrix a b).totalDegree ≤ 1 := by
  simp only [AffineMatrixPencil.toPolyMatrix, Matrix.add_apply, Matrix.map_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    rcases subsingleton_or_nontrivial R with _ | _
    · rw [Subsingleton.elim (MvPolynomial.X i) 0, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le 1
    · rw [MvPolynomial.totalDegree_X]

/-- The determinant polynomial of an `r × r` affine matrix pencil has total degree at most `r`. -/
theorem AffineMatrixPencil.totalDegree_evalPoly_le {R : Type*} [CommRing R] {n r : ℕ}
    (P : AffineMatrixPencil R n r) :
    P.evalPoly.totalDegree ≤ r := by
  unfold AffineMatrixPencil.evalPoly
  rw [Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) R).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial (Fin n) R), MvPolynomial.totalDegree_C]
  rw [hsign, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i : Fin r, (P.toPolyMatrix (σ i) i).totalDegree
      ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ P.totalDegree_toPolyMatrix_le_one (σ i) i
    _ = r := by simp

/-! ## 2. Exact, Algebraic Border, Laurent Border, Euclidean, and Zariski Models -/

/-- Exact affine determinantal representation of size `r`:
`f(x) = det(A₀ + ∑_i x_i A_i)` with `A₀, A_i ∈ K^{r × r}`. -/
@[expose]
def HasDetRep (K : Type*) [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  ∃ P : AffineMatrixPencil K n r, P.evalPoly = f

/-- Exact symmetric affine determinantal representation of size `r`. -/
@[expose]
def HasSymDetRep (K : Type*) [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  ∃ P : AffineMatrixPencil K n r, P.IsSymmetric ∧ P.evalPoly = f

/-- Algebraic border affine determinantal representation of size `r`: there exist `q: ℕ`, an `r ×
r` affine-linear pencil
`M(x, ε)` over `K[ε]`, and an error polynomial `g(x, ε) ∈ K[ε][x]` such that
`det(M(x, ε)) = ε^q · f(x) + ε^{q+1} · g(x, ε)`. -/
@[expose]
def HasBorderDetRep (K : Type*) [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  ∃ (q : ℕ) (P : AffineMatrixPencil (Polynomial K) n r)
    (g : MvPolynomial (Fin n) (Polynomial K)),
    P.evalPoly =
      MvPolynomial.C (Polynomial.X ^ q) * MvPolynomial.map Polynomial.C f +
        MvPolynomial.C (Polynomial.X ^ (q + 1)) * g

/-- Algebraic border symmetric affine determinantal representation of size `r`. -/
@[expose]
def HasBorderSymDetRep (K : Type*) [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  ∃ (q : ℕ) (P : AffineMatrixPencil (Polynomial K) n r)
    (g : MvPolynomial (Fin n) (Polynomial K)),
    P.IsSymmetric ∧
    P.evalPoly =
      MvPolynomial.C (Polynomial.X ^ q) * MvPolynomial.map Polynomial.C f +
        MvPolynomial.C (Polynomial.X ^ (q + 1)) * g

/-- Laurent-series border determinantal representation of size `r`, built directly on
`Cslib.Circuits.Arithmetic.Approximates`. -/
@[expose]
def HasLaurentBorderDetRep (K : Type*) [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  ∃ P : AffineMatrixPencil (LaurentSeries K) n r,
    Cslib.Circuits.Arithmetic.Approximates P.evalPoly f

/-- Symmetric Laurent-series border determinantal representation of size `r`. -/
@[expose]
def HasLaurentBorderSymDetRep (K : Type*) [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  ∃ P : AffineMatrixPencil (LaurentSeries K) n r,
    P.IsSymmetric ∧ Cslib.Circuits.Arithmetic.Approximates P.evalPoly f

/-- Monomials in `n` variables of total degree at most `r`. -/
abbrev MonomsLE (n r : ℕ) : Type :=
  { α : Fin n →₀ ℕ // α.sum (fun _ k ↦ k) ≤ r }

/-- Every `MonomsLE n r` is finite. -/
theorem finite_monomsLE (n r : ℕ) : Finite (MonomsLE n r) := by
  have hinj : Function.Injective (fun α : MonomsLE n r ↦ fun i : Fin n ↦
      (⟨α.1 i, Nat.lt_succ_of_le (le_trans
        (by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        α.2)⟩ : Fin (r + 1))) := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  exact Finite.of_injective _ hinj

/-- Coefficient vector of `f` on monomials of total degree at most `r`. -/
@[expose]
noncomputable def coeffVecLE {K : Type*} [CommRing K] {n : ℕ} (r : ℕ)
    (f : MvPolynomial (Fin n) K) : MonomsLE n r → K :=
  fun α ↦ f.coeff α.1

/-- Set `D_r ⊆ K[x]_{≤ r}` of coefficient vectors of exact `r × r` affine determinants
in `ℕ∞`. -/
@[expose]
def exactDetCoeffSet (K : Type*) [CommRing K] (n r : ℕ) : Set (MonomsLE n r → K) :=
  { v | ∃ P : AffineMatrixPencil K n r, coeffVecLE r P.evalPoly = v }

/-- Set `D_r^{sym} ⊆ K[x]_{≤ r}` of coefficient vectors of exact symmetric `r × r` affine
determinants. -/
@[expose]
def exactSymDetCoeffSet (K : Type*) [CommRing K] (n r : ℕ) : Set (MonomsLE n r → K) :=
  { v | ∃ P : AffineMatrixPencil K n r, P.IsSymmetric ∧ coeffVecLE r P.evalPoly = v }

/-- Membership `f ∈ \overline{D_r}^{Zar}` in the Zariski closure of exact `r × r` affine
determinants in `K[x]_{≤ r}`. -/
@[expose]
def InZariskiClosureDetRep (K : Type*) [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  f.totalDegree ≤ r ∧ coeffVecLE r f ∈ zariskiClosure K (exactDetCoeffSet K n r)

/-- Membership `f ∈ \overline{D_r^{sym}}^{Zar}` in the Zariski closure of exact symmetric `r × r`
affine determinants in `K[x]_{≤ r}`. -/
@[expose]
def InZariskiClosureSymDetRep (K : Type*) [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (r : ℕ) : Prop :=
  f.totalDegree ≤ r ∧ coeffVecLE r f ∈ zariskiClosure K (exactSymDetCoeffSet K n r)

/-- Membership `f ∈ \overline{D_r}^{Euc}` in the Euclidean closure of exact `r × r` affine
determinants in `ℂ[x]_{≤ r}`. -/
@[expose]
def InEuclideanClosureDetRep {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (r : ℕ) : Prop :=
  f.totalDegree ≤ r ∧ coeffVecLE r f ∈ closure (exactDetCoeffSet ℂ n r)

/-- Membership `f ∈ \overline{D_r^{sym}}^{Euc}` in the Euclidean closure of exact symmetric `r × r`
affine determinants in `ℂ[x]_{≤ r}`. -/
@[expose]
def InEuclideanClosureSymDetRep {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (r : ℕ) : Prop :=
  f.totalDegree ≤ r ∧ coeffVecLE r f ∈ closure (exactSymDetCoeffSet ℂ n r)

/-- Symmetric exact determinantal complexity `sdc(f)` in `ℕ∞`. -/
@[expose]
noncomputable def symDeterminantalComplexity {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasSymDetRep K f r), (r : ℕ∞)

/-- Border determinantal complexity `\overline{dc}(f)` in `ℕ∞` (Zariski closure model). -/
@[expose]
noncomputable def borderDetComplexity {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : InZariskiClosureDetRep K f r), (r : ℕ∞)

/-- Border symmetric determinantal complexity `\overline{sdc}(f)` in `ℕ∞` (Zariski closure model).
-/
@[expose]
noncomputable def borderSymDetComplexity {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : InZariskiClosureSymDetRep K f r), (r : ℕ∞)

/-- Euclidean border determinantal complexity over `ℂ` in `ℕ∞`. -/
@[expose]
noncomputable def euclideanBorderDetComplexity {n : ℕ}
    (f : MvPolynomial (Fin n) ℂ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : InEuclideanClosureDetRep f r), (r : ℕ∞)

/-- Euclidean border symmetric determinantal complexity over `ℂ` in `ℕ∞`. -/
@[expose]
noncomputable def euclideanBorderSymDetComplexity {n : ℕ}
    (f : MvPolynomial (Fin n) ℂ) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : InEuclideanClosureSymDetRep f r), (r : ℕ∞)

/-- Algebraic border determinantal complexity over `K` in `ℕ∞`. -/
@[expose]
noncomputable def algBorderDetComplexity {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasBorderDetRep K f r), (r : ℕ∞)

/-- Algebraic border symmetric determinantal complexity over `K` in `ℕ∞`. -/
@[expose]
noncomputable def algBorderSymDetComplexity {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) : ℕ∞ :=
  ⨅ (r : ℕ) (_ : HasBorderSymDetRep K f r), (r : ℕ∞)

/-! ## 3. Bridge to `Cslib.Circuits.Arithmetic` and Hierarchy of Models -/

/-- Any polynomial in `Fin n` variables of total degree at most `1` is affine-linear. -/
theorem eq_C_add_sum_X_of_totalDegree_le_one {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (hp : p.totalDegree ≤ 1) :
    p = MvPolynomial.C (p.coeff 0) +
      ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (p.coeff (Finsupp.single i 1)) := by
  classical
  ext d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C, MvPolynomial.coeff_sum]
  have hsum_d :
      (∑ i : Fin n,
          (MvPolynomial.X i *
            MvPolynomial.C (p.coeff (Finsupp.single i 1))).coeff d) =
        ∑ i : Fin n, if Finsupp.single i 1 = d then p.coeff d else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with h
    · rw [← h, mul_one]
    · simp
  rw [hsum_d]
  by_cases hd0 : d = 0
  · subst hd0
    rw [ite_eq_left rfl]
    have hrest : (∑ i : Fin n,
        if Finsupp.single i (1 : ℕ) = (0 : Fin n →₀ ℕ) then p.coeff 0 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [ite_eq_right]
      intro h
      have h1 := Finsupp.ext_iff.mp h i
      simp at h1
    rw [hrest, add_zero]
  · rw [ite_eq_right (Ne.symm hd0), zero_add]
    by_cases hmem : d ∈ p.support
    · have hsum_le : d.sum (fun _ k ↦ k) ≤ 1 :=
        le_trans (MvPolynomial.le_totalDegree hmem) hp
      have hne_supp : d.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hd0 (Finsupp.support_eq_empty.mp hemp)
      obtain ⟨i₀, hi₀⟩ := hne_supp
      have hdi₀_pos : 1 ≤ d i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
      have hdi₀_le : d i₀ ≤ 1 :=
        le_trans (by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)) hsum_le
      have hdi₀ : d i₀ = 1 := le_antisymm hdi₀_le hdi₀_pos
      have hd_eq : d = Finsupp.single i₀ 1 := by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [hdi₀]
        · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hj)]
          by_contra hdj
          have hj_mem : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj
          have hpair : d i₀ + d j ≤ d.sum (fun _ k ↦ k) := by
            rw [Finsupp.sum]
            have hsub : ({i₀, j} : Finset (Fin n)) ⊆ d.support := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hi₀
              · rw [Finset.mem_singleton.mp hx]; exact hj_mem
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ d x) hsub
              (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hj)] at this
          have hdj_pos : 1 ≤ d j := Nat.pos_of_ne_zero hdj
          omega
      rw [Finset.sum_eq_single i₀]
      · rw [ite_eq_left hd_eq.symm]
      · intro j _ hji
        rw [ite_eq_right]
        intro h
        rw [hd_eq] at h
        have h1 := Finsupp.ext_iff.mp h i₀
        rw [Finsupp.single_eq_same, Finsupp.single_apply, ite_eq_right hji] at h1
        omega
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
    · have hcoeff0 : p.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hcoeff0]
      simp

/-- Exact equivalence between `HasDetRep` (affine matrix pencils) and
`Cslib.Circuits.Arithmetic.HasDeterminantalRepresentation`. -/
theorem hasDetRep_iff_hasDeterminantalRepresentation {K : Type*} [CommRing K] {n r : ℕ}
    (f : MvPolynomial (Fin n) K) :
    HasDetRep K f r ↔ Cslib.Circuits.Arithmetic.HasDeterminantalRepresentation f r := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P.toPolyMatrix, fun a b ↦ P.totalDegree_toPolyMatrix_le_one a b, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    let P : AffineMatrixPencil K n r :=
      { constMat := fun a b ↦ (A a b).coeff 0
        varMat := fun i a b ↦ (A a b).coeff (Finsupp.single i 1) }
    refine ⟨P, ?_⟩
    unfold AffineMatrixPencil.evalPoly
    congr 1
    refine Matrix.ext fun a b ↦ ?_
    simp only [AffineMatrixPencil.toPolyMatrix, P, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (eq_C_add_sum_X_of_totalDegree_le_one (A a b) (hA a b)).symm

/-- Every symmetric exact determinantal representation is an exact determinantal representation. -/
theorem hasSymDetRep_imp_hasDetRep {K : Type*} [CommRing K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (h : HasSymDetRep K f r) :
    HasDetRep K f r := by
  rcases h with ⟨P, _, hP⟩
  exact ⟨P, hP⟩

/-- Every symmetric algebraic border representation is an algebraic border representation. -/
theorem hasBorderSymDetRep_imp_hasBorderDetRep {K : Type*} [CommRing K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (h : HasBorderSymDetRep K f r) :
    HasBorderDetRep K f r := by
  rcases h with ⟨q, P, g, _, hP⟩
  exact ⟨q, P, g, hP⟩

/-- Every symmetric Laurent border representation is a Laurent border representation. -/
theorem hasLaurentBorderSymDetRep_imp_hasLaurentBorderDetRep {K : Type*} [CommRing K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (h : HasLaurentBorderSymDetRep K f r) :
    HasLaurentBorderDetRep K f r := by
  rcases h with ⟨P, _, hP⟩
  exact ⟨P, hP⟩

/-- Every exact determinantal representation of size `r` is also an algebraic border determinantal
representation of size `r` (`dc_bar(f) ≤ dc(f)`). -/
theorem hasDetRep_imp_hasBorderDetRep {K : Type*} [CommRing K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (h : HasDetRep K f r) :
    HasBorderDetRep K f r := by
  rcases h with ⟨P, rfl⟩
  refine ⟨0, P.map Polynomial.C, 0, ?_⟩
  rw [P.evalPoly_map Polynomial.C]
  simp

/-- Every exact symmetric determinantal representation is a symmetric algebraic border
determinantal representation (`sdc_bar(f) ≤ sdc(f)`). -/
theorem hasSymDetRep_imp_hasBorderSymDetRep {K : Type*} [CommRing K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (h : HasSymDetRep K f r) :
    HasBorderSymDetRep K f r := by
  rcases h with ⟨P, hsym, rfl⟩
  refine ⟨0, P.map Polynomial.C, 0, P.isSymmetric_map Polynomial.C hsym, ?_⟩
  rw [P.evalPoly_map Polynomial.C]
  simp

/-- Ring homomorphism substituting `ε ↦ δ^r` from `Polynomial K` into `PowerSeries K`. -/
@[expose]
noncomputable def polyToPowerSeriesPow (K : Type*) [CommRing K] (r : ℕ) :
    Polynomial K →+* PowerSeries K :=
  Polynomial.eval₂RingHom (PowerSeries.C : K →+* PowerSeries K) (PowerSeries.X ^ r)

/-- Image of `Polynomial.X` under `polyToPowerSeriesPow`. -/
theorem polyToPowerSeriesPow_X (K : Type*) [CommRing K] (r : ℕ) :
    polyToPowerSeriesPow K r Polynomial.X = PowerSeries.X ^ r := by
  simp [polyToPowerSeriesPow]

private theorem laurent_scale_border_aux {K : Type*} [Field K] {n r q : ℕ}
    {f : MvPolynomial (Fin n) K} {P : AffineMatrixPencil (Polynomial K) n r}
    {g : MvPolynomial (Fin n) (Polynomial K)}
    (hP : P.evalPoly =
      MvPolynomial.C (Polynomial.X ^ q) * MvPolynomial.map Polynomial.C f +
        MvPolynomial.C (Polynomial.X ^ (q + 1)) * g) :
    let φPS : Polynomial K →+* PowerSeries K := polyToPowerSeriesPow K r
    let ιL : PowerSeries K →+* LaurentSeries K := algebraMap (PowerSeries K) (LaurentSeries K)
    let φ : Polynomial K →+* LaurentSeries K := ιL.comp φPS
    let μ : LaurentSeries K := HahnSeries.single (-(q : ℤ)) (1 : K)
    ((P.map φ).scale μ).evalPoly =
      MvPolynomial.map ιL
        (MvPolynomial.map (PowerSeries.C : K →+* PowerSeries K) f +
          MvPolynomial.C (PowerSeries.X ^ r) * MvPolynomial.map φPS g) := by
  intro φPS ιL φ μ
  rw [AffineMatrixPencil.evalPoly_scale, AffineMatrixPencil.evalPoly_map]
  have hcomp : MvPolynomial.map φ P.evalPoly =
      MvPolynomial.map ιL (MvPolynomial.map φPS P.evalPoly) := by
    rw [MvPolynomial.map_map]
  rw [hcomp, hP]
  simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
  have hps_c : φPS.comp Polynomial.C = (PowerSeries.C : K →+* PowerSeries K) := by
    ext c; simp [φPS, polyToPowerSeriesPow]
  rw [hps_c]
  have hps_x : ∀ k : ℕ, φPS (Polynomial.X ^ k) = (PowerSeries.X : PowerSeries K) ^ (k * r) := by
    intro k
    rw [map_pow, polyToPowerSeriesPow_X, ← pow_mul, mul_comm]
  rw [hps_x q, hps_x (q + 1)]
  have hqr : (q + 1) * r = q * r + r := by ring
  rw [hqr, pow_add, map_mul]
  have hX_laur : ιL (PowerSeries.X : PowerSeries K) = HahnSeries.single (1 : ℤ) (1 : K) := by
    simp [ιL]
  have hpow_single : ∀ m : ℕ,
      (HahnSeries.single (1 : ℤ) (1 : K)) ^ m = HahnSeries.single (m : ℤ) (1 : K) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
      push_cast
      rfl
  have hμ_pow : μ ^ r = HahnSeries.single (-((q * r : ℕ) : ℤ)) (1 : K) := by
    have hrec : ∀ m : ℕ, μ ^ m = HahnSeries.single (-((q * m : ℕ) : ℤ)) (1 : K) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
        have hz : -((q * m : ℕ) : ℤ) + -(q : ℤ) = -((q * (m + 1) : ℕ) : ℤ) := by
          push_cast; ring
        rw [hz]
    exact hrec r
  have hcancel : μ ^ r * ιL ((PowerSeries.X : PowerSeries K) ^ (q * r)) = 1 := by
    rw [map_pow, hX_laur, hpow_single, hμ_pow, HahnSeries.single_mul_single, one_mul,
        neg_add_cancel]
    rfl
  have hcancel_C : MvPolynomial.C (μ ^ r) *
      MvPolynomial.C (ιL ((PowerSeries.X : PowerSeries K) ^ (q * r))) =
        (1 : MvPolynomial (Fin n) (LaurentSeries K)) := by
    rw [← map_mul, hcancel, map_one]
  rw [MvPolynomial.C_mul]
  have halg : ∀ (u v a b c : MvPolynomial (Fin n) (LaurentSeries K)),
      u * (v * a + v * c * b) = (u * v) * (a + c * b) := fun _ _ _ _ _ ↦ by ring
  rw [halg, hcancel_C, one_mul]

/-- Key `δ`-specialization lemma: any size-`r` algebraic border determinantal representation
`det M(x, ε) = ε^q f(x) + ε^{q+1} g(x, ε)` over `K` induces an exact size-`r`
determinantal representation `B` over `LaurentSeries K` whose determinant lies in
`PowerSeries K` and reduces modulo `δ` to `f(x)`. -/
theorem exists_laurent_exact_rep_of_border {K : Type*} [Field K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (hborder : HasBorderDetRep K f r) :
    ∃ (B : AffineMatrixPencil (LaurentSeries K) n r)
      (rem : MvPolynomial (Fin n) (PowerSeries K)),
      B.evalPoly =
        MvPolynomial.map (algebraMap (PowerSeries K) (LaurentSeries K))
          (MvPolynomial.map (PowerSeries.C : K →+* PowerSeries K) f +
            MvPolynomial.C (PowerSeries.X ^ r) * rem) := by
  rcases hborder with ⟨q, P, g, hP⟩
  let φPS : Polynomial K →+* PowerSeries K := polyToPowerSeriesPow K r
  let ιL : PowerSeries K →+* LaurentSeries K := algebraMap (PowerSeries K) (LaurentSeries K)
  let φ : Polynomial K →+* LaurentSeries K := ιL.comp φPS
  let μ : LaurentSeries K := HahnSeries.single (-(q : ℤ)) (1 : K)
  exact ⟨(P.map φ).scale μ, MvPolynomial.map φPS g, laurent_scale_border_aux hP⟩

/-- Symmetric analogue of `exists_laurent_exact_rep_of_border`, preserving `IsSymmetric`. -/
theorem exists_laurent_exact_symRep_of_border {K : Type*} [Field K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (hborder : HasBorderSymDetRep K f r) :
    ∃ (B : AffineMatrixPencil (LaurentSeries K) n r)
      (rem : MvPolynomial (Fin n) (PowerSeries K)),
      B.IsSymmetric ∧
      B.evalPoly =
        MvPolynomial.map (algebraMap (PowerSeries K) (LaurentSeries K))
          (MvPolynomial.map (PowerSeries.C : K →+* PowerSeries K) f +
            MvPolynomial.C (PowerSeries.X ^ r) * rem) := by
  rcases hborder with ⟨q, P, g, hsym, hP⟩
  let φPS : Polynomial K →+* PowerSeries K := polyToPowerSeriesPow K r
  let ιL : PowerSeries K →+* LaurentSeries K := algebraMap (PowerSeries K) (LaurentSeries K)
  let φ : Polynomial K →+* LaurentSeries K := ιL.comp φPS
  let μ : LaurentSeries K := HahnSeries.single (-(q : ℤ)) (1 : K)
  exact ⟨(P.map φ).scale μ, MvPolynomial.map φPS g,
    AffineMatrixPencil.isSymmetric_scale μ (AffineMatrixPencil.isSymmetric_map φ hsym),
    laurent_scale_border_aux hP⟩

private theorem ofPowerSeries_coeff_of_neg {K : Type*} [CommRing K] (x : PowerSeries K)
    {i : ℤ} (hi : i < 0) :
    (HahnSeries.ofPowerSeries ℤ K x).coeff i = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  rintro ⟨n, _, hn⟩
  change (n : ℤ) = i at hn
  omega

/-- Any algebraic border determinantal representation of size `r ≥ 1` over a field induces a
Laurent-series border representation (`Cslib.Circuits.Arithmetic.Approximates`). -/
theorem hasBorderDetRep_imp_hasLaurentBorderDetRep {K : Type*} [Field K] {n r : ℕ} (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) K} (hborder : HasBorderDetRep K f r) :
    HasLaurentBorderDetRep K f r := by
  obtain ⟨B, rem, hB⟩ := exists_laurent_exact_rep_of_border hborder
  refine ⟨B, fun d i hi ↦ ?_⟩
  rw [hB, MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  change (HahnSeries.ofPowerSeries ℤ K
    (PowerSeries.C (f.coeff d) +
      PowerSeries.X ^ r * rem.coeff d)).coeff i = _
  rw [map_add, HahnSeries.coeff_add]
  have h1 : (HahnSeries.ofPowerSeries ℤ K (PowerSeries.C (f.coeff d))).coeff i =
      if i = 0 then f.coeff d else 0 := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, HahnSeries.coeff_single]
    simp
  have h2 : (HahnSeries.ofPowerSeries ℤ K
      (PowerSeries.X ^ r * rem.coeff d)).coeff i = 0 := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ofPowerSeries_coeff_of_neg _ hlt
    · have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (PowerSeries.X ^ r * rem.coeff d) 0
      rw [Nat.cast_zero] at h0
      rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
        PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
  rw [h1, h2, add_zero]

/-- Any Laurent-series approximation `Approximates Q f` lifts to a `PowerSeries K` polynomial
reducing modulo `X` to `f`. -/
theorem exists_powerSeries_lift_of_approximates {K : Type*} [CommRing K] {n : ℕ}
    {Q : MvPolynomial (Fin n) (LaurentSeries K)} {f : MvPolynomial (Fin n) K}
    (hQ : Cslib.Circuits.Arithmetic.Approximates Q f) :
    ∃ G : MvPolynomial (Fin n) (PowerSeries K),
      Q = MvPolynomial.map (algebraMap (PowerSeries K) (LaurentSeries K)) G ∧
      MvPolynomial.map (PowerSeries.constantCoeff : PowerSeries K →+* K) G = f := by
  classical
  let toPS : LaurentSeries K → PowerSeries K :=
    fun s ↦ PowerSeries.mk fun k ↦ s.coeff (k : ℤ)
  let G : MvPolynomial (Fin n) (PowerSeries K) :=
    ∑ d ∈ Q.support, MvPolynomial.monomial d (toPS (Q.coeff d))
  have hcoeffG : ∀ d : Fin n →₀ ℕ, G.coeff d = toPS (Q.coeff d) := by
    intro d
    dsimp only [G]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hd : d ∈ Q.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; rw [ite_eq_right hbd]
      · intro hnot; exact False.elim (hnot hd)
    · have h0 : Q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      rw [h0]
      have hto0 : toPS (0 : LaurentSeries K) = 0 := by
        ext k; simp [toPS]
      rw [hto0]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [ite_eq_right (fun (h : b = d) ↦ hd (h ▸ hb))]
  refine ⟨G, ?_, ?_⟩
  · refine MvPolynomial.ext _ _ fun d ↦ ?_
    rw [MvPolynomial.coeff_map, hcoeffG d]
    refine HahnSeries.ext (funext fun i ↦ ?_)
    by_cases hi : 0 ≤ i
    · lift i to ℕ using hi
      change (Q.coeff d).coeff (i : ℤ) = (HahnSeries.ofPowerSeries ℤ K (toPS (Q.coeff d))).coeff i
      rw [HahnSeries.ofPowerSeries_apply_coeff]
      simp [toPS]
    · push Not at hi
      have hneg : (Q.coeff d).coeff i = 0 := by
        have h := hQ d i (le_of_lt hi)
        rw [ite_eq_right (ne_of_lt hi)] at h
        exact h
      change (Q.coeff d).coeff i = (HahnSeries.ofPowerSeries ℤ K (toPS (Q.coeff d))).coeff i
      rw [hneg, ofPowerSeries_coeff_of_neg _ hi]
  · refine MvPolynomial.ext _ _ fun d ↦ ?_
    rw [MvPolynomial.coeff_map, hcoeffG d, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [toPS] using hQ d 0 le_rfl

/-- Every exact determinantal representation lies in the Zariski closure
`InZariskiClosureDetRep`. -/
theorem hasDetRep_imp_inZariskiClosureDetRep {K : Type*} [Field K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (h : HasDetRep K f r) :
    InZariskiClosureDetRep K f r := by
  rcases h with ⟨P, rfl⟩
  exact ⟨P.totalDegree_evalPoly_le, subset_zariskiClosure _ ⟨P, rfl⟩⟩

/-- Every exact symmetric determinantal representation lies in `InZariskiClosureSymDetRep`. -/
theorem hasSymDetRep_imp_inZariskiClosureSymDetRep {K : Type*} [Field K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (h : HasSymDetRep K f r) :
    InZariskiClosureSymDetRep K f r := by
  rcases h with ⟨P, hsym, rfl⟩
  exact ⟨P.totalDegree_evalPoly_le, subset_zariskiClosure _ ⟨P, hsym, rfl⟩⟩

/-- Every Zariski-closed set over `ℂ` is Euclidean-closed, so Euclidean closure is contained in
Zariski closure (`\overline{D_r}^{Euc} ⊆ \overline{D_r}^{Zar}`). -/
theorem inEuclideanClosureDetRep_imp_inZariskiClosureDetRep {n r : ℕ}
    {f : MvPolynomial (Fin n) ℂ} (h : InEuclideanClosureDetRep f r) :
    InZariskiClosureDetRep ℂ f r := by
  refine ⟨h.1, ?_⟩
  rw [mem_zariskiClosure_iff]
  intro Q hQ
  have hcont : Continuous (fun v : MonomsLE n r → ℂ ↦ MvPolynomial.aeval v Q) := by
    simpa [MvPolynomial.aeval_eq_eval] using (MvPolynomial.continuous_eval (p := Q))
  have hclosed : IsClosed { v : MonomsLE n r → ℂ | MvPolynomial.aeval v Q = 0 } :=
    isClosed_eq hcont continuous_const
  exact closure_minimal (fun v hv ↦ hQ v hv) hclosed h.2

/-- Symmetric analogue: Euclidean closure is contained in Zariski closure over `ℂ`. -/
theorem inEuclideanClosureSymDetRep_imp_inZariskiClosureSymDetRep {n r : ℕ}
    {f : MvPolynomial (Fin n) ℂ} (h : InEuclideanClosureSymDetRep f r) :
    InZariskiClosureSymDetRep ℂ f r := by
  refine ⟨h.1, ?_⟩
  rw [mem_zariskiClosure_iff]
  intro Q hQ
  have hcont : Continuous (fun v : MonomsLE n r → ℂ ↦ MvPolynomial.aeval v Q) := by
    simpa [MvPolynomial.aeval_eq_eval] using (MvPolynomial.continuous_eval (p := Q))
  have hclosed : IsClosed { v : MonomsLE n r → ℂ | MvPolynomial.aeval v Q = 0 } :=
    isClosed_eq hcont continuous_const
  exact closure_minimal (fun v hv ↦ hQ v hv) hclosed h.2

/-- Every algebraic border representation of size `r` bounds `f.totalDegree ≤ r`. -/
theorem totalDegree_le_of_hasBorderDetRep {K : Type*} [CommRing K] {n r : ℕ}
    {f : MvPolynomial (Fin n) K} (h : HasBorderDetRep K f r) :
    f.totalDegree ≤ r := by
  classical
  rcases h with ⟨q, P, g, hP⟩
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  by_contra hgt
  push Not at hgt
  have hP0 : P.evalPoly.coeff d = 0 := by
    by_contra hne
    have hmem : d ∈ P.evalPoly.support := MvPolynomial.mem_support_iff.mpr hne
    have hle := le_trans (MvPolynomial.le_totalDegree hmem) P.totalDegree_evalPoly_le
    omega
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) (Polynomial K) ↦ (p.coeff d).coeff q) hP
  rw [hP0, Polynomial.coeff_zero, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    Polynomial.coeff_add] at hcoeff
  have h1 : (Polynomial.X ^ q * Polynomial.C (f.coeff d)).coeff q = f.coeff d := by
    rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
  have h2 : (Polynomial.X ^ (q + 1) * g.coeff d).coeff q = 0 := by
    rw [Polynomial.coeff_X_pow_mul']
    exact ite_eq_right (by omega)
  rw [h1, h2, add_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hd hcoeff.symm

private theorem eval_border_scale_aux {K : Type*} [Field K] {n r q : ℕ}
    {f : MvPolynomial (Fin n) K} {P : AffineMatrixPencil (Polynomial K) n r}
    {g : MvPolynomial (Fin n) (Polynomial K)}
    (hP : P.evalPoly =
      MvPolynomial.C (Polynomial.X ^ q) * MvPolynomial.map Polynomial.C f +
        MvPolynomial.C (Polynomial.X ^ (q + 1)) * g)
    {ε c : K} (hε : ε ≠ 0) (hc : c ^ r = ε⁻¹ ^ q) :
    ((P.map (Polynomial.evalRingHom ε)).scale c).evalPoly =
      f + MvPolynomial.C ε * MvPolynomial.map (Polynomial.evalRingHom ε) g := by
  rw [AffineMatrixPencil.evalPoly_scale, AffineMatrixPencil.evalPoly_map, hP]
  simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
  have hcomp : (Polynomial.evalRingHom ε).comp Polynomial.C = RingHom.id K := by
    ext x; simp
  rw [hcomp, MvPolynomial.map_id, hc]
  have h1 : (Polynomial.evalRingHom ε) (Polynomial.X ^ q) = ε ^ q := by simp
  have h2 : (Polynomial.evalRingHom ε) (Polynomial.X ^ (q + 1)) = ε ^ (q + 1) := by simp
  rw [h1, h2, pow_succ, map_mul]
  have hcancel : (ε⁻¹) ^ q * ε ^ q = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hε, one_pow]
  have hcancel_C : MvPolynomial.C ((ε⁻¹) ^ q) * MvPolynomial.C (ε ^ q) =
      (1 : MvPolynomial (Fin n) K) := by
    rw [← map_mul, hcancel, map_one]
  calc
    MvPolynomial.C (ε⁻¹ ^ q) *
        (MvPolynomial.C (ε ^ q) * f +
          MvPolynomial.C (ε ^ q) * MvPolynomial.C ε *
            MvPolynomial.map (Polynomial.evalRingHom ε) g)
      = (MvPolynomial.C (ε⁻¹ ^ q) * MvPolynomial.C (ε ^ q)) *
          (f + MvPolynomial.C ε * MvPolynomial.map (Polynomial.evalRingHom ε) g) := by ring
    _ = f + MvPolynomial.C ε * MvPolynomial.map (Polynomial.evalRingHom ε) g := by
      rw [hcancel_C, one_mul]

private theorem exists_pow_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {r : ℕ} (hr : 1 ≤ r) (a : K) : ∃ c : K, c ^ r = a := by
  let Qpoly : Polynomial K := Polynomial.X ^ r - Polynomial.C a
  have hdeg : Qpoly.degree ≠ 0 := by
    have hlt : (Polynomial.C a).degree < (Polynomial.X ^ r : Polynomial K).degree :=
      lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; exact_mod_cast hr)
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
    intro h0
    have hr0 : r = 0 := WithBot.coe_inj.mp h0
    omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root Qpoly hdeg
  exact ⟨c, by simpa [Qpoly, Polynomial.IsRoot, sub_eq_zero] using hc⟩

private theorem tendsto_inv_succ_complex :
    Filter.Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℂ)⁻¹)) Filter.atTop (nhds 0) := by
  have hreal : Filter.Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have hcomp : Filter.Tendsto (fun k : ℕ ↦ Complex.ofReal (((k + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds (Complex.ofReal 0)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  simpa using hcomp

private theorem mem_closure_of_border_eq {n r q : ℕ}
    {f : MvPolynomial (Fin n) ℂ} {P : AffineMatrixPencil (Polynomial ℂ) n r}
    {g : MvPolynomial (Fin n) (Polynomial ℂ)} (hr : 1 ≤ r)
    (hP : P.evalPoly =
      MvPolynomial.C (Polynomial.X ^ q) * MvPolynomial.map Polynomial.C f +
        MvPolynomial.C (Polynomial.X ^ (q + 1)) * g)
    {S : Set (MonomsLE n r → ℂ)}
    (hS : ∀ (ε c : ℂ), ε ≠ 0 → c ^ r = ε⁻¹ ^ q →
      coeffVecLE r ((P.map (Polynomial.evalRingHom ε)).scale c).evalPoly ∈ S) :
    coeffVecLE r f ∈ closure S := by
  choose c hc using fun k : ℕ ↦
    exists_pow_eq_of_isAlgClosed (K := ℂ) hr (((((k + 1 : ℕ) : ℂ)⁻¹)⁻¹) ^ q)
  let seq : ℕ → MonomsLE n r → ℂ := fun k ↦
    coeffVecLE r ((P.map (Polynomial.evalRingHom ((k + 1 : ℕ) : ℂ)⁻¹)).scale (c k)).evalPoly
  have hmem : ∀ k : ℕ, seq k ∈ S := fun k ↦
    hS _ (c k) (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))) (hc k)
  have htend : Filter.Tendsto seq Filter.atTop (nhds (coeffVecLE r f)) := by
    rw [tendsto_pi_nhds]
    intro α
    have heq : ∀ k : ℕ, seq k α = coeffVecLE r f α +
        ((k + 1 : ℕ) : ℂ)⁻¹ *
          Polynomial.eval (((k + 1 : ℕ) : ℂ)⁻¹) (g.coeff α.1) := by
      intro k
      have hε : (((k + 1 : ℕ) : ℂ)⁻¹) ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
      dsimp only [seq, coeffVecLE]
      rw [eval_border_scale_aux hP hε (hc k), AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_evalRingHom]
    simp_rw [heq]
    have hg : Filter.Tendsto
        (fun k : ℕ ↦ Polynomial.eval (((k + 1 : ℕ) : ℂ)⁻¹) (g.coeff α.1))
        Filter.atTop (nhds (Polynomial.eval 0 (g.coeff α.1))) :=
      (g.coeff α.1).continuous.continuousAt.tendsto.comp tendsto_inv_succ_complex
    have hmul := tendsto_inv_succ_complex.mul hg
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add hmul
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Every algebraic border representation over `ℂ` of size `r ≥ 1` lies in the Euclidean closure
`InEuclideanClosureDetRep`. -/
theorem hasBorderDetRep_imp_inEuclideanClosureDetRep {n r : ℕ} (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) ℂ} (hborder : HasBorderDetRep ℂ f r) :
    InEuclideanClosureDetRep f r := by
  refine ⟨totalDegree_le_of_hasBorderDetRep hborder, ?_⟩
  rcases hborder with ⟨q, P, g, hP⟩
  exact mem_closure_of_border_eq hr hP fun ε c _ _ ↦
    ⟨(P.map (Polynomial.evalRingHom ε)).scale c, rfl⟩

/-- Symmetric analogue: every symmetric algebraic border representation over `ℂ` of size `r ≥ 1`
lies in the Euclidean closure `InEuclideanClosureSymDetRep`. -/
theorem hasBorderSymDetRep_imp_inEuclideanClosureSymDetRep {n r : ℕ} (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) ℂ} (hborder : HasBorderSymDetRep ℂ f r) :
    InEuclideanClosureSymDetRep f r := by
  refine ⟨totalDegree_le_of_hasBorderDetRep (hasBorderSymDetRep_imp_hasBorderDetRep hborder), ?_⟩
  rcases hborder with ⟨q, P, g, hsym, hP⟩
  exact mem_closure_of_border_eq hr hP fun ε c _ _ ↦
    ⟨(P.map (Polynomial.evalRingHom ε)).scale c,
      AffineMatrixPencil.isSymmetric_scale c (AffineMatrixPencil.isSymmetric_map _ hsym), rfl⟩

private theorem mem_zariskiClosure_of_border_eq {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {n r q : ℕ} {f : MvPolynomial (Fin n) K} {P : AffineMatrixPencil (Polynomial K) n r}
    {g : MvPolynomial (Fin n) (Polynomial K)} (hr : 1 ≤ r)
    (hP : P.evalPoly =
      MvPolynomial.C (Polynomial.X ^ q) * MvPolynomial.map Polynomial.C f +
        MvPolynomial.C (Polynomial.X ^ (q + 1)) * g)
    {S : Set (MonomsLE n r → K)}
    (hS : ∀ (ε c : K), ε ≠ 0 → c ^ r = ε⁻¹ ^ q →
      coeffVecLE r ((P.map (Polynomial.evalRingHom ε)).scale c).evalPoly ∈ S) :
    coeffVecLE r f ∈ zariskiClosure K S := by
  classical
  rw [mem_zariskiClosure_iff]
  intro Q hQ
  let pLine : MonomsLE n r → Polynomial K :=
    fun α ↦ Polynomial.C (f.coeff α.1) + Polynomial.X * g.coeff α.1
  let U : Polynomial K := MvPolynomial.aeval pLine Q
  have hU_eval : ∀ ε : K, Polynomial.eval ε U =
      MvPolynomial.aeval (fun α ↦ Polynomial.eval ε (pLine α)) Q := by
    intro ε
    have h1 := MvPolynomial.comp_aeval_apply (f := pLine) (Polynomial.aeval (R := K) ε) Q
    simpa [U, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h1
  have hU_nz : ∀ ε : K, ε ≠ 0 → Polynomial.eval ε U = 0 := by
    intro ε hε
    obtain ⟨c, hc⟩ := exists_pow_eq_of_isAlgClosed (K := K) hr (ε⁻¹ ^ q)
    have hmem := hS ε c hε hc
    have hvec : (fun α ↦ Polynomial.eval ε (pLine α)) =
        coeffVecLE r ((P.map (Polynomial.evalRingHom ε)).scale c).evalPoly := by
      funext α
      dsimp only [pLine, coeffVecLE]
      rw [eval_border_scale_aux hP hε hc, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_evalRingHom]
      simp
    rw [hU_eval ε, hvec]
    exact hQ _ hmem
  have hU_zero : U = 0 := by
    by_contra hne
    let pts : Finset K := (Finset.range (U.natDegree + 1)).image fun k : ℕ ↦ ((k + 1 : ℕ) : K)
    have hcard : pts.card = U.natDegree + 1 := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range _
      · intro a b hab
        have hnat : a + 1 = b + 1 := Nat.cast_injective hab
        omega
    have hsub : pts ⊆ U.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hU_nz _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hle := Finset.card_le_card hsub
    have hle2 := le_trans (Multiset.toFinset_card_le U.roots) (Polynomial.card_roots' U)
    omega
  have h0 : Polynomial.eval 0 U = 0 := by rw [hU_zero, Polynomial.eval_zero]
  rw [hU_eval 0] at h0
  have hvec0 : (fun α ↦ Polynomial.eval 0 (pLine α)) = coeffVecLE r f := by
    funext α; simp [pLine, coeffVecLE]
  rwa [hvec0] at h0

/-- Over any algebraically closed characteristic-zero field, every size-`r ≥ 1` algebraic border
representation lies in the Zariski closure `InZariskiClosureDetRep`. -/
theorem hasBorderDetRep_imp_inZariskiClosureDetRep {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {n r : ℕ} (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) K} (hborder : HasBorderDetRep K f r) :
    InZariskiClosureDetRep K f r := by
  refine ⟨totalDegree_le_of_hasBorderDetRep hborder, ?_⟩
  rcases hborder with ⟨q, P, g, hP⟩
  exact mem_zariskiClosure_of_border_eq hr hP fun ε c _ _ ↦
    ⟨(P.map (Polynomial.evalRingHom ε)).scale c, rfl⟩

/-- Symmetric analogue: every size-`r ≥ 1` symmetric algebraic border representation lies in
`InZariskiClosureSymDetRep`. -/
theorem hasBorderSymDetRep_imp_inZariskiClosureSymDetRep {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {n r : ℕ} (hr : 1 ≤ r)
    {f : MvPolynomial (Fin n) K} (hborder : HasBorderSymDetRep K f r) :
    InZariskiClosureSymDetRep K f r := by
  refine ⟨totalDegree_le_of_hasBorderDetRep (hasBorderSymDetRep_imp_hasBorderDetRep hborder), ?_⟩
  rcases hborder with ⟨q, P, g, hsym, hP⟩
  exact mem_zariskiClosure_of_border_eq hr hP fun ε c _ _ ↦
    ⟨(P.map (Polynomial.evalRingHom ε)).scale c,
      AffineMatrixPencil.isSymmetric_scale c (AffineMatrixPencil.isSymmetric_map _ hsym), rfl⟩

/-- Border complexity is bounded above by exact determinantal complexity (`\overline{dc} ≤ dc`). -/
theorem borderDetComplexity_le_determinantalComplexity {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) :
    borderDetComplexity f ≤ Cslib.Circuits.Arithmetic.determinantalComplexity f := by
  rw [Cslib.Circuits.Arithmetic.le_determinantalComplexity_iff]
  intro r hr
  exact iInf₂_le r (hasDetRep_imp_inZariskiClosureDetRep
    ((hasDetRep_iff_hasDeterminantalRepresentation f).mpr hr))

/-- Symmetric border complexity is bounded above by symmetric exact determinantal complexity
(`\overline{sdc} ≤ sdc`). -/
theorem borderSymDetComplexity_le_symDeterminantalComplexity {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) :
    borderSymDetComplexity f ≤ symDeterminantalComplexity f := by
  refine le_iInf₂ fun r hr ↦ ?_
  exact iInf₂_le r (hasSymDetRep_imp_inZariskiClosureSymDetRep hr)

/-- Zariski border complexity is bounded above by Euclidean border complexity over `ℂ`. -/
theorem borderDetComplexity_le_euclideanBorderDetComplexity {n : ℕ}
    (f : MvPolynomial (Fin n) ℂ) :
    borderDetComplexity f ≤ euclideanBorderDetComplexity f := by
  refine le_iInf₂ fun r hr ↦ ?_
  exact iInf₂_le r (inEuclideanClosureDetRep_imp_inZariskiClosureDetRep hr)

/-- Symmetric Zariski border complexity is bounded above by symmetric Euclidean border complexity
over `ℂ`. -/
theorem borderSymDetComplexity_le_euclideanBorderSymDetComplexity {n : ℕ}
    (f : MvPolynomial (Fin n) ℂ) :
    borderSymDetComplexity f ≤ euclideanBorderSymDetComplexity f := by
  refine le_iInf₂ fun r hr ↦ ?_
  exact iInf₂_le r (inEuclideanClosureSymDetRep_imp_inZariskiClosureSymDetRep hr)

/-! ## 4. Coefficient-Linear Matrix Invariants and Zariski/Laurent Rank Semicontinuity -/

/-- Coefficient-linear polynomial-to-matrix invariant (encompassing Hessian at a point,
shifted first-derivative matrices, and Koszul flattenings) that commutes with arbitrary
ring homomorphisms. -/
@[ext]
structure PolyMatrixInvariant (K : Type*) [Zero K] (n a b : ℕ) where
  /-- Matrix of finitely supported monomial weight functionals over `K`. -/
  weights : Fin a → Fin b → ((Fin n →₀ ℕ) →₀ K)

/-- Evaluate `L: PolyMatrixInvariant K n a b` over any `CommRing S` via `φ: K →+* S`. -/
@[expose]
noncomputable def PolyMatrixInvariant.evalAt {K S : Type*} [CommRing K] [CommRing S]
    {n a b : ℕ} (L : PolyMatrixInvariant K n a b) (φ : K →+* S)
    (f : MvPolynomial (Fin n) S) : Matrix (Fin a) (Fin b) S :=
  fun i j ↦ ∑ m ∈ (L.weights i j).support, φ (L.weights i j m) * f.coeff m

/-- Evaluate `L` over the base ring `K`. -/
@[expose]
noncomputable def PolyMatrixInvariant.eval {K : Type*} [CommRing K] {n a b : ℕ}
    (L : PolyMatrixInvariant K n a b) (f : MvPolynomial (Fin n) K) :
    Matrix (Fin a) (Fin b) K :=
  L.evalAt (RingHom.id K) f

/-- Evaluation of a `PolyMatrixInvariant` commutes with coefficient base-change. -/
theorem PolyMatrixInvariant.evalAt_map {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]
    {n a b : ℕ} (L : PolyMatrixInvariant K n a b) (φ : K →+* R) (ψ : R →+* S)
    (f : MvPolynomial (Fin n) R) :
    L.evalAt (ψ.comp φ) (MvPolynomial.map ψ f) = (L.evalAt φ f).map ψ := by
  ext i j
  simp only [PolyMatrixInvariant.evalAt, Matrix.map_apply, map_sum, map_mul, RingHom.comp_apply,
    MvPolynomial.coeff_map]

/-- Evaluation of a `PolyMatrixInvariant` is additive in the polynomial. -/
theorem PolyMatrixInvariant.evalAt_add {K S : Type*} [CommRing K] [CommRing S]
    {n a b : ℕ} (L : PolyMatrixInvariant K n a b) (φ : K →+* S)
    (f g : MvPolynomial (Fin n) S) :
    L.evalAt φ (f + g) = L.evalAt φ f + L.evalAt φ g := by
  ext i j
  simp only [PolyMatrixInvariant.evalAt, Matrix.add_apply, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Evaluation of a `PolyMatrixInvariant` is scalar-linear in the polynomial. -/
theorem PolyMatrixInvariant.evalAt_C_mul {K S : Type*} [CommRing K] [CommRing S]
    {n a b : ℕ} (L : PolyMatrixInvariant K n a b) (φ : K →+* S)
    (c : S) (f : MvPolynomial (Fin n) S) :
    L.evalAt φ (MvPolynomial.C c * f) = c • L.evalAt φ f := by
  ext i j
  simp only [PolyMatrixInvariant.evalAt, Matrix.smul_apply, smul_eq_mul,
    MvPolynomial.coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Rank lower bound from a nonsingular square submatrix over a field. -/
theorem matrix_rank_ge_of_det_submatrix_ne_zero {F : Type*} [Field F] {a b k : ℕ}
    (M : Matrix (Fin a) (Fin b) F) (rowIdx : Fin k → Fin a) (colIdx : Fin k → Fin b)
    (hdet : (M.submatrix rowIdx colIdx).det ≠ 0) :
    k ≤ M.rank := by
  let S := M.submatrix rowIdx colIdx
  have hlin_S : LinearIndependent F S.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : S *ᵥ c = 0 := by
      ext r
      simpa [Matrix.mulVec, dotProduct, S, Matrix.col_apply, mul_comm] using congrFun hc r
    have hunit : IsUnit S.det := Ne.isUnit hdet
    have hc_eq : c = S⁻¹ *ᵥ (S *ᵥ c) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hunit, Matrix.one_mulVec]
    rw [hmul, Matrix.mulVec_zero] at hc_eq
    exact congrFun hc_eq
  have hlin_M : LinearIndependent F (fun s : Fin k ↦ M.col (colIdx s)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.linearIndependent_iff] at hlin_S
    refine hlin_S c ?_
    ext r
    have hr := congrFun hc (rowIdx r)
    simpa [S, Matrix.col_apply, Matrix.submatrix_apply] using hr
  have hsub : Submodule.span F (Set.range fun s : Fin k ↦ M.col (colIdx s)) ≤
      LinearMap.range M.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact ⟨Pi.single (colIdx s) 1, by ext i; simp [Matrix.col_apply]⟩
  calc
    k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = Module.finrank F (Submodule.span F (Set.range fun s : Fin k ↦ M.col (colIdx s))) :=
        (finrank_span_eq_card hlin_M).symm
    _ ≤ Module.finrank F (LinearMap.range M.mulVecLin) := Submodule.finrank_mono hsub
    _ = M.rank := rfl

/-- Conversely, over a field, any matrix `M` of rank `≥ k` admits `k` linearly independent
columns. -/
theorem exists_linIndep_cols_of_rank_ge {F : Type*} [Field F] {a b k : ℕ}
    (M : Matrix (Fin a) (Fin b) F) (hk : k ≤ M.rank) :
    ∃ colIdx : Fin k → Fin b, LinearIndependent F (fun s : Fin k ↦ M.col (colIdx s)) := by
  classical
  let IndepSets : Finset (Finset (Fin b)) :=
    Finset.univ.filter fun T : Finset (Fin b) ↦
      LinearIndependent F (fun s : T ↦ M.col s.1)
  have hempty : (∅ : Finset (Fin b)) ∈ IndepSets := by
    simp only [IndepSets, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fintype.linearIndependent_iff]
    intro g _ ⟨x, hx⟩
    exact False.elim (Finset.notMem_empty x hx)
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image IndepSets Finset.card ⟨∅, hempty⟩
  have hlin_T : LinearIndependent F (fun s : T ↦ M.col s.1) := (Finset.mem_filter.mp hT_mem).2
  have hspan_le : LinearMap.range M.mulVecLin ≤
      Submodule.span F (Set.range fun s : T ↦ M.col s.1) := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_contra hnot
    have hj_not : j ∉ T := by
      intro hjT
      exact hnot (Submodule.subset_span ⟨⟨j, hjT⟩, rfl⟩)
    let T' : Finset (Fin b) := insert j T
    have hT'_indep : T' ∈ IndepSets := by
      simp only [IndepSets, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let jSub : T' := ⟨j, Finset.mem_insert_self j T⟩
      have hsplit : (∑ u : T', c u • M.col u.1) =
          c jSub • M.col j +
            ∑ s : T, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • M.col s.1 := by
        let cExt : Fin b → F := fun x ↦ if hx : x ∈ T' then c ⟨x, hx⟩ else 0
        have h1 : (∑ u : T', c u • M.col u.1) = ∑ x ∈ T', cExt x • M.col x := by
          rw [← Finset.sum_attach T']
          change (∑ u ∈ T'.attach, c u • M.col u.1) = _
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [cExt]
          rw [dite_eq_left u.2]
        have h2 : (∑ s : T, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • M.col s.1) =
            ∑ x ∈ T, cExt x • M.col x := by
          rw [← Finset.sum_attach T]
          change (∑ s ∈ T.attach, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • M.col s.1) = _
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [cExt]
          rw [dite_eq_left (Finset.mem_insert_of_mem s.2)]
        have h3 : cExt j = c jSub := dite_eq_left (Finset.mem_insert_self j T)
        rw [h1, h2, ← h3]
        exact Finset.sum_insert hj_not
      rw [hsplit] at hc
      by_cases hcj : c jSub = 0
      · rw [hcj, zero_smul, zero_add] at hc
        rw [Fintype.linearIndependent_iff] at hlin_T
        intro u
        rcases Finset.mem_insert.mp u.2 with hu_eq | huT
        · have huv : u = jSub := Subtype.ext hu_eq
          rw [huv]; exact hcj
        · exact hlin_T _ hc ⟨u.1, huT⟩
      · exfalso
        apply hnot
        have h1 : c jSub • M.col j =
            -∑ s : T, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • M.col s.1 :=
          eq_neg_of_add_eq_zero_left hc
        have hmj : M.col j =
            -(c jSub)⁻¹ • ∑ s : T, c ⟨s.1, Finset.mem_insert_of_mem s.2⟩ • M.col s.1 := by
          calc
            M.col j = (c jSub)⁻¹ • (c jSub • M.col j) := by
              rw [inv_smul_smul₀ hcj]
            _ = _ := by rw [h1, smul_neg, neg_smul]
        rw [hmj]
        exact Submodule.smul_mem _ _
          (Submodule.sum_mem _ fun s _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))
    have hcard_le := hT_max T' hT'_indep
    have hcard_eq : T'.card = T.card + 1 := Finset.card_insert_of_notMem hj_not
    omega
  have hcard : k ≤ Fintype.card T := by
    have hfr : Module.finrank F (Submodule.span F (Set.range fun s : T ↦ M.col s.1)) =
        Fintype.card T := finrank_span_eq_card hlin_T
    have hmono : M.rank ≤
        Module.finrank F (Submodule.span F (Set.range fun s : T ↦ M.col s.1)) :=
      Submodule.finrank_mono hspan_le
    omega
  let emb : Fin k → T := fun s ↦ (Fintype.equivFin T).symm (Fin.castLE hcard s)
  have hemb_inj : Function.Injective emb :=
    (Fintype.equivFin T).symm.injective.comp (Fin.castLE_injective hcard)
  refine ⟨fun s ↦ (emb s).1, ?_⟩
  exact hlin_T.comp emb hemb_inj

/-- Over a field, any matrix `M` of rank `≥ k` admits a `k × k` submatrix with nonzero
determinant. -/
theorem exists_submatrix_det_ne_zero_of_rank_ge {F : Type*} [Field F] {a b k : ℕ}
    (M : Matrix (Fin a) (Fin b) F) (hk : k ≤ M.rank) :
    ∃ (rowIdx : Fin k → Fin a) (colIdx : Fin k → Fin b),
      (M.submatrix rowIdx colIdx).det ≠ 0 := by
  obtain ⟨colIdx, hlinC⟩ := exists_linIndep_cols_of_rank_ge M hk
  let C : Matrix (Fin a) (Fin k) F := M.submatrix id colIdx
  have hC_rank : k ≤ C.transpose.rank := by
    rw [Matrix.rank_transpose]
    have hsub : Submodule.span F (Set.range C.col) ≤ LinearMap.range C.mulVecLin := by
      rw [Matrix.range_mulVecLin]
    have hC_col : C.col = fun s : Fin k ↦ M.col (colIdx s) := by
      funext s i; rfl
    have hlinC' : LinearIndependent F C.col := by
      rw [hC_col]; exact hlinC
    calc
      k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
      _ = Module.finrank F (Submodule.span F (Set.range C.col)) :=
          (finrank_span_eq_card hlinC').symm
      _ ≤ Module.finrank F (LinearMap.range C.mulVecLin) := Submodule.finrank_mono hsub
      _ = C.rank := rfl
  obtain ⟨rowIdx, hlinR⟩ := exists_linIndep_cols_of_rank_ge C.transpose hC_rank
  refine ⟨rowIdx, colIdx, ?_⟩
  intro hdet0
  have hdetT : ((M.submatrix rowIdx colIdx).transpose).det = 0 := by
    rw [Matrix.det_transpose, hdet0]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  rw [Fintype.linearIndependent_iff] at hlinR
  have hcomb : ∑ r : Fin k, v r • C.transpose.col (rowIdx r) = 0 := by
    ext s
    have hs := congrFun hv0 s
    simpa [C, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply,
      Matrix.submatrix_apply, mul_comm] using hs
  exact hv_ne (funext (hlinR v hcomb))

/-- **Zariski / Laurent Border Rank Closure**:
Any coefficient-linear matrix invariant `L` whose rank is bounded by `R` on all exact `r × r`
determinants over field extensions of `K` automatically has rank `≤ R` on every border size-`r`
determinant `f`. -/
theorem border_rank_closure.{u} {K : Type u} [Field K] {n a b r R : ℕ} (hr : 1 ≤ r)
    (L : PolyMatrixInvariant K n a b)
    (hexact : ∀ (F : Type u) [Field F] (φ : K →+* F) (P : AffineMatrixPencil F n r),
      (L.evalAt φ P.evalPoly).rank ≤ R)
    {f : MvPolynomial (Fin n) K} (hborder : HasBorderDetRep K f r) :
    (L.eval f).rank ≤ R := by
  by_contra hgt
  have hge : R + 1 ≤ (L.eval f).rank := by omega
  obtain ⟨rowIdx, colIdx, hdet_ne⟩ := exists_submatrix_det_ne_zero_of_rank_ge (L.eval f) hge
  obtain ⟨B, rem, hB⟩ := exists_laurent_exact_rep_of_border hborder
  let ιPS : K →+* PowerSeries K := (PowerSeries.C : K →+* PowerSeries K)
  let ιL : PowerSeries K →+* LaurentSeries K := algebraMap (PowerSeries K) (LaurentSeries K)
  have hrank_le : (L.evalAt (ιL.comp ιPS) B.evalPoly).rank ≤ R :=
    hexact (LaurentSeries K) (ιL.comp ιPS) B
  let MPS : Matrix (Fin a) (Fin b) (PowerSeries K) :=
    (L.eval f).map ιPS + ((PowerSeries.X : PowerSeries K) ^ r) • L.evalAt ιPS rem
  have hML : L.evalAt (ιL.comp ιPS) B.evalPoly = MPS.map ιL := by
    rw [hB, L.evalAt_map ιPS ιL, L.evalAt_add, L.evalAt_C_mul]
    have hf_map : L.evalAt ιPS (MvPolynomial.map ιPS f) = (L.eval f).map ιPS := by
      simpa [PolyMatrixInvariant.eval] using L.evalAt_map (RingHom.id K) ιPS f
    rw [hf_map]
  let subPS := MPS.submatrix rowIdx colIdx
  have hconst_mat : subPS.map (PowerSeries.constantCoeff : PowerSeries K →+* K) =
      (L.eval f).submatrix rowIdx colIdx := by
    ext i j
    simp only [subPS, MPS, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul, ιPS, PowerSeries.constantCoeff_C,
      map_pow, PowerSeries.constantCoeff_X]
    have hzero : (0 : K) ^ r = 0 := zero_pow (by omega)
    rw [hzero, zero_mul, add_zero]
  have hconst_det : (PowerSeries.constantCoeff : PowerSeries K →+* K) subPS.det =
      ((L.eval f).submatrix rowIdx colIdx).det := by
    rw [← hconst_mat]
    exact RingHom.map_det (PowerSeries.constantCoeff : PowerSeries K →+* K) subPS
  have hdet_ps_ne : subPS.det ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hconst_det
    exact hdet_ne hconst_det.symm
  have hinj_L : Function.Injective ιL := HahnSeries.ofPowerSeries_injective
  have hdet_L_ne : ((L.evalAt (ιL.comp ιPS) B.evalPoly).submatrix rowIdx colIdx).det ≠ 0 := by
    rw [hML]
    have hsub_map : (MPS.map ιL).submatrix rowIdx colIdx = ιL.mapMatrix subPS := by
      ext i j; rfl
    rw [hsub_map, ← RingHom.map_det]
    intro h0
    exact hdet_ps_ne (hinj_L (h0.trans (map_zero ιL).symm))
  have hge_L := matrix_rank_ge_of_det_submatrix_ne_zero _ rowIdx colIdx hdet_L_ne
  omega

/-! ## 5. Power Sums, Critical-Flag Polar System, Jacobian, and Conormal Bound -/

/-- The `m`-variate degree-`d` power-sum polynomial `∑_{i < m} X_i^d ∈ K[X_0,..., X_{m-1}]`. -/
@[expose]
noncomputable def powerSum (K : Type*) [CommRing K] (m d : ℕ) : MvPolynomial (Fin m) K :=
  ∑ i : Fin m, (MvPolynomial.X i) ^ d

/-- The Jacobian matrix `(∂f_j / ∂x_i)(p)` of a polynomial map `F: Fin a → MvPolynomial (Fin b) R`
at `p: Fin b → R`. -/
@[expose]
noncomputable def polyJacobian {R : Type*} [CommRing R] {a b : ℕ}
    (F : Fin a → MvPolynomial (Fin b) R) (p : Fin b → R) : Matrix (Fin a) (Fin b) R :=
  fun j i ↦ MvPolynomial.eval p (MvPolynomial.pderiv i (F j))

/-- Critical-flag polar system on `Fin (m - 1)` variables (`m ≥ 3`):
the first `m - 2` equations are `∂_j G - c_j ∂_{m-2} G = 0`, and equation `m - 2` is `G = 0`. -/
@[expose]
noncomputable def critFlagSys {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m)
    (G : MvPolynomial (Fin (m - 1)) R) (c : Fin (m - 2) → R) :
    Fin (m - 1) → MvPolynomial (Fin (m - 1)) R :=
  fun j ↦
    if hj : j.val < m - 2 then
      MvPolynomial.pderiv j G -
        MvPolynomial.C (c ⟨j.val, hj⟩) * MvPolynomial.pderiv ⟨m - 2, by omega⟩ G
    else
      G

/-- Conormal critical-flag's tridegree combinatorial bound `B(r, m)`:
`B(r, m) = ∑_{i=1}^{m-1} C(r, i) · C(r - 1, m - 1 - i) · C(m - 2, i - 1)`. -/
@[expose]
def conormalFlagBound (r m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (m - 1),
    r.choose i * (r - 1).choose (m - 1 - i) * (m - 2).choose (i - 1)

end CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
