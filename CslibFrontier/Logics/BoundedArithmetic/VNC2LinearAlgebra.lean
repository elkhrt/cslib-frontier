/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Balanced
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Pi
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Circuit.SimulationDepth
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Low-depth algebraic linear algebra and Cayley-Hamilton identities

This module develops polynomial-size, `O((log n) ^ 2)`-depth arithmetic and Boolean linear algebra
constructions together with the algebraic characteristic-polynomial, Cayley-Hamilton, and adjugate
identities over arbitrary commutative rings that underlie low-depth parallel linear algebra.

## Mathematical overview

1. **Polynomial adjugate and Cayley-Hamilton identities.** For any `n × n` matrix `M` over a
   commutative ring `R`, the coefficient matrices
   `charAdjugateCoeff M d = ∑ j < n - d, χ_M.coeff (d + 1 + j) • M ^ j` satisfy the recurrence
   `charAdjugateCoeff M d = χ_M.coeff (d + 1) • 1 + M * charAdjugateCoeff M (d + 1)` and terminate
   at `M * charAdjugateCoeff M 0 + χ_M.coeff 0 • 1 = 0` by Cayley-Hamilton. Assembling them into
   `charAdjugateMatrix M` yields `charmatrix M * charAdjugateMatrix M = χ_M • 1`; because `χ_M` is
   monic and therefore regular in `R[X]`, this forces `adjugate (charmatrix M) =
   charAdjugateMatrix M` over every commutative ring. Evaluating at `0` expresses the classical
   adjugate directly as a polynomial in `M`:
   `M.adjugate = (-1) ^ (n - 1) • ∑ j < n, χ_M.coeff (j + 1) • M ^ j`.

2. **Bordered determinant, Samuelson recurrence, and Berkowitz product.** Expanding an
   `(n + 1) × (n + 1)` matrix `A` along its first row yields the bordered determinant identity
   `A.det = A 0 0 * (tailSubmatrix A).det - topRow A ⬝ᵥ ((tailSubmatrix A).adjugate *ᵥ leftCol A)`
   over any commutative ring. Applying this to `A.charmatrix` and substituting the polynomial
   adjugate identity yields Samuelson's linear recurrence `samuelsonMatrix A *ᵥ charpolyVec M =
   charpolyVec A`, where `samuelsonMatrix A` is an `(n + 2) × (n + 1)` lower-triangular Toeplitz
   matrix whose subdiagonals are `-A 0 0` and `-(topRow A ⬝ᵥ (M ^ e *ᵥ leftCol A))`. Iterating
   across trailing principal submatrices expresses the characteristic polynomial coefficient vector
   of any `n × n` matrix as the first column of a product of `n` square-padded `(n + 1) × (n + 1)`
   Toeplitz matrices (`berkowitzCoeff_eq_charpolyVec`), giving algebraic identities for the
   determinant, adjugate, Cayley-Hamilton equation, and left-to-right invertibility.

3. **Explicit `O((log n) ^ 2)`-depth arithmetic circuits.** Over any commutative ring `K` and any
   ring homomorphism `f : K →+* R`, balanced binary trees of binary additions and matrix
   multiplications (`arithSumCircuit`, `arithMatMulCircuit`, `arithIterMatMulCircuit`,
   `arithMatPowCircuit`) compute iterated products of `k` matrices of size `n × n` in depth
   `≤ 1 + (⌈log₂ n⌉ + 2) * ⌈log₂ k⌉` and size `O(k * n ^ 3)`. Combining matrix powering with
   balanced-tree multiplication of the Berkowitz factors produces explicit polynomial-size,
   `O((log n) ^ 2)`-depth arithmetic circuits for the characteristic polynomial
   (`arithCharpolyCircuit`), determinant (`arithDetCircuit`), and adjugate (`arithAdjugateCircuit`).

4. **Explicit `O((log n) ^ 2)`-depth Boolean circuits and `NC²` membership over `GF(2)`.** Under
   Mathlib's `BooleanRing Bool` (`+` is XOR, `*` is AND), each arithmetic gate is simulated in the
   De Morgan basis with at most `4` gates and depth `3`, giving explicit polynomial-size,
   `O((log n) ^ 2)`-depth De Morgan circuits for `GF(2)` iterated matrix multiplication,
   characteristic polynomials, determinants, and adjugates, and placing the `GF(2)` nonsingularity
   language `gf2DetLanguage` in `Cslib.Circuits.Boolean.NC 2`.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.charAdjugateCoeff`,
  `Cslib.Logic.BoundedArithmetic.charAdjugateMatrix`: polynomial coefficients and matrix of
  `adjugate (X • 1 - M)`.
* `Cslib.Logic.BoundedArithmetic.charpolyVec`,
  `Cslib.Logic.BoundedArithmetic.samuelsonMatrix`: descending characteristic polynomial
  coefficients and the Samuelson lower-triangular Toeplitz transition matrix.
* `Cslib.Logic.BoundedArithmetic.berkowitzFactor`,
  `Cslib.Logic.BoundedArithmetic.berkowitzProd`,
  `Cslib.Logic.BoundedArithmetic.berkowitzCoeff`,
  `Cslib.Logic.BoundedArithmetic.berkowitzDet`,
  `Cslib.Logic.BoundedArithmetic.berkowitzAdjugate`: square-padded Berkowitz matrix factors,
  iterated product, characteristic coefficients, determinant, and adjugate.
* `Cslib.Logic.BoundedArithmetic.arithSumCircuit`,
  `Cslib.Logic.BoundedArithmetic.arithMatMulCircuit`,
  `Cslib.Logic.BoundedArithmetic.arithIterMatMulCircuit`,
  `Cslib.Logic.BoundedArithmetic.arithMatPowCircuit`,
  `Cslib.Logic.BoundedArithmetic.arithCharpolyCircuit`,
  `Cslib.Logic.BoundedArithmetic.arithDetCircuit`,
  `Cslib.Logic.BoundedArithmetic.arithAdjugateCircuit`: explicit low-depth arithmetic circuits.
* `Cslib.Logic.BoundedArithmetic.boolIterMatMulCircuit`,
  `Cslib.Logic.BoundedArithmetic.boolCharpolyCircuit`,
  `Cslib.Logic.BoundedArithmetic.boolDetCircuit`,
  `Cslib.Logic.BoundedArithmetic.boolAdjugateCircuit`,
  `Cslib.Logic.BoundedArithmetic.gf2DetLanguage`: explicit `O((log n) ^ 2)`-depth De Morgan
  circuits and the `GF(2)` determinant language.

## Main results

* `Cslib.Logic.BoundedArithmetic.adjugate_charmatrix_eq_charAdjugateMatrix`:
  `adjugate (charmatrix M) = charAdjugateMatrix M` over every commutative ring.
* `Cslib.Logic.BoundedArithmetic.adjugate_eq_charAdjugateCoeff_zero`: explicit polynomial formula
  for `M.adjugate` in terms of `M.charpoly` and powers of `M`.
* `Cslib.Logic.BoundedArithmetic.det_bordered`: bordered determinant identity over any commutative
  ring.
* `Cslib.Logic.BoundedArithmetic.samuelson_mulVec_charpolyVec`: Samuelson's characteristic
  polynomial recurrence.
* `Cslib.Logic.BoundedArithmetic.berkowitzCoeff_eq_charpolyVec`,
  `Cslib.Logic.BoundedArithmetic.berkowitzDet_eq_det`,
  `Cslib.Logic.BoundedArithmetic.berkowitzAdjugate_eq_adjugate`,
  `Cslib.Logic.BoundedArithmetic.berkowitz_cayley_hamilton`: Berkowitz iterated product theorems
  and Cayley-Hamilton / adjugate identities.
* `Cslib.Logic.BoundedArithmetic.eval_arithIterMatMulCircuit`,
  `Cslib.Logic.BoundedArithmetic.depth_arithIterMatMulCircuit_le`,
  `Cslib.Logic.BoundedArithmetic.size_arithIterMatMulCircuit_le`: balanced-tree iterated matrix
  multiplication semantics, `O(log n * log k)` depth, and `O(k * n ^ 3)` size.
* `Cslib.Logic.BoundedArithmetic.eval_arithCharpolyCircuit`,
  `Cslib.Logic.BoundedArithmetic.depth_arithCharpolyCircuit_le`,
  `Cslib.Logic.BoundedArithmetic.size_arithCharpolyCircuit_le`: polynomial-size, `O((log n) ^ 2)`-
  depth arithmetic circuit for the characteristic polynomial.
* `Cslib.Logic.BoundedArithmetic.eval_arithDetCircuit`,
  `Cslib.Logic.BoundedArithmetic.eval_arithAdjugateCircuit`: polynomial-size, `O((log n) ^ 2)`-depth
  arithmetic circuits for determinant and adjugate.
* `Cslib.Logic.BoundedArithmetic.gf2DetLanguage_mem_NC2`: the `GF(2)` determinant language belongs
  to `Cslib.Circuits.Boolean.NC 2`.
-/

public section

namespace Cslib.Logic.BoundedArithmetic

open Matrix Polynomial Finset Cslib.Circuits
open scoped BigOperators

/-! ### Matrix encoding and decoding utilities -/

section MatrixEncoding

variable {R : Type*} {n k : ℕ}

/-- Encode an `n × n` matrix into a vector of length `n * n` in row-major order. -/
@[expose] def encodeMatrix (A : Matrix (Fin n) (Fin n) R) : Fin (n * n) → R :=
  fun p => A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-- Decode a vector of length `n * n` in row-major order into an `n × n` matrix. -/
@[expose] def decodeMatrix (x : Fin (n * n) → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => x (finProdFinEquiv (i, j))

/-- Evaluating an encoded matrix at row-major index `(i, j)` returns `A i j`. -/
@[simp] theorem encodeMatrix_apply (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    encodeMatrix A (finProdFinEquiv (i, j)) = A i j := by
  simp [encodeMatrix]

/-- Entry `(i, j)` of a decoded matrix is the corresponding coordinate of the vector. -/
@[simp] theorem decodeMatrix_apply (x : Fin (n * n) → R) (i j : Fin n) :
    decodeMatrix x i j = x (finProdFinEquiv (i, j)) := rfl

/-- Decoding an encoded matrix recovers the original matrix. -/
@[simp] theorem decodeMatrix_encodeMatrix (A : Matrix (Fin n) (Fin n) R) :
    decodeMatrix (encodeMatrix A) = A := by
  ext i j
  simp

/-- Encoding a decoded matrix recovers the original vector. -/
@[simp] theorem encodeMatrix_decodeMatrix (x : Fin (n * n) → R) :
    encodeMatrix (decodeMatrix x) = x := by
  funext p
  simp only [encodeMatrix, decodeMatrix, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Encode a tuple of `k` square `n × n` matrices into a vector of length `k * (n * n)`. -/
@[expose] def encodeMatrixTuple (M : Fin k → Matrix (Fin n) (Fin n) R) :
    Fin (k * (n * n)) → R :=
  fun p => encodeMatrix (M (finProdFinEquiv.symm p).1) (finProdFinEquiv.symm p).2

/-- Selecting slice `t` of an encoded matrix tuple recovers `encodeMatrix (M t)`. -/
@[simp] theorem encodeMatrixTuple_apply (M : Fin k → Matrix (Fin n) (Fin n) R)
    (t : Fin k) (p : Fin (n * n)) :
    encodeMatrixTuple M (finProdFinEquiv (t, p)) = encodeMatrix (M t) p := by
  simp [encodeMatrixTuple]

end MatrixEncoding

/-! ### Algebraic Cayley-Hamilton, polynomial adjugate, and bordered determinant identities -/

section AlgebraicIdentities

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The first row of an `(n + 1) × (n + 1)` matrix, omitting the top-left entry. -/
@[expose] def topRow (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun j => A 0 j.succ

/-- The first column of an `(n + 1) × (n + 1)` matrix, omitting the top-left entry. -/
@[expose] def leftCol (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : Fin n → R :=
  fun i => A i.succ 0

/-- The bottom-right `n × n` principal submatrix of an `(n + 1) × (n + 1)` matrix. -/
@[expose] def tailSubmatrix (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  A.submatrix Fin.succ Fin.succ

/-- The `d`-th matrix coefficient of `adjugate (X • 1 - M)`:
`∑ j ∈ range (n - d), M.charpoly.coeff (d + 1 + j) • M ^ j`. -/
@[expose] noncomputable def charAdjugateCoeff (M : Matrix (Fin n) (Fin n) R) (d : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  ∑ j ∈ Finset.range (n - d), M.charpoly.coeff (d + 1 + j) • M ^ j

/-- The polynomial over `Matrix (Fin n) (Fin n) R` representing `adjugate (X • 1 - M)`. -/
@[expose] noncomputable def charAdjugatePoly (M : Matrix (Fin n) (Fin n) R) :
    (Matrix (Fin n) (Fin n) R)[X] :=
  ∑ d ∈ Finset.range n, Polynomial.C (charAdjugateCoeff M d) * Polynomial.X ^ d

/-- The matrix over `R[X]` corresponding to `charAdjugatePoly M`, equal to
`adjugate (charmatrix M)`. -/
@[expose] noncomputable def charAdjugateMatrix (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R[X] :=
  matPolyEquiv.symm (charAdjugatePoly M)

private theorem charpoly_natDegree_le_dim (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.natDegree ≤ n := by
  nontriviality R
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

private theorem charpoly_coeff_dim (M : Matrix (Fin n) (Fin n) R) :
    M.charpoly.coeff n = 1 := by
  nontriviality R
  have hdeg : M.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  calc M.charpoly.coeff n = M.charpoly.coeff M.charpoly.natDegree := by rw [hdeg]
    _ = M.charpoly.leadingCoeff := rfl
    _ = 1 := M.charpoly_monic.leadingCoeff

/-- Explicit finite-sum form of the Cayley-Hamilton theorem over any commutative ring. -/
theorem cayley_hamilton_sum (M : Matrix (Fin n) (Fin n) R) :
    ∑ k ∈ Finset.range (n + 1), M.charpoly.coeff k • M ^ k = 0 := by
  have hdeg : M.charpoly.natDegree < n + 1 := Nat.lt_succ_of_le (charpoly_natDegree_le_dim M)
  have h := Polynomial.aeval_eq_sum_range' (p := M.charpoly) hdeg M
  rw [Matrix.aeval_self_charpoly] at h
  exact h.symm

/-- For `d ≥ n`, `charAdjugateCoeff M d = 0`. -/
theorem charAdjugateCoeff_eq_zero_of_le (M : Matrix (Fin n) (Fin n) R) {d : ℕ} (hd : n ≤ d) :
    charAdjugateCoeff M d = 0 := by
  simp [charAdjugateCoeff, Nat.sub_eq_zero_of_le hd]

/-- Top-degree coefficient: for `n = m + 1`, `charAdjugateCoeff M m = 1`. -/
theorem charAdjugateCoeff_top (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    charAdjugateCoeff M n = 1 := by
  simp [charAdjugateCoeff, charpoly_coeff_dim]

/-- One-step recurrence for `charAdjugateCoeff M d` when `d < n`. -/
theorem charAdjugateCoeff_recurrence (M : Matrix (Fin n) (Fin n) R) {d : ℕ} (hd : d < n) :
    charAdjugateCoeff M d = M.charpoly.coeff (d + 1) • 1 + M * charAdjugateCoeff M (d + 1) := by
  have hsub : n - d = (n - (d + 1)) + 1 := by omega
  unfold charAdjugateCoeff
  rw [hsub, Finset.sum_range_succ', pow_zero, add_zero, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, ← pow_succ', show d + 1 + (j + 1) = d + 1 + 1 + j by omega]

/-- Every coefficient matrix `charAdjugateCoeff M d` commutes with `M`. -/
theorem commute_charAdjugateCoeff (M : Matrix (Fin n) (Fin n) R) (d : ℕ) :
    Commute M (charAdjugateCoeff M d) := by
  unfold Commute SemiconjBy charAdjugateCoeff
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]

/-- Cayley-Hamilton termination equation at `d = 0`:
`M * charAdjugateCoeff M 0 + M.charpoly.coeff 0 • 1 = 0`. -/
theorem mul_charAdjugateCoeff_zero_add (M : Matrix (Fin n) (Fin n) R) :
    M * charAdjugateCoeff M 0 + M.charpoly.coeff 0 • 1 = 0 := by
  have hch := cayley_hamilton_sum M
  rw [Finset.sum_range_succ', pow_zero] at hch
  rw [← hch]
  congr 1
  unfold charAdjugateCoeff
  rw [Nat.sub_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, ← pow_succ', show (0 : ℕ) + 1 + j = j + 1 by omega]

/-- Algebraic factorization in `(Matrix (Fin n) (Fin n) R)[X]`:
`(X - C M) * charAdjugatePoly M = M.charpoly.map (algebraMap R _)`. -/
theorem X_sub_C_mul_charAdjugatePoly (M : Matrix (Fin n) (Fin n) R) :
    (Polynomial.X - Polynomial.C M) * charAdjugatePoly M =
      M.charpoly.map (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
    intro k
    rw [sub_mul, charAdjugatePoly, Finset.mul_sum, Finset.mul_sum, Polynomial.coeff_sub,
      Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Polynomial.coeff_map]
    have hX : ∀ d, ((Polynomial.X : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)[X]) *
        (Polynomial.C (charAdjugateCoeff M d) * Polynomial.X ^ d)).coeff k =
        if d + 1 = k then charAdjugateCoeff M d else 0 := fun d => by
      rw [← mul_assoc, Polynomial.X_mul_C, mul_assoc, ← pow_succ',
        Polynomial.coeff_C_mul_X_pow]
      by_cases h : d + 1 = k
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    have hM : ∀ d, (Polynomial.C M *
        (Polynomial.C (charAdjugateCoeff M d) * Polynomial.X ^ d)).coeff k =
        if d = k then M * charAdjugateCoeff M d else 0 := fun d => by
      rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases h : d = k
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    simp_rw [hX, hM]
    cases k with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Finset.sum_const_zero,
        zero_sub]
      rw [Finset.sum_eq_single 0]
      · rw [ite_eq_left rfl, Algebra.algebraMap_eq_smul_one]
        exact (eq_neg_of_add_eq_zero_right (mul_charAdjugateCoeff_zero_add M)).symm
      · intro b _ hb; exact ite_eq_right hb
      · simp
    | succ r =>
      by_cases hr : r < m
      · have hs1 : ∑ d ∈ Finset.range (m + 1),
            (if d + 1 = r + 1 then charAdjugateCoeff M d else 0) = charAdjugateCoeff M r := by
          rw [Finset.sum_eq_single r]
          · exact ite_eq_left rfl
          · intro b _ hb; exact ite_eq_right (by omega)
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        have hs2 : ∑ d ∈ Finset.range (m + 1),
            (if d = r + 1 then M * charAdjugateCoeff M d else 0) =
            M * charAdjugateCoeff M (r + 1) := by
          rw [Finset.sum_eq_single (r + 1)]
          · exact ite_eq_left rfl
          · intro b _ hb; exact ite_eq_right hb
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
        rw [hs1, hs2, charAdjugateCoeff_recurrence M (by omega), add_sub_cancel_right,
          Algebra.algebraMap_eq_smul_one]
      · by_cases hrm : r = m
        · rcases hrm with rfl
          have hs1 : ∑ d ∈ Finset.range (r + 1),
              (if d + 1 = r + 1 then charAdjugateCoeff M d else 0) = charAdjugateCoeff M r := by
            rw [Finset.sum_eq_single r]
            · exact ite_eq_left rfl
            · intro b _ hb; exact ite_eq_right (by omega)
            · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
          have hs2 : ∑ d ∈ Finset.range (r + 1),
              (if d = r + 1 then M * charAdjugateCoeff M d else 0) = 0 :=
            Finset.sum_eq_zero fun b hb => by
              have hlt := Finset.mem_range.mp hb
              exact ite_eq_right (by omega)
          rw [hs1, hs2, sub_zero, charAdjugateCoeff_top, charpoly_coeff_dim, map_one]
        · have hs1 : ∑ d ∈ Finset.range (m + 1),
              (if d + 1 = r + 1 then charAdjugateCoeff M d else 0) = 0 :=
            Finset.sum_eq_zero fun b hb => by
              have hlt := Finset.mem_range.mp hb
              exact ite_eq_right (by omega)
          have hs2 : ∑ d ∈ Finset.range (m + 1),
              (if d = r + 1 then M * charAdjugateCoeff M d else 0) = 0 :=
            Finset.sum_eq_zero fun b hb => by
              have hlt := Finset.mem_range.mp hb
              exact ite_eq_right (by omega)
          have hcoeff : M.charpoly.coeff (r + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt
              ((charpoly_natDegree_le_dim M).trans_lt (by omega))
          rw [hs1, hs2, sub_zero, hcoeff, map_zero]

/-- Characteristic-matrix factorization:
`charmatrix M * charAdjugateMatrix M = M.charpoly • 1`. -/
theorem charmatrix_mul_charAdjugateMatrix (M : Matrix (Fin n) (Fin n) R) :
    charmatrix M * charAdjugateMatrix M = M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X]) := by
  apply matPolyEquiv.injective
  rw [map_mul, matPolyEquiv_charmatrix, charAdjugateMatrix, AlgEquiv.apply_symm_apply,
    X_sub_C_mul_charAdjugatePoly, matPolyEquiv_smul_one]

/-- **Polynomial adjugate identity over arbitrary commutative rings.**
The adjugate of `X • 1 - M` equals `charAdjugateMatrix M`. -/
theorem adjugate_charmatrix_eq_charAdjugateMatrix (M : Matrix (Fin n) (Fin n) R) :
    adjugate (charmatrix M) = charAdjugateMatrix M := by
  have hmul := congrArg (adjugate (charmatrix M) * ·) (charmatrix_mul_charAdjugateMatrix M)
  rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one] at hmul
  have hreg : IsRegular M.charpoly := M.charpoly_monic.isRegular
  apply Matrix.ext
  intro i j
  have hij := congr_fun₂ hmul i j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact (hreg.left hij).symm

/-- Entrywise coefficient formula for `adjugate (charmatrix M)`. -/
theorem coeff_adjugate_charmatrix (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) (d : ℕ) :
    (adjugate (charmatrix M) i j).coeff d =
      if d < n then charAdjugateCoeff M d i j else 0 := by
  rw [adjugate_charmatrix_eq_charAdjugateMatrix]
  have h1 : (charAdjugateMatrix M i j).coeff d = (charAdjugatePoly M).coeff d i j := by
    rw [charAdjugateMatrix]
    have := matPolyEquiv_coeff_apply (matPolyEquiv.symm (charAdjugatePoly M)) d i j
    simpa only [AlgEquiv.apply_symm_apply] using this.symm
  rw [h1, charAdjugatePoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d < n
  · rw [ite_eq_left hd, Finset.sum_eq_single d]
    · simp
    · intro b _ hb; exact ite_eq_right (Ne.symm hb)
    · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
  · rw [ite_eq_right hd, Finset.sum_eq_zero]
    · rfl
    · intro b hb
      have hlt := Finset.mem_range.mp hb
      exact ite_eq_right (by omega)

/-- **Explicit polynomial formula for the adjugate over any commutative ring:**
`M.adjugate = (-1) ^ (n - 1) • charAdjugateCoeff M 0`. -/
theorem adjugate_eq_charAdjugateCoeff_zero (M : Matrix (Fin n) (Fin n) R) :
    M.adjugate = (-1 : R) ^ (n - 1) • charAdjugateCoeff M 0 := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    have heval : (adjugate (charmatrix M)).map (Polynomial.evalRingHom 0) = adjugate (-M) := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate]
      congr 1
      ext i j
      by_cases h : i = j <;> simp [h, RingHom.mapMatrix_apply]
    have hneg : adjugate (-M) = (-1 : R) ^ m • adjugate M := by
      simpa only [neg_one_smul, Fintype.card_fin, Nat.add_sub_cancel] using
        Matrix.adjugate_smul (-1 : R) M
    have h0 : (adjugate (charmatrix M)).map (Polynomial.evalRingHom 0) =
        charAdjugateCoeff M 0 := by
      ext i j
      simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
        coeff_adjugate_charmatrix, Nat.zero_lt_succ, ↓reduceIte]
    have heq : (-1 : R) ^ m • adjugate M = charAdjugateCoeff M 0 := by
      rw [← hneg, ← heval, h0]
    calc M.adjugate = ((-1 : R) ^ m * (-1 : R) ^ m) • M.adjugate := by
          rw [← mul_pow]; simp
      _ = (-1 : R) ^ m • ((-1 : R) ^ m • M.adjugate) := by rw [mul_smul]
      _ = (-1 : R) ^ (m + 1 - 1) • charAdjugateCoeff M 0 := by
          rw [heq, Nat.add_sub_cancel]

/-- **Bordered determinant identity over any commutative ring:**
expanding along the first row expresses `A.det` using the top-left entry, bottom-right
principal minor, and the adjugate bilinear form. -/
theorem det_bordered (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.det = A 0 0 * (tailSubmatrix A).det -
      dotProduct (topRow A) ((tailSubmatrix A).adjugate *ᵥ leftCol A) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  change A 0 0 * (tailSubmatrix A).det +
      ∑ k : Fin n, (-1) ^ (k.val + 1) * A 0 k.succ *
        (A.submatrix Fin.succ k.succ.succAbove).det = _
  rw [sub_eq_add_neg]
  congr 1
  rw [← Matrix.cramer_eq_adjugate_mulVec, dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsub : (A.submatrix Fin.succ k.succ.succAbove).submatrix id k.cycleRange =
      (tailSubmatrix A).updateCol k (leftCol A) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Fin.succAbove_cycleRange, Matrix.updateCol_apply]
    by_cases hjk : j = k
    · subst hjk
      simp [leftCol]
    · have hne : j.succ ≠ k.succ := (Fin.succ_injective _).ne hjk
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hne, ite_eq_right hjk]
      rfl
  have hdet : ((A.submatrix Fin.succ k.succ.succAbove).submatrix id k.cycleRange).det =
      ((Equiv.Perm.sign k.cycleRange : ℤ) : R) * (A.submatrix Fin.succ k.succ.succAbove).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
  rw [hsub] at hdet
  have hsign : ((Equiv.Perm.sign k.cycleRange : ℤ) : R) = (-1 : R) ^ k.val := by
    rw [Fin.sign_cycleRange]
    simp
  rw [hsign] at hdet
  change (-1 : R) ^ (k.val + 1) * topRow A k * (A.submatrix Fin.succ k.succ.succAbove).det =
    -(topRow A k * ((tailSubmatrix A).updateCol k (leftCol A)).det)
  calc (-1 : R) ^ (k.val + 1) * topRow A k * (A.submatrix Fin.succ k.succ.succAbove).det
      = -(topRow A k * ((-1 : R) ^ k.val * (A.submatrix Fin.succ k.succ.succAbove).det)) := by
        rw [pow_succ]; ring
    _ = -(topRow A k * ((tailSubmatrix A).updateCol k (leftCol A)).det) := by
        rw [← hdet]

end AlgebraicIdentities

/-! ### Samuelson recurrence and Berkowitz Toeplitz product -/

section SamuelsonBerkowitz

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Descending-degree vector of characteristic polynomial coefficients:
`charpolyVec A k = A.charpoly.coeff (n - k.val)`, so index `0` is `1` and index `n` is
`(-1) ^ n * A.det`. -/
@[expose] noncomputable def charpolyVec (A : Matrix (Fin n) (Fin n) R) : Fin (n + 1) → R :=
  fun k => A.charpoly.coeff (n - k.val)

/-- The leading coefficient `charpolyVec A 0` is `1`. -/
@[simp] theorem charpolyVec_zero (A : Matrix (Fin n) (Fin n) R) : charpolyVec A 0 = 1 := by
  simp [charpolyVec, charpoly_coeff_dim]

/-- The constant-term entry `charpolyVec A (Fin.last n)` equals `(-1) ^ n * A.det`. -/
theorem charpolyVec_last (A : Matrix (Fin n) (Fin n) R) :
    charpolyVec A (Fin.last n) = (-1 : R) ^ n * A.det := by
  simp only [charpolyVec, Fin.val_last, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff,
    Fintype.card_fin]
  rw [← mul_assoc, ← mul_pow]
  simp

/-- Recovering the determinant from `charpolyVec A (Fin.last n)`. -/
theorem det_eq_sign_charpolyVec_last (A : Matrix (Fin n) (Fin n) R) :
    A.det = (-1 : R) ^ n * charpolyVec A (Fin.last n) := by
  rw [charpolyVec_last, ← mul_assoc, ← mul_pow]
  simp

/-- The `(n + 2) × (n + 1)` Samuelson lower-triangular Toeplitz transition matrix for an
`(n + 1) × (n + 1)` matrix `A`. -/
@[expose] def samuelsonMatrix (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin (n + 2)) (Fin (n + 1)) R :=
  Matrix.of fun k j =>
    if k.val = j.val then 1
    else if k.val = j.val + 1 then -A 0 0
    else if j.val + 2 ≤ k.val then
      -(topRow A ⬝ᵥ ((tailSubmatrix A) ^ (k.val - j.val - 2) *ᵥ leftCol A))
    else 0

/-- **Samuelson's characteristic polynomial identity in `R[X]`:**
for any `(n + 1) × (n + 1)` matrix `A` with bottom-right principal submatrix `M = tailSubmatrix A`,
`A.charpoly` is obtained from `(X - C (A 0 0)) * M.charpoly` by subtracting the polynomial whose
degree-`d` coefficient is `topRow A ⬝ᵥ (charAdjugateCoeff M d *ᵥ leftCol A)`. -/
theorem samuelson_charpoly (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.charpoly = (Polynomial.X - Polynomial.C (A 0 0)) * (tailSubmatrix A).charpoly -
      ∑ d ∈ Finset.range n,
        Polynomial.C (topRow A ⬝ᵥ (charAdjugateCoeff (tailSubmatrix A) d *ᵥ leftCol A)) *
          Polynomial.X ^ d := by
  have hbord := det_bordered A.charmatrix
  have htail : tailSubmatrix A.charmatrix = (tailSubmatrix A).charmatrix := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [tailSubmatrix]
    · simp [tailSubmatrix, hij]
  have htop : topRow A.charmatrix = fun j => -Polynomial.C (topRow A j) := by
    funext j
    simp [topRow, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm]
  have hleft : leftCol A.charmatrix = fun i => -Polynomial.C (leftCol A i) := by
    funext i
    simp [leftCol]
  change A.charmatrix.det = _
  rw [hbord, htail, htop, hleft, Matrix.charmatrix_apply_eq]
  change (Polynomial.X - Polynomial.C (A 0 0)) * (tailSubmatrix A).charpoly - _ = _
  congr 1
  ext d
  have hterm : ((fun j => -Polynomial.C (topRow A j)) ⬝ᵥ
      ((tailSubmatrix A).charmatrix.adjugate *ᵥ fun i => -Polynomial.C (leftCol A i))).coeff d =
      ∑ j : Fin n, topRow A j *
        ∑ i : Fin n, (adjugate (tailSubmatrix A).charmatrix j i).coeff d * leftCol A i := by
    simp only [dotProduct, mulVec, Polynomial.finsetSum_coeff, neg_mul, mul_neg, neg_neg,
      Finset.mul_sum, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
  rw [hterm, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hd : d < n
  · rw [Finset.sum_eq_single d]
    · simp only [↓reduceIte, dotProduct, mulVec]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_adjugate_charmatrix, ite_eq_left hd]
    · intro b _ hb; exact ite_eq_right (Ne.symm hb)
    · intro hmem; exact absurd (Finset.mem_range.mpr hd) hmem
  · symm
    rw [Finset.sum_eq_zero]
    · symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_eq_zero, mul_zero]
      intro i _
      rw [coeff_adjugate_charmatrix, ite_eq_right hd, zero_mul]
    · intro b hb
      have hlt := Finset.mem_range.mp hb
      exact ite_eq_right (by omega)

/-- **Samuelson's recurrence in matrix-vector form:**
multiplying `charpolyVec (tailSubmatrix A)` by the lower-triangular Toeplitz matrix
`samuelsonMatrix A` produces `charpolyVec A`. -/
theorem samuelson_mulVec_charpolyVec (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    samuelsonMatrix A *ᵥ charpolyVec (tailSubmatrix A) = charpolyVec A := by
  let M := tailSubmatrix A
  ext k
  have hpoly := congrArg (fun p => p.coeff (n + 1 - k.val)) (samuelson_charpoly A)
  rw [sub_mul] at hpoly
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow] at hpoly
  simp only [Polynomial.coeff_C_mul] at hpoly
  change (samuelsonMatrix A *ᵥ charpolyVec M) k = A.charpoly.coeff (n + 1 - k.val)
  rw [hpoly]
  have h1 : (Polynomial.X * M.charpoly).coeff (n + 1 - k.val) =
      ∑ j : Fin (n + 1), if k.val = j.val then charpolyVec M j else 0 := by
    by_cases hkn : k.val < n + 1
    · have hsucc : n + 1 - k.val = (n - k.val) + 1 := by omega
      rw [hsucc, Polynomial.coeff_X_mul, Finset.sum_eq_single ⟨k.val, hkn⟩]
      · simp only [↓reduceIte, charpolyVec]
      · intro j _ hj
        exact ite_eq_right fun heq => hj (Fin.ext heq.symm)
      · simp
    · have hk : k.val = n + 1 := by omega
      rw [hk, Nat.sub_self, Polynomial.coeff_X_mul_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  have h2 : -(A 0 0 * M.charpoly.coeff (n + 1 - k.val)) =
      ∑ j : Fin (n + 1),
        if k.val = j.val + 1 then (-A 0 0) * charpolyVec M j else 0 := by
    by_cases hk0 : k.val = 0
    · have hlt : M.charpoly.natDegree < n + 1 :=
        (charpoly_natDegree_le_dim M).trans_lt (by omega)
      rw [hk0, Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, neg_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
    · have hjlt : k.val - 1 < n + 1 := by omega
      rw [Finset.sum_eq_single ⟨k.val - 1, hjlt⟩]
      · have hk1 : k.val = (⟨k.val - 1, hjlt⟩ : Fin (n + 1)).val + 1 := by dsimp only; omega
        rw [ite_eq_left hk1, charpolyVec, neg_mul]
        rw [show n + 1 - k.val = n - (⟨k.val - 1, hjlt⟩ : Fin (n + 1)).val by dsimp only; omega]
      · intro j _ hj
        exact ite_eq_right fun heq => hj (Fin.ext (by dsimp only; omega))
      · simp
  have h3 : -(∑ d ∈ Finset.range n,
      if n + 1 - k.val = d then
        topRow A ⬝ᵥ (charAdjugateCoeff M d *ᵥ leftCol A)
      else 0) =
      ∑ j : Fin (n + 1),
        if j.val + 2 ≤ k.val then
          -(topRow A ⬝ᵥ (M ^ (k.val - j.val - 2) *ᵥ leftCol A)) * charpolyVec M j
        else 0 := by
    by_cases hk2 : k.val < 2
    · have hlhs : ∑ d ∈ Finset.range n,
          (if n + 1 - k.val = d then
            topRow A ⬝ᵥ (charAdjugateCoeff M d *ᵥ leftCol A)
          else 0) = 0 :=
        Finset.sum_eq_zero fun d hd => by
          have := Finset.mem_range.mp hd
          exact ite_eq_right (by omega)
      rw [hlhs, neg_zero]
      symm
      refine Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
    · set d₀ := n + 1 - k.val with hd₀
      have hd₀_lt : d₀ < n := by omega
      rw [Finset.sum_eq_single d₀]
      · rw [ite_eq_left rfl]
        have hdot : topRow A ⬝ᵥ (charAdjugateCoeff M d₀ *ᵥ leftCol A) =
            ∑ e ∈ Finset.range (n - d₀),
              M.charpoly.coeff (d₀ + 1 + e) * (topRow A ⬝ᵥ (M ^ e *ᵥ leftCol A)) := by
          unfold charAdjugateCoeff
          simp only [dotProduct, mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.mul_sum]
          calc ∑ i : Fin n, ∑ l : Fin n, ∑ e ∈ Finset.range (n - d₀),
                  topRow A i * (M.charpoly.coeff (d₀ + 1 + e) * (M ^ e) i l * leftCol A l)
              = ∑ i : Fin n, ∑ e ∈ Finset.range (n - d₀), ∑ l : Fin n,
                  topRow A i * (M.charpoly.coeff (d₀ + 1 + e) * (M ^ e) i l * leftCol A l) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
            _ = ∑ e ∈ Finset.range (n - d₀), ∑ i : Fin n, ∑ l : Fin n,
                  topRow A i * (M.charpoly.coeff (d₀ + 1 + e) * (M ^ e) i l * leftCol A l) :=
                Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun e _ => ?_
                refine Finset.sum_congr rfl fun i _ => ?_
                refine Finset.sum_congr rfl fun l _ => ?_
                ring
        rw [hdot, ← Finset.sum_neg_distrib, ← Finset.sum_filter]
        refine Finset.sum_bij (fun e he => ⟨k.val - 2 - e, by
          have := Finset.mem_range.mp he; omega⟩) ?_ ?_ ?_ ?_
        · intro e he
          have := Finset.mem_range.mp he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro e₁ he₁ e₂ he₂ heq
          have h1' := Finset.mem_range.mp he₁
          have h2' := Finset.mem_range.mp he₂
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨k.val - j.val - 2, Finset.mem_range.mpr (by rw [hd₀]; omega),
            Fin.ext (by dsimp only; omega)⟩
        · intro e he
          have := Finset.mem_range.mp he
          simp only [charpolyVec]
          have hidx1 : d₀ + 1 + e = n - (k.val - 2 - e) := by rw [hd₀]; omega
          have hidx2 : k.val - (k.val - 2 - e) - 2 = e := by rw [hd₀] at this; omega
          rw [hidx1, hidx2]
          ring
      · intro b _ hb; exact ite_eq_right (Ne.symm hb)
      · intro hmem; exact absurd (Finset.mem_range.mpr hd₀_lt) hmem
  have hrhs : (Polynomial.X * M.charpoly).coeff (n + 1 - k.val) -
      A 0 0 * M.charpoly.coeff (n + 1 - k.val) -
      ∑ d ∈ Finset.range n,
        (if n + 1 - k.val = d then
          topRow A ⬝ᵥ (charAdjugateCoeff M d *ᵥ leftCol A) else 0) =
      (∑ j : Fin (n + 1), if k.val = j.val then charpolyVec M j else 0) +
      (∑ j : Fin (n + 1), if k.val = j.val + 1 then (-A 0 0) * charpolyVec M j else 0) +
      (∑ j : Fin (n + 1), if j.val + 2 ≤ k.val then
        -(topRow A ⬝ᵥ (M ^ (k.val - j.val - 2) *ᵥ leftCol A)) * charpolyVec M j else 0) := by
    rw [← h1, ← h2, ← h3]
    ring
  rw [hrhs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [mulVec, dotProduct, samuelsonMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hkj0 : k.val = j.val
  · have h1' : k.val ≠ j.val + 1 := by omega
    have h2' : ¬(j.val + 2 ≤ k.val) := by omega
    rw [ite_eq_left hkj0, ite_eq_left hkj0, ite_eq_right h1', ite_eq_right h2', one_mul, add_zero,
      add_zero]
  · by_cases hkj1 : k.val = j.val + 1
    · have h2' : ¬(j.val + 2 ≤ k.val) := by omega
      rw [ite_eq_right hkj0, ite_eq_right hkj0, ite_eq_left hkj1, ite_eq_left hkj1,
        ite_eq_right h2', zero_add, add_zero]
    · by_cases hkj2 : j.val + 2 ≤ k.val
      · simp only [hkj0, hkj1, hkj2, ↓reduceIte, zero_add, M]
      · simp only [hkj0, hkj1, hkj2, ↓reduceIte, zero_mul, add_zero]

/-- Trailing principal submatrix of `A` starting at index `s : Fin n`, with dimension
`(n - 1 - s.val) + 1 = n - s.val`. -/
@[expose] def trailingSubmatrix (A : Matrix (Fin n) (Fin n) R) (s : Fin n) :
    Matrix (Fin (n - 1 - s.val + 1)) (Fin (n - 1 - s.val + 1)) R :=
  Matrix.of fun i j => A ⟨s.val + i.val, by omega⟩ ⟨s.val + j.val, by omega⟩

/-- The `s`-th square-padded `(n + 1) × (n + 1)` Berkowitz Toeplitz factor of an `n × n` matrix. -/
@[expose] def berkowitzFactor (A : Matrix (Fin n) (Fin n) R) (s : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun k j =>
    if hk : k.val < n - s.val + 1 then
      if hj : j.val < n - s.val then
        samuelsonMatrix (trailingSubmatrix A s) ⟨k.val, by omega⟩ ⟨j.val, by omega⟩
      else 0
    else 0

/-- The iterated product of all `n` square-padded Berkowitz Toeplitz factors. -/
@[expose] def berkowitzProd (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  (List.ofFn (berkowitzFactor A)).prod

/-- The `k`-th characteristic polynomial coefficient computed by Berkowitz's algorithm
(index `0` is the leading coefficient, index `n` is the constant term). -/
@[expose] def berkowitzCoeff (A : Matrix (Fin n) (Fin n) R) : Fin (n + 1) → R :=
  fun k => berkowitzProd A k 0

/-- The determinant computed by Berkowitz's algorithm:
`(-1) ^ n * berkowitzCoeff A (Fin.last n)`. -/
@[expose] def berkowitzDet (A : Matrix (Fin n) (Fin n) R) : R :=
  (-1 : R) ^ n * berkowitzCoeff A (Fin.last n)

/-- The adjugate matrix computed from Berkowitz's characteristic polynomial coefficients and
matrix powers. -/
@[expose] def berkowitzAdjugate (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  (-1 : R) ^ (n - 1) • ∑ j : Fin n, berkowitzCoeff A j.castSucc • A ^ (n - 1 - j.val)

/-- Pad an `m × m` matrix by a zero last row and column to size `(m + 1) × (m + 1)`. -/
private def padZeroMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

private theorem padZeroMatrix_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    padZeroMatrix A * padZeroMatrix B = padZeroMatrix (A * B) := by
  ext i j
  simp only [Matrix.mul_apply, padZeroMatrix, Matrix.of_apply]
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · rw [dite_eq_left hi, dite_eq_left hj, Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hi, hj, k.isLt]
    · rw [dite_eq_left hi, dite_eq_right hj]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val < m <;> simp [hi, hj, hk]
  · rw [dite_eq_right hi]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hi]

private theorem list_prod_padZeroMatrix_col_zero {m : ℕ} (hm : 0 < m)
    (L : List (Matrix (Fin m) (Fin m) R)) (i : Fin (m + 1)) :
    (L.map padZeroMatrix).prod i 0 =
      if hi : i.val < m then L.prod ⟨i.val, hi⟩ ⟨0, hm⟩ else 0 := by
  cases L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases hi : i.val < m
    · rw [dite_eq_left hi]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have hne : (⟨i.val, hi⟩ : Fin m) ≠ ⟨0, hm⟩ := fun h =>
          hi0 (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hi0, hne]
    · rw [dite_eq_right hi, ite_eq_right]
      intro h0; subst h0; simp only [Fin.val_zero] at hi; omega
  | cons A As =>
    have hmap : ∀ (X : Matrix (Fin m) (Fin m) R) (Xs : List (Matrix (Fin m) (Fin m) R)),
        ((X :: Xs).map padZeroMatrix).prod = padZeroMatrix (X :: Xs).prod := by
      intro X Xs
      induction Xs generalizing X with
      | nil => simp
      | cons Y Ys ih =>
        rw [List.map_cons, List.prod_cons, List.prod_cons, ih Y, padZeroMatrix_mul]
    rw [hmap A As]
    simp only [padZeroMatrix, Matrix.of_apply, Fin.val_zero]
    by_cases hi : i.val < m
    · simp only [hi, hm, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]

private theorem samuelsonMatrix_cast {a b : ℕ} (h : a = b)
    (X : Matrix (Fin (a + 1)) (Fin (a + 1)) R) (Y : Matrix (Fin (b + 1)) (Fin (b + 1)) R)
    (hXY : ∀ i j : Fin (a + 1), X i j = Y (Fin.cast (by omega) i) (Fin.cast (by omega) j))
    (k : Fin (a + 2)) (j : Fin (a + 1)) :
    samuelsonMatrix X k j =
      samuelsonMatrix Y (Fin.cast (by omega) k) (Fin.cast (by omega) j) := by
  subst h
  have hEq : X = Y := by
    ext i j
    simpa only [Fin.cast_refl, id_eq] using hXY i j
  subst hEq
  rfl

private theorem berkowitzFactor_zero (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin (n + 2)) (j : Fin (n + 2)) :
    berkowitzFactor A 0 k j =
      if hj : j.val < n + 1 then samuelsonMatrix A k ⟨j.val, hj⟩ else 0 := by
  simp only [berkowitzFactor, Matrix.of_apply, Fin.val_zero, Nat.sub_zero, k.isLt, ↓reduceDIte]
  by_cases hj : j.val < n + 1
  · simp only [hj, ↓reduceDIte]
    exact samuelsonMatrix_cast (a := n + 1 - 1 - 0) (b := n) (by omega)
      (trailingSubmatrix A 0) A (fun i l => by
        simp only [trailingSubmatrix, Fin.val_zero, zero_add]
        rfl) ⟨k.val, by omega⟩ ⟨j.val, by omega⟩
  · simp only [hj, ↓reduceDIte]

private theorem berkowitzFactor_succ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (s : Fin n) :
    berkowitzFactor A s.succ = padZeroMatrix (berkowitzFactor (tailSubmatrix A) s) := by
  ext k j
  simp only [berkowitzFactor, padZeroMatrix, Matrix.of_apply, Fin.val_succ]
  by_cases hk : k.val < n + 1
  · rw [dite_eq_left hk]
    by_cases hj : j.val < n + 1
    · rw [dite_eq_left hj]
      have hsub1 : n + 1 - (s.val + 1) + 1 = n - s.val + 1 := by omega
      have hsub2 : n + 1 - (s.val + 1) = n - s.val := by omega
      by_cases hk' : k.val < n - s.val + 1
      · rw [dite_eq_left (by omega), dite_eq_left hk']
        by_cases hj' : j.val < n - s.val
        · rw [dite_eq_left (by omega), dite_eq_left hj']
          exact samuelsonMatrix_cast (a := n + 1 - 1 - (s.val + 1)) (b := n - 1 - s.val)
            (by omega) (trailingSubmatrix A s.succ) (trailingSubmatrix (tailSubmatrix A) s)
            (fun i l => by
              simp only [trailingSubmatrix, tailSubmatrix, Matrix.of_apply, Matrix.submatrix_apply,
                Fin.val_succ, Fin.val_cast]
              congr 1 <;> exact Fin.ext (by simp only [Fin.val_succ]; omega))
            ⟨k.val, by omega⟩ ⟨j.val, by omega⟩
        · rw [dite_eq_right (by omega), dite_eq_right hj']
      · rw [dite_eq_right (by omega), dite_eq_right hk']
    · rw [dite_eq_right hj]
      by_cases hk' : k.val < n + 1 - (s.val + 1) + 1
      · rw [dite_eq_left hk', dite_eq_right (by omega)]
      · rw [dite_eq_right hk']
  · rw [dite_eq_right hk, dite_eq_right (by omega)]

/-- **Berkowitz's theorem over any commutative ring:**
the first column of the iterated product `berkowitzProd A` equals the descending characteristic
polynomial coefficient vector `charpolyVec A`. -/
theorem berkowitzCoeff_eq_charpolyVec (A : Matrix (Fin n) (Fin n) R) :
    berkowitzCoeff A = charpolyVec A := by
  induction n with
  | zero =>
    ext k
    fin_cases k
    simp [berkowitzCoeff, berkowitzProd]
  | succ m ih =>
    ext k
    unfold berkowitzCoeff berkowitzProd
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    have hmap : List.ofFn (fun s : Fin m => berkowitzFactor A s.succ) =
        (List.ofFn (berkowitzFactor (tailSubmatrix A))).map padZeroMatrix := by
      rw [List.map_ofFn]
      congr 1
      funext s
      exact berkowitzFactor_succ A s
    rw [hmap]
    have hsum : ∑ j : Fin (m + 2), berkowitzFactor A 0 k j *
        ((List.ofFn (berkowitzFactor (tailSubmatrix A))).map padZeroMatrix).prod j 0 =
        ∑ j : Fin (m + 1), samuelsonMatrix A k j *
          berkowitzCoeff (tailSubmatrix A) j := by
      rw [Fin.sum_univ_castSucc]
      have hlast : berkowitzFactor A 0 k (Fin.last (m + 1)) = 0 := by
        rw [berkowitzFactor_zero, dite_eq_right (by simp)]
      rw [hlast, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [berkowitzFactor_zero, Fin.val_castSucc, dite_eq_left j.isLt,
        list_prod_padZeroMatrix_col_zero (Nat.succ_pos m), Fin.val_castSucc, dite_eq_left j.isLt]
      rfl
    rw [hsum, ih (tailSubmatrix A)]
    exact congrFun (samuelson_mulVec_charpolyVec A) k

/-- Berkowitz's determinant formula computes `A.det` over every commutative ring. -/
theorem berkowitzDet_eq_det (A : Matrix (Fin n) (Fin n) R) : berkowitzDet A = A.det := by
  rw [berkowitzDet, berkowitzCoeff_eq_charpolyVec, det_eq_sign_charpolyVec_last]

/-- Berkowitz's determinant is multiplicative:
`berkowitzDet (A * B) = berkowitzDet A * berkowitzDet B`. -/
theorem berkowitzDet_mul (A B : Matrix (Fin n) (Fin n) R) :
    berkowitzDet (A * B) = berkowitzDet A * berkowitzDet B := by
  simp only [berkowitzDet_eq_det, Matrix.det_mul]

/-- **Cayley-Hamilton in Berkowitz coefficient form:**
`∑ k : Fin (n + 1), berkowitzCoeff A k • A ^ (n - k.val) = 0`. -/
theorem berkowitz_cayley_hamilton (A : Matrix (Fin n) (Fin n) R) :
    ∑ k : Fin (n + 1), berkowitzCoeff A k • A ^ (n - k.val) = 0 := by
  rw [berkowitzCoeff_eq_charpolyVec]
  have hsum := cayley_hamilton_sum A
  rw [← hsum]
  refine Finset.sum_bij (fun k _ => n - k.val) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (by omega)
  · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
  · intro d hd
    have hlt := Finset.mem_range.mp hd
    exact ⟨⟨n - d, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro k _; rfl

/-- Berkowitz's adjugate formula computes `A.adjugate` over every commutative ring. -/
theorem berkowitzAdjugate_eq_adjugate (A : Matrix (Fin n) (Fin n) R) :
    berkowitzAdjugate A = A.adjugate := by
  rw [adjugate_eq_charAdjugateCoeff_zero, berkowitzAdjugate, berkowitzCoeff_eq_charpolyVec]
  congr 1
  unfold charAdjugateCoeff
  rw [Nat.sub_zero]
  refine Finset.sum_bij (fun j _ => n - 1 - j.val) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.mpr (by omega)
  · intro j₁ _ j₂ _ h; exact Fin.ext (by omega)
  · intro d hd
    have hlt := Finset.mem_range.mp hd
    exact ⟨⟨n - 1 - d, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  · intro j _
    simp only [charpolyVec, Fin.val_castSucc]
    rw [show n - j.val = 0 + 1 + (n - 1 - j.val) by omega]

/-- Right adjugate-determinant identity via Berkowitz definitions:
`A * berkowitzAdjugate A = berkowitzDet A • 1`. -/
theorem mul_berkowitzAdjugate (A : Matrix (Fin n) (Fin n) R) :
    A * berkowitzAdjugate A = berkowitzDet A • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [berkowitzAdjugate_eq_adjugate, berkowitzDet_eq_det, Matrix.mul_adjugate]

/-- Left adjugate-determinant identity via Berkowitz definitions:
`berkowitzAdjugate A * A = berkowitzDet A • 1`. -/
theorem berkowitzAdjugate_mul (A : Matrix (Fin n) (Fin n) R) :
    berkowitzAdjugate A * A = berkowitzDet A • (1 : Matrix (Fin n) (Fin n) R) := by
  rw [berkowitzAdjugate_eq_adjugate, berkowitzDet_eq_det, Matrix.adjugate_mul]

/-- Characteristic polynomial coefficients of `A * B` and `B * A` coincide. -/
theorem berkowitzCoeff_mul_comm (A B : Matrix (Fin n) (Fin n) R) :
    berkowitzCoeff (A * B) = berkowitzCoeff (B * A) := by
  funext k
  simp only [berkowitzCoeff_eq_charpolyVec, charpolyVec, Matrix.charpoly_mul_comm]

/-- Left-invertible square matrices over a commutative ring are right-invertible, with inverse
explicitly given by `berkowitzDet B • berkowitzAdjugate A`. -/
theorem mul_eq_one_of_left_inv_berkowitz {A B : Matrix (Fin n) (Fin n) R} (hBA : B * A = 1) :
    B = berkowitzDet B • berkowitzAdjugate A ∧ A * B = 1 := by
  have hdet : berkowitzDet B * berkowitzDet A = 1 := by
    rw [← berkowitzDet_mul, hBA, berkowitzDet_eq_det, Matrix.det_one]
  have hB : B = berkowitzDet B • berkowitzAdjugate A := by
    calc B = B * (1 : Matrix (Fin n) (Fin n) R) := (Matrix.mul_one B).symm
      _ = B * ((berkowitzDet B * berkowitzDet A) • (1 : Matrix (Fin n) (Fin n) R)) := by
          rw [hdet, one_smul]
      _ = berkowitzDet B • (B * (berkowitzDet A • (1 : Matrix (Fin n) (Fin n) R))) := by
          rw [mul_smul, Matrix.mul_smul]
      _ = berkowitzDet B • (B * (A * berkowitzAdjugate A)) := by
          rw [mul_berkowitzAdjugate]
      _ = berkowitzDet B • ((B * A) * berkowitzAdjugate A) := by
          rw [Matrix.mul_assoc]
      _ = berkowitzDet B • berkowitzAdjugate A := by
          rw [hBA, Matrix.one_mul]
  refine ⟨hB, ?_⟩
  rw [hB, Matrix.mul_smul, mul_berkowitzAdjugate, smul_smul, hdet, one_smul]

end SamuelsonBerkowitz

/-! ### Low-depth arithmetic circuits for iterated matrix multiplication and Berkowitz -/

section ArithmeticCircuits

universe u

variable (K : Type u)

/-- A single constant gate over `arithSignature K`. -/
def arithConstCircuit (n : ℕ) (a : K) : Circuit (arithSignature K) n 1 :=
  Circuit.oneGate (σ := arithSignature K) (.const a) Fin.elim0

/-- Balanced binary-tree addition circuit summing `m` inputs. -/
def arithSumCircuit [Zero K] (m : ℕ) : Circuit (arithSignature K) m 1 :=
  Circuit.balanced
    (Circuit.oneGate (σ := arithSignature K) .add id)
    (arithConstCircuit K m 0)
    (List.ofFn fun i : Fin m => Circuit.wiring (arithSignature K) (fun _ => i))

/-- Low-depth dot-product circuit on two blocks of `m` inputs. -/
def arithDotCircuit [Zero K] (m : ℕ) : Circuit (arithSignature K) (m + m) 1 :=
  (arithSumCircuit K m).comp
    (Circuit.pi fun i : Fin m =>
      Circuit.oneGate (σ := arithSignature K) .mul ![Fin.castAdd m i, Fin.natAdd m i])

/-- Low-depth `n × n` matrix multiplication circuit over `arithSignature K`. -/
def arithMatMulCircuit [Zero K] (n : ℕ) :
    Circuit (arithSignature K) (n * n + n * n) (n * n) :=
  Circuit.pi fun p : Fin (n * n) =>
    let ij := finProdFinEquiv.symm p
    (arithDotCircuit K n).comp
      (Circuit.wiring (arithSignature K)
        (Fin.append
          (fun k : Fin n => Fin.castAdd (n * n) (finProdFinEquiv (ij.1, k)))
          (fun k : Fin n => Fin.natAdd (n * n) (finProdFinEquiv (k, ij.2)))))

/-- Constant `n × n` identity matrix circuit on `m` inputs. -/
def arithIdMatrixCircuit [Zero K] [One K] (m n : ℕ) :
    Circuit (arithSignature K) m (n * n) :=
  Circuit.pi fun p : Fin (n * n) =>
    let ij := finProdFinEquiv.symm p
    arithConstCircuit K m (if ij.1 = ij.2 then 1 else 0)

/-- **Balanced-tree iterated matrix multiplication circuit:** multiplies `k` matrices of size
`n × n` along a balanced binary tree in depth `O(log n * log k)` and size `O(k * n ^ 3)`. -/
def arithIterMatMulCircuit [Zero K] [One K] (n k : ℕ) :
    Circuit (arithSignature K) (k * (n * n)) (n * n) :=
  Circuit.balanced
    (arithMatMulCircuit K n)
    (arithIdMatrixCircuit K (k * (n * n)) n)
    (List.ofFn fun t : Fin k =>
      Circuit.wiring (arithSignature K) fun p => finProdFinEquiv (t, p))

/-- **Balanced-tree matrix powering circuit:** computes `A ^ e` for an `n × n` matrix `A` in
depth `O(log n * log e)` and size `O(e * n ^ 3)`. -/
def arithMatPowCircuit [Zero K] [One K] (n e : ℕ) :
    Circuit (arithSignature K) (n * n) (n * n) :=
  (arithIterMatMulCircuit K n e).comp
    (Circuit.wiring (arithSignature K) fun p => (finProdFinEquiv.symm p).2)

/-- Scalar multiplication by a constant `c : K` applied to a single input wire. -/
def arithScaleCircuit (c : K) : Circuit (arithSignature K) 1 1 :=
  (Circuit.oneGate (σ := arithSignature K) .mul id).comp
    ((arithConstCircuit K 1 c).append (Circuit.id (arithSignature K) 1))

/-- Low-depth matrix-vector product circuit: takes an `m × m` matrix and an `m`-vector. -/
def arithMatVecCircuit [Zero K] (m : ℕ) :
    Circuit (arithSignature K) (m * m + m) m :=
  Circuit.pi fun i : Fin m =>
    (arithDotCircuit K m).comp
      (Circuit.wiring (arithSignature K)
        (Fin.append
          (fun j : Fin m => Fin.castAdd m (finProdFinEquiv (i, j)))
          (fun j : Fin m => Fin.natAdd (m * m) j)))

/-- Low-depth circuit computing `-(r ⬝ᵥ (M ^ e *ᵥ c))` from `(r, M, c)` of dimension `m`. -/
def arithNegBilinPowCircuit [Zero K] [One K] [Neg K] (m e : ℕ) :
    Circuit (arithSignature K) (m + m * m + m) 1 :=
  let wireR : Circuit (arithSignature K) (m + m * m + m) m :=
    Circuit.wiring (arithSignature K) fun i => Fin.castAdd m (Fin.castAdd (m * m) i)
  let wireC : Circuit (arithSignature K) (m + m * m + m) m :=
    Circuit.wiring (arithSignature K) fun i => Fin.natAdd (m + m * m) i
  let powM : Circuit (arithSignature K) (m + m * m + m) (m * m) :=
    (arithMatPowCircuit K m e).comp
      (Circuit.wiring (arithSignature K) fun p => Fin.castAdd m (Fin.natAdd m p))
  let vecMc : Circuit (arithSignature K) (m + m * m + m) m :=
    (arithMatVecCircuit K m).comp (powM.append wireC)
  (arithScaleCircuit K (-1)).comp ((arithDotCircuit K m).comp (wireR.append vecMc))

/-- Wiring extracting `(topRow, tailSubmatrix, leftCol)` of `trailingSubmatrix A s` from an
encoded `n × n` matrix `A`. -/
private def trailingSliceWiring (n : ℕ) (s : Fin n) :
    Fin ((n - 1 - s.val) + (n - 1 - s.val) * (n - 1 - s.val) + (n - 1 - s.val)) → Fin (n * n) :=
  let m := n - 1 - s.val
  Fin.append
    (Fin.append
      (fun j : Fin m => finProdFinEquiv (s, ⟨s.val + j.val + 1, by omega⟩))
      (fun p : Fin (m * m) =>
        let ij := finProdFinEquiv.symm p
        finProdFinEquiv (⟨s.val + ij.1.val + 1, by omega⟩, ⟨s.val + ij.2.val + 1, by omega⟩)))
    (fun i : Fin m => finProdFinEquiv (⟨s.val + i.val + 1, by omega⟩, s))

/-- Parallel circuit computing all subdiagonal entries `-(r_s ⬝ᵥ (M_s ^ e *ᵥ c_s))` for
`(s, e) : Fin n × Fin n` from an encoded `n × n` matrix `A`. -/
def arithBerkowitzDiagsCircuit [Zero K] [One K] [Neg K] (n : ℕ) :
    Circuit (arithSignature K) (n * n) (n * n) :=
  Circuit.pi fun p : Fin (n * n) =>
    let se := finProdFinEquiv.symm p
    (arithNegBilinPowCircuit K (n - 1 - se.1.val) se.2.val).comp
      (Circuit.wiring (arithSignature K) (trailingSliceWiring n se.1))

/-- Circuit producing all `n` square-padded `(n + 1) × (n + 1)` Berkowitz factor matrices from
an encoded `n × n` matrix `A`. -/
def arithBerkowitzFactorsCircuit [Zero K] [One K] [Neg K] (n : ℕ) :
    Circuit (arithSignature K) (n * n) (n * ((n + 1) * (n + 1))) :=
  let inputsAndDiags : Circuit (arithSignature K) (n * n) (n * n + n * n) :=
    (Circuit.id (arithSignature K) (n * n)).append (arithBerkowitzDiagsCircuit K n)
  let assemble : Circuit (arithSignature K) (n * n + n * n) (n * ((n + 1) * (n + 1))) :=
    Circuit.pi fun idx : Fin (n * ((n + 1) * (n + 1))) =>
      let sp := finProdFinEquiv.symm idx
      let s : Fin n := sp.1
      let kj := finProdFinEquiv.symm sp.2
      let k : Fin (n + 1) := kj.1
      let j : Fin (n + 1) := kj.2
      if k.val < n - s.val + 1 ∧ j.val < n - s.val then
        if k.val = j.val then
          arithConstCircuit K (n * n + n * n) 1
        else if k.val = j.val + 1 then
          (arithScaleCircuit K (-1)).comp
            (Circuit.wiring (arithSignature K) fun _ =>
              Fin.castAdd (n * n) (finProdFinEquiv (s, s)))
        else if h : j.val + 2 ≤ k.val then
          Circuit.wiring (arithSignature K) fun _ =>
            Fin.natAdd (n * n) (finProdFinEquiv (s, ⟨k.val - j.val - 2, by omega⟩))
        else
          arithConstCircuit K (n * n + n * n) 0
      else
        arithConstCircuit K (n * n + n * n) 0
  assemble.comp inputsAndDiags

/-- **Low-depth arithmetic Berkowitz circuit for the characteristic polynomial:**
takes an `n × n` matrix in row-major order and outputs all `n + 1` descending characteristic
polynomial coefficients `charpolyVec A` in polynomial size and `O((log n) ^ 2)` depth. -/
def arithCharpolyCircuit [Zero K] [One K] [Neg K] (n : ℕ) :
    Circuit (arithSignature K) (n * n) (n + 1) :=
  let selectCol0 : Circuit (arithSignature K) ((n + 1) * (n + 1)) (n + 1) :=
    Circuit.wiring (arithSignature K) fun k : Fin (n + 1) => finProdFinEquiv (k, (0 : Fin (n + 1)))
  selectCol0.comp ((arithIterMatMulCircuit K (n + 1) n).comp (arithBerkowitzFactorsCircuit K n))

/-- **Low-depth arithmetic Berkowitz circuit for the determinant:**
computes `A.det` in polynomial size and `O((log n) ^ 2)` depth. -/
def arithDetCircuit [Zero K] [One K] [Neg K] [Pow K ℕ] (n : ℕ) :
    Circuit (arithSignature K) (n * n) 1 :=
  (arithScaleCircuit K ((-1 : K) ^ n)).comp
    ((Circuit.wiring (arithSignature K) (fun _ : Fin 1 => Fin.last n)).comp
      (arithCharpolyCircuit K n))

/-- Concatenate `k` circuits with `m` outputs each into a single circuit with `k * m` outputs,
without duplicating any circuit across its own outputs. -/
private def circuitBlockPi {σ : Signature} {n m : ℕ} :
    {k : ℕ} → (Fin k → Circuit σ n m) → Circuit σ n (k * m)
  | 0, _ => Circuit.wiring σ fun p => (Fin.cast (Nat.zero_mul m) p).elim0
  | k + 1, cs =>
    let reindex : Circuit σ (k * m + m) ((k + 1) * m) :=
      Circuit.wiring σ fun p =>
        let idx := finProdFinEquiv.symm p
        if h : idx.1.val < k then
          Fin.castAdd m (finProdFinEquiv (⟨idx.1.val, h⟩, idx.2))
        else
          Fin.natAdd (k * m) idx.2
    reindex.comp ((circuitBlockPi fun i => cs i.castSucc).append (cs (Fin.last k)))

private theorem eval_circuitBlockPi {σ : Signature} {U : Type*} {I : Interpretation σ U}
    {n m : ℕ} : {k : ℕ} → (cs : Fin k → Circuit σ n m) → (x : Fin n → U) →
    (j : Fin k) → (p : Fin m) →
    (circuitBlockPi cs).eval I x (finProdFinEquiv (j, p)) = (cs j).eval I x p
  | 0, _, _, j, _ => j.elim0
  | k + 1, cs, x, j, p => by
    simp only [circuitBlockPi, Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
      Equiv.symm_apply_apply, Circuit.eval_append]
    by_cases h : j.val < k
    · rw [dite_eq_left h, Fin.append_left]
      have hj : (⟨j.val, h⟩ : Fin k).castSucc = j := Fin.ext rfl
      simpa only [hj] using eval_circuitBlockPi (fun i => cs i.castSucc) x ⟨j.val, h⟩ p
    · rw [dite_eq_right h, Fin.append_right]
      have hj : j = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hj]

private theorem size_circuitBlockPi {σ : Signature} {n m : ℕ} :
    {k : ℕ} → (cs : Fin k → Circuit σ n m) →
    (circuitBlockPi cs).size = ∑ j : Fin k, (cs j).size
  | 0, _ => by simp [circuitBlockPi]
  | k + 1, cs => by
    simp only [circuitBlockPi, Circuit.size_comp, Circuit.size_wiring, add_zero,
      Circuit.size_append, size_circuitBlockPi, Fin.sum_univ_castSucc]

private theorem depth_circuitBlockPi_le {σ : Signature} {n m D : ℕ} :
    {k : ℕ} → (cs : Fin k → Circuit σ n m) → (∀ j, (cs j).depth ≤ D) →
    (circuitBlockPi cs).depth ≤ D
  | 0, _, _ => by simp [circuitBlockPi]
  | k + 1, cs, h => by
    unfold circuitBlockPi
    have h1 := Circuit.depth_comp_le
      (Circuit.wiring σ fun p : Fin ((k + 1) * m) =>
        let idx := finProdFinEquiv.symm p
        if hk : idx.1.val < k then
          Fin.castAdd m (finProdFinEquiv (⟨idx.1.val, hk⟩, idx.2))
        else
          Fin.natAdd (k * m) idx.2)
      ((circuitBlockPi fun i => cs i.castSucc).append (cs (Fin.last k)))
    simp only [Circuit.depth_wiring, zero_add] at h1
    have h2 := Circuit.depth_append_le
      (circuitBlockPi fun i => cs i.castSucc) (cs (Fin.last k))
    have ih := depth_circuitBlockPi_le (fun i => cs i.castSucc) (fun i => h i.castSucc)
    have hlast := h (Fin.last k)
    exact h1.trans (h2.trans (max_le ih hlast))

/-- **Low-depth arithmetic circuit for the adjugate matrix:**
computes all `n * n` entries of `A.adjugate` from `arithCharpolyCircuit K n` and balanced-tree
matrix powers `A ^ (n - 1 - j)` in polynomial size and `O((log n) ^ 2)` depth. -/
def arithAdjugateCircuit [Zero K] [One K] [Neg K] [Pow K ℕ] (n : ℕ) :
    Circuit (arithSignature K) (n * n) (n * n) :=
  let allPows : Circuit (arithSignature K) (n * n) (n * (n * n)) :=
    circuitBlockPi fun j : Fin n => arithMatPowCircuit K n (n - 1 - j.val)
  let coeffsAndPows : Circuit (arithSignature K) (n * n) ((n + 1) + n * (n * n)) :=
    (arithCharpolyCircuit K n).append allPows
  let combine : Circuit (arithSignature K) ((n + 1) + n * (n * n)) (n * n) :=
    Circuit.pi fun p : Fin (n * n) =>
      (arithScaleCircuit K ((-1 : K) ^ (n - 1))).comp
        ((arithDotCircuit K n).comp
          (Circuit.wiring (arithSignature K)
            (Fin.append
              (fun j : Fin n => Fin.castAdd (n * (n * n)) j.castSucc)
              (fun j : Fin n => Fin.natAdd (n + 1) (finProdFinEquiv (j, p))))))
  combine.comp coeffsAndPows

/-! #### Semantics of the arithmetic circuits -/

section Eval

variable {K} {R : Type*}

@[simp] theorem eval_arithConstCircuit [Add R] [Mul R] (f : K → R) (n : ℕ) (a : K)
    (x : Fin n → R) (j : Fin 1) :
    (arithConstCircuit K n a).eval (arithInterpretationWith K f) x j = f a := by
  unfold arithConstCircuit
  rfl

@[simp] theorem eval_arithScaleCircuit [Add R] [Mul R] (f : K → R) (c : K)
    (x : Fin 1 → R) (j : Fin 1) :
    (arithScaleCircuit K c).eval (arithInterpretationWith K f) x j = f c * x 0 := by
  simp [arithScaleCircuit, arithConstCircuit, Circuit.id, circuit_simps, arithInterpretationWith,
    Fin.append, Fin.addCases]

/-- `arithSumCircuit K m` computes the finite sum `∑ i : Fin m, x i`. -/
theorem eval_arithSumCircuit [Zero K] [AddCommMonoid R] [Mul R] (f : K → R) (hf0 : f 0 = 0)
    (m : ℕ) (x : Fin m → R) :
    (arithSumCircuit K m).eval (arithInterpretationWith K f) x 0 = ∑ i : Fin m, x i := by
  unfold arithSumCircuit
  rw [Circuit.eval_balanced]
  let g : (Fin 1 → R) → R := fun v => v 0
  let l := List.ofFn fun i : Fin m => Circuit.wiring (arithSignature K) (fun _ : Fin 1 => i)
  have hhom : g (l.balancedFold
      (fun u v => (Circuit.oneGate (σ := arithSignature K) .add id).eval
        (arithInterpretationWith K f) (Fin.append u v))
      ((arithConstCircuit K m 0).eval (arithInterpretationWith K f) x)
      (fun C => C.eval (arithInterpretationWith K f) x)) =
      l.balancedFold (· + ·) 0 (fun C => C.eval (arithInterpretationWith K f) x 0) := by
    have h := List.balancedFold_hom g
      (op := fun u v => (Circuit.oneGate (σ := arithSignature K) .add id).eval
        (arithInterpretationWith K f) (Fin.append u v))
      (e := (arithConstCircuit K m 0).eval (arithInterpretationWith K f) x)
      (f := fun C => C.eval (arithInterpretationWith K f) x)
      (op' := (· + ·))
      (fun u v => by
        simp [g, circuit_simps, arithInterpretationWith, Fin.append, Fin.addCases]) l
    simpa only [g, eval_arithConstCircuit, hf0, Function.comp_def] using h
  change g _ = _
  rw [hhom, List.balancedFold_eq_foldr]
  simp only [l, List.map_ofFn, Function.comp_def, Circuit.eval_wiring]
  rw [← List.sum_eq_foldr, List.sum_ofFn]

/-- `arithDotCircuit K m` computes the dot product `dotProduct u v`. -/
theorem eval_arithDotCircuit [Zero K] [CommSemiring R] (f : K → R) (hf0 : f 0 = 0)
    (m : ℕ) (u v : Fin m → R) :
    (arithDotCircuit K m).eval (arithInterpretationWith K f) (Fin.append u v) 0 =
      dotProduct u v := by
  unfold arithDotCircuit
  rw [Circuit.eval_comp, eval_arithSumCircuit f hf0]
  simp only [Circuit.eval_pi, Circuit.eval_oneGate, arithInterpretationWith,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_left, Fin.append_right, dotProduct]

/-- `arithMatMulCircuit K n` computes the matrix product `A * B`. -/
theorem eval_arithMatMulCircuit [Zero K] [CommSemiring R] (f : K → R) (hf0 : f 0 = 0)
    (n : ℕ) (A B : Matrix (Fin n) (Fin n) R) :
    decodeMatrix ((arithMatMulCircuit K n).eval (arithInterpretationWith K f)
      (Fin.append (encodeMatrix A) (encodeMatrix B))) = A * B := by
  ext i j
  simp only [decodeMatrix_apply, arithMatMulCircuit, Circuit.eval_pi, Equiv.symm_apply_apply,
    Circuit.eval_comp, Circuit.eval_wiring]
  have hw : (Fin.append (encodeMatrix A) (encodeMatrix B) ∘
      Fin.append (fun l : Fin n => Fin.castAdd (n * n) (finProdFinEquiv (i, l)))
        (fun l : Fin n => Fin.natAdd (n * n) (finProdFinEquiv (l, j)))) =
      Fin.append (fun l : Fin n => A i l) (fun l : Fin n => B l j) := by
    funext k
    simp only [Function.comp_apply]
    induction k using Fin.addCases with
    | left l => simp only [Fin.append_left, encodeMatrix_apply]
    | right l => simp only [Fin.append_right, encodeMatrix_apply]
  rw [hw, eval_arithDotCircuit f hf0]
  rfl

/-- `arithIdMatrixCircuit K m n` evaluates to the `n × n` identity matrix. -/
theorem eval_arithIdMatrixCircuit [Zero K] [One K] [Semiring R] (f : K → R)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (m n : ℕ) (x : Fin m → R) :
    decodeMatrix ((arithIdMatrixCircuit K m n).eval (arithInterpretationWith K f) x) = 1 := by
  ext i j
  simp only [decodeMatrix_apply, arithIdMatrixCircuit, Circuit.eval_pi, Equiv.symm_apply_apply,
    eval_arithConstCircuit, Matrix.one_apply]
  split_ifs <;> simp [hf0, hf1]

/-- **Correctness of balanced-tree iterated matrix multiplication:**
`arithIterMatMulCircuit K n k` computes `(List.ofFn M).prod` over any commutative semiring `R`. -/
theorem eval_arithIterMatMulCircuit [Zero K] [One K] [CommSemiring R] (f : K → R)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (n k : ℕ) (M : Fin k → Matrix (Fin n) (Fin n) R) :
    decodeMatrix ((arithIterMatMulCircuit K n k).eval (arithInterpretationWith K f)
      (encodeMatrixTuple M)) = (List.ofFn M).prod := by
  unfold arithIterMatMulCircuit
  rw [Circuit.eval_balanced]
  let l := List.ofFn fun t : Fin k =>
    Circuit.wiring (arithSignature K) fun p : Fin (n * n) => finProdFinEquiv (t, p)
  have hhom : decodeMatrix (l.balancedFold
      (fun u v => (arithMatMulCircuit K n).eval (arithInterpretationWith K f) (Fin.append u v))
      ((arithIdMatrixCircuit K (k * (n * n)) n).eval (arithInterpretationWith K f)
        (encodeMatrixTuple M))
      (fun C => C.eval (arithInterpretationWith K f) (encodeMatrixTuple M))) =
      l.balancedFold (· * ·)
        (decodeMatrix ((arithIdMatrixCircuit K (k * (n * n)) n).eval
          (arithInterpretationWith K f) (encodeMatrixTuple M)))
        (decodeMatrix ∘ fun C => C.eval (arithInterpretationWith K f) (encodeMatrixTuple M)) :=
    List.balancedFold_hom decodeMatrix
      (fun u v => by
        have h := eval_arithMatMulCircuit f hf0 n (decodeMatrix u) (decodeMatrix v)
        simpa only [encodeMatrix_decodeMatrix] using h) l
  rw [hhom, eval_arithIdMatrixCircuit f hf0 hf1, List.balancedFold_eq_foldr]
  simp only [l, List.map_ofFn]
  have hfun : (decodeMatrix (R := R) (n := n) ∘ fun C : Circuit (arithSignature K) (k * (n * n))
      (n * n) => C.eval (arithInterpretationWith K f) (encodeMatrixTuple M)) ∘
      (fun t : Fin k => Circuit.wiring (arithSignature K) fun p => finProdFinEquiv (t, p)) = M := by
    funext t
    ext i j
    simp [Function.comp_def, Circuit.eval_wiring]
  rw [hfun, List.prod_eq_foldr]

/-- **Correctness of balanced-tree matrix powering:**
`arithMatPowCircuit K n e` computes `A ^ e` over any commutative semiring `R`. -/
theorem eval_arithMatPowCircuit [Zero K] [One K] [CommSemiring R] (f : K → R)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (n e : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    decodeMatrix ((arithMatPowCircuit K n e).eval (arithInterpretationWith K f)
      (encodeMatrix A)) = A ^ e := by
  unfold arithMatPowCircuit
  rw [Circuit.eval_comp]
  have hw : (Circuit.wiring (arithSignature K) (fun p : Fin (e * (n * n)) =>
      (finProdFinEquiv.symm p).2)).eval (arithInterpretationWith K f) (encodeMatrix A) =
      encodeMatrixTuple (fun _ : Fin e => A) := by
    funext p
    simp [Circuit.eval_wiring, encodeMatrixTuple]
  rw [hw, eval_arithIterMatMulCircuit f hf0 hf1, List.ofFn_const, List.prod_replicate]

/-- `arithMatVecCircuit K m` computes `M *ᵥ v`. -/
theorem eval_arithMatVecCircuit [Zero K] [CommSemiring R] (f : K → R) (hf0 : f 0 = 0)
    (m : ℕ) (M : Matrix (Fin m) (Fin m) R) (v : Fin m → R) :
    (arithMatVecCircuit K m).eval (arithInterpretationWith K f)
      (Fin.append (encodeMatrix M) v) = M *ᵥ v := by
  funext i
  simp only [arithMatVecCircuit, Circuit.eval_pi, Circuit.eval_comp, Circuit.eval_wiring]
  have hw : (Fin.append (encodeMatrix M) v ∘
      Fin.append (fun j : Fin m => Fin.castAdd m (finProdFinEquiv (i, j)))
        (fun j : Fin m => Fin.natAdd (m * m) j)) =
      Fin.append (fun j : Fin m => M i j) v := by
    funext k
    simp only [Function.comp_apply]
    induction k using Fin.addCases with
    | left j => simp only [Fin.append_left, encodeMatrix_apply]
    | right j => simp only [Fin.append_right]
  rw [hw, eval_arithDotCircuit f hf0]
  rfl

/-- `arithNegBilinPowCircuit K m e` computes `-(r ⬝ᵥ (M ^ e *ᵥ c))`. -/
theorem eval_arithNegBilinPowCircuit [Ring K] [CommRing R] (f : K →+* R)
    (m e : ℕ) (r : Fin m → R) (M : Matrix (Fin m) (Fin m) R) (c : Fin m → R) :
    (arithNegBilinPowCircuit K m e).eval (arithInterpretationWith K f)
      (Fin.append (Fin.append r (encodeMatrix M)) c) 0 = -(r ⬝ᵥ (M ^ e *ᵥ c)) := by
  unfold arithNegBilinPowCircuit
  simp only [Circuit.eval_comp, eval_arithScaleCircuit, map_neg, map_one, neg_one_mul,
    Circuit.eval_append, Circuit.eval_wiring]
  have hwR : (Fin.append (Fin.append r (encodeMatrix M)) c ∘
      fun i : Fin m => Fin.castAdd m (Fin.castAdd (m * m) i)) = r := by
    funext i; simp [Function.comp_apply]
  have hwC : (Fin.append (Fin.append r (encodeMatrix M)) c ∘
      fun i : Fin m => Fin.natAdd (m + m * m) i) = c := by
    funext i; simp [Function.comp_apply]
  have hwM : (Fin.append (Fin.append r (encodeMatrix M)) c ∘
      fun p : Fin (m * m) => Fin.castAdd m (Fin.natAdd m p)) = encodeMatrix M := by
    funext p; simp [Function.comp_apply]
  rw [hwR, hwC, hwM]
  have hpow : (arithMatPowCircuit K m e).eval (arithInterpretationWith K f) (encodeMatrix M) =
      encodeMatrix (M ^ e) := by
    rw [← eval_arithMatPowCircuit f f.map_zero f.map_one m e M, encodeMatrix_decodeMatrix]
  rw [hpow, eval_arithMatVecCircuit f f.map_zero, eval_arithDotCircuit f f.map_zero]

private theorem eval_trailingSliceWiring [CommRing R] (n : ℕ) (s : Fin n)
    (A : Matrix (Fin n) (Fin n) R) :
    (encodeMatrix A ∘ trailingSliceWiring n s) =
      Fin.append
        (Fin.append (topRow (trailingSubmatrix A s))
          (encodeMatrix (tailSubmatrix (trailingSubmatrix A s))))
        (leftCol (trailingSubmatrix A s)) := by
  funext k
  simp only [Function.comp_apply]
  induction k using Fin.addCases with
  | left k1 =>
    induction k1 using Fin.addCases with
    | left j =>
      simp only [trailingSliceWiring, Fin.append_left, encodeMatrix_apply, topRow,
        trailingSubmatrix, Matrix.of_apply, Fin.val_zero, add_zero, Fin.val_succ]
      congr 1
    | right p =>
      simp only [trailingSliceWiring, Fin.append_left, Fin.append_right, encodeMatrix_apply]
      simp only [encodeMatrix, tailSubmatrix, trailingSubmatrix, Matrix.submatrix_apply,
        Matrix.of_apply, Fin.val_succ]
      congr 1
  | right i =>
    simp only [trailingSliceWiring, Fin.append_right, encodeMatrix_apply, leftCol,
      trailingSubmatrix, Matrix.of_apply, Fin.val_zero, add_zero, Fin.val_succ]
    congr 1

/-- `arithBerkowitzFactorsCircuit K n` outputs the encoded tuple of all `n` Berkowitz factors. -/
theorem eval_arithBerkowitzFactorsCircuit [Ring K] [CommRing R] (f : K →+* R)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (arithBerkowitzFactorsCircuit K n).eval (arithInterpretationWith K f) (encodeMatrix A) =
      encodeMatrixTuple (berkowitzFactor A) := by
  funext idx
  obtain ⟨⟨s, p⟩, rfl⟩ := finProdFinEquiv.surjective idx
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [arithBerkowitzFactorsCircuit, Circuit.eval_comp, Circuit.eval_pi,
    Equiv.symm_apply_apply, encodeMatrixTuple_apply, encodeMatrix_apply, berkowitzFactor,
    Matrix.of_apply]
  by_cases hkj : k.val < n - s.val + 1 ∧ j.val < n - s.val
  · rw [ite_eq_left hkj, dite_eq_left hkj.1, dite_eq_left hkj.2]
    simp only [samuelsonMatrix, Matrix.of_apply]
    by_cases h1 : k.val = j.val
    · rw [ite_eq_left h1, ite_eq_left h1, eval_arithConstCircuit, f.map_one]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : k.val = j.val + 1
      · rw [ite_eq_left h2, ite_eq_left h2]
        simp only [Circuit.eval_comp, eval_arithScaleCircuit, Circuit.eval_wiring,
          Function.comp_apply, Circuit.eval_append, Fin.append_left, Circuit.id, id_eq,
          encodeMatrix_apply, trailingSubmatrix, Matrix.of_apply, Fin.val_zero, add_zero,
          map_neg, map_one, neg_one_mul]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : j.val + 2 ≤ k.val
        · rw [dite_eq_left h3, ite_eq_left h3]
          simp only [Circuit.eval_wiring, Function.comp_apply, Circuit.eval_append,
            Fin.append_right, arithBerkowitzDiagsCircuit, Circuit.eval_pi, Circuit.eval_comp]
          have hpair : finProdFinEquiv.symm (finProdFinEquiv (s, (⟨k.val - j.val - 2,
              by omega⟩ : Fin n))) = (s, ⟨k.val - j.val - 2, by omega⟩) :=
            Equiv.symm_apply_apply _ _
          generalize hse : finProdFinEquiv.symm (finProdFinEquiv (s, (⟨k.val - j.val - 2,
              by omega⟩ : Fin n))) = se
          rw [hse] at hpair
          subst hpair
          rw [eval_trailingSliceWiring, eval_arithNegBilinPowCircuit f]
        · rw [dite_eq_right h3, ite_eq_right h3, eval_arithConstCircuit, f.map_zero]
  · rw [ite_eq_right hkj, eval_arithConstCircuit, f.map_zero]
    by_cases hk : k.val < n - s.val + 1
    · have hj : ¬(j.val < n - s.val) := fun hj => hkj ⟨hk, hj⟩
      rw [dite_eq_left hk, dite_eq_right hj]
    · rw [dite_eq_right hk]

/-- **Correctness of the low-depth arithmetic characteristic polynomial circuit:**
over every commutative ring `R` with a ring homomorphism `f : K →+* R`,
`arithCharpolyCircuit K n` computes the exact characteristic polynomial coefficient vector
`charpolyVec A`. -/
theorem eval_arithCharpolyCircuit [Ring K] [CommRing R] (f : K →+* R)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (arithCharpolyCircuit K n).eval (arithInterpretationWith K f) (encodeMatrix A) =
      charpolyVec A := by
  funext k
  unfold arithCharpolyCircuit
  simp only [Circuit.eval_comp, Circuit.eval_wiring, Function.comp_apply,
    eval_arithBerkowitzFactorsCircuit f]
  have hprod := congr_fun₂
    (eval_arithIterMatMulCircuit f f.map_zero f.map_one (n + 1) n (berkowitzFactor A)) k 0
  simp only [decodeMatrix_apply] at hprod
  rw [hprod]
  exact congrFun (berkowitzCoeff_eq_charpolyVec A) k

/-- **Correctness of the low-depth arithmetic determinant circuit:**
over every commutative ring `R` with a ring homomorphism `f : K →+* R`,
`arithDetCircuit K n` computes `A.det`. -/
theorem eval_arithDetCircuit [Ring K] [CommRing R] (f : K →+* R)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (arithDetCircuit K n).eval (arithInterpretationWith K f) (encodeMatrix A) 0 = A.det := by
  unfold arithDetCircuit
  simp only [Circuit.eval_comp, eval_arithScaleCircuit, Circuit.eval_wiring, Function.comp_apply,
    eval_arithCharpolyCircuit f, map_pow, map_neg, map_one, ← det_eq_sign_charpolyVec_last]

/-- **Correctness of the low-depth arithmetic adjugate circuit:**
over every commutative ring `R` with a ring homomorphism `f : K →+* R`,
`arithAdjugateCircuit K n` computes `A.adjugate`. -/
theorem eval_arithAdjugateCircuit [Ring K] [CommRing R] (f : K →+* R)
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    decodeMatrix ((arithAdjugateCircuit K n).eval (arithInterpretationWith K f)
      (encodeMatrix A)) = A.adjugate := by
  rw [← berkowitzAdjugate_eq_adjugate]
  ext a b
  simp only [decodeMatrix_apply, arithAdjugateCircuit, Circuit.eval_comp, Circuit.eval_pi,
    eval_arithScaleCircuit, map_pow, map_neg, map_one, Circuit.eval_append, Circuit.eval_wiring]
  have hw : (Fin.append
      ((arithCharpolyCircuit K n).eval (arithInterpretationWith K f) (encodeMatrix A))
      ((circuitBlockPi fun j : Fin n => arithMatPowCircuit K n (n - 1 - j.val)).eval
        (arithInterpretationWith K f) (encodeMatrix A)) ∘
      Fin.append
        (fun j : Fin n => Fin.castAdd (n * (n * n)) j.castSucc)
        (fun j : Fin n => Fin.natAdd (n + 1) (finProdFinEquiv (j, finProdFinEquiv (a, b))))) =
      Fin.append (fun j : Fin n => berkowitzCoeff A j.castSucc)
        (fun j : Fin n => (A ^ (n - 1 - j.val)) a b) := by
    funext k
    simp only [Function.comp_apply]
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left, eval_arithCharpolyCircuit f, berkowitzCoeff_eq_charpolyVec]
    | right j =>
      simp only [Fin.append_right, eval_circuitBlockPi]
      have hpow := congr_fun₂
        (eval_arithMatPowCircuit f f.map_zero f.map_one n (n - 1 - j.val) A) a b
      simpa only [decodeMatrix_apply] using hpow
  rw [hw, eval_arithDotCircuit f f.map_zero]
  simp only [berkowitzAdjugate, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, dotProduct]

end Eval

/-! #### Explicit polynomial size and `O((log n) ^ 2)` depth bounds -/

section Bounds

variable {K}

/-- Size bound for the balanced-tree sum circuit: at most `m + 1` gates. -/
theorem size_arithSumCircuit_le [Zero K] (m : ℕ) : (arithSumCircuit K m).size ≤ m + 1 := by
  unfold arithSumCircuit arithConstCircuit
  have h := Circuit.size_balanced_le
    (Circuit.oneGate (σ := arithSignature K) .add id)
    (Circuit.oneGate (σ := arithSignature K) (.const 0) Fin.elim0)
    (List.ofFn fun i : Fin m => Circuit.wiring (arithSignature K) (fun _ => i))
  simp only [circuit_simps, Finset.sum_const_zero, mul_one, add_zero] at h
  omega

/-- Depth bound for the balanced-tree sum circuit: at most `1 + ⌈log₂ m⌉`. -/
theorem depth_arithSumCircuit_le [Zero K] (m : ℕ) :
    (arithSumCircuit K m).depth ≤ 1 + Nat.clog 2 m := by
  unfold arithSumCircuit
  have h := Circuit.depth_balanced_le_max
    (Circuit.oneGate (σ := arithSignature K) .add id)
    (arithConstCircuit K m 0)
    (l := List.ofFn fun i : Fin m => Circuit.wiring (arithSignature K) (fun _ => i))
    (D := 0) (by intro C hC; simp only [List.mem_ofFn'] at hC; rcases hC with ⟨_, rfl⟩; simp)
  simp only [arithConstCircuit, circuit_simps, Nat.zero_max, one_mul] at h
  exact h

/-- Size bound for `arithDotCircuit K m`: at most `2 * m + 1` gates. -/
theorem size_arithDotCircuit_le [Zero K] (m : ℕ) : (arithDotCircuit K m).size ≤ 2 * m + 1 := by
  have h := size_arithSumCircuit_le (K := K) m
  simp only [arithDotCircuit, circuit_simps, mul_one]
  omega

/-- Depth bound for `arithDotCircuit K m`: at most `Nat.clog 2 m + 2`. -/
theorem depth_arithDotCircuit_le [Zero K] (m : ℕ) :
    (arithDotCircuit K m).depth ≤ Nat.clog 2 m + 2 := by
  unfold arithDotCircuit
  have h1 := Circuit.depth_comp_le (arithSumCircuit K m)
    (Circuit.pi fun i : Fin m =>
      Circuit.oneGate (σ := arithSignature K) .mul ![Fin.castAdd m i, Fin.natAdd m i])
  have h2 : (Circuit.pi fun i : Fin m =>
      Circuit.oneGate (σ := arithSignature K) .mul ![Fin.castAdd m i, Fin.natAdd m i]).depth ≤ 1 :=
    Circuit.depth_pi_le _ fun _ => by simp
  have h3 := depth_arithSumCircuit_le (K := K) m
  omega

/-- Size bound for `arithMatMulCircuit K n`: at most `n ^ 2 * (2 * n + 1)` gates. -/
theorem size_arithMatMulCircuit_le [Zero K] (n : ℕ) :
    (arithMatMulCircuit K n).size ≤ n ^ 2 * (2 * n + 1) := by
  simp only [arithMatMulCircuit, circuit_simps, zero_add]
  calc n * n * (arithDotCircuit K n).size
      ≤ n * n * (2 * n + 1) := Nat.mul_le_mul_left _ (size_arithDotCircuit_le (K := K) n)
    _ = n ^ 2 * (2 * n + 1) := by simp [sq]

/-- Depth bound for `arithMatMulCircuit K n`: at most `Nat.clog 2 n + 2`. -/
theorem depth_arithMatMulCircuit_le [Zero K] (n : ℕ) :
    (arithMatMulCircuit K n).depth ≤ Nat.clog 2 n + 2 := by
  unfold arithMatMulCircuit
  refine Circuit.depth_pi_le _ fun p => ?_
  have h1 := Circuit.depth_comp_le (arithDotCircuit K n)
    (Circuit.wiring (arithSignature K)
      (Fin.append
        (fun k : Fin n => Fin.castAdd (n * n) (finProdFinEquiv ((finProdFinEquiv.symm p).1, k)))
        (fun k : Fin n => Fin.natAdd (n * n) (finProdFinEquiv (k, (finProdFinEquiv.symm p).2)))))
  simp only [Circuit.depth_wiring, add_zero] at h1
  exact h1.trans (depth_arithDotCircuit_le (K := K) n)

/-- Size of `arithIdMatrixCircuit K m n` is `n ^ 2`. -/
theorem size_arithIdMatrixCircuit [Zero K] [One K] (m n : ℕ) :
    (arithIdMatrixCircuit K m n).size = n ^ 2 := by
  simp [arithIdMatrixCircuit, arithConstCircuit, sq]

/-- Depth of `arithIdMatrixCircuit K m n` is at most `1`. -/
theorem depth_arithIdMatrixCircuit_le [Zero K] [One K] (m n : ℕ) :
    (arithIdMatrixCircuit K m n).depth ≤ 1 := by
  unfold arithIdMatrixCircuit
  exact Circuit.depth_pi_le _ fun _ => by simp [arithConstCircuit]

/-- **Size bound for balanced-tree iterated matrix multiplication:**
at most `n ^ 2 + k * (n ^ 2 * (2 * n + 1))` gates. -/
theorem size_arithIterMatMulCircuit_le [Zero K] [One K] (n k : ℕ) :
    (arithIterMatMulCircuit K n k).size ≤ n ^ 2 + k * (n ^ 2 * (2 * n + 1)) := by
  unfold arithIterMatMulCircuit
  have h := Circuit.size_balanced_le
    (arithMatMulCircuit K n)
    (arithIdMatrixCircuit K (k * (n * n)) n)
    (List.ofFn fun t : Fin k =>
      Circuit.wiring (arithSignature K) fun p => finProdFinEquiv (t, p))
  simp only [size_arithIdMatrixCircuit, circuit_simps, Finset.sum_const_zero, add_zero] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k (size_arithMatMulCircuit_le n)) _)

/-- **Depth bound for balanced-tree iterated matrix multiplication:**
at most `1 + (⌈log₂ n⌉ + 2) * ⌈log₂ k⌉`, i.e., `O(log n * log k)`. -/
theorem depth_arithIterMatMulCircuit_le [Zero K] [One K] (n k : ℕ) :
    (arithIterMatMulCircuit K n k).depth ≤ 1 + (Nat.clog 2 n + 2) * Nat.clog 2 k := by
  unfold arithIterMatMulCircuit
  have h := Circuit.depth_balanced_le_max
    (arithMatMulCircuit K n)
    (arithIdMatrixCircuit K (k * (n * n)) n)
    (l := List.ofFn fun t : Fin k =>
      Circuit.wiring (arithSignature K) fun p => finProdFinEquiv (t, p))
    (D := 0) (by intro C hC; simp only [List.mem_ofFn'] at hC; rcases hC with ⟨_, rfl⟩; simp)
  simp only [circuit_simps, Nat.zero_max] at h
  exact h.trans (Nat.add_le_add (depth_arithIdMatrixCircuit_le _ _)
    (Nat.mul_le_mul_right _ (depth_arithMatMulCircuit_le n)))

/-- Size bound for `arithMatPowCircuit K n e`: at most `n ^ 2 + e * (n ^ 2 * (2 * n + 1))`. -/
theorem size_arithMatPowCircuit_le [Zero K] [One K] (n e : ℕ) :
    (arithMatPowCircuit K n e).size ≤ n ^ 2 + e * (n ^ 2 * (2 * n + 1)) := by
  simpa only [arithMatPowCircuit, circuit_simps, zero_add] using
    size_arithIterMatMulCircuit_le (K := K) n e

/-- Depth bound for `arithMatPowCircuit K n e`: at most `1 + (⌈log₂ n⌉ + 2) * ⌈log₂ e⌉`. -/
theorem depth_arithMatPowCircuit_le [Zero K] [One K] (n e : ℕ) :
    (arithMatPowCircuit K n e).depth ≤ 1 + (Nat.clog 2 n + 2) * Nat.clog 2 e := by
  unfold arithMatPowCircuit
  have h := Circuit.depth_comp_le (arithIterMatMulCircuit K n e)
    (Circuit.wiring (arithSignature K) fun p => (finProdFinEquiv.symm p).2)
  simp only [Circuit.depth_wiring, add_zero] at h
  exact h.trans (depth_arithIterMatMulCircuit_le n e)

private theorem size_arithScaleCircuit (c : K) : (arithScaleCircuit K c).size = 2 := by
  simp [arithScaleCircuit, arithConstCircuit, Circuit.id, circuit_simps]

private theorem depth_arithScaleCircuit_le (c : K) : (arithScaleCircuit K c).depth ≤ 2 := by
  unfold arithScaleCircuit
  have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := arithSignature K) .mul id)
    ((arithConstCircuit K 1 c).append (Circuit.id (arithSignature K) 1))
  have h2 := Circuit.depth_append_le (arithConstCircuit K 1 c) (Circuit.id (arithSignature K) 1)
  have hc : (arithConstCircuit K 1 c).depth = 1 := by simp [arithConstCircuit]
  have hid : (Circuit.id (arithSignature K) 1).depth = 0 := by simp [Circuit.id]
  simp only [Circuit.depth_oneGate, hc, hid, Nat.max_zero] at h1 h2
  omega

private theorem size_arithMatVecCircuit_le [Zero K] (m : ℕ) :
    (arithMatVecCircuit K m).size ≤ m * (2 * m + 1) := by
  simp only [arithMatVecCircuit, circuit_simps, zero_add]
  exact Nat.mul_le_mul_left m (size_arithDotCircuit_le m)

private theorem depth_arithMatVecCircuit_le [Zero K] (m : ℕ) :
    (arithMatVecCircuit K m).depth ≤ Nat.clog 2 m + 2 := by
  unfold arithMatVecCircuit
  refine Circuit.depth_pi_le _ fun i => ?_
  have h := Circuit.depth_comp_le (arithDotCircuit K m)
    (Circuit.wiring (arithSignature K)
      (Fin.append (fun j : Fin m => Fin.castAdd m (finProdFinEquiv (i, j)))
        (fun j : Fin m => Fin.natAdd (m * m) j)))
  simp only [Circuit.depth_wiring, add_zero] at h
  exact h.trans (depth_arithDotCircuit_le m)

private theorem size_arithNegBilinPowCircuit_le [Zero K] [One K] [Neg K] (m e : ℕ) :
    (arithNegBilinPowCircuit K m e).size ≤
      m ^ 2 + e * (m ^ 2 * (2 * m + 1)) + m * (2 * m + 1) + (2 * m + 1) + 2 := by
  simp only [arithNegBilinPowCircuit, size_arithScaleCircuit, circuit_simps, add_zero, zero_add]
  have h1 := size_arithMatPowCircuit_le (K := K) m e
  have h2 := size_arithMatVecCircuit_le (K := K) m
  have h3 := size_arithDotCircuit_le (K := K) m
  omega

private theorem depth_arithNegBilinPowCircuit_le [Zero K] [One K] [Neg K] (m e : ℕ) :
    (arithNegBilinPowCircuit K m e).depth ≤
      7 + 2 * Nat.clog 2 m + (Nat.clog 2 m + 2) * Nat.clog 2 e := by
  unfold arithNegBilinPowCircuit
  dsimp only
  set wireR : Circuit (arithSignature K) (m + m * m + m) m :=
    Circuit.wiring (arithSignature K) fun i => Fin.castAdd m (Fin.castAdd (m * m) i)
  set wireC : Circuit (arithSignature K) (m + m * m + m) m :=
    Circuit.wiring (arithSignature K) fun i => Fin.natAdd (m + m * m) i
  set powM : Circuit (arithSignature K) (m + m * m + m) (m * m) :=
    (arithMatPowCircuit K m e).comp
      (Circuit.wiring (arithSignature K) fun p => Fin.castAdd m (Fin.natAdd m p))
  set vecMc : Circuit (arithSignature K) (m + m * m + m) m :=
    (arithMatVecCircuit K m).comp (powM.append wireC)
  have h1 := Circuit.depth_comp_le (arithScaleCircuit K (-1))
    ((arithDotCircuit K m).comp (wireR.append vecMc))
  have h2 := Circuit.depth_comp_le (arithDotCircuit K m) (wireR.append vecMc)
  have h3 := Circuit.depth_append_le wireR vecMc
  have h4 := Circuit.depth_comp_le (arithMatVecCircuit K m) (powM.append wireC)
  have h5 := Circuit.depth_append_le powM wireC
  have h6 := Circuit.depth_comp_le (arithMatPowCircuit K m e)
    (Circuit.wiring (arithSignature K) fun p => Fin.castAdd m (Fin.natAdd m p))
  have hwR : wireR.depth = 0 := by simp [wireR]
  have hwC : wireC.depth = 0 := by simp [wireC]
  have hvec : vecMc.depth = ((arithMatVecCircuit K m).comp (powM.append wireC)).depth := rfl
  have hpow : powM.depth = ((arithMatPowCircuit K m e).comp
      (Circuit.wiring (arithSignature K) fun p => Fin.castAdd m (Fin.natAdd m p))).depth := rfl
  simp only [hwR, hwC, Circuit.depth_wiring, Nat.zero_max, Nat.max_zero, add_zero] at h3 h5 h6
  have hs := depth_arithScaleCircuit_le (K := K) (-1)
  have hd := depth_arithDotCircuit_le (K := K) m
  have hv := depth_arithMatVecCircuit_le (K := K) m
  have hp := depth_arithMatPowCircuit_le (K := K) m e
  omega

private theorem size_arithBerkowitzDiagsCircuit_le [Zero K] [One K] [Neg K] (n : ℕ) :
    (arithBerkowitzDiagsCircuit K n).size ≤
      n ^ 2 * (n ^ 2 + n * (n ^ 2 * (2 * n + 1)) + n * (2 * n + 1) + (2 * n + 1) + 2) := by
  simp only [arithBerkowitzDiagsCircuit, circuit_simps, zero_add]
  calc ∑ p : Fin (n * n), (arithNegBilinPowCircuit K (n - 1 - (finProdFinEquiv.symm p).1.val)
        (finProdFinEquiv.symm p).2.val).size
      ≤ ∑ _p : Fin (n * n),
          (n ^ 2 + n * (n ^ 2 * (2 * n + 1)) + n * (2 * n + 1) + (2 * n + 1) + 2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        set m := n - 1 - (finProdFinEquiv.symm p).1.val
        set e := (finProdFinEquiv.symm p).2.val
        have hm : m ≤ n := by omega
        have he : e ≤ n := (finProdFinEquiv.symm p).2.isLt.le
        have hbase := size_arithNegBilinPowCircuit_le (K := K) m e
        have hm2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
        have hlin : 2 * m + 1 ≤ 2 * n + 1 := by omega
        have hterm1 : e * (m ^ 2 * (2 * m + 1)) ≤ n * (n ^ 2 * (2 * n + 1)) :=
          Nat.mul_le_mul he (Nat.mul_le_mul hm2 hlin)
        have hterm2 : m * (2 * m + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul hm hlin
        omega
    _ = n ^ 2 * (n ^ 2 + n * (n ^ 2 * (2 * n + 1)) + n * (2 * n + 1) + (2 * n + 1) + 2) := by
        simp [sq]

private theorem depth_arithBerkowitzDiagsCircuit_le [Zero K] [One K] [Neg K] (n : ℕ) :
    (arithBerkowitzDiagsCircuit K n).depth ≤
      7 + 2 * Nat.clog 2 n + (Nat.clog 2 n + 2) * Nat.clog 2 n := by
  unfold arithBerkowitzDiagsCircuit
  refine Circuit.depth_pi_le _ fun p => ?_
  dsimp only
  set m := n - 1 - (finProdFinEquiv.symm p).1.val
  set e := (finProdFinEquiv.symm p).2.val
  have hcomp := Circuit.depth_comp_le (arithNegBilinPowCircuit K m e)
    (Circuit.wiring (arithSignature K) (trailingSliceWiring n (finProdFinEquiv.symm p).1))
  simp only [Circuit.depth_wiring, add_zero] at hcomp
  have hbase := depth_arithNegBilinPowCircuit_le (K := K) m e
  have hcm : Nat.clog 2 m ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (by omega)
  have hce : Nat.clog 2 e ≤ Nat.clog 2 n := Nat.clog_mono_right 2 (finProdFinEquiv.symm p).2.isLt.le
  have hmul : (Nat.clog 2 m + 2) * Nat.clog 2 e ≤ (Nat.clog 2 n + 2) * Nat.clog 2 n :=
    Nat.mul_le_mul (by omega) hce
  exact hcomp.trans (hbase.trans (by omega))

private theorem size_arithBerkowitzFactorsCircuit_le [Zero K] [One K] [Neg K] (n : ℕ) :
    (arithBerkowitzFactorsCircuit K n).size ≤
      2 * (n * (n + 1) ^ 2) +
        n ^ 2 * (n ^ 2 + n * (n ^ 2 * (2 * n + 1)) + n * (2 * n + 1) + (2 * n + 1) + 2) := by
  unfold arithBerkowitzFactorsCircuit
  simp only [Circuit.size_comp, Circuit.size_append, Circuit.id, Circuit.size_wiring, zero_add]
  rw [add_comm]
  refine Nat.add_le_add ?_ (size_arithBerkowitzDiagsCircuit_le (K := K) n)
  rw [Circuit.size_pi]
  calc ∑ idx : Fin (n * ((n + 1) * (n + 1))), _
      ≤ ∑ _idx : Fin (n * ((n + 1) * (n + 1))), 2 := by
        refine Finset.sum_le_sum fun idx _ => ?_
        split_ifs <;> simp [arithConstCircuit, size_arithScaleCircuit, circuit_simps]
    _ = 2 * (n * (n + 1) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
        ring

private theorem depth_arithBerkowitzFactorsCircuit_le [Zero K] [One K] [Neg K] (n : ℕ) :
    (arithBerkowitzFactorsCircuit K n).depth ≤
      9 + 2 * Nat.clog 2 n + (Nat.clog 2 n + 2) * Nat.clog 2 n := by
  unfold arithBerkowitzFactorsCircuit
  dsimp only
  set inputsAndDiags : Circuit (arithSignature K) (n * n) (n * n + n * n) :=
    (Circuit.id (arithSignature K) (n * n)).append (arithBerkowitzDiagsCircuit K n)
  set assemble : Circuit (arithSignature K) (n * n + n * n) (n * ((n + 1) * (n + 1))) :=
    Circuit.pi fun idx : Fin (n * ((n + 1) * (n + 1))) =>
      let sp := finProdFinEquiv.symm idx
      let s : Fin n := sp.1
      let kj := finProdFinEquiv.symm sp.2
      let k : Fin (n + 1) := kj.1
      let j : Fin (n + 1) := kj.2
      if k.val < n - s.val + 1 ∧ j.val < n - s.val then
        if k.val = j.val then
          arithConstCircuit K (n * n + n * n) 1
        else if k.val = j.val + 1 then
          (arithScaleCircuit K (-1)).comp
            (Circuit.wiring (arithSignature K) fun _ =>
              Fin.castAdd (n * n) (finProdFinEquiv (s, s)))
        else if h : j.val + 2 ≤ k.val then
          Circuit.wiring (arithSignature K) fun _ =>
            Fin.natAdd (n * n) (finProdFinEquiv (s, ⟨k.val - j.val - 2, by omega⟩))
        else
          arithConstCircuit K (n * n + n * n) 0
      else
        arithConstCircuit K (n * n + n * n) 0
  have hcomp := Circuit.depth_comp_le assemble inputsAndDiags
  have hasm : assemble.depth ≤ 2 := by
    refine Circuit.depth_pi_le _ fun idx => ?_
    dsimp only
    split_ifs
    · simp [arithConstCircuit]
    · have h := Circuit.depth_comp_le (arithScaleCircuit K (-1))
        (Circuit.wiring (arithSignature K) fun _ : Fin 1 =>
          Fin.castAdd (n * n) (finProdFinEquiv ((finProdFinEquiv.symm idx).1,
            (finProdFinEquiv.symm idx).1)))
      simp only [Circuit.depth_wiring, add_zero] at h
      exact h.trans (depth_arithScaleCircuit_le (-1))
    · simp
    · simp [arithConstCircuit]
    · simp [arithConstCircuit]
  have happ : inputsAndDiags.depth ≤ (arithBerkowitzDiagsCircuit K n).depth := by
    have h := Circuit.depth_append_le
      (Circuit.id (arithSignature K) (n * n)) (arithBerkowitzDiagsCircuit K n)
    have hid : (Circuit.id (arithSignature K) (n * n)).depth = 0 := by simp [Circuit.id]
    simpa only [hid, Nat.zero_max] using h
  have hdiags := depth_arithBerkowitzDiagsCircuit_le (K := K) n
  exact hcomp.trans (by omega)

/-- **Explicit `O((log n) ^ 2)` depth bound for `arithCharpolyCircuit K n`:**
depth is at most `10 * (⌈log₂ (n + 1)⌉ + 1) ^ 2`. -/
theorem depth_arithCharpolyCircuit_le [Zero K] [One K] [Neg K] (n : ℕ) :
    (arithCharpolyCircuit K n).depth ≤ 10 * (Nat.clog 2 (n + 1) + 1) ^ 2 := by
  unfold arithCharpolyCircuit
  have h1 := Circuit.depth_comp_le
    (Circuit.wiring (arithSignature K) fun k : Fin (n + 1) =>
      finProdFinEquiv (k, (0 : Fin (n + 1))))
    ((arithIterMatMulCircuit K (n + 1) n).comp (arithBerkowitzFactorsCircuit K n))
  have h2 := Circuit.depth_comp_le
    (arithIterMatMulCircuit K (n + 1) n) (arithBerkowitzFactorsCircuit K n)
  simp only [Circuit.depth_wiring, zero_add] at h1
  have hiter := depth_arithIterMatMulCircuit_le (K := K) (n + 1) n
  have hfac := depth_arithBerkowitzFactorsCircuit_le (K := K) n
  set L := Nat.clog 2 (n + 1)
  have hle : Nat.clog 2 n ≤ L := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hm1 : (L + 2) * Nat.clog 2 n ≤ (L + 2) * L := Nat.mul_le_mul_left _ hle
  have hm2 : (Nat.clog 2 n + 2) * Nat.clog 2 n ≤ (L + 2) * L :=
    Nat.mul_le_mul (by omega) hle
  nlinarith

/-- **Explicit polynomial size bound for `arithCharpolyCircuit K n`:**
at most `14 * (n + 1) ^ 6` gates. -/
theorem size_arithCharpolyCircuit_le [Zero K] [One K] [Neg K] (n : ℕ) :
    (arithCharpolyCircuit K n).size ≤ 14 * (n + 1) ^ 6 := by
  unfold arithCharpolyCircuit
  simp only [Circuit.size_comp, Circuit.size_wiring, add_zero]
  have h1 := size_arithIterMatMulCircuit_le (K := K) (n + 1) n
  have h2 := size_arithBerkowitzFactorsCircuit_le (K := K) n
  have h3 : (n + 1) ^ 2 + n * ((n + 1) ^ 2 * (2 * (n + 1) + 1)) +
      (2 * (n * (n + 1) ^ 2) +
        n ^ 2 * (n ^ 2 + n * (n ^ 2 * (2 * n + 1)) + n * (2 * n + 1) + (2 * n + 1) + 2)) ≤
      14 * (n + 1) ^ 6 := by
    have hn : n ≤ n + 1 := Nat.le_succ n
    have h4 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left hn 2
    have h6a : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
    have h6b : n * (n + 1) ^ 2 ≤ (n + 1) ^ 6 := by
      calc n * (n + 1) ^ 2 ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ hn
        _ = (n + 1) ^ 3 := by ring
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
    have h6c : n * ((n + 1) ^ 2 * (2 * (n + 1) + 1)) ≤ 3 * (n + 1) ^ 6 := by
      calc n * ((n + 1) ^ 2 * (2 * (n + 1) + 1))
          ≤ (n + 1) * ((n + 1) ^ 2 * (3 * (n + 1))) :=
            Nat.mul_le_mul hn (Nat.mul_le_mul_left _ (by omega))
        _ = 3 * (n + 1) ^ 4 := by ring
        _ ≤ 3 * (n + 1) ^ 6 := Nat.mul_le_mul_left 3
            (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide))
    have h6d : n ^ 2 * (n ^ 2 + n * (n ^ 2 * (2 * n + 1)) + n * (2 * n + 1) + (2 * n + 1) + 2) ≤
        7 * (n + 1) ^ 6 := by
      have hinner : n ^ 2 + n * (n ^ 2 * (2 * n + 1)) + n * (2 * n + 1) + (2 * n + 1) + 2 ≤
          7 * (n + 1) ^ 4 := by
        have hp1 : n ^ 2 ≤ (n + 1) ^ 4 :=
          h4.trans (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide))
        have hp2 : n * (n ^ 2 * (2 * n + 1)) ≤ 2 * (n + 1) ^ 4 := by
          have hexp : 2 * (n + 1) ^ 4 = 2 * n ^ 4 + 8 * n ^ 3 + 12 * n ^ 2 + 8 * n + 2 := by ring
          have hmul : n * (n ^ 2 * (2 * n + 1)) = 2 * n ^ 4 + n ^ 3 := by ring
          omega
        have hp3 : n * (2 * n + 1) ≤ (n + 1) ^ 4 := by
          have hexp : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
          have hmul : n * (2 * n + 1) = 2 * n ^ 2 + n := by ring
          omega
        have hp4 : 2 * n + 1 + 2 ≤ 3 * (n + 1) ^ 4 := by
          have hexp : 3 * (n + 1) ^ 4 = 3 * n ^ 4 + 12 * n ^ 3 + 18 * n ^ 2 + 12 * n + 3 := by ring
          omega
        omega
      calc n ^ 2 * (n ^ 2 + n * (n ^ 2 * (2 * n + 1)) + n * (2 * n + 1) + (2 * n + 1) + 2)
          ≤ (n + 1) ^ 2 * (7 * (n + 1) ^ 4) := Nat.mul_le_mul h4 hinner
        _ = 7 * (n + 1) ^ 6 := by ring
    omega
  omega

/-- **Explicit `O((log n) ^ 2)` depth bound for `arithDetCircuit K n`:**
depth is at most `12 * (⌈log₂ (n + 1)⌉ + 1) ^ 2`. -/
theorem depth_arithDetCircuit_le [Zero K] [One K] [Neg K] [Pow K ℕ] (n : ℕ) :
    (arithDetCircuit K n).depth ≤ 12 * (Nat.clog 2 (n + 1) + 1) ^ 2 := by
  unfold arithDetCircuit
  have h1 := Circuit.depth_comp_le (arithScaleCircuit K ((-1 : K) ^ n))
    ((Circuit.wiring (arithSignature K) (fun _ : Fin 1 => Fin.last n)).comp
      (arithCharpolyCircuit K n))
  have h2 := Circuit.depth_comp_le
    (Circuit.wiring (arithSignature K) (fun _ : Fin 1 => Fin.last n))
    (arithCharpolyCircuit K n)
  simp only [Circuit.depth_wiring, zero_add] at h2
  have hs := depth_arithScaleCircuit_le (K := K) ((-1 : K) ^ n)
  have hc := depth_arithCharpolyCircuit_le (K := K) n
  have hpos : 1 ≤ (Nat.clog 2 (n + 1) + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  omega

/-- **Explicit polynomial size bound for `arithDetCircuit K n`:**
at most `14 * (n + 1) ^ 6 + 2` gates. -/
theorem size_arithDetCircuit_le [Zero K] [One K] [Neg K] [Pow K ℕ] (n : ℕ) :
    (arithDetCircuit K n).size ≤ 14 * (n + 1) ^ 6 + 2 := by
  unfold arithDetCircuit
  simp only [Circuit.size_comp, size_arithScaleCircuit, Circuit.size_wiring, add_zero]
  have hc := size_arithCharpolyCircuit_le (K := K) n
  omega

/-- **Explicit `O((log n) ^ 2)` depth bound for `arithAdjugateCircuit K n`:**
depth is at most `14 * (⌈log₂ (n + 1)⌉ + 1) ^ 2`. -/
theorem depth_arithAdjugateCircuit_le [Zero K] [One K] [Neg K] [Pow K ℕ] (n : ℕ) :
    (arithAdjugateCircuit K n).depth ≤ 14 * (Nat.clog 2 (n + 1) + 1) ^ 2 := by
  unfold arithAdjugateCircuit
  let allPows : Circuit (arithSignature K) (n * n) (n * (n * n)) :=
    circuitBlockPi fun j : Fin n => arithMatPowCircuit K n (n - 1 - j.val)
  let coeffsAndPows : Circuit (arithSignature K) (n * n) ((n + 1) + n * (n * n)) :=
    (arithCharpolyCircuit K n).append allPows
  let combine : Circuit (arithSignature K) ((n + 1) + n * (n * n)) (n * n) :=
    Circuit.pi fun p : Fin (n * n) =>
      (arithScaleCircuit K ((-1 : K) ^ (n - 1))).comp
        ((arithDotCircuit K n).comp
          (Circuit.wiring (arithSignature K)
            (Fin.append
              (fun j : Fin n => Fin.castAdd (n * (n * n)) j.castSucc)
              (fun j : Fin n => Fin.natAdd (n + 1) (finProdFinEquiv (j, p))))))
  have hcomp := Circuit.depth_comp_le combine coeffsAndPows
  have hcomb : combine.depth ≤ Nat.clog 2 n + 4 := by
    refine Circuit.depth_pi_le _ fun p => ?_
    have ha := Circuit.depth_comp_le (arithScaleCircuit K ((-1 : K) ^ (n - 1)))
      ((arithDotCircuit K n).comp
        (Circuit.wiring (arithSignature K)
          (Fin.append
            (fun j : Fin n => Fin.castAdd (n * (n * n)) j.castSucc)
            (fun j : Fin n => Fin.natAdd (n + 1) (finProdFinEquiv (j, p))))))
    have hb := Circuit.depth_comp_le (arithDotCircuit K n)
      (Circuit.wiring (arithSignature K)
        (Fin.append
          (fun j : Fin n => Fin.castAdd (n * (n * n)) j.castSucc)
          (fun j : Fin n => Fin.natAdd (n + 1) (finProdFinEquiv (j, p)))))
    simp only [Circuit.depth_wiring, add_zero] at hb
    have hs := depth_arithScaleCircuit_le (K := K) ((-1 : K) ^ (n - 1))
    have hd := depth_arithDotCircuit_le (K := K) n
    omega
  have happ := Circuit.depth_append_le (arithCharpolyCircuit K n) allPows
  set L := Nat.clog 2 (n + 1)
  have hle : Nat.clog 2 n ≤ L := Nat.clog_mono_right 2 (Nat.le_succ n)
  have hpows : allPows.depth ≤ 10 * (L + 1) ^ 2 := by
    refine depth_circuitBlockPi_le _ fun j => ?_
    have hp := depth_arithMatPowCircuit_le (K := K) n (n - 1 - j.val)
    have hce : Nat.clog 2 (n - 1 - j.val) ≤ L := Nat.clog_mono_right 2 (by omega)
    have hm : (Nat.clog 2 n + 2) * Nat.clog 2 (n - 1 - j.val) ≤ (L + 2) * L :=
      Nat.mul_le_mul (by omega) hce
    nlinarith
  have hch := depth_arithCharpolyCircuit_le (K := K) n
  have hmax : max (arithCharpolyCircuit K n).depth allPows.depth ≤ 10 * (L + 1) ^ 2 :=
    max_le hch hpows
  change (combine.comp coeffsAndPows).depth ≤ _
  nlinarith

/-- **Explicit polynomial size bound for `arithAdjugateCircuit K n`:**
at most `20 * (n + 1) ^ 6` gates. -/
theorem size_arithAdjugateCircuit_le [Zero K] [One K] [Neg K] [Pow K ℕ] (n : ℕ) :
    (arithAdjugateCircuit K n).size ≤ 20 * (n + 1) ^ 6 := by
  unfold arithAdjugateCircuit
  simp only [Circuit.size_comp, Circuit.size_append, Circuit.size_pi, size_circuitBlockPi,
    size_arithScaleCircuit, Circuit.size_wiring, zero_add]
  have h1 : ∑ _p : Fin (n * n), ((arithDotCircuit K n).size + 2) ≤ 3 * (n + 1) ^ 6 := by
    calc ∑ _p : Fin (n * n), ((arithDotCircuit K n).size + 2)
        ≤ ∑ _p : Fin (n * n), (2 * n + 3) :=
          Finset.sum_le_sum fun _ _ => by have := size_arithDotCircuit_le (K := K) n; omega
      _ = n * n * (2 * n + 3) := by simp
      _ ≤ 3 * (n + 1) ^ 6 := by
          have : n * n * (2 * n + 3) ≤ 3 * (n + 1) ^ 3 := by
            have h3 : 3 * (n + 1) ^ 3 = 3 * n ^ 3 + 9 * n ^ 2 + 9 * n + 3 := by ring
            have hL : n * n * (2 * n + 3) = 2 * n ^ 3 + 3 * n ^ 2 := by ring
            omega
          exact this.trans (Nat.mul_le_mul_left 3
            (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)))
  have h2 := size_arithCharpolyCircuit_le (K := K) n
  have h3 : ∑ j : Fin n, (arithMatPowCircuit K n (n - 1 - j.val)).size ≤ 3 * (n + 1) ^ 6 := by
    calc ∑ j : Fin n, (arithMatPowCircuit K n (n - 1 - j.val)).size
        ≤ ∑ _j : Fin n, (n ^ 2 + n * (n ^ 2 * (2 * n + 1))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hp := size_arithMatPowCircuit_le (K := K) n (n - 1 - j.val)
          have hle : n - 1 - j.val ≤ n := by omega
          exact hp.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _)
      _ = n * (n ^ 2 + n * (n ^ 2 * (2 * n + 1))) := by simp
      _ ≤ 3 * (n + 1) ^ 6 := by
          have hinner : n ^ 2 + n * (n ^ 2 * (2 * n + 1)) ≤ 3 * (n + 1) ^ 4 := by
            have hL : n ^ 2 + n * (n ^ 2 * (2 * n + 1)) = 2 * n ^ 4 + n ^ 3 + n ^ 2 := by ring
            have hR : 3 * (n + 1) ^ 4 =
                3 * n ^ 4 + 12 * n ^ 3 + 18 * n ^ 2 + 12 * n + 3 := by ring
            omega
          calc n * (n ^ 2 + n * (n ^ 2 * (2 * n + 1)))
              ≤ (n + 1) * (3 * (n + 1) ^ 4) := Nat.mul_le_mul (Nat.le_succ n) hinner
            _ = 3 * (n + 1) ^ 5 := by ring
            _ ≤ 3 * (n + 1) ^ 6 := Nat.mul_le_mul_left 3
                (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide))
  omega

end Bounds

end ArithmeticCircuits

/-! ### Low-depth Boolean linear algebra over `GF(2)` and `NC²` membership -/

section BooleanLinearAlgebra

/-- Explicit De Morgan replacement for each arithmetic gate over `Bool` (`GF(2)`):
addition is XOR `(x ∨ y) ∧ ¬(x ∧ y)` (4 gates, depth 3), multiplication is AND (1 gate, depth 1),
and constants use a single constant gate (1 gate, depth 1). -/
def arithBoolToDeMorgan :
    ∀ op : (arithSignature Bool).Op, Circuit Boolean.signature (ArithOp.arity Bool op) 1
  | .const b => Circuit.oneGate (σ := Boolean.signature) (.const b) Fin.elim0
  | .mul => Circuit.oneGate (σ := Boolean.signature) .and id
  | .add =>
    let orGate : Circuit Boolean.signature 2 1 := Circuit.oneGate (σ := Boolean.signature) .or id
    let andGate : Circuit Boolean.signature 2 1 := Circuit.oneGate (σ := Boolean.signature) .and id
    let nandGate : Circuit Boolean.signature 2 1 :=
      (Circuit.oneGate (σ := Boolean.signature) .not id).comp andGate
    (Circuit.oneGate (σ := Boolean.signature) .and id).comp (orGate.append nandGate)

private theorem arithBoolToDeMorgan_computes (op : (arithSignature Bool).Op) :
    (arithBoolToDeMorgan op).Computes Boolean.interpretation
      (Cslib.Circuits.single (arithInterpretation Bool op)) := by
  intro x
  funext j
  fin_cases j
  cases op with
  | const b => rfl
  | mul =>
    change (x 0 && x 1) = x 0 * x 1
    cases x 0 <;> cases x 1 <;> rfl
  | add =>
    simp only [arithBoolToDeMorgan, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_oneGate,
      Boolean.interpretation, id_eq, Fin.append]
    change ((x 0 || x 1) && !(x 0 && x 1)) = x 0 + x 1
    cases x 0 <;> cases x 1 <;> rfl

private theorem size_arithBoolToDeMorgan_le (op : (arithSignature Bool).Op) :
    (arithBoolToDeMorgan op).size ≤ 4 := by
  cases op <;> simp [arithBoolToDeMorgan, circuit_simps]

private theorem depth_arithBoolToDeMorgan_le (op : (arithSignature Bool).Op) :
    (arithBoolToDeMorgan op).depth ≤ 3 := by
  cases op with
  | const b => simp [arithBoolToDeMorgan]
  | mul => simp [arithBoolToDeMorgan]
  | add =>
    unfold arithBoolToDeMorgan
    dsimp only
    set orGate : Circuit Boolean.signature 2 1 := Circuit.oneGate (σ := Boolean.signature) .or id
    set andGate : Circuit Boolean.signature 2 1 := Circuit.oneGate (σ := Boolean.signature) .and id
    set nandGate : Circuit Boolean.signature 2 1 :=
      (Circuit.oneGate (σ := Boolean.signature) .not id).comp andGate
    have h1 := Circuit.depth_comp_le (Circuit.oneGate (σ := Boolean.signature) .and id)
      (orGate.append nandGate)
    have h2 := Circuit.depth_append_le orGate nandGate
    have h3 : nandGate.depth ≤ 2 := by
      have h := Circuit.depth_comp_le (Circuit.oneGate (σ := Boolean.signature) .not id) andGate
      have hand : andGate.depth = 1 := by simp [andGate]
      simpa only [Circuit.depth_oneGate, hand] using h
    have hor : orGate.depth = 1 := by simp [orGate]
    simp only [Circuit.depth_oneGate, hor] at h1 h2
    exact h1.trans (by omega)

/-- Explicit De Morgan circuit for iterated `GF(2)` matrix multiplication of `k` matrices of size
`n × n`. -/
def boolIterMatMulCircuit (n k : ℕ) :
    Circuit Boolean.signature (k * (n * n)) (n * n) :=
  (arithIterMatMulCircuit Bool n k).simulate arithBoolToDeMorgan

/-- Explicit De Morgan circuit for the `GF(2)` characteristic polynomial of an `n × n` matrix. -/
def boolCharpolyCircuit (n : ℕ) : Circuit Boolean.signature (n * n) (n + 1) :=
  (arithCharpolyCircuit Bool n).simulate arithBoolToDeMorgan

/-- Explicit De Morgan circuit for the `GF(2)` determinant of an `n × n` matrix. -/
def boolDetCircuit (n : ℕ) : Circuit Boolean.signature (n * n) 1 :=
  (arithDetCircuit Bool n).simulate arithBoolToDeMorgan

/-- Explicit De Morgan circuit for the `GF(2)` adjugate of an `n × n` matrix. -/
def boolAdjugateCircuit (n : ℕ) : Circuit Boolean.signature (n * n) (n * n) :=
  (arithAdjugateCircuit Bool n).simulate arithBoolToDeMorgan

/-- Correctness of `boolIterMatMulCircuit n k` over `GF(2)`. -/
theorem eval_boolIterMatMulCircuit (n k : ℕ) (M : Fin k → Matrix (Fin n) (Fin n) Bool) :
    decodeMatrix ((boolIterMatMulCircuit n k).eval Boolean.interpretation (encodeMatrixTuple M)) =
      (List.ofFn M).prod := by
  unfold boolIterMatMulCircuit
  rw [Circuit.eval_simulate _ _ arithBoolToDeMorgan_computes]
  exact eval_arithIterMatMulCircuit (K := Bool) (R := Bool) id rfl rfl n k M

/-- Size bound for `boolIterMatMulCircuit n k`:
at most `4 * (n ^ 2 + k * (n ^ 2 * (2 * n + 1)))`. -/
theorem size_boolIterMatMulCircuit_le (n k : ℕ) :
    (boolIterMatMulCircuit n k).size ≤ 4 * (n ^ 2 + k * (n ^ 2 * (2 * n + 1))) := by
  unfold boolIterMatMulCircuit
  calc _ = (arithIterMatMulCircuit Bool n k).program.cost
          (fun op => (arithBoolToDeMorgan op).size) := Circuit.size_simulate _ _
    _ ≤ (arithIterMatMulCircuit Bool n k).program.cost (fun _ => 4) :=
        Program.cost_mono _ size_arithBoolToDeMorgan_le
    _ = 4 * (arithIterMatMulCircuit Bool n k).size := by
        rw [Program.cost_const]
    _ ≤ 4 * (n ^ 2 + k * (n ^ 2 * (2 * n + 1))) :=
        Nat.mul_le_mul_left 4 (size_arithIterMatMulCircuit_le n k)

/-- Depth bound for `boolIterMatMulCircuit n k`:
at most `3 * (1 + (⌈log₂ n⌉ + 2) * ⌈log₂ k⌉)`. -/
theorem depth_boolIterMatMulCircuit_le (n k : ℕ) :
    (boolIterMatMulCircuit n k).depth ≤ 3 * (1 + (Nat.clog 2 n + 2) * Nat.clog 2 k) := by
  unfold boolIterMatMulCircuit
  calc _ ≤ (arithIterMatMulCircuit Bool n k).depthWith
          (fun op => (arithBoolToDeMorgan op).depth) := Circuit.depth_simulate_le _ _
    _ ≤ (arithIterMatMulCircuit Bool n k).depthWith (fun _ => 3) :=
        Circuit.depthWith_mono depth_arithBoolToDeMorgan_le _
    _ ≤ 3 * (arithIterMatMulCircuit Bool n k).depth :=
        Circuit.depthWith_le_mul_depth _ (fun _ => le_rfl)
    _ ≤ 3 * (1 + (Nat.clog 2 n + 2) * Nat.clog 2 k) :=
        Nat.mul_le_mul_left 3 (depth_arithIterMatMulCircuit_le n k)

/-- Correctness of `boolCharpolyCircuit n` over `GF(2)`. -/
theorem eval_boolCharpolyCircuit (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool) :
    (boolCharpolyCircuit n).eval Boolean.interpretation (encodeMatrix A) = charpolyVec A := by
  unfold boolCharpolyCircuit
  rw [Circuit.eval_simulate _ _ arithBoolToDeMorgan_computes]
  exact eval_arithCharpolyCircuit (RingHom.id Bool) n A

/-- Depth bound for `boolCharpolyCircuit n`: at most `30 * (⌈log₂ (n + 1)⌉ + 1) ^ 2`. -/
theorem depth_boolCharpolyCircuit_le (n : ℕ) :
    (boolCharpolyCircuit n).depth ≤ 30 * (Nat.clog 2 (n + 1) + 1) ^ 2 := by
  unfold boolCharpolyCircuit
  calc _ ≤ 3 * (arithCharpolyCircuit Bool n).depth :=
        (Circuit.depth_simulate_le _ _).trans <|
          (Circuit.depthWith_mono depth_arithBoolToDeMorgan_le _).trans <|
            Circuit.depthWith_le_mul_depth _ (fun _ => le_rfl)
    _ ≤ 3 * (10 * (Nat.clog 2 (n + 1) + 1) ^ 2) :=
        Nat.mul_le_mul_left 3 (depth_arithCharpolyCircuit_le n)
    _ = 30 * (Nat.clog 2 (n + 1) + 1) ^ 2 := by ring

/-- Size bound for `boolCharpolyCircuit n`: at most `56 * (n + 1) ^ 6`. -/
theorem size_boolCharpolyCircuit_le (n : ℕ) :
    (boolCharpolyCircuit n).size ≤ 56 * (n + 1) ^ 6 := by
  unfold boolCharpolyCircuit
  calc _ ≤ 4 * (arithCharpolyCircuit Bool n).size := by
        rw [Circuit.size_simulate]
        exact (Program.cost_mono _ size_arithBoolToDeMorgan_le).trans
          (by rw [Program.cost_const, mul_comm])
    _ ≤ 4 * (14 * (n + 1) ^ 6) := Nat.mul_le_mul_left 4 (size_arithCharpolyCircuit_le n)
    _ = 56 * (n + 1) ^ 6 := by ring

/-- Correctness of `boolDetCircuit n` over `GF(2)`. -/
theorem eval_boolDetCircuit (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool) :
    (boolDetCircuit n).eval Boolean.interpretation (encodeMatrix A) 0 = A.det := by
  unfold boolDetCircuit
  rw [Circuit.eval_simulate _ _ arithBoolToDeMorgan_computes]
  exact eval_arithDetCircuit (RingHom.id Bool) n A

/-- Depth bound for `boolDetCircuit n`: at most `36 * (⌈log₂ (n + 1)⌉ + 1) ^ 2`. -/
theorem depth_boolDetCircuit_le (n : ℕ) :
    (boolDetCircuit n).depth ≤ 36 * (Nat.clog 2 (n + 1) + 1) ^ 2 := by
  unfold boolDetCircuit
  calc _ ≤ 3 * (arithDetCircuit Bool n).depth :=
        (Circuit.depth_simulate_le _ _).trans <|
          (Circuit.depthWith_mono depth_arithBoolToDeMorgan_le _).trans <|
            Circuit.depthWith_le_mul_depth _ (fun _ => le_rfl)
    _ ≤ 3 * (12 * (Nat.clog 2 (n + 1) + 1) ^ 2) :=
        Nat.mul_le_mul_left 3 (depth_arithDetCircuit_le n)
    _ = 36 * (Nat.clog 2 (n + 1) + 1) ^ 2 := by ring

/-- Size bound for `boolDetCircuit n`: at most `56 * (n + 1) ^ 6 + 8`. -/
theorem size_boolDetCircuit_le (n : ℕ) :
    (boolDetCircuit n).size ≤ 56 * (n + 1) ^ 6 + 8 := by
  unfold boolDetCircuit
  calc _ ≤ 4 * (arithDetCircuit Bool n).size := by
        rw [Circuit.size_simulate]
        exact (Program.cost_mono _ size_arithBoolToDeMorgan_le).trans
          (by rw [Program.cost_const, mul_comm])
    _ ≤ 4 * (14 * (n + 1) ^ 6 + 2) := Nat.mul_le_mul_left 4 (size_arithDetCircuit_le n)
    _ = 56 * (n + 1) ^ 6 + 8 := by ring

/-- Correctness of `boolAdjugateCircuit n` over `GF(2)`. -/
theorem eval_boolAdjugateCircuit (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool) :
    decodeMatrix ((boolAdjugateCircuit n).eval Boolean.interpretation (encodeMatrix A)) =
      A.adjugate := by
  unfold boolAdjugateCircuit
  rw [Circuit.eval_simulate _ _ arithBoolToDeMorgan_computes]
  exact eval_arithAdjugateCircuit (RingHom.id Bool) n A

/-- Depth bound for `boolAdjugateCircuit n`: at most `42 * (⌈log₂ (n + 1)⌉ + 1) ^ 2`. -/
theorem depth_boolAdjugateCircuit_le (n : ℕ) :
    (boolAdjugateCircuit n).depth ≤ 42 * (Nat.clog 2 (n + 1) + 1) ^ 2 := by
  unfold boolAdjugateCircuit
  calc _ ≤ 3 * (arithAdjugateCircuit Bool n).depth :=
        (Circuit.depth_simulate_le _ _).trans <|
          (Circuit.depthWith_mono depth_arithBoolToDeMorgan_le _).trans <|
            Circuit.depthWith_le_mul_depth _ (fun _ => le_rfl)
    _ ≤ 3 * (14 * (Nat.clog 2 (n + 1) + 1) ^ 2) :=
        Nat.mul_le_mul_left 3 (depth_arithAdjugateCircuit_le n)
    _ = 42 * (Nat.clog 2 (n + 1) + 1) ^ 2 := by ring

/-- Size bound for `boolAdjugateCircuit n`: at most `80 * (n + 1) ^ 6`. -/
theorem size_boolAdjugateCircuit_le (n : ℕ) :
    (boolAdjugateCircuit n).size ≤ 80 * (n + 1) ^ 6 := by
  unfold boolAdjugateCircuit
  calc _ ≤ 4 * (arithAdjugateCircuit Bool n).size := by
        rw [Circuit.size_simulate]
        exact (Program.cost_mono _ size_arithBoolToDeMorgan_le).trans
          (by rw [Program.cost_const, mul_comm])
    _ ≤ 4 * (20 * (n + 1) ^ 6) := Nat.mul_le_mul_left 4 (size_arithAdjugateCircuit_le n)
    _ = 80 * (n + 1) ^ 6 := by ring

/-- The `GF(2)` nonsingularity language: words of length `m ^ 2` encoding an `m × m` matrix over
`GF(2)` whose determinant is `true` (`1`). Words whose length is not a perfect square are
rejected. -/
@[expose] def gf2DetLanguage : Language Bool :=
  Language.ofSlices fun N x =>
    if h : Nat.sqrt N * Nat.sqrt N = N then
      (decodeMatrix (n := Nat.sqrt N) (fun i => x (Fin.cast h i))).det
    else false

/-- An encoded `n × n` matrix over `GF(2)` belongs to `gf2DetLanguage` iff its determinant is
`true`. -/
theorem mem_gf2DetLanguage_encodeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    List.ofFn (encodeMatrix A) ∈ gf2DetLanguage ↔ A.det = true := by
  rw [gf2DetLanguage, Language.ofFn_mem_ofSlices]
  have hsqrt : Nat.sqrt (n * n) = n := Nat.sqrt_eq n
  have hsq : Nat.sqrt (n * n) * Nat.sqrt (n * n) = n * n := by rw [hsqrt]
  rw [dite_eq_left hsq]
  have hdet : (decodeMatrix (n := Nat.sqrt (n * n))
      (fun i => encodeMatrix A (Fin.cast hsq i))).det = A.det := by
    generalize hm : Nat.sqrt (n * n) = m at hsq ⊢
    obtain rfl : m = n := hm.symm.trans hsqrt
    simp only [Fin.cast_refl, id_eq, decodeMatrix_encodeMatrix]
  rw [hdet]

/-- **`GF(2)` matrix nonsingularity is in `NC²`:**
`gf2DetLanguage` is decided by polynomial-size De Morgan circuits of depth
`O((log N) ^ 2)`. -/
theorem gf2DetLanguage_mem_NC2 : gf2DetLanguage ∈ Boolean.NC 2 := by
  refine ⟨144, fun N => 56 * (N + 1) ^ 6 + 8, by fun_prop, fun N => ?_⟩
  by_cases h : Nat.sqrt N * Nat.sqrt N = N
  · set m := Nat.sqrt N
    let C : Circuit Boolean.signature N 1 :=
      (boolDetCircuit m).comp (Circuit.wiring Boolean.signature (Fin.cast h))
    refine ⟨C, ?_, ?_, ?_⟩
    · intro x
      funext j
      fin_cases j
      simp only [C, Circuit.eval_comp, Circuit.eval_wiring, Cslib.Circuits.single, gf2DetLanguage,
        Language.slice_ofSlices]
      rw [dite_eq_left h]
      have hdec := eval_boolDetCircuit m (decodeMatrix (n := m) (fun i => x (Fin.cast h i)))
      simpa only [Function.comp_def, Fin.mk_zero, encodeMatrix_decodeMatrix] using hdec
    · have hc : C.depth ≤ (boolDetCircuit m).depth := by
        have h1 := Circuit.depth_comp_le (boolDetCircuit m)
          (Circuit.wiring Boolean.signature (Fin.cast h))
        simpa only [Circuit.depth_wiring, add_zero] using h1
      have hlog : Nat.clog 2 (m + 1) + 1 ≤ 2 * (Nat.log 2 N + 1) := by
        have hsq : m ≤ N := Nat.sqrt_le_self N
        have hclog : Nat.clog 2 (m + 1) ≤ Nat.log 2 N + 1 :=
          (Nat.clog_le_iff_le_pow one_lt_two).2
            ((Nat.succ_le_succ hsq).trans (Nat.lt_pow_succ_log_self one_lt_two N))
        omega
      calc C.depth ≤ 36 * (Nat.clog 2 (m + 1) + 1) ^ 2 :=
            hc.trans (depth_boolDetCircuit_le m)
        _ ≤ 36 * (2 * (Nat.log 2 N + 1)) ^ 2 :=
            Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left hlog 2)
        _ = 144 * (Nat.log 2 N + 1) ^ 2 := by ring
    · have hsz : C.size = (boolDetCircuit m).size := by
        simp [C, Circuit.size_comp, Circuit.size_wiring]
      rw [hsz]
      have hsq : m ≤ N := Nat.sqrt_le_self N
      exact (size_boolDetCircuit_le m).trans
        (Nat.add_le_add_right
          (Nat.mul_le_mul_left 56 (Nat.pow_le_pow_left (Nat.succ_le_succ hsq) 6)) 8)
  · refine ⟨Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0, ?_, ?_, ?_⟩
    · intro x
      funext j
      fin_cases j
      simp [Circuit.eval_oneGate, Boolean.interpretation, Cslib.Circuits.single, gf2DetLanguage,
        Language.slice_ofSlices, dite_eq_right h]
    · simp only [Circuit.depth_oneGate]
      have hpos : 1 ≤ (Nat.log 2 N + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      omega
    · simp only [Circuit.size_oneGate]
      omega

end BooleanLinearAlgebra

/-! ### Concrete non-vacuity examples -/

section Examples

/-- Verification of the Berkowitz coefficients, determinant, adjugate, and arithmetic circuit
evaluation on the concrete `2 × 2` integer matrix `!![2, 1; 3, 4]`:
`χ(X) = X² - 6X + 5`, `det = 5`, `adj = !![4, -1; -3, 2]`. -/
theorem sampleIntMat_berkowitz :
    let M : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 3, 4]
    berkowitzCoeff M = ![1, -6, 5] ∧
      berkowitzDet M = 5 ∧
      berkowitzAdjugate M = !![4, -1; -3, 2] ∧
      (arithDetCircuit ℤ 2).eval (arithInterpretationWith ℤ (RingHom.id ℤ))
        (encodeMatrix M) 0 = 5 := by
  intro M
  have hdet : M.det = 5 := by
    simp [M, Matrix.det_fin_two]
  have hadj : M.adjugate = !![4, -1; -3, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.adjugate_fin_two]
  have hcoeff : berkowitzCoeff M = ![1, -6, 5] := by
    ext k
    fin_cases k
    · simp [berkowitzCoeff_eq_charpolyVec]
    · change berkowitzCoeff M 1 = -6
      rw [berkowitzCoeff_eq_charpolyVec]
      simp only [charpolyVec, Fin.val_one, Nat.reduceSub]
      have htr := Matrix.trace_eq_neg_charpoly_coeff M
      simp only [Fintype.card_fin, Nat.reduceSub] at htr
      have ht : M.trace = 6 := by
        simp [M, Matrix.trace, Fin.sum_univ_two]
      linarith
    · have hlast := charpolyVec_last M
      rw [berkowitzCoeff_eq_charpolyVec]
      simpa [hdet] using hlast
  exact ⟨hcoeff, by rw [berkowitzDet_eq_det, hdet], by rw [berkowitzAdjugate_eq_adjugate, hadj],
    by rw [eval_arithDetCircuit (RingHom.id ℤ), hdet]⟩

/-- The `GF(2)` determinant language is nontrivial: an upper-unitriangular `2 × 2` matrix is
accepted and the all-ones `2 × 2` matrix is rejected, and `boolDetCircuit 2` evaluates both. -/
theorem gf2DetLanguage_nontrivial :
    let A : Matrix (Fin 2) (Fin 2) Bool := !![true, true; false, true]
    let B : Matrix (Fin 2) (Fin 2) Bool := !![true, true; true, true]
    List.ofFn (encodeMatrix A) ∈ gf2DetLanguage ∧
      List.ofFn (encodeMatrix B) ∉ gf2DetLanguage ∧
      (boolDetCircuit 2).eval Boolean.interpretation (encodeMatrix A) 0 = true ∧
      (boolDetCircuit 2).eval Boolean.interpretation (encodeMatrix B) 0 = false := by
  intro A B
  have hA : A.det = true := by
    simp only [A, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  have hB : B.det = false := by
    simp only [B, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rfl
  refine ⟨(mem_gf2DetLanguage_encodeMatrix A).mpr hA, ?_, ?_, ?_⟩
  · rw [mem_gf2DetLanguage_encodeMatrix, hB]
    decide
  · rw [eval_boolDetCircuit, hA]
  · rw [eval_boolDetCircuit, hB]

end Examples

end Cslib.Logic.BoundedArithmetic
