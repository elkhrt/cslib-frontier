module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank Bounds for Sums and Hadamard Products of Matrices

This module proves rank bounds for finite sums and entrywise (Hadamard) products of matrices over
an arbitrary field `K`, building on `Matrix.rank_add_le` and rank factorization
`Matrix.exists_eq_mul_rank`.

## Main definitions

* `CslibFrontier.Matrix.hadamardProd`: iterated entrywise (Hadamard) product of a finite family of
  matrices over a commutative monoid.

## Main results

* `CslibFrontier.Matrix.rank_sum_le`: the rank of a finite sum of matrices over a field is at most
  the sum of their ranks.
* `CslibFrontier.Matrix.rank_hadamard_le`: the rank of the entrywise Hadamard product of two
  matrices over a field is at most the product of their ranks.
* `CslibFrontier.Matrix.rank_hadamardProd_le`: the rank of an iterated Hadamard product of a finite
  family of matrices over a field is at most the product of their ranks.
-/

public section

namespace CslibFrontier.Matrix

open Finset

/-- Subadditivity of matrix rank over finite sums (`rk(∑_{i ∈ s} A_i) ≤ ∑_{i ∈ s} rk(A_i)`). -/
theorem rank_sum_le {ι m n K : Type*} [Fintype n] [Field K]
    (s : Finset ι) (A : ι → Matrix m n K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le (A a) (∑ i ∈ s, A i)).trans (Nat.add_le_add_left ih _)

/-- Submultiplicativity of matrix rank under entrywise Hadamard product:
`rk(A ⊙ B) ≤ rk(A) * rk(B)` over any field `K`. -/
theorem rank_hadamard_le {m n K : Type*} [Fintype n] [Field K]
    (A B : Matrix m n K) :
    (Matrix.hadamard A B).rank ≤ A.rank * B.rank := by
  obtain ⟨U, V, hA⟩ := Matrix.exists_eq_mul_rank A
  obtain ⟨W, Z, hB⟩ := Matrix.exists_eq_mul_rank B
  let L : Matrix m (Fin A.rank × Fin B.rank) K :=
    Matrix.of fun i p => U i p.1 * W i p.2
  let R : Matrix (Fin A.rank × Fin B.rank) n K :=
    Matrix.of fun p j => V p.1 j * Z p.2 j
  have hfac : Matrix.hadamard A B = L * R := by
    ext i j
    have hAij : A i j = (U * V) i j := congrFun (congrFun hA i) j
    have hBij : B i j = (W * Z) i j := congrFun (congrFun hB i) j
    simp only [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.of_apply, L, R, hAij, hBij]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  calc
    (Matrix.hadamard A B).rank = (L * R).rank := congrArg Matrix.rank hfac
    _ ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card (Fin A.rank × Fin B.rank) := Matrix.rank_le_card_width L
    _ = A.rank * B.rank := by simp

/-- Iterated entrywise (Hadamard) product `⊙_{i ∈ s} A_i` of a finite family of matrices. -/
def hadamardProd {ι m n R : Type*} [CommMonoid R] (s : Finset ι) (A : ι → Matrix m n R) :
    Matrix m n R :=
  Matrix.of fun i j => ∏ k ∈ s, A k i j

/-- Entrywise evaluation of `hadamardProd`. -/
@[simp]
theorem hadamardProd_apply {ι m n R : Type*} [CommMonoid R] (s : Finset ι) (A : ι → Matrix m n R)
    (i : m) (j : n) :
    hadamardProd s A i j = ∏ k ∈ s, A k i j := by
  rfl

/-- Iterated Hadamard product over the empty set is the all-ones matrix. -/
theorem hadamardProd_empty {ι m n R : Type*} [CommMonoid R] (A : ι → Matrix m n R) :
    hadamardProd (∅ : Finset ι) A = Matrix.of (fun _ _ => (1 : R)) := by
  ext i j
  simp [hadamardProd]

/-- Inserting an element into `hadamardProd` multiplies entrywise via `Matrix.hadamard`. -/
theorem hadamardProd_insert {ι m n R : Type*} [DecidableEq ι] [CommMonoid R]
    {a : ι} {s : Finset ι} (ha : a ∉ s) (A : ι → Matrix m n R) :
    hadamardProd (insert a s) A = Matrix.hadamard (A a) (hadamardProd s A) := by
  ext i j
  simp [hadamardProd, Finset.prod_insert ha]

/-- The all-ones matrix over a field has rank at most `1`. -/
theorem rank_allOnes_le_one {m n K : Type*} [Fintype n] [Field K] :
    (Matrix.of (fun (_ : m) (_ : n) => (1 : K))).rank ≤ 1 := by
  let L : Matrix m (Fin 1) K := Matrix.of fun _ _ => 1
  let R : Matrix (Fin 1) n K := Matrix.of fun _ _ => 1
  have hfac : Matrix.of (fun (_ : m) (_ : n) => (1 : K)) = L * R := by
    ext i j
    simp [L, R, Matrix.mul_apply]
  calc
    (Matrix.of (fun (_ : m) (_ : n) => (1 : K))).rank = (L * R).rank :=
      congrArg Matrix.rank hfac
    _ ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card (Fin 1) := Matrix.rank_le_card_width L
    _ = 1 := Fintype.card_fin 1

/-- Rank bound for an iterated Hadamard product of matrices over a field:
`rk(⊙_{i ∈ s} A_i) ≤ ∏_{i ∈ s} rk(A_i)`. -/
theorem rank_hadamardProd_le {ι m n K : Type*} [Fintype n] [Field K]
    (s : Finset ι) (A : ι → Matrix m n K) :
    (hadamardProd s A).rank ≤ ∏ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [hadamardProd_empty, Finset.prod_empty]
    exact rank_allOnes_le_one
  | insert a s ha ih =>
    rw [hadamardProd_insert ha, Finset.prod_insert ha]
    exact (rank_hadamard_le (A a) (hadamardProd s A)).trans (Nat.mul_le_mul_left _ ih)

end CslibFrontier.Matrix
