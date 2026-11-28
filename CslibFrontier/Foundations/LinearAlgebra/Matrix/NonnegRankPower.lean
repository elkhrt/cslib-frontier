module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Entrywise Matrix Powers and Submultiplicativity of Nonnegative Rank

This module defines the entrywise (Hadamard) `k`-th power `hadamardPow M k` of a matrix and proves
that nonnegative rank is submultiplicative under entrywise powering:
`rank_+(M^{(k)}) ≤ rank_+(M)^k` over any ordered commutative semiring.

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.hadamardPow`: entrywise `k`-th power of a matrix.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.hasNonnegFactorization_hadamardPow`: lifting a
  width-`ρ` nonnegative factorization of `M` to a width-`(Fin k → ρ)` factorization of
  `hadamardPow M k`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.nonnegRank_hadamardPow_le`:
  `(hadamardPow M k).nonnegRank ≤ M.nonnegRank ^ k`.
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra.Matrix

open scoped BigOperators

/-- Entrywise (Hadamard) `k`-th power of a matrix `M`. -/
@[expose] def hadamardPow {R m n : Type*} [Monoid R] (M : Matrix m n R) (k : ℕ) : Matrix m n R :=
  Matrix.of fun i j => (M i j) ^ k

@[simp]
theorem hadamardPow_apply {R m n : Type*} [Monoid R] (M : Matrix m n R) (k : ℕ) (i : m) (j : n) :
    hadamardPow M k i j = (M i j) ^ k :=
  rfl

@[simp]
theorem hadamardPow_zero {R m n : Type*} [Monoid R] (M : Matrix m n R) :
    hadamardPow M 0 = Matrix.of fun _ _ => (1 : R) := by
  ext i j; simp

@[simp]
theorem hadamardPow_one {R m n : Type*} [Monoid R] (M : Matrix m n R) :
    hadamardPow M 1 = M := by
  ext i j; simp

section OrderedCommSemiring

variable {R m n : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- A nonnegative factorization of `M` of width `ρ` lifts to a nonnegative factorization of the
entrywise `k`-th power `hadamardPow M k` of width `Fin k → ρ`. -/
theorem hasNonnegFactorization_hadamardPow {M : Matrix m n R} {ρ : Type*} [Fintype ρ]
    (h : M.HasNonnegFactorization ρ) (k : ℕ) :
    (hadamardPow M k).HasNonnegFactorization (Fin k → ρ) := by
  classical
  obtain ⟨U, V, hU, hV, hUV⟩ := h
  refine ⟨Matrix.of fun i f => ∏ l : Fin k, U i (f l),
    Matrix.of fun f j => ∏ l : Fin k, V (f l) j,
    fun i f => by simp only [Matrix.of_apply]; exact Finset.prod_nonneg fun l _ => hU i (f l),
    fun f j => by simp only [Matrix.of_apply]; exact Finset.prod_nonneg fun l _ => hV (f l) j, ?_⟩
  ext i j
  rw [Matrix.mul_apply, hadamardPow_apply, ← hUV, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  calc ∑ f : Fin k → ρ, (∏ l : Fin k, U i (f l)) * ∏ l : Fin k, V (f l) j
      = ∑ f : Fin k → ρ, ∏ l : Fin k, (U i (f l) * V (f l) j) :=
        Finset.sum_congr rfl fun f _ => (Finset.prod_mul_distrib).symm
    _ = ∏ _l : Fin k, ∑ t : ρ, U i t * V t j := (Fintype.prod_sum fun _ t => U i t * V t j).symm
    _ = (∑ t : ρ, U i t * V t j) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Submultiplicativity of nonnegative rank under entrywise powers:
`(hadamardPow M k).nonnegRank ≤ M.nonnegRank ^ k`. -/
theorem nonnegRank_hadamardPow_le (M : Matrix m n R) (k : ℕ) :
    (hadamardPow M k).nonnegRank ≤ M.nonnegRank ^ k := by
  cases h : M.nonnegRank using ENat.recTopCoe with
  | top =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero]
      have h1 : (hadamardPow M 0).HasNonnegFactorization (Fin 1) := by
        refine ⟨Matrix.of fun _ _ => 1, Matrix.of fun _ _ => 1,
          fun _ _ => zero_le_one, fun _ _ => zero_le_one, ?_⟩
        ext i j
        simp [Matrix.mul_apply, hadamardPow]
      simpa using h1.nonnegRank_le
    · rw [ENat.top_pow hk.ne']
      exact le_top
  | coe r =>
    have hfac : M.HasNonnegFactorization (Fin r) := Matrix.nonnegRank_le_iff.mp h.le
    have hpow := (hasNonnegFactorization_hadamardPow hfac k).nonnegRank_le
    simpa [Fintype.card_fun, Fintype.card_fin] using hpow

end OrderedCommSemiring

end CslibFrontier.Foundations.LinearAlgebra.Matrix
