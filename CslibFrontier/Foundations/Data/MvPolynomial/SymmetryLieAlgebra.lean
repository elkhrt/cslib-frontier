/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate (algebraic complexity theory, polynomial symmetry groups and Lie algebras)

public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-!
# Symmetry Groups and Lie Algebras of Multivariate Polynomials

For a multivariate polynomial `f : MvPolynomial σ R` in finitely many variables indexed by `σ`:

* `polySymmetryGroup R f` is the subgroup `{A ∈ GL_σ(R) | f(A x) = f(x)}` of invertible linear
  variable changes preserving `f`.
* `polyDerivOp A` is the `R`-derivation `f ↦ ∑ i, (∑ j, A i j * X j) * ∂f/∂X_i` associated with
  a square matrix `A : Matrix σ σ R`.
* `polyLieAlgebra R f` is the `R`-submodule `{A : Matrix σ σ R | polyDerivOp A f = 0}`, which is
  closed under the matrix commutator `A * B - B * A` (`polyLieAlgebra_lie_mem`) and transforms by
  conjugation under invertible linear substitutions (`mem_polyLieAlgebra_linearSubst_iff`).
* `pderiv_via_univariate_interpolation` recovers partial derivatives along axis-aligned lines via
  univariate Lagrange interpolation from `d + 1` evaluations.
* `lieAlgebra_hitting_prob` bounds the fraction of points in `U^σ` where `polyDerivOp A f` vanishes
  for any `A ∉ polyLieAlgebra F f` via Schwartz–Zippel.
* `isHomogeneous_linearSubst` and `homog_affine_eq_implies_linear_eq` show that linear substitution
  preserves homogeneity and that any invertible affine equivalence between homogeneous degree-`n`
  polynomials reduces to a homogeneous linear equivalence by dropping the translation vector.
* `conj_diagonal_eq_diagonal_iff_monomial` shows that any invertible matrix conjugating a diagonal
  matrix with pairwise distinct diagonal entries to a diagonal matrix is a monomial matrix (the
  product of a permutation matrix and an invertible diagonal matrix).
-/

public section

open MvPolynomial Finset Equiv
open scoped Matrix NNReal

namespace CslibFrontier.Foundations.MvPolynomial

/-! ### Symmetry Group and Differential Operators -/

/-- The symmetry group `{A ∈ GL_σ(R) | f(A x) = f(x)}` of a multivariate polynomial `f`. -/
noncomputable def polySymmetryGroup (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    [DecidableEq σ] (f : MvPolynomial σ R) : Subgroup (Matrix.GeneralLinearGroup σ R) where
  carrier := {A | linearSubst (A : Matrix σ σ R) f = f}
  one_mem' := by simp [linearSubst_one]
  mul_mem' {A B} hA hB := by
    change linearSubst ((A * B : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R) f = f
    rw [Matrix.GeneralLinearGroup.coe_mul, ← linearSubst_linearSubst, hA, hB]
  inv_mem' {A} hA := by
    change linearSubst ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R) f = f
    calc linearSubst ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R) f
        = linearSubst ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R)
            (linearSubst (A : Matrix σ σ R) f) := by rw [hA]
      _ = linearSubst ((A : Matrix σ σ R) *
            ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R)) f :=
            linearSubst_linearSubst _ _ _
      _ = linearSubst 1 f := by
            have hmul : (A : Matrix σ σ R) *
                ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R) = 1 :=
              congrArg (fun M : Matrix.GeneralLinearGroup σ R => (M : Matrix σ σ R))
                (mul_inv_cancel A)
            rw [hmul]
      _ = f := linearSubst_one f

theorem mem_polySymmetryGroup_iff {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {f : MvPolynomial σ R} {A : Matrix.GeneralLinearGroup σ R} :
    A ∈ polySymmetryGroup R f ↔ linearSubst (A : Matrix σ σ R) f = f := Iff.rfl

/-- The `R`-derivation `f ↦ ∑ i, (∑ j, C (A i j) * X j) * ∂f/∂X_i` associated with a matrix
`A : Matrix σ σ R`. -/
noncomputable def polyDerivOp {R σ : Type*} [CommSemiring R] [Fintype σ]
    (A : Matrix σ σ R) : Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  MvPolynomial.mkDerivation R fun i => ∑ j, C (A i j) * X j

theorem polyDerivOp_X {R σ : Type*} [CommSemiring R] [Fintype σ]
    (A : Matrix σ σ R) (i : σ) :
    polyDerivOp A (X i) = ∑ j, C (A i j) * X j :=
  mkDerivation_X R (fun r => ∑ j, C (A r j) * X j) i

theorem polyDerivOp_apply {R σ : Type*} [CommSemiring R] [Fintype σ]
    (A : Matrix σ σ R) (f : MvPolynomial σ R) :
    polyDerivOp A f = ∑ i, (∑ j, C (A i j) * X j) * pderiv i f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    classical
    have hmatch : ∀ x : σ,
        (∑ j, C (A x j) * X j) * pderiv x (p * X k) =
        (if x = k then p * ∑ j, C (A x j) * X j else 0) +
          X k * ((∑ j, C (A x j) * X j) * pderiv x p) := by
      intro x
      rw [pderiv_mul, pderiv_X]
      by_cases hxk : x = k
      · subst hxk; simp [Pi.single_eq_same]; ring
      · simp [hxk]; ring
    have hrhs : ∑ x : σ, (∑ j, C (A x j) * X j) * pderiv x (p * X k) =
        ∑ x : σ, ((if x = k then p * ∑ j, C (A x j) * X j else 0) +
          X k * ((∑ j, C (A x j) * X j) * pderiv x p)) :=
      Finset.sum_congr rfl fun x _ => hmatch x
    rw [hrhs, Finset.sum_add_distrib, Finset.sum_ite_eq' univ k]
    simp only [Derivation.leibniz, polyDerivOp_X, smul_eq_mul, hp, Finset.mul_sum,
      mem_univ, ite_true]

theorem polyDerivOp_apply' {R σ : Type*} [CommSemiring R] [Fintype σ]
    (A : Matrix σ σ R) (f : MvPolynomial σ R) :
    polyDerivOp A f = ∑ i, ∑ j, C (A i j) * X j * pderiv i f := by
  rw [polyDerivOp_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _

theorem polyDerivOp_add {R σ : Type*} [CommSemiring R] [Fintype σ]
    (A B : Matrix σ σ R) (f : MvPolynomial σ R) :
    polyDerivOp (A + B) f = polyDerivOp A f + polyDerivOp B f := by
  simp only [polyDerivOp_apply', Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem polyDerivOp_smul {R σ : Type*} [CommSemiring R] [Fintype σ]
    (r : R) (A : Matrix σ σ R) (f : MvPolynomial σ R) :
    polyDerivOp (r • A) f = r • polyDerivOp A f := by
  simp only [polyDerivOp_apply', Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc,
    ← Finset.mul_sum, smul_eq_C_mul]

/-- Commutator identity for `polyDerivOp`. -/
theorem polyDerivOp_lie {R σ : Type*} [CommRing R] [Fintype σ]
    (A B : Matrix σ σ R) (f : MvPolynomial σ R) :
    polyDerivOp (A * B - B * A) f =
      polyDerivOp B (polyDerivOp A f) - polyDerivOp A (polyDerivOp B f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p k hp =>
    have hX : polyDerivOp (A * B - B * A) (X k) =
        polyDerivOp B (polyDerivOp A (X k)) - polyDerivOp A (polyDerivOp B (X k)) := by
      simp only [polyDerivOp_X, map_sum, Matrix.sub_apply, Matrix.mul_apply, map_sub,
        sub_mul, Finset.sum_sub_distrib]
      have hterm (M N : Matrix σ σ R) :
          ∑ x, (∑ j, C (M k j * N j x)) * X x =
            ∑ x, (polyDerivOp N) (C (M k x) * X x) := by
        have step (x : σ) :
            polyDerivOp N (C (M k x) * X x) = C (M k x) * ∑ j, C (N x j) * X j := by
          rw [Derivation.leibniz, ← algebraMap_eq, Derivation.map_algebraMap]
          simp [polyDerivOp_X]
        simp_rw [step, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [map_mul, mul_assoc]
      rw [hterm A B, hterm B A]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hp, hX]
    ring

/-! ### Lie Algebra of a Polynomial and Conjugacy -/

/-- The Lie algebra `{A : Matrix σ σ R | polyDerivOp A f = 0}` of a polynomial `f`, as an
`R`-submodule of `Matrix σ σ R`. -/
noncomputable def polyLieAlgebra (R : Type*) [CommRing R] {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ R) : Submodule R (Matrix σ σ R) where
  carrier := {A | polyDerivOp A f = 0}
  zero_mem' := by simp [polyDerivOp_apply']
  add_mem' {A B} hA hB := by
    change polyDerivOp (A + B) f = 0
    rw [polyDerivOp_add, hA, hB, add_zero]
  smul_mem' r {A} hA := by
    change polyDerivOp (r • A) f = 0
    rw [polyDerivOp_smul, hA, smul_zero]

theorem mem_polyLieAlgebra_iff {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {A : Matrix σ σ R} :
    A ∈ polyLieAlgebra R f ↔ polyDerivOp A f = 0 := Iff.rfl

/-- `polyLieAlgebra R f` is closed under the matrix commutator `A * B - B * A`. -/
theorem polyLieAlgebra_lie_mem {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ R} {A B : Matrix σ σ R}
    (hA : A ∈ polyLieAlgebra R f) (hB : B ∈ polyLieAlgebra R f) :
    A * B - B * A ∈ polyLieAlgebra R f := by
  rw [mem_polyLieAlgebra_iff, polyDerivOp_lie, mem_polyLieAlgebra_iff.1 hA,
    mem_polyLieAlgebra_iff.1 hB, map_zero, map_zero, sub_zero]

/-- Chain-rule identity connecting `polyDerivOp B (linearSubst A f)` and
`linearSubst A (polyDerivOp (A * B * A⁻¹) f)`. -/
theorem polyDerivOp_linearSubst {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (A : Matrix.GeneralLinearGroup σ R) (B : Matrix σ σ R) (f : MvPolynomial σ R) :
    polyDerivOp B (linearSubst (A : Matrix σ σ R) f) =
      linearSubst (A : Matrix σ σ R)
        (polyDerivOp ((A : Matrix σ σ R) * B *
          ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R)) f) := by
  let A₀ : Matrix σ σ R := (A : Matrix σ σ R)
  let A₁ : Matrix σ σ R := ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R)
  have hA10 : A₁ * A₀ = 1 :=
    congrArg (fun M : Matrix.GeneralLinearGroup σ R => (M : Matrix σ σ R)) (inv_mul_cancel A)
  rw [polyDerivOp_apply', polyDerivOp_apply', map_sum]
  simp_rw [pderiv_linearSubst, smul_eq_C_mul]
  have hLHS : ∑ i, ∑ j, C (B i j) * X j * ∑ k, C (A₀ k i) * linearSubst A₀ (pderiv k f) =
      ∑ k, (∑ j, C ((A₀ * B) k j) * X j) * linearSubst A₀ (pderiv k f) := by
    simp_rw [Finset.mul_sum]
    have hs1 : ∑ i, ∑ j, ∑ k, C (B i j) * X j * (C (A₀ k i) * linearSubst A₀ (pderiv k f)) =
        ∑ k, ∑ j, ∑ i, C (A₀ k i * B i j) * X j * linearSubst A₀ (pderiv k f) := by
      have hswap1 :
          ∑ i, ∑ j, ∑ k, C (B i j) * X j * (C (A₀ k i) * linearSubst A₀ (pderiv k f)) =
            ∑ i, ∑ k, ∑ j, C (B i j) * X j * (C (A₀ k i) * linearSubst A₀ (pderiv k f)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [hswap1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]; ring
    rw [hs1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
  have hRHS : ∑ k, linearSubst A₀ (∑ m, C ((A₀ * B * A₁) k m) * X m * pderiv k f) =
      ∑ k, (∑ j, C ((A₀ * B) k j) * X j) * linearSubst A₀ (pderiv k f) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    simp_rw [map_mul, linearSubst, aeval_C, aeval_X, algebraMap_eq]
    rw [← Finset.sum_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcoeff : ∑ m, C ((A₀ * B * A₁) k m) * (C (A₀ m j) * X j) =
        C ((A₀ * B) k j) * X j := by
      have hmul : ∑ m, (A₀ * B * A₁) k m * A₀ m j = (A₀ * B) k j := by
        rw [← Matrix.mul_apply, Matrix.mul_assoc, hA10, Matrix.mul_one]
      rw [← hmul, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by rw [map_mul]; ring
    exact hcoeff
  exact hLHS.trans hRHS.symm

/-- Conjugacy of polynomial Lie algebras under invertible linear variable changes. -/
theorem mem_polyLieAlgebra_linearSubst_iff {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ R) (A : Matrix.GeneralLinearGroup σ R) (B : Matrix σ σ R) :
    B ∈ polyLieAlgebra R (linearSubst (A : Matrix σ σ R) f) ↔
      (A : Matrix σ σ R) * B * ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R) ∈
        polyLieAlgebra R f := by
  rw [mem_polyLieAlgebra_iff, polyDerivOp_linearSubst, mem_polyLieAlgebra_iff]
  have hunit : IsUnit (A : Matrix σ σ R).det := A.det.isUnit
  have hinj := linearSubst_injective hunit
  exact ⟨fun h => hinj (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

/-- Set-level conjugacy: `B ∈ polyLieAlgebra R (linearSubst A f)` iff `B = A⁻¹ * M * A` for some
`M ∈ polyLieAlgebra R f`. -/
theorem mem_polyLieAlgebra_linearSubst_iff_conj {R σ : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (f : MvPolynomial σ R) (A : Matrix.GeneralLinearGroup σ R)
    (B : Matrix σ σ R) :
    B ∈ polyLieAlgebra R (linearSubst (A : Matrix σ σ R) f) ↔
      ∃ M ∈ polyLieAlgebra R f,
        B = ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R) * M * (A : Matrix σ σ R) := by
  let A₀ : Matrix σ σ R := (A : Matrix σ σ R)
  let A₁ : Matrix σ σ R := ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R)
  have hA01 : A₀ * A₁ = 1 :=
    congrArg (fun M : Matrix.GeneralLinearGroup σ R => (M : Matrix σ σ R)) (mul_inv_cancel A)
  have hA10 : A₁ * A₀ = 1 :=
    congrArg (fun M : Matrix.GeneralLinearGroup σ R => (M : Matrix σ σ R)) (inv_mul_cancel A)
  rw [mem_polyLieAlgebra_linearSubst_iff]
  constructor
  · intro h
    refine ⟨A₀ * B * A₁, h, ?_⟩
    change B = A₁ * (A₀ * B * A₁) * A₀
    have hassoc : A₁ * (A₀ * B * A₁) * A₀ = (A₁ * A₀) * B * (A₁ * A₀) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hA10, Matrix.one_mul, Matrix.mul_one]
  · rintro ⟨M, hM, rfl⟩
    change A₀ * (A₁ * M * A₀) * A₁ ∈ polyLieAlgebra R f
    have hconj : A₀ * (A₁ * M * A₀) * A₁ = M := by
      have hassoc : A₀ * (A₁ * M * A₀) * A₁ = (A₀ * A₁) * M * (A₀ * A₁) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, hA01, Matrix.one_mul, Matrix.mul_one]
    rwa [hconj]

/-! ### Univariate Interpolation of Partial Derivatives and Hitting Probability -/

/-- Univariate restriction of `f : MvPolynomial σ R` along the axis-aligned line
`t ↦ Function.update x e t`. -/
noncomputable def restrictLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (f : MvPolynomial σ R) (x : σ → R) (e : σ) : Polynomial R :=
  MvPolynomial.aeval (Function.update (fun s => Polynomial.C (x s)) e Polynomial.X) f

theorem restrictLine_eval {R σ : Type*} [CommRing R] [DecidableEq σ]
    (f : MvPolynomial σ R) (x : σ → R) (e : σ) (t : R) :
    Polynomial.eval t (restrictLine f x e) = MvPolynomial.eval (Function.update x e t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [restrictLine]
  | add p q hp hq =>
    rw [restrictLine, map_add, Polynomial.eval_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p s ih =>
    unfold restrictLine at ih ⊢
    rw [map_mul, aeval_X, Polynomial.eval_mul, ih, map_mul, eval_X]
    by_cases hs : s = e
    · subst hs; simp [Function.update_self]
    · simp [Function.update_of_ne hs]

theorem restrictLine_natDegree_le {R σ : Type*} [CommRing R] [DecidableEq σ]
    (f : MvPolynomial σ R) (x : σ → R) (e : σ) :
    (restrictLine f x e).natDegree ≤ f.totalDegree := by
  unfold restrictLine
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  simp only [Polynomial.algebraMap_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hc : (Polynomial.C (f.coeff m)).natDegree = 0 := Polynomial.natDegree_C _
  rw [hc, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∀ s ∈ m.support,
      ((Function.update (fun s => Polynomial.C (x s)) e Polynomial.X) s ^ m s).natDegree ≤
        m s := by
    intro s _
    refine (Polynomial.natDegree_pow_le).trans ?_
    by_cases hs : s = e
    · subst hs
      rw [Function.update_self]
      exact (Nat.mul_le_mul_left _ Polynomial.natDegree_X_le).trans (mul_one _).le
    · simp [Function.update_of_ne hs]
  exact (Finset.sum_le_sum hterm).trans (MvPolynomial.le_totalDegree hm)

theorem restrictLine_derivative_eval {R σ : Type*} [CommRing R] [DecidableEq σ]
    (f : MvPolynomial σ R) (x : σ → R) (e : σ) :
    Polynomial.eval (x e) (Polynomial.derivative (restrictLine f x e)) =
      MvPolynomial.eval x (pderiv e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [restrictLine]
  | add p q hp hq =>
    rw [restrictLine, map_add, Polynomial.derivative_add, Polynomial.eval_add, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p s ih =>
    unfold restrictLine at ih ⊢
    rw [map_mul, aeval_X, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, pderiv_X]
    have hpt : (Function.update (fun j => Polynomial.C (x j)) e Polynomial.X s).eval (x e) =
        x s := by
      by_cases hs : s = e
      · subst hs; simp [Function.update_self]
      · simp [Function.update_of_ne hs]
    have hlin : Polynomial.eval (x e)
        (MvPolynomial.aeval (Function.update (fun j => Polynomial.C (x j)) e Polynomial.X) p) =
        MvPolynomial.eval x p := by
      have h1 := restrictLine_eval p x e (x e)
      unfold restrictLine at h1
      rwa [Function.update_eq_self] at h1
    rw [hpt, hlin]
    by_cases hs : s = e
    · subst hs; simp; ring
    · simp [hs, mul_comm]

/-- Recovering `∂f/∂X_e (x)` from `d + 1` evaluations of `f` along `t ↦ Function.update x e t` via
univariate Lagrange interpolation. -/
theorem pderiv_via_univariate_interpolation {F σ : Type*} [Field F] [DecidableEq σ]
    {d : ℕ} {f : MvPolynomial σ F} (hd : f.totalDegree ≤ d)
    (x : σ → F) (e : σ) (pts : Fin (d + 1) → F) (hpts : Function.Injective pts) :
    Polynomial.eval (x e) (Polynomial.derivative (Lagrange.interpolate Finset.univ pts
        (fun j => MvPolynomial.eval (Function.update x e (pts j)) f))) =
      MvPolynomial.eval x (pderiv e f) := by
  have hdeg : (restrictLine f x e).degree <
      ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hlt_deg : (restrictLine f x e).natDegree < d + 1 :=
      lt_of_le_of_lt (restrictLine_natDegree_le f x e) (Nat.lt_succ_of_le hd)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.2 hlt_deg)
  have hinterp :
      restrictLine f x e =
        Lagrange.interpolate Finset.univ pts
          (fun j => MvPolynomial.eval (Function.update x e (pts j)) f) :=
    Lagrange.eq_interpolate_of_eval_eq _ hpts.injOn hdeg fun j _ =>
      restrictLine_eval f x e (pts j)
  rw [← hinterp, restrictLine_derivative_eval]

/-- `polyDerivOp A f` has total degree at most `f.totalDegree`. -/
theorem totalDegree_polyDerivOp_le {R σ : Type*} [CommRing R] [Fintype σ]
    (A : Matrix σ σ R) (f : MvPolynomial σ R) :
    (polyDerivOp A f).totalDegree ≤ f.totalDegree := by
  classical
  rw [polyDerivOp_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  have hsum : (∑ j : σ, C (A i j) * X j : MvPolynomial σ R).totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    rcases subsingleton_or_nontrivial R with _ | _
    · simp [Subsingleton.elim (X j : MvPolynomial σ R) 0]
    · exact (MvPolynomial.totalDegree_X j).le
  by_cases h0 : pderiv i f = 0
  · simp [h0]
  · have hp : (pderiv i f).totalDegree + 1 ≤ f.totalDegree := by
      have hm : ∀ m ∈ (pderiv i f).support,
          Finsupp.sum m (fun _ k => k) + 1 ≤ f.totalDegree := by
        intro m hm
        have hcoeff : (pderiv i f).coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
        rw [MvPolynomial.coeff_pderiv] at hcoeff
        have hf : (m + Finsupp.single i 1) ∈ f.support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0'
          apply hcoeff
          simp [h0']
        have hle := MvPolynomial.le_totalDegree hf
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
          at hle
        exact hle
      have hdeg : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
        rw [MvPolynomial.totalDegree]
        exact Finset.sup_le fun m hm' => by have := hm m hm'; omega
      by_cases hf0 : f.totalDegree = 0
      · exfalso
        obtain ⟨m, hm'⟩ := MvPolynomial.support_nonempty.2 h0
        have := hm m hm'
        omega
      · omega
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have := add_le_add hsum hp
    omega

/-- For `A ∉ polyLieAlgebra F f` and `f.totalDegree ≤ d`, `polyDerivOp A f` vanishes on at most a
`d / |U|` fraction of `U^σ`. -/
theorem lieAlgebra_hitting_prob {F σ : Type*} [Field F] [DecidableEq F] [Fintype σ]
    [DecidableEq σ] {d : ℕ} {f : MvPolynomial σ F} (hd : f.totalDegree ≤ d) (U : Finset F)
    {A : Matrix σ σ F} (hA : A ∉ polyLieAlgebra F f) :
    (#(Finset.univ.filter fun x : σ → U =>
        MvPolynomial.eval (fun e => (x e : F)) (polyDerivOp A f) = 0) : ℚ≥0) /
      ((U.card : ℚ≥0) ^ Fintype.card σ) ≤ (d : ℚ≥0) / (U.card : ℚ≥0) := by
  have hnz : polyDerivOp A f ≠ 0 := fun h0 => hA (mem_polyLieAlgebra_iff.2 h0)
  have hdeg : (polyDerivOp A f).totalDegree ≤ d := (totalDegree_polyDerivOp_le A f).trans hd
  have hsz := MvPolynomial.schwartz_zippel_totalDegree_fintype hnz U
  have hcard_le :
      #(Finset.univ.filter fun x : σ → U =>
          MvPolynomial.eval (fun e => (x e : F)) (polyDerivOp A f) = 0) ≤
        #{x ∈ Fintype.piFinset (fun _ : σ => U) |
          MvPolynomial.eval x (polyDerivOp A f) = 0} := by
    refine Finset.card_le_card_of_injOn (fun (x : σ → U) (e : σ) => (x e : F))
      (fun x hx => by
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
        exact ⟨fun e => (x e).2, hx.2⟩)
      (fun x₁ _ x₂ _ hEq => by funext e; exact Subtype.ext (congrFun hEq e))
  calc (#(Finset.univ.filter fun x : σ → U =>
          MvPolynomial.eval (fun e => (x e : F)) (polyDerivOp A f) = 0) : ℚ≥0) /
        ((U.card : ℚ≥0) ^ Fintype.card σ)
      ≤ (#{x ∈ Fintype.piFinset (fun _ : σ => U) |
          MvPolynomial.eval x (polyDerivOp A f) = 0} : ℚ≥0) /
        ((U.card : ℚ≥0) ^ Fintype.card σ) := by gcongr
    _ ≤ ((polyDerivOp A f).totalDegree : ℚ≥0) / (U.card : ℚ≥0) := hsz
    _ ≤ (d : ℚ≥0) / (U.card : ℚ≥0) := by gcongr

/-! ### Homogeneity Preservation and Affine-to-Linear Reduction -/

private theorem isHomogeneous_eval₂_linear {R σ τ : Type*} [CommSemiring R]
    (L : σ → MvPolynomial τ R) (hL : ∀ i, (L i).IsHomogeneous 1)
    {n : ℕ} {f : MvPolynomial σ R} (hf : f.IsHomogeneous n) :
    (MvPolynomial.eval₂ MvPolynomial.C L f).IsHomogeneous n := by
  change (MvPolynomial.eval₂Hom MvPolynomial.C L f).IsHomogeneous n
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, MvPolynomial.eval₂Hom_C]
  have hd_deg : ∑ i ∈ d.support, d i = n := by
    have := hf (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  have hprod : (MvPolynomial.eval₂Hom MvPolynomial.C L (∏ i ∈ d.support, X i ^ d i)).IsHomogeneous
      n := by
    rw [map_prod]
    have h1 := MvPolynomial.IsHomogeneous.prod d.support
      (fun i => MvPolynomial.eval₂Hom MvPolynomial.C L (X i ^ d i)) (fun i => d i) fun i _ => by
      rw [map_pow, MvPolynomial.eval₂Hom_X']
      simpa [mul_one] using (hL i).pow (d i)
    rwa [hd_deg] at h1
  simpa only [zero_add] using (@MvPolynomial.isHomogeneous_C τ R _ (f.coeff d)).mul hprod

/-- Linear substitution preserves homogeneity of degree `n` over any commutative ring. -/
theorem isHomogeneous_linearSubst {R σ : Type*} [CommRing R] [Fintype σ]
    (M : Matrix σ σ R) {n : ℕ} {f : MvPolynomial σ R} (hf : f.IsHomogeneous n) :
    (linearSubst M f).IsHomogeneous n := by
  rw [linearSubst, MvPolynomial.aeval_def]
  refine isHomogeneous_eval₂_linear _ (fun i => ?_) hf
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
    simpa using (@MvPolynomial.isHomogeneous_C σ R _ (M i j)).mul
      (MvPolynomial.isHomogeneous_X R j)

private theorem coeff_mul_of_natDegree_le {S : Type*} [CommSemiring S]
    {p q : Polynomial S} {d₁ d₂ : ℕ} (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · rintro ⟨x, y⟩ hxy hne
    have hsum : x + y = d₁ + d₂ := Finset.mem_antidiagonal.1 hxy
    have hgt : d₁ < x ∨ d₂ < y := by
      by_contra hle
      push Not at hle
      exact hne (Prod.ext (by omega) (by omega))
    rcases hgt with hx | hy
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hx), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hy), mul_zero]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.2 rfl)

private theorem natDegree_and_coeff_C_mul_X_add_C_pow {S : Type*} [CommSemiring S]
    (a b : S) (k : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k).natDegree ≤ k ∧
      ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k).coeff k = a ^ k := by
  have h1_deg : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_mul_le).trans
        (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le))
      (by simp))
  have h1_coeff : (Polynomial.C a * Polynomial.X + Polynomial.C b).coeff 1 = a := by simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine ⟨(Polynomial.natDegree_mul_le).trans (add_le_add ih.1 h1_deg), ?_⟩
    rw [coeff_mul_of_natDegree_le ih.1 h1_deg, ih.2, h1_coeff]

private theorem eval₂_shift_top_coeff {R σ : Type*} [CommRing R]
    (b : σ → R) {n : ℕ} {g : MvPolynomial σ R} (hg : g.IsHomogeneous n) :
    let Φ : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (fun i => Polynomial.C (X i) * Polynomial.X)
    (Φ (aeval (fun i => X i + C (b i)) g)).coeff n = g := by
  intro Φ
  let Ψ : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
    Φ.comp (aeval (fun i => X i + C (b i))).toRingHom
  have hΨ_on : ∀ p : MvPolynomial σ R, Φ (aeval (fun i => X i + C (b i)) p) = Ψ p := fun _ => rfl
  rw [hΨ_on]
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_deg : ∑ i ∈ d.support, d i = n := by
    have := hg (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  have hmon : Ψ (monomial d (g.coeff d)) =
      Polynomial.C (C (g.coeff d)) *
        ∏ i ∈ d.support, (Polynomial.C (X i) * Polynomial.X + Polynomial.C (C (b i))) ^ d i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
    have hC : Ψ (C (g.coeff d)) = Polynomial.C (C (g.coeff d)) := by
      simp [Ψ, Φ, MvPolynomial.algebraMap_eq]
    rw [hC]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    simp [Ψ, Φ]
  have hprod_spec : ∀ s : Finset σ,
      (∏ i ∈ s, (Polynomial.C (X i) * Polynomial.X + Polynomial.C (C (b i))) ^ d i).natDegree ≤
        ∑ i ∈ s, d i ∧
      (∏ i ∈ s, (Polynomial.C (X i) * Polynomial.X + Polynomial.C (C (b i))) ^ d i).coeff
        (∑ i ∈ s, d i) = ∏ i ∈ s, (X i : MvPolynomial σ R) ^ d i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      have hterm := natDegree_and_coeff_C_mul_X_add_C_pow (X a : MvPolynomial σ R) (C (b a)) (d a)
      refine ⟨(Polynomial.natDegree_mul_le).trans (add_le_add hterm.1 ih.1), ?_⟩
      rw [coeff_mul_of_natDegree_le hterm.1 ih.1, hterm.2, ih.2]
  have hp := hprod_spec d.support
  rw [hmon, Polynomial.coeff_C_mul, ← hd_deg, hp.2, MvPolynomial.monomial_eq, Finsupp.prod]

private theorem coeff_phi_of_isHomogeneous {R σ : Type*} [CommRing R]
    {n : ℕ} {f : MvPolynomial σ R} (hf : f.IsHomogeneous n) :
    let Φ : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (fun i => Polynomial.C (X i) * Polynomial.X)
    (Φ f).coeff n = f := by
  have h0 : aeval (R := R) (fun i : σ => (X i : MvPolynomial σ R) + C ((0 : σ → R) i)) f = f := by
    have hfun : (fun i : σ => (X i : MvPolynomial σ R) + C ((0 : σ → R) i)) = X := by
      ext i; simp
    rw [hfun]
    exact MvPolynomial.aeval_X_left_apply f
  have hev := eval₂_shift_top_coeff (R := R) (σ := σ) 0 hf
  dsimp only at hev ⊢
  rwa [h0] at hev

/-- Invertible affine equivalence between homogeneous degree-`n` polynomials reduces to homogeneous
linear equivalence with the same invertible matrix `A`. -/
theorem homog_affine_eq_implies_linear_eq {R σ : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] {n : ℕ} {f g : MvPolynomial σ R} (hf : f.IsHomogeneous n)
    (hg : g.IsHomogeneous n) (A : Matrix.GeneralLinearGroup σ R) (b : σ → R)
    (haff : aeval (fun i => ∑ j, C ((A : Matrix σ σ R) i j) * X j + C (b i)) g = f) :
    linearSubst (A : Matrix σ σ R) g = f := by
  have hcomp : linearSubst (A : Matrix σ σ R) (aeval (fun i => X i + C (b i)) g) = f := by
    have hL : (linearSubst (A : Matrix σ σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R).comp
        (aeval (R := R) (fun i => X i + C (b i))) =
        aeval (R := R) (fun i => ∑ j, C ((A : Matrix σ σ R) i j) * X j + C (b i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [linearSubst]
    have h1 : linearSubst (A : Matrix σ σ R) (aeval (fun i => X i + C (b i)) g) =
        aeval (fun i => ∑ j, C ((A : Matrix σ σ R) i j) * X j + C (b i)) g :=
      congrArg (fun φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R => φ g) hL
    exact h1.trans haff
  have hshift := congrArg
    (linearSubst ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R)) hcomp
  have hA1 : (A : Matrix σ σ R) * ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [linearSubst_linearSubst, hA1, linearSubst_one] at hshift
  have hPhi1 := congrArg (fun p : MvPolynomial σ R =>
    (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun i => Polynomial.C (X i) * Polynomial.X) p).coeff n) hshift
  rw [eval₂_shift_top_coeff b hg, coeff_phi_of_isHomogeneous (isHomogeneous_linearSubst _ hf)]
    at hPhi1
  have hlin := congrArg (linearSubst (A : Matrix σ σ R)) hPhi1
  have hA2 : ((A⁻¹ : Matrix.GeneralLinearGroup σ R) : Matrix σ σ R) * (A : Matrix σ σ R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [linearSubst_linearSubst, hA2, linearSubst_one] at hlin
  exact hlin

/-! ### Monomial Conjugators of Distinct-Eigenvalue Diagonal Matrices -/

/-- Any invertible matrix `M ∈ GL_σ(F)` conjugating a diagonal matrix with pairwise distinct
diagonal entries to a diagonal matrix factors as `τ.permMatrix F * Matrix.diagonal (fun i => s i)`
for a permutation `τ : Perm σ` and unit scaling `s : σ → Fˣ`. -/
theorem conj_diagonal_eq_diagonal_iff_monomial {F σ : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (M : Matrix.GeneralLinearGroup σ F) {d d' : σ → F}
    (hd : Function.Injective d)
    (hconj : (M : Matrix σ σ F) * Matrix.diagonal d * ((M⁻¹ : Matrix.GeneralLinearGroup σ F) :
      Matrix σ σ F) = Matrix.diagonal d') :
    ∃ (τ : Perm σ) (s : σ → Fˣ),
      (M : Matrix σ σ F) = τ.permMatrix F * Matrix.diagonal (fun i => (s i : F)) := by
  have hmul : (M : Matrix σ σ F) * Matrix.diagonal d =
      Matrix.diagonal d' * (M : Matrix σ σ F) := by
    calc (M : Matrix σ σ F) * Matrix.diagonal d
        = ((M : Matrix σ σ F) * Matrix.diagonal d *
            ((M⁻¹ : Matrix.GeneralLinearGroup σ F) : Matrix σ σ F)) *
            (M : Matrix σ σ F) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc]
          have hinv : ((M⁻¹ : Matrix.GeneralLinearGroup σ F) : Matrix σ σ F) *
              (M : Matrix σ σ F) = 1 := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
          rw [hinv, Matrix.mul_one]
      _ = Matrix.diagonal d' * (M : Matrix σ σ F) := by rw [hconj]
  have hentry : ∀ i j : σ, (M : Matrix σ σ F) i j * (d j - d' i) = 0 := by
    intro i j
    have h := congrFun (congrFun hmul i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    calc (M : Matrix σ σ F) i j * (d j - d' i)
        = (M : Matrix σ σ F) i j * d j - d' i * (M : Matrix σ σ F) i j := by ring
      _ = 0 := sub_eq_zero.2 h
  have hrow_ne : ∀ i : σ, ∃ j : σ, (M : Matrix σ σ F) i j ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    have hinv : (M : Matrix σ σ F) *
        ((M⁻¹ : Matrix.GeneralLinearGroup σ F) : Matrix σ σ F) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 := congrFun (congrFun hinv i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hsum0 : ∑ k : σ, (M : Matrix σ σ F) i k *
        ((M⁻¹ : Matrix.GeneralLinearGroup σ F) : Matrix σ σ F) k i = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hall k]
    rw [hsum0] at h1
    exact zero_ne_one h1
  have hcol_ne : ∀ j : σ, ∃ i : σ, (M : Matrix σ σ F) i j ≠ 0 := by
    intro j
    by_contra hall
    push Not at hall
    have hinv : ((M⁻¹ : Matrix.GeneralLinearGroup σ F) : Matrix σ σ F) *
        (M : Matrix σ σ F) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1 := congrFun (congrFun hinv j) j
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hsum0 : ∑ k : σ, ((M⁻¹ : Matrix.GeneralLinearGroup σ F) : Matrix σ σ F) j k *
        (M : Matrix σ σ F) k j = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [hall k]
    rw [hsum0] at h1
    exact zero_ne_one h1
  have hrow_uniq : ∀ i j₁ j₂ : σ,
      (M : Matrix σ σ F) i j₁ ≠ 0 → (M : Matrix σ σ F) i j₂ ≠ 0 → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    have e1 : d j₁ - d' i = 0 := (mul_eq_zero.1 (hentry i j₁)).resolve_left h1
    have e2 : d j₂ - d' i = 0 := (mul_eq_zero.1 (hentry i j₂)).resolve_left h2
    exact hd ((sub_eq_zero.1 e1).trans (sub_eq_zero.1 e2).symm)
  let f : σ → σ := fun i => Classical.choose (hrow_ne i)
  have hf_ne : ∀ i : σ, (M : Matrix σ σ F) i (f i) ≠ 0 := fun i =>
    Classical.choose_spec (hrow_ne i)
  have hzero_ne : ∀ i j : σ, j ≠ f i → (M : Matrix σ σ F) i j = 0 := by
    intro i j hne
    by_contra hnz
    exact hne (hrow_uniq i j (f i) hnz (hf_ne i))
  have hf_surj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := hcol_ne j
    exact ⟨i, (hrow_uniq i j (f i) hi (hf_ne i)).symm⟩
  let τ : Perm σ := Equiv.ofBijective f ((Finite.surjective_iff_bijective).1 hf_surj)
  let s : σ → Fˣ := fun j => Units.mk0 ((M : Matrix σ σ F) (τ.symm j) j) (by
    have hτ : τ (τ.symm j) = j := τ.apply_symm_apply j
    have hf : f (τ.symm j) = j := hτ
    simpa [hf] using hf_ne (τ.symm j))
  refine ⟨τ, s, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply]
  by_cases hτ : τ i = j
  · subst hτ
    simp only [Pi.single_eq_same, one_mul, s, Units.val_mk0, Equiv.symm_apply_apply]
  · simp only [Pi.single_eq_of_ne (Ne.symm hτ), zero_mul]
    exact hzero_ne i j (Ne.symm hτ)

end CslibFrontier.Foundations.MvPolynomial
