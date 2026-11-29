/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Lie Algebra of Multivariate Polynomials and the Determinant

For an `m`-variate polynomial `f ∈ R[x]`, its *Lie algebra* `polyLieAlgebra f` consists of all
matrices `B ∈ M_m(R)` whose associated first-order linear derivation
`lieDeriv B f = ∑_{i, j} B_{i, j} x_j ∂f/∂x_i` annihilates `f`. Equivalently, `polyLieAlgebra f`
is the infinitesimal stabilizer of `f` under the linear change-of-variables action `x ↦ A · x` of
`GL(m, R)`.

This module develops the core theory of polynomial Lie algebras and computes the Lie algebra of the
`n × n` generic determinant polynomial `detPoly F n`:

- Linear substitutions `linearSubst` and equivalence `PolyEquiv`, with conjugation equivariance
  `polyLieAlgebra_linearSubst`: `g_{f(A · x)} = A⁻¹ · g_f · A`.
- The traceless Kronecker Lie subalgebras `LCol` (`I_n ⊗ sl_n`) and `LRow` (`sl_n ⊗ I_n`) and their
  dimensions `n^2 - 1`.
- Exact direct-sum characterization `polyLieAlgebra_detPoly_eq_sup`: over any field `F` with
  `n ≥ 2` and `char(F) ∤ n`, `polyLieAlgebra (detPoly F n) = LRow F n ⊔ LCol F n` with trivial
  intersection and `Module.finrank F (polyLieAlgebra (detPoly F n)) = 2 * (n * n - 1)`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.linearSubst`: linear substitution `g(A · x)`.
* `CslibFrontier.Computability.Circuit.Arithmetic.PolyEquiv`: `GL`-equivalence of polynomials.
* `CslibFrontier.Computability.Circuit.Arithmetic.detPoly`: the `n × n` determinant polynomial.
* `CslibFrontier.Computability.Circuit.Arithmetic.LCol`,
  `CslibFrontier.Computability.Circuit.Arithmetic.LRow`: traceless Kronecker Lie subalgebras.
* `CslibFrontier.Computability.Circuit.Arithmetic.lieDeriv`,
  `CslibFrontier.Computability.Circuit.Arithmetic.polyLieAlgebra`: the Lie algebra of a polynomial.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.polyLieAlgebra_linearSubst`: conjugation
  equivariance of the polynomial Lie algebra under invertible linear substitutions.
* `CslibFrontier.Computability.Circuit.Arithmetic.disjoint_LRow_LCol`: trivial intersection of
  `LRow F n` and `LCol F n` when `char(F) ∤ n`.
* `CslibFrontier.Computability.Circuit.Arithmetic.polyLieAlgebra_detPoly_eq_sup`:
  `g_{Det_n} = LRow ⊔ LCol` when `n ≥ 2` and `char(F) ∤ n`.
* `CslibFrontier.Computability.Circuit.Arithmetic.polyLieAlgebra_detEquiv_eq_sup`: conjugated
  decomposition for polynomials equivalent to `Det_n`.
* `CslibFrontier.Computability.Circuit.Arithmetic.finrank_polyLieAlgebra_detPoly`: dimension
  `2 * (n * n - 1)` of `g_{Det_n}`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Matrix MvPolynomial

open scoped Kronecker

attribute [local instance 100] LieRing.ofAssociativeRing

section LinearSubst

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- Linear substitution of variables `x ↦ A *ᵥ x` on multivariate polynomials. -/
noncomputable def linearSubst (A : Matrix ι ι R) : MvPolynomial ι R →ₐ[R] MvPolynomial ι R :=
  MvPolynomial.aeval fun i => ∑ j : ι, MvPolynomial.C (A i j) * MvPolynomial.X j

@[simp]
theorem linearSubst_X (A : Matrix ι ι R) (i : ι) :
    linearSubst A (MvPolynomial.X i) = ∑ j : ι, MvPolynomial.C (A i j) * MvPolynomial.X j :=
  MvPolynomial.aeval_X _ i

theorem linearSubst_C (A : Matrix ι ι R) (r : R) :
    linearSubst A (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

theorem linearSubst_one [DecidableEq ι] (g : MvPolynomial ι R) :
    linearSubst (1 : Matrix ι ι R) g = g := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp, Matrix.one_apply]

theorem linearSubst_comp (A B : Matrix ι ι R) (g : MvPolynomial ι R) :
    linearSubst B (linearSubst A g) = linearSubst (A * B) g := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, linearSubst_X, map_sum, linearSubst_C]
    congr 1
    calc
      ∑ k : ι, MvPolynomial.C (A i k) * ∑ j : ι, MvPolynomial.C (B k j) * MvPolynomial.X j
          = ∑ k : ι, ∑ j : ι, MvPolynomial.C (A i k * B k j) * MvPolynomial.X j :=
            Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
                rw [← mul_assoc, ← map_mul]
      _ = ∑ j : ι, ∑ k : ι, MvPolynomial.C (A i k * B k j) * MvPolynomial.X j := Finset.sum_comm
      _ = ∑ j : ι, MvPolynomial.C ((A * B) i j) * MvPolynomial.X j :=
            Finset.sum_congr rfl fun j _ => by
              rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]

/-- Two multivariate polynomials `f` and `g` are equivalent over `R` if there exists an
invertible matrix `A ∈ GL(ι, R)` such that `f(x) = g(A · x)`. -/
def PolyEquiv [DecidableEq ι] (f g : MvPolynomial ι R) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup ι R, f = linearSubst A.val g

/-- `linearSubst A` as an `R`-algebra equivalence for `A ∈ GL(ι, R)`. -/
noncomputable def linearSubstEquiv [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι R) :
    MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R :=
  AlgEquiv.ofAlgHom (linearSubst A.val) (linearSubst A⁻¹.val)
    (MvPolynomial.algHom_ext fun i => by
      change linearSubst A.val (linearSubst A⁻¹.val (MvPolynomial.X i)) = MvPolynomial.X i
      rw [linearSubst_comp]; simp [Matrix.one_apply])
    (MvPolynomial.algHom_ext fun i => by
      change linearSubst A⁻¹.val (linearSubst A.val (MvPolynomial.X i)) = MvPolynomial.X i
      rw [linearSubst_comp]; simp [Matrix.one_apply])

@[simp]
theorem linearSubstEquiv_apply [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι R)
    (g : MvPolynomial ι R) : linearSubstEquiv A g = linearSubst A.val g := by rfl

end LinearSubst

section DeterminantPoly

variable (R : Type*) [CommRing R]

/-- The `n × n` determinant polynomial `Det_n(x) = det(X)` in variables indexed by
`Fin n × Fin n`. -/
noncomputable def detPoly (n : ℕ) : MvPolynomial (Fin n × Fin n) R :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) R).det

theorem detPoly_eq_det (n : ℕ) :
    detPoly R n = (Matrix.mvPolynomialX (Fin n) (Fin n) R).det := by rfl

/-- The `n × n` determinant polynomial in row-major variables `Fin (n * n)`, coinciding with
`Cslib.Circuits.Arithmetic.genericMatrix`. -/
noncomputable def detPolyRowMajor (n : ℕ) : MvPolynomial (Fin (n * n)) R :=
  (Cslib.Circuits.Arithmetic.genericMatrix R n).det

theorem detPolyRowMajor_eq_rename (n : ℕ) :
    detPolyRowMajor R n = MvPolynomial.rename finProdFinEquiv (detPoly R n) := by
  unfold detPolyRowMajor detPoly
  rw [Cslib.Circuits.Arithmetic.genericMatrix_eq_map_rename]
  exact (RingHom.map_det (MvPolynomial.rename finProdFinEquiv).toRingHom
    (Matrix.mvPolynomialX (Fin n) (Fin n) R)).symm

/-- The traceless Kronecker Lie subalgebra `L_col = I_n ⊗ sl_n ⊆ M_{n²}(R)`. -/
def LCol (n : ℕ) : LieSubalgebra R (Matrix (Fin n × Fin n) (Fin n × Fin n) R) where
  carrier := {M | ∃ B : Matrix (Fin n) (Fin n) R, Matrix.trace B = 0 ∧
    M = (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ B}
  add_mem' := by
    rintro _ _ ⟨B₁, h1, rfl⟩ ⟨B₂, h2, rfl⟩
    exact ⟨B₁ + B₂, by simp [h1, h2], (Matrix.kronecker_add _ _ _).symm⟩
  zero_mem' := ⟨0, by simp, (Matrix.kronecker_zero _).symm⟩
  smul_mem' := by
    rintro c _ ⟨B, hB, rfl⟩
    exact ⟨c • B, by simp [hB], (Matrix.kronecker_smul _ _ _).symm⟩
  lie_mem' := by
    rintro _ _ ⟨B₁, _, rfl⟩ ⟨B₂, _, rfl⟩
    refine ⟨B₁ * B₂ - B₂ * B₁, by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self], ?_⟩
    change (1 ⊗ₖ B₁) * (1 ⊗ₖ B₂) - (1 ⊗ₖ B₂) * (1 ⊗ₖ B₁) = 1 ⊗ₖ (B₁ * B₂ - B₂ * B₁)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kroneckerMap_apply, mul_sub]

/-- The traceless Kronecker Lie subalgebra `L_row = sl_n ⊗ I_n ⊆ M_{n²}(R)`. -/
def LRow (n : ℕ) : LieSubalgebra R (Matrix (Fin n × Fin n) (Fin n × Fin n) R) where
  carrier := {M | ∃ B : Matrix (Fin n) (Fin n) R, Matrix.trace B = 0 ∧
    M = B ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)}
  add_mem' := by
    rintro _ _ ⟨B₁, h1, rfl⟩ ⟨B₂, h2, rfl⟩
    exact ⟨B₁ + B₂, by simp [h1, h2], (Matrix.add_kronecker _ _ _).symm⟩
  zero_mem' := ⟨0, by simp, (Matrix.zero_kronecker _).symm⟩
  smul_mem' := by
    rintro c _ ⟨B, hB, rfl⟩
    exact ⟨c • B, by simp [hB], (Matrix.smul_kronecker _ _ _).symm⟩
  lie_mem' := by
    rintro _ _ ⟨B₁, _, rfl⟩ ⟨B₂, _, rfl⟩
    refine ⟨B₁ * B₂ - B₂ * B₁, by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self], ?_⟩
    change (B₁ ⊗ₖ 1) * (B₂ ⊗ₖ 1) - (B₂ ⊗ₖ 1) * (B₁ ⊗ₖ 1) = (B₁ * B₂ - B₂ * B₁) ⊗ₖ 1
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.kroneckerMap_apply, sub_mul]

theorem mem_LCol_iff {n : ℕ} {M : Matrix (Fin n × Fin n) (Fin n × Fin n) R} :
    M ∈ LCol R n ↔ ∃ B : Matrix (Fin n) (Fin n) R, Matrix.trace B = 0 ∧ M = 1 ⊗ₖ B := by rfl

theorem mem_LRow_iff {n : ℕ} {M : Matrix (Fin n × Fin n) (Fin n × Fin n) R} :
    M ∈ LRow R n ↔ ∃ B : Matrix (Fin n) (Fin n) R, Matrix.trace B = 0 ∧ M = B ⊗ₖ 1 := by rfl

/-- Conjugation of a matrix Lie subalgebra by an invertible matrix `A`: `A⁻¹ · L · A`. -/
def conjLieSubalgebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι R) (L : LieSubalgebra R (Matrix ι ι R)) :
    LieSubalgebra R (Matrix ι ι R) where
  carrier := {M | A.val * M * A⁻¹.val ∈ L}
  add_mem' {x y} hx hy := by
    change A.val * (x + y) * A⁻¹.val ∈ L
    simpa [mul_add, add_mul] using L.add_mem hx hy
  zero_mem' := by change A.val * 0 * A⁻¹.val ∈ L; simp [L.zero_mem]
  smul_mem' c {x} hx := by
    change A.val * (c • x) * A⁻¹.val ∈ L; simpa using L.smul_mem c hx
  lie_mem' {x y} hx hy := by
    change A.val * (x * y - y * x) * A⁻¹.val ∈ L
    have hAA : (A⁻¹ : Matrix.GeneralLinearGroup ι R).val * A.val = (1 : Matrix ι ι R) := by simp
    have hmul : ∀ u v : Matrix ι ι R,
        (A.val * u * A⁻¹.val) * (A.val * v * A⁻¹.val) = A.val * (u * v) * A⁻¹.val := fun u v => by
      calc
        (A.val * u * A⁻¹.val) * (A.val * v * A⁻¹.val)
            = A.val * u * (A⁻¹.val * A.val) * v * A⁻¹.val := by simp [Matrix.mul_assoc]
        _ = A.val * (u * v) * A⁻¹.val := by rw [hAA]; simp [Matrix.mul_assoc]
    have h := L.lie_mem hx hy
    change (A.val * x * A⁻¹.val) * (A.val * y * A⁻¹.val) -
      (A.val * y * A⁻¹.val) * (A.val * x * A⁻¹.val) ∈ L at h
    rwa [hmul x y, hmul y x, ← sub_mul, ← mul_sub] at h

theorem mem_conjLieSubalgebra_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix.GeneralLinearGroup ι R) (L : LieSubalgebra R (Matrix ι ι R))
    (M : Matrix ι ι R) :
    M ∈ conjLieSubalgebra R A L ↔ A.val * M * A⁻¹.val ∈ L := by rfl

/-- The conjugated column Lie subalgebra `A⁻¹ · L_col · A`. -/
abbrev FCol {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n × Fin n) R) :
    LieSubalgebra R (Matrix (Fin n × Fin n) (Fin n × Fin n) R) :=
  conjLieSubalgebra R A (LCol R n)

/-- The conjugated row Lie subalgebra `A⁻¹ · L_row · A`. -/
abbrev FRow {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n × Fin n) R) :
    LieSubalgebra R (Matrix (Fin n × Fin n) (Fin n × Fin n) R) :=
  conjLieSubalgebra R A (LRow R n)

end DeterminantPoly

section PolyLieAlgebra

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- The derivation `D_B(f) = ∑_{i, j} B_{i,j} x_j ∂f/∂x_i` associated to a matrix `B`. -/
noncomputable def lieDeriv (B : Matrix ι ι R) :
    Derivation R (MvPolynomial ι R) (MvPolynomial ι R) :=
  ∑ i : ι, (∑ j : ι, MvPolynomial.C (B i j) * MvPolynomial.X j) • MvPolynomial.pderiv i

theorem lieDeriv_apply (B : Matrix ι ι R) (f : MvPolynomial ι R) :
    lieDeriv B f =
      ∑ i : ι, (∑ j : ι, MvPolynomial.C (B i j) * MvPolynomial.X j) * MvPolynomial.pderiv i f := by
  simp [lieDeriv, smul_eq_mul]

theorem lieDeriv_apply_double_sum (B : Matrix ι ι R) (f : MvPolynomial ι R) :
    lieDeriv B f =
      ∑ i : ι, ∑ j : ι, MvPolynomial.C (B i j) * MvPolynomial.X j * MvPolynomial.pderiv i f := by
  rw [lieDeriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]

@[simp]
theorem lieDeriv_X (B : Matrix ι ι R) (k : ι) :
    lieDeriv B (MvPolynomial.X k) = ∑ j : ι, MvPolynomial.C (B k j) * MvPolynomial.X j := by
  classical
  rw [lieDeriv_apply]
  simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem lieDeriv_C (B : Matrix ι ι R) (r : R) :
    lieDeriv B (MvPolynomial.C r) = 0 := by
  simp

theorem lieDeriv_add (B C : Matrix ι ι R) (f : MvPolynomial ι R) :
    lieDeriv (B + C) f = lieDeriv B f + lieDeriv C f := by
  simp only [lieDeriv_apply_double_sum, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem lieDeriv_smul (c : R) (B : Matrix ι ι R) (f : MvPolynomial ι R) :
    lieDeriv (c • B) f = MvPolynomial.C c * lieDeriv B f := by
  simp only [lieDeriv_apply_double_sum, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
    mul_assoc]

theorem lieDeriv_zero (f : MvPolynomial ι R) : lieDeriv (0 : Matrix ι ι R) f = 0 := by
  simp [lieDeriv_apply_double_sum]

theorem lieDeriv_commutator (B C : Matrix ι ι R) (f : MvPolynomial ι R) :
    lieDeriv (B * C - C * B) f = lieDeriv C (lieDeriv B f) - lieDeriv B (lieDeriv C f) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p k hp =>
    have hcomp : ∀ (M N : Matrix ι ι R),
        lieDeriv N (lieDeriv M (MvPolynomial.X k)) =
          ∑ j : ι, MvPolynomial.C ((M * N) k j) * MvPolynomial.X j := by
      intro M N
      rw [lieDeriv_X, map_sum]
      calc
        ∑ l : ι, lieDeriv N (MvPolynomial.C (M k l) * MvPolynomial.X l)
            = ∑ l : ι, ∑ j : ι, MvPolynomial.C (M k l * N l j) * MvPolynomial.X j :=
              Finset.sum_congr rfl fun l _ => by
                rw [Derivation.leibniz, lieDeriv_C, lieDeriv_X, smul_zero, add_zero, smul_eq_mul,
                  Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← map_mul]
        _ = ∑ j : ι, ∑ l : ι, MvPolynomial.C (M k l * N l j) * MvPolynomial.X j := Finset.sum_comm
        _ = ∑ j : ι, MvPolynomial.C ((M * N) k j) * MvPolynomial.X j :=
              Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
    have hBC : lieDeriv (B * C - C * B) (MvPolynomial.X k) =
        lieDeriv C (lieDeriv B (MvPolynomial.X k)) -
          lieDeriv B (lieDeriv C (MvPolynomial.X k)) := by
      rw [hcomp B C, hcomp C B, lieDeriv_X, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sub_apply, map_sub, sub_mul]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hp, hBC]
    ring

/-- The Lie algebra `g_f` of a multivariate polynomial `f ∈ R[x]`: the Lie subalgebra of
matrices `B` satisfying `∑_{i,j} B_{i,j} x_j ∂f/∂x_i = 0`. -/
noncomputable def polyLieAlgebra [DecidableEq ι] (f : MvPolynomial ι R) :
    LieSubalgebra R (Matrix ι ι R) where
  carrier := {B | lieDeriv B f = 0}
  add_mem' {B C} hB hC := by
    change lieDeriv (B + C) f = 0
    rw [lieDeriv_add, hB, hC, add_zero]
  zero_mem' := lieDeriv_zero f
  smul_mem' c {B} hB := by
    change lieDeriv (c • B) f = 0
    rw [lieDeriv_smul, hB, mul_zero]
  lie_mem' {B C} hB hC := by
    change lieDeriv (B * C - C * B) f = 0
    rw [lieDeriv_commutator, hB, hC, map_zero, map_zero, sub_self]

theorem mem_polyLieAlgebra_iff [DecidableEq ι] {f : MvPolynomial ι R} {B : Matrix ι ι R} :
    B ∈ polyLieAlgebra f ↔ lieDeriv B f = 0 := by
  rfl

end PolyLieAlgebra

section ConjugationEquivariance

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

theorem pderiv_linearSubst (A : Matrix ι ι R) (i : ι) (g : MvPolynomial ι R) :
    MvPolynomial.pderiv i (linearSubst A g) =
      ∑ k : ι, MvPolynomial.C (A k i) * linearSubst A (MvPolynomial.pderiv k g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C r =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p l hp =>
    have hX : MvPolynomial.pderiv i
        (∑ j : ι, MvPolynomial.C (A l j) * MvPolynomial.X j) = MvPolynomial.C (A l i) := by
      rw [map_sum, Finset.sum_eq_single i]
      · simp [Derivation.leibniz]
      · intro j _ hji
        simp [Derivation.leibniz, MvPolynomial.pderiv_X, hji]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [map_mul, Derivation.leibniz, linearSubst_X, hX, hp, smul_eq_mul, smul_eq_mul]
    have hrhs : ∑ k : ι, MvPolynomial.C (A k i) *
        linearSubst A (MvPolynomial.pderiv k (p * MvPolynomial.X l)) =
        MvPolynomial.C (A l i) * linearSubst A p +
          (∑ j : ι, MvPolynomial.C (A l j) * MvPolynomial.X j) *
            ∑ k : ι, MvPolynomial.C (A k i) * linearSubst A (MvPolynomial.pderiv k p) := by
      calc
        ∑ k : ι, MvPolynomial.C (A k i) *
            linearSubst A (MvPolynomial.pderiv k (p * MvPolynomial.X l))
            = ∑ k : ι, (MvPolynomial.C (A k i) * linearSubst A p *
                  (if l = k then (1 : MvPolynomial ι R) else 0) +
                MvPolynomial.C (A k i) * (∑ j : ι, MvPolynomial.C (A l j) * MvPolynomial.X j) *
                  linearSubst A (MvPolynomial.pderiv k p)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
                  linearSubst_X, MvPolynomial.pderiv_X]
                by_cases hlk : l = k
                · subst hlk; simp; ring
                · simp [hlk]; ring
        _ = (∑ k : ι, MvPolynomial.C (A k i) * linearSubst A p *
              (if l = k then (1 : MvPolynomial ι R) else 0)) +
            (∑ k : ι, MvPolynomial.C (A k i) *
              (∑ j : ι, MvPolynomial.C (A l j) * MvPolynomial.X j) *
              linearSubst A (MvPolynomial.pderiv k p)) := Finset.sum_add_distrib
        _ = MvPolynomial.C (A l i) * linearSubst A p +
            (∑ j : ι, MvPolynomial.C (A l j) * MvPolynomial.X j) *
              ∑ k : ι, MvPolynomial.C (A k i) * linearSubst A (MvPolynomial.pderiv k p) := by
              congr 1
              · rw [Finset.sum_eq_single l]
                · simp
                · intro k _ hkl; simp [hkl.symm]
                · intro h; exact absurd (Finset.mem_univ l) h
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                ring
    rw [hrhs]
    ring

theorem lieDeriv_linearSubst [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι R)
    (B : Matrix ι ι R) (g : MvPolynomial ι R) :
    lieDeriv B (linearSubst A.val g) =
      linearSubst A.val (lieDeriv (A.val * B * A⁻¹.val) g) := by
  have hAinv : ∀ j : ι,
      MvPolynomial.X j =
        linearSubst A.val (∑ l : ι, MvPolynomial.C ((A⁻¹ : Matrix.GeneralLinearGroup ι R).val j l) *
          MvPolynomial.X l) := by
    intro j
    have h1 := linearSubst_comp (A⁻¹ : Matrix.GeneralLinearGroup ι R).val A.val (MvPolynomial.X j)
    have hmul : (A⁻¹ : Matrix.GeneralLinearGroup ι R).val * A.val = (1 : Matrix ι ι R) := by simp
    rw [hmul, linearSubst_one, linearSubst_X] at h1
    exact h1.symm
  rw [lieDeriv_apply_double_sum, lieDeriv_apply_double_sum, map_sum]
  let F3 : ι → ι → ι → MvPolynomial ι R := fun i j k =>
    MvPolynomial.C (A.val k i * B i j) * MvPolynomial.X j *
      linearSubst A.val (MvPolynomial.pderiv k g)
  let G3 : ι → ι → ι → MvPolynomial ι R := fun k j l =>
    linearSubst A.val (MvPolynomial.C ((A.val * B) k j *
      (A⁻¹ : Matrix.GeneralLinearGroup ι R).val j l) * MvPolynomial.X l * MvPolynomial.pderiv k g)
  calc
    ∑ i : ι, ∑ j : ι, MvPolynomial.C (B i j) * MvPolynomial.X j *
        MvPolynomial.pderiv i (linearSubst A.val g)
        = ∑ i : ι, ∑ j : ι, ∑ k : ι, F3 i j k :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [pderiv_linearSubst, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by dsimp only [F3]; rw [map_mul]; ring
    _ = ∑ k : ι, ∑ j : ι, ∑ i : ι, F3 i j k := by
          rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    _ = ∑ k : ι, ∑ j : ι, ∑ l : ι, G3 k j l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
            have hAB : ∑ i : ι, F3 i j k = MvPolynomial.C ((A.val * B) k j) * MvPolynomial.X j *
                linearSubst A.val (MvPolynomial.pderiv k g) := by
              dsimp only [F3]; rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, Matrix.mul_apply]
            rw [hAB]; conv_lhs => rw [hAinv j]
            rw [map_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ => by
              dsimp only [G3]; simp only [map_mul, linearSubst_C]; ring
    _ = ∑ k : ι, ∑ l : ι, ∑ j : ι, G3 k j l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : ι, linearSubst A.val (∑ l : ι, MvPolynomial.C ((A.val * B * A⁻¹.val) k l) *
          MvPolynomial.X l * MvPolynomial.pderiv k g) :=
          Finset.sum_congr rfl fun k _ => by
            rw [map_sum]; exact Finset.sum_congr rfl fun l _ => by
              dsimp only [G3]; rw [← map_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← map_sum,
                Matrix.mul_apply]

/-- If `f(x) = g(A · x)` for `A ∈ GL(m, R)`, then `g_f = A⁻¹ · g_g · A`. -/
theorem polyLieAlgebra_linearSubst [DecidableEq ι] (A : Matrix.GeneralLinearGroup ι R)
    (g : MvPolynomial ι R) :
    polyLieAlgebra (linearSubst A.val g) = conjLieSubalgebra R A (polyLieAlgebra g) := by
  ext B
  rw [mem_polyLieAlgebra_iff, mem_conjLieSubalgebra_iff, mem_polyLieAlgebra_iff,
    lieDeriv_linearSubst, ← linearSubstEquiv_apply A]
  exact map_eq_zero_iff (linearSubstEquiv A) (linearSubstEquiv A).injective

end ConjugationEquivariance

section FinrankKronecker

variable {F : Type*} [Field F]

private theorem finrank_ker_trace {n : ℕ} (hn : 0 < n) :
    Module.finrank F (LinearMap.ker (Matrix.traceLinearMap (Fin n) F F)) = n * n - 1 := by
  have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin n) F F) := fun c =>
    ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ c, by simp [Matrix.traceLinearMap_apply,
      Matrix.trace_single_eq_same]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) F F)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one] at hrn
  omega

/-- Dimension of `LCol F n` is `n^2 - 1` for `n > 0`. -/
theorem finrank_LCol {n : ℕ} (hn : 0 < n) : Module.finrank F (LCol F n) = n * n - 1 := by
  let f : LinearMap.ker (Matrix.traceLinearMap (Fin n) F F) →ₗ[F] (LCol F n) :=
    { toFun := fun B => ⟨1 ⊗ₖ B.1, ⟨B.1, LinearMap.mem_ker.mp B.2, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.kronecker_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (Matrix.kronecker_smul _ _ _) }
  have hbij : Function.Bijective f := ⟨fun B₁ B₂ h => Subtype.ext (by
      ext j l; simpa [f, Matrix.kroneckerMap_apply] using
        congrFun (congrFun (congrArg Subtype.val h) (⟨0, hn⟩, j)) (⟨0, hn⟩, l)),
    fun ⟨_, B, htr, hM⟩ => ⟨⟨B, LinearMap.mem_ker.mpr htr⟩, Subtype.ext hM.symm⟩⟩
  rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, finrank_ker_trace hn]

/-- Dimension of `LRow F n` is `n^2 - 1` for `n > 0`. -/
theorem finrank_LRow {n : ℕ} (hn : 0 < n) : Module.finrank F (LRow F n) = n * n - 1 := by
  let f : LinearMap.ker (Matrix.traceLinearMap (Fin n) F F) →ₗ[F] (LRow F n) :=
    { toFun := fun B => ⟨B.1 ⊗ₖ 1, ⟨B.1, LinearMap.mem_ker.mp B.2, rfl⟩⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.add_kronecker _ _ _)
      map_smul' := fun _ _ => Subtype.ext (Matrix.smul_kronecker _ _ _) }
  have hbij : Function.Bijective f := ⟨fun B₁ B₂ h => Subtype.ext (by
      ext i k; simpa [f, Matrix.kroneckerMap_apply] using
        congrFun (congrFun (congrArg Subtype.val h) (i, ⟨0, hn⟩)) (k, ⟨0, hn⟩)),
    fun ⟨_, B, htr, hM⟩ => ⟨⟨B, LinearMap.mem_ker.mpr htr⟩, Subtype.ext hM.symm⟩⟩
  rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, finrank_ker_trace hn]

end FinrankKronecker

section

variable {R : Type*} [CommRing R]

/-- Partial derivative of `detPoly R n` with respect to `x_{i, j}`: sum over permutations `σ`
mapping column `j` to row `i`. -/
theorem pderiv_detPoly {n : ℕ} (i j : Fin n) :
    MvPolynomial.pderiv (i, j) (detPoly R n) =
      ∑ σ : Equiv.Perm (Fin n),
        if σ j = i then
          ((Equiv.Perm.sign σ : ℤ) : R) •
            ∏ k ∈ Finset.univ.erase j, MvPolynomial.X (σ k, k)
        else 0 := by
  rw [detPoly_eq_det, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsmul : Equiv.Perm.sign σ •
      ∏ k : Fin n, Matrix.mvPolynomialX (Fin n) (Fin n) R (σ k) k =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : R) *
        ∏ k : Fin n, Matrix.mvPolynomialX (Fin n) (Fin n) R (σ k) k := by
    rw [Units.smul_def, zsmul_eq_mul]
    simp
  rw [hsmul, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
  have hprod : MvPolynomial.pderiv (i, j)
      (∏ k : Fin n, Matrix.mvPolynomialX (Fin n) (Fin n) R (σ k) k) =
      if σ j = i then ∏ k ∈ Finset.univ.erase j, MvPolynomial.X (σ k, k) else 0 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Derivation.leibniz]
    have hrest : MvPolynomial.pderiv (i, j)
        (∏ k ∈ Finset.univ.erase j, Matrix.mvPolynomialX (Fin n) (Fin n) R (σ k) k) = 0 := by
      have hsub : ∀ s : Finset (Fin n), j ∉ s →
          MvPolynomial.pderiv (i, j)
            (∏ k ∈ s, (MvPolynomial.X (σ k, k) : MvPolynomial (Fin n × Fin n) R)) = 0 := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Derivation.leibniz]
          have haj : a ≠ j := fun h => hs (h ▸ Finset.mem_cons_self a s)
          have h1 : MvPolynomial.pderiv (i, j)
              (MvPolynomial.X (σ a, a) : MvPolynomial (Fin n × Fin n) R) = 0 := by
            simp [MvPolynomial.pderiv_X, haj]
          have h2 : j ∉ s := fun h => hs (Finset.mem_cons_of_mem h)
          rw [h1, ih h2, smul_zero, smul_zero, add_zero]
      exact hsub _ (Finset.notMem_erase j Finset.univ)
    rw [hrest, smul_zero, zero_add]
    simp only [Matrix.mvPolynomialX, Matrix.of_apply, MvPolynomial.pderiv_X, Pi.single_apply,
      Prod.mk.injEq, and_true, smul_eq_mul]
    split_ifs with h <;> simp
  rw [hprod]
  split_ifs with h
  · simp [Algebra.smul_def]
  · simp

/-- Key involution cancellation: for `c ≠ c'`, the alternating sum of
`x_{σ c, c'} ∏_{k ≠ c} x_{σ k, k}` over `σ ∈ S_n` vanishes over any commutative ring. -/
private theorem sum_perm_col_replace_eq_zero {n : ℕ} {c c' : Fin n} (hcc' : c ≠ c') :
    ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : R) •
        ((MvPolynomial.X (σ c, c') : MvPolynomial (Fin n × Fin n) R) *
          ∏ k ∈ Finset.univ.erase c, MvPolynomial.X (σ k, k)) = 0 := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap c c'
  have hτ_inv : ∀ σ : Equiv.Perm (Fin n), (σ * τ) * τ = σ := fun σ => by simp [mul_assoc, τ]
  have hτ_ne : ∀ σ : Equiv.Perm (Fin n), σ * τ ≠ σ := by
    intro σ h
    have h1 := congrArg (fun π => π c) h
    simp [τ, Equiv.swap_apply_left] at h1
    exact hcc' h1.symm
  have hτ_term : ∀ σ : Equiv.Perm (Fin n),
      (MvPolynomial.X ((σ * τ) c, c') : MvPolynomial (Fin n × Fin n) R) *
          ∏ k ∈ Finset.univ.erase c, MvPolynomial.X ((σ * τ) k, k) =
        MvPolynomial.X (σ c, c') * ∏ k ∈ Finset.univ.erase c, MvPolynomial.X (σ k, k) := by
    intro σ
    have hc' : c' ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hcc'.symm, Finset.mem_univ c'⟩
    rw [← Finset.mul_prod_erase _ _ hc', ← Finset.mul_prod_erase (Finset.univ.erase c) _ hc']
    have h1 : (σ * τ) c = σ c' := by simp [τ, Equiv.swap_apply_left]
    have h2 : (σ * τ) c' = σ c := by simp [τ, Equiv.swap_apply_right]
    have h3 : ∏ k ∈ (Finset.univ.erase c).erase c',
          (MvPolynomial.X ((σ * τ) k, k) : MvPolynomial (Fin n × Fin n) R) =
        ∏ k ∈ (Finset.univ.erase c).erase c', MvPolynomial.X (σ k, k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkc' : k ≠ c' := (Finset.mem_erase.mp hk).1
      have hkc : k ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [τ, Equiv.swap_apply_of_ne_of_ne hkc hkc']
    rw [h1, h2, h3]
    ring
  have hτ_sign : ∀ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign (σ * τ) : ℤ) : R) = -((Equiv.Perm.sign σ : ℤ) : R) := by
    intro σ
    rw [map_mul, Equiv.Perm.sign_swap hcc']
    simp
  refine Finset.sum_involution (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
  · intro σ _
    rw [hτ_term σ, hτ_sign σ, neg_smul, add_neg_cancel]
  · intro σ _ _
    exact hτ_ne σ
  · intro σ _
    exact Finset.mem_univ _
  · intro σ _
    exact hτ_inv σ

/-- Action of `I_n ⊗ B` on `detPoly R n`: `D_{I_n ⊗ B}(Det_n) = tr(B) · Det_n`. -/
theorem lieDeriv_one_kronecker_detPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    lieDeriv ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ B) (detPoly R n) =
      MvPolynomial.C (Matrix.trace B) * detPoly R n := by
  rw [lieDeriv_apply_double_sum]
  calc
    ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,
        MvPolynomial.C (((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ B) p q) * MvPolynomial.X q *
          MvPolynomial.pderiv p (detPoly R n)
        = ∑ i : Fin n, ∑ c : Fin n, ∑ c' : Fin n,
            MvPolynomial.C (B c c') * MvPolynomial.X (i, c') *
              MvPolynomial.pderiv (i, c) (detPoly R n) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
            · refine Finset.sum_congr rfl fun c' _ => ?_
              simp [Matrix.kroneckerMap_apply]
            · intro i' _ hi'
              refine Finset.sum_eq_zero fun c' _ => ?_
              simp [Matrix.kroneckerMap_apply, hi'.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
    _ = ∑ c : Fin n, ∑ c' : Fin n, MvPolynomial.C (B c c') *
          ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : R) •
              (MvPolynomial.X (σ c, c') * ∏ k ∈ Finset.univ.erase c, MvPolynomial.X (σ k, k)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.mul_sum]
            simp_rw [pderiv_detPoly, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.sum_eq_single (σ c)]
            · simp [Algebra.smul_def]; ring
            · intro i _ hi; simp [hi.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ c : Fin n, MvPolynomial.C (B c c) *
          ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : R) •
              (MvPolynomial.X (σ c, c) * ∏ k ∈ Finset.univ.erase c, MvPolynomial.X (σ k, k)) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single c]
            · intro c' _ hc'
              rw [sum_perm_col_replace_eq_zero hc'.symm, mul_zero]
            · intro h; exact absurd (Finset.mem_univ c) h
    _ = ∑ c : Fin n, MvPolynomial.C (B c c) * detPoly R n := by
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            rw [detPoly_eq_det, Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c), Units.smul_def,
              zsmul_eq_mul, Algebra.smul_def]
            simp [Matrix.mvPolynomialX]
    _ = MvPolynomial.C (Matrix.trace B) * detPoly R n := by
            rw [← Finset.sum_mul, ← map_sum]
            rfl

/-- Transpose involution on `Fin n × Fin n` variables preserves `detPoly R n`. -/
theorem rename_swap_detPoly (n : ℕ) :
    MvPolynomial.rename Prod.swap (detPoly R n) = detPoly R n := by
  rw [detPoly_eq_det]
  have h1 := RingHom.map_det
    (MvPolynomial.rename (R := R) (Prod.swap : Fin n × Fin n → _)).toRingHom
    (Matrix.mvPolynomialX (Fin n) (Fin n) R)
  change (MvPolynomial.rename (R := R) (Prod.swap : Fin n × Fin n → _)).toRingHom
      (Matrix.mvPolynomialX (Fin n) (Fin n) R).det = _
  rw [h1]
  have h2 : (MvPolynomial.rename (R := R) Prod.swap).toRingHom.mapMatrix
      (Matrix.mvPolynomialX (Fin n) (Fin n) R) =
      (Matrix.mvPolynomialX (Fin n) (Fin n) R)ᵀ := by
    ext i j
    simp [Matrix.mvPolynomialX]
  rw [h2, Matrix.det_transpose]

end

/-- The swap permutation matrix `P` on `Fin n × Fin n` mapping `(i, j) ↦ (j, i)`. -/
def transposePermMatrix (R : Type*) [CommRing R] (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin n × Fin n) R :=
  { val := Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then (1 : R) else 0
    inv := Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then (1 : R) else 0
    val_inv := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single (j₁, i₁)]
      · simp [and_comm]
      · rintro ⟨a, b⟩ _ hab
        have h1 : ¬ (i₁ = b ∧ j₁ = a) := fun h => hab (Prod.ext h.2.symm h.1.symm)
        simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    inv_val := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
      rw [Finset.sum_eq_single (j₁, i₁)]
      · simp [and_comm]
      · rintro ⟨a, b⟩ _ hab
        have h1 : ¬ (i₁ = b ∧ j₁ = a) := fun h => hab (Prod.ext h.2.symm h.1.symm)
        simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h }

section

variable {R : Type*} [CommRing R]

theorem linearSubst_transposePermMatrix (n : ℕ) (g : MvPolynomial (Fin n × Fin n) R) :
    linearSubst (transposePermMatrix R n).val g = MvPolynomial.rename Prod.swap g := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p idx hp =>
    rcases idx with ⟨i, j⟩
    simp only [map_mul, hp, linearSubst_X, MvPolynomial.rename_X, Prod.swap_prod_mk]
    congr 1
    rw [Finset.sum_eq_single (j, i)]
    · simp [transposePermMatrix]
    · rintro ⟨a, b⟩ _ hab
      have h : ¬ (i = b ∧ j = a) := fun ⟨h1, h2⟩ => hab (Prod.ext h2.symm h1.symm)
      simp [transposePermMatrix, h]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem linearSubst_transposePermMatrix_detPoly (n : ℕ) :
    linearSubst (transposePermMatrix R n).val (detPoly R n) = detPoly R n := by
  rw [linearSubst_transposePermMatrix, rename_swap_detPoly]

theorem transposePermMatrix_conj_kronecker {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (transposePermMatrix R n).val * (A ⊗ₖ B) * (transposePermMatrix R n)⁻¹.val = B ⊗ₖ A := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  have hleft : ∀ p q : Fin n × Fin n,
      ((transposePermMatrix R n).val * (A ⊗ₖ B)) p q = A p.2 q.1 * B p.1 q.2 := by
    intro ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply]
    rw [Finset.sum_eq_single (b, a)]
    · simp [transposePermMatrix]
    · rintro ⟨x, y⟩ _ hxy
      have h : ¬ (a = y ∧ b = x) := fun ⟨h1, h2⟩ => hxy (Prod.ext h2.symm h1.symm)
      simp [transposePermMatrix, h]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ∑ q : Fin n × Fin n,
      ((transposePermMatrix R n).val * (A ⊗ₖ B)) (i₁, j₁) q *
        (transposePermMatrix R n)⁻¹.val q (i₂, j₂) = (B ⊗ₖ A) (i₁, j₁) (i₂, j₂)
  rw [Finset.sum_eq_single (j₂, i₂)]
  · rw [hleft]
    simp [transposePermMatrix, Matrix.kroneckerMap_apply, mul_comm]
  · rintro ⟨x, y⟩ _ hxy
    have h : ¬ (x = j₂ ∧ y = i₂) := fun ⟨h1, h2⟩ => hxy (Prod.ext h1 h2)
    simp [transposePermMatrix, h]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `B ⊗ I_n` on `detPoly R n`: `D_{B ⊗ I_n}(Det_n) = tr(B) · Det_n`. -/
theorem lieDeriv_kronecker_one_detPoly {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    lieDeriv (B ⊗ₖ (1 : Matrix (Fin n) (Fin n) R)) (detPoly R n) =
      MvPolynomial.C (Matrix.trace B) * detPoly R n := by
  have h1 := lieDeriv_linearSubst (transposePermMatrix R n) (B ⊗ₖ (1 : Matrix (Fin n) (Fin n) R))
    (detPoly R n)
  rw [linearSubst_transposePermMatrix_detPoly, transposePermMatrix_conj_kronecker,
    lieDeriv_one_kronecker_detPoly, map_mul, linearSubst_C,
    linearSubst_transposePermMatrix_detPoly] at h1
  exact h1

/-- Inclusion `L_col ⊆ g_{Det_n}` over any commutative ring. -/
theorem LCol_le_polyLieAlgebra_detPoly (n : ℕ) :
    LCol R n ≤ polyLieAlgebra (detPoly R n) := by
  intro M hM
  rcases (mem_LCol_iff R).mp hM with ⟨B, hB, rfl⟩
  rw [mem_polyLieAlgebra_iff, lieDeriv_one_kronecker_detPoly, hB, map_zero, zero_mul]

/-- Inclusion `L_row ⊆ g_{Det_n}` over any commutative ring. -/
theorem LRow_le_polyLieAlgebra_detPoly (n : ℕ) :
    LRow R n ≤ polyLieAlgebra (detPoly R n) := by
  intro M hM
  rcases (mem_LRow_iff R).mp hM with ⟨B, hB, rfl⟩
  rw [mem_polyLieAlgebra_iff, lieDeriv_kronecker_one_detPoly, hB, map_zero, zero_mul]

/-- Disjointness `L_row ∩ L_col = {0}` whenever `n ≥ 1` and `char(F) ∤ n`. -/
theorem disjoint_LRow_LCol {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    (hchar : ¬ ringChar F ∣ n) :
    Disjoint (LRow F n).toSubmodule (LCol F n).toSubmodule := by
  rw [Submodule.disjoint_def]
  intro M h1 h2
  rcases (mem_LRow_iff F).mp h1 with ⟨A, hAtr, rfl⟩
  rcases (mem_LCol_iff F).mp h2 with ⟨B, _, hEq⟩
  have hdiag : ∀ i j : Fin n, A i i = B j j := by
    intro i j
    have h0 := congrFun (congrFun hEq (i, j)) (i, j)
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h0
  have hoff : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → A i₁ i₂ = 0 := by
    intro i₁ i₂ hne
    have h0 := congrFun (congrFun hEq (i₁, ⟨0, hn⟩)) (i₂, ⟨0, hn⟩)
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply, hne] using h0
  let c : F := B ⟨0, hn⟩ ⟨0, hn⟩
  have hAii : ∀ i : Fin n, A i i = c := fun i => hdiag i ⟨0, hn⟩
  have hsum : (n : F) * c = 0 := by
    have htr : ∑ i : Fin n, A i i = 0 := hAtr
    simp_rw [hAii, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
    exact htr
  have hn0 : (n : F) ≠ 0 := fun h => hchar ((ringChar.spec F n).mp h)
  have hc0 : c = 0 := (mul_eq_zero.mp hsum).resolve_left hn0
  have hA0 : A = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [hAii i, hc0]; rfl
    · exact hoff i j hij
  rw [hA0, Matrix.zero_kronecker]

private theorem exists_perm_pair {n : ℕ} {i k j l : Fin n} (hik : i ≠ k) (hjl : j ≠ l) :
    ∃ σ : Equiv.Perm (Fin n), σ j = i ∧ σ l = k := by
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap j i
  have hτ₁j : τ₁ j = i := Equiv.swap_apply_left j i
  have hτ₁l_ne : τ₁ l ≠ i := fun h => hjl.symm (τ₁.injective (h.trans hτ₁j.symm))
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ l) k
  refine ⟨τ₂ * τ₁, ?_, ?_⟩
  · change τ₂ (τ₁ j) = i
    rw [hτ₁j]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁l_ne.symm hik
  · change τ₂ (τ₁ l) = k
    exact Equiv.swap_apply_left (τ₁ l) k

private def rowDeg {n : ℕ} (m : (Fin n × Fin n) →₀ ℕ) (r : Fin n) : ℕ :=
  ∑ c : Fin n, m (r, c)

private def colDeg {n : ℕ} (m : (Fin n × Fin n) →₀ ℕ) (c : Fin n) : ℕ :=
  ∑ r : Fin n, m (r, c)

private noncomputable def detShiftMonom {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin n) (a b : Fin n) :
    (Fin n × Fin n) →₀ ℕ :=
  Finsupp.single (a, b) 1 + ∑ t ∈ Finset.univ.erase q, Finsupp.single (σ t, t) 1

private theorem monomial_detShiftMonom {n : ℕ} (σ : Equiv.Perm (Fin n)) (q a b : Fin n) :
    (MvPolynomial.X (a, b) : MvPolynomial (Fin n × Fin n) R) *
        ∏ t ∈ Finset.univ.erase q, MvPolynomial.X (σ t, t) =
      MvPolynomial.monomial (detShiftMonom σ q a b) 1 := by
  have hprod : ∀ s : Finset (Fin n),
      (∏ t ∈ s, (MvPolynomial.X (σ t, t) : MvPolynomial (Fin n × Fin n) R)) =
        MvPolynomial.monomial (∑ t ∈ s, Finsupp.single (σ t, t) 1) 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hprod, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rfl

private theorem coeff_lieDeriv_detPoly {n : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) R)
    (m : (Fin n × Fin n) →₀ ℕ) :
    (lieDeriv M (detPoly R n)).coeff m =
      ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, ∑ σ : Equiv.Perm (Fin n),
        if σ p.2 = p.1 ∧ detShiftMonom σ p.2 q.1 q.2 = m then
          M p q * ((Equiv.Perm.sign σ : ℤ) : R)
        else 0 := by
  rw [lieDeriv_apply_double_sum]
  simp only [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [pderiv_detPoly p.1 p.2, Finset.mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ p.2 = p.1
  · simp only [hσ, ↓reduceIte, true_and]
    rw [mul_smul_comm, mul_assoc, monomial_detShiftMonom, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs <;> ring
  · simp [hσ]

private theorem rowDeg_detShiftMonom {n : ℕ} (σ : Equiv.Perm (Fin n)) (q a b r : Fin n) :
    rowDeg (detShiftMonom σ q a b) r =
      (if a = r then 1 else 0) + (if σ q = r then 0 else 1) := by
  unfold rowDeg detShiftMonom
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single b]
    · simp [Finsupp.single_apply]
    · intro c _ hcb; simp [hcb.symm]
    · intro h; exact absurd (Finset.mem_univ b) h
  · rw [Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.univ.erase q,
        ∑ c : Fin n, Finsupp.single (σ t, t) (1 : ℕ) (r, c) = if σ t = r then 1 else 0 := by
      intro t _
      rw [Finset.sum_eq_single t]
      · simp [Finsupp.single_apply]
      · intro c _ hct; simp [hct.symm]
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [Finset.sum_congr rfl hinner]
    by_cases hr : σ q = r
    · simp only [hr, ↓reduceIte]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : σ t ≠ r := fun h => (Finset.mem_erase.mp ht).1 (σ.injective (h.trans hr.symm))
      simp [hne]
    · simp only [hr, ↓reduceIte]
      have hmem : σ.symm r ∈ Finset.univ.erase q :=
        Finset.mem_erase.mpr ⟨fun h => hr (by rw [← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (σ.symm r)]
      · simp
      · intro t _ ht
        have hne : σ t ≠ r := fun h => ht (by rw [← h, Equiv.symm_apply_apply])
        simp [hne]
      · intro h; exact absurd hmem h

private theorem colDeg_detShiftMonom {n : ℕ} (σ : Equiv.Perm (Fin n)) (q a b c : Fin n) :
    colDeg (detShiftMonom σ q a b) c =
      (if b = c then 1 else 0) + (if q = c then 0 else 1) := by
  unfold colDeg detShiftMonom
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp [Finsupp.single_apply]
    · intro r _ hra; simp [hra.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.univ.erase q,
        ∑ r : Fin n, Finsupp.single (σ t, t) (1 : ℕ) (r, c) = if t = c then 1 else 0 := by
      intro t _
      rw [Finset.sum_eq_single (σ t)]
      · simp [Finsupp.single_apply]
      · intro r _ hrt; simp [hrt.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl hinner]
    by_cases hc : q = c
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun t ht => ?_
      simp [(Finset.mem_erase.mp ht).1]
    · simp only [hc, ↓reduceIte]
      have hmem : c ∈ Finset.univ.erase q :=
        Finset.mem_erase.mpr ⟨Ne.symm hc, Finset.mem_univ c⟩
      rw [Finset.sum_eq_single c]
      · simp
      · intro t _ htc; simp [htc]
      · intro h; exact absurd hmem h

private theorem detShiftMonom_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (q a b r c : Fin n) :
    detShiftMonom σ q a b (r, c) =
      (if a = r ∧ b = c then 1 else 0) + (if c ≠ q ∧ σ c = r then 1 else 0) := by
  unfold detShiftMonom
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  congr 1
  by_cases hc : c = q
  · subst hc
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun t ht => ?_
    simp [(Finset.mem_erase.mp ht).1]
  · have hmem : c ∈ Finset.univ.erase q := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
    rw [Finset.sum_eq_single c]
    · simp [hc]
    · intro t _ htc; simp [htc]
    · intro h; exact absurd hmem h

end

/-- Column off-diagonal invariance for any matrix `M ∈ g_{Det_n}`: `M (i₁, j) (i₁, l) =
M (i₂, j) (i₂, l)` whenever `j ≠ l`. -/
private theorem col_offdiag_invariant {F : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) F} (hM : M ∈ polyLieAlgebra (detPoly F n))
    (i₁ i₂ j l : Fin n) (hjl : j ≠ l) :
    M (i₁, j) (i₁, l) = M (i₂, j) (i₂, l) := by
  by_cases hi : i₁ = i₂
  · subst hi; rfl
  · rcases exists_perm_pair hi hjl with ⟨σ₀, hσj, hσl⟩
    let σ₁ := σ₀ * Equiv.swap j l
    have hσ₁j : σ₁ j = i₂ := by simp [σ₁, Equiv.swap_apply_left, hσl]
    have hσ₁l : σ₁ l = i₁ := by simp [σ₁, Equiv.swap_apply_right, hσj]
    let m := detShiftMonom σ₀ j i₁ l
    have hm : (lieDeriv M (detPoly F n)).coeff m = 0 := by
      simp [mem_polyLieAlgebra_iff.mp hM]
    rw [coeff_lieDeriv_detPoly] at hm
    have hm_sym : detShiftMonom σ₁ j i₂ l = m := by
      ext ⟨r, c⟩
      rw [detShiftMonom_apply, detShiftMonom_apply]
      by_cases hcl : c = l
      · subst hcl
        rw [hσl, hσ₁l]
        by_cases hr1 : i₁ = r <;> by_cases hr2 : i₂ = r <;> simp [hjl.symm, hr1, hr2]
      · by_cases hcj : c = j
        · subst hcj; simp [hjl.symm]
        · have hσc : σ₁ c = σ₀ c := by simp [σ₁, Equiv.swap_apply_of_ne_of_ne hcj hcl]
          have hcl' : l ≠ c := fun h => hcl h.symm
          rw [hσc]; simp [hcl']
    have hclass : ∀ p q : Fin n × Fin n, ∀ σ : Equiv.Perm (Fin n),
        (σ p.2 = p.1 ∧ detShiftMonom σ p.2 q.1 q.2 = m) ↔
          (p = (i₁, j) ∧ q = (i₁, l) ∧ σ = σ₀) ∨
            (p = (i₂, j) ∧ q = (i₂, l) ∧ σ = σ₁) := by
      intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ σ
      constructor
      · rintro ⟨hσp, hmeq⟩
        have hc_j := congrArg (fun x => colDeg x j) hmeq
        rw [colDeg_detShiftMonom, colDeg_detShiftMonom] at hc_j
        have hp2 : p₂ = j := by
          by_contra h
          simp [h, hjl.symm] at hc_j
        subst p₂
        have hc_l := congrArg (fun x => colDeg x l) hmeq
        rw [colDeg_detShiftMonom, colDeg_detShiftMonom] at hc_l
        have hq2 : q₂ = l := by
          by_contra h; simp [h, hjl] at hc_l
        subst q₂
        have hr_p1 := congrArg (fun x => rowDeg x p₁) hmeq
        rw [rowDeg_detShiftMonom, rowDeg_detShiftMonom, hσp, hσj] at hr_p1
        have hq1 : q₁ = p₁ := by
          by_contra h
          by_cases h1 : i₁ = p₁ <;> simp [h, h1] at hr_p1
        subst q₁
        have hm_pl : 1 ≤ m (p₁, l) := by
          have hval := congrArg (fun x => x (p₁, l)) hmeq
          rw [← hval, detShiftMonom_apply]; simp
        have hp1_cases : p₁ = i₁ ∨ p₁ = i₂ := by
          rw [detShiftMonom_apply, hσl] at hm_pl
          by_contra hnot; push Not at hnot
          simp [hnot.1.symm, hnot.2.symm] at hm_pl
        rcases hp1_cases with hp1 | hp1
        · subst p₁
          left
          refine ⟨rfl, rfl, Equiv.ext fun c => ?_⟩
          by_cases hcj : c = j
          · subst c; exact hσp.trans hσj.symm
          · by_cases hcl : c = l
            · subst c
              have hval := congrArg (fun x => x (i₂, l)) hmeq
              rw [detShiftMonom_apply, detShiftMonom_apply, hσl] at hval
              simp only [hi, false_and, ↓reduceIte, zero_add, hjl.symm, ne_eq,
                not_false_eq_true, true_and] at hval
              by_contra hne; rw [hσl] at hne; simp [hne] at hval
            · have hval := congrArg (fun x => x (σ₀ c, c)) hmeq
              rw [detShiftMonom_apply, detShiftMonom_apply] at hval
              have hne1 : ¬ (i₁ = σ₀ c ∧ l = c) := fun h => hcl h.2.symm
              simp only [hne1, ↓reduceIte, zero_add, hcj, ne_eq, not_false_eq_true, true_and]
                at hval
              by_contra hne; simp [hne] at hval
        · subst p₁
          right
          refine ⟨rfl, rfl, Equiv.ext fun c => ?_⟩
          by_cases hcj : c = j
          · subst c; exact hσp.trans hσ₁j.symm
          · by_cases hcl : c = l
            · subst c
              have hval := congrArg (fun x => x (i₁, l)) hmeq
              rw [detShiftMonom_apply, detShiftMonom_apply, hσl] at hval
              have hi' : ¬ i₂ = i₁ := fun h => hi h.symm
              simp only [hi', false_and, ↓reduceIte, zero_add, hjl.symm, ne_eq,
                not_false_eq_true, true_and] at hval
              by_contra hne; rw [hσ₁l] at hne; simp [hne] at hval
            · have hσc : σ₁ c = σ₀ c := by simp [σ₁, Equiv.swap_apply_of_ne_of_ne hcj hcl]
              rw [hσc]
              have hval := congrArg (fun x => x (σ₀ c, c)) hmeq
              rw [detShiftMonom_apply, detShiftMonom_apply] at hval
              have hne1 : ¬ (i₂ = σ₀ c ∧ l = c) := fun h => hcl h.2.symm
              have hne2 : ¬ (i₁ = σ₀ c ∧ l = c) := fun h => hcl h.2.symm
              simp only [hne1, hne2, ↓reduceIte, zero_add, hcj, ne_eq, not_false_eq_true,
                true_and] at hval
              by_contra hne; simp [hne] at hval
      · rintro (⟨hp, hq, rfl⟩ | ⟨hp, hq, rfl⟩)
        · rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
          rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
          subst p₁; subst p₂; subst q₁; subst q₂
          exact ⟨hσj, rfl⟩
        · rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
          rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
          subst p₁; subst p₂; subst q₁; subst q₂
          exact ⟨hσ₁j, hm_sym⟩
    have hpair :
        M (i₁, j) (i₁, l) * ((Equiv.Perm.sign σ₀ : ℤ) : F) +
          M (i₂, j) (i₂, l) * ((Equiv.Perm.sign σ₁ : ℤ) : F) = 0 := by
      let term : Fin n × Fin n → F := fun p =>
        ∑ q : Fin n × Fin n, ∑ σ : Equiv.Perm (Fin n),
          if σ p.2 = p.1 ∧ detShiftMonom σ p.2 q.1 q.2 = m then
            M p q * ((Equiv.Perm.sign σ : ℤ) : F)
          else 0
      have hpair_set : ∑ p ∈ ({(i₁, j), (i₂, j)} : Finset (Fin n × Fin n)), term p = 0 := by
        have hm' : ∑ p : Fin n × Fin n, term p = 0 := hm
        rw [← hm']
        refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
        refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun σ _ => ?_
        have hnot : ¬ (σ p.2 = p.1 ∧ detShiftMonom σ p.2 q.1 q.2 = m) := by
          rw [hclass]; rintro (h | h) <;> exact hp (by simp [h.1])
        simp [hnot]
      have hne_p : (i₁, j) ≠ (i₂, j) := fun h => hi (congrArg Prod.fst h)
      rw [Finset.sum_pair hne_p] at hpair_set
      have hterm : ∀ (i₀ : Fin n) (σ' : Equiv.Perm (Fin n)),
          (∀ q σ, (σ j = i₀ ∧ detShiftMonom σ j q.1 q.2 = m) ↔ q = (i₀, l) ∧ σ = σ') →
          term (i₀, j) = M (i₀, j) (i₀, l) * ((Equiv.Perm.sign σ' : ℤ) : F) := by
        intro i₀ σ' hiff
        dsimp only [term]
        rw [Finset.sum_eq_single (i₀, l)]
        · rw [Finset.sum_eq_single σ']
          · simp [(hiff (i₀, l) σ').mpr ⟨rfl, rfl⟩]
          · intro σ _ hσ; simp [hiff (i₀, l) σ, hσ]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro q _ hq
          exact Finset.sum_eq_zero fun σ _ => by simp [hiff q σ, hq]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hterm i₁ σ₀ fun q σ => by
            rw [hclass (i₁, j) q σ]; constructor
            · rintro (⟨_, hq, hσ⟩ | ⟨hp, _⟩)
              · exact ⟨hq, hσ⟩
              · exact absurd (congrArg Prod.fst hp) hi
            · rintro ⟨hq, hσ⟩; exact Or.inl ⟨rfl, hq, hσ⟩,
          hterm i₂ σ₁ fun q σ => by
            rw [hclass (i₂, j) q σ]; constructor
            · rintro (⟨hp, _⟩ | ⟨_, hq, hσ⟩)
              · exact absurd (congrArg Prod.fst hp).symm hi
              · exact ⟨hq, hσ⟩
            · rintro ⟨hq, hσ⟩; exact Or.inr ⟨rfl, hq, hσ⟩] at hpair_set
      exact hpair_set
    have hsign1 : ((Equiv.Perm.sign σ₁ : ℤ) : F) = -((Equiv.Perm.sign σ₀ : ℤ) : F) := by
      simp [σ₁, Equiv.Perm.sign_swap hjl]
    rw [hsign1] at hpair
    have hsign0 : ((Equiv.Perm.sign σ₀ : ℤ) : F) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
    have hdiff : (M (i₁, j) (i₁, l) - M (i₂, j) (i₂, l)) *
        ((Equiv.Perm.sign σ₀ : ℤ) : F) = 0 := by
      calc
        (M (i₁, j) (i₁, l) - M (i₂, j) (i₂, l)) * ((Equiv.Perm.sign σ₀ : ℤ) : F)
            = M (i₁, j) (i₁, l) * ((Equiv.Perm.sign σ₀ : ℤ) : F) +
                M (i₂, j) (i₂, l) * -((Equiv.Perm.sign σ₀ : ℤ) : F) := by ring
        _ = 0 := hpair
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsign0)

/-- For `n ≥ 2` and `char(F) ∤ n`, the Lie algebra of
`Det_n` equals `L_row ⊔ L_col` (internal direct sum `L_row ⊕ L_col`). -/
theorem polyLieAlgebra_detPoly_eq_sup {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (hchar : ¬ ringChar F ∣ n) :
    (polyLieAlgebra (detPoly F n)).toSubmodule =
      (LRow F n).toSubmodule ⊔ (LCol F n).toSubmodule := by
  apply le_antisymm
  · intro M hM
    have hcoeff : ∀ m, (lieDeriv M (detPoly F n)).coeff m = 0 := by
      intro m
      simp [mem_polyLieAlgebra_iff.mp hM]
    -- Step 1: Off-block entries `M (i, j) (k, l) = 0` when `i ≠ k` and `j ≠ l`.
    have hoff : ∀ i j k l : Fin n, i ≠ k → j ≠ l → M (i, j) (k, l) = 0 := by
      intro i j k l hik hjl
      rcases exists_perm_pair hik hjl with ⟨σ₀, hσj, hσl⟩
      let m := detShiftMonom σ₀ j k l
      have hm := hcoeff m
      rw [coeff_lieDeriv_detPoly] at hm
      have huniq : ∀ p q : Fin n × Fin n, ∀ σ : Equiv.Perm (Fin n),
          (σ p.2 = p.1 ∧ detShiftMonom σ p.2 q.1 q.2 = m) ↔
            p = (i, j) ∧ q = (k, l) ∧ σ = σ₀ := by
        intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ σ
        constructor
        · rintro ⟨hσp, hmeq⟩
          have hr_i := congrArg (fun x => rowDeg x i) hmeq
          rw [rowDeg_detShiftMonom, rowDeg_detShiftMonom, hσj, hσp] at hr_i
          have hp1 : p₁ = i := by
            by_contra h
            simp [h, hik.symm] at hr_i
          have hc_j := congrArg (fun x => colDeg x j) hmeq
          rw [colDeg_detShiftMonom, colDeg_detShiftMonom] at hc_j
          have hp2 : p₂ = j := by
            by_contra h
            simp [h, hjl.symm] at hc_j
          subst p₁; subst p₂
          have hkl_val : m (k, l) = 2 := by
            rw [detShiftMonom_apply, hσl]; simp [hjl.symm]
          have hkl_eq := congrArg (fun x => x (k, l)) hmeq
          rw [detShiftMonom_apply] at hkl_eq
          have hq : q₁ = k ∧ q₂ = l := by
            have hsum2 : (if q₁ = k ∧ q₂ = l then 1 else 0) +
                (if l ≠ j ∧ σ l = k then 1 else 0) = 2 := hkl_eq.trans hkl_val
            by_contra hnot
            simp [hnot] at hsum2
            split_ifs at hsum2; omega
          rcases hq with ⟨hq1, hq2⟩
          subst q₁; subst q₂
          have hσeq : σ = σ₀ := by
            refine Equiv.ext fun c => ?_
            by_cases hcj : c = j
            · subst c; exact hσp.trans hσj.symm
            · have hval := congrArg (fun x => x (σ₀ c, c)) hmeq
              rw [detShiftMonom_apply, detShiftMonom_apply] at hval
              by_cases hcl : c = l
              · subst c
                rw [hσl] at hval
                simp only [hjl.symm, ne_eq, not_false_eq_true, true_and, and_self, ↓reduceIte,
                  Nat.add_left_cancel_iff] at hval
                by_contra hne
                rw [hσl] at hne
                simp [hne] at hval
              · have h1 : ¬ (k = σ₀ c ∧ l = c) := fun h => hcl h.2.symm
                simp only [h1, ↓reduceIte, zero_add, hcj, ne_eq, not_false_eq_true, true_and]
                  at hval
                by_contra hne; simp [hne] at hval
          exact ⟨rfl, rfl, hσeq⟩
        · rintro ⟨hp, hq, rfl⟩
          rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
          rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
          subst p₁; subst p₂; subst q₁; subst q₂
          exact ⟨hσj, rfl⟩
      have hsingle : M (i, j) (k, l) * ((Equiv.Perm.sign σ₀ : ℤ) : F) = 0 := by
        rw [Finset.sum_eq_single (i, j)] at hm
        · rw [Finset.sum_eq_single (k, l)] at hm
          · rw [Finset.sum_eq_single σ₀] at hm
            · simpa [hσj, m] using hm
            · intro σ _ hσ
              have hnot : ¬ (σ j = i ∧ detShiftMonom σ j k l = m) := by
                rw [huniq (i, j) (k, l) σ]; rintro ⟨_, _, h⟩; exact hσ h
              simp [hnot]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro q _ hq
            refine Finset.sum_eq_zero fun σ _ => ?_
            have hnot : ¬ (σ j = i ∧ detShiftMonom σ j q.1 q.2 = m) := by
              rw [huniq (i, j) q σ]; rintro ⟨_, h, _⟩; exact hq h
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro p _ hp
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun σ _ => ?_
          have hnot : ¬ (σ p.2 = p.1 ∧ detShiftMonom σ p.2 q.1 q.2 = m) := by
            rw [huniq p q σ]; rintro ⟨h, _, _⟩; exact hp h
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsign : ((Equiv.Perm.sign σ₀ : ℤ) : F) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
      exact (mul_eq_zero.mp hsingle).resolve_right hsign
    -- Step 2: Column and row off-diagonal invariance via `col_offdiag_invariant` + transpose.
    have hcol_inv : ∀ i₁ i₂ j l : Fin n, j ≠ l → M (i₁, j) (i₁, l) = M (i₂, j) (i₂, l) :=
      col_offdiag_invariant hM
    have hrow_inv : ∀ i k j₁ j₂ : Fin n, i ≠ k → M (i, j₁) (k, j₁) = M (i, j₂) (k, j₂) := by
      intro i k j₁ j₂ hik
      let M' := (transposePermMatrix F n).val * M * (transposePermMatrix F n)⁻¹.val
      have hM' : M' ∈ polyLieAlgebra (detPoly F n) := by
        have hconj := polyLieAlgebra_linearSubst (transposePermMatrix F n) (detPoly F n)
        rw [linearSubst_transposePermMatrix_detPoly] at hconj
        have hM0 : M ∈ polyLieAlgebra (detPoly F n) := hM
        rw [hconj, mem_conjLieSubalgebra_iff] at hM0
        exact hM0
      have hM'_apply : ∀ a b c d : Fin n, M' (a, b) (c, d) = M (b, a) (d, c) := by
        intro a b c d
        have hleft : ∀ p q : Fin n × Fin n,
            ((transposePermMatrix F n).val * M) p q = M (p.2, p.1) q := by
          intro ⟨x, y⟩ q
          simp only [Matrix.mul_apply]
          rw [Finset.sum_eq_single (y, x)]
          · simp [transposePermMatrix]
          · rintro ⟨u, v⟩ _ huv
            have h : ¬ (x = v ∧ y = u) := fun ⟨h1, h2⟩ => huv (Prod.ext h2.symm h1.symm)
            simp [transposePermMatrix, h]
          · intro h; exact absurd (Finset.mem_univ _) h
        change ∑ q : Fin n × Fin n, ((transposePermMatrix F n).val * M) (a, b) q *
            (transposePermMatrix F n)⁻¹.val q (c, d) = M (b, a) (d, c)
        rw [Finset.sum_eq_single (d, c)]
        · rw [hleft]; simp [transposePermMatrix]
        · rintro ⟨u, v⟩ _ huv
          have h : ¬ (u = d ∧ v = c) := fun ⟨h1, h2⟩ => huv (Prod.ext h1 h2)
          simp [transposePermMatrix, h]
        · intro h; exact absurd (Finset.mem_univ _) h
      simpa [hM'_apply] using col_offdiag_invariant hM' j₁ j₂ i k hik
    -- Step 3: Diagonal sum condition: `∑ c, M (σ c, c) (σ c, c) = 0` for all `σ ∈ S_n`.
    have hdiag_sum : ∀ σ : Equiv.Perm (Fin n), ∑ c : Fin n, M (σ c, c) (σ c, c) = 0 := by
      intro σ₀
      let m : (Fin n × Fin n) →₀ ℕ := ∑ c : Fin n, Finsupp.single (σ₀ c, c) 1
      have hm := hcoeff m
      rw [coeff_lieDeriv_detPoly] at hm
      have hm_apply : ∀ r c : Fin n, m (r, c) = if σ₀ c = r then 1 else 0 := by
        intro r c
        simp only [m, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_single c]
        · simp
        · intro t _ htc; simp [htc]
        · intro h; exact absurd (Finset.mem_univ c) h
      have hrow_m : ∀ r : Fin n, rowDeg m r = 1 := by
        intro r; unfold rowDeg; simp_rw [hm_apply]
        rw [Finset.sum_eq_single (σ₀.symm r)]
        · simp
        · intro c _ hc
          have hne : σ₀ c ≠ r := fun h => hc (by rw [← h, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcol_m : ∀ c : Fin n, colDeg m c = 1 := by
        intro c; unfold colDeg; simp_rw [hm_apply]
        rw [Finset.sum_eq_single (σ₀ c)]
        · simp
        · intro r _ hr; simp [hr.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcond : ∀ p q : Fin n × Fin n, ∀ σ : Equiv.Perm (Fin n),
          (σ p.2 = p.1 ∧ detShiftMonom σ p.2 q.1 q.2 = m) ↔
            q = p ∧ σ = σ₀ ∧ p.1 = σ₀ p.2 := by
        intro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ σ
        constructor
        · rintro ⟨hσp, hmeq⟩
          have hr := congrArg (fun x => rowDeg x p₁) hmeq
          rw [rowDeg_detShiftMonom, hσp, hrow_m p₁] at hr
          have hq1 : q₁ = p₁ := by by_contra h; simp [h] at hr
          have hc := congrArg (fun x => colDeg x p₂) hmeq
          rw [colDeg_detShiftMonom, hcol_m p₂] at hc
          have hq2 : q₂ = p₂ := by by_contra h; simp [h] at hc
          subst q₁; subst q₂
          have hσeq : σ = σ₀ := by
            refine Equiv.ext fun c => ?_
            have hval := congrArg (fun x => x (σ c, c)) hmeq
            rw [detShiftMonom_apply, hm_apply] at hval
            by_cases hcp : c = p₂
            · subst c
              rw [hσp] at hval ⊢
              simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
                at hval
              by_contra hne
              have : ¬ σ₀ p₂ = p₁ := fun h => hne h.symm
              simp [this] at hval
            · simp only [hcp, ne_eq, not_false_eq_true, true_and, ↓reduceIte] at hval
              have hle : 1 ≤ (if σ₀ c = σ c then 1 else 0) := by
                have h1 : 1 ≤ (if p₁ = σ c ∧ p₂ = c then 1 else 0) + 1 := Nat.le_add_left _ _
                exact h1.trans_eq hval
              by_contra hne
              have : ¬ σ₀ c = σ c := fun h => hne h.symm
              simp [this] at hle
          subst σ
          exact ⟨rfl, rfl, hσp.symm⟩
        · rintro ⟨hq, rfl, hp1⟩
          rcases Prod.mk.inj hq with ⟨hq1, hq2⟩
          subst q₁; subst q₂
          refine ⟨hp1.symm, ?_⟩
          ext ⟨r, c⟩
          rw [detShiftMonom_apply, hm_apply, hp1]
          by_cases hc : c = p₂
          · subst c; simp
          · have hc' : ¬ p₂ = c := fun h => hc h.symm
            simp [hc, hc']
      have htot : (∑ c : Fin n, M (σ₀ c, c) (σ₀ c, c)) *
          ((Equiv.Perm.sign σ₀ : ℤ) : F) = 0 := by
        rw [Finset.sum_mul, ← hm]
        symm
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single (σ₀ c)]
        · rw [Finset.sum_eq_single (σ₀ c, c)]
          · rw [Finset.sum_eq_single σ₀]
            · have hyes : σ₀ c = σ₀ c ∧ detShiftMonom σ₀ c (σ₀ c) c = m :=
                (hcond (σ₀ c, c) (σ₀ c, c) σ₀).mpr ⟨rfl, rfl, rfl⟩
              simp [hyes]
            · intro σ _ hσ
              have : ¬ (σ c = σ₀ c ∧ detShiftMonom σ c (σ₀ c) c = m) := by
                rw [hcond (σ₀ c, c) (σ₀ c, c) σ]; rintro ⟨_, h, _⟩; exact hσ h
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro q _ hq
            refine Finset.sum_eq_zero fun σ _ => ?_
            have : ¬ (σ c = σ₀ c ∧ detShiftMonom σ c q.1 q.2 = m) := by
              rw [hcond (σ₀ c, c) q σ]; rintro ⟨h, _, _⟩; exact hq h
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun σ _ => ?_
          have : ¬ (σ c = r ∧ detShiftMonom σ c q.1 q.2 = m) := by
            rw [hcond (r, c) q σ]; rintro ⟨_, _, h⟩; exact hr h
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsign0 : ((Equiv.Perm.sign σ₀ : ℤ) : F) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
      exact (mul_eq_zero.mp htot).resolve_right hsign0
    -- Step 4: Construct `Rmat, Cmat ∈ sl_n(F)` with `M = Rmat ⊗ I_n + I_n ⊗ Cmat`.
    have hrect : ∀ i₁ i₂ j₁ j₂ : Fin n,
        M (i₁, j₁) (i₁, j₁) + M (i₂, j₂) (i₂, j₂) =
          M (i₁, j₂) (i₁, j₂) + M (i₂, j₁) (i₂, j₁) := by
      intro i₁ i₂ j₁ j₂
      by_cases hi : i₁ = i₂
      · subst hi; ring
      · by_cases hj : j₁ = j₂
        · subst hj; ring
        · rcases exists_perm_pair hi hj with ⟨σ, hσ1, hσ2⟩
          have hs1 := hdiag_sum σ
          have hs2 := hdiag_sum (σ * Equiv.swap j₁ j₂)
          have hsub : ∑ c : Fin n, M (σ c, c) (σ c, c) -
              ∑ c : Fin n, M ((σ * Equiv.swap j₁ j₂) c, c) ((σ * Equiv.swap j₁ j₂) c, c) = 0 := by
            rw [hs1, hs2, sub_self]
          rw [← Finset.sum_sub_distrib] at hsub
          have hpair : ({j₁, j₂} : Finset (Fin n)).sum
              (fun c => M (σ c, c) (σ c, c) -
                M ((σ * Equiv.swap j₁ j₂) c, c) ((σ * Equiv.swap j₁ j₂) c, c)) = 0 := by
            rw [← hsub]
            refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_
            have hc1 : c ≠ j₁ := fun h => hc (by simp [h])
            have hc2 : c ≠ j₂ := fun h => hc (by simp [h])
            simp [Equiv.swap_apply_of_ne_of_ne hc1 hc2]
          rw [Finset.sum_pair hj] at hpair
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            hσ1, hσ2] at hpair
          calc
            M (i₁, j₁) (i₁, j₁) + M (i₂, j₂) (i₂, j₂)
                = (M (i₁, j₁) (i₁, j₁) - M (i₂, j₁) (i₂, j₁) +
                    (M (i₂, j₂) (i₂, j₂) - M (i₁, j₂) (i₁, j₂))) +
                  (M (i₁, j₂) (i₁, j₂) + M (i₂, j₁) (i₂, j₁)) := by ring
            _ = M (i₁, j₂) (i₁, j₂) + M (i₂, j₁) (i₂, j₁) := by rw [hpair, zero_add]
    let i0 : Fin n := ⟨0, by omega⟩
    let α : Fin n → F := fun i => M (i, i0) (i, i0)
    let β : Fin n → F := fun j => M (i0, j) (i0, j) - M (i0, i0) (i0, i0)
    have hdiag_split : ∀ i j : Fin n, M (i, j) (i, j) = α i + β j := by
      intro i j
      have hr := hrect i i0 j i0
      dsimp only [α, β]
      calc
        M (i, j) (i, j) = (M (i, j) (i, j) + M (i0, i0) (i0, i0)) - M (i0, i0) (i0, i0) := by ring
        _ = (M (i, i0) (i, i0) + M (i0, j) (i0, j)) - M (i0, i0) (i0, i0) := by rw [hr]
        _ = M (i, i0) (i, i0) + (M (i0, j) (i0, j) - M (i0, i0) (i0, i0)) := by ring
    have hsum_αβ : (∑ i : Fin n, α i) + (∑ j : Fin n, β j) = 0 := by
      have hid := hdiag_sum 1
      simp only [Equiv.Perm.coe_one, id_eq] at hid
      simp_rw [hdiag_split, Finset.sum_add_distrib] at hid
      exact hid
    have hn0 : (n : F) ≠ 0 := fun h => hchar ((ringChar.spec F n).mp h)
    let s : F := (∑ i : Fin n, α i) / (n : F)
    let Rmat : Matrix (Fin n) (Fin n) F := Matrix.of fun i k =>
      if i = k then α i - s else M (i, i0) (k, i0)
    let Cmat : Matrix (Fin n) (Fin n) F := Matrix.of fun j l =>
      if j = l then β j + s else M (i0, j) (i0, l)
    have hRtr : Matrix.trace Rmat = 0 := by
      simp only [Matrix.trace, Matrix.diag, Rmat, Matrix.of_apply, ↓reduceIte,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [s]
      field_simp [hn0]
      ring
    have hCtr : Matrix.trace Cmat = 0 := by
      simp only [Matrix.trace, Matrix.diag, Cmat, Matrix.of_apply, ↓reduceIte,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [s]
      have hβ : ∑ j : Fin n, β j = -(∑ i : Fin n, α i) :=
        eq_neg_of_add_eq_zero_right hsum_αβ
      rw [hβ]
      field_simp [hn0]
      ring
    have hMeq : M = Rmat ⊗ₖ (1 : Matrix (Fin n) (Fin n) F) +
        (1 : Matrix (Fin n) (Fin n) F) ⊗ₖ Cmat := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Rmat, Cmat,
        Matrix.of_apply]
      by_cases hik : i = k <;> by_cases hjl : j = l
      · subst hik; subst hjl
        simp only [↓reduceIte, mul_one, one_mul]
        rw [hdiag_split i j]; ring
      · subst hik
        simp only [↓reduceIte, hjl, mul_zero, one_mul, zero_add]
        exact hcol_inv i i0 j l hjl
      · subst hjl
        simp only [hik, ↓reduceIte, mul_one, zero_mul, add_zero]
        exact hrow_inv i k j i0 hik
      · simp only [hik, hjl, ↓reduceIte, mul_zero, zero_mul, add_zero]
        exact hoff i j k l hik hjl
    rw [hMeq]
    exact Submodule.add_mem_sup ((mem_LRow_iff F).mpr ⟨Rmat, hRtr, rfl⟩)
      ((mem_LCol_iff F).mpr ⟨Cmat, hCtr, rfl⟩)
  · exact sup_le (LRow_le_polyLieAlgebra_detPoly n) (LCol_le_polyLieAlgebra_detPoly n)

/-- Conjugated decomposition of the Lie algebra for `f = Det_n(A · x)`:
`g_f = F_row(A) ⊔ F_col(A)` with `Disjoint F_row(A) F_col(A)`. -/
theorem polyLieAlgebra_detEquiv_eq_sup {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (hchar : ¬ ringChar F ∣ n) (A : Matrix.GeneralLinearGroup (Fin n × Fin n) F) :
    (polyLieAlgebra (linearSubst A.val (detPoly F n))).toSubmodule =
      (FRow F A).toSubmodule ⊔ (FCol F A).toSubmodule ∧
    Disjoint (FRow F A).toSubmodule (FCol F A).toSubmodule := by
  have h1 := polyLieAlgebra_linearSubst A (detPoly F n)
  have hdet := polyLieAlgebra_detPoly_eq_sup (F := F) hn hchar
  have hdisj := disjoint_LRow_LCol (F := F) (by omega : 0 < n) hchar
  have hconj1 : ∀ Z, A.val * (A⁻¹.val * Z * A.val) * A⁻¹.val = Z := fun Z => by
    simp [Matrix.mul_assoc]
  have hconj2 : ∀ Z, A⁻¹.val * (A.val * Z * A⁻¹.val) * A.val = Z := fun Z => by
    simp [Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · ext M; constructor
    · intro hM
      have hM' : A.val * M * A⁻¹.val ∈ (LRow F n).toSubmodule ⊔ (LCol F n).toSubmodule := by
        rw [← hdet]; exact (mem_conjLieSubalgebra_iff F A _ M).mp (h1 ▸ hM)
      rcases Submodule.mem_sup.mp hM' with ⟨x, hx, y, hy, hxy⟩
      refine Submodule.mem_sup.mpr ⟨A⁻¹.val * x * A.val, ?_, A⁻¹.val * y * A.val, ?_, ?_⟩
      · exact (mem_conjLieSubalgebra_iff F A (LRow F n) _).mpr (by rw [hconj1]; exact hx)
      · exact (mem_conjLieSubalgebra_iff F A (LCol F n) _).mpr (by rw [hconj1]; exact hy)
      · rw [← add_mul, ← mul_add, hxy, hconj2]
    · intro hM
      rcases Submodule.mem_sup.mp hM with ⟨x, hx, y, hy, rfl⟩
      rw [h1]
      change x + y ∈ conjLieSubalgebra F A (polyLieAlgebra (detPoly F n))
      rw [mem_conjLieSubalgebra_iff]
      simpa [mul_add, add_mul] using (polyLieAlgebra (detPoly F n)).add_mem
        (LRow_le_polyLieAlgebra_detPoly n ((mem_conjLieSubalgebra_iff F A _ _).mp hx))
        (LCol_le_polyLieAlgebra_detPoly n ((mem_conjLieSubalgebra_iff F A _ _).mp hy))
  · rw [Submodule.disjoint_def]; intro M h1M h2M
    have hzero : A.val * M * A⁻¹.val = 0 := Submodule.disjoint_def.mp hdisj _
      ((mem_conjLieSubalgebra_iff F A _ _).mp h1M) ((mem_conjLieSubalgebra_iff F A _ _).mp h2M)
    rw [← hconj2 M, hzero]; simp

/-- Dimension of `g_{Det_n}` is `2 (n² - 1)` when `n ≥ 2` and `char(F) ∤ n`. -/
theorem finrank_polyLieAlgebra_detPoly {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (hchar : ¬ ringChar F ∣ n) :
    Module.finrank F (polyLieAlgebra (detPoly F n)) = 2 * (n * n - 1) := by
  have hsup := polyLieAlgebra_detPoly_eq_sup (F := F) hn hchar
  have hdisj := disjoint_LRow_LCol (F := F) (by omega : 0 < n) hchar
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (LRow F n).toSubmodule (LCol F n).toSubmodule
  rw [hdisj.eq_bot, finrank_bot, add_zero, ← hsup] at hadd
  change Module.finrank F (polyLieAlgebra (detPoly F n)).toSubmodule = 2 * (n * n - 1)
  have h1 : Module.finrank F (LRow F n).toSubmodule = Module.finrank F (LRow F n) := rfl
  have h2 : Module.finrank F (LCol F n).toSubmodule = Module.finrank F (LCol F n) := rfl
  rw [hadd, h1, h2, finrank_LRow (by omega : 0 < n), finrank_LCol (by omega : 0 < n)]
  omega


end CslibFrontier.Computability.Circuit.Arithmetic
