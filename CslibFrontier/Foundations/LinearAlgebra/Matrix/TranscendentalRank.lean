module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Transcendental Linear Perturbation Rank Bounds

This module proves that the leading coefficient of the determinant of a linear matrix pencil
`X • B + C` over a polynomial ring `R[X]` equals `det B`, and deduces a rank lower bound for
matrices of the form `α • B + C` over a field extension `G / F` whenever `α` is algebraically
independent over `F` from the entries of `B` and `C`.

## Main results

* `Matrix.coeff_det_X_smul_add`: the degree-`r` coefficient of `det (X • B + C)` over `R[X]`
  equals `det B`.
* `Matrix.rank_add_smul_ge_of_algebraicIndependent`: over a field extension `G / F` with an
  algebraically independent family `A' : ι → G`, adding a matrix whose entries depend only on
  variables other than `v` cannot decrease rank below that of the `A' v`-coefficient matrix.
-/

public section

open scoped Matrix

namespace Matrix

/-- The degree-`s.card` coefficient of `∏ i ∈ s, (X * C (a i) + C (b i))` is `∏ i ∈ s, a i`, and
all higher coefficients vanish. -/
private theorem coeff_prod_X_mul_C_add_C_and_vanish {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, (Polynomial.X * Polynomial.C (a i) + Polynomial.C (b i))).coeff s.card =
        ∏ i ∈ s, a i ∧
      ∀ k, s.card < k →
        (∏ i ∈ s, (Polynomial.X * Polynomial.C (a i) + Polynomial.C (b i))).coeff k = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k hk => ?_⟩
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
  | insert x s hx ih =>
    set p : Polynomial R := ∏ i ∈ s, (Polynomial.X * Polynomial.C (a i) + Polynomial.C (b i))
    have hprod : ∏ i ∈ insert x s, (Polynomial.X * Polynomial.C (a i) + Polynomial.C (b i)) =
        (Polynomial.X * Polynomial.C (a x) + Polynomial.C (b x)) * p :=
      Finset.prod_insert hx
    have hstep (k : ℕ) :
        ((Polynomial.X * Polynomial.C (a x) + Polynomial.C (b x)) * p).coeff (k + 1) =
          a x * p.coeff k + b x * p.coeff (k + 1) := by
      rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rw [hprod, Finset.card_insert_of_notMem hx]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hstep, ih.1, ih.2 (s.card + 1) (Nat.lt_succ_self _), mul_zero, add_zero,
        Finset.prod_insert hx]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hstep, ih.2 k' (by omega), ih.2 (k' + 1) (by omega), mul_zero, mul_zero, add_zero]

/-- The degree-`r` coefficient of `det (X • B + C)` for `r × r` matrices `B, C` over a commutative
ring equals `det B`. -/
theorem coeff_det_X_smul_add {R : Type*} [CommRing R] {r : ℕ}
    (B C : Matrix (Fin r) (Fin r) R) :
    ((Polynomial.X : Polynomial R) • B.map Polynomial.C + C.map Polynomial.C).det.coeff r =
      B.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  change (Polynomial.lcoeff R r) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hterm : (Polynomial.lcoeff R r)
      (∏ i : Fin r,
        ((Polynomial.X : Polynomial R) • B.map Polynomial.C + C.map Polynomial.C) (σ i) i) =
      ∏ i : Fin r, B (σ i) i := by
    rw [Polynomial.lcoeff_apply]
    have hlen : (Finset.univ : Finset (Fin r)).card = r := by simp
    have hprod := (coeff_prod_X_mul_C_add_C_and_vanish (Finset.univ : Finset (Fin r))
      (fun i => B (σ i) i) (fun i => C (σ i) i)).1
    rw [hlen] at hprod
    convert hprod using 3
    ext i
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul]
    exact hterm
  · rw [hs, Units.smul_def, Units.smul_def, Units.val_neg, Units.val_one,
      neg_one_zsmul, neg_one_zsmul, map_neg, hterm]

/-- An `MvPolynomial` not containing variable `v` maps to a constant polynomial under the
univariate splitting equivalence at `v`. -/
private theorem exists_C_of_notMem_vars {F : Type*} [CommSemiring F] {ι : Type*} [DecidableEq ι]
    (v : ι) (p : MvPolynomial ι F) (hp : v ∉ p.vars) :
    ∃ q : MvPolynomial {w : ι // w ≠ v} F,
      (MvPolynomial.optionEquivLeft F {w : ι // w ≠ v})
        ((MvPolynomial.renameEquiv F (Equiv.optionSubtypeNe v).symm) p) = Polynomial.C q := by
  classical
  let e : MvPolynomial ι F →ₐ[F] Polynomial (MvPolynomial {w : ι // w ≠ v} F) :=
    (MvPolynomial.optionEquivLeft F {w : ι // w ≠ v}).toAlgHom.comp
      (MvPolynomial.renameEquiv F (Equiv.optionSubtypeNe v).symm).toAlgHom
  change ∃ q, e p = Polynomial.C q
  have hmem : p ∈ MvPolynomial.supported F {w : ι | w ≠ v} := by
    rw [MvPolynomial.mem_supported]
    intro w hw
    exact fun h => hp (h ▸ Finset.mem_coe.mp hw)
  rw [MvPolynomial.supported_eq_range_rename] at hmem
  obtain ⟨p', hp'⟩ := hmem
  rw [← hp']
  clear hp hp'
  refine ⟨p', ?_⟩
  change e (MvPolynomial.rename Subtype.val p') = Polynomial.C p'
  induction p' using MvPolynomial.induction_on with
  | C a => simp [e]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f w hf =>
    simp only [map_mul, hf]
    have hX : e (MvPolynomial.rename Subtype.val (MvPolynomial.X w)) =
        Polynomial.C (MvPolynomial.X w) := by
      simp [e, MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_of_ne w.2]
    rw [hX, ← map_mul]

/-- **Transcendental matrix-perturbation rank bound**: if `A' : ι → G` is algebraically independent
over `F` and the polynomial-entry matrices `B₀, C₀` do not involve variable `v : ι`, then
`rank (A' v • B + C) ≥ rank B` for the evaluations `B, C` of `B₀, C₀` at `A'`. -/
theorem rank_add_smul_ge_of_algebraicIndependent
    {F G : Type*} [Field F] [Field G] [Algebra F G]
    {ι m n : Type*} [Finite m] [Fintype n]
    {A' : ι → G} (hInd : AlgebraicIndependent F A')
    (v : ι) (B₀ C₀ : Matrix m n (MvPolynomial ι F))
    (hB₀ : ∀ i j, v ∉ (B₀ i j).vars) (hC₀ : ∀ i j, v ∉ (C₀ i j).vars) :
    (B₀.map (MvPolynomial.aeval A')).rank ≤
      (A' v • B₀.map (MvPolynomial.aeval A') + C₀.map (MvPolynomial.aeval A')).rank := by
  classical
  have := Fintype.ofFinite m
  set φ : MvPolynomial ι F →+* G := (MvPolynomial.aeval A').toRingHom
  set B : Matrix m n G := B₀.map φ
  set C : Matrix m n G := C₀.map φ
  set r := B.rank
  obtain ⟨rows, cols, _, _, hdetB⟩ := Matrix.exists_submatrix_det_ne_zero B
  set B₁ : Matrix (Fin r) (Fin r) (MvPolynomial ι F) := B₀.submatrix rows cols
  set C₁ : Matrix (Fin r) (Fin r) (MvPolynomial ι F) := C₀.submatrix rows cols
  set M₀ : Matrix (Fin r) (Fin r) (MvPolynomial ι F) :=
    (MvPolynomial.X v : MvPolynomial ι F) • B₁ + C₁
  have hB₁_det : B₁.det ≠ 0 := by
    intro h0
    apply hdetB
    have hsub : B.submatrix rows cols = B₁.map φ := rfl
    have hmap_det : φ B₁.det = (B₁.map φ).det := RingHom.map_det φ B₁
    rw [hsub, ← hmap_det, h0, map_zero]
  let e : MvPolynomial ι F ≃ₐ[F] Polynomial (MvPolynomial {w : ι // w ≠ v} F) :=
    (MvPolynomial.renameEquiv F (Equiv.optionSubtypeNe v).symm).trans
      (MvPolynomial.optionEquivLeft F {w : ι // w ≠ v})
  have hB' : ∀ i j : Fin r, ∃ q, e (B₁ i j) = Polynomial.C q := fun i j =>
    exists_C_of_notMem_vars v (B₁ i j) (hB₀ (rows i) (cols j))
  have hC' : ∀ i j : Fin r, ∃ q, e (C₁ i j) = Polynomial.C q := fun i j =>
    exists_C_of_notMem_vars v (C₁ i j) (hC₀ (rows i) (cols j))
  choose B' hB'eq using hB'
  choose C' hC'eq using hC'
  have hM₀_map : M₀.map e.toRingHom =
      (Polynomial.X : Polynomial (MvPolynomial {w : ι // w ≠ v} F)) •
        (Matrix.of B').map Polynomial.C + (Matrix.of C').map Polynomial.C := by
    refine Matrix.ext fun i j => ?_
    have hcoe (p : MvPolynomial ι F) : e.toRingHom p = e p := rfl
    rw [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.of_apply, smul_eq_mul]
    simp only [M₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hcoe, map_add, map_mul,
      hB'eq, hC'eq]
    have hev : e (MvPolynomial.X v) = Polynomial.X := by simp [e]
    rw [hev]
  have hB'_det : (Matrix.of B').det ≠ 0 := by
    intro h0
    apply hB₁_det
    apply e.injective
    rw [map_zero]
    have hmapB : B₁.map e.toRingHom = (Matrix.of B').map Polynomial.C := by
      refine Matrix.ext fun i j => ?_
      exact hB'eq i j
    have h1 : e B₁.det = (B₁.map e.toRingHom).det := RingHom.map_det e.toRingHom B₁
    have h2 : Polynomial.C (Matrix.of B').det = ((Matrix.of B').map Polynomial.C).det :=
      RingHom.map_det Polynomial.C (Matrix.of B')
    rw [h1, hmapB, ← h2, h0, map_zero]
  have hM₀_det : M₀.det ≠ 0 := by
    intro h0
    apply hB'_det
    have h1 : (e M₀.det).coeff r = (Matrix.of B').det := by
      have hdet : e M₀.det = (M₀.map e.toRingHom).det := RingHom.map_det e.toRingHom M₀
      rw [hdet, hM₀_map, coeff_det_X_smul_add]
    rw [← h1, h0, map_zero, Polynomial.coeff_zero]
  have hdet_eval : ((A' v • B + C).submatrix rows cols).det ≠ 0 := by
    have hsub : (A' v • B + C).submatrix rows cols = M₀.map φ := by
      ext i j
      simp [M₀, B, C, B₁, C₁, φ]
    have hmap_det : φ M₀.det = (M₀.map φ).det := RingHom.map_det φ M₀
    rw [hsub, ← hmap_det]
    exact fun h0 => hM₀_det (algebraicIndependent_iff.mp hInd M₀.det h0)
  have hunit : IsUnit ((A' v • B + C).submatrix rows cols) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_eval)
  obtain ⟨u, hu⟩ := hunit
  have hB_eq : B₀.map (MvPolynomial.aeval A') = B := rfl
  have hC_eq : C₀.map (MvPolynomial.aeval A') = C := rfl
  rw [hB_eq, hC_eq]
  calc B.rank = Fintype.card (Fin r) := (Fintype.card_fin r).symm
    _ = (1 : Matrix (Fin r) (Fin r) G).rank := (Matrix.rank_one).symm
    _ = ((A' v • B + C).submatrix rows cols * u.inv).rank := by
          rw [← hu]; exact congrArg Matrix.rank u.mul_inv.symm
    _ ≤ ((A' v • B + C).submatrix rows cols).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (A' v • B + C).rank := Matrix.rank_submatrix_le _ _ _

end Matrix
