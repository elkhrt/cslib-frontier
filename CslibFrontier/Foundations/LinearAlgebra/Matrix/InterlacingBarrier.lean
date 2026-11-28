/-
Copyright (c) 2026 The PanMath contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PanMath contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.RealStability
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnivariateInterlacing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Mixed Characteristic Polynomials and Interlacing Barrier Selection

This module proves deterministic spectral partitioning for isotropic two-valued families of
rank-one real matrices via mixed characteristic polynomials and binary interlacing families
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Rank-one multilinearity of the determinant**: for any square matrix `M` over a commutative
   `ℝ`-algebra, `(M + vecMulVec u v).det = M.det + detDeriv M (vecMulVec u v)`, where
   `detDeriv M A = ∑ j, (M.updateCol j (A · j)).det` is linear in `A`.
2. **Mixed characteristic polynomial identity**: for a two-valued family of vectors
   `w : Fin m → Bool → d → ℝ`, the expected characteristic polynomial over uniform random signs
   equals the mixed characteristic polynomial
   `∏_{i} (1 - ∂_i) det(x • 1 + ∑ i, z_i • A_i)|_{z = 0}` where
   `A_i = (1/2) • (w_i(false) w_i(false)ᵀ + w_i(true) w_i(true)ᵀ)`.
3. **Barrier-method root bound and binary interlacing selection**: assuming `∑ i, A_i = 1` and
   `‖w_i(b)‖² ≤ ε`, an `m`-step barrier shift bounds all roots of the mixed characteristic
   polynomial by `(1 + √ε)²`, and walking down the binary interlacing tree produces a
   deterministic choice `σ : Fin m → Bool` with
   `∑ i, w_i(σ_i) w_i(σ_i)ᵀ ≤ (1 + √ε)² • 1` (`exists_twoValued_rankOne_sum_le`).

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.exists_twoValued_rankOne_sum_le`:
  deterministic spectral upper bound `(1 + √ε)² • 1` for isotropic two-valued rank-one families.
-/

public section

open Finset Polynomial
open scoped BigOperators Matrix MatrixOrder

namespace CslibFrontier.Foundations.LinearAlgebra.Matrix

/-! ### 1. Rank-One Multilinearity and Differential Determinant Identity -/

section DetMultilinearity

private def detDeriv {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (M A : _root_.Matrix d d R) : R :=
  ∑ j : d, (M.updateCol j (fun a ↦ A a j)).det

private lemma detDeriv_add_right {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (M A B : _root_.Matrix d d R) :
    detDeriv M (A + B) = detDeriv M A + detDeriv M B := by
  simp only [detDeriv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : (fun a ↦ (A + B) a j) = (fun a ↦ A a j) + (fun a ↦ B a j) := rfl
  rw [hcol, _root_.Matrix.det_updateCol_add]

private lemma detDeriv_smul_right {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (M A : _root_.Matrix d d R) (c : R) :
    detDeriv M (c • A) = c * detDeriv M A := by
  simp only [detDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : (fun a ↦ (c • A) a j) = c • (fun a ↦ A a j) := rfl
  rw [hcol, _root_.Matrix.det_updateCol_smul]

private lemma det_add_eq_sum_subsets {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (M A : _root_.Matrix d d R) :
    (M + A).det =
      ∑ S : Finset d, ∑ σ : Equiv.Perm d,
        Equiv.Perm.sign σ • ((∏ i ∈ S, A (σ i) i) * (∏ i ∈ Sᶜ, M (σ i) i)) := by
  rw [_root_.Matrix.det_apply]
  have hexp : ∀ σ : Equiv.Perm d,
      ∏ i : d, (M + A) (σ i) i =
        ∑ S : Finset d, (∏ i ∈ S, A (σ i) i) * (∏ i ∈ Sᶜ, M (σ i) i) := fun σ ↦ by
    have h1 : ∀ i : d, (M + A) (σ i) i = A (σ i) i + M (σ i) i := fun i ↦ by
      rw [_root_.Matrix.add_apply, add_comm]
    simp_rw [h1]
    rw [Fintype.prod_add]
  simp_rw [hexp, Finset.smul_sum]
  exact Finset.sum_comm

private lemma subset_det_term_empty {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (M A : _root_.Matrix d d R) :
    (∑ σ : Equiv.Perm d,
        Equiv.Perm.sign σ • ((∏ i ∈ (∅ : Finset d), A (σ i) i) *
          (∏ i ∈ (∅ : Finset d)ᶜ, M (σ i) i))) = M.det := by
  rw [_root_.Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp

private lemma subset_det_term_singleton {d R : Type*} [Fintype d] [DecidableEq d] [CommRing R]
    (M A : _root_.Matrix d d R) (j : d) :
    (∑ σ : Equiv.Perm d,
        Equiv.Perm.sign σ • ((∏ i ∈ ({j} : Finset d), A (σ i) i) *
          (∏ i ∈ ({j} : Finset d)ᶜ, M (σ i) i))) =
      (M.updateCol j (fun a ↦ A a j)).det := by
  rw [_root_.Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [Finset.prod_singleton, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hj : (M.updateCol j (fun a ↦ A a j)) (σ j) j = A (σ j) j := by
    simp
  rw [hj]
  congr 1
  have hcompl : ({j} : Finset d)ᶜ = Finset.univ.erase j := by
    ext i; simp [eq_comm]
  rw [hcompl]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp [Finset.ne_of_mem_erase hi]

private lemma subset_det_term_vecMulVec_eq_zero {d R : Type*} [Fintype d] [DecidableEq d]
    [CommRing R] [Algebra ℝ R] (M : _root_.Matrix d d R) (u v : d → R)
    {S : Finset d} (hS : 2 ≤ S.card) :
    (∑ σ : Equiv.Perm d,
        Equiv.Perm.sign σ • ((∏ i ∈ S, (_root_.Matrix.vecMulVec u v) (σ i) i) *
          (∏ i ∈ Sᶜ, M (σ i) i))) = 0 := by
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let τ : Equiv.Perm d := Equiv.swap j₁ j₂
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hne
  have hτ_mem : ∀ i, τ i ∈ S ↔ i ∈ S := fun i ↦ by
    by_cases h1 : i = j₁
    · subst h1; simp [τ, hj₁, hj₂]
    · by_cases h2 : i = j₂
      · subst h2; simp [τ, hj₁, hj₂]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hτ_fix_compl : ∀ i ∈ Sᶜ, τ i = i := fun i hi ↦ by
    have hnot : i ∉ S := Finset.mem_compl.mp hi
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hnot (h ▸ hj₁)) (fun h ↦ hnot (h ▸ hj₂))
  let term : Equiv.Perm d → R := fun σ ↦
    Equiv.Perm.sign σ • ((∏ i ∈ S, (_root_.Matrix.vecMulVec u v) (σ i) i) *
      (∏ i ∈ Sᶜ, M (σ i) i))
  have hterm_neg : ∀ σ : Equiv.Perm d, term (σ * τ) = -term σ := fun σ ↦ by
    dsimp only [term]
    rw [map_mul, hτ_sign, mul_neg_one, Units.neg_smul]
    congr 2
    congr 1
    · simp only [_root_.Matrix.vecMulVec_apply, Finset.prod_mul_distrib, Equiv.Perm.coe_mul,
        Function.comp_apply]
      congr 1
      refine Finset.prod_bij (fun i _ ↦ τ i) (fun i hi ↦ (hτ_mem i).mpr hi)
        (fun _ _ _ _ h ↦ τ.injective h) (fun i hi ↦ ⟨τ i, (hτ_mem i).mpr hi, by simp [τ]⟩)
        (fun _ _ ↦ rfl)
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hτ_fix_compl i hi]
  have hsum_neg : (∑ σ : Equiv.Perm d, term σ) = -(∑ σ : Equiv.Perm d, term σ) := by
    have hbij : (∑ σ : Equiv.Perm d, term σ) = ∑ σ : Equiv.Perm d, term (σ * τ) :=
      (Equiv.sum_comp (Equiv.mulRight τ) term).symm
    conv_lhs => rw [hbij]
    simp_rw [hterm_neg]
    rw [Finset.sum_neg_distrib]
  have h2 : (2 : R) * (∑ σ : Equiv.Perm d, term σ) = 0 := by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hsum_neg
  have h2_unit : IsUnit (2 : R) := by
    have h2_eq : (2 : R) = algebraMap ℝ R 2 := by rw [map_ofNat]
    rw [h2_eq]
    exact (IsUnit.mk0 (2 : ℝ) two_ne_zero).map _
  exact h2_unit.mul_right_eq_zero.mp h2

private lemma det_add_vecMulVec {d R : Type*} [Fintype d] [DecidableEq d]
    [CommRing R] [Algebra ℝ R] (M : _root_.Matrix d d R) (u v : d → R) :
    (M + _root_.Matrix.vecMulVec u v).det = M.det + detDeriv M (_root_.Matrix.vecMulVec u v) := by
  rw [det_add_eq_sum_subsets]
  let f : Finset d → R := fun S ↦
    ∑ σ : Equiv.Perm d,
      Equiv.Perm.sign σ • ((∏ i ∈ S, (_root_.Matrix.vecMulVec u v) (σ i) i) *
        (∏ i ∈ Sᶜ, M (σ i) i))
  have hsplit : ∑ S : Finset d, f S = f ∅ + ∑ j : d, f {j} := by
    let singletons : Finset (Finset d) := Finset.univ.image (fun j : d ↦ ({j} : Finset d))
    have hnotmem : (∅ : Finset d) ∉ singletons := by
      simp [singletons]
    have hsub : ∑ S : Finset d, f S = ∑ S ∈ insert ∅ singletons, f S := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot ↦ ?_
      have hcard : 2 ≤ S.card := by
        by_contra hlt
        push Not at hlt
        interval_cases h : S.card
        · exact hSnot (Finset.mem_insert_self _ _ |> fun hm ↦ (Finset.card_eq_zero.mp h).symm ▸ hm)
        · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
          exact hSnot (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      exact subset_det_term_vecMulVec_eq_zero M u v hcard
    rw [hsub, Finset.sum_insert hnotmem]
    congr 1
    rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
  rw [hsplit]
  dsimp only [f]
  rw [subset_det_term_empty]
  congr 1
  simp only [detDeriv]
  exact Finset.sum_congr rfl fun j _ ↦ subset_det_term_singleton M _ j

private lemma det_sub_vecMulVec {d R : Type*} [Fintype d] [DecidableEq d]
    [CommRing R] [Algebra ℝ R] (M : _root_.Matrix d d R) (u v : d → R) :
    (M - _root_.Matrix.vecMulVec u v).det = M.det - detDeriv M (_root_.Matrix.vecMulVec u v) := by
  have hneg : -_root_.Matrix.vecMulVec u v = _root_.Matrix.vecMulVec (-u) v := by
    ext a b; simp [_root_.Matrix.vecMulVec_apply]
  have hsmul : _root_.Matrix.vecMulVec (-u) v = (-1 : R) • _root_.Matrix.vecMulVec u v := by
    ext a b; simp [_root_.Matrix.vecMulVec_apply]
  rw [sub_eq_add_neg, hneg, det_add_vecMulVec, hsmul, detDeriv_smul_right]
  ring

private lemma detDeriv_smul_one {d : Type*} [Fintype d] [DecidableEq d]
    (t : ℝ) (A : _root_.Matrix d d ℝ) :
    detDeriv (t • (1 : _root_.Matrix d d ℝ)) A = A.trace * t ^ (Fintype.card d - 1) := by
  rw [detDeriv, _root_.Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm d)]
  · simp only [map_one, one_smul, Equiv.Perm.one_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj : ((t • (1 : _root_.Matrix d d ℝ)).updateCol j (fun a ↦ A a j)) j j = A j j := by
      simp
    rw [hj]
    congr 1
    have hprod : ∏ i ∈ Finset.univ.erase j,
        ((t • (1 : _root_.Matrix d d ℝ)).updateCol j (fun a ↦ A a j)) i i =
        ∏ _i ∈ Finset.univ.erase j, t := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [Finset.ne_of_mem_erase hi]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  · intro σ _ hσ1
    have hex : ∃ i : d, i ≠ j ∧ σ i ≠ i := by
      by_contra hall
      push Not at hall
      apply hσ1
      ext i
      by_cases hij : i = j
      · subst hij
        by_contra hne
        have h1 := hall (σ i) (fun h ↦ hne h)
        exact hne (σ.injective h1)
      · exact hall i hij
    obtain ⟨i, hij, hσi⟩ := hex
    have hzero : ∏ a : d, ((t • (1 : _root_.Matrix d d ℝ)).updateCol j (fun b ↦ A b j)) (σ a) a =
      0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hij, _root_.Matrix.one_apply_ne hσi]
    rw [hzero, smul_zero]
  · intro h1; exact (h1 (Finset.mem_univ _)).elim

end DetMultilinearity

/-! ### 2. Differential Operators, Mixed Characteristic Polynomials, and Barrier Bound -/

section MixedCharPoly

private noncomputable def evalZero {m : ℕ} (k : Fin m) :
    MvPolynomial (Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ :=
  MvPolynomial.aeval (Function.update MvPolynomial.X k (0 : MvPolynomial (Fin m) ℝ))

private lemma evalZero_pderiv_comm {m : ℕ} {j k : Fin m} (hjk : j ≠ k)
    (P : MvPolynomial (Fin m) ℝ) :
    evalZero k (MvPolynomial.pderiv j P) = MvPolynomial.pderiv j (evalZero k P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalZero]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, ih]
    congr 2
    by_cases hij : i = j
    · subst hij
      simp [evalZero, Pi.single_eq_same, Function.update_of_ne hjk]
    · by_cases hik : i = k
      · subst hik
        simp [evalZero, Pi.single_eq_of_ne hij]
      · simp [evalZero, Pi.single_eq_of_ne hij, Function.update_of_ne hik, MvPolynomial.pderiv_X]

private lemma eval_zero_evalZero {m : ℕ} (k : Fin m) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.eval 0 (evalZero k P) = MvPolynomial.eval 0 P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalZero]
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, ih]
    by_cases hik : i = k
    · subst hik; simp [evalZero]
    · simp [evalZero, Function.update_of_ne hik]

private lemma pderiv_evalZero_self {m : ℕ} (k : Fin m) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.pderiv k (evalZero k P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalZero]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.pderiv_mul, ih, zero_mul, zero_add]
    by_cases hik : i = k
    · subst hik; simp [evalZero]
    · simp [evalZero, Function.update_of_ne hik, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hik]

private lemma evalZero_sub_pderiv_det_add_X_smul {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (k : Fin m) (M A : _root_.Matrix d d (MvPolynomial (Fin m) ℝ))
    (hM : ∀ a b, MvPolynomial.pderiv k (M a b) = 0)
    (hA : ∀ a b, MvPolynomial.pderiv k (A a b) = 0) :
    evalZero k ((M + (MvPolynomial.X k : MvPolynomial (Fin m) ℝ) • A).det -
        MvPolynomial.pderiv k (M + (MvPolynomial.X k : MvPolynomial (Fin m) ℝ) • A).det) =
      (M.map (evalZero k)).det - detDeriv (M.map (evalZero k)) (A.map (evalZero k)) := by
  rw [det_add_eq_sum_subsets M ((MvPolynomial.X k : MvPolynomial (Fin m) ℝ) • A)]
  let coeffS : Finset d → MvPolynomial (Fin m) ℝ := fun S ↦
    ∑ σ : Equiv.Perm d, Equiv.Perm.sign σ • ((∏ i ∈ S, A (σ i) i) * (∏ i ∈ Sᶜ, M (σ i) i))
  have hfactor : ∀ S : Finset d,
      (∑ σ : Equiv.Perm d, Equiv.Perm.sign σ •
        ((∏ i ∈ S, ((MvPolynomial.X k : MvPolynomial (Fin m) ℝ) • A) (σ i) i) *
          (∏ i ∈ Sᶜ, M (σ i) i))) =
      (MvPolynomial.X k : MvPolynomial (Fin m) ℝ) ^ S.card * coeffS S := fun S ↦ by
    dsimp only [coeffS]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [_root_.Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Units.smul_def, zsmul_eq_mul]
    ring
  simp_rw [hfactor]
  have hpderiv_coeff : ∀ S : Finset d, MvPolynomial.pderiv k (coeffS S) = 0 := fun S ↦ by
    dsimp only [coeffS]
    rw [map_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have h1 : MvPolynomial.pderiv k (∏ i ∈ S, A (σ i) i) = 0 := by
      have haux : ∀ T : Finset d, MvPolynomial.pderiv k (∏ i ∈ T, A (σ i) i) = 0 := by
        intro T; induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, hA, ih]; simp
      exact haux S
    have h2 : MvPolynomial.pderiv k (∏ i ∈ Sᶜ, M (σ i) i) = 0 := by
      have haux : ∀ T : Finset d, MvPolynomial.pderiv k (∏ i ∈ T, M (σ i) i) = 0 := by
        intro T; induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, hM, ih]; simp
      exact haux Sᶜ
    rw [Units.smul_def]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      simp [hσ, h1, h2]
  rw [map_sub, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ S : Finset d,
      evalZero k (MvPolynomial.X k ^ S.card * coeffS S) -
        evalZero k (MvPolynomial.pderiv k (MvPolynomial.X k ^ S.card * coeffS S)) =
      if S = ∅ then evalZero k (coeffS ∅)
      else if S.card = 1 then -(evalZero k (coeffS S))
      else 0 := fun S ↦ by
    rw [MvPolynomial.pderiv_mul, hpderiv_coeff S, mul_zero, add_zero, map_mul, map_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one, map_mul,
      map_natCast, map_pow, map_pow]
    have hx0 : evalZero k (MvPolynomial.X k) = 0 := by simp [evalZero]
    rw [hx0]
    cases hcard : S.card with
    | zero =>
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS0; simp
    | succ n =>
      cases n with
      | zero =>
        have hne : S ≠ ∅ := by intro h; subst h; simp at hcard
        simp [hne]
      | succ n' =>
        have hne : S ≠ ∅ := by intro h; subst h; simp at hcard
        simp [hne, zero_pow (Nat.succ_ne_zero _)]
  simp_rw [hterm]
  let singletons : Finset (Finset d) := Finset.univ.image (fun j : d ↦ ({j} : Finset d))
  have hnotmem : (∅ : Finset d) ∉ singletons := by simp [singletons]
  rw [← Finset.sum_subset (Finset.subset_univ (insert ∅ singletons)) (fun S _ hSnot ↦ by
    have hne : S ≠ ∅ := fun h ↦ hSnot (h ▸ Finset.mem_insert_self _ _)
    have hne1 : S.card ≠ 1 := fun h ↦ by
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h
      exact hSnot (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    simp [hne, hne1])]
  rw [Finset.sum_insert hnotmem, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
    Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
  have hsingle : ∑ j : d, (if ({j} : Finset d) = ∅ then evalZero k (coeffS ∅)
      else if ({j} : Finset d).card = 1 then -evalZero k (coeffS {j}) else 0) =
      -(∑ j : d, evalZero k (coeffS {j})) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsingle, ← sub_eq_add_neg]
  congr 1
  · dsimp only [coeffS]
    rw [subset_det_term_empty M A, ← AlgHom.coe_toRingHom, RingHom.map_det]
    rfl
  · simp only [detDeriv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [coeffS]
    rw [subset_det_term_singleton M A j, ← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    apply _root_.Matrix.ext
    intro a b
    by_cases hbj : b = j
    · subst hbj; simp
    · simp [hbj]

private noncomputable def applyDiffOpsFrom {m : ℕ} :
    ℕ → MvPolynomial (Fin m) ℝ → MvPolynomial (Fin m) ℝ
  | k, P =>
    if h : k < m then
      applyDiffOpsFrom (k + 1) (P - MvPolynomial.pderiv ⟨k, h⟩ P)
    else P
termination_by k _ => m - k

private lemma applyDiffOpsFrom_add {m : ℕ} (k : ℕ) (P Q : MvPolynomial (Fin m) ℝ) :
    applyDiffOpsFrom k (P + Q) = applyDiffOpsFrom k P + applyDiffOpsFrom k Q := by
  unfold applyDiffOpsFrom
  split_ifs with h
  · have hsub : P + Q - MvPolynomial.pderiv ⟨k, h⟩ (P + Q) =
        (P - MvPolynomial.pderiv ⟨k, h⟩ P) + (Q - MvPolynomial.pderiv ⟨k, h⟩ Q) := by
      rw [map_add]; ring
    rw [hsub]
    exact applyDiffOpsFrom_add (k + 1) _ _
  · rfl
termination_by m - k

private lemma applyDiffOpsFrom_smul {m : ℕ} (k : ℕ) (c : ℝ) (P : MvPolynomial (Fin m) ℝ) :
    applyDiffOpsFrom k (c • P) = c • applyDiffOpsFrom k P := by
  unfold applyDiffOpsFrom
  split_ifs with h
  · have hsub : c • P - MvPolynomial.pderiv ⟨k, h⟩ (c • P) =
        c • (P - MvPolynomial.pderiv ⟨k, h⟩ P) := by
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
        zero_add, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul, smul_sub]
    rw [hsub]
    exact applyDiffOpsFrom_smul (k + 1) c _
  · rfl
termination_by m - k

private lemma evalZero_applyDiffOpsFrom_comm {m : ℕ} (k : ℕ) {r : Fin m} (hr : r.1 < k)
    (P : MvPolynomial (Fin m) ℝ) :
    evalZero r (applyDiffOpsFrom k P) = applyDiffOpsFrom k (evalZero r P) := by
  unfold applyDiffOpsFrom
  split_ifs with h
  · have hne : (⟨k, h⟩ : Fin m) ≠ r := fun hEq ↦ by
      have := congrArg Fin.val hEq
      dsimp only at this
      omega
    rw [evalZero_applyDiffOpsFrom_comm (k + 1) (by omega), map_sub, evalZero_pderiv_comm hne]
  · rfl
termination_by m - k

private noncomputable def shiftHom {m : ℕ} (x : ℝ) :
    MvPolynomial (Fin m) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ :=
  MvPolynomial.aeval (fun i : Fin m ↦ MvPolynomial.X i + MvPolynomial.C x)

private lemma pderiv_shiftHom {m : ℕ} (x : ℝ) (j : Fin m) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.pderiv j (shiftHom x P) = shiftHom x (MvPolynomial.pderiv j P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftHom]
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, ih]
    congr 2
    by_cases hij : i = j
    · subst hij; simp [shiftHom, Pi.single_eq_same]
    · simp [shiftHom, Pi.single_eq_of_ne hij]

private lemma applyDiffOpsFrom_shiftHom {m : ℕ} (x : ℝ) (k : ℕ) (P : MvPolynomial (Fin m) ℝ) :
    applyDiffOpsFrom k (shiftHom x P) = shiftHom x (applyDiffOpsFrom k P) := by
  unfold applyDiffOpsFrom
  split_ifs with h
  · rw [pderiv_shiftHom, ← map_sub]
    exact applyDiffOpsFrom_shiftHom x (k + 1) _
  · rfl
termination_by m - k

private lemma eval_zero_shiftHom {m : ℕ} (x : ℝ) (P : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.eval 0 (shiftHom x P) = MvPolynomial.eval (fun _ ↦ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftHom]
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, shiftHom, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      MvPolynomial.eval_add, MvPolynomial.eval_C, Pi.zero_apply, zero_add] at ih ⊢
    rw [ih]

private noncomputable def charPoly {d : Type*} [Fintype d] [DecidableEq d]
    (M : _root_.Matrix d d ℝ) : Polynomial ℝ :=
  ((Polynomial.X : Polynomial ℝ) • (1 : _root_.Matrix d d (Polynomial ℝ)) -
    M.map Polynomial.C).det

private lemma charPoly_eval {d : Type*} [Fintype d] [DecidableEq d]
    (M : _root_.Matrix d d ℝ) (x : ℝ) :
    (charPoly M).eval x = (x • (1 : _root_.Matrix d d ℝ) - M).det := by
  change Polynomial.evalRingHom x (charPoly M) = _
  rw [charPoly, RingHom.map_det]
  congr 1
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

private lemma charPoly_monic_and_natDegree {d : Type*} [Fintype d] [DecidableEq d]
    (M : _root_.Matrix d d ℝ) :
    (charPoly M).Monic ∧ (charPoly M).natDegree = Fintype.card d := by
  let A : _root_.Matrix d d (Polynomial ℝ) :=
    (Polynomial.X : Polynomial ℝ) • (1 : _root_.Matrix d d (Polynomial ℝ)) - M.map Polynomial.C
  have hdiag : (∏ i : d, A i i).Monic ∧ (∏ i : d, A i i).natDegree = Fintype.card d := by
    have hmon : ∀ i : d, (A i i).Monic := fun i ↦ by
      have : A i i = Polynomial.X - Polynomial.C (M i i) := by simp [A]
      rw [this]; exact Polynomial.monic_X_sub_C _
    have hdeg : ∀ i : d, (A i i).natDegree = 1 := fun i ↦ by
      have : A i i = Polynomial.X - Polynomial.C (M i i) := by simp [A]
      rw [this]; exact Polynomial.natDegree_X_sub_C _
    refine ⟨Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hmon i, ?_⟩
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ hmon i]
    simp [hdeg]
  have hoff : ∀ σ : Equiv.Perm d, σ ≠ 1 →
      (Equiv.Perm.sign σ • ∏ i : d, A (σ i) i).natDegree < Fintype.card d := by
    intro σ hσ1
    obtain ⟨j, hj⟩ : ∃ j : d, σ j ≠ j := by
      by_contra hall; push Not at hall; exact hσ1 (Equiv.ext hall)
    have hle1 : ∀ i : d, (A (σ i) i).natDegree ≤ 1 := fun i ↦ by
      by_cases hEq : σ i = i
      · have : A (σ i) i = Polynomial.X - Polynomial.C (M (σ i) i) := by simp [A, hEq]
        rw [this, Polynomial.natDegree_X_sub_C]
      · have : A (σ i) i = -Polynomial.C (M (σ i) i) := by
          simp [A, _root_.Matrix.one_apply_ne hEq]
        rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_C]
        exact zero_le_one
    have hj0 : (A (σ j) j).natDegree = 0 := by
      have : A (σ j) j = -Polynomial.C (M (σ j) j) := by
        simp [A, _root_.Matrix.one_apply_ne hj]
      rw [this, Polynomial.natDegree_neg, Polynomial.natDegree_C]
    have hsmul : (Equiv.Perm.sign σ • ∏ i : d, A (σ i) i).natDegree ≤
        (∏ i : d, A (σ i) i).natDegree := by
      rw [Units.smul_def, zsmul_eq_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    refine hsmul.trans_lt ((Polynomial.natDegree_prod_le _ _).trans_lt ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj0, zero_add]
    calc ∑ i ∈ Finset.univ.erase j, (A (σ i) i).natDegree
        ≤ ∑ _i ∈ Finset.univ.erase j, 1 := Finset.sum_le_sum fun i _ ↦ hle1 i
      _ = Fintype.card d - 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ]
      _ < Fintype.card d := Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨j⟩) zero_lt_one
  have hsplit : charPoly M = (∏ i : d, A i i) +
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm d), Equiv.Perm.sign σ • ∏ i : d, A (σ i) i := by
    rw [charPoly, _root_.Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    simp [A]
  set rest : Polynomial ℝ :=
    ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm d), Equiv.Perm.sign σ • ∏ i : d, A (σ i) i
  have hrest_lt : rest.natDegree < Fintype.card d ∨ rest = 0 := by
    by_cases hr : rest = 0
    · exact Or.inr hr
    · left
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      have hne : (Finset.univ.erase (1 : Equiv.Perm d)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact hr (by dsimp only [rest]; rw [hempty, Finset.sum_empty])
      change (Finset.univ.erase (1 : Equiv.Perm d)).sup
          (fun σ ↦ (Equiv.Perm.sign σ • ∏ i : d, A (σ i) i).natDegree) < Fintype.card d
      rw [Finset.sup_lt_iff (by
        obtain ⟨σ, hσ⟩ := hne
        exact lt_of_le_of_lt (Nat.zero_le _) (hoff σ (Finset.ne_of_mem_erase hσ)))]
      intro σ hσ
      exact hoff σ (Finset.ne_of_mem_erase hσ)
  rw [hsplit]
  rcases hrest_lt with hlt | hr0
  · have hdeg_lt : rest.natDegree < (∏ i : d, A i i).natDegree := hdiag.2 ▸ hlt
    exact ⟨hdiag.1.add_of_left (Polynomial.degree_lt_degree hdeg_lt),
      (Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt).trans hdiag.2⟩
  · rw [hr0, add_zero]
    exact hdiag

private noncomputable def expectedCharPoly {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (w : Fin m → Bool → d → ℝ) : (k : ℕ) → (Fin m → Bool) → Polynomial ℝ
  | k, σ =>
    if h : k < m then
      (1 / 2 : ℝ) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, h⟩ false) +
      (1 / 2 : ℝ) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, h⟩ true)
    else
      charPoly (∑ i : Fin m, _root_.Matrix.vecMulVec (w i (σ i)) (w i (σ i)))
termination_by k _ => m - k

private lemma expectedCharPoly_monic_and_natDegree {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (w : Fin m → Bool → d → ℝ) (k : ℕ) (σ : Fin m → Bool) :
    (expectedCharPoly w k σ).Monic ∧ (expectedCharPoly w k σ).natDegree = Fintype.card d := by
  unfold expectedCharPoly
  split_ifs with h
  · obtain ⟨h0m, h0d⟩ :=
    expectedCharPoly_monic_and_natDegree w (k + 1) (Function.update σ ⟨k, h⟩ false)
    obtain ⟨h1m, h1d⟩ :=
      expectedCharPoly_monic_and_natDegree w (k + 1) (Function.update σ ⟨k, h⟩ true)
    have hdeg_le :
        ((1 / 2 : ℝ) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, h⟩ false) +
          (1 / 2 : ℝ) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, h⟩ true)).natDegree ≤
          Fintype.card d :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans h0d.le)
        ((Polynomial.natDegree_smul_le _ _).trans h1d.le))
    have hcoeff :
        ((1 / 2 : ℝ) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, h⟩ false) +
          (1 / 2 : ℝ) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, h⟩ true)).coeff
          (Fintype.card d) = 1 := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ← h0d, h0m.coeff_natDegree, h0d,
        ← h1d, h1m.coeff_natDegree]
      norm_num
    have hdeg := le_antisymm hdeg_le
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
    exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff], hdeg⟩
  · exact charPoly_monic_and_natDegree _
termination_by m - k

private noncomputable def avgRankOne {m : ℕ} {d : Type*}
    (w : Fin m → Bool → d → ℝ) (i : Fin m) : _root_.Matrix d d ℝ :=
  (1 / 2 : ℝ) • (_root_.Matrix.vecMulVec (w i false) (w i false) +
    _root_.Matrix.vecMulVec (w i true) (w i true))

private noncomputable def prefixRankOneSum {m : ℕ} {d : Type*}
    (w : Fin m → Bool → d → ℝ) (k : ℕ) (σ : Fin m → Bool) : _root_.Matrix d d ℝ :=
  ∑ i : Fin m, if i.1 < k then _root_.Matrix.vecMulVec (w i (σ i)) (w i (σ i)) else 0

private lemma prefixRankOneSum_succ {m : ℕ} {d : Type*}
    (w : Fin m → Bool → d → ℝ) {k : ℕ} (hk : k < m) (σ : Fin m → Bool) (b : Bool) :
    prefixRankOneSum w (k + 1) (Function.update σ ⟨k, hk⟩ b) =
      prefixRankOneSum w k σ + _root_.Matrix.vecMulVec (w ⟨k, hk⟩ b) (w ⟨k, hk⟩ b) := by
  simp only [prefixRankOneSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin m)),
    ← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦
      if i.1 < k then _root_.Matrix.vecMulVec (w i (σ i)) (w i (σ i)) else 0)
      (Finset.mem_univ (⟨k, hk⟩ : Fin m))]
  have h1 : (if (⟨k, hk⟩ : Fin m).1 < k + 1 then
      _root_.Matrix.vecMulVec (w ⟨k, hk⟩ (Function.update σ ⟨k, hk⟩ b ⟨k, hk⟩))
        (w ⟨k, hk⟩ (Function.update σ ⟨k, hk⟩ b ⟨k, hk⟩)) else 0) =
      _root_.Matrix.vecMulVec (w ⟨k, hk⟩ b) (w ⟨k, hk⟩ b) := by simp
  have h2 : (if (⟨k, hk⟩ : Fin m).1 < k then
      _root_.Matrix.vecMulVec (w ⟨k, hk⟩ (σ ⟨k, hk⟩)) (w ⟨k, hk⟩ (σ ⟨k, hk⟩)) else 0) = 0 := by simp
  rw [h1, h2, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ ⟨k, hk⟩ := Finset.ne_of_mem_erase hi
  have hne_val : i.1 ≠ k := fun h ↦ hne (Fin.ext h)
  have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
  simp [hiff, Function.update_of_ne hne]

private lemma expectedCharPoly_eval_eq_mixed {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (w : Fin m → Bool → d → ℝ) (k : ℕ) (hk : k ≤ m) (σ : Fin m → Bool) (x : ℝ) :
    (expectedCharPoly w k σ).eval x =
      MvPolynomial.eval 0 (applyDiffOpsFrom k
        (((x • (1 : _root_.Matrix d d ℝ) - prefixRankOneSum w k σ).map
            (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
          ∑ i : Fin m, if k ≤ i.1 then (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
            (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)
            else 0).det)) ∧
    ∀ (hlt : k < m) (t : ℝ),
      ((1 - t) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ false) +
        t • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ true)).eval x =
        MvPolynomial.eval 0 (applyDiffOpsFrom k
          (((x • (1 : _root_.Matrix d d ℝ) - prefixRankOneSum w k σ).map
              (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
            (MvPolynomial.X (⟨k, hlt⟩ : Fin m) : MvPolynomial (Fin m) ℝ) •
              (((1 - t) • _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ false) (w ⟨k, hlt⟩ false) +
                t • _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ true) (w ⟨k,
                  hlt⟩ true)).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)) +
            ∑ i : Fin m, if k + 1 ≤ i.1 then (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
              (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)
              else 0).det)) := by
  have hstep : ∀ (hlt : k < m) (t : ℝ),
      ((1 - t) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ false) +
        t • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ true)).eval x =
        MvPolynomial.eval 0 (applyDiffOpsFrom k
          (((x • (1 : _root_.Matrix d d ℝ) - prefixRankOneSum w k σ).map
              (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
            (MvPolynomial.X (⟨k, hlt⟩ : Fin m) : MvPolynomial (Fin m) ℝ) •
              (((1 - t) • _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ false) (w ⟨k, hlt⟩ false) +
                t • _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ true) (w ⟨k,
                  hlt⟩ true)).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)) +
            ∑ i : Fin m, if k + 1 ≤ i.1 then (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
              (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)
              else 0).det)) := by
    intro hlt t
    have ih_false :=
      (expectedCharPoly_eval_eq_mixed w (k + 1) hlt (Function.update σ ⟨k, hlt⟩ false) x).1
    have ih_true :=
      (expectedCharPoly_eval_eq_mixed w (k + 1) hlt (Function.update σ ⟨k, hlt⟩ true) x).1
    let M : _root_.Matrix d d (MvPolynomial (Fin m) ℝ) :=
      (x • (1 : _root_.Matrix d d ℝ) - prefixRankOneSum w k σ).map
          (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
        ∑ i : Fin m, if k + 1 ≤ i.1 then (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
          (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) else 0
    let A0 : _root_.Matrix d d ℝ := _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ false) (w ⟨k, hlt⟩ false)
    let A1 : _root_.Matrix d d ℝ := _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ true) (w ⟨k, hlt⟩ true)
    let At : _root_.Matrix d d (MvPolynomial (Fin m) ℝ) :=
      ((1 - t) • A0 + t • A1).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)
    have hM_pd : ∀ a b, MvPolynomial.pderiv ⟨k, hlt⟩ (M a b) = 0 := fun a b ↦ by
      simp only [M, _root_.Matrix.add_apply, _root_.Matrix.map_apply, _root_.Matrix.sum_apply,
        map_add, MvPolynomial.pderiv_C, zero_add, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hi
      · have hne : i ≠ ⟨k, hlt⟩ := fun hEq ↦ by
          have := congrArg Fin.val hEq; dsimp only at this; omega
        simp [_root_.Matrix.smul_apply, smul_eq_mul, MvPolynomial.pderiv_X,
          Pi.single_eq_of_ne hne]
      · simp
    have hAt_pd : ∀ a b, MvPolynomial.pderiv ⟨k, hlt⟩ (At a b) = 0 := fun a b ↦ by
      simp [At]
    have hM_fix : M.map (evalZero ⟨k, hlt⟩) = M := by
      apply _root_.Matrix.ext
      intro a b
      simp only [M, _root_.Matrix.map_apply, _root_.Matrix.add_apply, _root_.Matrix.sum_apply,
        map_add, map_sum]
      congr 1
      · simp [evalZero]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · have hne : i ≠ ⟨k, hlt⟩ := fun hEq ↦ by
            have := congrArg Fin.val hEq; dsimp only at this; omega
          simp [_root_.Matrix.smul_apply, smul_eq_mul, evalZero, Function.update_of_ne hne]
        · simp
    have hAt_fix : At.map (evalZero ⟨k, hlt⟩) = At := by
      apply _root_.Matrix.ext
      intro a b; simp [At, evalZero]
    have hmat_eq :
        ((x • (1 : _root_.Matrix d d ℝ) - prefixRankOneSum w k σ).map
            (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
          (MvPolynomial.X (⟨k, hlt⟩ : Fin m) : MvPolynomial (Fin m) ℝ) • At +
          ∑ i : Fin m, if k + 1 ≤ i.1 then (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
            (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)
            else 0) = M + (MvPolynomial.X (⟨k, hlt⟩ : Fin m) : MvPolynomial (Fin m) ℝ) • At := by
      dsimp only [M]; abel
    rw [hmat_eq]
    unfold applyDiffOpsFrom
    rw [dite_eq_left hlt]
    rw [← eval_zero_evalZero ⟨k, hlt⟩,
      evalZero_applyDiffOpsFrom_comm (k + 1) (by simp : (⟨k, hlt⟩ : Fin m).1 < k + 1),
      evalZero_sub_pderiv_det_add_X_smul ⟨k, hlt⟩ M At hM_pd hAt_pd, hM_fix, hAt_fix]
    have hAt_smul : At = (MvPolynomial.C (1 - t) : MvPolynomial (Fin m) ℝ) •
          A0.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
        (MvPolynomial.C t : MvPolynomial (Fin m) ℝ) •
          A1.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) := by
      apply _root_.Matrix.ext; intro a b; simp [At, A0, A1]
    have hdet_split :
        M.det - detDeriv M At =
          (1 - t) • (M - A0.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)).det +
            t • (M - A1.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)).det := by
      rw [hAt_smul, detDeriv_add_right, detDeriv_smul_right, detDeriv_smul_right]
      have hA0_vec : A0.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) =
          _root_.Matrix.vecMulVec (fun a ↦ MvPolynomial.C (w ⟨k, hlt⟩ false a))
            (fun a ↦ MvPolynomial.C (w ⟨k, hlt⟩ false a)) := by
        ext a b; simp [A0, _root_.Matrix.vecMulVec_apply]
      have hA1_vec : A1.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) =
          _root_.Matrix.vecMulVec (fun a ↦ MvPolynomial.C (w ⟨k, hlt⟩ true a))
            (fun a ↦ MvPolynomial.C (w ⟨k, hlt⟩ true a)) := by
        ext a b; simp [A1, _root_.Matrix.vecMulVec_apply]
      rw [hA0_vec, det_sub_vecMulVec, hA1_vec, det_sub_vecMulVec, ← hA0_vec, ← hA1_vec]
      simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_one]
      ring
    rw [hdet_split, applyDiffOpsFrom_add, applyDiffOpsFrom_smul, applyDiffOpsFrom_smul,
      map_add, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_C, Polynomial.eval_add, Polynomial.eval_smul,
      Polynomial.eval_smul, smul_eq_mul, smul_eq_mul, ih_false, ih_true]
    have hM0 : M - A0.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) =
        (x • (1 : _root_.Matrix d d ℝ) -
          prefixRankOneSum w (k + 1) (Function.update σ ⟨k, hlt⟩ false)).map
            (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
          ∑ i : Fin m, if k + 1 ≤ i.1 then (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
            (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)
            else 0 := by
      rw [prefixRankOneSum_succ w hlt σ false]
      ext a b; simp [M, A0]; ring
    have hM1 : M - A1.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) =
        (x • (1 : _root_.Matrix d d ℝ) -
          prefixRankOneSum w (k + 1) (Function.update σ ⟨k, hlt⟩ true)).map
            (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
          ∑ i : Fin m, if k + 1 ≤ i.1 then (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
            (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)
            else 0 := by
      rw [prefixRankOneSum_succ w hlt σ true]
      ext a b; simp [M, A1]; ring
    rw [hM0, hM1]
  refine ⟨?_, hstep⟩
  by_cases hlt : k < m
  · have hhalf := hstep hlt (1 / 2)
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hlhs : expectedCharPoly w k σ =
        (1 - (1 / 2 : ℝ)) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ false) +
          (1 / 2 : ℝ) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ true) := by
      conv_lhs => unfold expectedCharPoly
      rw [dite_eq_left hlt, h12]
    rw [hlhs, hhalf]
    congr 3
    have havg : (1 - (1 / 2 : ℝ)) • _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ false) (w ⟨k, hlt⟩ false) +
        (1 / 2 : ℝ) • _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ true) (w ⟨k, hlt⟩ true) =
        avgRankOne w ⟨k, hlt⟩ := by
      rw [h12, avgRankOne, smul_add]
    rw [havg]
    have hsum_split : (∑ i : Fin m, if k ≤ i.1 then
          (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
            (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) else 0) =
        (MvPolynomial.X (⟨k, hlt⟩ : Fin m) : MvPolynomial (Fin m) ℝ) •
          (avgRankOne w ⟨k, hlt⟩).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) +
          ∑ i : Fin m, if k + 1 ≤ i.1 then
            (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
              (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hlt⟩ : Fin m)),
        ← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦
          if k + 1 ≤ i.1 then (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
            (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) else 0)
          (Finset.mem_univ (⟨k, hlt⟩ : Fin m))]
      simp only [le_refl, ↓reduceIte, show ¬ (k + 1 ≤ k) by omega, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
      have hiff : k ≤ i.1 ↔ k + 1 ≤ i.1 := by omega
      simp [hiff]
    rw [hsum_split, add_assoc]
  · have hk_eq : k = m := by omega
    conv_lhs => unfold expectedCharPoly
    conv_rhs => unfold applyDiffOpsFrom
    rw [dite_eq_right hlt, dite_eq_right hlt, charPoly_eval]
    have hpref : prefixRankOneSum w k σ =
        ∑ i : Fin m, _root_.Matrix.vecMulVec (w i (σ i)) (w i (σ i)) := by
      simp [prefixRankOneSum, hk_eq, Fin.is_lt]
    have htail : (∑ i : Fin m, if k ≤ i.1 then
        (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
          (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [show ¬ (k ≤ i.1) by omega]
    rw [hpref, htail, add_zero, RingHom.map_det]
    congr 1
    apply _root_.Matrix.ext; intro a b; simp

private noncomputable def applySuccOps {m : ℕ} :
    ℕ → MvPolynomial (Fin (m + 1)) ℝ → MvPolynomial (Fin (m + 1)) ℝ
  | r, P =>
    if h : r < m then
      applySuccOps (r + 1) (P - MvPolynomial.pderiv ⟨r + 1, by omega⟩ P)
    else P
  termination_by r _ => m - r

private lemma expectedCharPoly_convex_splits {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (w : Fin m → Bool → d → ℝ) {k : ℕ} (hlt : k < m) (σ : Fin m → Bool)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ false) +
      t • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ true)).Splits := by
  let p : Polynomial ℝ :=
    (1 - t) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ false) +
      t • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ true)
  let L : ℝ := 1 + ∑ i : Fin m, (w i (σ i) ⬝ᵥ w i (σ i))
  let B : _root_.Matrix d d ℝ := L • (1 : _root_.Matrix d d ℝ) - prefixRankOneSum w k σ
  have hvec_quad : ∀ a b : d → ℝ,
      a ⬝ᵥ _root_.Matrix.vecMulVec b b *ᵥ a = (a ⬝ᵥ b) ^ 2 := fun a b ↦ by
    simp only [dotProduct, _root_.Matrix.mulVec, _root_.Matrix.vecMulVec_apply, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hB_pd : B.PosDef := by
    have hsym : B.IsHermitian := by
      have hL1 : (L • (1 : _root_.Matrix d d ℝ)).IsHermitian := by
        ext a b; simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.one_apply, eq_comm]
      refine hL1.sub ?_
      rw [prefixRankOneSum, _root_.Matrix.IsHermitian, _root_.Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · ext a b; simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.vecMulVec_apply, mul_comm]
      · simp
    refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun u hu ↦ ?_
    have hu_pos : 0 < u ⬝ᵥ u := by
      obtain ⟨i, hi⟩ : ∃ i : d, u i ≠ 0 := by
        by_contra h; push Not at h; exact hu (funext h)
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (u j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hquad : u ⬝ᵥ prefixRankOneSum w k σ *ᵥ u ≤
      (∑ i : Fin m, w i (σ i) ⬝ᵥ w i (σ i)) * (u ⬝ᵥ u) := by
      simp only [prefixRankOneSum, _root_.Matrix.sum_mulVec, dotProduct_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · rw [hvec_quad u (w i (σ i))]
        have hcs : (u ⬝ᵥ w i (σ i)) ^ 2 ≤ (u ⬝ᵥ u) * (w i (σ i) ⬝ᵥ w i (σ i)) := by
          have h1 : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
            rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
          have h2 : ‖WithLp.toLp 2 (w i (σ i))‖ ^ 2 = w i (σ i) ⬝ᵥ w i (σ i) := by
            rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
          have h3 : inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 (w i (σ i))) = u ⬝ᵥ w i (σ i) := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
          calc (u ⬝ᵥ w i (σ i)) ^ 2
              = |inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 (w i (σ i)))| ^ 2 := by rw [h3, sq_abs]
            _ ≤ (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 (w i (σ i))‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _)
                  (abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 (w i (σ i)))) 2
            _ = (u ⬝ᵥ u) * (w i (σ i) ⬝ᵥ w i (σ i)) := by rw [mul_pow, h1, h2]
        linarith
      · simp only [_root_.Matrix.zero_mulVec, dotProduct_zero]
        exact mul_nonneg (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _) hu_pos.le
    have hB_eval : u ⬝ᵥ B *ᵥ u = L * (u ⬝ᵥ u) - u ⬝ᵥ prefixRankOneSum w k σ *ᵥ u := by
      simp [B, _root_.Matrix.sub_mulVec, _root_.Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    rw [star_trivial, hB_eval]
    dsimp only [L]
    nlinarith
  let A_t : _root_.Matrix d d ℝ :=
    (1 - t) • _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ false) (w ⟨k, hlt⟩ false) +
      t • _root_.Matrix.vecMulVec (w ⟨k, hlt⟩ true) (w ⟨k, hlt⟩ true)
  let Am : Fin (m + 1) → _root_.Matrix d d ℝ := fun j ↦
    if h0 : j.1 = 0 then 1
    else if j.1 - 1 = k then A_t
    else if k + 1 ≤ j.1 - 1 then avgRankOne w ⟨j.1 - 1, by omega⟩
    else 0
  have hpos_vec : ∀ u : d → ℝ, (_root_.Matrix.vecMulVec u u).PosSemidef := fun u ↦ by
    refine _root_.Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · ext a b; simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.vecMulVec_apply, mul_comm]
    · rw [star_trivial, hvec_quad z u]
      exact sq_nonneg _
  have hAm_psd : ∀ j : Fin (m + 1), (Am j).PosSemidef := fun j ↦ by
    dsimp only [Am]
    split_ifs
    · exact _root_.Matrix.PosSemidef.one
    · exact ((hpos_vec _).smul (sub_nonneg.mpr ht.2)).add ((hpos_vec _).smul ht.1)
    · exact ((hpos_vec _).add (hpos_vec _)).smul (by norm_num)
    · exact _root_.Matrix.PosSemidef.zero
  have hAm_sum_psd : (∑ j : Fin (m + 1), Am j).PosSemidef :=
    Finset.induction_on Finset.univ _root_.Matrix.PosSemidef.zero fun j s hj ih ↦ by
      rw [Finset.sum_insert hj]; exact (hAm_psd j).add ih
  have hsum_pd : (B + ∑ j : Fin (m + 1), Am j).PosDef :=
    hB_pd.add_posSemidef hAm_sum_psd
  let Q₀ : MvPolynomial (Fin (m + 1)) ℝ :=
    (B.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin (m + 1)) ℝ) +
      ∑ j : Fin (m + 1), (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) ℝ) •
        (Am j).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin (m + 1)) ℝ)).det
  have hQ₀_rs : IsRealStable Q₀ := detPoly_isRealStable B Am hB_pd.posSemidef hAm_psd hsum_pd
  -- Apply `(1 - ∂_{j+1})` for `j = k, ..., m - 1` to `Q₀`.
  have happlySucc_rs : ∀ (r : ℕ) (P : MvPolynomial (Fin (m + 1)) ℝ),
      IsRealStable P → IsRealStable (applySuccOps r P) := by
    intro r
    induction hr : m - r generalizing r with
    | zero =>
      intro P hP; unfold applySuccOps; rw [dite_eq_right (by omega)]; exact hP
    | succ n ih =>
      intro P hP; unfold applySuccOps; rw [dite_eq_left (by omega)]
      exact ih (r + 1) (by omega) _ (isRealStable_sub_pderiv hP ⟨r + 1, by omega⟩)
  let Q : MvPolynomial (Fin (m + 1)) ℝ := applySuccOps k Q₀
  have hQ_rs : IsRealStable Q := happlySucc_rs k Q₀ hQ₀_rs
  -- Relate `linePolyReal Q 0 0` evaluated at `y` to `p.eval (y + L)`.
  have hQ_eval : ∀ y : ℝ, (linePolyReal Q 0 0).eval y = p.eval (y + L) := by
    intro y
    rw [linePolyReal_eval]
    let φ : MvPolynomial (Fin (m + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ :=
      MvPolynomial.aeval (fun j : Fin (m + 1) ↦
        if h0 : j.1 = 0 then MvPolynomial.C y else MvPolynomial.X ⟨j.1 - 1, by omega⟩)
    have hφ_pderiv : ∀ (r : ℕ) (hr : r < m) (P : MvPolynomial (Fin (m + 1)) ℝ),
        φ (MvPolynomial.pderiv ⟨r + 1, by omega⟩ P) = MvPolynomial.pderiv ⟨r, hr⟩ (φ P) := by
      intro r hr P
      induction P using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p₁ j ih =>
        simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, ih]
        congr 2
        by_cases hj0 : j.1 = 0
        · have hj : j = 0 := Fin.ext hj0
          subst hj
          simp [φ]
        · simp only [φ, MvPolynomial.aeval_X, dite_eq_right hj0, MvPolynomial.pderiv_X]
          have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
          by_cases hjr : j.1 - 1 = r
          · have hj_eq : j = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hj'_eq : (⟨j.1 - 1, by omega⟩ : Fin m) = ⟨r, hr⟩ := Fin.ext hjr
            rw [hj'_eq, hj_eq]
            simp [Pi.single_eq_same]
          · have hj_ne : j ≠ ⟨r + 1, by omega⟩ := fun h ↦ hjr (by
              have := congrArg Fin.val h; dsimp only at this; omega)
            have hj'_ne : (⟨j.1 - 1, by omega⟩ : Fin m) ≠ ⟨r, hr⟩ :=
              fun h ↦ hjr (congrArg Fin.val h)
            simp [Pi.single_eq_of_ne hj_ne, Pi.single_eq_of_ne hj'_ne]
    have hφ_apply : ∀ (r : ℕ) (P : MvPolynomial (Fin (m + 1)) ℝ),
        φ (applySuccOps r P) = applyDiffOpsFrom r (φ P) := by
      intro r
      induction hr : m - r generalizing r with
      | zero =>
        intro P; unfold applySuccOps applyDiffOpsFrom
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      | succ n ih =>
        intro P; unfold applySuccOps applyDiffOpsFrom
        rw [dite_eq_left (by omega), dite_eq_left (by omega), ih (r + 1) (by omega), map_sub,
          hφ_pderiv r (by omega)]
    have hφ_eval0 : ∀ P : MvPolynomial (Fin (m + 1)) ℝ,
        MvPolynomial.eval (Function.update (0 : Fin (m + 1) → ℝ) 0 y) P =
          MvPolynomial.eval 0 (φ P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p₁ j ih =>
        simp only [map_mul, ih]
        by_cases hj0 : j.1 = 0
        · have hj : j = 0 := Fin.ext hj0
          subst hj; simp [φ]
        · have hj : j ≠ 0 := fun h ↦ hj0 (by rw [h]; rfl)
          simp only [φ, MvPolynomial.aeval_X, dite_eq_right hj0, MvPolynomial.eval_X,
            Function.update_of_ne hj, Pi.zero_apply, mul_zero]
    rw [hφ_eval0 Q, show Q = applySuccOps k Q₀ from rfl, hφ_apply k Q₀]
    rw [(expectedCharPoly_eval_eq_mixed w k hlt.le σ (y + L)).2 hlt t]
    congr 2
    dsimp only [Q₀]
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    apply _root_.Matrix.ext
    intro a b
    simp only [RingHom.mapMatrix_apply, AlgHom.coe_toRingHom, _root_.Matrix.map_apply,
      _root_.Matrix.add_apply, _root_.Matrix.sum_apply, map_add, map_sum,
      _root_.Matrix.smul_apply, smul_eq_mul]
    have hφC : ∀ c : ℝ, φ (MvPolynomial.C c) = MvPolynomial.C c := fun c ↦ by simp [φ]
    rw [hφC, Fin.sum_univ_succ]
    have h0term' : φ (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.C (Am 0 a b)) =
        MvPolynomial.C y * MvPolynomial.C ((1 : _root_.Matrix d d ℝ) a b) := by
      simp [φ, Am]
    rw [h0term']
    have htail : ∑ i : Fin m, φ (MvPolynomial.X i.succ * MvPolynomial.C (Am i.succ a b)) =
        (MvPolynomial.X (⟨k, hlt⟩ : Fin m) : MvPolynomial (Fin m) ℝ) * MvPolynomial.C (A_t a b) +
          ∑ i : Fin m, (if k + 1 ≤ i.1 then (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
            (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) else 0) a b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hlt⟩ : Fin m)),
        ← Finset.add_sum_erase Finset.univ (fun i : Fin m ↦ (if k + 1 ≤ i.1 then
          (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
            (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) else 0) a b)
          (Finset.mem_univ (⟨k, hlt⟩ : Fin m))]
      have hk_term : φ (MvPolynomial.X (⟨k, hlt⟩ : Fin m).succ *
          MvPolynomial.C (Am (⟨k, hlt⟩ : Fin m).succ a b)) =
          (MvPolynomial.X (⟨k, hlt⟩ : Fin m) : MvPolynomial (Fin m) ℝ) *
            MvPolynomial.C (A_t a b) := by
        simp [φ, Am]
      have hk_zero : (if k + 1 ≤ (⟨k, hlt⟩ : Fin m).1 then
          (MvPolynomial.X (⟨k, hlt⟩ : Fin m) : MvPolynomial (Fin m) ℝ) •
            (avgRankOne w ⟨k, hlt⟩).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)
          else 0) a b = 0 := by
        simp [show ¬ (k + 1 ≤ k) by omega]
      rw [hk_term, hk_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.1 ≠ k := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
      by_cases hgt : k + 1 ≤ i.1
      · simp [φ, Am, hne, hgt, smul_eq_mul, show k < i.1 by omega]
      · simp [φ, Am, hne, hgt, show ¬ (k < i.1) by omega]
    rw [htail]
    simp only [B, A_t, _root_.Matrix.sub_apply, _root_.Matrix.smul_apply, smul_eq_mul,
      _root_.Matrix.add_apply, map_sub, map_add, map_mul]
    ring
  have hcomp : linePolyReal Q 0 0 = p.comp (Polynomial.X + Polynomial.C L) := by
    apply Polynomial.funext
    intro y
    rw [hQ_eval y, Polynomial.eval_comp]
    congr 1
    simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hp_ne : p ≠ 0 := by
    obtain ⟨h0m, h0d⟩ :=
      expectedCharPoly_monic_and_natDegree w (k + 1) (Function.update σ ⟨k, hlt⟩ false)
    obtain ⟨h1m, h1d⟩ :=
      expectedCharPoly_monic_and_natDegree w (k + 1) (Function.update σ ⟨k, hlt⟩ true)
    have hcoeff : p.coeff (Fintype.card d) = 1 := by
      simp only [p, Polynomial.smul_eq_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      rw [← h0d, h0m.coeff_natDegree, h0d, ← h1d, h1m.coeff_natDegree]; ring
    intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hline_ne : linePolyReal Q 0 0 ≠ 0 := by
    intro h0
    have hall : ∀ y : ℝ, p.eval y = 0 := fun y ↦ by
      have h1 := hQ_eval (y - L)
      rw [h0, Polynomial.eval_zero, sub_add_cancel] at h1
      exact h1.symm
    exact hp_ne (Polynomial.funext fun y ↦ by rw [hall y, Polynomial.eval_zero])
  have hline_splits : (linePolyReal Q 0 0).Splits :=
    isRealStable_linePolyReal_splits hQ_rs 0 0 hline_ne
  rw [splits_real_iff_forall_complex_im_zero hp_ne]
  intro w hw
  have hw' : ((linePolyReal Q 0 0).map (algebraMap ℝ ℂ)).eval (w - (L : ℂ)) = 0 := by
    rw [hcomp, Polynomial.map_comp, Polynomial.eval_comp]
    have harg : ((Polynomial.X + Polynomial.C L).map (algebraMap ℝ ℂ)).eval (w - (L : ℂ)) = w := by
      rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap, sub_add_cancel]
    rw [harg]
    exact hw
  have him := (splits_real_iff_forall_complex_im_zero hline_ne).mp hline_splits (w - (L : ℂ)) hw'
  simpa using him

private lemma exists_le_smul_one_of_charPoly_roots_le {d : Type*} [Fintype d] [DecidableEq d]
    {M : _root_.Matrix d d ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hroots : ∀ r ∈ (charPoly M).roots, r ≤ c) :
    M ≤ c • (1 : _root_.Matrix d d ℝ) := by
  have heig_le : ∀ k : d, hM.eigenvalues k ≤ c := fun k ↦ by
    apply hroots
    rw [Polynomial.mem_roots (charPoly_monic_and_natDegree M).1.ne_zero, Polynomial.IsRoot.def,
      charPoly_eval]
    refine _root_.Matrix.exists_mulVec_eq_zero_iff.mp ?_
    let v : d → ℝ := hM.eigenvectorBasis k
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm := hM.eigenvectorBasis.orthonormal.1 k
      have : ‖(hM.eigenvectorBasis k : EuclideanSpace ℝ d)‖ = 0 := by
        rw [show (hM.eigenvectorBasis k : EuclideanSpace ℝ d) = 0 by
          ext i; exact congrFun h0 i, norm_zero]
      linarith
    refine ⟨v, hv_ne, ?_⟩
    rw [_root_.Matrix.sub_mulVec, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec,
      hM.mulVec_eigenvectorBasis k, sub_self]
  have hsub_herm : (c • (1 : _root_.Matrix d d ℝ) - M).IsHermitian := by
    have hc1 : (c • (1 : _root_.Matrix d d ℝ)).IsHermitian := by
      ext a b; simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.one_apply, eq_comm]
    exact hc1.sub hM
  rw [_root_.Matrix.le_iff]
  refine _root_.Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsub_herm fun u ↦ ?_
  let b := hM.eigenvectorBasis
  let x : EuclideanSpace ℝ d := WithLp.toLp 2 u
  have hx_eq : u = ∑ k : d, (inner ℝ (b k) x) • (b k : d → ℝ) := by
    have h1 := (b.sum_repr' x).symm
    ext i
    have h2 := congrFun (congrArg WithLp.ofLp h1) i
    simpa [Finset.sum_apply, Pi.smul_apply] using h2
  have hM_u : M *ᵥ u = ∑ k : d, (inner ℝ (b k) x * hM.eigenvalues k) • (b k : d → ℝ) := by
    conv_lhs => rw [hx_eq]
    rw [_root_.Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.Matrix.mulVec_smul, hM.mulVec_eigenvectorBasis k, smul_smul]
  have horth : ∀ j k : d, (b j : d → ℝ) ⬝ᵥ (b k : d → ℝ) = if j = k then 1 else 0 := fun j k ↦ by
    have h1 := orthonormal_iff_ite.mp b.orthonormal j k
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h1
  have hu_dot : u ⬝ᵥ u = ∑ k : d, (inner ℝ (b k) x) ^ 2 := by
    conv_lhs => rw [hx_eq]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
  have hMu_dot : u ⬝ᵥ M *ᵥ u = ∑ k : d, (inner ℝ (b k) x) ^ 2 * hM.eigenvalues k := by
    rw [hM_u]
    conv_lhs => rw [hx_eq]
    simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [star_trivial, _root_.Matrix.sub_mulVec, _root_.Matrix.smul_mulVec, _root_.Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_dot, hMu_dot, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hck : 0 ≤ c - hM.eigenvalues k := sub_nonneg.mpr (heig_le k)
  nlinarith [sq_nonneg (inner ℝ (b k) x)]

private noncomputable def applyPrefixOps {m : ℕ} :
    ℕ → MvPolynomial (Fin m) ℝ → MvPolynomial (Fin m) ℝ
  | 0, P => P
  | k + 1, P =>
    if h : k < m then
      let P' := applyPrefixOps k P
      P' - MvPolynomial.pderiv ⟨k, h⟩ P'
    else applyPrefixOps k P

/-- **Deterministic spectral partition for isotropic two-valued rank-one families**: given `m` pairs
of vectors `w : Fin m → Bool → d → ℝ` whose average outer-product sum is the identity matrix
`∑ i, (1/2) (w_i(false) w_i(false)ᵀ + w_i(true) w_i(true)ᵀ) = 1` and whose squared norms satisfy
`w_i(b) ⬝ᵥ w_i(b) ≤ ε` (`0 < ε`), there exists a deterministic selection `σ : Fin m → Bool` with
`∑ i, w_i(σ i) w_i(σ i)ᵀ ≤ (1 + √ε)² • 1`. -/
theorem exists_twoValued_rankOne_sum_le {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    (w : Fin m → Bool → d → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ i : Fin m, (1 / 2 : ℝ) •
      (_root_.Matrix.vecMulVec (w i false) (w i false) +
        _root_.Matrix.vecMulVec (w i true) (w i true)) = 1)
    (hnorm : ∀ (i : Fin m) (b : Bool), w i b ⬝ᵥ w i b ≤ ε) :
    ∃ σ : Fin m → Bool,
      ∑ i : Fin m, _root_.Matrix.vecMulVec (w i (σ i)) (w i (σ i)) ≤
        (1 + Real.sqrt ε) ^ 2 • (1 : _root_.Matrix d d ℝ) := by
  by_cases hd_empty : IsEmpty d
  · refine ⟨fun _ ↦ false, ?_⟩
    rw [_root_.Matrix.le_iff]
    have hzero : (1 + Real.sqrt ε) ^ 2 • (1 : _root_.Matrix d d ℝ) -
        ∑ i : Fin m, _root_.Matrix.vecMulVec (w i false) (w i false) = 0 := by
      ext a; exact isEmptyElim a
    rw [hzero]; exact _root_.Matrix.PosSemidef.zero
  have : Nonempty d := not_isEmpty_iff.mp hd_empty
  have hcard_pos : 0 < Fintype.card d := Fintype.card_pos
  -- Step 1: Set up `Q(z) = det(∑ z_i • A_i)` and the barrier parameters `t, δ`.
  let A : Fin m → _root_.Matrix d d ℝ := avgRankOne w
  have hA_sum : ∑ i : Fin m, A i = 1 := hsum
  have hpos_vec : ∀ u : d → ℝ, (_root_.Matrix.vecMulVec u u).PosSemidef := fun u ↦ by
    refine _root_.Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · ext a b; simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.vecMulVec_apply, mul_comm]
    · have hq : z ⬝ᵥ _root_.Matrix.vecMulVec u u *ᵥ z = (z ⬝ᵥ u) ^ 2 := by
        simp only [dotProduct, _root_.Matrix.mulVec, _root_.Matrix.vecMulVec_apply, sq,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [star_trivial, hq]
      exact sq_nonneg _
  have hA_psd : ∀ i : Fin m, (A i).PosSemidef := fun i ↦
    ((hpos_vec _).add (hpos_vec _)).smul (by norm_num)
  have hA_tr : ∀ i : Fin m, (A i).trace ≤ ε := fun i ↦ by
    have htr : ∀ u : d → ℝ, (_root_.Matrix.vecMulVec u u).trace = u ⬝ᵥ u := fun u ↦ by
      simp [_root_.Matrix.trace, _root_.Matrix.vecMulVec_apply, dotProduct]
    dsimp only [A, avgRankOne]
    rw [_root_.Matrix.trace_smul, _root_.Matrix.trace_add, htr, htr, smul_eq_mul]
    linarith [hnorm i false, hnorm i true]
  let Q : MvPolynomial (Fin m) ℝ :=
    (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
      (A i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)).det
  have hQ_rs : IsRealStable Q := by
    have h1 := detPoly_isRealStable (0 : _root_.Matrix d d ℝ) A _root_.Matrix.PosSemidef.zero hA_psd
      (by rw [zero_add, hA_sum]; exact _root_.Matrix.PosDef.one)
    simpa [Q] using h1
  let t : ℝ := Real.sqrt ε + ε
  let δ : ℝ := 1 + Real.sqrt ε
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have ht_add_δ : t + δ = (1 + Real.sqrt ε) ^ 2 := by
    dsimp only [t, δ]; nlinarith [Real.sq_sqrt hε.le]
  have hbarrier_cond : ε / t + δ⁻¹ = 1 := by
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    dsimp only [t, δ]
    have hfactor : Real.sqrt ε + ε = Real.sqrt ε * (1 + Real.sqrt ε) := by nlinarith
    rw [hfactor]
    field_simp [hsq_pos.ne', hδ_pos.ne']
    nlinarith
  let z₀ : Fin m → ℝ := fun _ ↦ t
  have hQ_above : IsAboveRoots Q z₀ := by
    intro y hy h0
    have hpd : (∑ i : Fin m, y i • A i).PosDef := by
      have hge : t • (1 : _root_.Matrix d d ℝ) ≤ ∑ i : Fin m, y i • A i := by
        rw [← hA_sum, Finset.smul_sum, _root_.Matrix.le_iff, ← Finset.sum_sub_distrib]
        refine Finset.induction_on Finset.univ _root_.Matrix.PosSemidef.zero fun i s hi ih ↦ ?_
        rw [Finset.sum_insert hi, ← sub_smul]
        exact ((hA_psd i).smul (sub_nonneg.mpr (hy i))).add ih
      have ht1 : (t • (1 : _root_.Matrix d d ℝ)).PosDef := _root_.Matrix.PosDef.one.smul ht_pos
      exact ht1.add_posSemidef (_root_.Matrix.le_iff.mp hge) |> fun h ↦ by
        simpa [add_sub_cancel] using h
    have heval : MvPolynomial.eval y Q = (∑ i : Fin m, y i • A i).det := by
      dsimp only [Q]
      rw [RingHom.map_det]
      congr 1; ext a b; simp [_root_.Matrix.sum_apply, _root_.Matrix.smul_apply]
    rw [heval] at h0
    exact hpd.det_pos.ne' h0
  -- Compute `upperBarrier Q i z₀ = (A i).trace / t ≤ ε / t`.
  have hQ_bar : ∀ i : Fin m, upperBarrier Q i z₀ ≤ ε / t := by
    intro i
    have hQz₀ : MvPolynomial.eval z₀ Q = t ^ Fintype.card d := by
      dsimp only [Q]
      rw [RingHom.map_det]
      have hmat : (MvPolynomial.eval z₀).mapMatrix
            (∑ j : Fin m, (MvPolynomial.X j : MvPolynomial (Fin m) ℝ) •
              (A j).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)) =
          t • (1 : _root_.Matrix d d ℝ) := by
        rw [← hA_sum, Finset.smul_sum]
        ext a b; simp [z₀, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply]
      rw [hmat, _root_.Matrix.det_smul, _root_.Matrix.det_one, mul_one]
    have hQpderiv : MvPolynomial.eval z₀ (MvPolynomial.pderiv i Q) =
        (A i).trace * t ^ (Fintype.card d - 1) := by
      let M₀ : _root_.Matrix d d (MvPolynomial (Fin m) ℝ) :=
        (t • (1 : _root_.Matrix d d ℝ)).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)
      let P_s : MvPolynomial (Fin m) ℝ :=
        (M₀ + (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
          (A i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)).det
      have hsub_eq : evalZero i (P_s - MvPolynomial.pderiv i P_s) =
          (M₀.map (evalZero i)).det -
            detDeriv (M₀.map (evalZero i))
              (((A i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)).map (evalZero i)) :=
        evalZero_sub_pderiv_det_add_X_smul i M₀
          ((A i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ))
          (fun a b ↦ by simp [M₀]) (fun a b ↦ by simp)
      have hderiv_Ps : MvPolynomial.eval 0 (MvPolynomial.pderiv i P_s) =
          detDeriv (t • (1 : _root_.Matrix d d ℝ)) (A i) := by
        have h1 := congrArg (MvPolynomial.eval 0) hsub_eq
        rw [eval_zero_evalZero, map_sub, map_sub] at h1
        have hM₀_eval : MvPolynomial.eval 0 P_s = (t • (1 : _root_.Matrix d d ℝ)).det := by
          dsimp only [P_s]
          rw [RingHom.map_det]
          congr 1; ext a b; simp [M₀]
        have hM₀_fix : (MvPolynomial.eval 0).mapMatrix (M₀.map (evalZero i)) =
            t • (1 : _root_.Matrix d d ℝ) := by
          ext a b; simp [M₀, evalZero]
        have hdet1 : MvPolynomial.eval 0 (M₀.map (evalZero i)).det =
            (t • (1 : _root_.Matrix d d ℝ)).det := by
          rw [RingHom.map_det, hM₀_fix]
        have hdet2 : MvPolynomial.eval 0
            (detDeriv (M₀.map (evalZero i))
              (((A i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ)).map (evalZero i))) =
            detDeriv (t • (1 : _root_.Matrix d d ℝ)) (A i) := by
          simp only [detDeriv, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [RingHom.map_det]
          congr 1; ext a b
          by_cases hbj : b = j
          · subst hbj; simp [evalZero]
          · simp [hbj, M₀, evalZero]
        rw [hM₀_eval, hdet1, hdet2] at h1
        linarith
      -- Match `pderiv i Q` at `z₀` with `pderiv i P_s` at `0` via `linePolyReal`.
      have hline_eq : linePolyReal (shiftHom t Q) i 0 = linePolyReal P_s i 0 := by
        apply Polynomial.funext
        intro s
        rw [linePolyReal_eval, linePolyReal_eval]
        have hshift_eval : MvPolynomial.eval (Function.update 0 i s) (shiftHom t Q) =
            MvPolynomial.eval (Function.update z₀ i (t + s)) Q := by
          have haux : ∀ R : MvPolynomial (Fin m) ℝ,
              MvPolynomial.eval (Function.update 0 i s) (shiftHom t R) =
                MvPolynomial.eval (Function.update z₀ i (t + s)) R := fun R ↦ by
            induction R using MvPolynomial.induction_on with
            | C a => simp [shiftHom]
            | add p q ihp ihq => simp only [map_add, ihp, ihq]
            | mul_X p j ih =>
              simp only [map_mul, ih]
              by_cases hji : j = i
              · subst hji; simp [shiftHom, add_comm]
              · simp [shiftHom, Function.update_of_ne hji, z₀]
          exact haux Q
        rw [hshift_eval]
        dsimp only [Q, P_s]
        rw [RingHom.map_det, RingHom.map_det]
        congr 1
        ext a b
        have h1 : (∑ j : Fin m, (Function.update z₀ i (t + s) j) • A j) =
            t • (1 : _root_.Matrix d d ℝ) + s • A i := by
          rw [← hA_sum, Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ t • A j) (Finset.mem_univ i)]
          simp only [Function.update_self, add_smul]
          have hrest : ∑ j ∈ Finset.univ.erase i, Function.update z₀ i (t + s) j • A j =
              ∑ j ∈ Finset.univ.erase i, t • A j :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hj), z₀]
          rw [hrest]; abel
        have h1ab := congrFun₂ h1 a b
        simpa [M₀, _root_.Matrix.sum_apply, _root_.Matrix.smul_apply] using h1ab
      have hderiv_eq : MvPolynomial.eval z₀ (MvPolynomial.pderiv i Q) =
          MvPolynomial.eval 0 (MvPolynomial.pderiv i P_s) := by
        rw [← eval_zero_shiftHom t (MvPolynomial.pderiv i Q), ← pderiv_shiftHom t i Q]
        have h1 := congrArg (fun f : Polynomial ℝ ↦ f.derivative.eval 0) hline_eq
        simp only [linePolyReal_derivative, linePolyReal_eval] at h1
        have hupd0 : Function.update (0 : Fin m → ℝ) i 0 = 0 := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rwa [hupd0] at h1
      rw [hderiv_eq, hderiv_Ps, detDeriv_smul_one]
    rw [upperBarrier, hQpderiv, hQz₀]
    have hpow : t ^ Fintype.card d = t * t ^ (Fintype.card d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hcard_pos]
    rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ ht_pos.ne')]
    exact div_le_div_of_nonneg_right (hA_tr i) ht_pos.le
  -- Step 2: Inductively shift coordinates `0, 1, ..., m - 1` by `δ`.
  have hprefix_ind : ∀ k ≤ m,
      let z_k : Fin m → ℝ := fun i ↦ if i.1 < k then t + δ else t
      IsRealStable (applyPrefixOps k Q) ∧
        IsAboveRoots (applyPrefixOps k Q) z_k ∧
        ∀ i : Fin m, upperBarrier (applyPrefixOps k Q) i z_k ≤ ε / t := by
    intro k
    induction k with
    | zero =>
      intro _
      have hz_eq : (fun i : Fin m ↦ if i.1 < 0 then t + δ else t) = z₀ := by ext i; simp [z₀]
      simpa only [applyPrefixOps, hz_eq] using ⟨hQ_rs, hQ_above, hQ_bar⟩
    | succ k ih =>
      intro hk
      obtain ⟨hP_rs, hP_above, hP_bar⟩ := ih (Nat.le_of_succ_le hk)
      have hlt : k < m := hk
      let j : Fin m := ⟨k, hlt⟩
      let zk : Fin m → ℝ := fun i ↦ if i.1 < k then t + δ else t
      have hupd : (fun i : Fin m ↦ if i.1 < k + 1 then t + δ else t) =
          Function.update zk j (zk j + δ) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [zk, j]
        · rw [Function.update_of_ne hij]
          have hne : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
          have hiff : i.1 < k + 1 ↔ i.1 < k := by omega
          simp [zk, hiff]
      have hcond : upperBarrier (applyPrefixOps k Q) j zk + δ⁻¹ ≤ 1 := by
        linarith [hP_bar j, hbarrier_cond]
      obtain ⟨h1, h2, h3⟩ := isAboveRoots_and_upperBarrier_step hP_rs hP_above j hδ_pos hcond
      have hstep_eq : applyPrefixOps (k + 1) Q =
          applyPrefixOps k Q - MvPolynomial.pderiv j (applyPrefixOps k Q) := by
        simp [applyPrefixOps, hlt, j]
      rw [hstep_eq, hupd]
      exact ⟨h1, h2, fun i ↦ (h3 i).trans (hP_bar i)⟩
  -- Relate `applyPrefixOps m Q` to `applyDiffOpsFrom 0 Q` (commutativity of `1 - ∂_j`).
  have hcomm_op : ∀ (j : Fin m) (k : ℕ) (P : MvPolynomial (Fin m) ℝ),
      applyDiffOpsFrom k (P - MvPolynomial.pderiv j P) =
        applyDiffOpsFrom k P - MvPolynomial.pderiv j (applyDiffOpsFrom k P) := by
    intro j k
    induction hr : m - k generalizing k with
    | zero =>
      intro P; unfold applyDiffOpsFrom; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    | succ n ih =>
      intro P
      have hlt : k < m := by omega
      unfold applyDiffOpsFrom
      rw [dite_eq_left hlt, dite_eq_left hlt]
      have hswap : (P - MvPolynomial.pderiv j P) -
          MvPolynomial.pderiv ⟨k, hlt⟩ (P - MvPolynomial.pderiv j P) =
          (P - MvPolynomial.pderiv ⟨k, hlt⟩ P) -
            MvPolynomial.pderiv j (P - MvPolynomial.pderiv ⟨k, hlt⟩ P) := by
        rw [map_sub, map_sub, MvPolynomial.pderiv_comm ⟨k, hlt⟩ j P]; abel
      rw [hswap]
      exact ih (k + 1) (by omega) _
  have hprefix_eq_diffOps : ∀ k ≤ m, ∀ P : MvPolynomial (Fin m) ℝ,
      applyDiffOpsFrom 0 P = applyDiffOpsFrom k (applyPrefixOps k P) := by
    intro k
    induction k with
    | zero => intro _ P; rfl
    | succ k ih =>
      intro hk P
      have hlt : k < m := hk
      rw [ih (Nat.le_of_succ_le hk) P]
      conv_lhs => unfold applyDiffOpsFrom
      rw [dite_eq_left hlt]
      simp [applyPrefixOps, hlt]
  have hdiff_eq_prefix : applyDiffOpsFrom 0 Q = applyPrefixOps m Q := by
    rw [hprefix_eq_diffOps m le_rfl Q]
    unfold applyDiffOpsFrom
    rw [dite_eq_right (lt_irrefl m)]
  -- Deduce that all roots of `expectedCharPoly w 0 (fun _ ↦ false)` are `≤ (1 + √ε)²`.
  obtain ⟨_, hm_above, _⟩ := hprefix_ind m le_rfl
  have hzm_eq : (fun i : Fin m ↦ if i.1 < m then t + δ else t) = fun _ ↦ (1 + Real.sqrt ε) ^ 2 := by
    ext i; simp [i.2, ht_add_δ]
  rw [hzm_eq, ← hdiff_eq_prefix] at hm_above
  let M_bound : ℝ := (1 + Real.sqrt ε) ^ 2
  have hroot0_bound : ∀ r ∈ (expectedCharPoly w 0 (fun _ ↦ false)).roots, r ≤ M_bound := by
    intro r hr
    by_contra hgt
    push Not at hgt
    have hr0 : (expectedCharPoly w 0 (fun _ ↦ false)).eval r = 0 :=
      (Polynomial.mem_roots (expectedCharPoly_monic_and_natDegree w 0 _).1.ne_zero).mp hr
    rw [(expectedCharPoly_eval_eq_mixed w 0 (Nat.zero_le m) _ r).1] at hr0
    have hshift_Q : ((r • (1 : _root_.Matrix d d ℝ) - prefixRankOneSum w 0 (fun _ ↦ false)).map
          (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) + ∑ i : Fin m, if 0 ≤ i.1 then
            (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) •
              (avgRankOne w i).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin m) ℝ) else 0).det =
        shiftHom r Q := by
      dsimp only [Q]
      rw [← AlgHom.coe_toRingHom, RingHom.map_det]
      congr 1
      apply _root_.Matrix.ext
      intro a b
      have hpref0 : prefixRankOneSum w 0 (fun _ ↦ false) = 0 := by
        simp [prefixRankOneSum]
      have h1 : r • (1 : _root_.Matrix d d ℝ) = ∑ i : Fin m, r • A i := by
        rw [← hA_sum, Finset.smul_sum]
      rw [hpref0, sub_zero, h1]
      simp only [Nat.zero_le, ↓reduceIte, RingHom.mapMatrix_apply, AlgHom.coe_toRingHom,
        _root_.Matrix.add_apply, _root_.Matrix.map_apply, _root_.Matrix.sum_apply,
        _root_.Matrix.smul_apply, smul_eq_mul, A, shiftHom, map_sum, map_mul,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hshift_Q, applyDiffOpsFrom_shiftHom, eval_zero_shiftHom] at hr0
    exact hm_above (fun _ ↦ r) (fun _ ↦ hgt.le) hr0
  -- Step 3: Walk down the binary interlacing tree `k = 0, 1, ..., m`.
  have htree : ∀ k ≤ m, ∃ σ : Fin m → Bool, ∀ r ∈ (expectedCharPoly w k σ).roots, r ≤ M_bound := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ ↦ false, hroot0_bound⟩
    | succ k ih =>
      intro hk
      obtain ⟨σ, hσ⟩ := ih (Nat.le_of_succ_le hk)
      have hlt : k < m := hk
      have hhalf : expectedCharPoly w k σ =
          (1 / 2 : ℝ) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ false) +
          (1 / 2 : ℝ) • expectedCharPoly w (k + 1) (Function.update σ ⟨k, hlt⟩ true) := by
        conv_lhs => unfold expectedCharPoly
        rw [dite_eq_left hlt]
      rw [hhalf] at hσ
      obtain ⟨h0m, h0d⟩ :=
        expectedCharPoly_monic_and_natDegree w (k + 1) (Function.update σ ⟨k, hlt⟩ false)
      obtain ⟨h1m, h1d⟩ :=
        expectedCharPoly_monic_and_natDegree w (k + 1) (Function.update σ ⟨k, hlt⟩ true)
      rcases exists_roots_le_of_convex_splits h0m h0d h1m h1d
          (fun t ht ↦ expectedCharPoly_convex_splits w hlt σ ht) hσ with h0 | h1
      · exact ⟨Function.update σ ⟨k, hlt⟩ false, h0⟩
      · exact ⟨Function.update σ ⟨k, hlt⟩ true, h1⟩
  obtain ⟨σ, hσ⟩ := htree m le_rfl
  have hm_eq : expectedCharPoly w m σ =
      charPoly (∑ i : Fin m, _root_.Matrix.vecMulVec (w i (σ i)) (w i (σ i))) := by
    unfold expectedCharPoly; rw [dite_eq_right (lt_irrefl m)]
  rw [hm_eq] at hσ
  have hS_herm : (∑ i : Fin m, _root_.Matrix.vecMulVec (w i (σ i)) (w i (σ i))).IsHermitian := by
    rw [_root_.Matrix.IsHermitian, _root_.Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext a b; simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.vecMulVec_apply, mul_comm]
  exact ⟨σ, exists_le_smul_one_of_charPoly_roots_le hS_herm hσ⟩

end MixedCharPoly

end CslibFrontier.Foundations.LinearAlgebra.Matrix
