/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Circuit
public import CslibFrontier.Computability.Circuit.InnerSize
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Noncommutative Cayley Determinant and Permanent Reduction

This module defines the noncommutative Cayley determinant and Cayley permanent in the free
associative algebra `FreeAlgebra K (Fin (n * n))` over any commutative ring `K`, relates them to
the commutative generic determinant and permanent under abelianization, and proves an unconditional
polynomial-size circuit reduction from the `2n × 2n` noncommutative Cayley determinant to the
`n × n` noncommutative Cayley permanent.

The reduction substitutes `n × n` matrix units into the `2n × 2n` matrix variables, sending
even-even entries `(2i, 2j)` to `y_{i, j} E_{0, j}`, odd-odd entries `(2i + 1, 2j + 1)` to
`E_{j, 0}`, and mixed-parity entries to `0`. Under this substitution, all cross-parity and
mismatched-permutation products vanish, while surviving pairs `(σ, σ)` have squared sign
`sgn(σ)^2 = 1`, yielding `cayleyPerm K n` in the `(0, 0)` matrix entry over every commutative
ring `K`. Simulating an arbitrary noncommutative arithmetic circuit entrywise over `n × n`
matrices then produces a scalar noncommutative arithmetic circuit of size at most
`2 * n ^ 3 * s + 2` (and inner size at most `2 * n ^ 3 * c.innerSize`) computing `cayleyPerm K n`.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.Noncommutative.cayleyDet`: row-ordered noncommutative Cayley
  determinant in `FreeAlgebra K (Fin (n * n))`.
* `CslibFrontier.Circuits.Arithmetic.Noncommutative.cayleyPerm`: row-ordered noncommutative Cayley
  permanent in `FreeAlgebra K (Fin (n * n))`.
* `CslibFrontier.Circuits.Arithmetic.Noncommutative.blockInterleavingSubst`: the `m × m`
  matrix-unit substitution mapping `2m × 2m` variables into `Matrix (Fin m) (Fin m) _`.

## Main results

* `CslibFrontier.Circuits.Arithmetic.Noncommutative.lift_X_cayleyDet`: abelianization of
  `cayleyDet K n` recovers `(genericMatrix K n).det`.
* `CslibFrontier.Circuits.Arithmetic.Noncommutative.lift_X_cayleyPerm`: abelianization of
  `cayleyPerm K n` recovers `(genericMatrix K n).permanent`.
* `CslibFrontier.Circuits.Arithmetic.Noncommutative.lift_blockInterleavingSubst_cayleyDet`:
  block-interleaving identity evaluating `cayleyDet K (2 * m)` to
  `Matrix.single 0 0 (cayleyPerm K m)`.
* `CslibFrontier.Circuits.Arithmetic.Noncommutative.cayleyPerm_circuit_of_cayleyDet_circuit`:
  polynomial-size reduction from noncommutative arithmetic circuits computing `cayleyDet K (2 * n)`
  to noncommutative arithmetic circuits computing `cayleyPerm K n`.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Noncommutative

open Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Cayley Determinant and Permanent -/

section Definitions

variable {K : Type*}

/-- The noncommutative Cayley determinant in `FreeAlgebra K (Fin (n * n))`, with monomial factors
ordered by increasing row index `0, 1, ..., n - 1`. -/
noncomputable def cayleyDet (K : Type*) [CommRing K] (n : ℕ) :
    FreeAlgebra K (Fin (n * n)) :=
  ∑ σ : Equiv.Perm (Fin n),
    Equiv.Perm.sign σ •
      (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι K (finProdFinEquiv (i, σ i))).prod

/-- Expansion formula for `cayleyDet`. -/
theorem cayleyDet_eq_sum [CommRing K] (n : ℕ) :
    cayleyDet K n = ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ •
        (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι K (finProdFinEquiv (i, σ i))).prod := by
  rfl

/-- The noncommutative Cayley permanent in `FreeAlgebra K (Fin (n * n))`, with monomial factors
ordered by increasing row index `0, 1, ..., n - 1`. -/
noncomputable def cayleyPerm (K : Type*) [CommSemiring K] (n : ℕ) :
    FreeAlgebra K (Fin (n * n)) :=
  ∑ σ : Equiv.Perm (Fin n),
    (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι K (finProdFinEquiv (i, σ i))).prod

/-- Expansion formula for `cayleyPerm`. -/
theorem cayleyPerm_eq_sum [CommSemiring K] (n : ℕ) :
    cayleyPerm K n = ∑ σ : Equiv.Perm (Fin n),
      (List.ofFn fun i : Fin n ↦ FreeAlgebra.ι K (finProdFinEquiv (i, σ i))).prod := by
  rfl

/-- `cayleyDet K 0 = 1`. -/
@[simp] theorem cayleyDet_zero [CommRing K] : cayleyDet K 0 = 1 := by
  simp [cayleyDet]

/-- `cayleyPerm K 0 = 1`. -/
@[simp] theorem cayleyPerm_zero [CommSemiring K] : cayleyPerm K 0 = 1 := by
  simp [cayleyPerm]

private theorem list_prod_ofFn_eq_finset_prod {M : Type*} [CommMonoid M] :
    ∀ {n : ℕ} (f : Fin n → M), (List.ofFn f).prod = ∏ i : Fin n, f i
  | 0, _ => by simp
  | _ + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_prod_ofFn_eq_finset_prod]

/-- Abelianizing `cayleyDet K n` recovers `(genericMatrix K n).det`. -/
theorem lift_X_cayleyDet [CommRing K] (n : ℕ) :
    FreeAlgebra.lift K MvPolynomial.X (cayleyDet K n) = (genericMatrix K n).det := by
  have hdet : (genericMatrix K n).det =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ •
        ∏ i : Fin n,
          (MvPolynomial.X (finProdFinEquiv (i, σ i)) : MvPolynomial (Fin (n * n)) K) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  rw [cayleyDet, hdet, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn,
    list_prod_ofFn_eq_finset_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Abelianizing `cayleyPerm K n` recovers `(genericMatrix K n).permanent`. -/
theorem lift_X_cayleyPerm [CommSemiring K] (n : ℕ) :
    FreeAlgebra.lift K MvPolynomial.X (cayleyPerm K n) = (genericMatrix K n).permanent := by
  have hperm : (genericMatrix K n).permanent =
      ∑ σ : Equiv.Perm (Fin n),
        ∏ i : Fin n,
          (MvPolynomial.X (finProdFinEquiv (i, σ i)) : MvPolynomial (Fin (n * n)) K) := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    rfl
  rw [cayleyPerm, hperm, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_list_prod, List.map_ofFn, list_prod_ofFn_eq_finset_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

end Definitions

/-! ### Algebraic Block-Interleaving Identity -/

section BlockInterleaving

private def evenOddEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | .inl i => ⟨2 * i.val, by omega⟩
    | .inr i => ⟨2 * i.val + 1, by omega⟩
  invFun k :=
    if h : k.val % 2 = 0 then .inl ⟨k.val / 2, by omega⟩ else .inr ⟨k.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      dsimp only
      rw [dite_eq_left (by omega)]
      congr 1
      ext
      dsimp only
      omega
    | inr i =>
      dsimp only
      rw [dite_eq_right (by omega)]
      congr 1
      ext
      dsimp only
      omega
  right_inv k := by
    dsimp only
    split_ifs with h
    · ext
      dsimp only
      omega
    · ext
      dsimp only
      omega

private def interleavePerm (m : ℕ) (σ τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) :=
  (evenOddEquiv m).permCongr (Equiv.Perm.sumCongr σ τ)

private theorem interleavePerm_even {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (i : Fin m) :
    interleavePerm m σ τ ⟨2 * i.val, by omega⟩ = ⟨2 * (σ i).val, by omega⟩ := by
  have h : (⟨2 * i.val, by omega⟩ : Fin (2 * m)) = evenOddEquiv m (.inl i) := rfl
  rw [h, interleavePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem interleavePerm_odd {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (i : Fin m) :
    interleavePerm m σ τ ⟨2 * i.val + 1, by omega⟩ = ⟨2 * (τ i).val + 1, by omega⟩ := by
  have h : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) = evenOddEquiv m (.inr i) := rfl
  rw [h, interleavePerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem sign_interleavePerm {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (interleavePerm m σ τ) = Equiv.Perm.sign σ * Equiv.Perm.sign τ := by
  rw [interleavePerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]

private theorem interleavePerm_injective (m : ℕ) :
    Function.Injective (fun p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦
      interleavePerm m p.1 p.2) := by
  rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
  have hsum : Equiv.Perm.sumCongr σ₁ τ₁ = Equiv.Perm.sumCongr σ₂ τ₂ :=
    (evenOddEquiv m).permCongr.injective h
  refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun i ↦ ?_)
  · exact Sum.inl.inj (Equiv.congr_fun hsum (.inl i))
  · exact Sum.inr.inj (Equiv.congr_fun hsum (.inr i))

private theorem exists_interleavePerm_of_parity {m : ℕ} {π : Equiv.Perm (Fin (2 * m))}
    (hpar : ∀ r : Fin (2 * m), (π r).val % 2 = r.val % 2) :
    ∃ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), interleavePerm m p.1 p.2 = π := by
  let σf : Fin m → Fin m := fun i ↦ ⟨(π ⟨2 * i.val, by omega⟩).val / 2, by omega⟩
  let τf : Fin m → Fin m := fun i ↦ ⟨(π ⟨2 * i.val + 1, by omega⟩).val / 2, by omega⟩
  have hσ_inj : Function.Injective σf := by
    intro i j hij
    have hval := congrArg Fin.val hij
    have hi := hpar ⟨2 * i.val, by omega⟩
    have hj := hpar ⟨2 * j.val, by omega⟩
    have hπ : π ⟨2 * i.val, by omega⟩ = π ⟨2 * j.val, by omega⟩ := by
      ext
      dsimp only [σf] at hval
      dsimp only at hi hj
      omega
    have harg := congrArg Fin.val (π.injective hπ)
    ext
    dsimp only at harg
    omega
  have hτ_inj : Function.Injective τf := by
    intro i j hij
    have hval := congrArg Fin.val hij
    have hi := hpar ⟨2 * i.val + 1, by omega⟩
    have hj := hpar ⟨2 * j.val + 1, by omega⟩
    have hπ : π ⟨2 * i.val + 1, by omega⟩ = π ⟨2 * j.val + 1, by omega⟩ := by
      ext
      dsimp only [τf] at hval
      dsimp only at hi hj
      omega
    have harg := congrArg Fin.val (π.injective hπ)
    ext
    dsimp only at harg
    omega
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ_inj)
  let τ : Equiv.Perm (Fin m) := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hτ_inj)
  refine ⟨(σ, τ), Equiv.ext fun r ↦ ?_⟩
  by_cases hr : r.val % 2 = 0
  · let i : Fin m := ⟨r.val / 2, by omega⟩
    have hreq : r = ⟨2 * i.val, by omega⟩ := by ext; dsimp only [i]; omega
    rw [hreq, interleavePerm_even]
    have hp := hpar ⟨2 * i.val, by omega⟩
    ext
    dsimp only [σ, Equiv.ofBijective_apply, σf]
    omega
  · let i : Fin m := ⟨r.val / 2, by omega⟩
    have hreq : r = ⟨2 * i.val + 1, by omega⟩ := by ext; dsimp only [i]; omega
    rw [hreq, interleavePerm_odd]
    have hp := hpar ⟨2 * i.val + 1, by omega⟩
    ext
    dsimp only [τ, Equiv.ofBijective_apply, τf]
    omega

private theorem list_prod_ofFn_two_mul {R : Type*} [Monoid R] :
    ∀ {m : ℕ} (f : Fin (2 * m) → R),
      (List.ofFn f).prod =
        (List.ofFn fun i : Fin m ↦ f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩).prod
  | 0, _ => by simp
  | m + 1, f => by
    let g : Fin (2 * m + 2) → R := fun k ↦ f ⟨k.val, by omega⟩
    have hfg : List.ofFn f = List.ofFn g := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ by simp [g]
    rw [hfg, List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat, mul_assoc]
    have hprev : (List.ofFn fun i : Fin (2 * m) ↦ g i.castSucc.castSucc).prod =
        (List.ofFn fun i : Fin m ↦
          f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩).prod :=
      list_prod_ofFn_two_mul (fun k : Fin (2 * m) ↦ g k.castSucc.castSucc)
    rw [hprev, List.ofFn_succ', List.prod_concat]
    rfl

private theorem list_prod_single_zero {R : Type*} [Semiring R] {m : ℕ} (hm : 0 < m) :
    ∀ {k : ℕ}, 0 < k → ∀ (a : Fin k → R),
      (List.ofFn fun i : Fin k ↦
          Matrix.single (⟨0, hm⟩ : Fin m) (⟨0, hm⟩ : Fin m) (a i)).prod =
        Matrix.single (⟨0, hm⟩ : Fin m) (⟨0, hm⟩ : Fin m) (List.ofFn a).prod
  | 0, hk, _ => (lt_irrefl 0 hk).elim
  | 1, _, a => by simp
  | k + 2, _, a => by
    have hrhs : (List.ofFn a).prod = a 0 * (List.ofFn fun i : Fin (k + 1) ↦ a i.succ).prod := by
      rw [List.ofFn_succ, List.prod_cons]
    rw [List.ofFn_succ, List.prod_cons,
      list_prod_single_zero hm (Nat.zero_lt_succ k) (fun i ↦ a i.succ),
      Matrix.single_mul_single_same, hrhs]

private theorem matrix_single_sum {R : Type*} [AddCommMonoid R] {m : ℕ} {α : Type*}
    [DecidableEq (Fin m)] (a b : Fin m) (s : Finset α) (f : α → R) :
    Matrix.single a b (∑ x ∈ s, f x) = ∑ x ∈ s, Matrix.single a b (f x) := by
  ext i j
  simp only [Matrix.single, Matrix.of_apply, Matrix.sum_apply]
  split_ifs <;> simp

/-- The `m × m` matrix-unit substitution (`m > 0`) sending even-even entries `(2i, 2j)` to
`y_{i, j} E_{0, j}`, odd-odd entries `(2i + 1, 2j + 1)` to `E_{j, 0}`, and mixed-parity entries
to `0`. -/
noncomputable def blockInterleavingSubst (K : Type*) [CommRing K] (m : ℕ) (hm : 0 < m)
    (k : Fin ((2 * m) * (2 * m))) :
    Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))) :=
  let rc := finProdFinEquiv.symm k
  if rc.1.val % 2 = 0 ∧ rc.2.val % 2 = 0 then
    Matrix.single ⟨0, hm⟩ ⟨rc.2.val / 2, by omega⟩
      (FreeAlgebra.ι K (finProdFinEquiv (⟨rc.1.val / 2, by omega⟩, ⟨rc.2.val / 2, by omega⟩)))
  else if rc.1.val % 2 = 1 ∧ rc.2.val % 2 = 1 then
    Matrix.single ⟨rc.2.val / 2, by omega⟩ ⟨0, hm⟩ 1
  else 0

private theorem blockInterleavingSubst_even_even (K : Type*) [CommRing K] {m : ℕ} (hm : 0 < m)
    (i j : Fin m) :
    blockInterleavingSubst K m hm
        (finProdFinEquiv (⟨2 * i.val, by omega⟩, ⟨2 * j.val, by omega⟩)) =
      Matrix.single ⟨0, hm⟩ j (FreeAlgebra.ι K (finProdFinEquiv (i, j))) := by
  simp only [blockInterleavingSubst, Equiv.symm_apply_apply]
  rw [ite_eq_left ⟨by omega, by omega⟩]
  have hi : (⟨2 * i.val / 2, by omega⟩ : Fin m) = i := by ext; dsimp only; omega
  have hj : (⟨2 * j.val / 2, by omega⟩ : Fin m) = j := by ext; dsimp only; omega
  rw [hi, hj]

private theorem blockInterleavingSubst_odd_odd (K : Type*) [CommRing K] {m : ℕ} (hm : 0 < m)
    (i j : Fin m) :
    blockInterleavingSubst K m hm
        (finProdFinEquiv (⟨2 * i.val + 1, by omega⟩, ⟨2 * j.val + 1, by omega⟩)) =
      Matrix.single j ⟨0, hm⟩ 1 := by
  simp only [blockInterleavingSubst, Equiv.symm_apply_apply]
  rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
  have hj : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin m) = j := by ext; dsimp only; omega
  rw [hj]

private theorem blockInterleavingSubst_of_parity_ne (K : Type*) [CommRing K] {m : ℕ} (hm : 0 < m)
    {r c : Fin (2 * m)} (h : c.val % 2 ≠ r.val % 2) :
    blockInterleavingSubst K m hm (finProdFinEquiv (r, c)) = 0 := by
  simp only [blockInterleavingSubst, Equiv.symm_apply_apply]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Evaluating `cayleyDet K (2 * m)` under `blockInterleavingSubst K m hm` yields
`cayleyPerm K m` in the `(0, 0)` matrix entry and `0` elsewhere, over every commutative ring `K`. -/
theorem lift_blockInterleavingSubst_cayleyDet (K : Type*) [CommRing K] {m : ℕ} (hm : 0 < m) :
    FreeAlgebra.lift K (blockInterleavingSubst K m hm) (cayleyDet K (2 * m)) =
      Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ (cayleyPerm K m) := by
  rw [cayleyDet_eq_sum, map_sum]
  have hterm : ∀ π : Equiv.Perm (Fin (2 * m)),
      FreeAlgebra.lift K (blockInterleavingSubst K m hm)
        (Equiv.Perm.sign π •
          (List.ofFn fun r : Fin (2 * m) ↦ FreeAlgebra.ι K (finProdFinEquiv (r, π r))).prod) =
      Equiv.Perm.sign π •
        (List.ofFn fun r : Fin (2 * m) ↦
          blockInterleavingSubst K m hm (finProdFinEquiv (r, π r))).prod := by
    intro π
    rw [Units.smul_def, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn]
    congr 2
    ext r
    simp
  simp_rw [hterm]
  have hzero : ∀ π : Equiv.Perm (Fin (2 * m)),
      (∀ p : Equiv.Perm (Fin m) × Equiv.Perm (Fin m), interleavePerm m p.1 p.2 ≠ π) →
      Equiv.Perm.sign π •
        (List.ofFn fun r : Fin (2 * m) ↦
          blockInterleavingSubst K m hm (finProdFinEquiv (r, π r))).prod = 0 := by
    intro π hnot
    have hne : ¬ ∀ r : Fin (2 * m), (π r).val % 2 = r.val % 2 := fun hpar ↦ by
      obtain ⟨p, hp⟩ := exists_interleavePerm_of_parity hpar
      exact hnot p hp
    push Not at hne
    obtain ⟨r, hr⟩ := hne
    have hmem : (0 : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m)))) ∈
        List.ofFn fun r : Fin (2 * m) ↦
          blockInterleavingSubst K m hm (finProdFinEquiv (r, π r)) := by
      rw [List.mem_ofFn]
      exact ⟨r, blockInterleavingSubst_of_parity_ne K hm hr⟩
    rw [List.prod_eq_zero hmem, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p :
      Equiv.Perm (Fin m) × Equiv.Perm (Fin m) ↦ interleavePerm m p.1 p.2))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ interleavePerm_injective m h), Fintype.sum_prod_type]
    rw [cayleyPerm_eq_sum, matrix_single_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single σ]
    · rw [sign_interleavePerm, Int.units_mul_self, one_smul, list_prod_ofFn_two_mul]
      have hpair : (fun i : Fin m ↦
          blockInterleavingSubst K m hm (finProdFinEquiv (⟨2 * i.val, by omega⟩,
              interleavePerm m σ σ ⟨2 * i.val, by omega⟩)) *
          blockInterleavingSubst K m hm (finProdFinEquiv (⟨2 * i.val + 1, by omega⟩,
              interleavePerm m σ σ ⟨2 * i.val + 1, by omega⟩))) =
          fun i : Fin m ↦
            Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ (FreeAlgebra.ι K (finProdFinEquiv (i, σ i))) := by
        funext i
        rw [interleavePerm_even, interleavePerm_odd, blockInterleavingSubst_even_even,
          blockInterleavingSubst_odd_odd, Matrix.single_mul_single_same, mul_one]
      rw [hpair]
      exact list_prod_single_zero hm hm _
    · intro τ _ hne
      rw [list_prod_ofFn_two_mul]
      have hex : ∃ i : Fin m, σ i ≠ τ i := by
        by_contra hall
        push Not at hall
        exact hne (Equiv.ext fun i ↦ (hall i).symm)
      obtain ⟨i, hi⟩ := hex
      have hmem : (0 : Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m)))) ∈
          List.ofFn fun i : Fin m ↦
            blockInterleavingSubst K m hm (finProdFinEquiv (⟨2 * i.val, by omega⟩,
                interleavePerm m σ τ ⟨2 * i.val, by omega⟩)) *
            blockInterleavingSubst K m hm (finProdFinEquiv (⟨2 * i.val + 1, by omega⟩,
                interleavePerm m σ τ ⟨2 * i.val + 1, by omega⟩)) := by
        rw [List.mem_ofFn]
        refine ⟨i, ?_⟩
        rw [interleavePerm_even, interleavePerm_odd, blockInterleavingSubst_even_even,
          blockInterleavingSubst_odd_odd, Matrix.single_mul_single_of_ne _ _ _ _ hi]
      rw [List.prod_eq_zero hmem, smul_zero]
    · intro h
      exact (h (Finset.mem_univ σ)).elim
  · intro π _ hnot
    exact hzero π fun p hp ↦ hnot (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)

end BlockInterleaving

/-! ### Matrix-Algebra Circuit Simulation -/

section MatrixSimulation

variable {K : Type*}

private theorem card_innerGates_gate_const {m g : ℕ} (p : Program (arithSignature K) m g) (a : K) :
    (p.gate ⟨.const a, Fin.elim0⟩).innerGates.card = p.innerGates.card := by
  have heq : (p.gate ⟨.const a, Fin.elim0⟩).innerGates = p.innerGates.map Fin.castSuccEmb := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [Program.innerGates]
    · simp [Program.innerGates]
  rw [heq, Finset.card_map]

private theorem card_innerGates_gate_add {m g : ℕ} (p : Program (arithSignature K) m g)
    (wires : Fin 2 → Wire m g) :
    (p.gate ⟨.add, wires⟩).innerGates.card = p.innerGates.card + 1 := by
  have heq : (p.gate ⟨.add, wires⟩).innerGates =
      insert (Fin.last g) (p.innerGates.map Fin.castSuccEmb) := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [Program.innerGates]
    · simp [Program.innerGates, Fin.castSucc_ne_last]
  rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]

private theorem card_innerGates_gate_mul {m g : ℕ} (p : Program (arithSignature K) m g)
    (wires : Fin 2 → Wire m g) :
    (p.gate ⟨.mul, wires⟩).innerGates.card = p.innerGates.card + 1 := by
  have heq : (p.gate ⟨.mul, wires⟩).innerGates =
      insert (Fin.last g) (p.innerGates.map Fin.castSuccEmb) := by
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [Program.innerGates]
    · simp [Program.innerGates, Fin.castSucc_ne_last]
  rw [heq, Finset.card_insert_of_notMem (by simp), Finset.card_map]

variable [CommRing K]

private noncomputable def evalOptNC {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g') :
    Option (Wire (m * m) g') → FreeAlgebra K (Fin (m * m))
  | none => 0
  | some w => p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w

private theorem optAddStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (u? v? : Option (Wire (m * m) g')) :
    ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
      (liftW : Wire (m * m) g' → Wire (m * m) g'')
      (res : Option (Wire (m * m) g'')),
      g'' ≤ g' + 1 ∧
      p''.innerGates.card ≤ p'.innerGates.card + 1 ∧
      (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
        p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
      evalOptNC p'' res = evalOptNC p' u? + evalOptNC p' v? := by
  cases u? with
  | none =>
    exact ⟨g', p', id, v?, by omega, by omega, fun _ ↦ rfl, by simp [evalOptNC]⟩
  | some u =>
    cases v? with
    | none =>
      exact ⟨g', p', id, some u, by omega, by omega, fun _ ↦ rfl, by simp [evalOptNC]⟩
    | some v =>
      let line : Line (arithSignature K) (m * m) g' := ⟨.add, fun i ↦ if i = 0 then u else v⟩
      refine ⟨g' + 1, p'.gate line, Wire.castSucc, some (.gate (Fin.last g')), le_rfl,
        (card_innerGates_gate_add p' _).le,
        fun w ↦ p'.trace_gate_castSucc line _ _ w, ?_⟩
      change (p'.gate line).eval _ _ (Fin.last g') = _
      rw [Program.eval_gate_last]
      rfl

private theorem optMulStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (u? v? : Option (Wire (m * m) g')) :
    ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
      (liftW : Wire (m * m) g' → Wire (m * m) g'')
      (res : Option (Wire (m * m) g'')),
      g'' ≤ g' + 1 ∧
      p''.innerGates.card ≤ p'.innerGates.card + 1 ∧
      (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
        p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
      evalOptNC p'' res = evalOptNC p' u? * evalOptNC p' v? := by
  cases u? with
  | none =>
    exact ⟨g', p', id, none, by omega, by omega, fun _ ↦ rfl, by simp [evalOptNC]⟩
  | some u =>
    cases v? with
    | none =>
      exact ⟨g', p', id, none, by omega, by omega, fun _ ↦ rfl, by simp [evalOptNC]⟩
    | some v =>
      let line : Line (arithSignature K) (m * m) g' := ⟨.mul, fun i ↦ if i = 0 then u else v⟩
      refine ⟨g' + 1, p'.gate line, Wire.castSucc, some (.gate (Fin.last g')), le_rfl,
        (card_innerGates_gate_mul p' _).le,
        fun w ↦ p'.trace_gate_castSucc line _ _ w, ?_⟩
      change (p'.gate line).eval _ _ (Fin.last g') = _
      rw [Program.eval_gate_last]
      rfl

private theorem optDotStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (A B : Fin m → Option (Wire (m * m) g')) :
    ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
        (liftW : Wire (m * m) g' → Wire (m * m) g'')
        (res : Option (Wire (m * m) g'')),
        g'' ≤ g' + 2 * k ∧
        p''.innerGates.card ≤ p'.innerGates.card + 2 * k ∧
        (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
          p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
        evalOptNC p'' res = ∑ r ∈ Finset.attachFin (Finset.range k) (fun _ h ↦
            lt_of_lt_of_le (Finset.mem_range.mp h) hk),
          evalOptNC p' (A r) * evalOptNC p' (B r)
  | 0, _ =>
    ⟨g', p', id, none, by omega, by omega, fun _ ↦ rfl, by
      have hempty : Finset.attachFin (Finset.range 0)
          (fun _ h ↦ lt_of_lt_of_le (Finset.mem_range.mp h) (Nat.zero_le m)) = ∅ := by
        ext x; simp
      rw [hempty, Finset.sum_empty]; rfl⟩
  | k + 1, hk => by
    obtain ⟨g₁, p₁, lift₁, acc, hg₁, hin₁, htr₁, heval₁⟩ := optDotStep p' A B k (by omega)
    let r₀ : Fin m := ⟨k, hk⟩
    obtain ⟨g₂, p₂, lift₂, prod, hg₂, hin₂, htr₂, heval₂⟩ :=
      optMulStep p₁ (Option.map lift₁ (A r₀)) (Option.map lift₁ (B r₀))
    obtain ⟨g₃, p₃, lift₃, res, hg₃, hin₃, htr₃, heval₃⟩ :=
      optAddStep p₂ (Option.map lift₂ acc) prod
    have htr123 : ∀ w, p₃.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K)
        (lift₃ (lift₂ (lift₁ w))) =
        p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w :=
      fun w ↦ (htr₃ (lift₂ (lift₁ w))).trans ((htr₂ (lift₁ w)).trans (htr₁ w))
    refine ⟨g₃, p₃, lift₃ ∘ lift₂ ∘ lift₁, res, by omega, by omega, htr123, ?_⟩
    have hliftOpt (u? : Option (Wire (m * m) g')) :
        evalOptNC p₁ (Option.map lift₁ u?) = evalOptNC p' u? := by
      cases u? with
      | none => rfl
      | some u => exact htr₁ u
    have hacc2 : evalOptNC p₂ (Option.map lift₂ acc) = evalOptNC p₁ acc := by
      cases acc with
      | none => rfl
      | some u => exact htr₂ u
    rw [heval₃, hacc2, heval₂, hliftOpt, hliftOpt, heval₁]
    have hset : Finset.attachFin (Finset.range (k + 1)) (fun _ h ↦
          lt_of_lt_of_le (Finset.mem_range.mp h) hk) =
        insert r₀ (Finset.attachFin (Finset.range k) (fun _ h ↦
          lt_of_lt_of_le (Finset.mem_range.mp h) (by omega))) := by
      ext x
      simp only [Finset.mem_attachFin, Finset.mem_range, Finset.mem_insert, r₀, Fin.ext_iff]
      omega
    have hnot : r₀ ∉ Finset.attachFin (Finset.range k) (fun _ h ↦
        lt_of_lt_of_le (Finset.mem_range.mp h) (by omega)) := by
      simp [r₀]
    rw [hset, Finset.sum_insert hnot, add_comm]

private theorem optAddMatStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (A B : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g'))) :
    ∀ idx : ℕ, idx ≤ m * m →
      ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
        (liftW : Wire (m * m) g' → Wire (m * m) g'')
        (C : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g''))),
        g'' ≤ g' + idx ∧
        p''.innerGates.card ≤ p'.innerGates.card + idx ∧
        (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
          p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
        (∀ a b : Fin m, (finProdFinEquiv (a, b)).val < idx →
          evalOptNC p'' (C a b) = evalOptNC p' (A a b) + evalOptNC p' (B a b))
  | 0, _ =>
    ⟨g', p', id, fun _ _ ↦ none, by omega, by omega, fun _ ↦ rfl,
      fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | idx + 1, hidx => by
    obtain ⟨g₁, p₁, lift₁, C₁, hg₁, hin₁, htr₁, heval₁⟩ := optAddMatStep p' A B idx (by omega)
    let ab := finProdFinEquiv.symm ⟨idx, hidx⟩
    obtain ⟨g₂, p₂, lift₂, c_ab, hg₂, hin₂, htr₂, heval₂⟩ :=
      optAddStep p₁ (Option.map lift₁ (A ab.1 ab.2)) (Option.map lift₁ (B ab.1 ab.2))
    let C₂ : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂)) :=
      fun a b ↦ if (a, b) = ab then c_ab else Option.map lift₂ (C₁ a b)
    refine ⟨g₂, p₂, lift₂ ∘ lift₁, C₂, by omega, by omega,
      fun w ↦ (htr₂ (lift₁ w)).trans (htr₁ w), ?_⟩
    intro a b hlt
    by_cases hab : (a, b) = ab
    · obtain ⟨rfl, rfl⟩ : a = ab.1 ∧ b = ab.2 := Prod.mk.inj hab
      simp only [C₂, ite_eq_left rfl]
      have hA : evalOptNC p₁ (Option.map lift₁ (A ab.1 ab.2)) = evalOptNC p' (A ab.1 ab.2) := by
        cases A ab.1 ab.2 with | none => rfl | some u => exact htr₁ u
      have hB : evalOptNC p₁ (Option.map lift₁ (B ab.1 ab.2)) = evalOptNC p' (B ab.1 ab.2) := by
        cases B ab.1 ab.2 with | none => rfl | some u => exact htr₁ u
      rw [heval₂, hA, hB]
    · simp only [C₂, ite_eq_right hab]
      have hne_idx : (finProdFinEquiv (a, b)).val ≠ idx := fun h ↦ by
        have h' : finProdFinEquiv (a, b) = ⟨idx, hidx⟩ := Fin.ext h
        exact hab (by simpa [ab] using congrArg finProdFinEquiv.symm h')
      have hlt' : (finProdFinEquiv (a, b)).val < idx := by omega
      have hC : evalOptNC p₂ (Option.map lift₂ (C₁ a b)) = evalOptNC p₁ (C₁ a b) := by
        cases C₁ a b with | none => rfl | some u => exact htr₂ u
      rw [hC, heval₁ a b hlt']

private theorem optMulMatStep {m g' : ℕ} (p' : Program (arithSignature K) (m * m) g')
    (A B : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g'))) :
    ∀ idx : ℕ, idx ≤ m * m →
      ∃ (g'' : ℕ) (p'' : Program (arithSignature K) (m * m) g'')
        (liftW : Wire (m * m) g' → Wire (m * m) g'')
        (C : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g''))),
        g'' ≤ g' + 2 * m * idx ∧
        p''.innerGates.card ≤ p'.innerGates.card + 2 * m * idx ∧
        (∀ w, p''.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (liftW w) =
          p'.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ∧
        (∀ a b : Fin m, (finProdFinEquiv (a, b)).val < idx →
          evalOptNC p'' (C a b) = ∑ r : Fin m, evalOptNC p' (A a r) * evalOptNC p' (B r b))
  | 0, _ =>
    ⟨g', p', id, fun _ _ ↦ none, by omega, by omega, fun _ ↦ rfl,
      fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | idx + 1, hidx => by
    obtain ⟨g₁, p₁, lift₁, C₁, hg₁, hin₁, htr₁, heval₁⟩ := optMulMatStep p' A B idx (by omega)
    let ab := finProdFinEquiv.symm ⟨idx, hidx⟩
    obtain ⟨g₂, p₂, lift₂, c_ab, hg₂, hin₂, htr₂, heval₂⟩ :=
      optDotStep p₁ (fun r ↦ Option.map lift₁ (A ab.1 r)) (fun r ↦ Option.map lift₁ (B r ab.2))
        m le_rfl
    let C₂ : Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂)) :=
      fun a b ↦ if (a, b) = ab then c_ab else Option.map lift₂ (C₁ a b)
    have hmul_bound1 : g₂ ≤ g' + 2 * m * (idx + 1) := by
      have : 2 * m * (idx + 1) = 2 * m * idx + 2 * m := by ring
      omega
    have hmul_bound2 : p₂.innerGates.card ≤ p'.innerGates.card + 2 * m * (idx + 1) := by
      have : 2 * m * (idx + 1) = 2 * m * idx + 2 * m := by ring
      omega
    refine ⟨g₂, p₂, lift₂ ∘ lift₁, C₂, hmul_bound1, hmul_bound2,
      fun w ↦ (htr₂ (lift₁ w)).trans (htr₁ w), ?_⟩
    intro a b hlt
    by_cases hab : (a, b) = ab
    · obtain ⟨rfl, rfl⟩ : a = ab.1 ∧ b = ab.2 := Prod.mk.inj hab
      simp only [C₂, ite_eq_left rfl]
      have huniv : Finset.attachFin (Finset.range m) (fun _ h ↦ by
          exact Finset.mem_range.mp h) = Finset.univ := by
        ext r
        simp
      rw [heval₂, huniv]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hA : evalOptNC p₁ (Option.map lift₁ (A ab.1 r)) = evalOptNC p' (A ab.1 r) := by
        cases A ab.1 r with | none => rfl | some u => exact htr₁ u
      have hB : evalOptNC p₁ (Option.map lift₁ (B r ab.2)) = evalOptNC p' (B r ab.2) := by
        cases B r ab.2 with | none => rfl | some u => exact htr₁ u
      rw [hA, hB]
    · simp only [C₂, ite_eq_right hab]
      have hne_idx : (finProdFinEquiv (a, b)).val ≠ idx := fun h ↦ by
        have h' : finProdFinEquiv (a, b) = ⟨idx, hidx⟩ := Fin.ext h
        exact hab (by simpa [ab] using congrArg finProdFinEquiv.symm h')
      have hlt' : (finProdFinEquiv (a, b)).val < idx := by omega
      have hC : evalOptNC p₂ (Option.map lift₂ (C₁ a b)) = evalOptNC p₁ (C₁ a b) := by
        cases C₁ a b with | none => rfl | some u => exact htr₂ u
      rw [hC, heval₁ a b hlt']

private theorem simulateProgramMatrix {m g : ℕ} (hm : 0 < m)
    (p : Program (arithSignature K) ((2 * m) * (2 * m)) g) :
    ∃ (g' : ℕ) (p' : Program (arithSignature K) (m * m) g')
      (M : Wire ((2 * m) * (2 * m)) g → Matrix (Fin m) (Fin m) (Option (Wire (m * m) g'))),
      g' ≤ 2 * m ^ 3 * g + 1 ∧
      p'.innerGates.card ≤ 2 * m ^ 3 * p.innerGates.card ∧
      (∀ w a b, evalOptNC p' (M w a b) =
        p.trace (arithInterpretationWith K (algebraMap K _))
          (blockInterleavingSubst K m hm) w a b) := by
  induction p with
  | empty =>
    let p₀ : Program (arithSignature K) (m * m) 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let M₀ : Wire ((2 * m) * (2 * m)) 0 → Matrix (Fin m) (Fin m) (Option (Wire (m * m) 1))
      | .gate k => k.elim0
      | .input k => Matrix.of fun a b ↦
        let rc := finProdFinEquiv.symm k
        if hr : rc.1.val % 2 = 0 ∧ rc.2.val % 2 = 0 then
          if a = ⟨0, hm⟩ ∧ b = ⟨rc.2.val / 2, by omega⟩ then
            some (.input (finProdFinEquiv (⟨rc.1.val / 2, by omega⟩, ⟨rc.2.val / 2, by omega⟩)))
          else none
        else if hr' : rc.1.val % 2 = 1 ∧ rc.2.val % 2 = 1 then
          if a = ⟨rc.2.val / 2, by omega⟩ ∧ b = ⟨0, hm⟩ then
            some (.gate (Fin.last 0))
          else none
        else none
    refine ⟨1, p₀, M₀, by simp, ?_, ?_⟩
    · rw [card_innerGates_gate_const]
      simp [Program.innerGates]
    · intro w a b
      cases w with
      | gate k => exact k.elim0
      | input k =>
        simp only [M₀, Matrix.of_apply, Program.trace_input, blockInterleavingSubst]
        by_cases h1 : (finProdFinEquiv.symm k).1.val % 2 = 0 ∧
            (finProdFinEquiv.symm k).2.val % 2 = 0
        · rw [dite_eq_left h1, ite_eq_left h1]
          by_cases hab : a = ⟨0, hm⟩ ∧ b = ⟨(finProdFinEquiv.symm k).2.val / 2, by omega⟩
          · rw [ite_eq_left hab]
            rcases hab with ⟨rfl, rfl⟩
            simp [evalOptNC, Matrix.single]
          · rw [ite_eq_right hab]
            simp only [evalOptNC, Matrix.single, Matrix.of_apply]
            rw [ite_eq_right (fun h ↦ hab ⟨h.1.symm, h.2.symm⟩)]
        · rw [dite_eq_right h1, ite_eq_right h1]
          by_cases h2 : (finProdFinEquiv.symm k).1.val % 2 = 1 ∧
              (finProdFinEquiv.symm k).2.val % 2 = 1
          · rw [dite_eq_left h2, ite_eq_left h2]
            by_cases hab : a = ⟨(finProdFinEquiv.symm k).2.val / 2, by omega⟩ ∧ b = ⟨0, hm⟩
            · rw [ite_eq_left hab]
              rcases hab with ⟨rfl, rfl⟩
              simp only [evalOptNC, Matrix.single, Matrix.of_apply]
              rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
              simp [Line.eval, arithInterpretationWith]
            · rw [ite_eq_right hab]
              simp only [evalOptNC, Matrix.single, Matrix.of_apply]
              rw [ite_eq_right (fun h ↦ hab ⟨h.1.symm, h.2.symm⟩)]
          · rw [dite_eq_right h2, ite_eq_right h2]
            simp [evalOptNC]
  | @gate g p line ih =>
    obtain ⟨g₁, p₁, M₁, hg₁, hin₁, htr₁⟩ := ih
    have hm1 : 1 ≤ m := hm
    have hm3 : 1 ≤ 2 * m ^ 3 := by
      have : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m hm1
      omega
    have hm2_le : m * m ≤ 2 * m ^ 3 := by nlinarith
    have h2m3 : 2 * m * (m * m) = 2 * m ^ 3 := by ring
    rcases line with ⟨op, wires⟩
    cases op with
    | const c =>
      have hw : wires = Fin.elim0 := funext fun i ↦ i.elim0
      subst hw
      let line' : Line (arithSignature K) (m * m) g₁ := ⟨.const c, Fin.elim0⟩
      let p₂ := p₁.gate line'
      let newMat : Matrix (Fin m) (Fin m) (Option (Wire (m * m) (g₁ + 1))) :=
        fun a b ↦ if a = b then some (.gate (Fin.last g₁)) else none
      let M₂ : Wire ((2 * m) * (2 * m)) (g + 1) →
          Matrix (Fin m) (Fin m) (Option (Wire (m * m) (g₁ + 1)))
        | .input k => fun a b ↦ Option.map Wire.castSucc (M₁ (.input k) a b)
        | .gate j => Fin.lastCases newMat
            (fun j' a b ↦ Option.map Wire.castSucc (M₁ (.gate j') a b)) j
      have hM₂_cast (w : Wire ((2 * m) * (2 * m)) g) (a b : Fin m) :
          M₂ w.castSucc a b = Option.map Wire.castSucc (M₁ w a b) := by
        cases w with
        | input k => rfl
        | gate j =>
          exact congrFun (congrFun (Fin.lastCases_castSucc
            (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) (g₁ + 1)))) j) a) b
      have hM₂_last (a b : Fin m) : M₂ (.gate (Fin.last g)) a b = newMat a b :=
        congrFun (congrFun (Fin.lastCases_last
          (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) (g₁ + 1))))) a) b
      refine ⟨g₁ + 1, p₂, M₂, by nlinarith, ?_, ?_⟩
      · rw [card_innerGates_gate_const, card_innerGates_gate_const]
        exact hin₁
      · intro w a b
        induction w using Wire.lastCases with
        | castSucc w =>
          rw [hM₂_cast, Program.trace_gate_castSucc]
          have hlift : evalOptNC p₂ (Option.map Wire.castSucc (M₁ w a b)) =
              evalOptNC p₁ (M₁ w a b) := by
            cases M₁ w a b with
            | none => rfl
            | some u => exact p₁.trace_gate_castSucc line' _ _ u
          rw [hlift, htr₁]
        | last =>
          rw [hM₂_last]
          have heval : (p.gate ⟨.const c, Fin.elim0⟩).trace
              (arithInterpretationWith K (algebraMap K _))
              (blockInterleavingSubst K m hm) (.gate (Fin.last g)) =
              algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m)))) c := by
            change (p.gate ⟨.const c, Fin.elim0⟩).eval _ _ (Fin.last g) = _
            rw [Program.eval_gate_last]
            rfl
          rw [heval]
          by_cases hab : a = b
          · subst hab
            have hconst_p₂ : p₂.trace (arithInterpretationWith K (algebraMap K _))
                (FreeAlgebra.ι K) (.gate (Fin.last g₁)) =
                algebraMap K (FreeAlgebra K (Fin (m * m))) c := by
              change (p₁.gate line').eval _ _ (Fin.last g₁) = _
              rw [Program.eval_gate_last]
              rfl
            simp only [newMat, ite_eq_left rfl, evalOptNC, hconst_p₂,
              Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_eq, Pi.algebraMap_apply]
          · simp only [newMat, ite_eq_right hab, evalOptNC, Matrix.algebraMap_eq_diagonal,
              Matrix.diagonal_apply_ne _ hab]
    | add =>
      obtain ⟨g₂, p₂, liftW, C, hg₂, hin₂, htr₂, heval₂⟩ :=
        optAddMatStep p₁ (M₁ (wires 0)) (M₁ (wires 1)) (m * m) le_rfl
      let M₂ : Wire ((2 * m) * (2 * m)) (g + 1) →
          Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂))
        | .input k => fun a b ↦ Option.map liftW (M₁ (.input k) a b)
        | .gate j => Fin.lastCases C
            (fun j' a b ↦ Option.map liftW (M₁ (.gate j') a b)) j
      have hM₂_cast (w : Wire ((2 * m) * (2 * m)) g) (a b : Fin m) :
          M₂ w.castSucc a b = Option.map liftW (M₁ w a b) := by
        cases w with
        | input k => rfl
        | gate j =>
          exact congrFun (congrFun (Fin.lastCases_castSucc
            (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂))) j) a) b
      have hM₂_last (a b : Fin m) : M₂ (.gate (Fin.last g)) a b = C a b :=
        congrFun (congrFun (Fin.lastCases_last
          (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂)))) a) b
      refine ⟨g₂, p₂, M₂, by nlinarith, by rw [card_innerGates_gate_add]; nlinarith, ?_⟩
      intro w a b
      induction w using Wire.lastCases with
      | castSucc w =>
        rw [hM₂_cast, Program.trace_gate_castSucc]
        have hlift : evalOptNC p₂ (Option.map liftW (M₁ w a b)) = evalOptNC p₁ (M₁ w a b) := by
          cases M₁ w a b with | none => rfl | some u => exact htr₂ u
        rw [hlift, htr₁]
      | last =>
        rw [hM₂_last, heval₂ a b (finProdFinEquiv (a, b)).isLt, htr₁, htr₁]
        have hadd : (p.gate ⟨.add, wires⟩).trace
            (arithInterpretationWith K
              (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
            (blockInterleavingSubst K m hm) (.gate (Fin.last g)) =
            p.trace (arithInterpretationWith K
              (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
              (blockInterleavingSubst K m hm) (wires 0) +
            p.trace (arithInterpretationWith K
              (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
              (blockInterleavingSubst K m hm) (wires 1) := by
          change (p.gate ⟨.add, wires⟩).eval _ _ (Fin.last g) = _
          rw [Program.eval_gate_last]
          rfl
        rw [hadd]
        rfl
    | mul =>
      obtain ⟨g₂, p₂, liftW, C, hg₂, hin₂, htr₂, heval₂⟩ :=
        optMulMatStep p₁ (M₁ (wires 0)) (M₁ (wires 1)) (m * m) le_rfl
      let M₂ : Wire ((2 * m) * (2 * m)) (g + 1) →
          Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂))
        | .input k => fun a b ↦ Option.map liftW (M₁ (.input k) a b)
        | .gate j => Fin.lastCases C
            (fun j' a b ↦ Option.map liftW (M₁ (.gate j') a b)) j
      have hM₂_cast (w : Wire ((2 * m) * (2 * m)) g) (a b : Fin m) :
          M₂ w.castSucc a b = Option.map liftW (M₁ w a b) := by
        cases w with
        | input k => rfl
        | gate j =>
          exact congrFun (congrFun (Fin.lastCases_castSucc
            (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂))) j) a) b
      have hM₂_last (a b : Fin m) : M₂ (.gate (Fin.last g)) a b = C a b :=
        congrFun (congrFun (Fin.lastCases_last
          (motive := fun _ ↦ Matrix (Fin m) (Fin m) (Option (Wire (m * m) g₂)))) a) b
      refine ⟨g₂, p₂, M₂, by nlinarith, by rw [card_innerGates_gate_mul]; nlinarith, ?_⟩
      intro w a b
      induction w using Wire.lastCases with
      | castSucc w =>
        rw [hM₂_cast, Program.trace_gate_castSucc]
        have hlift : evalOptNC p₂ (Option.map liftW (M₁ w a b)) = evalOptNC p₁ (M₁ w a b) := by
          cases M₁ w a b with | none => rfl | some u => exact htr₂ u
        rw [hlift, htr₁]
      | last =>
        rw [hM₂_last, heval₂ a b (finProdFinEquiv (a, b)).isLt]
        have hmul : (p.gate ⟨.mul, wires⟩).trace
            (arithInterpretationWith K
              (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
            (blockInterleavingSubst K m hm) (.gate (Fin.last g)) =
            p.trace (arithInterpretationWith K
              (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
              (blockInterleavingSubst K m hm) (wires 0) *
            p.trace (arithInterpretationWith K
              (algebraMap K (Matrix (Fin m) (Fin m) (FreeAlgebra K (Fin (m * m))))))
              (blockInterleavingSubst K m hm) (wires 1) := by
          change (p.gate ⟨.mul, wires⟩).eval _ _ (Fin.last g) = _
          rw [Program.eval_gate_last]
          rfl
        rw [hmul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [htr₁, htr₁]

/-- Unconditional polynomial-size reduction from noncommutative arithmetic circuits computing the
`2n × 2n` Cayley determinant to noncommutative arithmetic circuits computing the `n × n` Cayley
permanent over any commutative ring `K`. -/
theorem cayleyPerm_circuit_of_cayleyDet_circuit {n : ℕ}
    (c : Circuit (arithSignature K) ((2 * n) * (2 * n)) 1)
    (hc : c.noncommPolynomial 0 = cayleyDet K (2 * n)) :
    ∃ c' : Circuit (arithSignature K) (n * n) 1,
      c'.noncommPolynomial 0 = cayleyPerm K n ∧
      c'.size ≤ 2 * n ^ 3 * c.size + 2 ∧
      c'.innerSize ≤ 2 * n ^ 3 * c.innerSize := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let p₀ : Program (arithSignature K) (0 * 0) 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    let c' : Circuit (arithSignature K) (0 * 0) 1 := ⟨p₀, fun _ ↦ .gate (Fin.last 0)⟩
    refine ⟨c', ?_, by simp [c'], ?_⟩
    · rw [Circuit.noncommPolynomial_eq_eval, Circuit.eval, cayleyPerm_zero]
      simp only [c', p₀, Function.comp_apply]
      rw [Program.trace_gateWire, Program.gateFunction_apply, Program.eval_gate_last]
      simp [Line.eval, arithInterpretationWith]
    · change p₀.innerGates.card ≤ _
      rw [card_innerGates_gate_const]
      simp [Program.innerGates]
  · obtain ⟨g', p', M, hg', hin', htr'⟩ := simulateProgramMatrix (K := K) hn c.program
    have h00 : evalOptNC p' (M (c.outputs 0) ⟨0, hn⟩ ⟨0, hn⟩) = cayleyPerm K n := by
      rw [htr' (c.outputs 0) ⟨0, hn⟩ ⟨0, hn⟩]
      have hlift := c.lift_noncommPolynomial (blockInterleavingSubst K n hn) 0
      change c.eval (arithInterpretationWith K (algebraMap K _))
        (blockInterleavingSubst K n hn) 0 ⟨0, hn⟩ ⟨0, hn⟩ = _
      rw [← hlift, hc, lift_blockInterleavingSubst_cayleyDet]
      simp [Matrix.single]
    cases hout : M (c.outputs 0) ⟨0, hn⟩ ⟨0, hn⟩ with
    | some w =>
      refine ⟨⟨p', fun _ ↦ w⟩, ?_, by change g' ≤ _; omega, hin'⟩
      rw [Circuit.noncommPolynomial_eq_eval]
      simpa [evalOptNC, hout, Circuit.eval] using h00
    | none =>
      let p'' := p'.gate ⟨.const 0, Fin.elim0⟩
      refine ⟨⟨p'', fun _ ↦ .gate (Fin.last g')⟩, ?_, by change g' + 1 ≤ _; omega, ?_⟩
      · have hzero : cayleyPerm K n = 0 := by simpa [evalOptNC, hout] using h00.symm
        rw [Circuit.noncommPolynomial_eq_eval, hzero]
        change (p'.gate ⟨.const (0 : K), Fin.elim0⟩).eval _ _ (Fin.last g') = 0
        rw [Program.eval_gate_last]
        simp [Line.eval, arithInterpretationWith]
      · change p''.innerGates.card ≤ _
        rw [card_innerGates_gate_const]
        exact hin'

end MatrixSimulation

end CslibFrontier.Circuits.Arithmetic.Noncommutative
