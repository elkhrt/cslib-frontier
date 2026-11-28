/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Rank-preserving variable-reduction maps and Kronecker substitution

Given a matrix `M` of multivariate polynomials over a field `F`, its coefficient-matrix span
`coeffSpan M` is the subspace of `Matrix (Fin r) (Fin c) F` spanned by all coefficient matrices
`coeffMatrix M m`. A polynomial substitution `φ : σ → MvPolynomial τ F` never enlarges the
coefficient-matrix span (`coeffSpan_substMatrix_le`), and is *rank-preserving* for `M`
(`IsRankPreserving φ M`) when `coeffSpan (substMatrix φ M)` and `coeffSpan M` have equal
dimension — equivalently, when they are equal subspaces (`isRankPreserving_iff_coeffSpan_eq`).

Rank-preserving variable-reduction maps preserve nonzeroness of every matrix entry, are closed
under composition, and satisfy disjoint-block product closure
(`IsRankPreserving.mul_of_disjoint`). As a first explicit construction over any field `F` of
arbitrary characteristic, the base-`(d + 1)` Kronecker substitution `kroneckerMap d` reduces `k`
variables of individual degree at most `d` to a single variable while preserving the exact
coefficient-matrix span (`isRankPreserving_kroneckerMap`).

## Main definitions

* `Cslib.Circuits.Arithmetic.coeffMatrix`, `Cslib.Circuits.Arithmetic.coeffSpan`,
  `Cslib.Circuits.Arithmetic.substMatrix`, `Cslib.Circuits.Arithmetic.IsRankPreserving`.
* `Cslib.Circuits.Arithmetic.baseChangeSpan`.
* `Cslib.Circuits.Arithmetic.kroneckerWeight`, `Cslib.Circuits.Arithmetic.radixDecode`,
  `Cslib.Circuits.Arithmetic.kroneckerMap`.

## Main results

* `Cslib.Circuits.Arithmetic.isRankPreserving_iff_coeffSpan_eq`,
  `Cslib.Circuits.Arithmetic.IsRankPreserving.aeval_entry_ne_zero_iff`,
  `Cslib.Circuits.Arithmetic.IsRankPreserving.comp`,
  `Cslib.Circuits.Arithmetic.IsRankPreserving.mul_of_disjoint`.
* `Cslib.Circuits.Arithmetic.finrank_baseChangeSpan`,
  `Cslib.Circuits.Arithmetic.coeffSpan_map_algebraMap`.
* `Cslib.Circuits.Arithmetic.isRankPreserving_kroneckerMap`.
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

/-! ### Coefficient-matrix spans and rank-preserving substitutions -/

section RankPreservingDefs

variable {F : Type*} [Field F] {σ τ υ : Type*} {r c w : ℕ}

/-- The coefficient matrix of a polynomial matrix `M` at exponent vector `m`. -/
@[expose] noncomputable def coeffMatrix (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F))
    (m : σ →₀ ℕ) : Matrix (Fin r) (Fin c) F :=
  M.map fun p => p.coeff m

/-- The `F`-linear span of all coefficient matrices of a polynomial matrix `M`. -/
@[expose] noncomputable def coeffSpan (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) :
    Submodule F (Matrix (Fin r) (Fin c) F) :=
  Submodule.span F (Set.range (coeffMatrix M))

/-- Entrywise polynomial substitution along a variable-reduction map `φ`. -/
@[expose] noncomputable def substMatrix (φ : σ → MvPolynomial τ F)
    (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) :
    Matrix (Fin r) (Fin c) (MvPolynomial τ F) :=
  M.map (MvPolynomial.aeval φ)

theorem substMatrix_mul (φ : σ → MvPolynomial τ F)
    (A : Matrix (Fin r) (Fin w) (MvPolynomial σ F))
    (B : Matrix (Fin w) (Fin c) (MvPolynomial σ F)) :
    substMatrix φ (A * B) = substMatrix φ A * substMatrix φ B := by
  refine Matrix.ext fun i j => ?_
  simp [substMatrix, Matrix.mul_apply, map_sum, map_mul]

theorem substMatrix_comp (φ : σ → MvPolynomial τ F) (ψ : τ → MvPolynomial υ F)
    (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) :
    substMatrix ψ (substMatrix φ M) = substMatrix (fun i => aeval ψ (φ i)) M := by
  refine Matrix.ext fun i j => ?_
  simp only [substMatrix, Matrix.map_apply]
  change ((aeval ψ).comp (aeval φ)) (M i j) = aeval (fun i => aeval ψ (φ i)) (M i j)
  rw [comp_aeval]

theorem coeffMatrix_substMatrix_mem_coeffSpan (φ : σ → MvPolynomial τ F)
    (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) (m' : τ →₀ ℕ) :
    coeffMatrix (substMatrix φ M) m' ∈ coeffSpan M := by
  classical
  let S : Finset (σ →₀ ℕ) :=
    Finset.univ.biUnion fun ij : Fin r × Fin c => (M ij.1 ij.2).support
  have hM : ∀ i j, M i j = ∑ m ∈ S, monomial m ((M i j).coeff m) := fun i j => by
    conv_lhs => rw [(M i j).as_sum]
    refine Finset.sum_subset ?_ fun m _ hm => by
      rw [notMem_support_iff.mp hm, monomial_zero]
    intro m hm
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hm⟩
  have heq : coeffMatrix (substMatrix φ M) m' =
      ∑ m ∈ S, ((aeval φ (monomial m (1 : F))).coeff m') • coeffMatrix M m := by
    refine Matrix.ext fun i j => ?_
    simp only [coeffMatrix, substMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    conv_lhs => rw [hM i j]
    rw [map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsmul : monomial m ((M i j).coeff m) = ((M i j).coeff m) • monomial m (1 : F) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun m _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- Polynomial substitution never enlarges the coefficient-matrix span. -/
theorem coeffSpan_substMatrix_le (φ : σ → MvPolynomial τ F)
    (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) :
    coeffSpan (substMatrix φ M) ≤ coeffSpan M := by
  rw [coeffSpan, Submodule.span_le]
  rintro _ ⟨m', rfl⟩
  exact coeffMatrix_substMatrix_mem_coeffSpan φ M m'

/-- Polynomial substitution never increases the dimension of the coefficient-matrix span. -/
theorem finrank_coeffSpan_substMatrix_le (φ : σ → MvPolynomial τ F)
    (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) :
    Module.finrank F (coeffSpan (substMatrix φ M)) ≤ Module.finrank F (coeffSpan M) :=
  Submodule.finrank_mono (coeffSpan_substMatrix_le φ M)

/-- A variable-reduction map `φ` is *rank-preserving* for `M` if `coeffSpan (substMatrix φ M)`
has the same dimension as `coeffSpan M`. -/
@[expose] def IsRankPreserving (φ : σ → MvPolynomial τ F)
    (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) : Prop :=
  Module.finrank F (coeffSpan (substMatrix φ M)) = Module.finrank F (coeffSpan M)

/-- Rank preservation is equivalent to exact equality of coefficient-matrix spans. -/
theorem isRankPreserving_iff_coeffSpan_eq (φ : σ → MvPolynomial τ F)
    (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) :
    IsRankPreserving φ M ↔ coeffSpan (substMatrix φ M) = coeffSpan M :=
  ⟨fun h => Submodule.eq_of_le_of_finrank_eq (coeffSpan_substMatrix_le φ M) h,
    fun h => by rw [IsRankPreserving, h]⟩

/-- A rank-preserving variable-reduction map preserves nonzeroness of every matrix entry. -/
theorem IsRankPreserving.aeval_entry_ne_zero_iff {φ : σ → MvPolynomial τ F}
    {M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)} (h : IsRankPreserving φ M)
    (i : Fin r) (j : Fin c) :
    aeval φ (M i j) ≠ 0 ↔ M i j ≠ 0 := by
  constructor
  · intro hne h0
    exact hne (by rw [h0, map_zero])
  · intro hne h0
    obtain ⟨m, hm⟩ := ne_zero_iff.mp hne
    have hmem : coeffMatrix M m ∈ coeffSpan (substMatrix φ M) := by
      rw [(isRankPreserving_iff_coeffSpan_eq φ M).mp h]
      exact Submodule.subset_span ⟨m, rfl⟩
    have hzero : ∀ C ∈ coeffSpan (substMatrix φ M), C i j = 0 := by
      intro C hC
      induction hC using Submodule.span_induction with
      | mem _ hC =>
        obtain ⟨m', rfl⟩ := hC
        simp [coeffMatrix, substMatrix, h0]
      | zero => rfl
      | add _ _ _ _ hx hy => simp [hx, hy]
      | smul _ _ _ hx => simp [hx]
    have hval := hzero (coeffMatrix M m) hmem
    simp only [coeffMatrix, Matrix.map_apply] at hval
    exact hm hval

/-- Composition of rank-preserving variable-reduction maps is rank-preserving. -/
theorem IsRankPreserving.comp {φ : σ → MvPolynomial τ F} {ψ : τ → MvPolynomial υ F}
    {M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)} (hφ : IsRankPreserving φ M)
    (hψ : IsRankPreserving ψ (substMatrix φ M)) :
    IsRankPreserving (fun i => aeval ψ (φ i)) M := by
  rw [IsRankPreserving, ← substMatrix_comp]
  exact hψ.trans hφ

/-- Coefficient of `u + v` in a product of polynomials supported on disjoint variable sets. -/
theorem coeff_mul_add_of_disjoint {S₁ S₂ : Set σ} (hdisj : Disjoint S₁ S₂)
    {p q : MvPolynomial σ F} (hp : p ∈ supported F S₁) (hq : q ∈ supported F S₂)
    {u v : σ →₀ ℕ} (hu : ∀ i ∉ S₁, u i = 0) (hv : ∀ i ∉ S₂, v i = 0) :
    (p * q).coeff (u + v) = p.coeff u * q.coeff v := by
  classical
  have hp0 : ∀ a : σ →₀ ℕ, (∃ i ∉ S₁, a i ≠ 0) → p.coeff a = 0 := by
    rintro a ⟨i, hi, hai⟩
    by_contra hne
    exact hi (mem_supported.mp hp (mem_coe.mpr ((mem_vars_iff_mem_support i).mpr
      ⟨a, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hai⟩)))
  have hq0 : ∀ b : σ →₀ ℕ, (∃ i ∉ S₂, b i ≠ 0) → q.coeff b = 0 := by
    rintro b ⟨i, hi, hbi⟩
    by_contra hne
    exact hi (mem_supported.mp hq (mem_coe.mpr ((mem_vars_iff_mem_support i).mpr
      ⟨b, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hbi⟩)))
  rw [coeff_mul]
  refine Finset.sum_eq_single_of_mem (u, v) (Finset.mem_antidiagonal.mpr rfl) ?_
  rintro ⟨a, b⟩ hab hne
  have hab' : a + b = u + v := Finset.mem_antidiagonal.mp hab
  by_cases ha : ∀ i ∉ S₁, a i = 0
  · by_cases hb : ∀ i ∉ S₂, b i = 0
    · exfalso
      apply hne
      have ha_eq : a = u := Finsupp.ext fun i => by
        by_cases hi : i ∈ S₁
        · have hi2 : i ∉ S₂ := Set.disjoint_left.mp hdisj hi
          have := congrArg (fun m : σ →₀ ℕ => m i) hab'
          simp only [Finsupp.add_apply, hb i hi2, hv i hi2, add_zero] at this
          exact this
        · rw [ha i hi, hu i hi]
      have hb_eq : b = v := Finsupp.ext fun i => by
        by_cases hi : i ∈ S₂
        · have hi1 : i ∉ S₁ := Set.disjoint_right.mp hdisj hi
          have := congrArg (fun m : σ →₀ ℕ => m i) hab'
          simp only [Finsupp.add_apply, ha i hi1, hu i hi1, zero_add] at this
          exact this
        · rw [hb i hi, hv i hi]
      exact Prod.ext ha_eq hb_eq
    · push Not at hb
      rw [hq0 b hb, mul_zero]
  · push Not at ha
    rw [hp0 a ha, zero_mul]

/-- The matrix product of two subspaces of matrices. -/
@[expose] noncomputable def mulSpan (U : Submodule F (Matrix (Fin r) (Fin w) F))
    (V : Submodule F (Matrix (Fin w) (Fin c) F)) : Submodule F (Matrix (Fin r) (Fin c) F) :=
  Submodule.span F { M | ∃ C ∈ U, ∃ D ∈ V, M = C * D }

/-- The coefficient-matrix span of a product of polynomial matrices on disjoint variable sets
equals `mulSpan` of their individual coefficient-matrix spans. -/
theorem coeffSpan_mul_of_disjoint {S₁ S₂ : Set σ} (hdisj : Disjoint S₁ S₂)
    {A : Matrix (Fin r) (Fin w) (MvPolynomial σ F)}
    {B : Matrix (Fin w) (Fin c) (MvPolynomial σ F)}
    (hA : ∀ i k, A i k ∈ supported F S₁) (hB : ∀ k j, B k j ∈ supported F S₂) :
    coeffSpan (A * B) = mulSpan (coeffSpan A) (coeffSpan B) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [coeffSpan, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hcoeff : coeffMatrix (A * B) m =
        ∑ ab ∈ Finset.antidiagonal m, coeffMatrix A ab.1 * coeffMatrix B ab.2 := by
      refine Matrix.ext fun i j => ?_
      simp only [coeffMatrix, Matrix.map_apply, Matrix.mul_apply, Matrix.sum_apply, coeff_sum,
        coeff_mul]
      rw [Finset.sum_comm]
    rw [hcoeff]
    exact Submodule.sum_mem _ fun ab _ =>
      Submodule.subset_span ⟨coeffMatrix A ab.1, Submodule.subset_span ⟨ab.1, rfl⟩,
        coeffMatrix B ab.2, Submodule.subset_span ⟨ab.2, rfl⟩, rfl⟩
  · rw [mulSpan, Submodule.span_le]
    rintro _ ⟨C, hC, D, hD, rfl⟩
    induction hC using Submodule.span_induction with
    | mem _ hC =>
      obtain ⟨u, rfl⟩ := hC
      induction hD using Submodule.span_induction with
      | mem _ hD =>
        obtain ⟨v, rfl⟩ := hD
        by_cases hu : ∀ i ∉ S₁, u i = 0
        · by_cases hv : ∀ i ∉ S₂, v i = 0
          · have hmul : coeffMatrix A u * coeffMatrix B v = coeffMatrix (A * B) (u + v) := by
              refine Matrix.ext fun i j => ?_
              simp only [coeffMatrix, Matrix.map_apply, Matrix.mul_apply, coeff_sum]
              exact Finset.sum_congr rfl fun k _ =>
                (coeff_mul_add_of_disjoint hdisj (hA i k) (hB k j) hu hv).symm
            rw [hmul]
            exact Submodule.subset_span ⟨u + v, rfl⟩
          · push Not at hv
            obtain ⟨i, hi, hvi⟩ := hv
            have hB0 : coeffMatrix B v = 0 := Matrix.ext fun k j => by
              simp only [coeffMatrix, Matrix.map_apply, Matrix.zero_apply]
              by_contra hne
              exact hi (mem_supported.mp (hB k j) (mem_coe.mpr ((mem_vars_iff_mem_support i).mpr
                ⟨v, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hvi⟩)))
            rw [hB0, Matrix.mul_zero]
            exact Submodule.zero_mem _
        · push Not at hu
          obtain ⟨i, hi, hui⟩ := hu
          have hA0 : coeffMatrix A u = 0 := Matrix.ext fun r' k => by
            simp only [coeffMatrix, Matrix.map_apply, Matrix.zero_apply]
            by_contra hne
            exact hi (mem_supported.mp (hA r' k) (mem_coe.mpr ((mem_vars_iff_mem_support i).mpr
              ⟨u, mem_support_iff.mpr hne, Finsupp.mem_support_iff.mpr hui⟩)))
          rw [hA0, Matrix.zero_mul]
          exact Submodule.zero_mem _
      | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
      | smul _ _ _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx
    | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
    | smul _ _ _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx

/-- **Disjoint-block product closure of rank preservation**: if `A` and `B` live on disjoint
variable sets `S₁, S₂` and `φ` maps `S₁, S₂` into polynomials on disjoint variable sets `T₁, T₂`
while preserving the rank of `A` and `B`, then `φ` preserves the rank of `A * B`. -/
theorem IsRankPreserving.mul_of_disjoint {S₁ S₂ : Set σ} {T₁ T₂ : Set τ}
    (hS : Disjoint S₁ S₂) (hT : Disjoint T₁ T₂)
    {φ : σ → MvPolynomial τ F}
    (hφ₁ : ∀ i ∈ S₁, φ i ∈ supported F T₁) (hφ₂ : ∀ i ∈ S₂, φ i ∈ supported F T₂)
    {A : Matrix (Fin r) (Fin w) (MvPolynomial σ F)}
    {B : Matrix (Fin w) (Fin c) (MvPolynomial σ F)}
    (hA : ∀ i k, A i k ∈ supported F S₁) (hB : ∀ k j, B k j ∈ supported F S₂)
    (hrA : IsRankPreserving φ A) (hrB : IsRankPreserving φ B) :
    IsRankPreserving φ (A * B) := by
  have hA' : ∀ i k, substMatrix φ A i k ∈ supported F T₁ := fun i k =>
    aeval_mem_of_mem_supported (hA i k) (supported F T₁) hφ₁
  have hB' : ∀ k j, substMatrix φ B k j ∈ supported F T₂ := fun k j =>
    aeval_mem_of_mem_supported (hB k j) (supported F T₂) hφ₂
  rw [isRankPreserving_iff_coeffSpan_eq, substMatrix_mul,
    coeffSpan_mul_of_disjoint hT hA' hB', coeffSpan_mul_of_disjoint hS hA hB,
    (isRankPreserving_iff_coeffSpan_eq φ A).mp hrA,
    (isRankPreserving_iff_coeffSpan_eq φ B).mp hrB]

/-- Scalar extension of a subspace of `F`-matrices to a field extension `K`. -/
@[expose] noncomputable def baseChangeSpan (K : Type*) [Field K] [Algebra F K]
    (U : Submodule F (Matrix (Fin r) (Fin c) F)) : Submodule K (Matrix (Fin r) (Fin c) K) :=
  Submodule.span K ((fun C : Matrix (Fin r) (Fin c) F => C.map (algebraMap F K)) '' (U : Set _))

/-- Extending scalars to a field extension `K` preserves the dimension of a matrix subspace. -/
theorem finrank_baseChangeSpan (K : Type*) [Field K] [Algebra F K]
    (U : Submodule F (Matrix (Fin r) (Fin c) F)) :
    Module.finrank K (baseChangeSpan K U) = Module.finrank F U := by
  classical
  let k := Module.finrank F U
  let b := Module.finBasis F U
  let B : Matrix (Fin r × Fin c) (Fin k) F :=
    Matrix.of fun ij t => (b t : Matrix (Fin r) (Fin c) F) ij.1 ij.2
  let flatF : Matrix (Fin r) (Fin c) F ≃ₗ[F] (Fin r × Fin c → F) :=
    { toFun := fun C ij => C ij.1 ij.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => Matrix.of fun i j => v (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let flatK : Matrix (Fin r) (Fin c) K ≃ₗ[K] (Fin r × Fin c → K) :=
    { toFun := fun C ij => C ij.1 ij.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun v => Matrix.of fun i j => v (i, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUF : Submodule.span F (Set.range B.col) = U.map flatF.toLinearMap := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨(b t : Matrix (Fin r) (Fin c) F), (b t).2, rfl⟩
    · rintro _ ⟨C, hC, rfl⟩
      have hrepr : C = ∑ t : Fin k, (b.repr ⟨C, hC⟩ t) • (b t : Matrix (Fin r) (Fin c) F) := by
        have h := congrArg Subtype.val (b.sum_repr ⟨C, hC⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
      rw [hrepr, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hUK : Submodule.span K (Set.range (B.map (algebraMap F K)).col) =
      (baseChangeSpan K U).map flatK.toLinearMap := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨(b t : Matrix (Fin r) (Fin c) F).map (algebraMap F K),
        Submodule.subset_span ⟨(b t : Matrix (Fin r) (Fin c) F), (b t).2, rfl⟩, rfl⟩
    · rw [baseChangeSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
      have hrepr : C = ∑ t : Fin k, (b.repr ⟨C, hC⟩ t) • (b t : Matrix (Fin r) (Fin c) F) := by
        have h := congrArg Subtype.val (b.sum_repr ⟨C, hC⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
      have hmap : C.map (algebraMap F K) =
          ∑ t : Fin k, (algebraMap F K (b.repr ⟨C, hC⟩ t)) •
            (b t : Matrix (Fin r) (Fin c) F).map (algebraMap F K) := by
        refine Matrix.ext fun i j => ?_
        have hij := congrFun (congrFun hrepr i) j
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
        rw [hij, map_sum]
        refine Finset.sum_congr rfl fun t _ => map_mul _ _ _
      dsimp only
      rw [hmap, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hrankF : B.rank = Module.finrank F U := by
    rw [Matrix.rank_eq_finrank_span_cols, hUF, LinearEquiv.finrank_map_eq]
  have hrankK : (B.map (algebraMap F K)).rank = Module.finrank K (baseChangeSpan K U) := by
    rw [Matrix.rank_eq_finrank_span_cols, hUK, LinearEquiv.finrank_map_eq]
  rw [← hrankK, Matrix.rank_map_of_field, hrankF]

/-- Extending the base field of a polynomial matrix extends its coefficient span by base change. -/
theorem coeffSpan_map_algebraMap (K : Type*) [Field K] [Algebra F K]
    (M : Matrix (Fin r) (Fin c) (MvPolynomial σ F)) :
    coeffSpan (M.map (MvPolynomial.map (algebraMap F K))) = baseChangeSpan K (coeffSpan M) := by
  refine le_antisymm ?_ ?_
  · rw [coeffSpan, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have hEq : coeffMatrix (M.map (MvPolynomial.map (algebraMap F K))) m =
        (coeffMatrix M m).map (algebraMap F K) := by
      refine Matrix.ext fun i j => ?_
      simp [coeffMatrix, MvPolynomial.coeff_map]
    rw [hEq]
    exact Submodule.subset_span ⟨coeffMatrix M m, Submodule.subset_span ⟨m, rfl⟩, rfl⟩
  · rw [baseChangeSpan, Submodule.span_le]
    rintro _ ⟨C, hC, rfl⟩
    refine Submodule.span_induction
      (p := fun X _ => X.map (algebraMap F K) ∈
        coeffSpan (M.map (MvPolynomial.map (algebraMap F K))))
      ?_ ?_ ?_ ?_ hC
    · rintro _ ⟨m, rfl⟩
      have hEq : (coeffMatrix M m).map (algebraMap F K) =
          coeffMatrix (M.map (MvPolynomial.map (algebraMap F K))) m := by
        refine Matrix.ext fun i j => ?_
        simp [coeffMatrix, MvPolynomial.coeff_map]
      rw [hEq]
      exact Submodule.subset_span ⟨m, rfl⟩
    · have : (0 : Matrix (Fin r) (Fin c) F).map (algebraMap F K) = 0 :=
        Matrix.ext fun i j => by simp
      rw [this]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have : (x + y).map (algebraMap F K) = x.map (algebraMap F K) + y.map (algebraMap F K) :=
        Matrix.ext fun i j => by simp
      rw [this]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have : (a • x).map (algebraMap F K) = (algebraMap F K a) • x.map (algebraMap F K) :=
        Matrix.ext fun i j => by simp
      rw [this]
      exact Submodule.smul_mem _ _ hx

end RankPreservingDefs

/-! ### Radix encoding and Kronecker variable reduction -/

section Kronecker

variable {F : Type*} [Field F] {r c k : ℕ}

/-- The base-`(d + 1)` radix weight of an exponent vector `m : Fin k →₀ ℕ`. -/
@[expose] def kroneckerWeight (d : ℕ) {k : ℕ} (m : Fin k →₀ ℕ) : ℕ :=
  ∑ i : Fin k, m i * (d + 1) ^ (i : ℕ)

/-- Base-`(d + 1)` radix decoding of a natural number into `Fin k →₀ ℕ`. -/
noncomputable def radixDecode (d k e : ℕ) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin k => (e / (d + 1) ^ (i : ℕ)) % (d + 1)

theorem radixDecode_apply (d k e : ℕ) (i : Fin k) :
    radixDecode d k e i = (e / (d + 1) ^ (i : ℕ)) % (d + 1) := by
  simp [radixDecode]

theorem radixDecode_le (d k e : ℕ) (i : Fin k) : radixDecode d k e i ≤ d := by
  rw [radixDecode_apply]
  exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos d))

theorem kroneckerWeight_lt (d : ℕ) {k : ℕ} {m : Fin k →₀ ℕ} (hm : ∀ i, m i ≤ d) :
    kroneckerWeight d m < (d + 1) ^ k := by
  induction k with
  | zero => simp [kroneckerWeight]
  | succ k ih =>
    rw [kroneckerWeight, Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    let m' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i.castSucc
    have hm' : ∀ i, m' i ≤ d := fun i => by simpa [m'] using hm i.castSucc
    have hlt : ∑ i : Fin k, m i.castSucc * (d + 1) ^ (i : ℕ) < (d + 1) ^ k := by
      simpa [kroneckerWeight, m'] using ih hm'
    have hlast : m (Fin.last k) * (d + 1) ^ k ≤ d * (d + 1) ^ k :=
      Nat.mul_le_mul_right _ (hm (Fin.last k))
    have hmul : (d + 1) ^ k + d * (d + 1) ^ k = (d + 1) ^ k * (d + 1) := by ring
    omega

theorem kroneckerWeight_radixDecode (d : ℕ) :
    ∀ {k e : ℕ}, e < (d + 1) ^ k → kroneckerWeight d (radixDecode d k e) = e
  | 0, e, he => by
    simp only [pow_zero, Nat.lt_one_iff] at he
    simp [kroneckerWeight, he]
  | k + 1, e, he => by
    rw [kroneckerWeight, Fin.sum_univ_succ]
    simp only [radixDecode_apply, Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ,
      pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv : e / (d + 1) < (d + 1) ^ k := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos d), mul_comm, ← pow_succ']
      exact he
    have hsum : ∑ i : Fin k, (e / (d + 1) / (d + 1) ^ (i : ℕ) % (d + 1)) *
          ((d + 1) * (d + 1) ^ (i : ℕ)) =
        (d + 1) * kroneckerWeight d (radixDecode d k (e / (d + 1))) := by
      rw [kroneckerWeight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [radixDecode_apply]
      ring
    rw [hsum, kroneckerWeight_radixDecode d hdiv, Nat.mod_add_div]

theorem radixDecode_kroneckerWeight (d : ℕ) :
    ∀ {k : ℕ} {m : Fin k →₀ ℕ}, (∀ i, m i ≤ d) → radixDecode d k (kroneckerWeight d m) = m
  | 0, m, _ => Finsupp.ext fun i => i.elim0
  | k + 1, m, hm => by
    let m' : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m i.succ
    have hm' : ∀ i, m' i ≤ d := fun i => by simpa [m'] using hm i.succ
    have hwt : kroneckerWeight d m = m 0 + (d + 1) * kroneckerWeight d m' := by
      rw [kroneckerWeight, Fin.sum_univ_succ, kroneckerWeight, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmi : m' i = m i.succ := by simp [m']
      rw [hmi]
      ring
    have hm0 : m 0 < d + 1 := Nat.lt_succ_of_le (hm 0)
    ext i
    refine Fin.cases ?_ ?_ i
    · rw [radixDecode_apply, Fin.val_zero, pow_zero, Nat.div_one, hwt,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm0]
    · intro j
      rw [radixDecode_apply, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hwt,
        Nat.add_mul_div_left _ _ (Nat.succ_pos d), Nat.div_eq_of_lt hm0, zero_add]
      have hih := congrArg (fun f : Fin k →₀ ℕ => f j) (radixDecode_kroneckerWeight d hm')
      simpa [radixDecode_apply, m'] using hih

theorem kroneckerWeight_injOn (d : ℕ) {m₁ m₂ : Fin k →₀ ℕ} (h₁ : ∀ i, m₁ i ≤ d)
    (h₂ : ∀ i, m₂ i ≤ d) (heq : kroneckerWeight d m₁ = kroneckerWeight d m₂) : m₁ = m₂ := by
  rw [← radixDecode_kroneckerWeight d h₁, heq, radixDecode_kroneckerWeight d h₂]

/-- The base-`(d + 1)` Kronecker substitution reducing `k` variables to `1` variable. -/
@[expose] noncomputable def kroneckerMap (d : ℕ) (i : Fin k) : MvPolynomial (Fin 1) F :=
  X 0 ^ ((d + 1) ^ (i : ℕ))

theorem aeval_kroneckerMap_monomial (d : ℕ) (m : Fin k →₀ ℕ) (a : F) :
    aeval (kroneckerMap (F := F) d) (monomial m a) =
      monomial (Finsupp.single 0 (kroneckerWeight d m)) a := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [kroneckerMap, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ i : Fin k, (d + 1) ^ (i : ℕ) * m i = kroneckerWeight d m := by
    rw [kroneckerWeight]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum, C_mul_X_pow_eq_monomial]

/-- **Kronecker rank preservation**: over any field `F`, the base-`(d + 1)` Kronecker map is
rank-preserving for every polynomial matrix of individual degree at most `d`. -/
theorem isRankPreserving_kroneckerMap (d : ℕ)
    {M : Matrix (Fin r) (Fin c) (MvPolynomial (Fin k) F)}
    (hM : ∀ i a b, (M a b).degreeOf i ≤ d) :
    IsRankPreserving (kroneckerMap d) M := by
  classical
  rw [isRankPreserving_iff_coeffSpan_eq]
  refine le_antisymm (coeffSpan_substMatrix_le _ _) ?_
  rw [coeffSpan, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  by_cases hm : ∀ i, m i ≤ d
  · have hEq : coeffMatrix (substMatrix (kroneckerMap d) M)
        (Finsupp.single 0 (kroneckerWeight d m)) = coeffMatrix M m := by
      refine Matrix.ext fun a b => ?_
      simp only [coeffMatrix, substMatrix, Matrix.map_apply]
      conv_lhs => rw [(M a b).as_sum]
      rw [map_sum, coeff_sum]
      simp_rw [aeval_kroneckerMap_monomial, coeff_monomial]
      by_cases hmem : m ∈ (M a b).support
      · rw [Finset.sum_eq_single_of_mem m hmem]
        · simp
        · intro m' hm' hne
          have hwtne : Finsupp.single (0 : Fin 1) (kroneckerWeight d m') ≠
              Finsupp.single 0 (kroneckerWeight d m) := fun h => hne <|
            kroneckerWeight_injOn d
              (fun i => (monomial_le_degreeOf i hm').trans (hM i a b)) hm
              (by simpa using congrArg (fun f : Fin 1 →₀ ℕ => f 0) h)
          simp [hwtne]
      · rw [notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun m' hm' => ?_
        have hne : m' ≠ m := fun h => hmem (h ▸ hm')
        have hwtne : Finsupp.single (0 : Fin 1) (kroneckerWeight d m') ≠
            Finsupp.single 0 (kroneckerWeight d m) := fun h => hne <|
          kroneckerWeight_injOn d
            (fun i => (monomial_le_degreeOf i hm').trans (hM i a b)) hm
            (by simpa using congrArg (fun f : Fin 1 →₀ ℕ => f 0) h)
        simp [hwtne]
    rw [← hEq]
    exact Submodule.subset_span ⟨Finsupp.single 0 (kroneckerWeight d m), rfl⟩
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    have hzero : coeffMatrix M m = 0 := Matrix.ext fun a b => by
      simp only [coeffMatrix, Matrix.map_apply, Matrix.zero_apply]
      by_contra hne
      exact not_le_of_gt hi ((monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans (hM i a b))
    rw [hzero]
    exact Submodule.zero_mem _

end Kronecker

end Cslib.Circuits.Arithmetic
