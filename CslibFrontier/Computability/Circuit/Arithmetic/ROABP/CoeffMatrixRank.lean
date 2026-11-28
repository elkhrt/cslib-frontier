/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variable-Split Coefficient Matrices and Split Rank

Given a subset `U ⊆ Fin n` of variables and a multivariate polynomial `p ∈ F[x_0, …, x_{n-1}]`
over a field `F`, the variable-split coefficient matrix `coeffMatrix U p` has rows indexed by
monomials supported on `U`, columns indexed by monomials supported on `Uᶜ`, and entry
`(m_U, m_V)` equal to the coefficient of `m_U · m_V` in `p`.

Each row is naturally represented as a polynomial `coeffRow U p m_U` supported on `Uᶜ`. The row
space `coeffRowSpace U p` is always finite-dimensional (`coeffRowSpace_finite`), and its dimension
`coeffMatrixRank U p` agrees with the matrix rank of the finite truncation `coeffMatrixTrunc U p`
(`coeffMatrixRank_eq_rank_trunc`).

The central result `coeffMatrixRank_le_iff_splitRankLE` establishes the exact equivalence between
having coefficient matrix rank at most `w` and admitting a decomposition as a sum of `w` products
across the variable split (`MvPolynomial.SplitRankLE`). From this follow complement symmetry
(`coeffMatrixRank_compl`) and monotonicity under diagonal variable rescaling
(`coeffMatrixRank_scaleVars_le`).

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.ROABP.MonomOn`: monomials supported on a subset
  of variables.
* `CslibFrontier.Computability.Circuit.Arithmetic.ROABP.coeffMatrix`: the variable-split
  coefficient matrix.
* `CslibFrontier.Computability.Circuit.Arithmetic.ROABP.coeffRow`, `coeffRowSpace`,
  `coeffMatrixRank`: polynomial row representation, row space, and rank.
* `CslibFrontier.Computability.Circuit.Arithmetic.ROABP.coeffMatrixTrunc`: finite truncation to
  monomials occurring in the polynomial's support.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.ROABP.coeffMatrixRank_eq_rank_trunc`:
  the row-space dimension equals the matrix rank of the finite truncation.
* `CslibFrontier.Computability.Circuit.Arithmetic.ROABP.coeffMatrixRank_le_iff_splitRankLE`:
  equivalence between coefficient matrix rank at most `w` and `MvPolynomial.SplitRankLE`.
* `CslibFrontier.Computability.Circuit.Arithmetic.ROABP.coeffMatrixRank_compl`:
  symmetry of coefficient matrix rank under taking the complement variable subset.
* `CslibFrontier.Computability.Circuit.Arithmetic.ROABP.coeffMatrixRank_scaleVars_le`:
  diagonal variable scaling does not increase coefficient matrix rank.
-/

public section

open scoped Polynomial BigOperators Matrix

namespace CslibFrontier.Computability.Circuit.Arithmetic.ROABP

open Finset MvPolynomial

section CoeffMatrix

variable {F : Type*} [Field F] {n : ℕ}

private theorem mvCoeff_add (m : Fin n →₀ ℕ) (p q : MvPolynomial (Fin n) F) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- Monomials supported on a subset `U ⊆ Fin n`. -/
abbrev MonomOn (U : Finset (Fin n)) : Type :=
  { m : Fin n →₀ ℕ // ∀ i ∈ m.support, i ∈ U }

/-- The variable-split coefficient matrix across `U` and `Uᶜ`: entry `(m_U, m_V)` is the
coefficient of `m_U · m_V` in `p`. -/
@[expose]
noncomputable def coeffMatrix (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    Matrix (MonomOn U) (MonomOn Uᶜ) F :=
  Matrix.of fun mU mV => p.coeff (mU.1 + mV.1)

/-- The `mU`-th row of `coeffMatrix U p`, represented as a polynomial in the complement variables
`Uᶜ`. -/
@[expose]
noncomputable def coeffRow (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F)
    (mU : Fin n →₀ ℕ) : MvPolynomial (Fin n) F :=
  ∑ m ∈ p.support with m.filter (· ∈ U) = mU, monomial (m.filter (· ∉ U)) (p.coeff m)

/-- The `mU`-th row polynomial is supported on `Uᶜ`. -/
theorem coeffRow_mem_supported (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F)
    (mU : Fin n →₀ ℕ) :
    coeffRow U p mU ∈ MvPolynomial.supported F (Uᶜ : Set (Fin n)) := by
  classical
  refine Subalgebra.sum_mem _ fun m _ => ?_
  rw [MvPolynomial.monomial_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  rw [Finsupp.prod]
  refine Subalgebra.prod_mem _ fun i hi => ?_
  have hi_not : i ∉ U := by
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
    by_cases h : i ∈ U
    · simp [h] at hi
    · exact h
  exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (by simpa using hi_not)) _

/-- Exact coefficient formula for `coeffRow U p mU`. -/
theorem coeff_coeffRow (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F)
    (mU mV : Fin n →₀ ℕ) :
    (coeffRow U p mU).coeff mV =
      if (∀ i ∈ mU.support, i ∈ U) ∧ (∀ i ∈ mV.support, i ∉ U) then
        p.coeff (mU + mV)
      else 0 := by
  classical
  simp only [coeffRow, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have hsplit : ∀ m : Fin n →₀ ℕ, m.filter (· ∈ U) + m.filter (· ∉ U) = m := fun m => by
    ext i
    rw [Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases hi : i ∈ U <;> simp [hi]
  by_cases hcond : (∀ i ∈ mU.support, i ∈ U) ∧ (∀ i ∈ mV.support, i ∉ U)
  · rw [ite_eq_left hcond]
    have hfiltU : (mU + mV).filter (· ∈ U) = mU := by
      ext i
      rw [Finsupp.filter_apply, Finsupp.add_apply]
      by_cases hi : i ∈ U
      · rw [ite_eq_left hi]
        have h0 : mV i = 0 := by
          by_contra h
          exact hcond.2 i (Finsupp.mem_support_iff.mpr h) hi
        rw [h0, add_zero]
      · rw [ite_eq_right hi]
        symm
        by_contra h
        exact hi (hcond.1 i (Finsupp.mem_support_iff.mpr h))
    have hfiltV : (mU + mV).filter (· ∉ U) = mV := by
      ext i
      rw [Finsupp.filter_apply, Finsupp.add_apply]
      by_cases hi : i ∈ U
      · rw [ite_eq_right (by simp [hi])]
        symm
        by_contra h
        exact hcond.2 i (Finsupp.mem_support_iff.mpr h) hi
      · rw [ite_eq_left hi]
        have h0 : mU i = 0 := by
          by_contra h
          exact hi (hcond.1 i (Finsupp.mem_support_iff.mpr h))
        rw [h0, zero_add]
    by_cases hmem : mU + mV ∈ p.support
    · rw [Finset.sum_eq_single (mU + mV)]
      · rw [ite_eq_left hfiltV]
      · intro m hm hne
        rw [ite_eq_right]
        intro hfeq
        apply hne
        have h1 := (Finset.mem_filter.mp hm).2
        rw [← hsplit m, h1, hfeq]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hmem, hfiltU⟩) hnot
    · rw [MvPolynomial.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [ite_eq_right]
      intro hfeq
      have hmeq : m = mU + mV := by
        rw [← hsplit m, (Finset.mem_filter.mp hm).2, hfeq]
      exact hmem (hmeq ▸ (Finset.mem_filter.mp hm).1)
  · rw [ite_eq_right hcond]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [ite_eq_right]
    intro hfeq
    apply hcond
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [← (Finset.mem_filter.mp hm).2, Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
      split_ifs at hi with h
      · exact h
      · exact absurd rfl hi
    · intro i hi
      rw [← hfeq, Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
      by_cases h : i ∈ U
      · simp [h] at hi
      · exact h

/-- Decomposition of `p` into its `coeffRow` polynomials over `U`. -/
theorem eq_sum_coeffRow (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    p = ∑ mU ∈ p.support.image (fun m => m.filter (· ∈ U)),
      monomial mU (1 : F) * coeffRow U p mU := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ mU : Fin n →₀ ℕ,
      (monomial mU (1 : F) * coeffRow U p mU).coeff m =
        if m.filter (· ∈ U) = mU then p.coeff m else 0 := fun mU => by
    rw [MvPolynomial.coeff_monomial_mul']
    by_cases hle : mU ≤ m
    · rw [ite_eq_left hle, one_mul, coeff_coeffRow]
      by_cases hU : (∀ i ∈ mU.support, i ∈ U) ∧ (∀ i ∈ (m - mU).support, i ∉ U)
      · have hfilt : m.filter (· ∈ U) = mU := by
          ext i
          rw [Finsupp.filter_apply]
          by_cases hi : i ∈ U
          · rw [ite_eq_left hi]
            have h0 : (m - mU) i = 0 := by
              by_contra h
              exact hU.2 i (Finsupp.mem_support_iff.mpr h) hi
            rw [Finsupp.tsub_apply] at h0
            have hlei : mU i ≤ m i := hle i
            omega
          · rw [ite_eq_right hi]
            symm
            by_contra h
            exact hi (hU.1 i (Finsupp.mem_support_iff.mpr h))
        rw [ite_eq_left hU, ite_eq_left hfilt, add_tsub_cancel_of_le hle]
      · rw [ite_eq_right hU, ite_eq_right]
        rintro rfl
        apply hU
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
          split_ifs at hi with h
          · exact h
          · exact absurd rfl hi
        · rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.filter_apply] at hi
          by_cases h : i ∈ U
          · simp [h] at hi
          · exact h
    · rw [ite_eq_right hle, ite_eq_right]
      rintro rfl
      apply hle
      intro i
      rw [Finsupp.filter_apply]
      split_ifs <;> omega
  simp_rw [hterm]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single (m.filter (· ∈ U))]
    · rw [ite_eq_left rfl]
    · intro mU _ hne; rw [ite_eq_right hne.symm]
    · intro hnot; exact absurd (Finset.mem_image_of_mem _ hm) hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    symm
    refine Finset.sum_eq_zero fun mU _ => ?_
    split_ifs <;> rfl

/-- `coeffRow U p mU` vanishes outside the finite set `p.support.image (·.filter (· ∈ U))`. -/
theorem coeffRow_eq_zero_of_notMem_image (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F)
    {mU : Fin n →₀ ℕ} (hmU : mU ∉ p.support.image (fun m => m.filter (· ∈ U))) :
    coeffRow U p mU = 0 := by
  classical
  refine Finset.sum_eq_zero fun m hm => ?_
  exfalso
  exact hmU (Finset.mem_image.mpr ⟨m, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩)

/-- `coeffRow U (p + q) mU = coeffRow U p mU + coeffRow U q mU`. -/
theorem coeffRow_add (U : Finset (Fin n)) (p q : MvPolynomial (Fin n) F) (mU : Fin n →₀ ℕ) :
    coeffRow U (p + q) mU = coeffRow U p mU + coeffRow U q mU := by
  ext mV
  rw [mvCoeff_add, coeff_coeffRow, coeff_coeffRow, coeff_coeffRow, mvCoeff_add]
  split_ifs <;> simp

/-- `coeffRow U (c • p) mU = c • coeffRow U p mU`. -/
theorem coeffRow_smul (U : Finset (Fin n)) (c : F) (p : MvPolynomial (Fin n) F) (mU : Fin n →₀ ℕ) :
    coeffRow U (c • p) mU = c • coeffRow U p mU := by
  ext mV
  rw [MvPolynomial.coeff_smul, coeff_coeffRow, coeff_coeffRow, MvPolynomial.coeff_smul]
  split_ifs <;> simp

/-- `coeffRow U (f * g) mU = (f.coeff mU) • g` when `f` is supported on `U` and `g` on `Uᶜ`. -/
theorem coeffRow_mul_of_supported (U : Finset (Fin n)) {f g : MvPolynomial (Fin n) F}
    (hf : f ∈ MvPolynomial.supported F (U : Set (Fin n)))
    (hg : g ∈ MvPolynomial.supported F (Uᶜ : Set (Fin n))) (mU : Fin n →₀ ℕ) :
    coeffRow U (f * g) mU = f.coeff mU • g := by
  classical
  have hsupp_f : ∀ d ∈ f.support, ∀ i ∈ d.support, i ∈ U := fun d hd i hi =>
    MvPolynomial.mem_supported.mp hf (Finset.mem_coe.mpr
      ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩))
  have hsupp_g : ∀ d ∈ g.support, ∀ i ∈ d.support, i ∉ U := fun d hd i hi =>
    MvPolynomial.mem_supported.mp hg (Finset.mem_coe.mpr
      ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩))
  ext mV
  rw [coeff_coeffRow, MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hcond : (∀ i ∈ mU.support, i ∈ U) ∧ (∀ i ∈ mV.support, i ∉ U)
  · rw [ite_eq_left hcond, MvPolynomial.coeff_mul]
    have huniq : ∀ x ∈ Finset.antidiagonal (mU + mV),
        x ≠ (mU, mV) → f.coeff x.1 * g.coeff x.2 = 0 := fun x hx hne => by
      by_contra h0
      have h1 : x.1 ∈ f.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h0)
      have h2 : x.2 ∈ g.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h0)
      have hsum : x.1 + x.2 = mU + mV := Finset.mem_antidiagonal.mp hx
      apply hne
      apply Prod.ext
      · ext i
        by_cases hi : i ∈ U
        · have h20 : x.2 i = 0 := by
            by_contra h; exact hsupp_g x.2 h2 i (Finsupp.mem_support_iff.mpr h) hi
          have hV0 : mV i = 0 := by
            by_contra h; exact hcond.2 i (Finsupp.mem_support_iff.mpr h) hi
          have hi_eq := congrArg (fun d : Fin n →₀ ℕ => d i) hsum
          simp only [Finsupp.add_apply, h20, hV0, add_zero] at hi_eq
          exact hi_eq
        · have h10 : x.1 i = 0 := by
            by_contra h; exact hi (hsupp_f x.1 h1 i (Finsupp.mem_support_iff.mpr h))
          have hU0 : mU i = 0 := by
            by_contra h; exact hi (hcond.1 i (Finsupp.mem_support_iff.mpr h))
          rw [h10, hU0]
      · ext i
        by_cases hi : i ∈ U
        · have h20 : x.2 i = 0 := by
            by_contra h; exact hsupp_g x.2 h2 i (Finsupp.mem_support_iff.mpr h) hi
          have hV0 : mV i = 0 := by
            by_contra h; exact hcond.2 i (Finsupp.mem_support_iff.mpr h) hi
          rw [h20, hV0]
        · have h10 : x.1 i = 0 := by
            by_contra h; exact hi (hsupp_f x.1 h1 i (Finsupp.mem_support_iff.mpr h))
          have hU0 : mU i = 0 := by
            by_contra h; exact hi (hcond.1 i (Finsupp.mem_support_iff.mpr h))
          have hi_eq := congrArg (fun d : Fin n →₀ ℕ => d i) hsum
          simp only [Finsupp.add_apply, h10, hU0, zero_add] at hi_eq
          exact hi_eq
    rw [Finset.sum_eq_single (mU, mV) huniq (by simp)]
  · rw [ite_eq_right hcond]
    symm
    by_contra h0
    have h1 : mU ∈ f.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h0)
    have h2 : mV ∈ g.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h0)
    exact hcond ⟨hsupp_f mU h1, hsupp_g mV h2⟩

/-- The row space of `coeffMatrix U p` inside `MvPolynomial (Fin n) F`. -/
@[expose]
noncomputable def coeffRowSpace (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    Submodule F (MvPolynomial (Fin n) F) :=
  Submodule.span F (Set.range (coeffRow U p))

/-- `coeffRowSpace U p` is spanned by the finite set of rows coming from `p.support`. -/
theorem coeffRowSpace_eq_span_image (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    coeffRowSpace U p =
      Submodule.span F
        (coeffRow U p '' ↑(p.support.image (fun m => m.filter (· ∈ U)))) := by
  classical
  apply le_antisymm
  · rw [coeffRowSpace, Submodule.span_le]
    rintro _ ⟨mU, rfl⟩
    by_cases hmU : mU ∈ p.support.image (fun m => m.filter (· ∈ U))
    · exact Submodule.subset_span ⟨mU, Finset.mem_coe.mpr hmU, rfl⟩
    · rw [coeffRow_eq_zero_of_notMem_image U p hmU]
      exact Submodule.zero_mem _
  · refine Submodule.span_mono ?_
    rintro _ ⟨mU, _, rfl⟩
    exact ⟨mU, rfl⟩

/-- `coeffRowSpace U p` is always finite-dimensional. -/
theorem coeffRowSpace_finite (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    Module.Finite F (coeffRowSpace U p) := by
  rw [coeffRowSpace_eq_span_image]
  exact Module.Finite.span_of_finite F ((Finset.finite_toSet _).image _)

/-- Every element of `coeffRowSpace U p` is supported on `Uᶜ`. -/
theorem coeffRowSpace_le_supported (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    ∀ q ∈ coeffRowSpace U p, q ∈ MvPolynomial.supported F (Uᶜ : Set (Fin n)) := by
  intro q hq
  change q ∈ (MvPolynomial.supported F (Uᶜ : Set (Fin n))).toSubmodule
  refine (Submodule.span_le.mpr ?_) hq
  rintro _ ⟨mU, rfl⟩
  exact coeffRow_mem_supported U p mU

/-- The rank of the variable-split coefficient matrix across `U` and `Uᶜ`. -/
@[expose]
noncomputable def coeffMatrixRank (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) : ℕ :=
  Module.finrank F (coeffRowSpace U p)

/-- The finite truncation of `coeffMatrix U p` to the rows and columns appearing in `p.support`. -/
@[expose]
noncomputable def coeffMatrixTrunc (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    Matrix (↥(p.support.image (fun m => m.filter (· ∈ U))))
      (↥(p.support.image (fun m => m.filter (· ∉ U)))) F :=
  Matrix.of fun r c => p.coeff (r.1 + c.1)

/-- `coeffMatrixRank U p` equals `Matrix.rank` of the finite truncated coefficient matrix
`coeffMatrixTrunc U p`. -/
theorem coeffMatrixRank_eq_rank_trunc (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    coeffMatrixRank U p = Matrix.rank (coeffMatrixTrunc U p) := by
  classical
  let R := p.support.image (fun m => m.filter (· ∈ U))
  let C := p.support.image (fun m => m.filter (· ∉ U))
  let evalCols : MvPolynomial (Fin n) F →ₗ[F] (↥C → F) :=
    { toFun := fun q c => q.coeff c.1
      map_add' := fun _ _ => funext fun _ => mvCoeff_add _ _ _
      map_smul' := fun _ _ => funext fun _ => MvPolynomial.coeff_smul _ _ _ }
  have hrow_supp : ∀ q ∈ coeffRowSpace U p, ∀ mV, mV ∉ C → q.coeff mV = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨mU, rfl⟩ mV hmV
      rw [coeff_coeffRow]
      split_ifs with hcond
      · by_contra hne
        have hmem : mU + mV ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
        have hfilt : (mU + mV).filter (· ∉ U) = mV := by
          ext i
          rw [Finsupp.filter_apply, Finsupp.add_apply]
          by_cases hi : i ∈ U
          · rw [ite_eq_right (by simp [hi])]
            symm; by_contra h; exact hcond.2 i (Finsupp.mem_support_iff.mpr h) hi
          · rw [ite_eq_left hi]
            have h0 : mU i = 0 := by
              by_contra h; exact hi (hcond.1 i (Finsupp.mem_support_iff.mpr h))
            rw [h0, zero_add]
        exact hmV (Finset.mem_image.mpr ⟨mU + mV, hmem, hfilt⟩)
      · rfl
    · intro mV _; simp
    · intro x y _ _ hx hy mV hmV; rw [mvCoeff_add, hx mV hmV, hy mV hmV, add_zero]
    · intro c x _ hx mV hmV; rw [MvPolynomial.coeff_smul, hx mV hmV, smul_zero]
  have hinj : Set.InjOn evalCols (coeffRowSpace U p) := by
    intro x hx y hy hxy
    ext mV
    by_cases hmV : mV ∈ C
    · exact congrFun hxy ⟨mV, hmV⟩
    · rw [hrow_supp x hx mV hmV, hrow_supp y hy mV hmV]
  have himg : Submodule.map evalCols (coeffRowSpace U p) =
      LinearMap.range (coeffMatrixTrunc U p)ᵀ.mulVecLin := by
    rw [coeffRowSpace_eq_span_image, Submodule.map_span, Matrix.range_mulVecLin]
    congr 1
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨mU, hmU, rfl⟩, rfl⟩
      refine ⟨⟨mU, hmU⟩, funext fun c => ?_⟩
      simp only [evalCols, LinearMap.coe_mk, AddHom.coe_mk, coeff_coeffRow, coeffMatrixTrunc]
      obtain ⟨m1, _, hm1⟩ := Finset.mem_image.mp hmU
      obtain ⟨m2, _, hm2⟩ := Finset.mem_image.mp c.2
      have hcond : (∀ i ∈ mU.support, i ∈ U) ∧ (∀ i ∈ c.1.support, i ∉ U) := by
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rw [← hm1, Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
          by_cases h : i ∈ U
          · exact h
          · simp [h] at hi
        · rw [← hm2, Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
          by_cases h : i ∈ U
          · simp [h] at hi
          · exact h
      rw [ite_eq_left hcond]
      rfl
    · rintro ⟨r, rfl⟩
      refine ⟨coeffRow U p r.1, ⟨r.1, r.2, rfl⟩, funext fun c => ?_⟩
      simp only [evalCols, LinearMap.coe_mk, AddHom.coe_mk, coeff_coeffRow, coeffMatrixTrunc]
      obtain ⟨m1, _, hm1⟩ := Finset.mem_image.mp r.2
      obtain ⟨m2, _, hm2⟩ := Finset.mem_image.mp c.2
      have hcond : (∀ i ∈ r.1.support, i ∈ U) ∧ (∀ i ∈ c.1.support, i ∉ U) := by
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rw [← hm1, Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
          by_cases h : i ∈ U
          · exact h
          · simp [h] at hi
        · rw [← hm2, Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
          by_cases h : i ∈ U
          · simp [h] at hi
          · exact h
      rw [ite_eq_left hcond]
      rfl
  have hfin_eq : Module.finrank F (coeffRowSpace U p) =
      Module.finrank F (Submodule.map evalCols (coeffRowSpace U p)) := by
    have h1 := (LinearEquiv.ofInjective (evalCols.domRestrict (coeffRowSpace U p))
      (fun x y h => Subtype.ext (hinj x.2 y.2 h))).finrank_eq
    rwa [LinearMap.range_domRestrict] at h1
  rw [coeffMatrixRank, hfin_eq, himg, ← Matrix.rank, Matrix.rank_transpose]

/-- `coeffMatrixRank U p = 0 ↔ p = 0`. -/
theorem coeffMatrixRank_eq_zero_iff (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    coeffMatrixRank U p = 0 ↔ p = 0 := by
  have := coeffRowSpace_finite U p
  constructor
  · intro h0
    have hbot : coeffRowSpace U p = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [eq_sum_coeffRow U p]
    refine Finset.sum_eq_zero fun mU _ => ?_
    have hmem : coeffRow U p mU ∈ coeffRowSpace U p := Submodule.subset_span ⟨mU, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    rw [hmem, mul_zero]
  · rintro rfl
    have hbot : coeffRowSpace U (0 : MvPolynomial (Fin n) F) = ⊥ := by
      rw [coeffRowSpace, Submodule.span_eq_bot]
      rintro _ ⟨mU, rfl⟩
      simp [coeffRow]
    rw [coeffMatrixRank, hbot, finrank_bot]

/-- A nonzero polynomial has coefficient matrix rank at least `1`. -/
theorem one_le_coeffMatrixRank (U : Finset (Fin n)) {p : MvPolynomial (Fin n) F} (hp : p ≠ 0) :
    1 ≤ coeffMatrixRank U p :=
  Nat.pos_of_ne_zero (mt (coeffMatrixRank_eq_zero_iff U p).mp hp)

/-- Equivalence between coefficient matrix rank at most `w` and admitting a `w`-term product
decomposition across the variable split (`MvPolynomial.SplitRankLE`). -/
theorem coeffMatrixRank_le_iff_splitRankLE (U : Finset (Fin n)) (w : ℕ)
    (p : MvPolynomial (Fin n) F) :
    coeffMatrixRank U p ≤ w ↔ MvPolynomial.SplitRankLE (U : Set (Fin n)) w p := by
  classical
  have := coeffRowSpace_finite U p
  constructor
  · intro hle
    let b := Module.finBasis F (coeffRowSpace U p)
    let r := coeffMatrixRank U p
    have hr : r ≤ w := hle
    let g : Fin w → MvPolynomial (Fin n) F := fun t =>
      if ht : (t : ℕ) < r then (b ⟨t.1, ht⟩ : MvPolynomial (Fin n) F) else 0
    have hg_supp : ∀ t : Fin w, g t ∈ MvPolynomial.supported F (U : Set (Fin n))ᶜ := fun t => by
      dsimp only [g]
      split_ifs with ht
      · exact coeffRowSpace_le_supported U p _ (b ⟨t.1, ht⟩).2
      · exact Subalgebra.zero_mem _
    let R := p.support.image (fun m => m.filter (· ∈ U))
    let f : Fin w → MvPolynomial (Fin n) F := fun t =>
      if ht : (t : ℕ) < r then
        ∑ mU ∈ R, monomial mU (b.repr ⟨coeffRow U p mU, Submodule.subset_span ⟨mU, rfl⟩⟩ ⟨t.1, ht⟩)
      else 0
    have hf_supp : ∀ t : Fin w, f t ∈ MvPolynomial.supported F (U : Set (Fin n)) := fun t => by
      dsimp only [f]
      split_ifs with ht
      · refine Subalgebra.sum_mem _ fun mU hmU => ?_
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hmU
        rw [MvPolynomial.monomial_eq]
        refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
        rw [Finsupp.prod]
        refine Subalgebra.prod_mem _ fun i hi => ?_
        have hiU : i ∈ U := by
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hi
          by_cases h : i ∈ U
          · exact h
          · simp [h] at hi
        exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr hiU) _
      · exact Subalgebra.zero_mem _
    refine ⟨f, g, hf_supp, hg_supp, ?_⟩
    conv_lhs => rw [eq_sum_coeffRow U p]
    have hrow_exp : ∀ mU ∈ R,
        coeffRow U p mU =
          ∑ t : Fin w, C (if ht : (t : ℕ) < r then
            b.repr ⟨coeffRow U p mU, Submodule.subset_span ⟨mU, rfl⟩⟩ ⟨t.1, ht⟩ else 0) * g t := by
      intro mU _
      have hlin := b.sum_repr ⟨coeffRow U p mU, Submodule.subset_span ⟨mU, rfl⟩⟩
      have hval := congrArg Subtype.val hlin
      simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul] at hval
      conv_lhs => rw [← hval]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun t : Fin w => (t : ℕ) < r))
        (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
          (fun u _ => ⟨⟨u.1, lt_of_lt_of_le u.2 hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩,
            rfl⟩)
          (fun t ht => by
            have hlt : (t : ℕ) < r := (Finset.mem_filter.mp ht).2
            simp [g, hlt])
      · intro t _ ht
        have hnot : ¬ (t : ℕ) < r := by simpa using ht
        simp [g, hnot]
    calc ∑ mU ∈ R, monomial mU (1 : F) * coeffRow U p mU
        = ∑ mU ∈ R, ∑ t : Fin w,
            monomial mU (if ht : (t : ℕ) < r then
              b.repr ⟨coeffRow U p mU, Submodule.subset_span ⟨mU, rfl⟩⟩ ⟨t.1, ht⟩ else 0) *
            g t := by
          refine Finset.sum_congr rfl fun mU hmU => ?_
          conv_lhs => rw [hrow_exp mU hmU]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← mul_assoc, mul_comm (monomial mU (1 : F)), C_mul_monomial, mul_one]
      _ = ∑ t : Fin w, f t * g t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_mul]
          dsimp only [f]
          split_ifs with ht
          · rfl
          · simp [g, ht]
  · rintro ⟨f, g, hf, hg, rfl⟩
    have hle_span : coeffRowSpace U (∑ t : Fin w, f t * g t) ≤ Submodule.span F (Set.range g) := by
      rw [coeffRowSpace, Submodule.span_le]
      rintro _ ⟨mU, rfl⟩
      have hrow_sum : coeffRow U (∑ t : Fin w, f t * g t) mU =
          ∑ t : Fin w, (f t).coeff mU • g t := by
        have haux : ∀ s : Finset (Fin w),
            coeffRow U (∑ t ∈ s, f t * g t) mU = ∑ t ∈ s, (f t).coeff mU • g t := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [coeffRow]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, coeffRow_add, coeffRow_mul_of_supported U (hf a) (hg a), ih,
              Finset.sum_insert ha]
        exact haux Finset.univ
      rw [hrow_sum]
      exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    let L : (Fin w → F) →ₗ[F] MvPolynomial (Fin n) F :=
      { toFun := fun c => ∑ t : Fin w, c t • g t
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
    have hle_range : Submodule.span F (Set.range g) ≤ LinearMap.range L := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      refine ⟨Pi.single t 1, ?_⟩
      simp [L, Pi.single_apply]
    calc coeffMatrixRank U (∑ t : Fin w, f t * g t)
        ≤ Module.finrank F (LinearMap.range L) := Submodule.finrank_mono (hle_span.trans hle_range)
      _ ≤ Module.finrank F (Fin w → F) := LinearMap.finrank_range_le L
      _ = w := by simp

/-- Symmetry of coefficient matrix rank under taking the complement variable subset. -/
theorem coeffMatrixRank_compl (U : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    coeffMatrixRank Uᶜ p = coeffMatrixRank U p := by
  have hiff : ∀ w : ℕ, coeffMatrixRank Uᶜ p ≤ w ↔ coeffMatrixRank U p ≤ w := fun w => by
    rw [coeffMatrixRank_le_iff_splitRankLE, coeffMatrixRank_le_iff_splitRankLE]
    have hcoe : ((Uᶜ : Finset (Fin n)) : Set (Fin n)) = (U : Set (Fin n))ᶜ := by
      ext i; simp
    rw [hcoe]
    constructor
    · rintro ⟨f, g, hf, hg, rfl⟩
      exact ⟨g, f, fun t => by simpa [compl_compl] using hg t, hf,
        Finset.sum_congr rfl fun t _ => mul_comm _ _⟩
    · rintro ⟨f, g, hf, hg, rfl⟩
      exact ⟨g, f, hg, fun t => by simpa [compl_compl] using hf t,
        Finset.sum_congr rfl fun t _ => mul_comm _ _⟩
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Diagonal variable rescaling does not increase coefficient matrix rank. -/
theorem coeffMatrixRank_scaleVars_le (U : Finset (Fin n)) (s : Fin n → F)
    (p : MvPolynomial (Fin n) F) :
    coeffMatrixRank U (MvPolynomial.aeval (fun i => C (s i) * X i) p) ≤ coeffMatrixRank U p := by
  rw [coeffMatrixRank_le_iff_splitRankLE]
  obtain ⟨f, g, hf, hg, hp⟩ :=
    (coeffMatrixRank_le_iff_splitRankLE U (coeffMatrixRank U p) p).mp le_rfl
  let φ := MvPolynomial.aeval (R := F) (fun i => C (s i) * X i)
  have hmem : ∀ (S : Set (Fin n)) (q : MvPolynomial (Fin n) F),
      q ∈ MvPolynomial.supported F S → φ q ∈ MvPolynomial.supported F S := fun S q hq =>
    MvPolynomial.aeval_mem_of_mem_supported hq (MvPolynomial.supported F S) fun i hi =>
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (MvPolynomial.X_mem_supported.mpr hi)
  refine ⟨fun t => φ (f t), fun t => φ (g t), fun t => hmem _ _ (hf t), fun t => hmem _ _ (hg t),
    ?_⟩
  conv_lhs => rw [hp]
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => map_mul φ (f t) (g t)

end CoeffMatrix

end CslibFrontier.Computability.Circuit.Arithmetic.ROABP
