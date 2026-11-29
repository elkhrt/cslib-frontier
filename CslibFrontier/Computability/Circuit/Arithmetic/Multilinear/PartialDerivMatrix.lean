/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Partial-derivative and Boolean evaluation matrix rank under variable partitions

For disjoint finite sets `Y` and `Z` of variables and a polynomial `f : MvPolynomial σ K`, the
*partial-derivative matrix* `partialDerivMatrix Y Z f` has rows indexed by subsets `A ⊆ Y` and
columns indexed by subsets `B ⊆ Z`, with `(A, B)`-entry equal to the coefficient of the
multilinear monomial `∏_{x ∈ A ∪ B} X x` in `f` (equivalently, the value at `0` of the iterated
partial derivative along `A ∪ B`, over every commutative semiring).

The *Boolean evaluation matrix* `evalMatrix Y Z f` has `(A, B)`-entry equal to the evaluation of
`f` on the `{0, 1}`-indicator assignment of `A ∪ B`. When `f` is multilinear on `Y ∪ Z`, the two
matrices are related by an invertible Zeta/Möbius change of basis over every commutative ring,
so over every field they have the exact same rank (`rank_evalMatrix_eq_rank_partialDerivMatrix`).

## Main definitions

* `Cslib.Circuits.Arithmetic.SubsetOf`: subtypes of subsets of a finite variable set.
* `Cslib.Circuits.Arithmetic.natAbsDiff`: absolute difference of two natural numbers.
* `Cslib.Circuits.Arithmetic.partialDerivMatrix`: the partial-derivative coefficient matrix under
  a variable partition `(Y, Z)`.
* `Cslib.Circuits.Arithmetic.evalMatrix`: the `{0, 1}`-evaluation matrix under `(Y, Z)`.
* `Cslib.Circuits.Arithmetic.zetaMatrix`, `Cslib.Circuits.Arithmetic.mobiusMatrix`: subset
  incidence and Möbius inversion matrices on `SubsetOf S`.
* `Cslib.Circuits.Arithmetic.pairingPoly`: the full-rank pairing polynomial
  `∏ y : Y, (1 + X y * X (π y))` for a bijection `π : Y ≃ Z`.

## Main results

* `Cslib.Circuits.Arithmetic.eval_zero_iteratedPDeriv_eq_partialDerivMatrix`: exact agreement
  between `partialDerivMatrix` and iterated partial derivatives evaluated at `0`.
* `Cslib.Circuits.Arithmetic.evalMatrix_eq_zeta_mul_partialDerivMatrix`,
  `Cslib.Circuits.Arithmetic.rank_evalMatrix_eq_rank_partialDerivMatrix`: Zeta/Möbius
  factorization and rank equality between the evaluation and partial-derivative matrices.
* `Cslib.Circuits.Arithmetic.rank_partialDerivMatrix_add_le`,
  `Cslib.Circuits.Arithmetic.rank_partialDerivMatrix_mul_le`,
  `Cslib.Circuits.Arithmetic.rank_partialDerivMatrix_list_prod_deficiency`: subadditivity,
  multiplicativity for variable-disjoint products, and the rank-deficiency bound under imbalanced
  partitions.
* `Cslib.Circuits.Arithmetic.rank_partialDerivMatrix_pairingPoly`: every pairing polynomial has
  full rank `2 ^ Y.card` over every field.
-/

@[expose] public section

open scoped Kronecker Matrix

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset

universe u

variable {σ : Type*} {K : Type u}

/-- Subsets of a finite variable set `S`, indexed via `S.powerset`. -/
abbrev SubsetOf (S : Finset σ) : Type _ :=
  {A : Finset σ // A ∈ S.powerset}

/-- A subset `A : SubsetOf S` satisfies `A.1 ⊆ S`. -/
theorem SubsetOf.subset {S : Finset σ} (A : SubsetOf S) : A.1 ⊆ S :=
  Finset.mem_powerset.mp A.2

/-- The cardinality of `SubsetOf S` is `2 ^ S.card`. -/
@[simp] theorem card_subsetOf (S : Finset σ) : Fintype.card (SubsetOf S) = 2 ^ S.card := by
  rw [Fintype.card_coe, Finset.card_powerset]

/-- The absolute difference `|a - b|` of two natural numbers. -/
def natAbsDiff (a b : ℕ) : ℕ :=
  (a - b) + (b - a)

/-- Arithmetic identity: `2 * min a b + natAbsDiff a b = a + b`. -/
theorem two_mul_min_add_natAbsDiff (a b : ℕ) : 2 * min a b + natAbsDiff a b = a + b := by
  unfold natAbsDiff
  omega

/-- `natAbsDiff` is symmetric. -/
theorem natAbsDiff_comm (a b : ℕ) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff
  omega

/-! ### Partial-derivative matrix and bridge to iterated partial derivatives -/

section PartialDerivMatrix

/-- Coefficient formula for an iterated partial derivative along an injective tuple of distinct
variables, over any commutative semiring. -/
theorem coeff_iteratedPDeriv_injective [CommSemiring K] {k : ℕ} {α : Fin k → σ}
    (hα : Function.Injective α) (f : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (iteratedPDeriv α f).coeff m =
      (∏ i : Fin k, ((m (α i) + 1 : ℕ) : K)) *
        f.coeff (m + ∑ i : Fin k, Finsupp.single (α i) 1) := by
  classical
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply, coeff_pderiv]
    have htail : Function.Injective (Fin.tail α) := hα.comp (Fin.succ_injective k)
    let m' : σ →₀ ℕ := m + Finsupp.single (α 0) 1
    rw [ih htail m']
    have hprod : (∏ i : Fin k, ((m' (Fin.tail α i) + 1 : ℕ) : K)) =
        ∏ i : Fin k, ((m (α i.succ) + 1 : ℕ) : K) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hne : α 0 ≠ α i.succ := fun h => Fin.succ_ne_zero i (hα h).symm
      have hm' : m' (Fin.tail α i) = m (α i.succ) := by
        simp [m', Fin.tail, Finsupp.add_apply, hne]
      rw [hm']
    rw [hprod, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsum : m' + ∑ i : Fin k, Finsupp.single (Fin.tail α i) 1 =
        m + (Finsupp.single (α 0) 1 + ∑ i : Fin k, Finsupp.single (α i.succ) 1) := by
      simp [m', Fin.tail, add_assoc]
    rw [hsum]
    push_cast
    ring

variable [DecidableEq σ]

/-- The partial-derivative coefficient matrix of `f` with respect to variable sets `Y` and `Z`:
entry `(A, B)` is the coefficient of `multilinearMonomial (A ∪ B)` in `f`. -/
noncomputable def partialDerivMatrix [CommSemiring K] (Y Z : Finset σ) (f : MvPolynomial σ K) :
    Matrix (SubsetOf Y) (SubsetOf Z) K :=
  Matrix.of fun A B => f.coeff (multilinearMonomial (A.1 ∪ B.1))

@[simp] theorem partialDerivMatrix_apply [CommSemiring K] (Y Z : Finset σ)
    (f : MvPolynomial σ K) (A : SubsetOf Y) (B : SubsetOf Z) :
    partialDerivMatrix Y Z f A B = f.coeff (multilinearMonomial (A.1 ∪ B.1)) :=
  rfl

@[simp] theorem partialDerivMatrix_zero [CommSemiring K] (Y Z : Finset σ) :
    partialDerivMatrix Y Z (0 : MvPolynomial σ K) = 0 := by
  ext A B
  simp

theorem partialDerivMatrix_add [CommSemiring K] (Y Z : Finset σ) (f g : MvPolynomial σ K) :
    partialDerivMatrix Y Z (f + g) = partialDerivMatrix Y Z f + partialDerivMatrix Y Z g := by
  ext A B
  simp

theorem partialDerivMatrix_smul [CommSemiring K] (Y Z : Finset σ) (c : K)
    (f : MvPolynomial σ K) :
    partialDerivMatrix Y Z (c • f) = c • partialDerivMatrix Y Z f := by
  ext A B
  simp

theorem partialDerivMatrix_list_sum [CommSemiring K] (Y Z : Finset σ)
    (fs : List (MvPolynomial σ K)) :
    partialDerivMatrix Y Z fs.sum = (fs.map (partialDerivMatrix Y Z)).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.sum_cons, List.map_cons, partialDerivMatrix_add, ih]

/-- **Exact bridge to iterated partial derivatives**: for any injective enumeration `α` of
`A.1 ∪ B.1`, evaluating `iteratedPDeriv α f` at `0` yields the `(A, B)`-entry of
`partialDerivMatrix Y Z f`, over any commutative semiring `K` (characteristic-free). -/
theorem eval_zero_iteratedPDeriv_eq_partialDerivMatrix [CommSemiring K] (Y Z : Finset σ)
    (f : MvPolynomial σ K) (A : SubsetOf Y) (B : SubsetOf Z) {k : ℕ} {α : Fin k → σ}
    (hα : Function.Injective α) (himg : Finset.univ.image α = A.1 ∪ B.1) :
    MvPolynomial.eval 0 (iteratedPDeriv α f) = partialDerivMatrix Y Z f A B := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
    coeff_iteratedPDeriv_injective hα f 0]
  have h1 : (∏ i : Fin k, (((0 : σ →₀ ℕ) (α i) + 1 : ℕ) : K)) = 1 := by simp
  have hsum : (∑ i : Fin k, Finsupp.single (α i) 1) = multilinearMonomial (A.1 ∪ B.1) := by
    rw [← himg, multilinearMonomial, Finset.sum_image (fun _ _ _ _ h => hα h)]
  rw [h1, one_mul, zero_add, hsum, partialDerivMatrix_apply]

end PartialDerivMatrix

/-! ### Boolean evaluation matrix and Zeta/Möbius rank equivalence -/

section EvalMatrix

/-- The alternating sum `∑ T ⊆ D, (-1) ^ #T` vanishes for every nonempty finite set `D`. -/
private theorem sum_powerset_neg_one_pow [CommRing K] {D : Finset σ} (hD : D.Nonempty) :
    ∑ T ∈ D.powerset, (-1 : K) ^ T.card = 0 := by
  classical
  have hbin : ∑ T ∈ D.powerset, (-1 : K) ^ T.card = (1 + (-1 : K)) ^ D.card := by
    clear hD
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
      · have h1 : ∑ x ∈ D.powerset, (-1 : K) ^ (insert a x).card =
            (-1 : K) * ∑ x ∈ D.powerset, (-1 : K) ^ x.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ']
        rw [h1, ← one_add_mul, ih, Finset.card_insert_of_notMem ha, pow_succ']
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun U => U.erase a) heq
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      · rw [Finset.disjoint_left]
        intro T hT hT'
        rcases Finset.mem_image.mp hT' with ⟨U, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))
  rw [hbin, add_neg_cancel, zero_pow hD.card_pos.ne']

variable [DecidableEq σ]

/-- The Boolean `{0, 1}`-evaluation matrix of `f` under a partition `(Y, Z)`: entry `(A, B)` is
the evaluation of `f` at the indicator vector of `A ∪ B`. -/
noncomputable def evalMatrix [CommSemiring K] (Y Z : Finset σ) (f : MvPolynomial σ K) :
    Matrix (SubsetOf Y) (SubsetOf Z) K :=
  Matrix.of fun A B => MvPolynomial.eval (fun v => if v ∈ A.1 ∪ B.1 then (1 : K) else 0) f

@[simp] theorem evalMatrix_apply [CommSemiring K] (Y Z : Finset σ) (f : MvPolynomial σ K)
    (A : SubsetOf Y) (B : SubsetOf Z) :
    evalMatrix Y Z f A B = MvPolynomial.eval (fun v => if v ∈ A.1 ∪ B.1 then (1 : K) else 0) f :=
  rfl

/-- The subset-incidence (Zeta) matrix on `SubsetOf S`: `(A, A')`-entry is `1` if `A' ⊆ A` and
`0` otherwise. -/
def zetaMatrix (K : Type u) [Zero K] [One K] (S : Finset σ) :
    Matrix (SubsetOf S) (SubsetOf S) K :=
  Matrix.of fun A A' => if A'.1 ⊆ A.1 then 1 else 0

/-- The Möbius inversion matrix on `SubsetOf S`: `(A, A')`-entry is `(-1) ^ #(A \ A')` if
`A' ⊆ A` and `0` otherwise. -/
def mobiusMatrix (K : Type u) [Ring K] (S : Finset σ) :
    Matrix (SubsetOf S) (SubsetOf S) K :=
  Matrix.of fun A A' => if A'.1 ⊆ A.1 then (-1 : K) ^ (A.1 \ A'.1).card else 0

/-- The Zeta and Möbius matrices are right inverses: `zetaMatrix * mobiusMatrix = 1`. -/
theorem zetaMatrix_mul_mobiusMatrix [CommRing K] (S : Finset σ) :
    zetaMatrix K S * mobiusMatrix K S = 1 := by
  ext A B
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [zetaMatrix, mobiusMatrix, Matrix.of_apply]
  by_cases hBA : B.1 ⊆ A.1
  · by_cases hAB : A = B
    · subst hAB
      rw [ite_eq_left rfl, Finset.sum_eq_single A]
      · simp
      · intro C _ hCA
        by_cases hCA' : C.1 ⊆ A.1
        · by_cases hAC' : A.1 ⊆ C.1
          · exact absurd (Subtype.ext (Finset.Subset.antisymm hCA' hAC')) hCA
          · simp [hCA', hAC']
        · simp [hCA']
      · intro hnot
        exact absurd (Finset.mem_univ A) hnot
    · rw [ite_eq_right hAB]
      have hne : (A.1 \ B.1).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hAB (Subtype.ext (Finset.Subset.antisymm hsub hBA))
      have hfilter : ∑ C : SubsetOf S,
          (if C.1 ⊆ A.1 then (1 : K) else 0) *
            (if B.1 ⊆ C.1 then (-1 : K) ^ (C.1 \ B.1).card else 0) =
          ∑ C ∈ Finset.univ.filter (fun C : SubsetOf S => C.1 ⊆ A.1 ∧ B.1 ⊆ C.1),
            (-1 : K) ^ (C.1 \ B.1).card := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun C _ => ?_
        by_cases h1 : C.1 ⊆ A.1 <;> by_cases h2 : B.1 ⊆ C.1 <;> simp [h1, h2]
      rw [hfilter]
      have hbij : ∑ C ∈ Finset.univ.filter (fun C : SubsetOf S => C.1 ⊆ A.1 ∧ B.1 ⊆ C.1),
            (-1 : K) ^ (C.1 \ B.1).card =
          ∑ T ∈ (A.1 \ B.1).powerset, (-1 : K) ^ T.card := by
        refine Finset.sum_bij (fun C _ => C.1 \ B.1) ?_ ?_ ?_ ?_
        · intro C hC
          have hCA := (Finset.mem_filter.mp hC).2.1
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hCA Finset.Subset.rfl)
        · intro C₁ hC₁ C₂ hC₂ heq
          have hBC₁ := (Finset.mem_filter.mp hC₁).2.2
          have hBC₂ := (Finset.mem_filter.mp hC₂).2.2
          apply Subtype.ext
          rw [← Finset.sdiff_union_of_subset hBC₁, ← Finset.sdiff_union_of_subset hBC₂, heq]
        · intro T hT
          have hTsub : T ⊆ A.1 \ B.1 := Finset.mem_powerset.mp hT
          have hTB : Disjoint T B.1 := Finset.sdiff_disjoint.mono_left hTsub
          have hsubS : T ∪ B.1 ⊆ S :=
            Finset.union_subset ((hTsub.trans Finset.sdiff_subset).trans A.subset) B.subset
          refine ⟨⟨T ∪ B.1, Finset.mem_powerset.mpr hsubS⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _,
              Finset.union_subset (hTsub.trans Finset.sdiff_subset) hBA,
              Finset.subset_union_right⟩
          · exact Finset.union_sdiff_cancel_right hTB
        · intro _ _
          rfl
      rw [hbij, sum_powerset_neg_one_pow hne]
  · have hAB : A ≠ B := fun h => hBA (h ▸ Finset.Subset.rfl)
    rw [ite_eq_right hAB]
    refine Finset.sum_eq_zero fun C _ => ?_
    by_cases h1 : C.1 ⊆ A.1
    · have h2 : ¬ B.1 ⊆ C.1 := fun h => hBA (h.trans h1)
      simp [h1, h2]
    · simp [h1]

/-- The Zeta and Möbius matrices are left inverses: `mobiusMatrix * zetaMatrix = 1`. -/
theorem mobiusMatrix_mul_zetaMatrix [CommRing K] (S : Finset σ) :
    mobiusMatrix K S * zetaMatrix K S = 1 := by
  ext A B
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [zetaMatrix, mobiusMatrix, Matrix.of_apply]
  by_cases hBA : B.1 ⊆ A.1
  · by_cases hAB : A = B
    · subst hAB
      rw [ite_eq_left rfl, Finset.sum_eq_single A]
      · simp
      · intro C _ hCA
        by_cases hCA' : C.1 ⊆ A.1
        · by_cases hAC' : A.1 ⊆ C.1
          · exact absurd (Subtype.ext (Finset.Subset.antisymm hCA' hAC')) hCA
          · simp [hCA', hAC']
        · simp [hCA']
      · intro hnot
        exact absurd (Finset.mem_univ A) hnot
    · rw [ite_eq_right hAB]
      have hne : (A.1 \ B.1).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hAB (Subtype.ext (Finset.Subset.antisymm hsub hBA))
      have hfilter : ∑ C : SubsetOf S,
          (if C.1 ⊆ A.1 then (-1 : K) ^ (A.1 \ C.1).card else 0) *
            (if B.1 ⊆ C.1 then (1 : K) else 0) =
          ∑ C ∈ Finset.univ.filter (fun C : SubsetOf S => C.1 ⊆ A.1 ∧ B.1 ⊆ C.1),
            (-1 : K) ^ (A.1 \ C.1).card := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun C _ => ?_
        by_cases h1 : C.1 ⊆ A.1 <;> by_cases h2 : B.1 ⊆ C.1 <;> simp [h1, h2]
      rw [hfilter]
      have hbij : ∑ C ∈ Finset.univ.filter (fun C : SubsetOf S => C.1 ⊆ A.1 ∧ B.1 ⊆ C.1),
            (-1 : K) ^ (A.1 \ C.1).card =
          ∑ T ∈ (A.1 \ B.1).powerset, (-1 : K) ^ T.card := by
        refine Finset.sum_bij (fun C _ => A.1 \ C.1) ?_ ?_ ?_ ?_
        · intro C hC
          have hBC := (Finset.mem_filter.mp hC).2.2
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Finset.Subset.rfl hBC)
        · intro C₁ hC₁ C₂ hC₂ heq
          have hC₁A := (Finset.mem_filter.mp hC₁).2.1
          have hC₂A := (Finset.mem_filter.mp hC₂).2.1
          apply Subtype.ext
          rw [← Finset.sdiff_sdiff_eq_self hC₁A, ← Finset.sdiff_sdiff_eq_self hC₂A, heq]
        · intro T hT
          have hTsub : T ⊆ A.1 \ B.1 := Finset.mem_powerset.mp hT
          have hTA : T ⊆ A.1 := hTsub.trans Finset.sdiff_subset
          have hTB : Disjoint T B.1 := Finset.sdiff_disjoint.mono_left hTsub
          have hsubS : A.1 \ T ⊆ S := Finset.sdiff_subset.trans A.subset
          refine ⟨⟨A.1 \ T, Finset.mem_powerset.mpr hsubS⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, Finset.sdiff_subset, ?_⟩
            intro x hxB
            exact Finset.mem_sdiff.mpr ⟨hBA hxB, Finset.disjoint_right.mp hTB hxB⟩
          · exact Finset.sdiff_sdiff_eq_self hTA
        · intro _ _
          rfl
      rw [hbij, sum_powerset_neg_one_pow hne]
  · have hAB : A ≠ B := fun h => hBA (h ▸ Finset.Subset.rfl)
    rw [ite_eq_right hAB]
    refine Finset.sum_eq_zero fun C _ => ?_
    by_cases h1 : C.1 ⊆ A.1
    · have h2 : ¬ B.1 ⊆ C.1 := fun h => hBA (h.trans h1)
      simp [h1, h2]
    · simp [h1]

/-- **Zeta/Möbius factorization of the Boolean evaluation matrix**: for disjoint variable sets
`Y` and `Z` and any polynomial `f` multilinear on `Y ∪ Z`, the Boolean evaluation matrix factors as
`zetaMatrix K Y * partialDerivMatrix Y Z f * (zetaMatrix K Z)ᵀ`. -/
theorem evalMatrix_eq_zeta_mul_partialDerivMatrix [CommSemiring K] {Y Z : Finset σ}
    (hYZ : Disjoint Y Z) {f : MvPolynomial σ K} (hf : IsMultilinearOn (Y ∪ Z) f) :
    evalMatrix Y Z f = zetaMatrix K Y * partialDerivMatrix Y Z f * (zetaMatrix K Z)ᵀ := by
  ext A B
  rw [evalMatrix_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, zetaMatrix, Matrix.transpose_apply, Matrix.of_apply,
    partialDerivMatrix_apply]
  have hRHS : (∑ B' : SubsetOf Z,
      (∑ A' : SubsetOf Y,
        (if A'.1 ⊆ A.1 then (1 : K) else 0) * f.coeff (multilinearMonomial (A'.1 ∪ B'.1))) *
      (if B'.1 ⊆ B.1 then (1 : K) else 0)) =
      ∑ p : SubsetOf Y × SubsetOf Z,
        if p.1.1 ⊆ A.1 ∧ p.2.1 ⊆ B.1 then f.coeff (multilinearMonomial (p.1.1 ∪ p.2.1)) else 0 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun B' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A' _ => ?_
    by_cases hA : A'.1 ⊆ A.1 <;> by_cases hB : B'.1 ⊆ B.1 <;> simp [hA, hB]
  rw [hRHS]
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  have hterm (m : σ →₀ ℕ) (hm : m ∈ f.support) :
      MvPolynomial.eval (fun v => if v ∈ A.1 ∪ B.1 then (1 : K) else 0)
        (monomial m (f.coeff m)) =
      if m.support ⊆ A.1 ∪ B.1 then f.coeff m else 0 := by
    rw [MvPolynomial.eval_monomial, Finsupp.prod]
    by_cases hsub : m.support ⊆ A.1 ∪ B.1
    · rw [ite_eq_left hsub]
      have hprod : ∏ i ∈ m.support, (if i ∈ A.1 ∪ B.1 then (1 : K) else 0) ^ m i = 1 :=
        Finset.prod_eq_one fun i hi => by simp [hsub hi]
      rw [hprod, mul_one]
    · rw [ite_eq_right hsub]
      rw [Finset.not_subset] at hsub
      obtain ⟨i, hi, hinot⟩ := hsub
      have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      have hprod : ∏ j ∈ m.support, (if j ∈ A.1 ∪ B.1 then (1 : K) else 0) ^ m j = 0 :=
        Finset.prod_eq_zero hi (by simp [hinot, zero_pow hmi])
      rw [hprod, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hL : ∑ m ∈ f.support, (if m.support ⊆ A.1 ∪ B.1 then f.coeff m else 0) =
      ∑ m ∈ f.support.filter (fun m => m.support ⊆ A.1 ∪ B.1), f.coeff m := by
    rw [Finset.sum_filter]
  have hR : ∑ p : SubsetOf Y × SubsetOf Z,
      (if p.1.1 ⊆ A.1 ∧ p.2.1 ⊆ B.1 then f.coeff (multilinearMonomial (p.1.1 ∪ p.2.1)) else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : SubsetOf Y × SubsetOf Z =>
          p.1.1 ⊆ A.1 ∧ p.2.1 ⊆ B.1 ∧ multilinearMonomial (p.1.1 ∪ p.2.1) ∈ f.support),
        f.coeff (multilinearMonomial (p.1.1 ∪ p.2.1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1.1 ⊆ A.1
    · by_cases h2 : p.2.1 ⊆ B.1
      · by_cases h3 : multilinearMonomial (p.1.1 ∪ p.2.1) ∈ f.support
        · simp [h1, h2, h3]
        · have h0 : f.coeff (multilinearMonomial (p.1.1 ∪ p.2.1)) = 0 :=
            not_not.mp (mt mem_support_iff.mpr h3)
          simp [h1, h2, h3, h0]
      · simp [h1, h2]
    · simp [h1]
  rw [hL, hR]
  refine Finset.sum_bij
    (fun m _ => (⟨m.support ∩ Y, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
      ⟨m.support ∩ Z, Finset.mem_powerset.mpr Finset.inter_subset_right⟩)) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hmf, hsub⟩ := Finset.mem_filter.mp hm
    have hms : m.support ⊆ Y ∪ Z := (hf m hmf).2
    have hunion : (m.support ∩ Y) ∪ (m.support ∩ Z) = m.support := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hms]
    have hA' : m.support ∩ Y ⊆ A.1 := by
      intro x hx
      obtain ⟨hxm, hxY⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp (hsub hxm) with hxA | hxB
      · exact hxA
      · exact absurd (B.subset hxB) (Finset.disjoint_left.mp hYZ hxY)
    have hB' : m.support ∩ Z ⊆ B.1 := by
      intro x hx
      obtain ⟨hxm, hxZ⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp (hsub hxm) with hxA | hxB
      · exact absurd (A.subset hxA) (Finset.disjoint_right.mp hYZ hxZ)
      · exact hxB
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hA', hB', ?_⟩
    rw [hunion, ← hf.eq_multilinearMonomial hmf]
    exact hmf
  · intro m₁ hm₁ m₂ hm₂ heq
    have hm₁f := (Finset.mem_filter.mp hm₁).1
    have hm₂f := (Finset.mem_filter.mp hm₂).1
    have hY : m₁.support ∩ Y = m₂.support ∩ Y := congrArg (fun p => p.1.1) heq
    have hZ : m₁.support ∩ Z = m₂.support ∩ Z := congrArg (fun p => p.2.1) heq
    have hsupp : m₁.support = m₂.support := by
      have h1 : (m₁.support ∩ Y) ∪ (m₁.support ∩ Z) = m₁.support := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hf m₁ hm₁f).2]
      have h2 : (m₂.support ∩ Y) ∪ (m₂.support ∩ Z) = m₂.support := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hf m₂ hm₂f).2]
      rw [← h1, ← h2, hY, hZ]
    rw [hf.eq_multilinearMonomial hm₁f, hf.eq_multilinearMonomial hm₂f, hsupp]
  · intro p hp
    obtain ⟨_, hA', hB', hsupp⟩ := Finset.mem_filter.mp hp
    refine ⟨multilinearMonomial (p.1.1 ∪ p.2.1), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨hsupp, by rw [support_multilinearMonomial]; exact Finset.union_subset_union hA' hB'⟩
    · apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · rw [support_multilinearMonomial, Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr p.1.subset,
          Finset.disjoint_iff_inter_eq_empty.mp (hYZ.symm.mono_left p.2.subset), Finset.union_empty]
      · rw [support_multilinearMonomial, Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr p.2.subset,
          Finset.disjoint_iff_inter_eq_empty.mp (hYZ.mono_left p.1.subset), Finset.empty_union]
  · intro m hm
    have hmf := (Finset.mem_filter.mp hm).1
    have hunion : (m.support ∩ Y) ∪ (m.support ∩ Z) = m.support := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hf m hmf).2]
    dsimp only
    rw [hunion, ← hf.eq_multilinearMonomial hmf]

/-- **Rank equality of evaluation and partial-derivative matrices**: over every field `K`, for
disjoint variable sets `Y` and `Z` and any polynomial `f` multilinear on `Y ∪ Z`, the Boolean
evaluation matrix and the partial-derivative matrix have the exact same rank. -/
theorem rank_evalMatrix_eq_rank_partialDerivMatrix [Field K] {Y Z : Finset σ}
    (hYZ : Disjoint Y Z) {f : MvPolynomial σ K} (hf : IsMultilinearOn (Y ∪ Z) f) :
    (evalMatrix Y Z f).rank = (partialDerivMatrix Y Z f).rank := by
  have hfac := evalMatrix_eq_zeta_mul_partialDerivMatrix hYZ hf
  have hle : (evalMatrix Y Z f).rank ≤ (partialDerivMatrix Y Z f).rank := by
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hge : (partialDerivMatrix Y Z f).rank ≤ (evalMatrix Y Z f).rank := by
    have hinv : partialDerivMatrix Y Z f =
        mobiusMatrix K Y * evalMatrix Y Z f * (mobiusMatrix K Z)ᵀ := by
      rw [hfac]
      calc partialDerivMatrix Y Z f
          = (1 : Matrix (SubsetOf Y) (SubsetOf Y) K) * partialDerivMatrix Y Z f *
              (1 : Matrix (SubsetOf Z) (SubsetOf Z) K)ᵀ := by
            simp
        _ = (mobiusMatrix K Y * zetaMatrix K Y) * partialDerivMatrix Y Z f *
              (mobiusMatrix K Z * zetaMatrix K Z)ᵀ := by
            rw [mobiusMatrix_mul_zetaMatrix, mobiusMatrix_mul_zetaMatrix]
        _ = mobiusMatrix K Y * (zetaMatrix K Y * partialDerivMatrix Y Z f * (zetaMatrix K Z)ᵀ) *
              (mobiusMatrix K Z)ᵀ := by
            rw [Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
    rw [hinv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle hge

end EvalMatrix

/-! ### Rank properties: subadditivity, multiplicativity, deficiency, and full-rank pairings -/

section RankBounds

variable [DecidableEq σ] [Field K]

/-- Rank of `partialDerivMatrix Y Z f` is at most `2 ^ #Y`. -/
theorem rank_partialDerivMatrix_le_two_pow_left (Y Z : Finset σ) (f : MvPolynomial σ K) :
    (partialDerivMatrix Y Z f).rank ≤ 2 ^ Y.card := by
  simpa only [card_subsetOf] using Matrix.rank_le_card_height (partialDerivMatrix Y Z f)

/-- Rank of `partialDerivMatrix Y Z f` is at most `2 ^ #Z`. -/
theorem rank_partialDerivMatrix_le_two_pow_right (Y Z : Finset σ) (f : MvPolynomial σ K) :
    (partialDerivMatrix Y Z f).rank ≤ 2 ^ Z.card := by
  simpa only [card_subsetOf] using Matrix.rank_le_card_width (partialDerivMatrix Y Z f)

/-- Rank of `partialDerivMatrix Y Z f` is at most `2 ^ min #Y #Z`. -/
theorem rank_partialDerivMatrix_le_two_pow_min (Y Z : Finset σ) (f : MvPolynomial σ K) :
    (partialDerivMatrix Y Z f).rank ≤ 2 ^ min Y.card Z.card := by
  rcases le_total Y.card Z.card with h | h
  · rw [min_eq_left h]
    exact rank_partialDerivMatrix_le_two_pow_left Y Z f
  · rw [min_eq_right h]
    exact rank_partialDerivMatrix_le_two_pow_right Y Z f

/-- **Subadditivity** of partial-derivative matrix rank. -/
theorem rank_partialDerivMatrix_add_le (Y Z : Finset σ) (f g : MvPolynomial σ K) :
    (partialDerivMatrix Y Z (f + g)).rank ≤
      (partialDerivMatrix Y Z f).rank + (partialDerivMatrix Y Z g).rank := by
  rw [partialDerivMatrix_add]
  exact Matrix.rank_add_le _ _

/-- **Subadditivity over list sums**. -/
theorem rank_partialDerivMatrix_list_sum_le (Y Z : Finset σ) (fs : List (MvPolynomial σ K)) :
    (partialDerivMatrix Y Z fs.sum).rank ≤
      (fs.map fun f => (partialDerivMatrix Y Z f).rank).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (rank_partialDerivMatrix_add_le Y Z f fs.sum).trans (Nat.add_le_add_left ih _)

/-- Restricting the partition `(Y, Z)` to the variable support `V` of `f` cannot decrease the
partial-derivative matrix rank (entries outside `V` are identically zero). -/
theorem rank_partialDerivMatrix_le_inter {Y Z V : Finset σ} {f : MvPolynomial σ K}
    (hf : IsMultilinearOn V f) :
    (partialDerivMatrix Y Z f).rank ≤ (partialDerivMatrix (Y ∩ V) (Z ∩ V) f).rank := by
  let P : Matrix (SubsetOf Y) (SubsetOf (Y ∩ V)) K :=
    Matrix.of fun A A' => if A.1 = A'.1 then 1 else 0
  let Q : Matrix (SubsetOf (Z ∩ V)) (SubsetOf Z) K :=
    Matrix.of fun B' B => if B'.1 = B.1 then 1 else 0
  have hfac : partialDerivMatrix Y Z f = P * partialDerivMatrix (Y ∩ V) (Z ∩ V) f * Q := by
    ext A B
    rw [partialDerivMatrix_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, P, Q, Matrix.of_apply, partialDerivMatrix_apply]
    by_cases hAV : A.1 ⊆ V
    · have hAYV : A.1 ∈ (Y ∩ V).powerset :=
        Finset.mem_powerset.mpr (Finset.subset_inter A.subset hAV)
      let A₀ : SubsetOf (Y ∩ V) := ⟨A.1, hAYV⟩
      by_cases hBV : B.1 ⊆ V
      · have hBZV : B.1 ∈ (Z ∩ V).powerset :=
          Finset.mem_powerset.mpr (Finset.subset_inter B.subset hBV)
        let B₀ : SubsetOf (Z ∩ V) := ⟨B.1, hBZV⟩
        rw [Finset.sum_eq_single B₀]
        · rw [Finset.sum_eq_single A₀]
          · simp [A₀, B₀]
          · intro A' _ hne
            have hne' : A.1 ≠ A'.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ A₀) hnot
        · intro B' _ hne
          have hne' : B'.1 ≠ B.1 := fun h => hne (Subtype.ext h)
          simp [hne']
        · intro hnot; exact absurd (Finset.mem_univ B₀) hnot
      · have h0 : f.coeff (multilinearMonomial (A.1 ∪ B.1)) = 0 := by
          refine hf.coeff_eq_zero_of_not_subset ?_
          rw [support_multilinearMonomial]
          exact fun h => hBV (Finset.subset_union_right.trans h)
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun B' _ => ?_
        have hne : B'.1 ≠ B.1 := fun h =>
          hBV (h ▸ (B'.subset.trans Finset.inter_subset_right))
        simp [hne]
    · have h0 : f.coeff (multilinearMonomial (A.1 ∪ B.1)) = 0 := by
        refine hf.coeff_eq_zero_of_not_subset ?_
        rw [support_multilinearMonomial]
        exact fun h => hAV (Finset.subset_union_left.trans h)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun B' _ => ?_
      have hinner : ∑ A' : SubsetOf (Y ∩ V),
          (if A.1 = A'.1 then (1 : K) else 0) * f.coeff (multilinearMonomial (A'.1 ∪ B'.1)) = 0 :=
        Finset.sum_eq_zero fun A' _ => by
          have hne : A.1 ≠ A'.1 := fun h =>
            hAV (h ▸ (A'.subset.trans Finset.inter_subset_right))
          simp [hne]
      rw [hinner, zero_mul]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **Multiplicativity of partial-derivative matrix rank for variable-disjoint products**:
for polynomials `f` and `g` multilinear on disjoint sets `V` and `W`, the rank of
`partialDerivMatrix Y Z (f * g)` is at most the product of the restricted ranks of `f` and `g`. -/
theorem rank_partialDerivMatrix_mul_le {Y Z V W : Finset σ} {f g : MvPolynomial σ K}
    (hf : IsMultilinearOn V f) (hg : IsMultilinearOn W g) (hVW : Disjoint V W) :
    (partialDerivMatrix Y Z (f * g)).rank ≤
      (partialDerivMatrix (Y ∩ V) (Z ∩ V) f).rank *
        (partialDerivMatrix (Y ∩ W) (Z ∩ W) g).rank := by
  refine (rank_partialDerivMatrix_le_inter (hf.mul hg hVW)).trans ?_
  let rMap : SubsetOf (Y ∩ (V ∪ W)) → SubsetOf (Y ∩ V) × SubsetOf (Y ∩ W) :=
    fun A =>
      (⟨A.1 ∩ V, Finset.mem_powerset.mpr (Finset.subset_inter
          (Finset.inter_subset_left.trans (A.subset.trans Finset.inter_subset_left))
          Finset.inter_subset_right)⟩,
       ⟨A.1 ∩ W, Finset.mem_powerset.mpr (Finset.subset_inter
          (Finset.inter_subset_left.trans (A.subset.trans Finset.inter_subset_left))
          Finset.inter_subset_right)⟩)
  let cMap : SubsetOf (Z ∩ (V ∪ W)) → SubsetOf (Z ∩ V) × SubsetOf (Z ∩ W) :=
    fun B =>
      (⟨B.1 ∩ V, Finset.mem_powerset.mpr (Finset.subset_inter
          (Finset.inter_subset_left.trans (B.subset.trans Finset.inter_subset_left))
          Finset.inter_subset_right)⟩,
       ⟨B.1 ∩ W, Finset.mem_powerset.mpr (Finset.subset_inter
          (Finset.inter_subset_left.trans (B.subset.trans Finset.inter_subset_left))
          Finset.inter_subset_right)⟩)
  have hsub : partialDerivMatrix (Y ∩ (V ∪ W)) (Z ∩ (V ∪ W)) (f * g) =
      (partialDerivMatrix (Y ∩ V) (Z ∩ V) f ⊗ₖ partialDerivMatrix (Y ∩ W) (Z ∩ W) g).submatrix
        rMap cMap := by
    ext A B
    rw [partialDerivMatrix_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      partialDerivMatrix_apply, partialDerivMatrix_apply,
      coeff_mul_multilinearMonomial hf hg hVW]
    have hAB : A.1 ∪ B.1 ⊆ V ∪ W :=
      Finset.union_subset (A.subset.trans Finset.inter_subset_right)
        (B.subset.trans Finset.inter_subset_right)
    rw [ite_eq_left hAB]
    simp only [Finset.union_inter_distrib_right]
  rw [hsub]
  exact (Matrix.rank_submatrix_le _ _ _).trans_eq (Matrix.rank_kronecker _ _)

/-- Every set in a list is a subset of the fold-union of the list. -/
private theorem subset_foldr_union {α : Type*} [DecidableEq α] {V : Finset α}
    {Vs : List (Finset α)} (hV : V ∈ Vs) : V ⊆ Vs.foldr (· ∪ ·) ∅ := by
  induction Vs with
  | nil => cases hV
  | cons W Ws ih =>
    rcases List.mem_cons.mp hV with rfl | hV'
    · exact Finset.subset_union_left
    · exact (ih hV').trans Finset.subset_union_right

/-- **Rank bound for a list product of variable-disjoint multilinear polynomials**: the rank is at
most `2 ^ ∑ min #(Y ∩ V_j) #(Z ∩ V_j)`. -/
theorem rank_partialDerivMatrix_list_prod_le (Y Z : Finset σ)
    {fs : List (Finset σ × MvPolynomial σ K)}
    (hdisj : (fs.map Prod.fst).Pairwise Disjoint)
    (hml : ∀ p ∈ fs, IsMultilinearOn p.1 p.2) :
    (partialDerivMatrix Y Z (fs.map Prod.snd).prod).rank ≤
      2 ^ (fs.map fun p => min (Y ∩ p.1).card (Z ∩ p.1).card).sum := by
  induction fs generalizing Y Z with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, pow_zero]
    have h1 : (partialDerivMatrix Y Z (1 : MvPolynomial σ K)).rank ≤
        (partialDerivMatrix (Y ∩ ∅) (Z ∩ ∅) (1 : MvPolynomial σ K)).rank :=
      rank_partialDerivMatrix_le_inter (isMultilinearOn_one ∅)
    exact h1.trans (by
      simpa using rank_partialDerivMatrix_le_two_pow_left (Y ∩ ∅) (Z ∩ ∅) (1 : MvPolynomial σ K))
  | cons p fs ih =>
    rw [List.map_cons, List.pairwise_cons] at hdisj
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    set U := (fs.map Prod.fst).foldr (· ∪ ·) ∅
    have hdisj_fold : Disjoint p.1 U := by
      clear ih hml
      change Disjoint p.1 ((fs.map Prod.fst).foldr (· ∪ ·) ∅)
      induction fs with
      | nil => simp
      | cons q fs ihf =>
        simp only [List.map_cons, List.foldr_cons, Finset.disjoint_union_right]
        exact ⟨hdisj.1 q.1 List.mem_cons_self,
          ihf ⟨fun W hW => hdisj.1 W (List.mem_cons_of_mem _ hW),
            (List.pairwise_cons.mp hdisj.2).2⟩⟩
    have htail_ml : IsMultilinearOn U (fs.map Prod.snd).prod :=
      IsMultilinearOn.list_prod hdisj.2 (fun q hq => hml q (List.mem_cons_of_mem _ hq))
    have hmul := rank_partialDerivMatrix_mul_le (Y := Y) (Z := Z)
      (hml p List.mem_cons_self) htail_ml hdisj_fold
    have hhead : (partialDerivMatrix (Y ∩ p.1) (Z ∩ p.1) p.2).rank ≤
        2 ^ min (Y ∩ p.1).card (Z ∩ p.1).card :=
      rank_partialDerivMatrix_le_two_pow_min _ _ _
    have htail := ih (Y ∩ U) (Z ∩ U) hdisj.2 (fun q hq => hml q (List.mem_cons_of_mem _ hq))
    have hmap_eq : (fs.map fun q => min ((Y ∩ U) ∩ q.1).card ((Z ∩ U) ∩ q.1).card) =
        fs.map fun q => min (Y ∩ q.1).card (Z ∩ q.1).card := by
      refine List.map_congr_left fun q hq => ?_
      have hqU : q.1 ⊆ U := subset_foldr_union (List.mem_map_of_mem hq)
      have hY : (Y ∩ U) ∩ q.1 = Y ∩ q.1 := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hqU]
      have hZ : (Z ∩ U) ∩ q.1 = Z ∩ q.1 := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hqU]
      rw [hY, hZ]
    rw [hmap_eq] at htail
    exact hmul.trans (Nat.mul_le_mul hhead htail)

/-- **Deficiency rank bound for a product of variable-disjoint multilinear polynomials**:
under a balanced partition `(Y, Z)` of `X` (`#Y = #Z = m`, `Disjoint Y Z`, `Y ∪ Z = X`), if
`u + ∑ #(V_j ∩ X) = 2 * m`, then letting
`deficiency = u + ∑ natAbsDiff #(Y ∩ V_j) #(Z ∩ V_j)`, the partial-derivative matrix rank of
`∏ g_j` is at most `2 ^ (m - deficiency / 2)`. -/
theorem rank_partialDerivMatrix_list_prod_deficiency {X Y Z : Finset σ} {m u : ℕ}
    (hYZ : Disjoint Y Z) (hYZX : Y ∪ Z = X)
    {fs : List (Finset σ × MvPolynomial σ K)}
    (hdisj : (fs.map Prod.fst).Pairwise Disjoint)
    (hml : ∀ p ∈ fs, IsMultilinearOn p.1 p.2)
    (hsum_card : u + (fs.map fun p => (p.1 ∩ X).card).sum = 2 * m) :
    (partialDerivMatrix Y Z (fs.map Prod.snd).prod).rank ≤
      2 ^ (m - (u + (fs.map fun p => natAbsDiff (Y ∩ p.1).card (Z ∩ p.1).card).sum) / 2) := by
  refine (rank_partialDerivMatrix_list_prod_le Y Z hdisj hml).trans ?_
  refine Nat.pow_le_pow_right (by omega) ?_
  have hsum_eq :
      2 * (fs.map fun p => min (Y ∩ p.1).card (Z ∩ p.1).card).sum +
        (fs.map fun p => natAbsDiff (Y ∩ p.1).card (Z ∩ p.1).card).sum =
        (fs.map fun p => (p.1 ∩ X).card).sum := by
    clear hdisj hml hsum_card
    induction fs with
    | nil => simp
    | cons p fs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hcard : (Y ∩ p.1).card + (Z ∩ p.1).card = (p.1 ∩ X).card := by
        rw [← Finset.card_union_of_disjoint
            (hYZ.mono Finset.inter_subset_left Finset.inter_subset_left),
          ← Finset.union_inter_distrib_right, hYZX, Finset.inter_comm]
      have h2 := two_mul_min_add_natAbsDiff (Y ∩ p.1).card (Z ∩ p.1).card
      omega
  omega

/-- The **pairing polynomial** `∏ y : Y, (1 + X y * X (π y))` associated with a bijection
`π : Y ≃ Z` between disjoint variable sets `Y` and `Z`. -/
noncomputable def pairingPoly {R : Type*} [CommSemiring R] (Y Z : Finset σ) (π : Y ≃ Z) :
    MvPolynomial σ R :=
  ∏ y : Y, (1 + MvPolynomial.X y.1 * MvPolynomial.X (π y).1)

/-- The pairing polynomial is multilinear on `Y ∪ Z`. -/
theorem isMultilinearOn_pairingPoly {R : Type*} [CommSemiring R] {Y Z : Finset σ}
    (hYZ : Disjoint Y Z) (π : Y ≃ Z) :
    IsMultilinearOn (Y ∪ Z) (pairingPoly Y Z π : MvPolynomial σ R) := by
  have hdisj : ((Finset.univ : Finset Y) : Set Y).PairwiseDisjoint
      (fun y : Y => ({y.1, (π y).1} : Finset σ)) := by
    intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hne (Subtype.ext h)
    · exact Finset.disjoint_left.mp hYZ y₁.2 (h ▸ (π y₂).2)
    · exact Finset.disjoint_right.mp hYZ (π y₁).2 (h.symm ▸ y₂.2)
    · exact hne (π.injective (Subtype.ext h))
  have hsub : (Finset.univ : Finset Y).biUnion (fun y : Y => ({y.1, (π y).1} : Finset σ)) ⊆
      Y ∪ Z := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨y, _, hxy⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy with rfl | rfl
    · exact Finset.mem_union_left Z y.2
    · exact Finset.mem_union_right Y (π y).2
  refine (IsMultilinearOn.prod hdisj fun y _ => ?_).mono hsub
  have hneq : y.1 ≠ (π y).1 := fun h =>
    Finset.disjoint_left.mp hYZ y.2 (h ▸ (π y).2)
  have hmul : IsMultilinearOn ({y.1, (π y).1} : Finset σ)
      (MvPolynomial.X y.1 * MvPolynomial.X (π y).1 : MvPolynomial σ R) := by
    have hunion : ({y.1} : Finset σ) ∪ {(π y).1} = {y.1, (π y).1} := by
      ext x; simp
    rw [← hunion]
    exact (isMultilinearOn_X (Finset.mem_singleton_self y.1)).mul
      (isMultilinearOn_X (Finset.mem_singleton_self (π y).1))
      (Finset.disjoint_singleton.mpr hneq)
  exact (isMultilinearOn_one _).add hmul

/-- Expansion of `pairingPoly` into the sum of its `2 ^ #Y` matched monomials. -/
theorem pairingPoly_eq_sum {R : Type*} [CommSemiring R] {Y Z : Finset σ} (hYZ : Disjoint Y Z)
    (π : Y ≃ Z) :
    (pairingPoly Y Z π : MvPolynomial σ R) =
      ∑ S : Finset Y, MvPolynomial.monomial
        (multilinearMonomial (S.image Subtype.val ∪ S.image (fun y => (π y).1))) 1 := by
  have hcomm : (pairingPoly Y Z π : MvPolynomial σ R) =
      ∏ y : Y, (MvPolynomial.X y.1 * MvPolynomial.X (π y).1 + 1) :=
    Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [hcomm, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const_one, mul_one]
  have hdisj_img : Disjoint (S.image Subtype.val) (S.image fun y => (π y).1) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨y₂, _, h⟩
    exact Finset.disjoint_left.mp hYZ y₁.2 (h ▸ (π y₂).2)
  rw [multilinearMonomial_union hdisj_img]
  have hprod_eq : ∏ y ∈ S, (MvPolynomial.X y.1 * MvPolynomial.X (π y).1 : MvPolynomial σ R) =
      (∏ y ∈ S, MvPolynomial.X y.1) * (∏ y ∈ S, MvPolynomial.X (π y).1) :=
    Finset.prod_mul_distrib
  rw [hprod_eq]
  have hXprod : ∀ (T : Finset σ),
      (∏ x ∈ T, (MvPolynomial.X x : MvPolynomial σ R)) =
        MvPolynomial.monomial (multilinearMonomial T) 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      have hexp : Finsupp.single a 1 + multilinearMonomial T =
          multilinearMonomial (insert a T) := by
        ext x
        by_cases hx : x = a
        · subst hx; simp [ha]
        · simp [hx]
      rw [hexp]
  have h1 : (∏ y ∈ S, (MvPolynomial.X y.1 : MvPolynomial σ R)) =
      MvPolynomial.monomial (multilinearMonomial (S.image Subtype.val)) 1 := by
    rw [← hXprod, Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
  have h2 : (∏ y ∈ S, (MvPolynomial.X (π y).1 : MvPolynomial σ R)) =
      MvPolynomial.monomial (multilinearMonomial (S.image fun y => (π y).1)) 1 := by
    rw [← hXprod, Finset.prod_image (fun _ _ _ _ h => π.injective (Subtype.ext h))]
  rw [h1, h2, MvPolynomial.monomial_mul_monomial, one_mul]

/-- The bijection `SubsetOf Y ≃ SubsetOf Z` induced by a bijection `π : Y ≃ Z`. -/
def subsetEquivOfEquiv {Y Z : Finset σ} (π : Y ≃ Z) : SubsetOf Y ≃ SubsetOf Z where
  toFun A := ⟨(Y.attach.filter fun y => y.1 ∈ A.1).image (fun y => (π y).1),
    Finset.mem_powerset.mpr fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
      exact (π y).2⟩
  invFun B := ⟨(Z.attach.filter fun z => z.1 ∈ B.1).image (fun z => (π.symm z).1),
    Finset.mem_powerset.mpr fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
      exact (π.symm z).2⟩
  left_inv A := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨z, ⟨y, hyA, hyz⟩, hzx⟩
      have hzy : z = π y := Subtype.ext hyz.symm
      rw [hzy, Equiv.symm_apply_apply] at hzx
      exact hzx ▸ hyA
    · intro hxA
      refine ⟨π ⟨x, A.subset hxA⟩, ⟨⟨x, A.subset hxA⟩, hxA, rfl⟩, ?_⟩
      simp
  right_inv B := by
    apply Subtype.ext
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨y, ⟨w, hwB, hwy⟩, hyz⟩
      have hyw : y = π.symm w := Subtype.ext hwy.symm
      rw [hyw, Equiv.apply_symm_apply] at hyz
      exact hyz ▸ hwB
    · intro hzB
      refine ⟨π.symm ⟨z, B.subset hzB⟩, ⟨⟨z, B.subset hzB⟩, hzB, rfl⟩, ?_⟩
      simp

/-- **Full-rank pairing theorem**: for any disjoint `Y, Z` and any bijection `π : Y ≃ Z`, the
partial-derivative matrix of `pairingPoly Y Z π` is a permutation of the identity matrix and
therefore has full rank `2 ^ #Y` over every field `K`. -/
theorem rank_partialDerivMatrix_pairingPoly {Y Z : Finset σ} (hYZ : Disjoint Y Z) (π : Y ≃ Z) :
    (partialDerivMatrix Y Z (pairingPoly Y Z π : MvPolynomial σ K)).rank = 2 ^ Y.card := by
  let e := subsetEquivOfEquiv π
  have hmat : partialDerivMatrix Y Z (pairingPoly Y Z π : MvPolynomial σ K) =
      (1 : Matrix (SubsetOf Z) (SubsetOf Z) K).submatrix e id := by
    ext A B
    rw [partialDerivMatrix_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      pairingPoly_eq_sum hYZ π, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    let S₀ : Finset Y := Y.attach.filter fun y => y.1 ∈ A.1
    have hS₀_img : S₀.image Subtype.val = A.1 := by
      ext x
      simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, A.subset hx⟩, hx, rfl⟩⟩
    have hS₀_e : S₀.image (fun y => (π y).1) = (e A).1 := rfl
    by_cases heq : e A = B
    · rw [ite_eq_left heq, Finset.sum_eq_single S₀]
      · rw [hS₀_img, hS₀_e, heq, ite_eq_left rfl]
      · intro S _ hne
        refine ite_eq_right fun hm => hne ?_
        have hset := multilinearMonomial_injective hm
        have hAeq : S.image Subtype.val = A.1 := by
          have h1 := congrArg (· ∩ Y) hset
          have hSZ : Disjoint (S.image fun y => (π y).1) Y := by
            rw [Finset.disjoint_left]
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
            exact Finset.disjoint_right.mp hYZ (π y).2
          have hBY : Disjoint B.1 Y := hYZ.symm.mono_left B.subset
          simp only [Finset.union_inter_distrib_right,
            Finset.disjoint_iff_inter_eq_empty.mp hSZ,
            Finset.disjoint_iff_inter_eq_empty.mp hBY, Finset.union_empty] at h1
          have hSY : S.image Subtype.val ⊆ Y := fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
          rwa [Finset.inter_eq_left.mpr hSY, Finset.inter_eq_left.mpr A.subset] at h1
        ext y
        simp only [S₀, Finset.mem_filter, Finset.mem_attach, true_and, ← hAeq, Finset.mem_image]
        exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨y', hy', h⟩ => Subtype.ext h ▸ hy'⟩
      · intro hnot
        exact absurd (Finset.mem_univ S₀) hnot
    · rw [ite_eq_right heq]
      refine Finset.sum_eq_zero fun S _ => ite_eq_right fun hm => heq ?_
      have hset := multilinearMonomial_injective hm
      have hAeq : S.image Subtype.val = A.1 := by
        have h1 := congrArg (· ∩ Y) hset
        have hSZ : Disjoint (S.image fun y => (π y).1) Y := by
          rw [Finset.disjoint_left]
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
          exact Finset.disjoint_right.mp hYZ (π y).2
        have hBY : Disjoint B.1 Y := hYZ.symm.mono_left B.subset
        simp only [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp hSZ,
          Finset.disjoint_iff_inter_eq_empty.mp hBY, Finset.union_empty] at h1
        have hSY : S.image Subtype.val ⊆ Y := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
        rwa [Finset.inter_eq_left.mpr hSY, Finset.inter_eq_left.mpr A.subset] at h1
      have hSeq : S = S₀ := by
        ext y
        simp only [S₀, Finset.mem_filter, Finset.mem_attach, true_and, ← hAeq, Finset.mem_image]
        exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨y', hy', h⟩ => Subtype.ext h ▸ hy'⟩
      subst hSeq
      have h1 := congrArg (· ∩ Z) hset
      have hAY : Disjoint A.1 Z := hYZ.mono_left A.subset
      have hS₀Y : Disjoint (S₀.image Subtype.val) Z := hS₀_img ▸ hAY
      simp only [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp hS₀Y,
        Finset.disjoint_iff_inter_eq_empty.mp hAY, Finset.empty_union] at h1
      rw [hS₀_e, Finset.inter_eq_left.mpr (e A).subset, Finset.inter_eq_left.mpr B.subset] at h1
      exact Subtype.ext h1
  rw [hmat]
  have hle : ((1 : Matrix (SubsetOf Z) (SubsetOf Z) K).submatrix e id).rank ≤
      (1 : Matrix (SubsetOf Z) (SubsetOf Z) K).rank :=
    Matrix.rank_submatrix_le _ _ _
  have hge : (1 : Matrix (SubsetOf Z) (SubsetOf Z) K).rank ≤
      ((1 : Matrix (SubsetOf Z) (SubsetOf Z) K).submatrix e id).rank := by
    have hback : (1 : Matrix (SubsetOf Z) (SubsetOf Z) K) =
        ((1 : Matrix (SubsetOf Z) (SubsetOf Z) K).submatrix e id).submatrix e.symm id := by
      ext A B
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq, id_eq]
    have hle' := Matrix.rank_submatrix_le
      ((1 : Matrix (SubsetOf Z) (SubsetOf Z) K).submatrix e id) e.symm id
    rwa [← hback] at hle'
  have hcardYZ : Z.card = Y.card :=
    (Fintype.card_coe Z).symm.trans ((Fintype.card_congr π.symm).trans (Fintype.card_coe Y))
  have h1 : (1 : Matrix (SubsetOf Z) (SubsetOf Z) K).rank = 2 ^ Z.card := by
    rw [Matrix.rank_one, card_subsetOf]
  rw [le_antisymm hle hge, h1, hcardYZ]

end RankBounds

end Cslib.Circuits.Arithmetic
