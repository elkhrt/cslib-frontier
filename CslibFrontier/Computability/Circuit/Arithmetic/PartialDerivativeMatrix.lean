module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finsupp.Indicator

/-!
# Partial Derivative Matrix and Rank Multiplicativity

This module develops the multilinear partial derivative matrix `M_{(Y, Z)}(f)` associated to a
multivariate polynomial `f` and two finite variable sets `Y` and `Z`, indexed by subsets of `Y`
and subsets of `Z`. Its entries record coefficients of multilinear monomials `Y_S Z_T`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.finsetMonom`: the multilinear monomial exponent
  assigning degree `1` to variables in a finite set `s` and `0` elsewhere.
* `CslibFrontier.Computability.Circuit.Arithmetic.partialDerivMatrix`: the `2^|Y| × 2^|Z|` partial
  derivative matrix `M_{(Y, Z)}(f)` indexed by `Y.powerset` and `Z.powerset`.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.rank_partialDerivMatrix_le_min`: trivial rank
  bound `rank(M_{(Y, Z)}(f)) ≤ 2 ^ min |Y| |Z|`.
* `CslibFrontier.Computability.Circuit.Arithmetic.rank_partialDerivMatrix_add_le`,
  `CslibFrontier.Computability.Circuit.Arithmetic.rank_partialDerivMatrix_sum_le`: subadditivity of
  partial derivative matrix rank.
* `CslibFrontier.Computability.Circuit.Arithmetic.rank_partialDerivMatrix_mul_le_one`: rank-1
  upper bound for products `p(Y) * q(Z)` on disjoint variable sets.
* `CslibFrontier.Computability.Circuit.Arithmetic.rank_partialDerivMatrix_mul`,
  `CslibFrontier.Computability.Circuit.Arithmetic.rank_partialDerivMatrix_prod`: exact
  multiplicativity of partial derivative matrix rank under products of polynomials supported on
  pairwise disjoint variable sets, via Kronecker product decomposition.
* `CslibFrontier.Computability.Circuit.Arithmetic.rank_partialDerivMatrix_prod_one_add_mul`,
  `CslibFrontier.Computability.Circuit.Arithmetic.rank_partialDerivMatrix_prod_one_add_mul_extra`:
  full rank `2 ^ m` for `∏_{i < m} (1 + y_i z_i)` and `(∏_{i < m} (1 + y_i z_i)) * (1 + y_extra)`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Function MvPolynomial
open scoped Kronecker

section FinsetMonom

variable {σ : Type*}

/-- The multilinear exponent vector assigning exponent `1` to variables in `s` and `0` elsewhere. -/
noncomputable def finsetMonom (s : Finset σ) : σ →₀ ℕ :=
  Finsupp.indicator s fun _ _ => 1

/-- Value of `finsetMonom s` at a variable `x`. -/
theorem finsetMonom_apply [DecidableEq σ] (s : Finset σ) (x : σ) :
    finsetMonom s x = if x ∈ s then 1 else 0 := by
  classical
  simp [finsetMonom, Finsupp.indicator_apply]

/-- The support of `finsetMonom s` is `s`. -/
@[simp] theorem support_finsetMonom (s : Finset σ) : (finsetMonom s).support = s := by
  classical
  ext x
  simp [finsetMonom_apply]

/-- `finsetMonom` of the empty set is `0`. -/
@[simp] theorem finsetMonom_empty : finsetMonom (∅ : Finset σ) = 0 := by
  classical
  ext x; simp [finsetMonom_apply]

/-- `finsetMonom` is injective on finite sets. -/
theorem finsetMonom_injective : Function.Injective (finsetMonom (σ := σ)) := by
  intro s t h
  have := congrArg Finsupp.support h
  simpa using this

/-- Disjoint union of sets corresponds to addition of multilinear monomial exponents. -/
theorem finsetMonom_union_of_disjoint [DecidableEq σ] {s t : Finset σ} (h : Disjoint s t) :
    finsetMonom (s ∪ t) = finsetMonom s + finsetMonom t := by
  ext x
  rw [Finsupp.add_apply, finsetMonom_apply, finsetMonom_apply, finsetMonom_apply]
  by_cases hs : x ∈ s
  · have ht : x ∉ t := Finset.disjoint_left.mp h hs
    simp [hs, ht]
  · by_cases ht : x ∈ t <;> simp [hs, ht]

/-- `finsetMonom` of a singleton `{x}` is `Finsupp.single x 1`. -/
@[simp] theorem finsetMonom_singleton (x : σ) :
    finsetMonom ({x} : Finset σ) = Finsupp.single x 1 := by
  classical
  ext y
  simp [finsetMonom_apply, Finsupp.single_apply, eq_comm]

end FinsetMonom

section PartialDerivMatrix

variable {σ K : Type*}

/-- Every variable with nonzero exponent in a monomial in `f.support` belongs to `f.vars`. -/
private theorem mem_vars_of_mem_support_apply_ne_zero [CommSemiring K] {f : MvPolynomial σ K}
    {m : σ →₀ ℕ} (hm : m ∈ f.support) {x : σ} (hx : m x ≠ 0) : x ∈ f.vars :=
  (MvPolynomial.mem_vars_iff_mem_support x).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hx⟩

/-- Variables of `X x` are contained in `{x}` (holds even over trivial semirings). -/
private theorem vars_X_subset_singleton [CommSemiring K] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ K).vars ⊆ {i} := by
  classical
  intro x hx
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset] at hx
  exact Finset.mem_singleton.mpr
    (Multiset.mem_singleton.mp (Multiset.mem_of_le (MvPolynomial.degrees_X' i) hx))

/-- Variables of a finite product of polynomials are contained in the union of their variables. -/
private theorem vars_prod_subset [CommSemiring K] [DecidableEq σ] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).vars ⊆ s.biUnion fun i => (f i).vars := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.biUnion_insert]
    exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union_right ih)

/-- **The partial derivative matrix** `M_{(Y, Z)}(f)`: rows are indexed by subsets `S ⊆ Y`,
columns by subsets `T ⊆ Z`, and entry `(S, T)` is the coefficient of `Y_S * Z_T` in `f`. -/
noncomputable def partialDerivMatrix [CommSemiring K] (Y Z : Finset σ) (f : MvPolynomial σ K) :
    Matrix ↥Y.powerset ↥Z.powerset K :=
  Matrix.of fun S T => f.coeff (finsetMonom S.1 + finsetMonom T.1)

/-- Entry evaluation of `partialDerivMatrix`. -/
@[simp] theorem partialDerivMatrix_apply [CommSemiring K] (Y Z : Finset σ) (f : MvPolynomial σ K)
    (S : ↥Y.powerset) (T : ↥Z.powerset) :
    partialDerivMatrix Y Z f S T = f.coeff (finsetMonom S.1 + finsetMonom T.1) := by
  rfl

/-- The partial derivative matrix of `0` is `0`. -/
@[simp] theorem partialDerivMatrix_zero [CommSemiring K] (Y Z : Finset σ) :
    partialDerivMatrix Y Z (0 : MvPolynomial σ K) = 0 := by
  ext; simp

/-- The partial derivative matrix is additive in the polynomial. -/
theorem partialDerivMatrix_add [CommSemiring K] (Y Z : Finset σ) (f g : MvPolynomial σ K) :
    partialDerivMatrix Y Z (f + g) = partialDerivMatrix Y Z f + partialDerivMatrix Y Z g := by
  ext; simp

/-- The partial derivative matrix commutes with scalar multiplication. -/
theorem partialDerivMatrix_smul [CommSemiring K] (Y Z : Finset σ) (c : K) (f : MvPolynomial σ K) :
    partialDerivMatrix Y Z (c • f) = c • partialDerivMatrix Y Z f := by
  ext; simp

/-- The partial derivative matrix commutes with finite sums. -/
theorem partialDerivMatrix_sum [CommSemiring K] {ι : Type*} (Y Z : Finset σ) (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    partialDerivMatrix Y Z (∑ i ∈ s, f i) = ∑ i ∈ s, partialDerivMatrix Y Z (f i) := by
  ext S T
  simp [Matrix.sum_apply]

/-- Number of rows of `partialDerivMatrix Y Z f` is `2 ^ Y.card`. -/
theorem card_powerset_coe (A : Finset σ) : Fintype.card ↥A.powerset = 2 ^ A.card := by
  rw [Fintype.card_coe, Finset.card_powerset]

/-- Trivial rank upper bound: `rank (M_{(Y, Z)}(f)) ≤ 2 ^ min |Y| |Z|`. -/
theorem rank_partialDerivMatrix_le_min [Field K] (Y Z : Finset σ) (f : MvPolynomial σ K) :
    (partialDerivMatrix Y Z f).rank ≤ 2 ^ min Y.card Z.card := by
  rcases le_total Y.card Z.card with h | h
  · rw [min_eq_left h, ← card_powerset_coe Y]
    exact Matrix.rank_le_card_height _
  · rw [min_eq_right h, ← card_powerset_coe Z]
    exact Matrix.rank_le_card_width _

/-- Subadditivity of partial derivative matrix rank. -/
theorem rank_partialDerivMatrix_add_le [Field K] (Y Z : Finset σ) (f g : MvPolynomial σ K) :
    (partialDerivMatrix Y Z (f + g)).rank ≤
      (partialDerivMatrix Y Z f).rank + (partialDerivMatrix Y Z g).rank := by
  rw [partialDerivMatrix_add]
  exact Matrix.rank_add_le _ _

/-- Finite-sum subadditivity of partial derivative matrix rank. -/
theorem rank_partialDerivMatrix_sum_le [Field K] {ι : Type*} (Y Z : Finset σ) (s : Finset ι)
    (f : ι → MvPolynomial σ K) :
    (partialDerivMatrix Y Z (∑ i ∈ s, f i)).rank ≤
      ∑ i ∈ s, (partialDerivMatrix Y Z (f i)).rank := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_partialDerivMatrix_add_le Y Z _ _).trans (Nat.add_le_add_left ih _)

/-- Coefficient factorization for a product of polynomials supported on disjoint sets `S₁`, `S₂`. -/
theorem coeff_mul_finsetMonom_disjoint [CommSemiring K] [DecidableEq σ]
    {S₁ S₂ A B : Finset σ} {f g : MvPolynomial σ K}
    (hf : f.vars ⊆ S₁) (hg : g.vars ⊆ S₂) (hS : Disjoint S₁ S₂)
    (hA : A ⊆ S₁ ∪ S₂) (hB : B ⊆ S₁ ∪ S₂) :
    (f * g).coeff (finsetMonom A + finsetMonom B) =
      f.coeff (finsetMonom (A ∩ S₁) + finsetMonom (B ∩ S₁)) *
        g.coeff (finsetMonom (A ∩ S₂) + finsetMonom (B ∩ S₂)) := by
  classical
  let m₁ : σ →₀ ℕ := finsetMonom (A ∩ S₁) + finsetMonom (B ∩ S₁)
  let m₂ : σ →₀ ℕ := finsetMonom (A ∩ S₂) + finsetMonom (B ∩ S₂)
  have hm_eq : m₁ + m₂ = finsetMonom A + finsetMonom B := by
    ext x
    simp only [m₁, m₂, Finsupp.add_apply, finsetMonom_apply, Finset.mem_inter]
    by_cases h1 : x ∈ S₁
    · have h2 : x ∉ S₂ := Finset.disjoint_left.mp hS h1
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [h1, h2, ha, hb]
    · by_cases h2 : x ∈ S₂
      · by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [h1, h2, ha, hb]
      · have ha : x ∉ A := fun hx => (Finset.mem_union.mp (hA hx)).elim h1 h2
        have hb : x ∉ B := fun hx => (Finset.mem_union.mp (hB hx)).elim h1 h2
        simp [h1, h2, ha, hb]
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (m₁, m₂)]
  · intro p hp hpne
    by_cases hfp : f.coeff p.1 = 0
    · simp [hfp]
    · by_cases hgp : g.coeff p.2 = 0
      · simp [hgp]
      · exfalso
        have hp_add : p.1 + p.2 = m₁ + m₂ := by
          rw [hm_eq]
          exact Finset.mem_antidiagonal.mp hp
        have hsupp1 : p.1.support ⊆ S₁ := fun x hx =>
          hf (mem_vars_of_mem_support_apply_ne_zero (mem_support_iff.mpr hfp)
            (Finsupp.mem_support_iff.mp hx))
        have hsupp2 : p.2.support ⊆ S₂ := fun x hx =>
          hg (mem_vars_of_mem_support_apply_ne_zero (mem_support_iff.mpr hgp)
            (Finsupp.mem_support_iff.mp hx))
        have hp1 : p.1 = m₁ := by
          ext x
          have hval := DFunLike.congr_fun hp_add x
          simp only [Finsupp.add_apply] at hval
          by_cases hx1 : x ∈ S₁
          · have hx2 : x ∉ S₂ := Finset.disjoint_left.mp hS hx1
            have hp2z : p.2 x = 0 := by
              by_contra hne
              exact hx2 (hsupp2 (Finsupp.mem_support_iff.mpr hne))
            have hm2z : m₂ x = 0 := by
              simp [m₂, finsetMonom_apply, hx2]
            omega
          · have hp1z : p.1 x = 0 := by
              by_contra hne
              exact hx1 (hsupp1 (Finsupp.mem_support_iff.mpr hne))
            have hm1z : m₁ x = 0 := by
              simp [m₁, finsetMonom_apply, hx1]
            omega
        have hp2 : p.2 = m₂ := by
          ext x
          have hval := DFunLike.congr_fun hp_add x
          simp only [Finsupp.add_apply, hp1] at hval
          omega
        exact hpne (Prod.ext hp1 hp2)
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr hm_eq) hnot

/-- A product `p(Y) * q(Z)` has partial derivative matrix of rank at most `1`. -/
theorem rank_partialDerivMatrix_mul_le_one [Field K] {Y Z : Finset σ} (hYZ : Disjoint Y Z)
    {p q : MvPolynomial σ K} (hp : p.vars ⊆ Y) (hq : q.vars ⊆ Z) :
    (partialDerivMatrix Y Z (p * q)).rank ≤ 1 := by
  classical
  have houter : partialDerivMatrix Y Z (p * q) =
      Matrix.vecMulVec (fun S : ↥Y.powerset => p.coeff (finsetMonom S.1))
        (fun T : ↥Z.powerset => q.coeff (finsetMonom T.1)) := by
    ext S T
    have hSY : S.1 ⊆ Y := Finset.mem_powerset.mp S.2
    have hTZ : T.1 ⊆ Z := Finset.mem_powerset.mp T.2
    rw [partialDerivMatrix_apply, Matrix.vecMulVec_apply]
    rw [coeff_mul_finsetMonom_disjoint hp hq hYZ
      (hSY.trans Finset.subset_union_left) (hTZ.trans Finset.subset_union_right)]
    have hS1 : S.1 ∩ Y = S.1 := Finset.inter_eq_left.mpr hSY
    have hT1 : T.1 ∩ Y = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (Disjoint.mono_left hTZ hYZ.symm)
    have hS2 : S.1 ∩ Z = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
      (Disjoint.mono_left hSY hYZ)
    have hT2 : T.1 ∩ Z = T.1 := Finset.inter_eq_left.mpr hTZ
    simp [hS1, hT1, hS2, hT2]
  rw [houter]
  exact Matrix.rank_vecMulVec_le _ _

/-- Canonical bijection splitting subsets of `A ⊆ S₁ ∪ S₂` (with `S₁, S₂` disjoint) into pairs of
subsets of `A ∩ S₁` and `A ∩ S₂`. -/
private def powersetSplitEquiv [DecidableEq σ] {A S₁ S₂ : Finset σ}
    (hS : Disjoint S₁ S₂) (hA : A ⊆ S₁ ∪ S₂) :
    ↥A.powerset ≃ ↥(A ∩ S₁).powerset × ↥(A ∩ S₂).powerset where
  toFun P :=
    (⟨P.1 ∩ S₁, Finset.mem_powerset.mpr
        (Finset.inter_subset_inter_right (Finset.mem_powerset.mp P.2))⟩,
     ⟨P.1 ∩ S₂, Finset.mem_powerset.mpr
        (Finset.inter_subset_inter_right (Finset.mem_powerset.mp P.2))⟩)
  invFun Q :=
    ⟨Q.1.1 ∪ Q.2.1, Finset.mem_powerset.mpr (Finset.union_subset
      ((Finset.mem_powerset.mp Q.1.2).trans Finset.inter_subset_left)
      ((Finset.mem_powerset.mp Q.2.2).trans Finset.inter_subset_left))⟩
  left_inv P := by
    apply Subtype.ext
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases Finset.mem_union.mp (hA (Finset.mem_powerset.mp P.2 hx)) with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
  right_inv Q := by
    have hq1 : Q.1.1 ⊆ S₁ := (Finset.mem_powerset.mp Q.1.2).trans Finset.inter_subset_right
    have hq2 : Q.2.1 ⊆ S₂ := (Finset.mem_powerset.mp Q.2.2).trans Finset.inter_subset_right
    apply Prod.ext <;> apply Subtype.ext <;> ext x <;>
      simp only [Finset.mem_inter, Finset.mem_union]
    · constructor
      · rintro ⟨hx1 | hx2, hxs1⟩
        · exact hx1
        · exact absurd hxs1 (Finset.disjoint_right.mp hS (hq2 hx2))
      · intro hx1; exact ⟨Or.inl hx1, hq1 hx1⟩
    · constructor
      · rintro ⟨hx1 | hx2, hxs2⟩
        · exact absurd hxs2 (Finset.disjoint_left.mp hS (hq1 hx1))
        · exact hx2
      · intro hx2; exact ⟨Or.inr hx2, hq2 hx2⟩

/-- Reindexing a matrix by row and column bijections preserves matrix rank. -/
private theorem rank_submatrix_equiv [Field K] {m₁ m₂ n₁ n₂ : Type*}
    [Fintype n₁] [Fintype n₂] (A : Matrix m₁ n₁ K) (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le A e₁ e₂) ?_
  have hback : A = (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by
    ext i j; simp
  conv_lhs => rw [hback]
  exact Matrix.rank_submatrix_le (A.submatrix e₁ e₂) e₁.symm e₂.symm

/-- Multiplicativity of partial derivative matrix rank under products on disjoint variable sets:
for polynomials `f` supported on `S₁` and `g` supported on `S₂` with `Disjoint S₁ S₂` and
`Y ∪ Z ⊆ S₁ ∪ S₂`, the partial derivative matrix of `f * g` is a Kronecker product, so
`rank(M_{(Y,Z)}(f * g)) = rank(M_{(Y ∩ S₁, Z ∩ S₁)}(f)) * rank(M_{(Y ∩ S₂, Z ∩ S₂)}(g))`. -/
theorem rank_partialDerivMatrix_mul [Field K] [DecidableEq σ]
    {Y Z S₁ S₂ : Finset σ} {f g : MvPolynomial σ K}
    (hf : f.vars ⊆ S₁) (hg : g.vars ⊆ S₂) (hS : Disjoint S₁ S₂)
    (hY : Y ⊆ S₁ ∪ S₂) (hZ : Z ⊆ S₁ ∪ S₂) :
    (partialDerivMatrix Y Z (f * g)).rank =
      (partialDerivMatrix (Y ∩ S₁) (Z ∩ S₁) f).rank *
        (partialDerivMatrix (Y ∩ S₂) (Z ∩ S₂) g).rank := by
  have hmat : partialDerivMatrix Y Z (f * g) =
      (partialDerivMatrix (Y ∩ S₁) (Z ∩ S₁) f ⊗ₖ partialDerivMatrix (Y ∩ S₂) (Z ∩ S₂) g).submatrix
        (powersetSplitEquiv hS hY) (powersetSplitEquiv hS hZ) := by
    ext S T
    simp only [partialDerivMatrix_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
      powersetSplitEquiv, Equiv.coe_fn_mk]
    exact coeff_mul_finsetMonom_disjoint hf hg hS
      ((Finset.mem_powerset.mp S.2).trans hY) ((Finset.mem_powerset.mp T.2).trans hZ)
  rw [hmat, rank_submatrix_equiv, Matrix.rank_kronecker]

/-- Multiplicativity of partial derivative matrix rank over finite products: for a product
`∏ i ∈ s, f i` with `f i` supported on pairwise disjoint sets `X i` covering `Y ∪ Z`,
`rank(M_{(Y, Z)}(∏ i ∈ s, f i)) = ∏ i ∈ s, rank(M_{(Y ∩ X i, Z ∩ X i)}(f i))`. -/
theorem rank_partialDerivMatrix_prod [Field K] [DecidableEq σ] {ι : Type*}
    (s : Finset ι) {Y Z : Finset σ} {X : ι → Finset σ} {f : ι → MvPolynomial σ K}
    (hdisj : (s : Set ι).Pairwise (Disjoint on X))
    (hvars : ∀ i ∈ s, (f i).vars ⊆ X i)
    (hY : Y ⊆ s.biUnion X) (hZ : Z ⊆ s.biUnion X) :
    (partialDerivMatrix Y Z (∏ i ∈ s, f i)).rank =
      ∏ i ∈ s, (partialDerivMatrix (Y ∩ X i) (Z ∩ X i) (f i)).rank := by
  classical
  induction s using Finset.induction generalizing Y Z with
  | empty =>
    have hY0 : Y = ∅ := Finset.subset_empty.mp (by simpa using hY)
    have hZ0 : Z = ∅ := Finset.subset_empty.mp (by simpa using hZ)
    subst hY0; subst hZ0
    have hmat : partialDerivMatrix (∅ : Finset σ) (∅ : Finset σ) (1 : MvPolynomial σ K) = 1 := by
      ext S T
      have hS : S = ⟨∅, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩ :=
        Subtype.ext (Finset.subset_empty.mp (Finset.mem_powerset.mp S.2))
      have hT : T = ⟨∅, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩ :=
        Subtype.ext (Finset.subset_empty.mp (Finset.mem_powerset.mp T.2))
      subst hS; subst hT
      rw [partialDerivMatrix_apply, finsetMonom_empty, add_zero, Matrix.one_apply_eq, coeff_one]
      simp
    rw [Finset.prod_empty, Finset.prod_empty, hmat, Matrix.rank_one, card_powerset_coe]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hS : Disjoint (X a) (s.biUnion X) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hY' : Y ⊆ X a ∪ s.biUnion X := by rwa [Finset.biUnion_insert] at hY
    have hZ' : Z ⊆ X a ∪ s.biUnion X := by rwa [Finset.biUnion_insert] at hZ
    have hvars_rest : (∏ i ∈ s, f i).vars ⊆ s.biUnion X :=
      (vars_prod_subset s f).trans
        (Finset.biUnion_mono fun i hi => hvars i (Finset.mem_insert_of_mem hi))
    rw [rank_partialDerivMatrix_mul (hvars a (Finset.mem_insert_self a s)) hvars_rest hS hY' hZ']
    congr 1
    rw [ih (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
      (fun i hi => hvars i (Finset.mem_insert_of_mem hi))
      Finset.inter_subset_right Finset.inter_subset_right]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hsub : X i ⊆ s.biUnion X := Finset.subset_biUnion_of_mem X hi
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub,
      Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]

/-! ### Full rank of `∏_{i < m} (1 + y_i z_i)` and `(∏_{i < m} (1 + y_i z_i)) * (1 + y_m)` -/

/-- The partial derivative matrix of `1 + X y * X z` on `({y}, {z})` is the `2 × 2` identity
matrix, hence has rank `2`. -/
theorem rank_partialDerivMatrix_one_add_mul [Field K] {y z : σ} (hyz : y ≠ z) :
    (partialDerivMatrix {y} {z} (1 + X y * X z : MvPolynomial σ K)).rank = 2 := by
  classical
  let e : ↥({y} : Finset σ).powerset ≃ ↥({z} : Finset σ).powerset :=
    { toFun := fun S => ⟨if y ∈ S.1 then {z} else ∅, by
        split_ifs <;> simp⟩
      invFun := fun T => ⟨if z ∈ T.1 then {y} else ∅, by
        split_ifs <;> simp⟩
      left_inv := fun S => by
        apply Subtype.ext
        have hS := Finset.mem_powerset.mp S.2
        rcases Finset.subset_singleton_iff.mp hS with h | h <;> simp [h]
      right_inv := fun T => by
        apply Subtype.ext
        have hT := Finset.mem_powerset.mp T.2
        rcases Finset.subset_singleton_iff.mp hT with h | h <;> simp [h] }
  have hmat : (partialDerivMatrix {y} {z} (1 + X y * X z : MvPolynomial σ K)).submatrix id e =
      (1 : Matrix ↥({y} : Finset σ).powerset ↥({y} : Finset σ).powerset K) := by
    ext S₁ S₂
    have h1 := Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp S₁.2)
    have h2 := Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp S₂.2)
    have hmul : (X y * X z : MvPolynomial σ K) =
        monomial (Finsupp.single y 1 + Finsupp.single z 1) 1 := by
      rw [X, X, monomial_mul_monomial, one_mul]
    simp only [Matrix.submatrix_apply, id_eq, partialDerivMatrix_apply, Matrix.one_apply, hmul]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one, coeff_monomial]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have heq : S₁ = S₂ := Subtype.ext (h1.trans h2.symm)
      have hne0 : Finsupp.single y 1 + Finsupp.single z 1 ≠ 0 := by
        intro h
        have := DFunLike.congr_fun h y
        simp at this
      simp [e, h2, heq, hne0]
    · have hne : S₁ ≠ S₂ := fun h => by
        have := congrArg Subtype.val h
        rw [h1, h2] at this
        exact (Finset.singleton_ne_empty y).symm this
      have hne0 : (0 : σ →₀ ℕ) ≠ Finsupp.single z 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      have hne1 : Finsupp.single y 1 + Finsupp.single z 1 ≠ Finsupp.single z 1 := by
        intro h
        have := DFunLike.congr_fun h y
        simp [hyz] at this
      simp [e, h1, h2, hne, hne0, hne1]
    · have hne : S₁ ≠ S₂ := fun h => by
        have := congrArg Subtype.val h
        rw [h1, h2] at this
        exact Finset.singleton_ne_empty y this
      have hne0 : (0 : σ →₀ ℕ) ≠ Finsupp.single y 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      have hne1 : Finsupp.single y 1 + Finsupp.single z 1 ≠ Finsupp.single y 1 := by
        intro h
        have := DFunLike.congr_fun h z
        simp [hyz.symm] at this
      simp [e, h1, h2, hne, hne0, hne1]
    · have heq : S₁ = S₂ := Subtype.ext (h1.trans h2.symm)
      have hne0 : (0 : σ →₀ ℕ) ≠ Finsupp.single y 1 + Finsupp.single z 1 := by
        intro h
        have := DFunLike.congr_fun h y
        simp at this
        omega
      simp [e, h2, heq, hne0]
  have hr := rank_submatrix_equiv (partialDerivMatrix {y} {z} (1 + X y * X z : MvPolynomial σ K))
    (Equiv.refl _) e
  change ((partialDerivMatrix {y} {z} (1 + X y * X z : MvPolynomial σ K)).submatrix id e).rank =
    _ at hr
  rw [hmat, Matrix.rank_one, card_powerset_coe, Finset.card_singleton] at hr
  exact hr.symm

/-- The partial derivative matrix of `1 + X y` on `({y}, ∅)` has rank `1`. -/
theorem rank_partialDerivMatrix_one_add_X [Field K] (y : σ) :
    (partialDerivMatrix {y} ∅ (1 + X y : MvPolynomial σ K)).rank = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · exact (rank_partialDerivMatrix_le_min {y} ∅ _).trans (by simp)
  · by_contra hlt
    have h0 : (partialDerivMatrix {y} ∅ (1 + X y : MvPolynomial σ K)).rank = 0 := by omega
    rw [Matrix.rank_eq_zero_iff] at h0
    have hentry := congrFun (congrFun h0 ⟨∅, by simp⟩) ⟨∅, by simp⟩
    simp only [partialDerivMatrix_apply, finsetMonom_empty, add_zero, Matrix.zero_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one, coeff_X] at hentry
    have hne : (Finsupp.single y 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    simp [hne] at hentry

/-- For `m` pairs of distinct variables `(y i, z i)`, `∏ i : Fin m, (1 + X (y i) * X (z i))`
has partial derivative matrix of full rank `2 ^ m`. -/
theorem rank_partialDerivMatrix_prod_one_add_mul [Field K] [DecidableEq σ] {m : ℕ}
    (y z : Fin m → σ) (hy : Function.Injective y) (hz : Function.Injective z)
    (hyz : ∀ i j, y i ≠ z j) :
    (partialDerivMatrix (Finset.univ.image y) (Finset.univ.image z)
      (∏ i : Fin m, (1 + X (y i) * X (z i) : MvPolynomial σ K))).rank = 2 ^ m := by
  let B : Fin m → Finset σ := fun i => {y i, z i}
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise (Disjoint on B) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hij (hy h)
    · exact hyz i j h
    · exact hyz j i h.symm
    · exact hij (hz h)
  have hvars : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (1 + X (y i) * X (z i) : MvPolynomial σ K).vars ⊆ B i := by
    intro i _
    refine (vars_add_subset _ _).trans (Finset.union_subset (by simp) ?_)
    refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · exact (vars_X_subset_singleton _).trans (by simp [B])
    · exact (vars_X_subset_singleton _).trans (by simp [B])
  have hY : Finset.univ.image y ⊆ Finset.univ.biUnion B := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [B]⟩
  have hZ : Finset.univ.image z ⊆ Finset.univ.biUnion B := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [B]⟩
  rw [rank_partialDerivMatrix_prod Finset.univ hdisj hvars hY hZ]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (partialDerivMatrix (Finset.univ.image y ∩ B i) (Finset.univ.image z ∩ B i)
        (1 + X (y i) * X (z i) : MvPolynomial σ K)).rank = 2 := by
    intro i _
    have hYi : Finset.univ.image y ∩ B i = {y i} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, B,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨⟨j, hj⟩, hv⟩ => hv.elim id (fun h => absurd (hj.trans h) (hyz j i)),
        fun h => ⟨⟨i, h.symm⟩, Or.inl h⟩⟩
    have hZi : Finset.univ.image z ∩ B i = {z i} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, B,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨⟨j, hj⟩, hv⟩ => hv.elim (fun h => absurd (hj.trans h).symm (hyz i j)) id,
        fun h => ⟨⟨i, h.symm⟩, Or.inr h⟩⟩
    rw [hYi, hZi]
    exact rank_partialDerivMatrix_one_add_mul (hyz i i)
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Odd-size variant: `(∏ i : Fin m, (1 + X (y i) * X (z i))) * (1 + X yExtra)` on
`(Y ∪ {yExtra}, Z)` has full rank `2 ^ m`. -/
theorem rank_partialDerivMatrix_prod_one_add_mul_extra [Field K] [DecidableEq σ] {m : ℕ}
    (y z : Fin m → σ) (yExtra : σ) (hy : Function.Injective y) (hz : Function.Injective z)
    (hyz : ∀ i j, y i ≠ z j) (hyE : ∀ i, y i ≠ yExtra) (hzE : ∀ i, z i ≠ yExtra) :
    (partialDerivMatrix (insert yExtra (Finset.univ.image y)) (Finset.univ.image z)
      ((∏ i : Fin m, (1 + X (y i) * X (z i) : MvPolynomial σ K)) * (1 + X yExtra))).rank =
      2 ^ m := by
  let S₁ : Finset σ := Finset.univ.image y ∪ Finset.univ.image z
  let S₂ : Finset σ := {yExtra}
  have hS : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_singleton_right]
    simp only [S₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      not_or, not_exists]
    exact ⟨hyE, hzE⟩
  have hf1 : (∏ i : Fin m, (1 + X (y i) * X (z i) : MvPolynomial σ K)).vars ⊆ S₁ := by
    refine (vars_prod_subset _ _).trans (Finset.biUnion_subset.mpr fun i _ => ?_)
    refine (vars_add_subset _ _).trans (Finset.union_subset (by simp) ?_)
    refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
    · exact (vars_X_subset_singleton _).trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    · exact (vars_X_subset_singleton _).trans (Finset.singleton_subset_iff.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hf2 : (1 + X yExtra : MvPolynomial σ K).vars ⊆ S₂ :=
    (vars_add_subset _ _).trans (Finset.union_subset (by simp) (vars_X_subset_singleton _))
  have hY : insert yExtra (Finset.univ.image y) ⊆ S₁ ∪ S₂ := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv')
  have hZ : Finset.univ.image z ⊆ S₁ ∪ S₂ := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  rw [rank_partialDerivMatrix_mul hf1 hf2 hS hY hZ]
  have hY1 : insert yExtra (Finset.univ.image y) ∩ S₁ = Finset.univ.image y := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, S₁, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | ⟨i, rfl⟩, ⟨j, hj⟩ | ⟨j, hj⟩⟩
      · exact absurd hj (hyE j)
      · exact absurd hj (hzE j)
      · exact ⟨i, rfl⟩
      · exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Or.inr ⟨i, rfl⟩, Or.inl ⟨i, rfl⟩⟩
  have hZ1 : Finset.univ.image z ∩ S₁ = Finset.univ.image z :=
    Finset.inter_eq_left.mpr Finset.subset_union_right
  have hY2 : insert yExtra (Finset.univ.image y) ∩ S₂ = {yExtra} := by
    ext v; simp [S₂]
  have hZ2 : Finset.univ.image z ∩ S₂ = ∅ := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, S₂,
      Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨i, rfl⟩
    exact hzE i
  rw [hY1, hZ1, hY2, hZ2, rank_partialDerivMatrix_prod_one_add_mul y z hy hz hyz,
    rank_partialDerivMatrix_one_add_X yExtra, mul_one]

end PartialDerivMatrix

end CslibFrontier.Computability.Circuit.Arithmetic
