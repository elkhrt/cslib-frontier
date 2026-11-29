module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Partial Derivative Matrix and Rank Bounds

This module defines the multilinear partial derivative matrix `M_f` of a multivariate polynomial
`f` with respect to two finite variable sets `Y` and `Z`, indexed by multilinear monomials over
`Y` and `Z`, together with its matrix rank over a field `F` and core algebraic rank inequalities.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.setMonomial`: the exponent vector of the
  multilinear monomial `∏ x ∈ S, X x`.
* `CslibFrontier.Computability.Circuit.Arithmetic.BalancedPartition`: a balanced bipartition
  `Y ⊔ Z = Finset.univ` of a finite variable set.
* `CslibFrontier.Computability.Circuit.Arithmetic.partialDerivMatrix`: the partial derivative
  matrix `M_f` whose `(S, T)` entry is the coefficient of `x_S x_T` in `f`.
* `CslibFrontier.Computability.Circuit.Arithmetic.partialDerivRank`: the rank over a field `F`
  of `partialDerivMatrix`.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.partialDerivRank_add_le`: subadditivity of
  partial derivative rank under polynomial addition.
* `CslibFrontier.Computability.Circuit.Arithmetic.partialDerivRank_sum_le`: subadditivity over
  finite sums.
* `CslibFrontier.Computability.Circuit.Arithmetic.partialDerivRank_mul`: multiplicativity of
  partial derivative rank for products of variable-disjoint polynomials via Kronecker products.
* `CslibFrontier.Computability.Circuit.Arithmetic.partialDerivRank_le_two_pow_min`: rank upper
  bound `2 ^ min |Y₁| |Z₁|` for polynomials supported on `Y₁ ∪ Z₁`.
* `CslibFrontier.Computability.Circuit.Arithmetic.partialDerivRank_monochromatic_le_one`:
  polynomials supported entirely inside `Y` or entirely inside `Z` have partial derivative rank
  at most `1`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial
open scoped Kronecker

section Monomial

variable {σ : Type*}

/-- The exponent vector of the multilinear monomial `∏ x ∈ S, X x`. -/
noncomputable def setMonomial (S : Finset σ) : σ →₀ ℕ :=
  open scoped Classical in ∑ x ∈ S, Finsupp.single x 1

/-- Value of `setMonomial S` at a variable `x`. -/
@[simp]
theorem setMonomial_apply (S : Finset σ) (x : σ) :
    setMonomial S x = @ite _ (x ∈ S) (Classical.propDecidable _) 1 0 := by
  classical
  simp only [setMonomial, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with hx
  · rw [Finset.sum_eq_single x (fun y _ hy ↦ ite_eq_right fun h ↦ hy h)
      (fun h ↦ absurd hx h), ite_eq_left rfl]
  · exact Finset.sum_eq_zero fun y hy ↦ ite_eq_right fun h ↦ by subst h; exact hx hy

/-- `setMonomial` is additive on disjoint finsets. -/
theorem setMonomial_union [DecidableEq σ] {S T : Finset σ} (h : Disjoint S T) :
    setMonomial (S ∪ T) = setMonomial S + setMonomial T := by
  classical
  simpa only [setMonomial] using Finset.sum_union h

/-- `setMonomial` is injective on finsets of variables. -/
theorem setMonomial_injective : Function.Injective (setMonomial (σ := σ)) := by
  classical
  intro S T h
  ext x
  have hx := DFunLike.congr_fun h x
  simp only [setMonomial_apply] at hx
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;> simp_all

/-- The support of `setMonomial S` is `S`. -/
theorem setMonomial_support (S : Finset σ) : (setMonomial S).support = S := by
  classical
  ext x
  simp

end Monomial

/-- A balanced bipartition of a finite variable set `σ` into two equal-sized disjoint halves. -/
@[ext]
structure BalancedPartition (σ : Type*) [Fintype σ] [DecidableEq σ] where
  /-- First half of the variables. -/
  Y : Finset σ
  /-- Second half of the variables. -/
  Z : Finset σ
  /-- Disjointness of the two halves. -/
  disjoint : Disjoint Y Z
  /-- The two halves cover all variables. -/
  cover : Y ∪ Z = Finset.univ
  /-- The two halves have equal cardinality. -/
  card_eq : Y.card = Z.card

namespace BalancedPartition

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The first half of a balanced partition has size `Fintype.card σ / 2`. -/
theorem card_Y (φ : BalancedPartition σ) : φ.Y.card = Fintype.card σ / 2 := by
  have h := congrArg Finset.card φ.cover
  rw [Finset.card_union_of_disjoint φ.disjoint, Finset.card_univ, ← φ.card_eq] at h
  omega

/-- The second half of a balanced partition has size `Fintype.card σ / 2`. -/
theorem card_Z (φ : BalancedPartition σ) : φ.Z.card = Fintype.card σ / 2 :=
  φ.card_eq.symm.trans φ.card_Y

end BalancedPartition

section MatrixDef

variable {σ F : Type*} [CommSemiring F]

/-- The multilinear partial derivative matrix of `f` with respect to finite variable subsets
`Y` and `Z`: rows are indexed by `Y.powerset`, columns by `Z.powerset`, and the `(S, T)` entry
is the coefficient of `x_S x_T` in `f`. -/
@[expose] noncomputable def partialDerivMatrix (Y Z : Finset σ) (f : MvPolynomial σ F) :
    Matrix Y.powerset Z.powerset F :=
  Matrix.of fun S T ↦ f.coeff (setMonomial S.1 + setMonomial T.1)

@[simp]
theorem partialDerivMatrix_apply (Y Z : Finset σ) (f : MvPolynomial σ F)
    (S : Y.powerset) (T : Z.powerset) :
    partialDerivMatrix Y Z f S T = f.coeff (setMonomial S.1 + setMonomial T.1) :=
  rfl

@[simp]
theorem partialDerivMatrix_zero (Y Z : Finset σ) :
    partialDerivMatrix Y Z (0 : MvPolynomial σ F) = 0 := by
  ext
  simp

theorem partialDerivMatrix_add (Y Z : Finset σ) (f g : MvPolynomial σ F) :
    partialDerivMatrix Y Z (f + g) =
      partialDerivMatrix Y Z f + partialDerivMatrix Y Z g := by
  ext
  simp

theorem partialDerivMatrix_smul (Y Z : Finset σ) (c : F) (f : MvPolynomial σ F) :
    partialDerivMatrix Y Z (c • f) = c • partialDerivMatrix Y Z f := by
  ext
  simp

/-- The partial derivative rank of `f` with respect to `(Y, Z)` over a field `F`. -/
@[expose] noncomputable def partialDerivRank (Y Z : Finset σ) (f : MvPolynomial σ F) : ℕ :=
  (partialDerivMatrix Y Z f).rank

end MatrixDef

section RankProperties

variable {σ F : Type*} [Field F]

/-- The partial derivative rank of the zero polynomial is `0`. -/
@[simp]
theorem partialDerivRank_zero (Y Z : Finset σ) :
    partialDerivRank Y Z (0 : MvPolynomial σ F) = 0 := by
  simp [partialDerivRank]

/-- Subadditivity of partial derivative rank:
`partialDerivRank Y Z (f + g) ≤ partialDerivRank Y Z f + partialDerivRank Y Z g`. -/
theorem partialDerivRank_add_le (Y Z : Finset σ) (f g : MvPolynomial σ F) :
    partialDerivRank Y Z (f + g) ≤ partialDerivRank Y Z f + partialDerivRank Y Z g := by
  rw [partialDerivRank, partialDerivMatrix_add]
  exact Matrix.rank_add_le _ _

/-- Subadditivity of partial derivative rank over a finite sum. -/
theorem partialDerivRank_sum_le (Y Z : Finset σ) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ F) :
    partialDerivRank Y Z (∑ i ∈ s, f i) ≤ ∑ i ∈ s, partialDerivRank Y Z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialDerivRank]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (partialDerivRank_add_le Y Z _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_eq_zero_of_not_subset_vars {V : Finset σ} {f : MvPolynomial σ F}
    (hf : f ∈ MvPolynomial.supported F (V : Set σ)) {m : σ →₀ ℕ}
    (hm : ¬ m.support ⊆ V) : f.coeff m = 0 := by
  classical
  by_contra hne
  apply hm
  intro x hx
  have hxvars : x ∈ f.vars := (mem_vars_iff_mem_support x).2 ⟨m, mem_support_iff.2 hne, hx⟩
  exact mem_supported.1 hf (Finset.mem_coe.2 hxvars)

private theorem coeff_mul_of_disjoint_supported {V₁ V₂ : Finset σ} (hdisj : Disjoint V₁ V₂)
    {f g : MvPolynomial σ F} (hf : f ∈ MvPolynomial.supported F (V₁ : Set σ))
    (hg : g ∈ MvPolynomial.supported F (V₂ : Set σ)) {m₁ m₂ : σ →₀ ℕ}
    (hm₁ : m₁.support ⊆ V₁) (hm₂ : m₂.support ⊆ V₂) :
    (f * g).coeff (m₁ + m₂) = f.coeff m₁ * g.coeff m₂ := by
  classical
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (m₁, m₂)]
  · intro x hx hne
    have hsum : x.1 + x.2 = m₁ + m₂ := Finset.mem_antidiagonal.1 hx
    by_cases h1 : x.1.support ⊆ V₁
    · by_cases h2 : x.2.support ⊆ V₂
      · exfalso
        apply hne
        ext i
        · have hi := DFunLike.congr_fun hsum i
          by_cases hiv : i ∈ V₁
          · have h20 : x.2 i = 0 := Finsupp.notMem_support_iff.1
              fun h ↦ Finset.disjoint_left.1 hdisj hiv (h2 h)
            have hm20 : m₂ i = 0 := Finsupp.notMem_support_iff.1
              fun h ↦ Finset.disjoint_left.1 hdisj hiv (hm₂ h)
            simp only [Finsupp.add_apply, h20, hm20, add_zero] at hi
            exact hi
          · have h10 : x.1 i = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hiv (h1 h)
            have hm10 : m₁ i = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hiv (hm₁ h)
            exact h10.trans hm10.symm
        · have hi := DFunLike.congr_fun hsum i
          by_cases hiv : i ∈ V₂
          · have h10 : x.1 i = 0 := Finsupp.notMem_support_iff.1
              fun h ↦ Finset.disjoint_right.1 hdisj hiv (h1 h)
            have hm10 : m₁ i = 0 := Finsupp.notMem_support_iff.1
              fun h ↦ Finset.disjoint_right.1 hdisj hiv (hm₁ h)
            simp only [Finsupp.add_apply, h10, hm10, zero_add] at hi
            exact hi
          · have h20 : x.2 i = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hiv (h2 h)
            have hm20 : m₂ i = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hiv (hm₂ h)
            exact h20.trans hm20.symm
      · rw [coeff_eq_zero_of_not_subset_vars hg h2, mul_zero]
    · rw [coeff_eq_zero_of_not_subset_vars hf h1, zero_mul]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_antidiagonal.2 rfl)

private def powersetSplitEquiv [DecidableEq σ] {Y Y₁ Y₂ : Finset σ} (hU : Y₁ ∪ Y₂ = Y)
    (hD : Disjoint Y₁ Y₂) : Y.powerset ≃ Y₁.powerset × Y₂.powerset where
  toFun S :=
    (⟨S.1 ∩ Y₁, Finset.mem_powerset.2 Finset.inter_subset_right⟩,
     ⟨S.1 ∩ Y₂, Finset.mem_powerset.2 Finset.inter_subset_right⟩)
  invFun P :=
    ⟨P.1.1 ∪ P.2.1, Finset.mem_powerset.2 <| by
      rw [← hU]
      exact Finset.union_subset_union (Finset.mem_powerset.1 P.1.2)
        (Finset.mem_powerset.1 P.2.2)⟩
  left_inv S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hxS, _⟩ | ⟨hxS, _⟩) <;> exact hxS
    · intro hxS
      have hxY : x ∈ Y₁ ∪ Y₂ := hU ▸ (Finset.mem_powerset.1 S.2 hxS)
      rcases Finset.mem_union.1 hxY with h1 | h2
      · exact Or.inl ⟨hxS, h1⟩
      · exact Or.inr ⟨hxS, h2⟩
  right_inv P := by
    ext x
    · have hP2 := Finset.mem_powerset.1 P.2.2
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hx1⟩
        · exact hx
        · exact absurd (hP2 hx) (Finset.disjoint_left.1 hD hx1)
      · intro hx
        exact ⟨Or.inl hx, Finset.mem_powerset.1 P.1.2 hx⟩
    · have hP1 := Finset.mem_powerset.1 P.1.2
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hx2⟩
        · exact absurd (hP1 hx) (Finset.disjoint_right.1 hD hx2)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, Finset.mem_powerset.1 P.2.2 hx⟩

private theorem inter_union_sdiff_eq [DecidableEq σ] (Y V : Finset σ) :
    (Y ∩ V) ∪ (Y \ V) = Y := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- Restricting the row and column variable sets to the support `V` of `f` preserves partial
derivative rank. -/
theorem partialDerivRank_restrict_supported [DecidableEq σ] {Y Z V : Finset σ} (hYZ : Disjoint Y Z)
    {f : MvPolynomial σ F} (hf : f ∈ MvPolynomial.supported F (V : Set σ)) :
    partialDerivRank Y Z f = partialDerivRank (Y ∩ V) (Z ∩ V) f := by
  classical
  let eY := powersetSplitEquiv (inter_union_sdiff_eq Y V)
    (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right)
  let eZ := powersetSplitEquiv (inter_union_sdiff_eq Z V)
    (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right)
  let K0 : Matrix (Y \ V).powerset (Z \ V).powerset F :=
    Matrix.of fun S₂ T₂ ↦ if S₂.1 = ∅ ∧ T₂.1 = ∅ then 1 else 0
  have hK0 : K0.rank = 1 := by
    let u : (Y \ V).powerset → F := fun S₂ ↦ if S₂.1 = ∅ then 1 else 0
    let v : (Z \ V).powerset → F := fun T₂ ↦ if T₂.1 = ∅ then 1 else 0
    have houter : K0 = (Matrix.of fun S₂ (_ : Fin 1) ↦ u S₂) *
        (Matrix.of fun (_ : Fin 1) T₂ ↦ v T₂) := by
      ext S₂ T₂
      by_cases hS : S₂.1 = ∅ <;> by_cases hT : T₂.1 = ∅ <;>
        simp [K0, u, v, hS, hT, Matrix.mul_apply]
    have hle : K0.rank ≤ 1 := by
      rw [houter]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))
    have hge : 1 ≤ K0.rank := by
      by_contra hlt
      have h0 : K0.rank = 0 := by omega
      have hz := Matrix.rank_eq_zero_iff.1 h0
      have h1 := congrFun (congrFun hz ⟨∅, Finset.mem_powerset.2 (Finset.empty_subset _)⟩)
        ⟨∅, Finset.mem_powerset.2 (Finset.empty_subset _)⟩
      simp [K0] at h1
    exact le_antisymm hle hge
  have hmat : (partialDerivMatrix Y Z f).submatrix eY.symm eZ.symm =
      partialDerivMatrix (Y ∩ V) (Z ∩ V) f ⊗ₖ K0 := by
    ext ⟨S₁, S₂⟩ ⟨T₁, T₂⟩
    simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, partialDerivMatrix_apply, K0,
      Matrix.of_apply]
    change f.coeff (setMonomial (S₁.1 ∪ S₂.1) + setMonomial (T₁.1 ∪ T₂.1)) = _
    have hdS : Disjoint S₁.1 S₂.1 :=
      (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right).mono
        (Finset.mem_powerset.1 S₁.2) (Finset.mem_powerset.1 S₂.2)
    have hdT : Disjoint T₁.1 T₂.1 :=
      (disjoint_sdiff_self_right.mono_left Finset.inter_subset_right).mono
        (Finset.mem_powerset.1 T₁.2) (Finset.mem_powerset.1 T₂.2)
    rw [setMonomial_union hdS, setMonomial_union hdT]
    by_cases h2 : S₂.1 = ∅ ∧ T₂.1 = ∅
    · rcases h2 with ⟨hS2, hT2⟩
      simp [hS2, hT2, setMonomial]
    · rw [ite_eq_right (fun h ↦ absurd h h2), mul_zero]
      apply coeff_eq_zero_of_not_subset_vars hf
      intro hsub
      apply h2
      have hS1Y : S₁.1 ⊆ Y := (Finset.mem_powerset.1 S₁.2).trans Finset.inter_subset_left
      have hS2Y : S₂.1 ⊆ Y := (Finset.mem_powerset.1 S₂.2).trans Finset.sdiff_subset
      have hT1Z : T₁.1 ⊆ Z := (Finset.mem_powerset.1 T₁.2).trans Finset.inter_subset_left
      have hT2Z : T₂.1 ⊆ Z := (Finset.mem_powerset.1 T₂.2).trans Finset.sdiff_subset
      have hdisjST : Disjoint (S₁.1 ∪ S₂.1) (T₁.1 ∪ T₂.1) :=
        hYZ.mono (Finset.union_subset hS1Y hS2Y) (Finset.union_subset hT1Z hT2Z)
      rw [← setMonomial_union hdS, ← setMonomial_union hdT, ← setMonomial_union hdisjST,
        setMonomial_support] at hsub
      constructor
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxV : x ∈ V := hsub (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
        exact (Finset.mem_sdiff.1 (Finset.mem_powerset.1 S₂.2 hx)).2 hxV
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxV : x ∈ V := hsub (Finset.mem_union_right _ (Finset.mem_union_right _ hx))
        exact (Finset.mem_sdiff.1 (Finset.mem_powerset.1 T₂.2 hx)).2 hxV
  rw [partialDerivRank, ← (partialDerivMatrix Y Z f).rank_submatrix eY.symm eZ.symm, hmat,
    Matrix.rank_kronecker, hK0, mul_one, partialDerivRank]

/-- Multiplicativity of partial derivative rank for variable-disjoint polynomials:
if `f` is supported on `V₁`, `g` on `V₂` with `Disjoint V₁ V₂`, then
`partialDerivRank Y Z (f * g) = partialDerivRank Y Z f * partialDerivRank Y Z g`. -/
theorem partialDerivRank_mul {Y Z V₁ V₂ : Finset σ} (hYZ : Disjoint Y Z)
    (hV : Disjoint V₁ V₂) {f g : MvPolynomial σ F}
    (hf : f ∈ MvPolynomial.supported F (V₁ : Set σ))
    (hg : g ∈ MvPolynomial.supported F (V₂ : Set σ)) :
    partialDerivRank Y Z (f * g) = partialDerivRank Y Z f * partialDerivRank Y Z g := by
  classical
  have hfg : f * g ∈ MvPolynomial.supported F ((V₁ ∪ V₂ : Finset σ) : Set σ) := by
    rw [Finset.coe_union]
    exact (MvPolynomial.supported F ((V₁ : Set σ) ∪ (V₂ : Set σ))).mul_mem
      (MvPolynomial.supported_mono Set.subset_union_left hf)
      (MvPolynomial.supported_mono Set.subset_union_right hg)
  rw [partialDerivRank_restrict_supported hYZ hfg, partialDerivRank_restrict_supported hYZ hf,
    partialDerivRank_restrict_supported hYZ hg]
  let V := V₁ ∪ V₂
  have hYinter : (Y ∩ V₁) ∪ (Y ∩ V₂) = Y ∩ V := (Finset.inter_union_distrib_left Y V₁ V₂).symm
  have hZinter : (Z ∩ V₁) ∪ (Z ∩ V₂) = Z ∩ V := (Finset.inter_union_distrib_left Z V₁ V₂).symm
  have hYdisj : Disjoint (Y ∩ V₁) (Y ∩ V₂) :=
    hV.mono Finset.inter_subset_right Finset.inter_subset_right
  have hZdisj : Disjoint (Z ∩ V₁) (Z ∩ V₂) :=
    hV.mono Finset.inter_subset_right Finset.inter_subset_right
  let eY := powersetSplitEquiv hYinter hYdisj
  let eZ := powersetSplitEquiv hZinter hZdisj
  have hmat : (partialDerivMatrix (Y ∩ V) (Z ∩ V) (f * g)).submatrix eY.symm eZ.symm =
      partialDerivMatrix (Y ∩ V₁) (Z ∩ V₁) f ⊗ₖ partialDerivMatrix (Y ∩ V₂) (Z ∩ V₂) g := by
    ext ⟨S₁, S₂⟩ ⟨T₁, T₂⟩
    simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, partialDerivMatrix_apply]
    change (f * g).coeff (setMonomial (S₁.1 ∪ S₂.1) + setMonomial (T₁.1 ∪ T₂.1)) = _
    have hdS : Disjoint S₁.1 S₂.1 :=
      hV.mono ((Finset.mem_powerset.1 S₁.2).trans Finset.inter_subset_right)
        ((Finset.mem_powerset.1 S₂.2).trans Finset.inter_subset_right)
    have hdT : Disjoint T₁.1 T₂.1 :=
      hV.mono ((Finset.mem_powerset.1 T₁.2).trans Finset.inter_subset_right)
        ((Finset.mem_powerset.1 T₂.2).trans Finset.inter_subset_right)
    rw [setMonomial_union hdS, setMonomial_union hdT]
    have hrearr : setMonomial S₁.1 + setMonomial S₂.1 + (setMonomial T₁.1 + setMonomial T₂.1) =
        (setMonomial S₁.1 + setMonomial T₁.1) + (setMonomial S₂.1 + setMonomial T₂.1) := by abel
    rw [hrearr]
    have hd1 : Disjoint S₁.1 T₁.1 :=
      hYZ.mono ((Finset.mem_powerset.1 S₁.2).trans Finset.inter_subset_left)
        ((Finset.mem_powerset.1 T₁.2).trans Finset.inter_subset_left)
    have hd2 : Disjoint S₂.1 T₂.1 :=
      hYZ.mono ((Finset.mem_powerset.1 S₂.2).trans Finset.inter_subset_left)
        ((Finset.mem_powerset.1 T₂.2).trans Finset.inter_subset_left)
    have hm1 : (setMonomial S₁.1 + setMonomial T₁.1).support ⊆ V₁ := by
      rw [← setMonomial_union hd1, setMonomial_support]
      exact Finset.union_subset ((Finset.mem_powerset.1 S₁.2).trans Finset.inter_subset_right)
        ((Finset.mem_powerset.1 T₁.2).trans Finset.inter_subset_right)
    have hm2 : (setMonomial S₂.1 + setMonomial T₂.1).support ⊆ V₂ := by
      rw [← setMonomial_union hd2, setMonomial_support]
      exact Finset.union_subset ((Finset.mem_powerset.1 S₂.2).trans Finset.inter_subset_right)
        ((Finset.mem_powerset.1 T₂.2).trans Finset.inter_subset_right)
    exact coeff_mul_of_disjoint_supported hV hf hg hm1 hm2
  rw [partialDerivRank,
    ← (partialDerivMatrix (Y ∩ V) (Z ∩ V) (f * g)).rank_submatrix eY.symm eZ.symm,
    hmat, Matrix.rank_kronecker, partialDerivRank, partialDerivRank]

/-- If `f` is supported on `Y₁ ∪ Z₁` with `Y₁ ⊆ Y`, `Z₁ ⊆ Z`, and `Disjoint Y Z`, then
`partialDerivRank Y Z f ≤ 2 ^ min Y₁.card Z₁.card`. -/
theorem partialDerivRank_le_two_pow_min {Y Z Y₁ Z₁ : Finset σ} (hYZ : Disjoint Y Z)
    (hY₁ : Y₁ ⊆ Y) (hZ₁ : Z₁ ⊆ Z) {f : MvPolynomial σ F}
    (hf : f ∈ MvPolynomial.supported F ((Y₁ : Set σ) ∪ (Z₁ : Set σ))) :
    partialDerivRank Y Z f ≤ 2 ^ min Y₁.card Z₁.card := by
  classical
  have hf' : f ∈ MvPolynomial.supported F ((Y₁ ∪ Z₁ : Finset σ) : Set σ) := by
    simpa [Finset.coe_union] using hf
  rw [partialDerivRank_restrict_supported hYZ hf']
  have hYeq : Y ∩ (Y₁ ∪ Z₁) = Y₁ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxY, hx1 | hx2⟩
      · exact hx1
      · exact absurd (hZ₁ hx2) (Finset.disjoint_left.1 hYZ hxY)
    · intro hx1
      exact ⟨hY₁ hx1, Or.inl hx1⟩
  have hZeq : Z ∩ (Y₁ ∪ Z₁) = Z₁ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxZ, hx1 | hx2⟩
      · exact absurd (hY₁ hx1) (Finset.disjoint_right.1 hYZ hxZ)
      · exact hx2
    · intro hx2
      exact ⟨hZ₁ hx2, Or.inr hx2⟩
  rw [hYeq, hZeq, partialDerivRank]
  rcases le_total Y₁.card Z₁.card with hle | hle
  · rw [min_eq_left hle]
    calc (partialDerivMatrix Y₁ Z₁ f).rank ≤ Fintype.card Y₁.powerset :=
          Matrix.rank_le_card_height _
      _ = 2 ^ Y₁.card := by simp
  · rw [min_eq_right hle]
    calc (partialDerivMatrix Y₁ Z₁ f).rank ≤ Fintype.card Z₁.powerset :=
          Matrix.rank_le_card_width _
      _ = 2 ^ Z₁.card := by simp

/-- A polynomial supported entirely inside `Y` or entirely inside `Z` has partial derivative rank
at most `1`. -/
theorem partialDerivRank_monochromatic_le_one {Y Z V : Finset σ}
    (hYZ : Disjoint Y Z) (hmono : V ⊆ Y ∨ V ⊆ Z) {f : MvPolynomial σ F}
    (hf : f ∈ MvPolynomial.supported F (V : Set σ)) :
    partialDerivRank Y Z f ≤ 1 := by
  rcases hmono with hVY | hVZ
  · have := partialDerivRank_le_two_pow_min hYZ hVY (Finset.empty_subset Z) (by simpa using hf)
    simpa using this
  · have := partialDerivRank_le_two_pow_min hYZ (Finset.empty_subset Y) hVZ (by simpa using hf)
    simpa using this

end RankProperties

end CslibFrontier.Computability.Circuit.Arithmetic
