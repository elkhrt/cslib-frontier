module

public import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Exact Kronecker and Relative-Rank Multiplicativity

Proves exact multiplicativity of matrix rank under Kronecker products over a field and lifts it
to exact multiplicativity of the partial-derivative relative-rank measure on products of
set-multilinear polynomials over pairwise disjoint variable blocks.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.rank_kronecker_eq`: over any field,
  `(A ⊗ₖ B).rank = A.rank * B.rank`.
* `CslibFrontier.Computability.Circuit.Arithmetic.rank_relMatrix_mul_eq`: for set-multilinear
  polynomials on disjoint block sets `S` and `T` covering `A` and `B`, the rank of the
  relative-rank matrix of `f * g` equals the product of the ranks for `f` and `g`.
* `CslibFrontier.Computability.Circuit.Arithmetic.relRank_mul_eq`: binary exact multiplicativity
  of `relRank` on disjoint block sets.
* `CslibFrontier.Computability.Circuit.Arithmetic.relRank_prod_eq`: finite-product exact
  multiplicativity of `relRank` on pairwise disjoint block sets.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Cslib.Circuits.Arithmetic MvPolynomial
open scoped Kronecker Matrix

/-- Exact rank of a Kronecker product over a field: `(A ⊗ₖ B).rank = A.rank * B.rank`. -/
theorem rank_kronecker_eq {K l m n p : Type*} [Field K] [Finite l] [Fintype m] [Finite n]
    [Fintype p] (A : Matrix l m K) (B : Matrix n p K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  have := Fintype.ofFinite l
  have := Fintype.ofFinite n
  refine le_antisymm (Matrix.rank_kronecker_le A B) ?_
  obtain ⟨C₁, D₁, hA⟩ := A.exists_eq_mul_rank
  obtain ⟨C₂, D₂, hB⟩ := B.exists_eq_mul_rank
  have hD₁ : D₁.rank = Fintype.card (Fin A.rank) :=
    le_antisymm D₁.rank_le_card_height <| by
      calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
        _ = (C₁ * D₁).rank := congrArg Matrix.rank hA
        _ ≤ D₁.rank := Matrix.rank_mul_le_right C₁ D₁
  have hC₁ : C₁ᵀ.rank = Fintype.card (Fin A.rank) := by
    rw [Matrix.rank_transpose]
    refine le_antisymm C₁.rank_le_card_width ?_
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (C₁ * D₁).rank := congrArg Matrix.rank hA
      _ ≤ C₁.rank := Matrix.rank_mul_le_left C₁ D₁
  have hD₂ : D₂.rank = Fintype.card (Fin B.rank) :=
    le_antisymm D₂.rank_le_card_height <| by
      calc Fintype.card (Fin B.rank) = B.rank := Fintype.card_fin B.rank
        _ = (C₂ * D₂).rank := congrArg Matrix.rank hB
        _ ≤ D₂.rank := Matrix.rank_mul_le_right C₂ D₂
  have hC₂ : C₂ᵀ.rank = Fintype.card (Fin B.rank) := by
    rw [Matrix.rank_transpose]
    refine le_antisymm C₂.rank_le_card_width ?_
    calc Fintype.card (Fin B.rank) = B.rank := Fintype.card_fin B.rank
      _ = (C₂ * D₂).rank := congrArg Matrix.rank hB
      _ ≤ C₂.rank := Matrix.rank_mul_le_left C₂ D₂
  obtain ⟨F₁, hF₁⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hD₁
  obtain ⟨E₁, hE₁⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hC₁
  obtain ⟨F₂, hF₂⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hD₂
  obtain ⟨E₂, hE₂⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hC₂
  have hE₁' : E₁ᵀ * C₁ = 1 := by
    rw [← Matrix.transpose_transpose C₁, ← Matrix.transpose_mul, hE₁, Matrix.transpose_one]
  have hE₂' : E₂ᵀ * C₂ = 1 := by
    rw [← Matrix.transpose_transpose C₂, ← Matrix.transpose_mul, hE₂, Matrix.transpose_one]
  have hA1 : E₁ᵀ * A * F₁ = 1 := by
    calc E₁ᵀ * A * F₁ = E₁ᵀ * (C₁ * D₁) * F₁ := congrArg (fun M => E₁ᵀ * M * F₁) hA
      _ = (E₁ᵀ * C₁) * D₁ * F₁ := by rw [← Matrix.mul_assoc E₁ᵀ]
      _ = D₁ * F₁ := by rw [hE₁', Matrix.one_mul]
      _ = 1 := hF₁
  have hB1 : E₂ᵀ * B * F₂ = 1 := by
    calc E₂ᵀ * B * F₂ = E₂ᵀ * (C₂ * D₂) * F₂ := congrArg (fun M => E₂ᵀ * M * F₂) hB
      _ = (E₂ᵀ * C₂) * D₂ * F₂ := by rw [← Matrix.mul_assoc E₂ᵀ]
      _ = D₂ * F₂ := by rw [hE₂', Matrix.one_mul]
      _ = 1 := hF₂
  have hone : (E₁ᵀ ⊗ₖ E₂ᵀ) * (A ⊗ₖ B) * (F₁ ⊗ₖ F₂) = 1 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA1, hB1,
      Matrix.one_kronecker_one]
  calc A.rank * B.rank = Fintype.card (Fin A.rank × Fin B.rank) := by simp
    _ = (1 : Matrix (Fin A.rank × Fin B.rank) (Fin A.rank × Fin B.rank) K).rank := by
        rw [Matrix.rank_one]
    _ = ((E₁ᵀ ⊗ₖ E₂ᵀ) * (A ⊗ₖ B) * (F₁ ⊗ₖ F₂)).rank := by rw [hone]
    _ ≤ ((E₁ᵀ ⊗ₖ E₂ᵀ) * (A ⊗ₖ B)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (A ⊗ₖ B).rank := Matrix.rank_mul_le_right _ _

/-- Equivalence splitting `BlockChoice blk A` into
`BlockChoice blk (A ∩ S) × BlockChoice blk (A ∩ T)` when `S` and `T` are disjoint and cover `A`. -/
def blockChoiceSplitEquiv {σ : Type*} {d : ℕ} {blk : σ → Fin d} {A S T : Finset (Fin d)}
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) :
    BlockChoice blk A ≃ BlockChoice blk (A ∩ S) × BlockChoice blk (A ∩ T) where
  toFun r :=
    (BlockChoice.restrict Finset.inter_subset_left r,
      BlockChoice.restrict Finset.inter_subset_left r)
  invFun p i :=
    if h : (i : Fin d) ∈ S then p.1 ⟨i, Finset.mem_inter.mpr ⟨i.2, h⟩⟩
    else p.2 ⟨i, Finset.mem_inter.mpr ⟨i.2, (Finset.mem_union.mp (hA i.2)).resolve_left h⟩⟩
  left_inv r := by
    funext i
    by_cases h : (i : Fin d) ∈ S
    · simp [h, BlockChoice.restrict]
    · simp [h, BlockChoice.restrict]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext i
    · have hiS : (i : Fin d) ∈ S := (Finset.mem_inter.mp i.2).2
      simp [BlockChoice.restrict, hiS]
    · have hiT : (i : Fin d) ∈ T := (Finset.mem_inter.mp i.2).2
      have hiS : (i : Fin d) ∉ S := Finset.disjoint_right.mp hST hiT
      simp [BlockChoice.restrict, hiS]

/-- Exact rank multiplicativity of `relMatrix` on binary products over disjoint block sets. -/
theorem rank_relMatrix_mul_eq {σ K : Type*} {d : ℕ} [Fintype σ] [Field K] {blk : σ → Fin d}
    {A B S T : Finset (Fin d)} {f g : MvPolynomial σ K}
    (hf : MvPolynomial.IsSetMultilinear blk S f) (hg : MvPolynomial.IsSetMultilinear blk T g)
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T) :
    (relMatrix blk A B (f * g)).rank =
      (relMatrix blk (A ∩ S) (B ∩ S) f).rank * (relMatrix blk (A ∩ T) (B ∩ T) g).rank := by
  classical
  have hmat : relMatrix blk A B (f * g) =
      (relMatrix blk (A ∩ S) (B ∩ S) f ⊗ₖ relMatrix blk (A ∩ T) (B ∩ T) g).submatrix
        (blockChoiceSplitEquiv hST hA) (blockChoiceSplitEquiv hST hB) :=
    relMatrix_mul hf hg hST hA hB
  rw [hmat, Matrix.rank_submatrix, rank_kronecker_eq]

/-- Exact binary multiplicativity of `relRank` on disjoint block sets. -/
theorem relRank_mul_eq {σ K : Type*} {d : ℕ} [Fintype σ] [Field K] {blk : σ → Fin d}
    {A B S T : Finset (Fin d)} {f g : MvPolynomial σ K}
    (hf : MvPolynomial.IsSetMultilinear blk S f) (hg : MvPolynomial.IsSetMultilinear blk T g)
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T) :
    relRank blk A B (f * g) =
      relRank blk (A ∩ S) (B ∩ S) f * relRank blk (A ∩ T) (B ∩ T) g := by
  rw [relRank, relRank, relRank, div_mul_div_comm, ← Real.sqrt_mul (Nat.cast_nonneg _),
    rank_relMatrix_mul_eq hf hg hST hA hB, Nat.cast_mul]
  congr 2
  rw [card_blockChoice_inter_mul blk hST hA, card_blockChoice_inter_mul blk hST hB]
  push_cast
  ring

/-- Exact finite-product multiplicativity of `relRank` on pairwise disjoint block sets. -/
theorem relRank_prod_eq {σ K ι : Type*} {d : ℕ} [Fintype σ] [Field K] {blk : σ → Fin d}
    {A B : Finset (Fin d)} (s : Finset ι) {f : ι → MvPolynomial σ K}
    {T : ι → Finset (Fin d)} (hT : (s : Set ι).PairwiseDisjoint T)
    (hf : ∀ i ∈ s, MvPolynomial.IsSetMultilinear blk (T i) (f i))
    (hA : A ⊆ s.biUnion T) (hB : B ⊆ s.biUnion T) :
    relRank blk A B (∏ i ∈ s, f i) = ∏ i ∈ s, relRank blk (A ∩ T i) (B ∩ T i) (f i) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    simp only [Finset.biUnion_empty, Finset.subset_empty] at hA hB
    subst hA; subst hB
    have hcard : Fintype.card (BlockChoice blk (∅ : Finset (Fin d))) = 1 := by simp
    have hmat : relMatrix blk (∅ : Finset (Fin d)) ∅ (1 : MvPolynomial σ K) = 1 := by
      ext r c
      have hrc : r = c := Subsingleton.elim r c
      subst hrc
      have hm : blockMonomial blk (∅ : Finset (Fin d)) r = 0 := by
        simp [blockMonomial]
      simp [relMatrix_apply, hm]
    rw [relRank, hmat, Matrix.rank_one, hcard]
    norm_num
  | insert a s ha ih =>
    have hT' : (s : Set ι).PairwiseDisjoint T :=
      hT.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hf' : ∀ i ∈ s, MvPolynomial.IsSetMultilinear blk (T i) (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (T a) (s.biUnion T) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun i hi => hT
        (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) ?_
      rintro rfl
      exact ha hi
    rw [Finset.biUnion_insert] at hA hB
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      relRank_mul_eq (hf a (Finset.mem_insert_self a s))
        (MvPolynomial.IsSetMultilinear.prod s hT' hf') hdisj hA hB,
      ih hT' hf' Finset.inter_subset_right Finset.inter_subset_right]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hsub : T i ⊆ s.biUnion T := Finset.subset_biUnion_of_mem T hi
    rw [Finset.inter_assoc, Finset.inter_eq_right.2 hsub, Finset.inter_assoc,
      Finset.inter_eq_right.2 hsub]

end CslibFrontier.Computability.Circuit.Arithmetic
