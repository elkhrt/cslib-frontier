module

public import CslibFrontier.Computability.Circuit.Arithmetic.RelativeRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Multilinear Decompositions and Exact Relative-Rank Multiplicativity

This module develops two general algebraic-complexity tools building on
`CslibFrontier.Computability.Circuit.Arithmetic.RelativeRank`:

1. **Exact multiplicativity of Kronecker rank and relative rank**: over any field, the matrix rank
   of a Kronecker product is exact (`rank_kronecker`), which strengthens the sub-multiplicative
   relative-rank bounds for set-multilinear products on disjoint block sets to exact equalities
   (`rank_relMatrix_mul`, `relRank_mul`, `relRank_prod`).
2. **Set-multilinear `S`-decompositions and rank barriers**: for a partition `(S, Sᶜ)` of variable
   blocks, an `S`-decomposition of width `w` writes a set-multilinear polynomial `g` as
   `∑ j : Fin w, L j * R j` with `L j` supported on `S` and `R j` supported on `Sᶜ`.
   We prove that the minimum decomposition width equals the rank of the corresponding bipartite
   flattening matrix (`minSDecompWidth_eq_rank_relMatrix`), derive the imbalance-width trade-off
   for balanced bipartitions (`key_rank_inequality_uniform`), and deduce that any full-rank
   set-multilinear polynomial over uniform blocks of size `n` requires `S`-decomposition width
   at least `n ^ min |S| (d - |S|)` (`strong_barrier_uniform`).
-/

open scoped Kronecker Matrix
open MvPolynomial Cslib.Circuits.Arithmetic

namespace CslibFrontier.Computability.Circuit.Arithmetic

section KroneckerAndRelRank

variable {K : Type*} [Field K] {l m n p : Type*}

/-- Over a field, the rank of a Kronecker product equals the product of the ranks:
`(A ⊗ₖ B).rank = A.rank * B.rank`. -/
public theorem rank_kronecker [Finite l] [Fintype m] [Finite n] [Fintype p]
    (A : Matrix l m K) (B : Matrix n p K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  have := Fintype.ofFinite l
  have := Fintype.ofFinite n
  refine le_antisymm (Matrix.rank_kronecker_le A B) ?_
  obtain ⟨CA, DA, hA⟩ := A.exists_eq_mul_rank
  obtain ⟨CB, DB, hB⟩ := B.exists_eq_mul_rank
  have hDA : DA.rank = Fintype.card (Fin A.rank) :=
    le_antisymm DA.rank_le_card_height <| by
      calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
        _ = (CA * DA).rank := congrArg Matrix.rank hA
        _ ≤ DA.rank := Matrix.rank_mul_le_right CA DA
  have hCA : CAᵀ.rank = Fintype.card (Fin A.rank) := by
    rw [Matrix.rank_transpose]
    refine le_antisymm CA.rank_le_card_width ?_
    calc Fintype.card (Fin A.rank) = A.rank := Fintype.card_fin A.rank
      _ = (CA * DA).rank := congrArg Matrix.rank hA
      _ ≤ CA.rank := Matrix.rank_mul_le_left CA DA
  have hDB : DB.rank = Fintype.card (Fin B.rank) :=
    le_antisymm DB.rank_le_card_height <| by
      calc Fintype.card (Fin B.rank) = B.rank := Fintype.card_fin B.rank
        _ = (CB * DB).rank := congrArg Matrix.rank hB
        _ ≤ DB.rank := Matrix.rank_mul_le_right CB DB
  have hCB : CBᵀ.rank = Fintype.card (Fin B.rank) := by
    rw [Matrix.rank_transpose]
    refine le_antisymm CB.rank_le_card_width ?_
    calc Fintype.card (Fin B.rank) = B.rank := Fintype.card_fin B.rank
      _ = (CB * DB).rank := congrArg Matrix.rank hB
      _ ≤ CB.rank := Matrix.rank_mul_le_left CB DB
  obtain ⟨DA', hDA'⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hDA
  obtain ⟨EA, hEA⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hCA
  obtain ⟨DB', hDB'⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hDB
  obtain ⟨EB, hEB⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card hCB
  have hEA' : EAᵀ * CA = 1 := by
    rw [← Matrix.transpose_transpose CA, ← Matrix.transpose_mul, hEA, Matrix.transpose_one]
  have hEB' : EBᵀ * CB = 1 := by
    rw [← Matrix.transpose_transpose CB, ← Matrix.transpose_mul, hEB, Matrix.transpose_one]
  have hA1 : EAᵀ * A * DA' = 1 := by
    calc EAᵀ * A * DA' = EAᵀ * (CA * DA) * DA' := congrArg (fun M => EAᵀ * M * DA') hA
      _ = (EAᵀ * CA) * (DA * DA') := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEA', hDA', Matrix.one_mul]
  have hB1 : EBᵀ * B * DB' = 1 := by
    calc EBᵀ * B * DB' = EBᵀ * (CB * DB) * DB' := congrArg (fun M => EBᵀ * M * DB') hB
      _ = (EBᵀ * CB) * (DB * DB') := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hEB', hDB', Matrix.one_mul]
  have hone : (EAᵀ ⊗ₖ EBᵀ) * (A ⊗ₖ B) * (DA' ⊗ₖ DB') =
      (1 : Matrix (Fin A.rank × Fin B.rank) (Fin A.rank × Fin B.rank) K) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA1, hB1,
      Matrix.one_kronecker_one]
  calc A.rank * B.rank = Fintype.card (Fin A.rank × Fin B.rank) := by simp
    _ = (1 : Matrix (Fin A.rank × Fin B.rank) (Fin A.rank × Fin B.rank) K).rank := by
        rw [Matrix.rank_one]
    _ = ((EAᵀ ⊗ₖ EBᵀ) * (A ⊗ₖ B) * (DA' ⊗ₖ DB')).rank := by rw [hone]
    _ ≤ ((EAᵀ ⊗ₖ EBᵀ) * (A ⊗ₖ B)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (A ⊗ₖ B).rank := Matrix.rank_mul_le_right _ _

private def blockChoiceSplitEquiv {σ : Type*} {d : ℕ} (blk : σ → Fin d)
    {A S T : Finset (Fin d)} (hST : Disjoint S T) (hA : A ⊆ S ∪ T) :
    BlockChoice blk A ≃ BlockChoice blk (A ∩ S) × BlockChoice blk (A ∩ T) where
  toFun r :=
    (BlockChoice.restrict Finset.inter_subset_left r,
      BlockChoice.restrict Finset.inter_subset_left r)
  invFun p i :=
    if hS : (i : Fin d) ∈ S then p.1 ⟨i, Finset.mem_inter.mpr ⟨i.2, hS⟩⟩
    else p.2 ⟨i, Finset.mem_inter.mpr ⟨i.2, (Finset.mem_union.mp (hA i.2)).resolve_left hS⟩⟩
  left_inv r := by
    funext i
    by_cases hS : (i : Fin d) ∈ S <;> simp [hS, BlockChoice.restrict]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext i
    · have hS : (i : Fin d) ∈ S := (Finset.mem_inter.mp i.2).2
      simp [hS, BlockChoice.restrict]
    · have hT : (i : Fin d) ∈ T := (Finset.mem_inter.mp i.2).2
      have hS : (i : Fin d) ∉ S := Finset.disjoint_right.mp hST hT
      simp [hS, BlockChoice.restrict]

/-- Exact rank multiplicativity of `relMatrix` for products of set-multilinear polynomials on
disjoint block sets. -/
public theorem rank_relMatrix_mul {σ : Type*} [Fintype σ] {d : ℕ} {blk : σ → Fin d}
    {A B S T : Finset (Fin d)} {f g : MvPolynomial σ K}
    (hf : IsSetMultilinear blk S f) (hg : IsSetMultilinear blk T g) (hST : Disjoint S T)
    (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T) :
    (relMatrix blk A B (f * g)).rank =
      (relMatrix blk (A ∩ S) (B ∩ S) f).rank * (relMatrix blk (A ∩ T) (B ∩ T) g).rank := by
  classical
  have hmat : relMatrix blk A B (f * g) =
      (relMatrix blk (A ∩ S) (B ∩ S) f ⊗ₖ relMatrix blk (A ∩ T) (B ∩ T) g).submatrix
        (blockChoiceSplitEquiv blk hST hA) (blockChoiceSplitEquiv blk hST hB) :=
    relMatrix_mul hf hg hST hA hB
  rw [hmat, Matrix.rank_submatrix, rank_kronecker]

/-- Exact multiplicativity of `relRank` for binary products on disjoint block sets. -/
public theorem relRank_mul {σ : Type*} [Fintype σ] {d : ℕ} {blk : σ → Fin d}
    {A B S T : Finset (Fin d)} {f g : MvPolynomial σ K}
    (hf : IsSetMultilinear blk S f) (hg : IsSetMultilinear blk T g) (hST : Disjoint S T)
    (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T) :
    relRank blk A B (f * g) =
      relRank blk (A ∩ S) (B ∩ S) f * relRank blk (A ∩ T) (B ∩ T) g := by
  rw [relRank, relRank, relRank, div_mul_div_comm, ← Real.sqrt_mul (Nat.cast_nonneg _),
    rank_relMatrix_mul hf hg hST hA hB, Nat.cast_mul]
  congr 2
  rw [card_blockChoice_inter_mul blk hST hA, card_blockChoice_inter_mul blk hST hB]
  push_cast
  ring

/-- Exact multiplicativity of `relRank` for finite products on pairwise disjoint block sets. -/
public theorem relRank_prod {σ : Type*} [Fintype σ] {d : ℕ} {blk : σ → Fin d}
    {A B : Finset (Fin d)} {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ K}
    {T : ι → Finset (Fin d)} (hT : (s : Set ι).PairwiseDisjoint T)
    (hf : ∀ i ∈ s, IsSetMultilinear blk (T i) (f i)) (hA : A ⊆ s.biUnion T)
    (hB : B ⊆ s.biUnion T) :
    relRank blk A B (∏ i ∈ s, f i) = ∏ i ∈ s, relRank blk (A ∩ T i) (B ∩ T i) (f i) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.subset_empty] at hA hB
    subst hA; subst hB
    have hcard : Fintype.card (BlockChoice blk (∅ : Finset (Fin d))) = 1 := by
      rw [card_blockChoice, Finset.prod_empty]
    have h1 : (relMatrix blk ∅ ∅ (1 : MvPolynomial σ K)) = 1 := by
      ext r c
      have hrc : r = c := funext fun i => absurd i.2 (Finset.notMem_empty _)
      subst hrc
      simp [relMatrix, blockMonomial]
    rw [Finset.prod_empty, Finset.prod_empty, relRank, h1, Matrix.rank_one, hcard]
    simp
  | insert a s ha ih =>
    have hT' : (s : Set ι).PairwiseDisjoint T :=
      hT.subset (Finset.coe_subset.2 (Finset.subset_insert a s))
    have hf' : ∀ i ∈ s, IsSetMultilinear blk (T i) (f i) :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hdisj : Disjoint (T a) (s.biUnion T) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun i hi => hT
        (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) ?_
      rintro rfl
      exact ha hi
    rw [Finset.biUnion_insert] at hA hB
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      relRank_mul (hf a (Finset.mem_insert_self a s)) (IsSetMultilinear.prod s hT' hf')
        hdisj hA hB,
      ih hT' hf' Finset.inter_subset_right Finset.inter_subset_right]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hsub : T i ⊆ s.biUnion T := Finset.subset_biUnion_of_mem T hi
    rw [Finset.inter_assoc, Finset.inter_eq_right.2 hsub, Finset.inter_assoc,
      Finset.inter_eq_right.2 hsub]

end KroneckerAndRelRank

section SDecomposition

variable {σ K : Type*} {d : ℕ}

/-- A polynomial `g` admits an `S`-decomposition of width `w` if `g = ∑ j : Fin w, L j * R j`
where each `L j` is set-multilinear on `S` and each `R j` is set-multilinear on `Sᶜ`. -/
@[expose] public def HasSDecomposition [CommSemiring K] (blk : σ → Fin d) (S : Finset (Fin d))
    (g : MvPolynomial σ K) (w : ℕ) : Prop :=
  ∃ (L R : Fin w → MvPolynomial σ K),
    (∀ j, IsSetMultilinear blk S (L j)) ∧
    (∀ j, IsSetMultilinear blk Sᶜ (R j)) ∧
    g = ∑ j : Fin w, L j * R j

/-- The minimum width of an `S`-decomposition of `g`. -/
@[expose] public noncomputable def minSDecompWidth [CommSemiring K] (blk : σ → Fin d)
    (S : Finset (Fin d)) (g : MvPolynomial σ K) : ℕ :=
  sInf {w : ℕ | HasSDecomposition blk S g w}

/-- Swapping `S` and `Sᶜ` preserves `S`-decomposition width. -/
public theorem HasSDecomposition.compl [CommSemiring K] {blk : σ → Fin d} {S : Finset (Fin d)}
    {g : MvPolynomial σ K} {w : ℕ} (h : HasSDecomposition blk S g w) :
    HasSDecomposition blk Sᶜ g w := by
  rcases h with ⟨L, R, hL, hR, hg⟩
  refine ⟨R, L, hR, by simpa only [compl_compl] using hL, ?_⟩
  simpa only [mul_comm] using hg

/-- An `S`-decomposition of width `w` upper-bounds the rank of the `(S, Sᶜ)` coefficient matrix. -/
public theorem rank_relMatrix_le_of_hasSDecomposition [Fintype σ] [Field K]
    {blk : σ → Fin d} {S : Finset (Fin d)} {g : MvPolynomial σ K} {w : ℕ}
    (h : HasSDecomposition blk S g w) :
    (relMatrix blk S Sᶜ g).rank ≤ w := by
  classical
  rcases h with ⟨L, R, hL, hR, rfl⟩
  have hsum : relMatrix blk S Sᶜ (∑ j : Fin w, L j * R j) =
      ∑ j : Fin w, relMatrix blk S Sᶜ (L j * R j) := by
    ext r c
    simp [relMatrix]
  rw [hsum]
  have hrank_sum : ∀ (t : Finset (Fin w)),
      (∑ j ∈ t, relMatrix blk S Sᶜ (L j * R j)).rank ≤
        ∑ j ∈ t, (relMatrix blk S Sᶜ (L j * R j)).rank := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine (hrank_sum Finset.univ).trans ?_
  calc ∑ j : Fin w, (relMatrix blk S Sᶜ (L j * R j)).rank
      ≤ ∑ _j : Fin w, 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hdisj : Disjoint S Sᶜ := disjoint_compl_right
        have hcov : S ⊆ S ∪ Sᶜ := Finset.subset_union_left
        have hcov' : Sᶜ ⊆ S ∪ Sᶜ := Finset.subset_union_right
        have hmul := rank_relMatrix_mul (hL j) (hR j) hdisj hcov hcov'
        rw [hmul, Finset.inter_self, Finset.inter_self,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm]
        have h1 : (relMatrix blk S ∅ (L j)).rank ≤ 1 := by
          refine (Matrix.rank_le_card_width _).trans_eq ?_
          rw [card_blockChoice, Finset.prod_empty]
        have h2 : (relMatrix blk ∅ Sᶜ (R j)).rank ≤ 1 := by
          refine (Matrix.rank_le_card_height _).trans_eq ?_
          rw [card_blockChoice, Finset.prod_empty]
        exact Nat.mul_le_mul h1 h2
    _ = w := by simp

/-- Every set-multilinear polynomial `g` admits an `S`-decomposition of width equal to
`(relMatrix blk S Sᶜ g).rank`. -/
public theorem hasSDecomposition_rank_relMatrix [Fintype σ] [Field K]
    {blk : σ → Fin d} (S : Finset (Fin d)) {g : MvPolynomial σ K}
    (hg : IsSetMultilinear blk Finset.univ g) :
    HasSDecomposition blk S g (relMatrix blk S Sᶜ g).rank := by
  classical
  set r := (relMatrix blk S Sᶜ g).rank
  obtain ⟨C, D, hCD⟩ := (relMatrix blk S Sᶜ g).exists_eq_mul_rank
  let L : Fin r → MvPolynomial σ K := fun j =>
    ∑ x : BlockChoice blk S, monomial (blockMonomial blk S x) (C x j)
  let R : Fin r → MvPolynomial σ K := fun j =>
    ∑ y : BlockChoice blk Sᶜ, monomial (blockMonomial blk Sᶜ y) (D j y)
  have hL : ∀ j, IsSetMultilinear blk S (L j) := by
    intro j
    refine IsSetMultilinear.sum Finset.univ fun x _ => ?_
    intro m hm
    rw [mem_support_iff, coeff_monomial] at hm
    have heq : blockMonomial blk S x = m := by
      by_contra hne
      exact hm (ite_eq_right hne)
    exact ⟨x, heq⟩
  have hR : ∀ j, IsSetMultilinear blk Sᶜ (R j) := by
    intro j
    refine IsSetMultilinear.sum Finset.univ fun y _ => ?_
    intro m hm
    rw [mem_support_iff, coeff_monomial] at hm
    have heq : blockMonomial blk Sᶜ y = m := by
      by_contra hne
      exact hm (ite_eq_right hne)
    exact ⟨y, heq⟩
  refine ⟨L, R, hL, hR, ?_⟩
  have hsum_sm : IsSetMultilinear blk Finset.univ (∑ j : Fin r, L j * R j) := by
    refine IsSetMultilinear.sum Finset.univ fun j _ => ?_
    have hmul := (hL j).mul (hR j) disjoint_compl_right
    rwa [Finset.union_compl] at hmul
  ext m
  by_cases hm : ∃ z : BlockChoice blk Finset.univ, blockMonomial blk Finset.univ z = m
  · obtain ⟨z, rfl⟩ := hm
    set x : BlockChoice blk S := BlockChoice.restrict (Finset.subset_univ S) z
    set y : BlockChoice blk Sᶜ := BlockChoice.restrict (Finset.subset_univ Sᶜ) z
    have hmono : blockMonomial blk Finset.univ z =
        blockMonomial blk S x + blockMonomial blk Sᶜ y := by
      ext v
      rw [Finsupp.add_apply, blockMonomial_restrict_apply, blockMonomial_restrict_apply]
      by_cases hv : blk v ∈ S <;> simp [hv]
    rw [hmono, coeff_sum]
    have hLcoeff : ∀ j, (L j).coeff (blockMonomial blk S x) = C x j := by
      intro j
      simp only [L, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single x]
      · simp
      · intro x' _ hx'
        exact ite_eq_right fun heq => hx' (blockMonomial_injective blk S heq)
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hRcoeff : ∀ j, (R j).coeff (blockMonomial blk Sᶜ y) = D j y := by
      intro j
      simp only [R, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'
        exact ite_eq_right fun heq => hy' (blockMonomial_injective blk Sᶜ heq)
      · intro hy; exact absurd (Finset.mem_univ y) hy
    have hdisj : Disjoint S Sᶜ := disjoint_compl_right
    have hcov : S ⊆ S ∪ Sᶜ := Finset.subset_union_left
    have hcov' : Sᶜ ⊆ S ∪ Sᶜ := Finset.subset_union_right
    have hentry : g.coeff (blockMonomial blk S x + blockMonomial blk Sᶜ y) =
        ∑ j : Fin r, C x j * D j y := by
      have h1 := congrFun (congrFun hCD x) y
      rw [relMatrix_apply, Matrix.mul_apply] at h1
      exact h1
    rw [hentry]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod := coeff_mul_blockMonomial (hL j) (hR j) hdisj hcov hcov' x y
    have hmul_c : (L j * R j).coeff (blockMonomial blk S x + blockMonomial blk Sᶜ y) =
        (L j).coeff (blockMonomial blk S x) * (R j).coeff (blockMonomial blk Sᶜ y) := by
      have h1 : blockMonomial blk (S ∩ S) (BlockChoice.restrict Finset.inter_subset_left x) =
          blockMonomial blk S x := by
        ext v
        rw [blockMonomial_restrict_apply]
        by_cases hv : blk v ∈ S <;> simp [hv, blockMonomial_apply_of_notMem]
      have h2 : blockMonomial blk (Sᶜ ∩ S)
          (BlockChoice.restrict Finset.inter_subset_left y) = 0 := by
        ext v
        rw [blockMonomial_restrict_apply]
        simp
      have h3 : blockMonomial blk (S ∩ Sᶜ)
          (BlockChoice.restrict Finset.inter_subset_left x) = 0 := by
        ext v
        rw [blockMonomial_restrict_apply]
        simp
      have h4 : blockMonomial blk (Sᶜ ∩ Sᶜ) (BlockChoice.restrict Finset.inter_subset_left y) =
          blockMonomial blk Sᶜ y := by
        ext v
        rw [blockMonomial_restrict_apply]
        by_cases hv : blk v ∈ Sᶜ <;> simp [hv, blockMonomial_apply_of_notMem]
      rw [hprod, h1, h2, h3, h4, add_zero, zero_add]
    rw [hmul_c, hLcoeff j, hRcoeff j]
  · have h1 : g.coeff m = 0 := by
      by_contra hne
      exact hm (hg m (mem_support_iff.mpr hne))
    have h2 : (∑ j : Fin r, L j * R j).coeff m = 0 := by
      by_contra hne
      exact hm (hsum_sm m (mem_support_iff.mpr hne))
    rw [h1, h2]

/-- The minimum `S`-decomposition width of any set-multilinear polynomial equals the rank of
its `(S, Sᶜ)` bipartite coefficient matrix. -/
public theorem minSDecompWidth_eq_rank_relMatrix [Fintype σ] [Field K]
    {blk : σ → Fin d} (S : Finset (Fin d)) {g : MvPolynomial σ K}
    (hg : IsSetMultilinear blk Finset.univ g) :
    minSDecompWidth blk S g = (relMatrix blk S Sᶜ g).rank := by
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le (hasSDecomposition_rank_relMatrix S hg)
  · exact le_csInf ⟨_, hasSDecomposition_rank_relMatrix S hg⟩
      fun w hw => rank_relMatrix_le_of_hasSDecomposition hw

end SDecomposition

section RankWidthBarrier

variable {σ K : Type*} [Fintype σ] [Field K] {d : ℕ}

private theorem card_blockChoice_uniform {blk : σ → Fin d} {n : ℕ}
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = n) (S : Finset (Fin d)) :
    Fintype.card (BlockChoice blk S) = n ^ S.card := by
  rw [card_blockChoice, Finset.prod_congr rfl fun i _ => hblk i, Finset.prod_const]

private theorem relRank_le_pow_half_imbalance {blk : σ → Fin d} {n : ℕ} (hn : 1 ≤ n)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = n)
    (A S : Finset (Fin d)) (f : MvPolynomial σ K) :
    relRank blk (A ∩ S) (Aᶜ ∩ S) f ≤
      (n : ℝ) ^ (-((((A ∩ S).card : ℤ) - ((Aᶜ ∩ S).card : ℤ)).natAbs : ℝ) / 2) := by
  set a := (A ∩ S).card
  set b := (Aᶜ ∩ S).card
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcardA : (Fintype.card (BlockChoice blk (A ∩ S)) : ℝ) = (n : ℝ) ^ (a : ℝ) := by
    rw [card_blockChoice_uniform hblk, Nat.cast_pow, Real.rpow_natCast]
  have hcardB : (Fintype.card (BlockChoice blk (Aᶜ ∩ S)) : ℝ) = (n : ℝ) ^ (b : ℝ) := by
    rw [card_blockChoice_uniform hblk, Nat.cast_pow, Real.rpow_natCast]
  have habs : ((((a : ℤ) - (b : ℤ)).natAbs : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
    have h1 : (((((a : ℤ) - (b : ℤ)).natAbs : ℕ) : ℤ) : ℝ) = ((|(a : ℤ) - (b : ℤ)| : ℤ) : ℝ) := by
      rw [Int.abs_eq_natAbs]
    simp only [Int.cast_natCast, Int.cast_abs, Int.cast_sub] at h1
    exact h1
  by_cases hab : a ≤ b
  · refine (relRank_le_sqrt_rows_div_cols blk _ _ f).trans_eq ?_
    rw [hcardA, hcardB, ← Real.rpow_sub hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    congr 1
    rw [habs, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hab))]
    ring
  · refine (relRank_le_sqrt_cols_div_rows blk _ _ f).trans_eq ?_
    rw [hcardA, hcardB, ← Real.rpow_sub hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
    congr 1
    have hba : b ≤ a := Nat.le_of_not_le hab
    rw [habs, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba))]
    ring

/-- Imbalance-width inequality for set-multilinear polynomials over uniform blocks of size `n ≥ 1`:
for any balanced bipartition `(A, Aᶜ)` (`A.card = Aᶜ.card`) and any width-`w` `S`-decomposition
of `g`, `relRank blk A Aᶜ g * n ^ |(A ∩ S).card - (Aᶜ ∩ S).card| ≤ w`. -/
public theorem key_rank_inequality_uniform {blk : σ → Fin d} {n : ℕ} (hn : 1 ≤ n)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = n)
    {A S : Finset (Fin d)} (hbal : A.card = Aᶜ.card) {g : MvPolynomial σ K} {w : ℕ}
    (hdec : HasSDecomposition blk S g w) :
    relRank blk A Aᶜ g *
        (n : ℝ) ^ ((((A ∩ S).card : ℤ) - ((Aᶜ ∩ S).card : ℤ)).natAbs) ≤ (w : ℝ) := by
  classical
  rcases hdec with ⟨L, R, hL, hR, rfl⟩
  have hbal_diff : ((A ∩ Sᶜ).card : ℤ) - ((Aᶜ ∩ Sᶜ).card : ℤ) =
      -(((A ∩ S).card : ℤ) - ((Aᶜ ∩ S).card : ℤ)) := by
    have hA : (A ∩ S).card + (A ∩ Sᶜ).card = A.card := by
      have hdisj : Disjoint (A ∩ S) (A ∩ Sᶜ) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.disjoint_left.mp disjoint_compl_right (Finset.mem_inter.mp hx1).2
            (Finset.mem_inter.mp hx2).2
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ]
    have hAc : (Aᶜ ∩ S).card + (Aᶜ ∩ Sᶜ).card = Aᶜ.card := by
      have hdisj : Disjoint (Aᶜ ∩ S) (Aᶜ ∩ Sᶜ) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.disjoint_left.mp disjoint_compl_right (Finset.mem_inter.mp hx1).2
            (Finset.mem_inter.mp hx2).2
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
        Finset.union_compl, Finset.inter_univ]
    omega
  set m : ℕ := (((A ∩ S).card : ℤ) - ((Aᶜ ∩ S).card : ℤ)).natAbs
  have hm_compl : (((A ∩ Sᶜ).card : ℤ) - ((Aᶜ ∩ Sᶜ).card : ℤ)).natAbs = m := by
    rw [hbal_diff, Int.natAbs_neg]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hterm : ∀ j : Fin w, relRank blk A Aᶜ (L j * R j) ≤ (n : ℝ) ^ (-(m : ℝ)) := by
    intro j
    have hmul : relRank blk A Aᶜ (L j * R j) =
        relRank blk (A ∩ S) (Aᶜ ∩ S) (L j) * relRank blk (A ∩ Sᶜ) (Aᶜ ∩ Sᶜ) (R j) := by
      refine relRank_mul (hL j) (hR j) disjoint_compl_right ?_ ?_ <;>
        rw [Finset.union_compl] <;> exact Finset.subset_univ _
    rw [hmul]
    have h1 := relRank_le_pow_half_imbalance hn hblk A S (L j)
    have h2 := relRank_le_pow_half_imbalance hn hblk A Sᶜ (R j)
    rw [hm_compl] at h2
    calc relRank blk (A ∩ S) (Aᶜ ∩ S) (L j) * relRank blk (A ∩ Sᶜ) (Aᶜ ∩ Sᶜ) (R j)
        ≤ (n : ℝ) ^ (-(m : ℝ) / 2) * (n : ℝ) ^ (-(m : ℝ) / 2) :=
          mul_le_mul h1 h2 (relRank_nonneg _ _ _ _) (by positivity)
      _ = (n : ℝ) ^ (-(m : ℝ)) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
  have hsum_le : ∀ (t : Finset (Fin w)),
      relRank blk A Aᶜ (∑ j ∈ t, L j * R j) ≤ ∑ j ∈ t, relRank blk A Aᶜ (L j * R j) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (relRank_add_le blk A Aᶜ _ _).trans (add_le_add le_rfl ih)
  have hrel : relRank blk A Aᶜ (∑ j : Fin w, L j * R j) ≤ (w : ℝ) * (n : ℝ) ^ (-(m : ℝ)) := by
    calc relRank blk A Aᶜ (∑ j : Fin w, L j * R j)
        ≤ ∑ j : Fin w, relRank blk A Aᶜ (L j * R j) := hsum_le Finset.univ
      _ ≤ ∑ _j : Fin w, (n : ℝ) ^ (-(m : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
      _ = (w : ℝ) * (n : ℝ) ^ (-(m : ℝ)) := by simp
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  calc relRank blk A Aᶜ (∑ j : Fin w, L j * R j) * (n : ℝ) ^ m
      ≤ ((w : ℝ) * (n : ℝ) ^ (-(m : ℝ))) * (n : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hrel hpow_pos.le
    _ = (w : ℝ) * ((n : ℝ) ^ (-(m : ℝ)) * (n : ℝ) ^ (m : ℝ)) := by
        rw [Real.rpow_natCast, mul_assoc]
    _ = (w : ℝ) := by
        rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Full-rank width lower bound: if `relRank blk A Aᶜ g = 1` for every balanced block subset `A`
of size `d / 2` (with `d` even and uniform block size `n ≥ 1`), then every `S`-decomposition of
`g` has width at least `n ^ min |S| (d - |S|)`. -/
public theorem strong_barrier_uniform {blk : σ → Fin d} {n : ℕ} (hn : 1 ≤ n)
    (hblk : ∀ i : Fin d, Fintype.card {x : σ // blk x = i} = n)
    (hd : Even d) {g : MvPolynomial σ K}
    (hfull : ∀ A : Finset (Fin d), A.card = d / 2 → relRank blk A Aᶜ g = 1)
    (S : Finset (Fin d)) {w : ℕ} (hdec : HasSDecomposition blk S g w) :
    n ^ min S.card (d - S.card) ≤ w := by
  have hhalf : ∀ T : Finset (Fin d), T.card ≤ d / 2 → HasSDecomposition blk T g w →
      n ^ T.card ≤ w := by
    intro T hT hTdec
    have hcompl_card : Tᶜ.card = d - T.card := by
      have := Finset.card_add_card_compl T
      rw [Fintype.card_fin] at this
      omega
    have hle : d / 2 - T.card ≤ Tᶜ.card := by
      rcases hd with ⟨m, rfl⟩
      omega
    obtain ⟨U, hUT, hUcard⟩ := Finset.exists_subset_card_eq hle
    have hdisj : Disjoint T U :=
      Finset.disjoint_left.mpr fun x hxT hxU =>
        Finset.mem_compl.mp (hUT hxU) hxT
    set A := T ∪ U
    have hAcard : A.card = d / 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hUcard]
      omega
    have hbal : A.card = Aᶜ.card := by
      have := Finset.card_add_card_compl A
      rw [Fintype.card_fin, hAcard] at this
      rcases hd with ⟨m, rfl⟩
      omega
    have hkey := key_rank_inequality_uniform hn hblk hbal hTdec
    rw [hfull A hAcard, one_mul] at hkey
    have hAT : A ∩ T = T := Finset.inter_eq_right.mpr Finset.subset_union_left
    have hAcT : Aᶜ ∩ T = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_compl, Finset.notMem_empty, iff_false, not_and]
      intro hxA hxT
      exact hxA (Finset.mem_union_left U hxT)
    rw [hAT, hAcT, Finset.card_empty] at hkey
    simp only [Nat.cast_zero, sub_zero, Int.natAbs_natCast] at hkey
    exact_mod_cast hkey
  by_cases hS : S.card ≤ d - S.card
  · have hmin : min S.card (d - S.card) = S.card := min_eq_left hS
    rw [hmin]
    refine hhalf S ?_ hdec
    rcases hd with ⟨m, rfl⟩
    omega
  · have hS' : d - S.card ≤ S.card := Nat.le_of_not_le hS
    have hmin : min S.card (d - S.card) = d - S.card := min_eq_right hS'
    have hSc : Sᶜ.card = d - S.card := by
      have := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at this
      omega
    rw [hmin, ← hSc]
    refine hhalf Sᶜ ?_ hdec.compl
    rcases hd with ⟨m, rfl⟩
    omega

end RankWidthBarrier

end CslibFrontier.Computability.Circuit.Arithmetic
