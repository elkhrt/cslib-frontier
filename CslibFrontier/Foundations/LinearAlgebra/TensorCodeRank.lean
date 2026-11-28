module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor Codes, Support Overlap, Symmetric Rank-1 Matrices, and Rank-1 Weight Testing

This module proves finite-field linear-algebraic and coding-theoretic bounds connecting matrix
rank, support overlap of linear codewords, tensor-product codes, and Hamming weight of linear
transformations `C * X * Cᵀ` for `ε`-balanced linear codes.

## Main definitions

* `CslibFrontier.LinearAlgebra.matrixHammingWeight`: number of nonzero entries of a matrix.
* `CslibFrontier.LinearAlgebra.matrixTensorCode`: the tensor product `U ⊗ V` of linear codes
  `U ⊆ F ^ n` and `V ⊆ F ^ m`, consisting of matrices with rows in `V` and columns in `U`.
* `CslibFrontier.LinearAlgebra.vecSupport`: the support `Finset` of a finite vector.
* `CslibFrontier.LinearAlgebra.IsEpsBalanced`: linear maps sending every nonzero vector to a
  codeword of Hamming weight in `[d, (1 + ε) * d]`.

## Main results

* `CslibFrontier.LinearAlgebra.mul_card_union_vecSupport_ge`: any two linearly independent vectors
  `x, y` in a linear code over `F_q` of minimum weight `≥ d` satisfy
  `(q + 1) * d ≤ q * |supp(x) ∪ supp(y)|`.
* `CslibFrontier.LinearAlgebra.matrixHammingWeight_ge_of_rank_ge_two`: every matrix `M ∈ U ⊗ U` of
  rank at least `2` has Hamming weight at least `(1 + 1 / |F|) * d ^ 2`.
* `CslibFrontier.LinearAlgebra.exists_vecMulVec_of_rank_eq_one` and
  `CslibFrontier.LinearAlgebra.symmetric_rank_one_eq_smul_vecMulVec`: rank-1 and symmetric rank-1
  outer-product factorizations over arbitrary fields.
* `CslibFrontier.LinearAlgebra.rank_mul_mul_transpose_eq`: congruence by a full-column-rank matrix
  preserves rank.
* `CslibFrontier.LinearAlgebra.rank_one_testing`: Hamming weight gap separating rank-1 matrices
  from matrices of rank at least `2` under `X ↦ C * X * Cᵀ` for an `ε`-balanced code `C`.
-/

public section

namespace CslibFrontier.LinearAlgebra

open Finset Matrix Submodule

/-- The Hamming weight of a matrix `M : Matrix ι κ F` as the number of nonzero entries. -/
def matrixHammingWeight {ι κ F : Type*} [Fintype ι] [Fintype κ] [Zero F] [DecidableEq F]
    (M : Matrix ι κ F) : ℕ :=
  (Finset.univ.filter fun p : ι × κ => M p.1 p.2 ≠ 0).card

/-- `matrixHammingWeight M` equals the Hamming norm of `M` viewed as a word on `ι × κ`. -/
theorem matrixHammingWeight_eq_hammingNorm {ι κ F : Type*} [Fintype ι] [Fintype κ]
    [Zero F] [DecidableEq F] (M : Matrix ι κ F) :
    matrixHammingWeight M = hammingNorm (fun p : ι × κ => M p.1 p.2) := by
  rfl

/-- `matrixHammingWeight M` is the sum of the Hamming weights of its rows. -/
theorem matrixHammingWeight_eq_sum_rows {ι κ F : Type*} [Fintype ι] [Fintype κ]
    [Zero F] [DecidableEq F] (M : Matrix ι κ F) :
    matrixHammingWeight M = ∑ i : ι, hammingNorm (M i) := by
  simp only [matrixHammingWeight, hammingNorm, Finset.card_filter]
  exact Fintype.sum_prod_type _

/-- The Hamming weight of an outer product `Matrix.vecMulVec u v` is the product of the Hamming
weights of `u` and `v`. -/
theorem matrixHammingWeight_vecMulVec {ι κ F : Type*} [Fintype ι] [Fintype κ]
    [MulZeroClass F] [NoZeroDivisors F] [DecidableEq F] (u : ι → F) (v : κ → F) :
    matrixHammingWeight (Matrix.vecMulVec u v) = hammingNorm u * hammingNorm v := by
  simp only [matrixHammingWeight, hammingNorm]
  have h : (Finset.univ.filter fun p : ι × κ => Matrix.vecMulVec u v p.1 p.2 ≠ 0) =
      (Finset.univ.filter fun i : ι => u i ≠ 0) ×ˢ (Finset.univ.filter fun j : κ => v j ≠ 0) := by
    ext ⟨i, j⟩
    simp [Matrix.vecMulVec_apply]
  rw [h, Finset.card_product]

/-- The matrix tensor product `U ⊗ V ⊆ F ^ (n × m)` of two subspaces `U ⊆ F ^ n` and `V ⊆ F ^ m`:
matrices whose every row lies in `V` and every column lies in `U`. -/
def matrixTensorCode {F : Type*} [Semiring F] {n m : ℕ}
    (U : Submodule F (Fin n → F)) (V : Submodule F (Fin m → F)) :
    Submodule F (Matrix (Fin n) (Fin m) F) where
  carrier := {M | (∀ i : Fin n, M i ∈ V) ∧ (∀ j : Fin m, M.col j ∈ U)}
  add_mem' {_ _} hM hN :=
    ⟨fun i => V.add_mem (hM.1 i) (hN.1 i), fun j => U.add_mem (hM.2 j) (hN.2 j)⟩
  zero_mem' := ⟨fun _ => V.zero_mem, fun _ => U.zero_mem⟩
  smul_mem' c {_} hM :=
    ⟨fun i => V.smul_mem c (hM.1 i), fun j => U.smul_mem c (hM.2 j)⟩

/-- Membership characterization of `matrixTensorCode U V`. -/
theorem mem_matrixTensorCode_iff {F : Type*} [Semiring F] {n m : ℕ}
    {U : Submodule F (Fin n → F)} {V : Submodule F (Fin m → F)}
    {M : Matrix (Fin n) (Fin m) F} :
    M ∈ matrixTensorCode U V ↔ (∀ i : Fin n, M i ∈ V) ∧ (∀ j : Fin m, M.col j ∈ U) := by
  rfl

/-- An outer product `u vᵀ` with `u ∈ U` and `v ∈ V` lies in `matrixTensorCode U V`. -/
theorem vecMulVec_mem_matrixTensorCode {F : Type*} [CommSemiring F] {n m : ℕ}
    {U : Submodule F (Fin n → F)} {V : Submodule F (Fin m → F)}
    {u : Fin n → F} {v : Fin m → F} (hu : u ∈ U) (hv : v ∈ V) :
    Matrix.vecMulVec u v ∈ matrixTensorCode U V := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have hrow : Matrix.vecMulVec u v i = u i • v := funext fun _ => rfl
    rw [hrow]
    exact V.smul_mem (u i) hv
  · have hcol : (Matrix.vecMulVec u v).col j = v j • u :=
      funext fun i => mul_comm (u i) (v j)
    rw [hcol]
    exact U.smul_mem (v j) hu

/-- The support of a vector `x : Fin n → F` as a `Finset (Fin n)`. -/
def vecSupport {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ 0

/-- The cardinality of `vecSupport x` is `hammingNorm x`. -/
theorem card_vecSupport {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (x : Fin n → F) :
    (vecSupport x).card = hammingNorm x := by
  rfl

/-- Support-union lower bound for linearly independent codewords: for any subspace `U ⊆ F ^ n`
over a finite field `F` of size `q` with nonzero-word weight lower bound `d`, any two linearly
independent vectors `x, y ∈ U` satisfy `(q + 1) * d ≤ q * |supp(x) ∪ supp(y)|`. -/
theorem mul_card_union_vecSupport_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {U : Submodule F (Fin n → F)} {d : ℕ}
    (hd : ∀ u ∈ U, u ≠ 0 → d ≤ hammingNorm u)
    {x y : Fin n → F} (hx : x ∈ U) (hy : y ∈ U)
    (hli : LinearIndependent F ![x, y]) :
    (Fintype.card F + 1) * d ≤ Fintype.card F * (vecSupport x ∪ vecSupport y).card := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hx0 : x ≠ 0 := hli.ne_zero (0 : Fin 2)
  have hy0 : y ≠ 0 := hli.ne_zero (1 : Fin 2)
  set Sx := vecSupport x
  set Sy := vecSupport y
  set B := Sx ∩ Sy
  set A := (Sx ∪ Sy) \ B
  have hdisj : Disjoint A B := disjoint_sdiff_self_left
  have hunion : A ∪ B = Sx ∪ Sy := Finset.sdiff_union_of_subset Finset.inter_subset_union
  have hcard_union : (Sx ∪ Sy).card = A.card + B.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have h1 : 2 * d ≤ A.card + 2 * B.card := by
    have hsum := Finset.card_union_add_card_inter Sx Sy
    have hdx : d ≤ Sx.card := by rw [card_vecSupport]; exact hd x hx hx0
    have hdy : d ≤ Sy.card := by rw [card_vecSupport]; exact hd y hy hy0
    have hB : B.card = (Sx ∩ Sy).card := rfl
    omega
  set Fnz : Finset F := Finset.univ.filter fun c : F => c ≠ 0
  have hFnz_card : Fnz.card = q - 1 := by
    have hcompl : Fnz = Finset.univ.erase (0 : F) := by
      ext c; simp [Fnz, Finset.mem_erase]
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hFnz_ne : Fnz.Nonempty := Finset.card_pos.1 (by omega)
  have hsum_ratios : ∑ c ∈ Fnz, (B.filter fun i => x i = c * y i).card = B.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Fnz, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, hi, _⟩; exact hi
      · intro hi
        have hxi : x i ≠ 0 := (Finset.mem_filter.1 (Finset.mem_inter.1 hi).1).2
        have hyi : y i ≠ 0 := (Finset.mem_filter.1 (Finset.mem_inter.1 hi).2).2
        exact ⟨x i / y i, div_ne_zero hxi hyi, hi, (div_mul_cancel₀ (x i) hyi).symm⟩
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have hyi : y i ≠ 0 := (Finset.mem_filter.1 (Finset.mem_inter.1
        (Finset.mem_filter.1 hi₁).1).2).2
      have h1' := (Finset.mem_filter.1 hi₁).2
      have h2' := (Finset.mem_filter.1 hi₂).2
      exact hne (mul_right_cancel₀ hyi (h1'.symm.trans h2'))
  obtain ⟨c, hcFnz, hcmax⟩ :=
    Finset.exists_max_image Fnz (fun c => (B.filter fun i => x i = c * y i).card) hFnz_ne
  set k := (B.filter fun i => x i = c * y i).card
  have hkc : B.card ≤ (q - 1) * k := by
    calc B.card = ∑ a ∈ Fnz, (B.filter fun i => x i = a * y i).card := hsum_ratios.symm
      _ ≤ ∑ _a ∈ Fnz, k := Finset.sum_le_sum fun a ha => hcmax a ha
      _ = Fnz.card * k := by rw [Finset.sum_const, smul_eq_mul]
      _ = (q - 1) * k := by rw [hFnz_card]
  have hsub_ne : x - c • y ≠ 0 := by
    intro h0
    have hcomb : (1 : F) • ![x, y] 0 + (-c) • ![x, y] 1 = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, ← sub_eq_add_neg]
      exact h0
    have hli0 := (Fintype.linearIndependent_iff.1 hli) ![1, -c] (by
      simpa [Fin.sum_univ_two] using hcomb) 0
    exact one_ne_zero hli0
  have hsub_mem : x - c • y ∈ U := U.sub_mem hx (U.smul_mem c hy)
  have hsub_supp : vecSupport (x - c • y) ⊆ (Sx ∪ Sy) \ (B.filter fun i => x i = c * y i) := by
    intro i hi
    simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
    · by_contra hnot
      simp only [Finset.mem_union, Sx, Sy, vecSupport, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_not] at hnot
      exact hi (by simp [hnot.1, hnot.2])
    · intro hcancel
      exact hi (sub_eq_zero.2 (Finset.mem_filter.1 hcancel).2)
  have hsub_le : d ≤ (Sx ∪ Sy).card - k := by
    have hd_sub : d ≤ (vecSupport (x - c • y)).card := by
      rw [card_vecSupport]; exact hd _ hsub_mem hsub_ne
    have hcard_le := Finset.card_le_card hsub_supp
    have hfilt_sub : B.filter (fun i => x i = c * y i) ⊆ Sx ∪ Sy :=
      (Finset.filter_subset _ _).trans Finset.inter_subset_union
    rw [Finset.card_sdiff_of_subset hfilt_sub] at hcard_le
    exact hd_sub.trans hcard_le
  have hkle : k ≤ (Sx ∪ Sy).card :=
    Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.inter_subset_union)
  have h2 : (q - 1) * d + B.card ≤ (q - 1) * (A.card + B.card) := by
    have hm : (q - 1) * d + (q - 1) * k ≤ (q - 1) * (Sx ∪ Sy).card := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (q - 1) (by omega)
    rw [hcard_union] at hm
    omega
  rw [hcard_union]
  have hq1 : 1 ≤ q := by omega
  zify [hq1] at h1 h2 ⊢
  nlinarith

/-- A matrix of rank at least `2` over a field has two linearly independent columns. -/
theorem exists_linearIndependent_cols_of_two_le_rank {F : Type*} [Field F] {n m : ℕ}
    {M : Matrix (Fin n) (Fin m) F} (hrk : 2 ≤ M.rank) :
    ∃ j₁ j₂ : Fin m, LinearIndependent F ![M.col j₁, M.col j₂] := by
  have hfr : 2 ≤ Module.finrank F (Submodule.span F (Set.range M.col)) := by
    have hrange : LinearMap.range M.mulVecLin = Submodule.span F (Set.range M.col) :=
      Matrix.range_mulVecLin M
    rw [Matrix.rank, hrange] at hrk
    exact hrk
  have hnot : ¬ ∃ c : Fin n → F, Submodule.span F (Set.range M.col) ≤ Submodule.span F {c} := by
    rintro ⟨c, hc⟩
    have hc_le : Module.finrank F (Submodule.span F {c}) ≤ 1 := by
      by_cases hc0 : c = 0
      · rw [hc0, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton hc0]
    have hle : Module.finrank F (Submodule.span F (Set.range M.col)) ≤ 1 :=
      (Submodule.finrank_mono hc).trans hc_le
    omega
  have hne : ∃ j₁ : Fin m, M.col j₁ ≠ 0 := by
    by_contra h
    push Not at h
    apply hnot
    refine ⟨0, Submodule.span_le.2 ?_⟩
    rintro _ ⟨j, rfl⟩
    simp [h j]
  obtain ⟨j₁, hj₁⟩ := hne
  have hne2 : ∃ j₂ : Fin m, M.col j₂ ∉ Submodule.span F {M.col j₁} := by
    by_contra h
    push Not at h
    apply hnot
    refine ⟨M.col j₁, Submodule.span_le.2 ?_⟩
    rintro _ ⟨j, rfl⟩
    exact h j
  obtain ⟨j₂, hj₂⟩ := hne2
  refine ⟨j₁, j₂, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcomb : g 0 • M.col j₁ + g 1 • M.col j₂ = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply hj₂
    rw [Submodule.mem_span_singleton]
    refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
    have h2 : g 1 • M.col j₂ = -(g 0 • M.col j₁) := eq_neg_of_add_eq_zero_right hcomb
    calc (-(g 1)⁻¹ * g 0) • M.col j₁
        = (g 1)⁻¹ • (-(g 0 • M.col j₁)) := by rw [neg_mul, neg_smul, smul_neg, mul_smul]
      _ = (g 1)⁻¹ • (g 1 • M.col j₂) := by rw [h2]
      _ = M.col j₂ := inv_smul_smul₀ h1 _
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero, smul_eq_zero] at hcomb
    exact hcomb.resolve_right hj₁
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Every matrix `M ∈ U ⊗ U` of rank at least `2` over a finite field `F` of size `q`, where `U`
has nonzero-word Hamming weight lower bound `d`, has Hamming weight at least
`(1 + 1 / q) * d ^ 2`. -/
theorem matrixHammingWeight_ge_of_rank_ge_two {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} {U : Submodule F (Fin n → F)} {d : ℕ}
    (hd : ∀ u ∈ U, u ≠ 0 → d ≤ hammingNorm u)
    {M : Matrix (Fin n) (Fin n) F} (hM : M ∈ matrixTensorCode U U) (hrk : 2 ≤ M.rank) :
    (1 + 1 / (Fintype.card F : ℝ)) * (d : ℝ) ^ 2 ≤ (matrixHammingWeight M : ℝ) := by
  obtain ⟨j₁, j₂, hli⟩ := exists_linearIndependent_cols_of_two_le_rank hrk
  have hover := mul_card_union_vecSupport_ge hd (hM.2 j₁) (hM.2 j₂) hli
  set S := vecSupport (M.col j₁) ∪ vecSupport (M.col j₂)
  have hrow_ge : S.card * d ≤ matrixHammingWeight M := by
    rw [matrixHammingWeight_eq_sum_rows]
    calc S.card * d = ∑ _i ∈ S, d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ S, hammingNorm (M i) := Finset.sum_le_sum fun i hi => by
          refine hd (M i) (hM.1 i) ?_
          intro hrow0
          rcases Finset.mem_union.1 hi with h1 | h2
          · exact (Finset.mem_filter.1 h1).2 (congrFun hrow0 j₁)
          · exact (Finset.mem_filter.1 h2).2 (congrFun hrow0 j₂)
      _ ≤ ∑ i : Fin n, hammingNorm (M i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hint : (Fintype.card F + 1) * d * d ≤ Fintype.card F * matrixHammingWeight M := by
    calc (Fintype.card F + 1) * d * d
        ≤ Fintype.card F * S.card * d := Nat.mul_le_mul_right d hover
      _ = Fintype.card F * (S.card * d) := mul_assoc _ _ _
      _ ≤ Fintype.card F * matrixHammingWeight M := Nat.mul_le_mul_left _ hrow_ge
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hreal : ((Fintype.card F : ℝ) + 1) * (d : ℝ) * (d : ℝ) ≤
      (Fintype.card F : ℝ) * (matrixHammingWeight M : ℝ) := by
    exact_mod_cast hint
  have hmul : (1 + 1 / (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) = (Fintype.card F : ℝ) + 1 := by
    field_simp
  nlinarith

/-- Every rank-1 matrix over a field factors as an outer product `u vᵀ` with `u ≠ 0` and `v ≠ 0`. -/
theorem exists_vecMulVec_of_rank_eq_one {F : Type*} [Field F] {n m : ℕ}
    {X : Matrix (Fin n) (Fin m) F} (hrk : X.rank = 1) :
    ∃ (u : Fin n → F) (v : Fin m → F), u ≠ 0 ∧ v ≠ 0 ∧ X = Matrix.vecMulVec u v := by
  have hrange : LinearMap.range X.mulVecLin = Submodule.span F (Set.range X.col) :=
    Matrix.range_mulVecLin X
  have hfr : Module.finrank F (Submodule.span F (Set.range X.col)) = 1 := by
    rw [Matrix.rank, hrange] at hrk
    exact hrk
  have hne : ∃ j₀ : Fin m, X.col j₀ ≠ 0 := by
    by_contra h
    push Not at h
    have hbot : Submodule.span F (Set.range X.col) = ⊥ :=
      Submodule.span_eq_bot.2 (by rintro _ ⟨j, rfl⟩; exact h j)
    rw [hbot, finrank_bot] at hfr
    exact zero_ne_one hfr
  obtain ⟨j₀, hj₀⟩ := hne
  have hle : Submodule.span F {X.col j₀} ≤ Submodule.span F (Set.range X.col) :=
    Submodule.span_mono (Set.singleton_subset_iff.2 ⟨j₀, rfl⟩)
  have heq : Submodule.span F {X.col j₀} = Submodule.span F (Set.range X.col) :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hj₀, hfr])
  have hcol : ∀ j : Fin m, ∃ c : F, c • X.col j₀ = X.col j := fun j =>
    Submodule.mem_span_singleton.1 (heq.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose v hv using hcol
  refine ⟨X.col j₀, v, hj₀, ?_, ?_⟩
  · intro hv0
    have := hv j₀
    rw [hv0, Pi.zero_apply, zero_smul] at this
    exact hj₀ this.symm
  · ext i j
    have h := congrFun (hv j) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.vecMulVec_apply] at h ⊢
    rw [mul_comm, h]

/-- Every symmetric rank-1 matrix over any field `F` has the form `α • (u uᵀ)` with `α ≠ 0` and
`u ≠ 0` (covering both characteristic `2` and odd characteristic). -/
theorem symmetric_rank_one_eq_smul_vecMulVec {F : Type*} [Field F] {n : ℕ}
    {X : Matrix (Fin n) (Fin n) F} (hsym : Xᵀ = X) (hrk : X.rank = 1) :
    ∃ (α : F) (u : Fin n → F), α ≠ 0 ∧ u ≠ 0 ∧ X = α • Matrix.vecMulVec u u := by
  obtain ⟨u, v, hu0, hv0, hX⟩ := exists_vecMulVec_of_rank_eq_one hrk
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hu0
  have hv_eq : ∀ j : Fin n, v j = (v i₀ / u i₀) * u j := fun j => by
    have hsym_ij := congrFun (congrFun hsym j) i₀
    rw [Matrix.transpose_apply, hX, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply] at hsym_ij
    calc v j = (u i₀ * v j) / u i₀ := (mul_div_cancel_left₀ (v j) hi₀).symm
      _ = (u j * v i₀) / u i₀ := by rw [hsym_ij]
      _ = (v i₀ / u i₀) * u j := by ring
  have hα : v i₀ / u i₀ ≠ 0 := by
    intro h0
    apply hv0
    ext j
    rw [hv_eq j, h0, zero_mul, Pi.zero_apply]
  refine ⟨v i₀ / u i₀, u, hα, hu0, ?_⟩
  ext i j
  rw [hX, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hv_eq j]
  ring

/-- Left and right multiplication by a full-column-rank matrix `C` preserves matrix rank:
`rank (C * X * Cᵀ) = rank X`. -/
theorem rank_mul_mul_transpose_eq {F : Type*} [Field F] {N n : ℕ}
    {C : Matrix (Fin N) (Fin n) F} (hC : Function.Injective C.mulVecLin)
    (X : Matrix (Fin n) (Fin n) F) :
    (C * X * Cᵀ).rank = X.rank := by
  have h1 : (C * X).rank = X.rank := by
    rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective C.mulVecLin hC _).finrank_eq.symm
  have h2 : (C * X * Cᵀ).rank = (C * X).rank := by
    rw [← Matrix.rank_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp]
    rw [(Submodule.equivMapOfInjective C.mulVecLin hC _).finrank_eq.symm]
    exact Matrix.rank_transpose (C * X)
  exact h2.trans h1

/-- Every matrix `C * X * Cᵀ` lies in `U ⊗ U` where `U = range C.mulVecLin`. -/
theorem mul_mul_transpose_mem_matrixTensorCode {F : Type*} [CommRing F] {N n : ℕ}
    (C : Matrix (Fin N) (Fin n) F) (X : Matrix (Fin n) (Fin n) F) :
    C * X * Cᵀ ∈ matrixTensorCode (LinearMap.range C.mulVecLin) (LinearMap.range C.mulVecLin) := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine ⟨(C * X) i, ?_⟩
    ext k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  · refine ⟨(X * Cᵀ).col j, ?_⟩
    ext i
    rw [Matrix.mul_assoc]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.col_apply]

/-- A linear map `C : F ^ n →ₗ[F] F ^ N` is `ε`-balanced with distance parameter `d` if every
nonzero `x ∈ F ^ n` satisfies `d ≤ ‖C x‖₀ ≤ (1 + ε) * d`. -/
def IsEpsBalanced {F : Type*} [Semiring F] [DecidableEq F] {n N : ℕ}
    (C : (Fin n → F) →ₗ[F] (Fin N → F)) (ε : ℝ) (d : ℕ) : Prop :=
  ∀ x : Fin n → F, x ≠ 0 → (d : ℝ) ≤ (hammingNorm (C x) : ℝ) ∧
    (hammingNorm (C x) : ℝ) ≤ (1 + ε) * (d : ℝ)

/-- Unfolding characterization of `IsEpsBalanced`. -/
theorem isEpsBalanced_iff {F : Type*} [Semiring F] [DecidableEq F] {n N : ℕ}
    (C : (Fin n → F) →ₗ[F] (Fin N → F)) (ε : ℝ) (d : ℕ) :
    IsEpsBalanced C ε d ↔
      ∀ x : Fin n → F, x ≠ 0 → (d : ℝ) ≤ (hammingNorm (C x) : ℝ) ∧
        (hammingNorm (C x) : ℝ) ≤ (1 + ε) * (d : ℝ) := by
  rfl

/-- An `ε`-balanced linear code with `d ≥ 1` is injective. -/
theorem IsEpsBalanced.injective {F : Type*} [Ring F] [DecidableEq F] {n N : ℕ}
    {C : (Fin n → F) →ₗ[F] (Fin N → F)} {ε : ℝ} {d : ℕ}
    (hC : IsEpsBalanced C ε d) (hd : 1 ≤ d) : Function.Injective C := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hlb := (hC x hx0).1
  rw [hx, hammingNorm_zero, Nat.cast_zero] at hlb
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith

/-- Rank-1 testing via Hamming weight of `C * X * Cᵀ`: for a generator matrix `C ∈ F ^ (N × n)` of
an `ε`-balanced linear code of distance parameter `d ≥ 1` and any `X ∈ F ^ (n × n)`:
1. if `X.rank = 1`, then `‖C * X * Cᵀ‖₀ ≤ (1 + ε) ^ 2 * d ^ 2`;
2. if `2 ≤ X.rank`, then `‖C * X * Cᵀ‖₀ ≥ (1 + 1 / |F|) * d ^ 2`. -/
theorem rank_one_testing {F : Type*} [Field F] [Fintype F] [DecidableEq F] {N n : ℕ}
    {C : Matrix (Fin N) (Fin n) F} {ε : ℝ} {d : ℕ}
    (hC : IsEpsBalanced C.mulVecLin ε d) (hd : 1 ≤ d) (X : Matrix (Fin n) (Fin n) F) :
    (X.rank = 1 → (matrixHammingWeight (C * X * Cᵀ) : ℝ) ≤ (1 + ε) ^ 2 * (d : ℝ) ^ 2) ∧
    (2 ≤ X.rank → (1 + 1 / (Fintype.card F : ℝ)) * (d : ℝ) ^ 2 ≤
      (matrixHammingWeight (C * X * Cᵀ) : ℝ)) := by
  have hCinj : Function.Injective C.mulVecLin := hC.injective hd
  constructor
  · intro hrk1
    obtain ⟨u, v, hu0, hv0, rfl⟩ := exists_vecMulVec_of_rank_eq_one hrk1
    have hprod : C * Matrix.vecMulVec u v * Cᵀ =
        Matrix.vecMulVec (C.mulVecLin u) (C.mulVecLin v) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
      congr 1
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hprod, matrixHammingWeight_vecMulVec, Nat.cast_mul]
    have hu := (hC u hu0).2
    have hv := (hC v hv0).2
    have hu0' : (0 : ℝ) ≤ (hammingNorm (C.mulVecLin u) : ℝ) := Nat.cast_nonneg _
    have hv0' : (0 : ℝ) ≤ (hammingNorm (C.mulVecLin v) : ℝ) := Nat.cast_nonneg _
    calc (hammingNorm (C.mulVecLin u) : ℝ) * (hammingNorm (C.mulVecLin v) : ℝ)
        ≤ ((1 + ε) * (d : ℝ)) * ((1 + ε) * (d : ℝ)) := mul_le_mul hu hv hv0' (hu0'.trans hu)
      _ = (1 + ε) ^ 2 * (d : ℝ) ^ 2 := by ring
  · intro hrk2
    have hrk' : 2 ≤ (C * X * Cᵀ).rank := by
      rwa [rank_mul_mul_transpose_eq hCinj X]
    have hmem := mul_mul_transpose_mem_matrixTensorCode C X
    refine matrixHammingWeight_ge_of_rank_ge_two (U := LinearMap.range C.mulVecLin)
      (d := d) ?_ hmem hrk'
    rintro _ ⟨x, rfl⟩ hx0
    have hx : x ≠ 0 := fun h => hx0 (by simp [h])
    exact_mod_cast (hC x hx).1

end CslibFrontier.LinearAlgebra
