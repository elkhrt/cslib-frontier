module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mulmuley's Rank Theorem over Arbitrary Fields

Over any field `K` (of arbitrary characteristic), `2 * rank(A)` equals `m + n` minus the lowest
nonzero `z`-degree of `charpoly (diag(1, t, …, t^{m+n-1}) * fromBlocks 0 A Aᵀ 0)` in `K[t][z]`,
with `t`-degrees bounded by `(m + n) ^ 2` (`mulmuley_rank_spec`, `det_pivotSubmatrix_ne_zero`).
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra

open Matrix Polynomial

/-! ### Mulmuley's Rank Theorem over Any `Field` -/

section MulmuleyRank

variable {K : Type*} [Field K]

/-- Principal-minor expansion of `charpoly M` over any commutative ring `R`:
`M.charpoly.coeff j = ∑_{I ⊆ Fin N, |I| = N - j} (-1)^(N - j) * det (M[I, I])`. -/
theorem charpoly_coeff_eq_sum_principal_minors {R : Type*} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (j : ℕ) (hj : j ≤ N) :
    M.charpoly.coeff j =
      ∑ I ∈ Finset.powersetCard (N - j) (Finset.univ : Finset (Fin N)),
        (-1 : R) ^ (N - j) * (M.submatrix (Subtype.val : I → Fin N) Subtype.val).det := by
  classical
  have hdet : M.charpoly =
      ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : R[X]) *
          ∏ i : Fin N, ((if σ i = i then Polynomial.X else 0) + Polynomial.C (-M (σ i) i)) := by
    change (Matrix.charmatrix M).det = _
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h : σ i = i
    · simp [Matrix.charmatrix_apply_eq, h, sub_eq_add_neg]
    · simp [h]
  rw [hdet]
  change (Polynomial.lcoeff R j) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_intCast_mul]
  -- Expand each product `∏ i, (f i + g i)` via `Fintype.prod_add` = `∑ S : Finset (Fin N), ...`.
  have hexpand (σ : Equiv.Perm (Fin N)) :
      (∏ i : Fin N, ((if σ i = i then Polynomial.X else 0) + Polynomial.C (-M (σ i) i))).coeff j =
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        if ∀ i ∈ S, σ i = i then ∏ i ∈ Sᶜ, (-M (σ i) i) else 0 := by
    rw [Finset.prod_add]
    change (Polynomial.lcoeff R j) _ = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm (S : Finset (Fin N)) :
        ((∏ i ∈ S, if σ i = i then Polynomial.X else (0 : R[X])) *
          ∏ i ∈ Finset.univ \ S, Polynomial.C (-M (σ i) i)).coeff j =
        if S.card = j ∧ ∀ i ∈ S, σ i = i then ∏ i ∈ Sᶜ, (-M (σ i) i) else 0 := by
      have hcompl : Finset.univ \ S = Sᶜ := rfl
      rw [hcompl, ← map_prod Polynomial.C]
      by_cases hfix : ∀ i ∈ S, σ i = i
      · have hprodX : (∏ i ∈ S, if σ i = i then Polynomial.X else (0 : R[X])) =
            Polynomial.X ^ S.card := by
          trans ∏ _i ∈ S, (Polynomial.X : R[X])
          · refine Finset.prod_congr rfl fun i hi ↦ by simp [hfix i hi]
          · simp
        rw [hprodX, Polynomial.coeff_X_pow_mul']
        by_cases hcard : S.card = j
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_eq hcard) h, hcard, Nat.sub_self,
            Polynomial.coeff_C_zero, ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hfix⟩ h]
        · by_cases hle : S.card ≤ j
          · simp only [hle, ↓reduceIte, hcard, false_and, Polynomial.coeff_C,
              show j - S.card ≠ 0 by omega]
          · simp [hcard, hle]
      · have h0 : (∏ i ∈ S, if σ i = i then Polynomial.X else (0 : R[X])) = 0 := by
          push Not at hfix
          obtain ⟨i0, hi0, hne⟩ := hfix
          exact Finset.prod_eq_zero hi0 (by simp [hne])
        simp [h0, hfix]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero,
      add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Reindex `S ↦ I = Sᶜ` (`|I| = N - j`), and biject `{σ | ∀ i ∈ Iᶜ, σ i = i}` with `Equiv.Perm I`.
  refine Finset.sum_nbij' (fun S ↦ Sᶜ) (fun I ↦ Iᶜ)
    (fun S hS ↦ ?_) (fun I hI ↦ ?_) (fun S _ ↦ compl_compl S) (fun I _ ↦ compl_compl I)
    (fun S hS ↦ ?_)
  · have hcard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  · have hcard : I.card = N - j := (Finset.mem_powersetCard.mp hI).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hcard]; omega
  · set I := Sᶜ
    have hI_card : I.card = N - j := by
      have hcard : S.card = j := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    -- Bijection between `Equiv.Perm I` and `{σ : Equiv.Perm (Fin N) | ∀ i ∈ S, σ i = i}`.
    have hneg_det : ((-1 : R) ^ (N - j)) *
        (M.submatrix (Subtype.val : I → Fin N) Subtype.val).det =
        (-(M.submatrix (Subtype.val : I → Fin N) Subtype.val)).det := by
      rw [Matrix.det_neg, Fintype.card_coe, hI_card]
    rw [hneg_det, Matrix.det_apply]
    refine (Finset.sum_nbij'
      (fun τ : Equiv.Perm I ↦ Equiv.Perm.ofSubtype τ)
      (fun σ : Equiv.Perm (Fin N) ↦
        if h : ∀ i ∈ S, σ i = i then
          Equiv.Perm.subtypePerm σ (fun x ↦ by
            constructor
            · intro hσx
              by_contra hnot
              have hmemS : x ∈ S := by
                have : x ∉ Sᶜ := hnot
                simpa [Finset.mem_compl] using this
              exact hnot ((h x hmemS) ▸ hσx)
            · intro hx
              by_contra hnot
              have hmemS : σ x ∈ S := by
                have : σ x ∉ Sᶜ := hnot
                simpa [Finset.mem_compl] using this
              have hfix := h (σ x) hmemS
              have hxx : σ x = x := σ.injective hfix
              exact hnot (hxx.symm ▸ hx))
        else 1)
      (fun τ _ ↦ ?_) (fun σ _ ↦ Finset.mem_univ _) (fun τ _ ↦ ?_) (fun σ hσ ↦ ?_)
      (fun τ _ ↦ ?_)).symm
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
      exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa [I, Finset.mem_compl] using hi)
    · have hfix : ∀ i ∈ S, Equiv.Perm.ofSubtype τ i = i := fun i hi ↦
        Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa [I, Finset.mem_compl] using hi)
      split_ifs
      apply Equiv.Perm.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      exact Equiv.Perm.ofSubtype_apply_coe τ ⟨x, hx⟩
    · have hfix : ∀ i ∈ S, σ i = i := (Finset.mem_filter.mp hσ).2
      split_ifs
      apply Equiv.Perm.ext
      intro x
      by_cases hx : x ∈ I
      · exact Equiv.Perm.ofSubtype_apply_coe _ ⟨x, hx⟩
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
        have hxS : x ∈ S := by simpa [I, Finset.mem_compl] using hx
        exact (hfix x hxS).symm
    · rw [Equiv.Perm.sign_ofSubtype, Units.smul_def, zsmul_eq_mul]
      congr 1
      rw [← Finset.prod_coe_sort I]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      simp [Matrix.submatrix_apply, Equiv.Perm.ofSubtype_apply_coe]

/-- Symmetric block matrix `fromBlocks 0 A Aᵀ 0` reindexed on `Fin (m + n)`. -/
def mulmuleyBlock {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin (m + n)) (Fin (m + n)) K :=
  (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) K) A Aᵀ (0 : Matrix (Fin n) (Fin n) K)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Mulmuley polynomial matrix `diag(1, t, …, t^{m+n-1}) * mulmuleyBlock A` over `K[t]`. -/
noncomputable def mulmuleyPolyMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin (m + n)) (Fin (m + n)) K[X] :=
  Matrix.diagonal (fun i : Fin (m + n) ↦ Polynomial.X ^ i.val) * (mulmuleyBlock A).map Polynomial.C

/-- Entry formula for `mulmuleyBlock A`. -/
theorem mulmuleyBlock_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (i j : Fin (m + n)) :
    mulmuleyBlock A i j =
      if hi : i.val < m then
        if hj : j.val < m then 0 else A ⟨i.val, hi⟩ ⟨j.val - m, by omega⟩
      else
        if hj : j.val < m then A ⟨j.val, hj⟩ ⟨i.val - m, by omega⟩ else 0 := by
  unfold mulmuleyBlock
  have hsymm (x : Fin (m + n)) :
      finSumFinEquiv.symm x =
        if hx : x.val < m then Sum.inl ⟨x.val, hx⟩ else Sum.inr ⟨x.val - m, by omega⟩ := by
    apply finSumFinEquiv.symm_apply_eq.mpr
    split_ifs with hx
    · ext; simp [finSumFinEquiv]
    · ext; simp [finSumFinEquiv]; omega
  simp only [Matrix.submatrix_apply, hsymm]
  by_cases hi : i.val < m <;> by_cases hj : j.val < m <;>
    simp [hi, hj, Matrix.fromBlocks]

/-- Entry formula for `mulmuleyPolyMat A`. -/
theorem mulmuleyPolyMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (i j : Fin (m + n)) :
    mulmuleyPolyMat A i j = (Polynomial.X : K[X]) ^ i.val * Polynomial.C (mulmuleyBlock A i j) := by
  unfold mulmuleyPolyMat
  rw [Matrix.diagonal_mul]
  rfl

/-- Greedy (lexicographically first) row basis of `A`. -/
noncomputable def greedyRowBasis {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦
    A.row i ∉ Submodule.span K (Set.range fun j : Fin i.val ↦ A.row ⟨j.val, by omega⟩)

/-- Greedy (lexicographically first) column basis of `A`. -/
noncomputable def greedyColBasis {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) : Finset (Fin n) :=
  greedyRowBasis Aᵀ

/-- Characterization of membership in `greedyRowBasis A`. -/
theorem mem_greedyRowBasis_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (i : Fin m) :
    i ∈ greedyRowBasis A ↔
      A.row i ∉ Submodule.span K (Set.range fun j : Fin i.val ↦ A.row ⟨j.val, by omega⟩) := by
  classical
  simp [greedyRowBasis]

/-- `greedyColBasis A` is the greedy row basis of `Aᵀ`. -/
theorem greedyColBasis_eq_greedyRowBasis_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    greedyColBasis A = greedyRowBasis Aᵀ := by
  rfl

/-- Rank of `fromBlocks 0 A Aᵀ 0` equals `2 * A.rank`. -/
private theorem rank_mulmuleyBlock {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    (mulmuleyBlock A).rank = 2 * A.rank := by
  have heq : (mulmuleyBlock A).rank =
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) K) A Aᵀ
        (0 : Matrix (Fin n) (Fin n) K)).rank := by
    unfold mulmuleyBlock
    exact Matrix.rank_submatrix _ finSumFinEquiv.symm finSumFinEquiv.symm
  rw [heq]
  -- Swap blocks via `Equiv.sumComm` so `fromBlocks 0 A Aᵀ 0` becomes `fromBlocks A 0 0 Aᵀ`.
  let B := Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) K) A Aᵀ (0 : Matrix (Fin n) (Fin n) K)
  let D := Matrix.fromBlocks A (0 : Matrix (Fin m) (Fin m) K) (0 : Matrix (Fin n) (Fin n) K) Aᵀ
  have hBD : B.submatrix id (Equiv.sumComm (Fin n) (Fin m)) = D := by
    ext x y
    cases x <;> cases y <;> simp [B, D]
  have hrank_B : B.rank = D.rank := by
    rw [← hBD]
    exact (Matrix.rank_submatrix B (Equiv.refl _) (Equiv.sumComm (Fin n) (Fin m))).symm
  rw [hrank_B]
  -- `rank (fromBlocks A 0 0 Aᵀ) = rank A + rank Aᵀ = 2 * rank A`.
  have hD_rank : D.rank = A.rank + Aᵀ.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_cols]
    let eL : (Fin m → K) →ₗ[K] (Fin m ⊕ Fin n → K) :=
      { toFun := fun v ↦ Sum.elim v 0
        map_add' := fun u v ↦ by ext x; cases x <;> simp
        map_smul' := fun c v ↦ by ext x; cases x <;> simp }
    let eR : (Fin n → K) →ₗ[K] (Fin m ⊕ Fin n → K) :=
      { toFun := fun v ↦ Sum.elim 0 v
        map_add' := fun u v ↦ by ext x; cases x <;> simp
        map_smul' := fun c v ↦ by ext x; cases x <;> simp }
    have heL_inj : Function.Injective eL := fun u v h ↦ funext fun i ↦ congrFun h (Sum.inl i)
    have heR_inj : Function.Injective eR := fun u v h ↦ funext fun j ↦ congrFun h (Sum.inr j)
    let U := (Submodule.span K (Set.range A.col)).map eL
    let V := (Submodule.span K (Set.range Aᵀ.col)).map eR
    have hdisj : Disjoint U V := by
      rw [Submodule.disjoint_def]
      intro w hwU hwV
      obtain ⟨u, -, rfl⟩ := Submodule.mem_map.mp hwU
      obtain ⟨v, -, hv⟩ := Submodule.mem_map.mp hwV
      ext x
      cases x with
      | inl i =>
        have := congrFun hv (Sum.inl i)
        simpa [eL, eR] using this.symm
      | inr j => simp [eL]
    have hspan_eq : Submodule.span K (Set.range D.col) = U ⊔ V := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        cases c with
        | inl j =>
          refine Submodule.mem_sup_left (Submodule.mem_map.mpr
            ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩, ?_⟩)
          ext x; cases x <;> simp [eL, D, Matrix.col_apply]
        | inr i =>
          refine Submodule.mem_sup_right (Submodule.mem_map.mpr
            ⟨Aᵀ.col i, Submodule.subset_span ⟨i, rfl⟩, ?_⟩)
          ext x; cases x <;> simp [eR, D, Matrix.col_apply]
      · refine sup_le ?_ ?_
        · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          refine Submodule.subset_span ⟨Sum.inl j, ?_⟩
          ext x; cases x <;> simp [eL, D, Matrix.col_apply]
        · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          refine Submodule.subset_span ⟨Sum.inr i, ?_⟩
          ext x; cases x <;> simp [eR, D, Matrix.col_apply]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U V
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
    rw [hspan_eq, hsup, (Submodule.equivMapOfInjective eL heL_inj _).symm.finrank_eq,
      (Submodule.equivMapOfInjective eR heR_inj _).symm.finrank_eq]
  rw [hD_rank, Matrix.rank_transpose, two_mul]

/-- Fundamental properties of `greedyRowBasis A`: linear independence, spanning all rows,
cardinality `= A.rank`, prefix-span invariant, and strict minimum index-sum domination! -/
theorem greedyRowBasis_props {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    let R := greedyRowBasis A
    LinearIndependent K (fun i : R ↦ A.row i.val) ∧
    Submodule.span K (Set.range fun i : R ↦ A.row i.val) = Submodule.span K (Set.range A.row) ∧
    R.card = A.rank ∧
    ∀ (t : ℕ) (ht : t ≤ m),
      Submodule.span K (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < t} ↦ A.row i.val) =
        Submodule.span K (Set.range fun j : Fin t ↦ A.row ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) := by
  classical
  intro R
  have hprefix (t : ℕ) (ht : t ≤ m) :
      Submodule.span K (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < t} ↦ A.row i.val) =
        Submodule.span K (Set.range fun j : Fin t ↦ A.row ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) := by
    induction t with
    | zero =>
      have h1 : (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < 0} ↦ A.row i.val) = ∅ :=
        Set.range_eq_empty_iff.mpr ⟨fun ⟨_, _, h⟩ ↦ Nat.not_lt_zero _ h⟩
      have h2 : (Set.range fun j : Fin 0 ↦ A.row ⟨j.val, lt_of_lt_of_le j.isLt ht⟩) = ∅ :=
        Set.range_eq_empty_iff.mpr inferInstance
      rw [h1, h2]
    | succ t ih =>
      have hih := ih (by omega)
      let it : Fin m := ⟨t, ht⟩
      have hrhs : Submodule.span K (Set.range fun j : Fin (t + 1) ↦ A.row ⟨j.val, by omega⟩) =
          Submodule.span K (Set.range fun j : Fin t ↦ A.row ⟨j.val, by omega⟩) ⊔
            Submodule.span K {A.row it} := by
        rw [← Submodule.span_union]
        congr 1
        ext v
        simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨j, rfl⟩
          by_cases hj : j.val < t
          · exact Or.inl ⟨⟨j.val, hj⟩, rfl⟩
          · exact Or.inr (by congr 1; ext; dsimp only [it]; omega)
        · rintro (⟨j, rfl⟩ | rfl)
          · exact ⟨⟨j.val, by omega⟩, rfl⟩
          · exact ⟨⟨t, Nat.lt_succ_self t⟩, rfl⟩
      rw [hrhs, ← hih]
      by_cases hmem : it ∈ R
      · have hlhs :
            Submodule.span K
              (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < t + 1} ↦ A.row i.val) =
            Submodule.span K
              (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < t} ↦ A.row i.val) ⊔
              Submodule.span K {A.row it} := by
          rw [← Submodule.span_union]
          congr 1
          ext v
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨i, hiR, hilt⟩, rfl⟩
            by_cases hi : i.val < t
            · exact Or.inl ⟨⟨i, hiR, hi⟩, rfl⟩
            · exact Or.inr (by congr 1; ext; dsimp only [it]; omega)
          · rintro (⟨⟨i, hiR, hilt⟩, rfl⟩ | rfl)
            · exact ⟨⟨i, hiR, by omega⟩, rfl⟩
            · exact ⟨⟨it, hmem, Nat.lt_succ_self t⟩, rfl⟩
        exact hlhs
      · have hin : A.row it ∈
            Submodule.span K
              (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < t} ↦ A.row i.val) := by
          rw [hih]
          have hnot : ¬(A.row it ∉
              Submodule.span K (Set.range fun j : Fin it.val ↦ A.row ⟨j.val, by omega⟩)) := by
            simpa [R, greedyRowBasis] using hmem
          push Not at hnot
          exact hnot
        have hsup : Submodule.span K
            (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < t} ↦ A.row i.val) ⊔
            Submodule.span K {A.row it} =
            Submodule.span K
              (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < t} ↦ A.row i.val) :=
          sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hin))
        rw [hsup]
        congr 1
        ext v
        simp only [Set.mem_range]
        constructor
        · rintro ⟨⟨i, hiR, hilt⟩, rfl⟩
          have hne : i ≠ it := fun h ↦ hmem (h ▸ hiR)
          have hlt : i.val < t := by
            have : i.val ≠ t := fun h ↦ hne (Fin.ext h)
            omega
          exact ⟨⟨i, hiR, hlt⟩, rfl⟩
        · rintro ⟨⟨i, hiR, hilt⟩, rfl⟩
          exact ⟨⟨i, hiR, by omega⟩, rfl⟩
  have hlin : LinearIndependent K (fun i : R ↦ A.row i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    have hnonempty : (Finset.univ.filter fun i : R ↦ g i ≠ 0).Nonempty := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    set S := Finset.univ.filter fun i : R ↦ g i ≠ 0
    obtain ⟨imax, himax_mem, himax_ge⟩ :=
      Finset.exists_max_image S (fun i : R ↦ i.val.val) hnonempty
    have hgmax : g imax ≠ 0 := (Finset.mem_filter.mp himax_mem).2
    have hcomb : A.row imax.val =
        ∑ i ∈ S.erase imax, (-(g imax)⁻¹ * g i) • A.row i.val := by
      have hsumS : ∑ i ∈ S, g i • A.row i.val = 0 := by
        rw [← hg]
        exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
          have : g i = 0 := by simpa [S] using hi
          simp [this]
      rw [← Finset.add_sum_erase S _ himax_mem] at hsumS
      have heq : g imax • A.row imax.val = -(∑ i ∈ S.erase imax, g i • A.row i.val) :=
        eq_neg_of_add_eq_zero_left hsumS
      calc A.row imax.val = (g imax)⁻¹ • (g imax • A.row imax.val) := by
            rw [smul_smul, inv_mul_cancel₀ hgmax, one_smul]
        _ = (g imax)⁻¹ • (-(∑ i ∈ S.erase imax, g i • A.row i.val)) := by rw [heq]
        _ = ∑ i ∈ S.erase imax, (-(g imax)⁻¹ * g i) • A.row i.val := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, neg_mul, neg_smul]
    have hin : A.row imax.val ∈
        Submodule.span K (Set.range fun j : Fin imax.val.val ↦ A.row ⟨j.val, by omega⟩) := by
      rw [hcomb]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      have hiS : i ∈ S := Finset.mem_of_mem_erase hi
      have hne_i : i ≠ imax := Finset.ne_of_mem_erase hi
      have hle : i.val.val ≤ imax.val.val := himax_ge i hiS
      have hlt : i.val.val < imax.val.val :=
        lt_of_le_of_ne hle (fun h ↦ hne_i (Subtype.ext (Fin.ext h)))
      exact Submodule.subset_span ⟨⟨i.val.val, hlt⟩, rfl⟩
    have hnot : A.row imax.val ∉
        Submodule.span K (Set.range fun j : Fin imax.val.val ↦ A.row ⟨j.val, by omega⟩) :=
      (Finset.mem_filter.mp imax.2).2
    exact hnot hin
  have hspan : Submodule.span K (Set.range fun i : R ↦ A.row i.val) =
      Submodule.span K (Set.range A.row) := by
    have hm := hprefix m le_rfl
    have hl : (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < m} ↦ A.row i.val) =
        (Set.range fun i : R ↦ A.row i.val) := by
      ext v; simp only [Set.mem_range]
      constructor
      · rintro ⟨⟨i, hiR, _⟩, rfl⟩; exact ⟨⟨i, hiR⟩, rfl⟩
      · rintro ⟨⟨i, hiR⟩, rfl⟩; exact ⟨⟨i, hiR, i.isLt⟩, rfl⟩
    have hr : (Set.range fun j : Fin m ↦ A.row ⟨j.val, by omega⟩) = Set.range A.row := by
      ext v; simp
    rw [hl, hr] at hm
    exact hm
  have hcard : R.card = A.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hlin, Fintype.card_coe]
  exact ⟨hlin, hspan, hcard, hprefix⟩

/-- Strict index-sum domination of `greedyRowBasis A` over any linearly independent row set of
cardinality `A.rank`. -/
private theorem greedyRowBasis_sum_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (S : Finset (Fin m)) (hS_card : S.card = A.rank)
    (hS_lin : LinearIndependent K (fun i : S ↦ A.row i.val)) :
    ∑ i ∈ greedyRowBasis A, i.val ≤ ∑ i ∈ S, i.val ∧
      (∑ i ∈ greedyRowBasis A, i.val = ∑ i ∈ S, i.val → S = greedyRowBasis A) := by
  classical
  set R := greedyRowBasis A
  obtain ⟨hR_lin, -, hR_card, hprefix⟩ := greedyRowBasis_props A
  let eR : Fin A.rank ≃o R := R.orderIsoOfFin hR_card
  let eS : Fin A.rank ≃o S := S.orderIsoOfFin hS_card
  have hle_pt (t : Fin A.rank) : (eR t).val.val ≤ (eS t).val.val := by
    by_contra hgt
    push Not at hgt
    set bound := (eR t).val.val
    -- Every `s ≤ t` has `(eS s).val < bound`, giving `t + 1` linearly independent rows in
    -- `span { A.row j | j < bound }`.
    let subS : Fin (t.val + 1) → S := fun s ↦ eS ⟨s.val, by omega⟩
    have hsubS_inj : Function.Injective subS := fun a b h ↦ by
      have := eS.injective h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have hsubS_lin : LinearIndependent K (fun s : Fin (t.val + 1) ↦ A.row (subS s).val) :=
      hS_lin.comp subS hsubS_inj
    have hsubS_mem (s : Fin (t.val + 1)) :
        A.row (subS s).val ∈
          Submodule.span K (Set.range fun j : Fin bound ↦ A.row ⟨j.val, by omega⟩) := by
      have hle_t : (⟨s.val, by omega⟩ : Fin A.rank) ≤ t := Fin.mk_le_mk.mpr (by omega)
      have hle_val : (eS ⟨s.val, by omega⟩).val.val ≤ (eS t).val.val := eS.monotone hle_t
      have hlt_b : (subS s).val.val < bound := by dsimp only [subS]; omega
      exact Submodule.subset_span ⟨⟨(subS s).val.val, hlt_b⟩, rfl⟩
    have hdim_ge : t.val + 1 ≤
        Module.finrank K
          (Submodule.span K (Set.range fun j : Fin bound ↦ A.row ⟨j.val, by omega⟩)) := by
      have hle_sub : Submodule.span K (Set.range fun s : Fin (t.val + 1) ↦ A.row (subS s).val) ≤
          Submodule.span K (Set.range fun j : Fin bound ↦ A.row ⟨j.val, by omega⟩) :=
        Submodule.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact hsubS_mem s)
      have hfin := Submodule.finrank_mono hle_sub
      rw [finrank_span_eq_card hsubS_lin, Fintype.card_fin] at hfin
      exact hfin
    -- On the other hand, `{ i ∈ R | i.val < bound }` has size EXACTLY `t.val`!
    rw [← hprefix bound (eR t).val.isLt.le] at hdim_ge
    have hcard_lt : Fintype.card {i : Fin m // i ∈ R ∧ i.val < bound} ≤ t.val := by
      let f : {i : Fin m // i ∈ R ∧ i.val < bound} → Fin t.val := fun x ↦
        ⟨(eR.symm ⟨x.val, x.2.1⟩).val, by
          by_contra hge
          have hle : t ≤ eR.symm ⟨x.val, x.2.1⟩ := Fin.le_iff_val_le_val.mpr (by omega)
          have hval := eR.monotone hle
          rw [eR.apply_symm_apply] at hval
          have : bound ≤ x.val.val := hval
          have := x.2.2
          omega⟩
      have hf_inj : Function.Injective f := fun a b h ↦ by
        have h1 : eR.symm ⟨a.val, a.2.1⟩ = eR.symm ⟨b.val, b.2.1⟩ :=
          Fin.ext (by simpa [f] using congrArg Fin.val h)
        have h2 := eR.symm.injective h1
        exact Subtype.ext (congrArg (Subtype.val : R → Fin m) h2)
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
    have hdim_le : Module.finrank K
        (Submodule.span K (Set.range fun i : {i : Fin m // i ∈ R ∧ i.val < bound} ↦ A.row i.val)) ≤
        t.val := by
      let g : {i : Fin m // i ∈ R ∧ i.val < bound} → Fin n → K := fun i ↦ A.row i.val
      have hto : (Set.range g).toFinset = Finset.univ.image g := by ext v; simp
      calc Module.finrank K (Submodule.span K (Set.range g))
          ≤ (Set.range g).toFinset.card := finrank_span_le_card (Set.range g)
        _ = (Finset.univ.image g).card := by rw [hto]
        _ ≤ Fintype.card {i : Fin m // i ∈ R ∧ i.val < bound} := Finset.card_image_le
        _ ≤ t.val := hcard_lt
    exact absurd (hdim_ge.trans hdim_le) (by omega)
  have hsumR : ∑ i ∈ R, i.val = ∑ t : Fin A.rank, (eR t).val.val := by
    rw [← Finset.sum_coe_sort R]
    exact (Fintype.sum_equiv eR.toEquiv (fun t ↦ (eR t).val.val) (fun i ↦ i.val.val)
      (fun _ ↦ rfl)).symm
  have hsumS : ∑ i ∈ S, i.val = ∑ t : Fin A.rank, (eS t).val.val := by
    rw [← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv eS.toEquiv (fun t ↦ (eS t).val.val) (fun i ↦ i.val.val)
      (fun _ ↦ rfl)).symm
  rw [hsumR, hsumS]
  refine ⟨Finset.sum_le_sum fun t _ ↦ hle_pt t, fun heq ↦ ?_⟩
  have hpt_eq : ∀ t : Fin A.rank, (eR t).val = (eS t).val := by
    intro t
    have hval := (Finset.sum_eq_sum_iff_of_le (fun t _ ↦ hle_pt t)).mp heq t (Finset.mem_univ t)
    exact Fin.ext hval
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := eS.surjective ⟨x, hx⟩
    have hx_eq : x = (eR t).val := by rw [hpt_eq t, ht]
    rw [hx_eq]; exact (eR t).2
  · intro hx
    obtain ⟨t, ht⟩ := eR.surjective ⟨x, hx⟩
    have hx_eq : x = (eS t).val := by rw [← hpt_eq t, ht]
    rw [hx_eq]; exact (eS t).2

/-- The `rank A × rank A` pivot submatrix `A[greedyRowBasis A, greedyColBasis A]` is invertible
(nonsingular). -/
theorem det_pivotSubmatrix_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    let R := greedyRowBasis A
    let C := greedyColBasis A
    let eR : Fin A.rank ≃ R := (R.orderIsoOfFin (greedyRowBasis_props A).2.2.1).toEquiv
    let eC : Fin A.rank ≃ C :=
      (C.orderIsoOfFin (by
        have h := (greedyRowBasis_props Aᵀ).2.2.1
        rwa [Matrix.rank_transpose] at h)).toEquiv
    (A.submatrix (fun i ↦ (eR i).val) (fun j ↦ (eC j).val)).det ≠ 0 := by
  classical
  intro R C eR eC
  by_cases hr0 : A.rank = 0
  · have hP : (A.submatrix (fun i : Fin A.rank ↦ (eR i).val)
        (fun j : Fin A.rank ↦ (eC j).val)).det = 1 := by
      have : IsEmpty (Fin A.rank) := hr0 ▸ inferInstance
      exact Matrix.det_isEmpty
    rw [hP]; exact one_ne_zero
  have hr_pos : 0 < A.rank := Nat.pos_of_ne_zero hr0
  set P := A.submatrix (fun i ↦ (eR i).val) (fun j ↦ (eC j).val)
  obtain ⟨hR_lin, hR_span, hR_card, -⟩ := greedyRowBasis_props A
  obtain ⟨hC_lin, hC_span, hC_card, -⟩ := greedyRowBasis_props Aᵀ
  -- Show `P *ᵥ x = 0 → x = 0`.
  have hker : ∀ x : Fin A.rank → K, P *ᵥ x = 0 → x = 0 := by
    intro x hx
    -- Define `y : Fin n → K` supported on `C` with `y (eC j) = x j`.
    let y : Fin n → K := fun j ↦
      if hj : j ∈ C then x (eC.symm ⟨j, hj⟩) else 0
    have hAy_R (i : Fin A.rank) : (A *ᵥ y) (eR i).val = 0 := by
      have h1 : (P *ᵥ x) i = 0 := congrFun hx i
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct, P, Matrix.submatrix_apply, y]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
      have hnot : ∑ j ∈ Finset.univ.filter (· ∉ C),
          A (eR i).val j * (if hj : j ∈ C then x (eC.symm ⟨j, hj⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
      rw [hnot, add_zero]
      refine (Finset.sum_nbij' (fun j : Fin A.rank ↦ (eC j).val)
        (fun j : Fin n ↦ if hj : j ∈ C then eC.symm ⟨j, hj⟩ else ⟨0, hr_pos⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eC j).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ by simp [(eC j).2])
        (fun j hj ↦ by
          have hjC : j ∈ C := (Finset.mem_filter.mp hj).2
          simp [hjC])
        (fun j _ ↦ by simp [(eC j).2])).symm
    -- Since `A.row i` is spanned by `{ A.row r | r ∈ R }`, `(A *ᵥ y) i = 0` for ALL `i : Fin m`!
    have hAy_all : A *ᵥ y = 0 := by
      funext i
      have hi_mem : A.row i ∈ Submodule.span K (Set.range fun r : R ↦ A.row r.val) := by
        rw [hR_span]; exact Submodule.subset_span ⟨i, rfl⟩
      have hdot : ∀ v ∈ Submodule.span K (Set.range fun r : R ↦ A.row r.val), v ⬝ᵥ y = 0 := by
        intro v hv
        refine Submodule.span_induction (fun _ hw ↦ ?_) (by simp)
          (fun _ _ _ _ hu hv ↦ by rw [add_dotProduct, hu, hv, add_zero])
          (fun c _ _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hv
        obtain ⟨r, rfl⟩ := hw
        have := hAy_R (eR.symm r)
        simpa [Matrix.mulVec, Matrix.row] using this
      exact hdot (A.row i) hi_mem
    -- Rewrite `A *ᵥ y = ∑ j : Fin A.rank, x j • A.col (eC j).val = 0`.
    have hlin_comb : ∑ j : Fin A.rank, x j • Aᵀ.row (eC j).val = 0 := by
      ext i
      have hi := congrFun hAy_all i
      rw [← hi]
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.transpose_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, y]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ C)]
      have hnot : ∑ j ∈ Finset.univ.filter (· ∉ C),
          A i j * (if hj : j ∈ C then x (eC.symm ⟨j, hj⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
      rw [hnot, add_zero]
      refine Finset.sum_nbij' (fun j : Fin A.rank ↦ (eC j).val)
        (fun j : Fin n ↦ if hj : j ∈ C then eC.symm ⟨j, hj⟩ else ⟨0, hr_pos⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eC j).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ by simp [(eC j).2])
        (fun j hj ↦ by
          have hjC : j ∈ C := (Finset.mem_filter.mp hj).2
          simp [hjC])
        (fun j _ ↦ by simp [(eC j).2, mul_comm])
    have hC_lin' : LinearIndependent K (fun j : Fin A.rank ↦ Aᵀ.row (eC j).val) :=
      hC_lin.comp eC eC.injective
    exact funext (Fintype.linearIndependent_iff.mp hC_lin' x hlin_comb)
  intro hdet0
  have hker_nontriv : ∃ x : Fin A.rank → K, x ≠ 0 ∧ P *ᵥ x = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨x, hx0, hPx⟩ := hker_nontriv
  exact hx0 (hker x hPx)

/-- **Mulmuley's rank theorem** over any field `K` (including finite fields of small char):
for `P := (mulmuleyPolyMat A).charpoly ∈ K[t][z]`, all coefficients `P.coeff j` with
`j < m + n - 2 * A.rank` vanish, `P.coeff (m + n - 2 * A.rank) ≠ 0`, and every coefficient has
`t`-degree strictly less than `(m + n) * (m + n) + 1`. -/
theorem mulmuley_rank_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    let N := m + n
    let P := (mulmuleyPolyMat A).charpoly
    (∀ j < N - 2 * A.rank, P.coeff j = 0) ∧
    P.coeff (N - 2 * A.rank) ≠ 0 ∧
    ∀ j, (P.coeff j).natDegree ≤ N * N := by
  classical
  intro N P
  have h2r_le : 2 * A.rank ≤ N := by
    have h1 : A.rank ≤ m := Matrix.rank_le_height A
    have h2 : A.rank ≤ n := Matrix.rank_le_width A
    omega
  -- Formula for each principal minor of `mulmuleyPolyMat A`:
  -- `det ((mulmuleyPolyMat A)[I, I]) = C (det ((mulmuleyBlock A)[I, I])) * X ^ (∑ i ∈ I, i.val)`.
  have hminor (I : Finset (Fin N)) :
      ((mulmuleyPolyMat A).submatrix (Subtype.val : I → Fin N) (Subtype.val : I → Fin N)).det =
        Polynomial.C (((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N)
          (Subtype.val : I → Fin N)).det) *
          Polynomial.X ^ (∑ i ∈ I, i.val) := by
    have hsub : (mulmuleyPolyMat A).submatrix (Subtype.val : I → Fin N) (Subtype.val : I → Fin N) =
        Matrix.diagonal (fun i : I ↦ (Polynomial.X : K[X]) ^ i.val.val) *
          ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N)
            (Subtype.val : I → Fin N)).map Polynomial.C := by
      ext i j
      simp [mulmuleyPolyMat, Matrix.diagonal_mul]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
    have hmap_det : (((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N)
        (Subtype.val : I → Fin N)).map Polynomial.C).det =
        Polynomial.C (((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N)
          (Subtype.val : I → Fin N)).det) := by
      change (Polynomial.C.mapMatrix _).det = _
      exact (RingHom.map_det Polynomial.C _).symm
    rw [hmap_det, Finset.prod_pow_eq_pow_sum, mul_comm,
      Finset.sum_coe_sort I (fun i : Fin N ↦ i.val)]
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `P.coeff j = 0` for `j < N - 2 * A.rank`.
    intro j hj
    rw [charpoly_coeff_eq_sum_principal_minors _ j (by omega)]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [hminor]
    have hI_card : I.card = N - j := (Finset.mem_powersetCard.mp hI).2
    have hdet0 : ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N)
        (Subtype.val : I → Fin N)).det = 0 := by
      by_contra hne
      have hrank_sub : ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N)
          (Subtype.val : I → Fin N)).rank = I.card := by
        rw [← Fintype.card_coe]
        exact Matrix.rank_of_isUnit _
          ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
      have hrank_le : ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N)
          (Subtype.val : I → Fin N)).rank ≤ (mulmuleyBlock A).rank := by
        have h1 : ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N) id).rank ≤
            (mulmuleyBlock A).rank := by
          rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
          refine Submodule.finrank_mono (Submodule.span_mono ?_)
          rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
        have h2 : ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N)
            (Subtype.val : I → Fin N)).rank ≤
            ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N) id).rank := by
          rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
          refine Submodule.finrank_mono (Submodule.span_mono ?_)
          rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
        exact h2.trans h1
      rw [hrank_sub, hI_card, rank_mulmuleyBlock] at hrank_le
      omega
    rw [hdet0, map_zero, zero_mul, mul_zero]
  · -- Part 2: `P.coeff (N - 2 * A.rank) ≠ 0` by checking the unique minimum-weight term `I*`.
    let R := greedyRowBasis A
    let C := greedyColBasis A
    let leftEmb : Fin m ↪ Fin N := ⟨fun i ↦ finSumFinEquiv (Sum.inl i),
      fun a b h ↦ by simpa using finSumFinEquiv.injective h⟩
    let rightEmb : Fin n ↪ Fin N := ⟨fun j ↦ finSumFinEquiv (Sum.inr j),
      fun a b h ↦ by simpa using finSumFinEquiv.injective h⟩
    let Istar : Finset (Fin N) := R.map leftEmb ∪ C.map rightEmb
    have hdisj : Disjoint (R.map leftEmb) (C.map rightEmb) := by
      rw [Finset.disjoint_left]
      intro x hxR hxC
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hxR
      obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hxC
      exact absurd (finSumFinEquiv.injective hj) (by simp)
    have hR_card : R.card = A.rank := (greedyRowBasis_props A).2.2.1
    have hC_card : C.card = A.rank := by
      have h := (greedyRowBasis_props Aᵀ).2.2.1
      rwa [Matrix.rank_transpose] at h
    have hIstar_card : Istar.card = 2 * A.rank := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hR_card, hC_card,
        two_mul]
    -- Helper: for any `I : Finset (Fin N)`, split into `R_I ⊆ Fin m` and `C_I ⊆ Fin n`.
    let leftSet (I : Finset (Fin N)) : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ leftEmb i ∈ I
    let rightSet (I : Finset (Fin N)) : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ rightEmb j ∈ I
    let splitEquiv (I : Finset (Fin N)) : (leftSet I) ⊕ (rightSet I) ≃ I :=
      { toFun := Sum.elim (fun i ↦ ⟨leftEmb i.val, (Finset.mem_filter.mp i.2).2⟩)
          (fun j ↦ ⟨rightEmb j.val, (Finset.mem_filter.mp j.2).2⟩)
        invFun := fun x ↦
          match h : finSumFinEquiv.symm x.val with
          | Sum.inl i => Sum.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hx : leftEmb i = x.val := by
                change finSumFinEquiv (Sum.inl i) = x.val
                rw [← h, finSumFinEquiv.apply_symm_apply]
              rw [hx]; exact x.2⟩⟩
          | Sum.inr j => Sum.inr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have hx : rightEmb j = x.val := by
                change finSumFinEquiv (Sum.inr j) = x.val
                rw [← h, finSumFinEquiv.apply_symm_apply]
              rw [hx]; exact x.2⟩⟩
        left_inv := fun s ↦ by
          cases s with
          | inl i =>
            have hsym : finSumFinEquiv.symm (leftEmb i.val) = Sum.inl i.val :=
              finSumFinEquiv.symm_apply_apply (Sum.inl i.val)
            dsimp only [Sum.elim_inl]
            split <;> rename_i h
            · rw [hsym] at h; cases h; rfl
            · rw [hsym] at h; cases h
          | inr j =>
            have hsym : finSumFinEquiv.symm (rightEmb j.val) = Sum.inr j.val :=
              finSumFinEquiv.symm_apply_apply (Sum.inr j.val)
            dsimp only [Sum.elim_inr]
            split <;> rename_i h
            · rw [hsym] at h; cases h
            · rw [hsym] at h; cases h; rfl
        right_inv := fun x ↦ by
          dsimp only
          split <;> rename_i h
          · apply Subtype.ext
            change finSumFinEquiv (Sum.inl _) = x.val
            rw [← h, finSumFinEquiv.apply_symm_apply]
          · apply Subtype.ext
            change finSumFinEquiv (Sum.inr _) = x.val
            rw [← h, finSumFinEquiv.apply_symm_apply] }
    have hblock_sub (I : Finset (Fin N)) :
        ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N) Subtype.val).submatrix
          (splitEquiv I) (splitEquiv I) =
        Matrix.fromBlocks (0 : Matrix (leftSet I) (leftSet I) K)
          (A.submatrix (Subtype.val : leftSet I → Fin m) (Subtype.val : rightSet I → Fin n))
          (A.submatrix (Subtype.val : leftSet I → Fin m) (Subtype.val : rightSet I → Fin n))ᵀ
          (0 : Matrix (rightSet I) (rightSet I) K) := by
      ext x y
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          change Matrix.fromBlocks 0 A Aᵀ 0 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i.val)))
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j.val))) = 0
          simp
        | inr j =>
          change Matrix.fromBlocks 0 A Aᵀ 0 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i.val)))
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j.val))) = A i.val j.val
          simp
      | inr i =>
        cases y with
        | inl j =>
          change Matrix.fromBlocks 0 A Aᵀ 0 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i.val)))
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j.val))) = A j.val i.val
          simp
        | inr j =>
          change Matrix.fromBlocks 0 A Aᵀ 0 (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i.val)))
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j.val))) = 0
          simp
    have hdet_I_eq (I : Finset (Fin N)) :
        ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N) Subtype.val).det =
        (Matrix.fromBlocks (0 : Matrix (leftSet I) (leftSet I) K)
          (A.submatrix (Subtype.val : leftSet I → Fin m) (Subtype.val : rightSet I → Fin n))
          (A.submatrix (Subtype.val : leftSet I → Fin m) (Subtype.val : rightSet I → Fin n))ᵀ
          (0 : Matrix (rightSet I) (rightSet I) K)).det := by
      rw [← hblock_sub I, Matrix.det_submatrix_equiv_self]
    -- Evaluate `det (mulmuleyBlock A)[I*, I*] ≠ 0`.
    have hleft_Istar : leftSet Istar = R := by
      ext i
      simp only [leftSet, Istar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · rintro (⟨i', hi', hEq⟩ | ⟨j, -, hEq⟩)
        · exact (leftEmb.injective hEq) ▸ hi'
        · exact absurd (finSumFinEquiv.injective hEq) (by simp)
      · intro hi; exact Or.inl ⟨i, hi, rfl⟩
    have hright_Istar : rightSet Istar = C := by
      ext j
      simp only [rightSet, Istar, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · rintro (⟨i, -, hEq⟩ | ⟨j', hj', hEq⟩)
        · exact absurd (finSumFinEquiv.injective hEq) (by simp)
        · exact (rightEmb.injective hEq) ▸ hj'
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩
    have hdet_Istar_ne0 :
        ((mulmuleyBlock A).submatrix (Subtype.val : Istar → Fin N) Subtype.val).det ≠ 0 := by
      rw [hdet_I_eq]
      let eR : Fin A.rank ≃ leftSet Istar :=
        (R.orderIsoOfFin hR_card).toEquiv.trans
          (Equiv.subtypeEquivRight fun x ↦ by rw [hleft_Istar])
      let eC : Fin A.rank ≃ rightSet Istar :=
        (C.orderIsoOfFin hC_card).toEquiv.trans
          (Equiv.subtypeEquivRight fun x ↦ by rw [hright_Istar])
      let M0 := A.submatrix (fun i : Fin A.rank ↦ (eR i).val) (fun j : Fin A.rank ↦ (eC j).val)
      have hM0_det : M0.det ≠ 0 := by
        change (A.submatrix (fun i : Fin A.rank ↦ ((R.orderIsoOfFin hR_card).toEquiv i).val)
          (fun j : Fin A.rank ↦ ((C.orderIsoOfFin hC_card).toEquiv j).val)).det ≠ 0
        exact det_pivotSubmatrix_ne_zero A
      have hswap : (Matrix.fromBlocks (0 : Matrix (leftSet Istar) (leftSet Istar) K)
          (A.submatrix Subtype.val Subtype.val)
          (A.submatrix Subtype.val Subtype.val)ᵀ
          (0 : Matrix (rightSet Istar) (rightSet Istar) K)).det =
          (Matrix.fromBlocks (0 : Matrix (Fin A.rank) (Fin A.rank) K) M0 M0ᵀ
            (0 : Matrix (Fin A.rank) (Fin A.rank) K)).det := by
        rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCongr eR eC)]
        congr 1; ext x y; cases x <;> cases y <;> rfl
      rw [hswap]
      -- Swap columns by `Equiv.sumComm` (`det` changes only by `±1`).
      have hne_swap : (Matrix.fromBlocks (0 : Matrix (Fin A.rank) (Fin A.rank) K) M0 M0ᵀ
          (0 : Matrix (Fin A.rank) (Fin A.rank) K)).det ≠ 0 := by
        have heq_mul : (Matrix.fromBlocks (0 : Matrix (Fin A.rank) (Fin A.rank) K) M0 M0ᵀ
            (0 : Matrix (Fin A.rank) (Fin A.rank) K)) *
            (Matrix.fromBlocks (0 : Matrix (Fin A.rank) (Fin A.rank) K)
              (1 : Matrix (Fin A.rank) (Fin A.rank) K)
              (1 : Matrix (Fin A.rank) (Fin A.rank) K)
              (0 : Matrix (Fin A.rank) (Fin A.rank) K)) =
            Matrix.fromBlocks M0 0 0 M0ᵀ := by
          rw [Matrix.fromBlocks_multiply]; simp
        intro h0
        have hmul0 : (Matrix.fromBlocks M0 (0 : Matrix (Fin A.rank) (Fin A.rank) K)
            (0 : Matrix (Fin A.rank) (Fin A.rank) K) M0ᵀ).det = 0 := by
          rw [← heq_mul, Matrix.det_mul, h0, zero_mul]
        rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose] at hmul0
        exact hM0_det (mul_self_eq_zero.mp hmul0)
      exact hne_swap
    -- For every `I ≠ Istar` with `|I| = 2 * A.rank` and `det B[I, I] ≠ 0`, `∑ Istar < ∑ I`.
    have hweight_lt (I : Finset (Fin N)) (hI_card : I.card = 2 * A.rank) (hI_ne : I ≠ Istar)
        (hI_det : ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N) Subtype.val).det ≠ 0) :
        ∑ i ∈ Istar, i.val < ∑ i ∈ I, i.val := by
      have hcard_sum : (leftSet I).card + (rightSet I).card = 2 * A.rank := by
        have := Fintype.card_congr (splitEquiv I)
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe, hI_card] at this
        exact this
      -- `det B[I, I] ≠ 0` implies both `leftSet I` rows and `rightSet I` cols are lin. indep.
      let AI := A.submatrix (Subtype.val : leftSet I → Fin m) (Subtype.val : rightSet I → Fin n)
      have hAI_rank : 2 * AI.rank = 2 * A.rank := by
        have hB_unit : IsUnit (Matrix.fromBlocks (0 : Matrix (leftSet I) (leftSet I) K) AI AIᵀ
            (0 : Matrix (rightSet I) (rightSet I) K)) :=
          (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet_I_eq I ▸ hI_det))
        have hB_rk := Matrix.rank_of_isUnit _ hB_unit
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hcard_sum] at hB_rk
        -- Also `rank (fromBlocks 0 AI AIᵀ 0) ≤ rank (fromBlocks AI 0 0 AIᵀ) ≤ 2 * AI.rank`.
        have hle_2 : (Matrix.fromBlocks (0 : Matrix (leftSet I) (leftSet I) K) AI AIᵀ
            (0 : Matrix (rightSet I) (rightSet I) K)).rank ≤ 2 * AI.rank := by
          let eL := (leftSet I).equivFin
          let eR := (rightSet I).equivFin
          have hsub_eq : (mulmuleyBlock (AI.submatrix eL.symm eR.symm)).rank =
              (Matrix.fromBlocks (0 : Matrix (leftSet I) (leftSet I) K) AI AIᵀ
                (0 : Matrix (rightSet I) (rightSet I) K)).rank := by
            unfold mulmuleyBlock
            rw [Matrix.rank_submatrix]
            have h1 : Matrix.fromBlocks (0 : Matrix (Fin (leftSet I).card) (Fin (leftSet I).card) K)
                (AI.submatrix eL.symm eR.symm) (AI.submatrix eL.symm eR.symm)ᵀ
                (0 : Matrix (Fin (rightSet I).card) (Fin (rightSet I).card) K) =
                (Matrix.fromBlocks (0 : Matrix (leftSet I) (leftSet I) K) AI AIᵀ
                  (0 : Matrix (rightSet I) (rightSet I) K)).submatrix
                  (Equiv.sumCongr eL.symm eR.symm) (Equiv.sumCongr eL.symm eR.symm) := by
              ext x y; cases x <;> cases y <;> rfl
            rw [h1, Matrix.rank_submatrix]
          rw [← hsub_eq, rank_mulmuleyBlock, Matrix.rank_submatrix]
        have hAI_le_A : AI.rank ≤ A.rank := by
          have h1 : (A.submatrix (Subtype.val : leftSet I → Fin m) id).rank ≤ A.rank := by
            rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
            refine Submodule.finrank_mono (Submodule.span_mono ?_)
            rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
          have h2 : AI.rank ≤ (A.submatrix (Subtype.val : leftSet I → Fin m) id).rank := by
            rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
            refine Submodule.finrank_mono (Submodule.span_mono ?_)
            rintro _ ⟨j, rfl⟩; exact ⟨j.val, rfl⟩
          exact h2.trans h1
        omega
      have hAI_rk : AI.rank = A.rank := by omega
      have hL_ge : A.rank ≤ (leftSet I).card := by
        have h1 := Matrix.rank_le_height (AI.submatrix (leftSet I).equivFin.symm
          (rightSet I).equivFin.symm)
        rw [Matrix.rank_submatrix] at h1
        omega
      have hR_ge : A.rank ≤ (rightSet I).card := by
        have h1 := Matrix.rank_le_width (AI.submatrix (leftSet I).equivFin.symm
          (rightSet I).equivFin.symm)
        rw [Matrix.rank_submatrix] at h1
        omega
      have hL_card : (leftSet I).card = A.rank := by omega
      have hR_card' : (rightSet I).card = A.rank := by omega
      have hL_lin : LinearIndependent K (fun i : leftSet I ↦ A.row i.val) := by
        have h1 : LinearIndependent K AI.row := by
          have hfr : Module.finrank K (Submodule.span K (Set.range AI.row)) =
              Fintype.card (leftSet I) := by
            rw [← Matrix.rank_eq_finrank_span_row, hAI_rk, Fintype.card_coe, hL_card]
          exact linearIndependent_iff_card_eq_finrank_span.mpr
            (by rw [Set.finrank, hfr])
        rw [Fintype.linearIndependent_iff] at h1 ⊢
        intro g hg
        refine h1 g (funext fun j ↦ ?_)
        have := congrFun hg j.val
        simpa [AI] using this
      have hR_lin' : LinearIndependent K (fun j : rightSet I ↦ Aᵀ.row j.val) := by
        have h1 : LinearIndependent K AIᵀ.row := by
          have hfr : Module.finrank K (Submodule.span K (Set.range AIᵀ.row)) =
              Fintype.card (rightSet I) := by
            rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose, hAI_rk,
              Fintype.card_coe, hR_card']
          exact linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank, hfr])
        rw [Fintype.linearIndependent_iff] at h1 ⊢
        intro g hg
        refine h1 g (funext fun i ↦ ?_)
        have := congrFun hg i.val
        simpa [AI] using this
      obtain ⟨hL_le, hL_eq⟩ := greedyRowBasis_sum_le A (leftSet I) hL_card hL_lin
      obtain ⟨hR_le, hR_eq⟩ := greedyRowBasis_sum_le Aᵀ (rightSet I)
        (by rw [Matrix.rank_transpose]; exact hR_card') hR_lin'
      have hsum_formula (J : Finset (Fin N)) :
          ∑ x ∈ J, x.val = (∑ i ∈ leftSet J, i.val) +
            (∑ j ∈ rightSet J, (m + j.val)) := by
        rw [← Finset.sum_coe_sort J]
        rw [← Fintype.sum_equiv (splitEquiv J) (fun s ↦ (splitEquiv J s).val.val)
          (fun x ↦ x.val.val) (fun _ ↦ rfl), Fintype.sum_sum_type]
        congr 1
        · rw [← Finset.sum_coe_sort (leftSet J)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (finSumFinEquiv (Sum.inl i.val)).val = i.val.val
          simp [finSumFinEquiv]
        · rw [← Finset.sum_coe_sort (rightSet J)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (finSumFinEquiv (Sum.inr j.val)).val = m + j.val.val
          simp [finSumFinEquiv]
      rw [hsum_formula Istar, hsum_formula I, hleft_Istar, hright_Istar,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, hC_card, hR_card']
      dsimp only [R, C, greedyColBasis] at hL_le hL_eq hR_le hR_eq ⊢
      have hle_tot : (∑ i ∈ greedyRowBasis A, i.val) +
          (A.rank * m + ∑ j ∈ greedyRowBasis Aᵀ, j.val) ≤
          (∑ i ∈ leftSet I, i.val) + (A.rank * m + ∑ j ∈ rightSet I, j.val) := by omega
      refine lt_of_le_of_ne hle_tot fun heq ↦ hI_ne ?_
      have hLeq : leftSet I = R := hL_eq (by omega)
      have hReq : rightSet I = C := hR_eq (by omega)
      ext x
      have hx_iff (J : Finset (Fin N)) :
          x ∈ J ↔ (∃ i ∈ leftSet J, leftEmb i = x) ∨ (∃ j ∈ rightSet J, rightEmb j = x) := by
        rcases h : finSumFinEquiv.symm x with i | j
        · have hx : leftEmb i = x := by
            change finSumFinEquiv (Sum.inl i) = x; rw [← h, finSumFinEquiv.apply_symm_apply]
          simp only [leftSet, rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hxJ; exact Or.inl ⟨i, hx.symm ▸ hxJ, hx⟩
          · rintro (⟨i', hi', hEq⟩ | ⟨j', -, hEq⟩)
            · exact hEq ▸ hi'
            · rw [← hx] at hEq; exact absurd (finSumFinEquiv.injective hEq) (by simp)
        · have hx : rightEmb j = x := by
            change finSumFinEquiv (Sum.inr j) = x; rw [← h, finSumFinEquiv.apply_symm_apply]
          simp only [leftSet, rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hxJ; exact Or.inr ⟨j, hx.symm ▸ hxJ, hx⟩
          · rintro (⟨i', -, hEq⟩ | ⟨j', hj', hEq⟩)
            · rw [← hx] at hEq; exact absurd (finSumFinEquiv.injective hEq) (by simp)
            · exact hEq ▸ hj'
      rw [hx_iff I, hx_iff Istar, hLeq, hReq, hleft_Istar, hright_Istar]
    -- Extract the `t ^ (∑ i ∈ Istar, i.val)` coefficient of `P.coeff (N - 2 * A.rank)`!
    intro hP0
    have hcoeff0 : (P.coeff (N - 2 * A.rank)).coeff (∑ i ∈ Istar, i.val) = 0 := by rw [hP0]; rfl
    rw [charpoly_coeff_eq_sum_principal_minors _ (N - 2 * A.rank) (by omega),
      show N - (N - 2 * A.rank) = 2 * A.rank by omega] at hcoeff0
    change (Polynomial.lcoeff K (∑ i ∈ Istar, i.val)) _ = 0 at hcoeff0
    rw [map_sum] at hcoeff0
    simp only [Polynomial.lcoeff_apply] at hcoeff0
    have hIstar_mem : Istar ∈ Finset.powersetCard (2 * A.rank) (Finset.univ : Finset (Fin N)) :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIstar_card⟩
    rw [Finset.sum_eq_single Istar] at hcoeff0
    · rw [hminor Istar] at hcoeff0
      have hpow_neg : (-1 : K[X]) ^ (2 * A.rank) = 1 := by
        rw [pow_mul]; norm_num
      rw [hpow_neg, one_mul, Polynomial.coeff_C_mul_X_pow] at hcoeff0
      simp only [↓reduceIte] at hcoeff0
      exact hdet_Istar_ne0 hcoeff0
    · intro I hI hIne
      rw [hminor I]
      have hpow_neg : (-1 : K[X]) ^ (2 * A.rank) = 1 := by rw [pow_mul]; norm_num
      rw [hpow_neg, one_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hdetI : ((mulmuleyBlock A).submatrix (Subtype.val : I → Fin N) Subtype.val).det = 0
      · simp [hdetI]
      · have hlt := hweight_lt I (Finset.mem_powersetCard.mp hI).2 hIne hdetI
        simp [show ∑ i ∈ Istar, i.val ≠ ∑ i ∈ I, i.val by omega]
    · intro hnot; exact absurd hIstar_mem hnot
  · -- Part 3: every `P.coeff j` has `t`-degree `≤ N * N`.
    intro j
    by_cases hj : j ≤ N
    · rw [charpoly_coeff_eq_sum_principal_minors _ j hj]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun I _ ↦ ?_⟩
      dsimp only [Function.comp_apply]
      rw [hminor I]
      have hpow : ((-1 : K[X]) ^ (N - j)) = Polynomial.C ((-1 : K) ^ (N - j)) := by simp
      rw [hpow, ← mul_assoc, ← map_mul]
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      calc ∑ i ∈ I, i.val ≤ ∑ _i ∈ I, N := Finset.sum_le_sum fun i _ ↦ i.isLt.le
        _ = I.card * N := by simp
        _ ≤ N * N := Nat.mul_le_mul_right N ((Finset.card_le_univ I).trans (by simp))
    · have hdeg : P.natDegree = N := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp

end MulmuleyRank

end CslibFrontier.Foundations.LinearAlgebra
