module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.Data.Matrix.TotallyRegular

/-!
# Bipartite Block-Rank Lower Bound for Multilinear Cauchy Systems

This module develops a linear-algebraic lower bound for homogeneous multilinear Cauchy linear
systems over arbitrary fields. Given an injective point assignment `a : Fin n → F` and a variable
universe `U ⊆ Fin n`, a function `q : Finset (Fin n) → F` satisfies `SatisfiesCauchySystem a l U q`
when `q` is supported on `(l + 1)`-subsets of `U` and satisfies
`∑ i ∈ U \ S, q (insert i S) / (a i - a z) = 0` for every `l`-subset `S ⊆ U` and every `z ∈ S`.

For any disjoint bipartition `(X, Y)` of `U`, the coefficient matrices `blockMatrix q X Y l k`
(rows indexed by `k`-subsets of `X`, columns by `(l + 1 - k)`-subsets of `Y`) have ranks
`blockRank q X Y l k`. The main result (`core_bipartite_rank_impossible`) proves by strong
induction on the total block rank `R` that no nonzero solution supported on block indices
`k ∈ [a₀, b₀]` (`1 ≤ a₀ ≤ b₀ ≤ l`) can have total rank `R ≤ min(a₀, l + 1 - b₀)`.
-/

public section

open scoped Matrix

namespace CslibFrontier.Computability.Circuit.Arithmetic

universe u

variable {F : Type u} [Field F] {n : ℕ}

/-! ### : Cauchy systems, block matrices, and closure operations -/

/-- A homogeneous degree-`(l + 1)` multilinear Cauchy linear system over an evaluation
assignment `a : Fin n → F`, restricted to a variable universe `U ⊆ Fin n`. -/
@[expose] def SatisfiesCauchySystem (a : Fin n → F) (l : ℕ) (U : Finset (Fin n))
    (q : Finset (Fin n) → F) : Prop :=
  (∀ T : Finset (Fin n), (T.card ≠ l + 1 ∨ ¬ T ⊆ U) → q T = 0) ∧
    (∀ S : Finset (Fin n), S ⊆ U → S.card = l → ∀ z ∈ S,
      ∑ i ∈ U \ S, q (insert i S) / (a i - a z) = 0)

/-- The `k`-th block coefficient matrix of a set-function `q` across a disjoint partition `(X, Y)`,
with rows indexed by `k`-subsets of `X` and columns by `(l + 1 - k)`-subsets of `Y`. -/
@[expose] def blockMatrix (q : Finset (Fin n) → F) (X Y : Finset (Fin n)) (l k : ℕ) :
    Matrix {A : Finset (Fin n) // A ∈ X.powersetCard k}
      {B : Finset (Fin n) // B ∈ Y.powersetCard (l + 1 - k)} F :=
  Matrix.of fun A B => q (A.1 ∪ B.1)

/-- Rank of the `k`-th block matrix across `(X, Y)`. -/
@[expose] noncomputable def blockRank (q : Finset (Fin n) → F) (X Y : Finset (Fin n))
    (l k : ℕ) : ℕ :=
  Matrix.rank (blockMatrix q X Y l k)

/-- Active variables in `X` appearing in the `k`-th block `blockMatrix q X Y l k`. -/
private noncomputable def activeVarsX (q : Finset (Fin n) → F) (X Y : Finset (Fin n))
    (l k : ℕ) : Finset (Fin n) := by
  classical
  exact X.filter fun x =>
    ∃ A ∈ X.powersetCard k, ∃ B ∈ Y.powersetCard (l + 1 - k), x ∈ A ∧ q (A ∪ B) ≠ 0

/-- Active variables in `Y` appearing in the `k`-th block `blockMatrix q X Y l k`. -/
private noncomputable def activeVarsY (q : Finset (Fin n) → F) (X Y : Finset (Fin n))
    (l k : ℕ) : Finset (Fin n) := by
  classical
  exact Y.filter fun y =>
    ∃ A ∈ X.powersetCard k, ∃ B ∈ Y.powersetCard (l + 1 - k), y ∈ B ∧ q (A ∪ B) ≠ 0

private theorem mem_activeVarsX_iff {q : Finset (Fin n) → F} {X Y : Finset (Fin n)}
    {l k : ℕ} {x : Fin n} :
    x ∈ activeVarsX q X Y l k ↔
      x ∈ X ∧ ∃ A ∈ X.powersetCard k, ∃ B ∈ Y.powersetCard (l + 1 - k), x ∈ A ∧ q (A ∪ B) ≠ 0 := by
  classical
  simp only [activeVarsX, Finset.mem_filter]

private theorem mem_activeVarsY_iff {q : Finset (Fin n) → F} {X Y : Finset (Fin n)}
    {l k : ℕ} {y : Fin n} :
    y ∈ activeVarsY q X Y l k ↔
      y ∈ Y ∧ ∃ A ∈ X.powersetCard k, ∃ B ∈ Y.powersetCard (l + 1 - k), y ∈ B ∧ q (A ∪ B) ≠ 0 := by
  classical
  simp only [activeVarsY, Finset.mem_filter]

private theorem activeVarsX_subset (q : Finset (Fin n) → F) (X Y : Finset (Fin n)) (l k : ℕ) :
    activeVarsX q X Y l k ⊆ X := fun _ hx => (mem_activeVarsX_iff.mp hx).1

private theorem activeVarsY_subset (q : Finset (Fin n) → F) (X Y : Finset (Fin n)) (l k : ℕ) :
    activeVarsY q X Y l k ⊆ Y := fun _ hy => (mem_activeVarsY_iff.mp hy).1

/-- Rescaled partial derivative of a set-function `q` with respect to a variable `z ∈ U`. -/
private noncomputable def pderivRescaled (a : Fin n → F) (l : ℕ) (U : Finset (Fin n))
    (z : Fin n) (q : Finset (Fin n) → F) : Finset (Fin n) → F := fun T =>
  if T.card = l ∧ T ⊆ U.erase z then
    q (insert z T) / ∏ t ∈ T, (a t - a z)
  else
    0

/-- Any nonzero vector supported on `Q` orthogonal to the Cauchy matrix with row nodes `P` and
column nodes `Q` (for disjoint `P, Q` and injective `a`) satisfies `P.card < Q.card`. -/
private theorem cauchy_support_gt {a : Fin n → F} (ha : Function.Injective a)
    {P Q : Finset (Fin n)} (hdisj : Disjoint P Q) {w : Fin n → F}
    (hne : ∃ x ∈ Q, w x ≠ 0) (horth : ∀ z ∈ P, ∑ i ∈ Q, w i / (a i - a z) = 0) :
    P.card < Q.card := by
  classical
  by_contra hle
  push Not at hle
  let C : Matrix P Q F := Matrix.cauchy (fun z : P => a z.1) (fun i : Q => a i.1)
  have hreg : C.IsTotallyRegular :=
    Matrix.isTotallyRegular_cauchy
      (ha.comp Subtype.val_injective) (ha.comp Subtype.val_injective)
      fun z i heq => Finset.disjoint_left.mp hdisj z.2 (ha heq ▸ i.2)
  have hmul : ∀ z ∈ (Finset.univ : Finset P), (C *ᵥ fun i : Q => w i.1) z = 0 := fun z _ => by
    have hsum : (C *ᵥ fun i : Q => w i.1) z = - ∑ i ∈ Q, w i / (a i - a z.1) := by
      simp only [Matrix.mulVec, dotProduct, C, Matrix.cauchy_apply]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_coe_sort Q (fun i => -(w i / (a i - a z.1)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsub : a z.1 - a i.1 = -(a i.1 - a z.1) := by ring
      rw [hsub, inv_neg, neg_mul, div_eq_mul_inv, mul_comm]
    rw [hsum, horth z.1 z.2, neg_zero]
  have hcard : (Finset.univ : Finset Q).card ≤ (Finset.univ : Finset P).card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using hle
  have hzero := hreg.eq_zero_of_mulVec_eq_zero hcard
    (fun j hj => absurd (Finset.mem_univ j) hj) hmul
  rcases hne with ⟨x, hxQ, hwx⟩
  exact hwx (congrFun hzero ⟨x, hxQ⟩)

/-- A matrix has rank `0` iff it is the zero matrix. -/
private theorem matrix_rank_eq_zero_iff {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ F) : M.rank = 0 ↔ M = 0 := by
  classical
  constructor
  · intro h0
    rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
    ext i j
    have hmem : M.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin :=
      ⟨Pi.single j 1, rfl⟩
    rw [h0, Submodule.mem_bot] at hmem
    have hi : (M.mulVecLin (Pi.single j 1)) i = 0 := congrFun hmem i
    have hval : (M.mulVecLin (Pi.single j 1)) i = M i j := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hval] at hi
    exact hi
  · rintro rfl
    exact Matrix.rank_zero

/-- A block matrix has rank `0` iff it is the zero matrix. -/
theorem blockRank_eq_zero_iff (q : Finset (Fin n) → F) (X Y : Finset (Fin n))
    (l k : ℕ) : blockRank q X Y l k = 0 ↔ blockMatrix q X Y l k = 0 :=
  matrix_rank_eq_zero_iff _

/-- Diagonal rescaling of rows and columns does not increase matrix rank. -/
private theorem rank_diag_submatrix_le {ι κ ι' κ' : Type*} [Fintype κ] [Fintype κ']
    (M : Matrix ι κ F) (M' : Matrix ι' κ' F)
    (f : ι' → ι) (g : κ' → κ) (α : ι' → F) (β : κ' → F)
    (h : ∀ i j, M' i j = α i * β j * M (f i) (g j)) : M'.rank ≤ M.rank := by
  classical
  let L : (ι → F) →ₗ[F] (ι' → F) :=
    { toFun := fun v i => α i * v (f i)
      map_add' := fun v₁ v₂ => funext fun i => mul_add (α i) (v₁ (f i)) (v₂ (f i))
      map_smul' := fun r v => funext fun i => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hle : LinearMap.range M'.mulVecLin ≤ Submodule.map L (LinearMap.range M.mulVecLin) := by
    rintro _ ⟨w, rfl⟩
    let u : κ → F := fun k => ∑ j ∈ Finset.univ.filter (fun j => g j = k), β j * w j
    refine ⟨M.mulVecLin u, ⟨u, rfl⟩, ?_⟩
    ext i
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, h, u, Finset.mul_sum]
    have hfg : ∑ k : κ, ∑ j ∈ Finset.univ.filter (fun j => g j = k),
          α i * (M (f i) k * (β j * w j)) =
        ∑ k : κ, ∑ j ∈ Finset.univ.filter (fun j => g j = k),
          α i * β j * M (f i) (g j) * w j :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j hj => by
        rw [(Finset.mem_filter.mp hj).2]; ring
    exact hfg.trans (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)
      (fun j => α i * β j * M (f i) (g j) * w j))
  calc M'.rank
      = Module.finrank F (LinearMap.range M'.mulVecLin) := rfl
    _ ≤ Module.finrank F (Submodule.map L (LinearMap.range M.mulVecLin)) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank F (LinearMap.range M.mulVecLin) := Submodule.finrank_map_le L _
    _ = M.rank := rfl

/-- Swapping `X` and `Y` transposes `blockMatrix` and preserves `blockRank`. -/
theorem blockRank_swap (q : Finset (Fin n) → F) (X Y : Finset (Fin n)) {l k : ℕ}
    (hk : k ≤ l + 1) : blockRank q Y X l (l + 1 - k) = blockRank q X Y l k := by
  classical
  have hsub : l + 1 - (l + 1 - k) = k := Nat.sub_sub_self hk
  let e : {A : Finset (Fin n) // A ∈ X.powersetCard (l + 1 - (l + 1 - k))} ≃
      {A : Finset (Fin n) // A ∈ X.powersetCard k} :=
    Equiv.subtypeEquivRight fun A => by rw [hsub]
  have heq : blockMatrix q Y X l (l + 1 - k) = (blockMatrix q X Y l k)ᵀ.submatrix id e := by
    ext B A
    simp only [blockMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
      e, Equiv.subtypeEquivRight_apply_coe, Finset.union_comm]
  rw [blockRank, blockRank, heq]
  have h1 : ((blockMatrix q X Y l k)ᵀ.submatrix id e).rank ≤ (blockMatrix q X Y l k)ᵀ.rank :=
    Matrix.rank_submatrix_le _ _ _
  have h2 : (blockMatrix q X Y l k)ᵀ.rank ≤ ((blockMatrix q X Y l k)ᵀ.submatrix id e).rank := by
    have hback : (blockMatrix q X Y l k)ᵀ =
        ((blockMatrix q X Y l k)ᵀ.submatrix id e).submatrix id e.symm := by
      ext B A
      simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply]
    conv_lhs => rw [hback]
    exact Matrix.rank_submatrix_le _ _ _
  rw [le_antisymm h1 h2, Matrix.rank_transpose]

/-- Swapping `X` and `Y` preserves vanishing of `blockMatrix`. -/
theorem blockMatrix_swap_eq_zero_iff (q : Finset (Fin n) → F) (X Y : Finset (Fin n))
    {l k : ℕ} (hk : k ≤ l + 1) :
    blockMatrix q Y X l (l + 1 - k) = 0 ↔ blockMatrix q X Y l k = 0 := by
  rw [← blockRank_eq_zero_iff, ← blockRank_eq_zero_iff, blockRank_swap q X Y hk]

/-- Swapping `X` and `Y` swaps `activeVarsX` and `activeVarsY`. -/
private theorem activeVarsX_swap (q : Finset (Fin n) → F) (X Y : Finset (Fin n)) {l k : ℕ}
    (hk : k ≤ l + 1) : activeVarsX q Y X l (l + 1 - k) = activeVarsY q X Y l k := by
  ext y
  rw [mem_activeVarsX_iff, mem_activeVarsY_iff, Nat.sub_sub_self hk]
  constructor
  · rintro ⟨hy, B, hB, A, hA, hyB, hne⟩
    exact ⟨hy, A, hA, B, hB, hyB, by rwa [Finset.union_comm]⟩
  · rintro ⟨hy, A, hA, B, hB, hyB, hne⟩
    exact ⟨hy, B, hB, A, hA, hyB, by rwa [Finset.union_comm]⟩

private theorem activeVarsY_swap (q : Finset (Fin n) → F) (X Y : Finset (Fin n)) {l k : ℕ}
    (hk : k ≤ l + 1) : activeVarsY q Y X l (l + 1 - k) = activeVarsX q X Y l k := by
  have h := activeVarsX_swap q Y X (Nat.sub_le (l + 1) k)
  rw [Nat.sub_sub_self hk] at h
  exact h.symm

/-- Truncating a Cauchy system below a zero block `k₀` yields another Cauchy system. -/
theorem cauchySystem_truncate_left {a : Fin n → F} {l k₀ : ℕ} {X Y : Finset (Fin n)}
    {q : Finset (Fin n) → F} (hdisj : Disjoint X Y)
    (hq : SatisfiesCauchySystem a l (X ∪ Y) q)
    (hk₀ : k₀ ≤ l + 1) (hzero : blockMatrix q X Y l k₀ = 0) :
    let q' : Finset (Fin n) → F := fun T => if (T ∩ X).card < k₀ then q T else 0
    SatisfiesCauchySystem a l (X ∪ Y) q' ∧
      (∀ k < k₀, blockMatrix q' X Y l k = blockMatrix q X Y l k) ∧
      (∀ k ≥ k₀, blockMatrix q' X Y l k = 0) := by
  classical
  intro q'
  have hblock_lt : ∀ k < k₀, blockMatrix q' X Y l k = blockMatrix q X Y l k := by
    intro k hk
    ext A B
    have hAX : A.1 ⊆ X := (Finset.mem_powersetCard.mp A.2).1
    have hBY : B.1 ⊆ Y := (Finset.mem_powersetCard.mp B.2).1
    have hinter : (A.1 ∪ B.1) ∩ X = A.1 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxA | hxB, hxX⟩
        · exact hxA
        · exact absurd hxX (Finset.disjoint_right.mp hdisj (hBY hxB))
      · intro hxA; exact ⟨Or.inl hxA, hAX hxA⟩
    simp only [blockMatrix, Matrix.of_apply, q', hinter, (Finset.mem_powersetCard.mp A.2).2,
      ite_eq_left hk]
  have hblock_ge : ∀ k ≥ k₀, blockMatrix q' X Y l k = 0 := by
    intro k hk
    ext A B
    have hAX : A.1 ⊆ X := (Finset.mem_powersetCard.mp A.2).1
    have hBY : B.1 ⊆ Y := (Finset.mem_powersetCard.mp B.2).1
    have hinter : (A.1 ∪ B.1) ∩ X = A.1 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxA | hxB, hxX⟩
        · exact hxA
        · exact absurd hxX (Finset.disjoint_right.mp hdisj (hBY hxB))
      · intro hxA; exact ⟨Or.inl hxA, hAX hxA⟩
    simp only [blockMatrix, Matrix.of_apply, Matrix.zero_apply, q', hinter,
      (Finset.mem_powersetCard.mp A.2).2, ite_eq_right (not_lt.mpr hk)]
  refine ⟨⟨fun T hT => ?_, fun S hSU hScard z hz => ?_⟩, hblock_lt, hblock_ge⟩
  · simp only [q']
    split_ifs
    · exact hq.1 T hT
    · rfl
  · by_cases hlt : (S ∩ X).card + 1 < k₀
    · have hcongr : ∀ i ∈ (X ∪ Y) \ S, q' (insert i S) / (a i - a z) =
          q (insert i S) / (a i - a z) := fun i hi => by
        have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have hcard_le : (insert i S ∩ X).card ≤ (S ∩ X).card + 1 := by
          by_cases hiX : i ∈ X
          · have : insert i S ∩ X = insert i (S ∩ X) := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxS, hxX⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hxS, hxX⟩
              · rintro (rfl | ⟨hxS, hxX⟩)
                · exact ⟨Or.inl rfl, hiX⟩
                · exact ⟨Or.inr hxS, hxX⟩
            rw [this, Finset.card_insert_of_notMem (fun h => hiS (Finset.mem_inter.mp h).1)]
          · have : insert i S ∩ X = S ∩ X := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxS, hxX⟩
                · exact absurd hxX hiX
                · exact ⟨hxS, hxX⟩
              · rintro ⟨hxS, hxX⟩; exact ⟨Or.inr hxS, hxX⟩
            rw [this]; omega
        simp only [q', ite_eq_left (lt_of_le_of_lt hcard_le hlt)]
      rw [Finset.sum_congr rfl hcongr]
      exact hq.2 S hSU hScard z hz
    · by_cases heq : (S ∩ X).card + 1 = k₀
      · have hcongr : ∀ i ∈ (X ∪ Y) \ S, q' (insert i S) / (a i - a z) =
            q (insert i S) / (a i - a z) := fun i hi => by
          have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
          by_cases hiX : i ∈ X
          · have hinter : insert i S ∩ X = insert i (S ∩ X) := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxS, hxX⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hxS, hxX⟩
              · rintro (rfl | ⟨hxS, hxX⟩)
                · exact ⟨Or.inl rfl, hiX⟩
                · exact ⟨Or.inr hxS, hxX⟩
            have hcardX : (insert i S ∩ X).card = k₀ := by
              rw [hinter, Finset.card_insert_of_notMem (fun h => hiS (Finset.mem_inter.mp h).1),
                heq]
            have hcardY : (S ∩ Y).card = l + 1 - k₀ := by
              have hpart : (S ∩ X).card + (S ∩ Y).card = S.card := by
                rw [← Finset.card_union_of_disjoint
                  (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
                congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter]
                constructor
                · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
                · intro hx
                  rcases Finset.mem_union.mp (hSU hx) with hX | hY
                  · exact Or.inl ⟨hx, hX⟩
                  · exact Or.inr ⟨hx, hY⟩
              omega
            have hunion : insert i S = (insert i S ∩ X) ∪ (S ∩ Y) := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro (rfl | hxS)
                · exact Or.inl ⟨Or.inl rfl, hiX⟩
                · rcases Finset.mem_union.mp (hSU hxS) with hxX | hxY
                  · exact Or.inl ⟨Or.inr hxS, hxX⟩
                  · exact Or.inr ⟨hxS, hxY⟩
              · rintro (⟨h, _⟩ | ⟨hxS, _⟩)
                · exact h
                · exact Or.inr hxS
            have hq0 : q (insert i S) = 0 := by
              have hA : insert i S ∩ X ∈ X.powersetCard k₀ :=
                Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcardX⟩
              have hB : S ∩ Y ∈ Y.powersetCard (l + 1 - k₀) :=
                Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcardY⟩
              have h0 := congrFun (congrFun hzero ⟨_, hA⟩) ⟨_, hB⟩
              simp only [blockMatrix, Matrix.of_apply, Matrix.zero_apply] at h0
              rwa [hunion]
            simp only [q', hcardX, lt_irrefl, ↓reduceIte, hq0, zero_div]
          · have hinter : insert i S ∩ X = S ∩ X := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hxS, hxX⟩
                · exact absurd hxX hiX
                · exact ⟨hxS, hxX⟩
              · rintro ⟨hxS, hxX⟩; exact ⟨Or.inr hxS, hxX⟩
            simp only [q', hinter, ite_eq_left (by omega : (S ∩ X).card < k₀)]
        rw [Finset.sum_congr rfl hcongr]
        exact hq.2 S hSU hScard z hz
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hge : k₀ ≤ (S ∩ X).card := by omega
        have hle : (S ∩ X).card ≤ (insert i S ∩ X).card :=
          Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_insert i S))
        simp only [q', ite_eq_right (not_lt.mpr (le_trans hge hle)), zero_div]

/-- Rescaled partial derivatives preserve the Cauchy system (via partial fractions). -/
private theorem cauchySystem_pderiv {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    (hl : 1 ≤ l) {U : Finset (Fin n)} {z : Fin n} (hz : z ∈ U) {q : Finset (Fin n) → F}
    (hq : SatisfiesCauchySystem a l U q) :
    SatisfiesCauchySystem a (l - 1) (U.erase z) (pderivRescaled a l U z q) := by
  classical
  refine ⟨fun T hT => ?_, fun S hSU hScard w hw => ?_⟩
  · simp only [pderivRescaled]
    have hnot : ¬ (T.card = l ∧ T ⊆ U.erase z) := by
      rintro ⟨h1, h2⟩
      rcases hT with hcard | hsub
      · exact hcard (by omega)
      · exact hsub h2
    exact ite_eq_right hnot
  · have hzS : z ∉ S := fun h => (Finset.mem_erase.mp (hSU h)).1 rfl
    have hwz : w ≠ z := fun h => hzS (h ▸ hw)
    have hSz_sub : insert z S ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hz
      · exact Finset.mem_of_mem_erase (hSU hxS)
    have hSz_card : (insert z S).card = l := by
      rw [Finset.card_insert_of_notMem hzS, hScard]; omega
    have hsdiff : U.erase z \ S = U \ insert z S := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
      tauto
    rw [hsdiff]
    let C : F := (∏ t ∈ S, (a t - a z))⁻¹ * (a z - a w)⁻¹
    have hterm : ∀ i ∈ U \ insert z S,
        pderivRescaled a l U z q (insert i S) / (a i - a w) =
          C * (q (insert i (insert z S)) / (a i - a z) -
               q (insert i (insert z S)) / (a i - a w)) := fun i hi => by
      have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
      have hiSz : i ∉ insert z S := (Finset.mem_sdiff.mp hi).2
      have hiz : i ≠ z := fun h => hiSz (Finset.mem_insert.mpr (Or.inl h))
      have hiS : i ∉ S := fun h => hiSz (Finset.mem_insert.mpr (Or.inr h))
      have hiw : i ≠ w := fun h => hiS (h ▸ hw)
      have hcard_iS : (insert i S).card = l := by
        rw [Finset.card_insert_of_notMem hiS, hScard]; omega
      have hsub_iS : insert i S ⊆ U.erase z := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.mem_erase.mpr ⟨hiz, hiU⟩
        · exact hSU hxS
      have hpf : (a i - a z)⁻¹ * (a i - a w)⁻¹ =
          (a z - a w)⁻¹ * ((a i - a z)⁻¹ - (a i - a w)⁻¹) := by
        have h1 : a i - a z ≠ 0 := sub_ne_zero.mpr fun h => hiz (ha h)
        have h2 : a i - a w ≠ 0 := sub_ne_zero.mpr fun h => hiw (ha h)
        have h3 : a z - a w ≠ 0 := sub_ne_zero.mpr fun h => hwz (ha h).symm
        have hdiff : (a i - a z)⁻¹ - (a i - a w)⁻¹ =
            (a z - a w) * ((a i - a z)⁻¹ * (a i - a w)⁻¹) := by
          apply mul_left_cancel₀ h1
          apply mul_left_cancel₀ h2
          rw [mul_sub, mul_sub]
          have t1 : (a i - a w) * ((a i - a z) * (a i - a z)⁻¹) = a i - a w := by
            rw [mul_inv_cancel₀ h1, mul_one]
          have t2 : (a i - a w) * ((a i - a z) * (a i - a w)⁻¹) = a i - a z := by
            rw [← mul_assoc, mul_comm (a i - a w) (a i - a z), mul_assoc,
              mul_inv_cancel₀ h2, mul_one]
          have t3 : (a i - a w) *
              ((a i - a z) * ((a z - a w) * ((a i - a z)⁻¹ * (a i - a w)⁻¹))) = a z - a w := by
            calc (a i - a w) *
                    ((a i - a z) * ((a z - a w) * ((a i - a z)⁻¹ * (a i - a w)⁻¹)))
                = (a z - a w) *
                    (((a i - a z) * (a i - a z)⁻¹) * ((a i - a w) * (a i - a w)⁻¹)) := by ring
              _ = a z - a w := by rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_one, mul_one]
          rw [t1, t2, t3]
          ring
        rw [hdiff, ← mul_assoc, inv_mul_cancel₀ h3, one_mul]
      simp only [pderivRescaled, ite_eq_left (And.intro hcard_iS hsub_iS)]
      rw [Finset.prod_insert hiS, Finset.insert_comm z i S]
      dsimp only [C]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv,
        show q (insert i (insert z S)) * ((a i - a z)⁻¹ * (∏ t ∈ S, (a t - a z))⁻¹) *
            (a i - a w)⁻¹ =
          (∏ t ∈ S, (a t - a z))⁻¹ *
            ((a i - a z)⁻¹ * (a i - a w)⁻¹) * q (insert i (insert z S)) by ring,
        hpf]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hq.2 (insert z S) hSz_sub hSz_card z (Finset.mem_insert_self z S),
      hq.2 (insert z S) hSz_sub hSz_card w (Finset.mem_insert_of_mem hw), sub_self, mul_zero]

/-- Taking a rescaled partial derivative at `z ∈ Y` does not increase `blockRank` at any block. -/
private theorem blockRank_pderiv_Y_le {a : Fin n → F} {l k : ℕ} (hl : 1 ≤ l) (hk : k ≤ l)
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) {z : Fin n} (hz : z ∈ Y)
    (q : Finset (Fin n) → F) :
    blockRank (pderivRescaled a l (X ∪ Y) z q) X (Y.erase z) (l - 1) k ≤
      blockRank q X Y l k := by
  classical
  have hzX : z ∉ X := Finset.disjoint_right.mp hdisj hz
  let f : {A : Finset (Fin n) // A ∈ X.powersetCard k} →
      {A : Finset (Fin n) // A ∈ X.powersetCard k} := id
  let g : {B : Finset (Fin n) // B ∈ (Y.erase z).powersetCard (l - 1 + 1 - k)} →
      {B : Finset (Fin n) // B ∈ Y.powersetCard (l + 1 - k)} := fun B =>
    ⟨insert z B.1, Finset.mem_powersetCard.mpr ⟨by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact hz
      · exact Finset.mem_of_mem_erase ((Finset.mem_powersetCard.mp B.2).1 hxB), by
      have hzB : z ∉ B.1 := fun h =>
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp B.2).1 h)).1 rfl
      rw [Finset.card_insert_of_notMem hzB, (Finset.mem_powersetCard.mp B.2).2]
      omega⟩⟩
  let α : {A : Finset (Fin n) // A ∈ X.powersetCard k} → F := fun A =>
    (∏ t ∈ A.1, (a t - a z))⁻¹
  let β : {B : Finset (Fin n) // B ∈ (Y.erase z).powersetCard (l - 1 + 1 - k)} → F := fun B =>
    (∏ t ∈ B.1, (a t - a z))⁻¹
  refine rank_diag_submatrix_le (blockMatrix q X Y l k)
    (blockMatrix (pderivRescaled a l (X ∪ Y) z q) X (Y.erase z) (l - 1) k) f g α β fun A B => ?_
  have hAX : A.1 ⊆ X := (Finset.mem_powersetCard.mp A.2).1
  have hBY : B.1 ⊆ Y.erase z := (Finset.mem_powersetCard.mp B.2).1
  have hdisjAB : Disjoint A.1 B.1 :=
    hdisj.mono hAX (hBY.trans (Finset.erase_subset z Y))
  have hcardAB : (A.1 ∪ B.1).card = l := by
    rw [Finset.card_union_of_disjoint hdisjAB, (Finset.mem_powersetCard.mp A.2).2,
      (Finset.mem_powersetCard.mp B.2).2]
    omega
  have hsubAB : A.1 ∪ B.1 ⊆ (X ∪ Y).erase z := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact Finset.mem_erase.mpr ⟨fun h => hzX (h ▸ hAX hxA), Finset.mem_union_left Y (hAX hxA)⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hBY hxB)).1,
        Finset.mem_union_right X (Finset.mem_of_mem_erase (hBY hxB))⟩
  have hprod : ∏ t ∈ A.1 ∪ B.1, (a t - a z) =
      (∏ t ∈ A.1, (a t - a z)) * (∏ t ∈ B.1, (a t - a z)) :=
    Finset.prod_union hdisjAB
  have hunion : insert z (A.1 ∪ B.1) = A.1 ∪ insert z B.1 := by
    ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
  simp only [blockMatrix, Matrix.of_apply, pderivRescaled,
    ite_eq_left (And.intro hcardAB hsubAB), hprod, hunion, f, g, α, β, id_eq]
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- Taking a rescaled partial derivative at `z ∈ X` does not increase `blockRank`. -/
private theorem blockRank_pderiv_X_le {a : Fin n → F} {l k : ℕ} (hl : 1 ≤ l) (hk1 : 1 ≤ k)
    (hkl : k ≤ l + 1) {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) {z : Fin n} (hz : z ∈ X)
    (q : Finset (Fin n) → F) :
    blockRank (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y (l - 1) (k - 1) ≤
      blockRank q X Y l k := by
  have h1 : blockRank (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y (l - 1) (k - 1) =
      blockRank (pderivRescaled a l (Y ∪ X) z q) Y (X.erase z) (l - 1) (l + 1 - k) := by
    rw [Finset.union_comm X Y]
    have hsw := blockRank_swap (pderivRescaled a l (Y ∪ X) z q) (X.erase z) Y
      (l := l - 1) (k := k - 1) (by omega)
    have heq : l - 1 + 1 - (k - 1) = l + 1 - k := by omega
    rw [heq] at hsw
    exact hsw.symm
  rw [h1, ← blockRank_swap q X Y hkl]
  exact blockRank_pderiv_Y_le hl (by omega) hdisj.symm hz q

/-- If `z ∈ activeVarsY q X Y l k`, then the rescaled partial derivative at `z` has a nonzero
`k`-th block matrix. -/
private theorem blockMatrix_pderiv_Y_ne_zero {a : Fin n → F} (ha : Function.Injective a)
    {l k : ℕ} (hl : 1 ≤ l) (hk : k ≤ l) {X Y : Finset (Fin n)} (hdisj : Disjoint X Y)
    {q : Finset (Fin n) → F} {z : Fin n} (hz : z ∈ activeVarsY q X Y l k) :
    blockMatrix (pderivRescaled a l (X ∪ Y) z q) X (Y.erase z) (l - 1) k ≠ 0 := by
  classical
  rcases mem_activeVarsY_iff.mp hz with ⟨hzY, A, hA, B, hB, hzB, hqne⟩
  have hAX : A ⊆ X := (Finset.mem_powersetCard.mp hA).1
  have hBY : B ⊆ Y := (Finset.mem_powersetCard.mp hB).1
  have hzX : z ∉ X := Finset.disjoint_right.mp hdisj hzY
  have hBer : B.erase z ∈ (Y.erase z).powersetCard (l - 1 + 1 - k) := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase z hBY, ?_⟩
    rw [Finset.card_erase_of_mem hzB, (Finset.mem_powersetCard.mp hB).2]; omega
  intro h0
  have hent := congrFun (congrFun h0 ⟨A, hA⟩) ⟨B.erase z, hBer⟩
  simp only [blockMatrix, Matrix.of_apply, Matrix.zero_apply, pderivRescaled] at hent
  have hdisjAB : Disjoint A (B.erase z) :=
    hdisj.mono hAX ((Finset.erase_subset z B).trans hBY)
  have hcard : (A ∪ B.erase z).card = l := by
    rw [Finset.card_union_of_disjoint hdisjAB, (Finset.mem_powersetCard.mp hA).2,
      (Finset.mem_powersetCard.mp hBer).2]; omega
  have hsub : A ∪ B.erase z ⊆ (X ∪ Y).erase z := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact Finset.mem_erase.mpr ⟨fun h => hzX (h ▸ hAX hxA), Finset.mem_union_left Y (hAX hxA)⟩
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxB).1,
        Finset.mem_union_right X (hBY (Finset.mem_of_mem_erase hxB))⟩
  rw [ite_eq_left (And.intro hcard hsub)] at hent
  have hunion : insert z (A ∪ B.erase z) = A ∪ B := by
    ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
    by_cases hxz : x = z
    · subst hxz; exact ⟨fun _ => Or.inr hzB, fun _ => Or.inl rfl⟩
    · simp only [hxz, false_or, ne_eq, not_false_eq_true, true_and]
  rw [hunion] at hent
  have hprod_ne : (∏ t ∈ A ∪ B.erase z, (a t - a z)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t ht =>
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp (hsub ht)).1 (ha h)
  exact hqne (div_eq_zero_iff.mp hent |>.resolve_right hprod_ne)

/-- If `z ∉ activeVarsY q X Y l k`, then the rescaled partial derivative at `z` kills block `k`. -/
private theorem blockMatrix_pderiv_Y_eq_zero {a : Fin n → F} {l k : ℕ} (hl : 1 ≤ l) (hk : k ≤ l)
    {X Y : Finset (Fin n)} {q : Finset (Fin n) → F}
    {z : Fin n} (hzY : z ∈ Y) (hnot : z ∉ activeVarsY q X Y l k) :
    blockMatrix (pderivRescaled a l (X ∪ Y) z q) X (Y.erase z) (l - 1) k = 0 := by
  classical
  ext A B
  simp only [blockMatrix, Matrix.of_apply, Matrix.zero_apply, pderivRescaled]
  split_ifs with hcond
  · have hBY : B.1 ⊆ Y.erase z := (Finset.mem_powersetCard.mp B.2).1
    have hzB : z ∉ B.1 := fun h => (Finset.mem_erase.mp (hBY h)).1 rfl
    have hBins : insert z B.1 ∈ Y.powersetCard (l + 1 - k) := by
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact hzY
        · exact Finset.mem_of_mem_erase (hBY hxB)
      · rw [Finset.card_insert_of_notMem hzB, (Finset.mem_powersetCard.mp B.2).2]; omega
    have hunion : insert z (A.1 ∪ B.1) = A.1 ∪ insert z B.1 := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    have hq0 : q (A.1 ∪ insert z B.1) = 0 := by
      by_contra hne
      exact hnot (mem_activeVarsY_iff.mpr
        ⟨hzY, A.1, A.2, insert z B.1, hBins, Finset.mem_insert_self z B.1, hne⟩)
    rw [hunion, hq0, zero_div]
  · rfl

/-! ### : Core bipartite rank lower bound -/

/-- **Left-boundary dichotomy**: at a nonzero block `M_{a₀}` whose left neighbor `M_{a₀ - 1}` is
zero, either some rescaled partial derivative at a variable `z ∈ activeVarsY` strictly drops the
rank of `M_{a₀}`, or the active variable counts satisfy `|varsY| + 2 * a₀ ≤ |varsX| + 1`. -/
private theorem left_boundary_rank_drop_or_var_card_bound {a : Fin n → F}
    (ha : Function.Injective a) {l a₀ : ℕ} (ha1 : 1 ≤ a₀) (hal : a₀ ≤ l)
    {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) {q : Finset (Fin n) → F}
    (hq : SatisfiesCauchySystem a l (X ∪ Y) q)
    (hprev : blockMatrix q X Y l (a₀ - 1) = 0)
    (hne : blockMatrix q X Y l a₀ ≠ 0) :
    (∃ z ∈ activeVarsY q X Y l a₀,
      blockRank (pderivRescaled a l (X ∪ Y) z q) X (Y.erase z) (l - 1) a₀ <
        blockRank q X Y l a₀) ∨
      (activeVarsY q X Y l a₀).card + 2 * a₀ ≤ (activeVarsX q X Y l a₀).card + 1 := by
  classical
  let M := blockMatrix q X Y l a₀
  let r := Matrix.rank M
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h => hne ((matrix_rank_eq_zero_iff M).mp h))
  -- Choose a basis `u` of the column space `LinearMap.range M.mulVecLin` of size `r`.
  let bCol := Module.finBasis F (LinearMap.range M.mulVecLin)
  have hfinrank : Module.finrank F (LinearMap.range M.mulVecLin) = r := rfl
  let u : Fin r → ({A : Finset (Fin n) // A ∈ X.powersetCard a₀} → F) := fun s =>
    (bCol (Fin.cast hfinrank.symm s)).1
  let V : Fin r → {B : Finset (Fin n) // B ∈ Y.powersetCard (l + 1 - a₀)} → F := fun s B =>
    bCol.repr ⟨M.mulVecLin (Pi.single B 1), ⟨Pi.single B 1, rfl⟩⟩ (Fin.cast hfinrank.symm s)
  have hMV : ∀ A B, M A B = ∑ s : Fin r, V s B * u s A := fun A B => by
    have hsum := bCol.sum_repr ⟨M.mulVecLin (Pi.single B 1), ⟨Pi.single B 1, rfl⟩⟩
    have hval := congrArg Subtype.val hsum
    have hA := congrFun hval A
    dsimp only at hA
    have hLHS : (M.mulVecLin (Pi.single B 1)) A = M A B := by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hLHS, ← hA]
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (Equiv.sum_comp (finCongr hfinrank.symm) _).symm
  -- The rows of `V` are linearly independent because `bCol` spans `LinearMap.range M.mulVecLin`.
  have hV_ind : ∀ c : Fin r → F,
      (∀ B, ∑ s : Fin r, c s * V s B = 0) → ∀ s : Fin r, c s = 0 := by
    intro c hc s₀
    have hlin : ∀ w : {B : Finset (Fin n) // B ∈ Y.powersetCard (l + 1 - a₀)} → F,
        ∑ s : Fin r, c s *
          bCol.repr ⟨M.mulVecLin w, ⟨w, rfl⟩⟩ (Fin.cast hfinrank.symm s) = 0 := by
      intro w
      have hw : w = ∑ B, w B • Pi.single B (1 : F) := by
        ext B; simp [Pi.single_apply]
      have hrepr : ∀ s,
          bCol.repr ⟨M.mulVecLin w, ⟨w, rfl⟩⟩ (Fin.cast hfinrank.symm s) =
            ∑ B, w B * V s B := fun s => by
        have h1 : (⟨M.mulVecLin w, ⟨w, rfl⟩⟩ : LinearMap.range M.mulVecLin) =
            ∑ B, w B • (⟨M.mulVecLin (Pi.single B 1), ⟨Pi.single B 1, rfl⟩⟩ :
              LinearMap.range M.mulVecLin) := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, SetLike.val_smul]
          conv_lhs => rw [hw]
          simp only [map_sum, map_smul]
        let φ : LinearMap.range M.mulVecLin →ₗ[F] F :=
          (Finsupp.lapply (Fin.cast hfinrank.symm s)).comp bCol.repr.toLinearMap
        change φ ⟨M.mulVecLin w, ⟨w, rfl⟩⟩ = ∑ B, w B * V s B
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [map_smul, smul_eq_mul]
        rfl
      simp_rw [hrepr, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun B _ => ?_
      have : ∑ s : Fin r, c s * (w B * V s B) = w B * ∑ s : Fin r, c s * V s B := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
      rw [this, hc B, mul_zero]
    rcases (bCol (Fin.cast hfinrank.symm s₀)).2 with ⟨w, hw⟩
    have h0 := hlin w
    have hpt : (⟨M.mulVecLin w, ⟨w, rfl⟩⟩ : LinearMap.range M.mulVecLin) =
        bCol (Fin.cast hfinrank.symm s₀) := Subtype.ext hw
    simp_rw [hpt, Module.Basis.repr_self, Finsupp.single_apply] at h0
    rw [Finset.sum_eq_single s₀] at h0
    · simpa only [↓reduceIte, mul_one] using h0
    · intro s _ hs
      rw [ite_eq_right (fun h => hs (Fin.cast_injective _ h).symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  -- For any `A' ∈ X.powersetCard (a₀ - 1)` and `z ∈ A' ∪ B.1`,
  -- the Cauchy sum over `i ∈ X \ A'` of `M (insert i A') B / (a i - a z)` vanishes.
  have hcauchy_zero : ∀ (A' : Finset (Fin n)) (hA' : A' ∈ X.powersetCard (a₀ - 1))
      (B : {B : Finset (Fin n) // B ∈ Y.powersetCard (l + 1 - a₀)}) (z : Fin n),
      z ∈ A' ∪ B.1 →
      ∑ i ∈ (X \ A').attach,
        M ⟨insert i.1 A', Finset.mem_powersetCard.mpr ⟨Finset.insert_subset
            (Finset.mem_sdiff.mp i.2).1 (Finset.mem_powersetCard.mp hA').1, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2,
              (Finset.mem_powersetCard.mp hA').2]; omega⟩⟩ B /
          (a i.1 - a z) = 0 := by
    intro A' hA' B z hz
    have hA'X : A' ⊆ X := (Finset.mem_powersetCard.mp hA').1
    have hBY : B.1 ⊆ Y := (Finset.mem_powersetCard.mp B.2).1
    have hdisjAB : Disjoint A' B.1 := hdisj.mono hA'X hBY
    have hSsub : A' ∪ B.1 ⊆ X ∪ Y := Finset.union_subset_union hA'X hBY
    have hScard : (A' ∪ B.1).card = l := by
      rw [Finset.card_union_of_disjoint hdisjAB, (Finset.mem_powersetCard.mp hA').2,
        (Finset.mem_powersetCard.mp B.2).2]; omega
    have htot := hq.2 (A' ∪ B.1) hSsub hScard z hz
    have hsplit : (X ∪ Y) \ (A' ∪ B.1) = (X \ A') ∪ (Y \ B.1) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      constructor
      · rintro ⟨hxX | hxY, hxA, hxB⟩
        · exact Or.inl ⟨hxX, hxA⟩
        · exact Or.inr ⟨hxY, hxB⟩
      · rintro (⟨hxX, hxA⟩ | ⟨hxY, hxB⟩)
        · exact ⟨Or.inl hxX, hxA, fun h => Finset.disjoint_left.mp hdisj hxX (hBY h)⟩
        · exact ⟨Or.inr hxY, fun h => Finset.disjoint_right.mp hdisj hxY (hA'X h), hxB⟩
    have hdisjXY : Disjoint (X \ A') (Y \ B.1) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    rw [hsplit, Finset.sum_union hdisjXY] at htot
    have hYzero : ∑ j ∈ Y \ B.1, q (insert j (A' ∪ B.1)) / (a j - a z) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjY : j ∈ Y := (Finset.mem_sdiff.mp hj).1
      have hjB : j ∉ B.1 := (Finset.mem_sdiff.mp hj).2
      have hBins : insert j B.1 ∈ Y.powersetCard (l + 1 - (a₀ - 1)) := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hjY hBY, ?_⟩
        rw [Finset.card_insert_of_notMem hjB, (Finset.mem_powersetCard.mp B.2).2]; omega
      have h0 := congrFun (congrFun hprev ⟨A', hA'⟩) ⟨insert j B.1, hBins⟩
      simp only [blockMatrix, Matrix.of_apply, Matrix.zero_apply] at h0
      have hunion : insert j (A' ∪ B.1) = A' ∪ insert j B.1 := by
        ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rw [hunion, h0, zero_div]
    rw [hYzero, add_zero] at htot
    rw [← htot]
    rw [← Finset.sum_attach (X \ A') (fun i => q (insert i (A' ∪ B.1)) / (a i - a z))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hunion : insert i.1 (A' ∪ B.1) = insert i.1 A' ∪ B.1 := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    simp only [M, blockMatrix, Matrix.of_apply, hunion]
  -- Define `L A' hA' z s = ∑ i ∈ X \ A', u s (insert i A') / (a i - a z)`.
  let L : ∀ (A' : Finset (Fin n)) (_ : A' ∈ X.powersetCard (a₀ - 1)), Fin n → Fin r → F :=
    fun A' hA' z s =>
      ∑ i ∈ (X \ A').attach,
        u s ⟨insert i.1 A', Finset.mem_powersetCard.mpr ⟨Finset.insert_subset
            (Finset.mem_sdiff.mp i.2).1 (Finset.mem_powersetCard.mp hA').1, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2,
              (Finset.mem_powersetCard.mp hA').2]; omega⟩⟩ /
          (a i.1 - a z)
  have hLV : ∀ (A' : Finset (Fin n)) (hA' : A' ∈ X.powersetCard (a₀ - 1))
      (B : {B : Finset (Fin n) // B ∈ Y.powersetCard (l + 1 - a₀)}) (z : Fin n),
      z ∈ A' ∪ B.1 → ∑ s : Fin r, V s B * L A' hA' z s = 0 := by
    intro A' hA' B z hz
    have h0 := hcauchy_zero A' hA' B z hz
    simp_rw [hMV, div_eq_mul_inv, Finset.sum_mul] at h0
    rw [Finset.sum_comm] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [L, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_assoc]
  -- Case split: does there exist `A'`, `z ∈ activeVarsY`, `s₀` with `L A' hA' z s₀ ≠ 0`?
  by_cases hex : ∃ (A' : Finset (Fin n)) (hA' : A' ∈ X.powersetCard (a₀ - 1))
      (z : Fin n) (_ : z ∈ activeVarsY q X Y l a₀) (s₀ : Fin r), L A' hA' z s₀ ≠ 0
  · left
    rcases hex with ⟨A', hA', z, hzY_act, s₀, hLne⟩
    have hzY : z ∈ Y := activeVarsY_subset q X Y l a₀ hzY_act
    have hzX : z ∉ X := Finset.disjoint_right.mp hdisj hzY
    refine ⟨z, hzY_act, ?_⟩
    -- Express every column of `blockMatrix (pderivRescaled z q) X (Y.erase z) (l - 1) a₀`
    -- as a linear combination of the `r - 1` vectors `u'_s` (`s ≠ s₀`)!
    let M' := blockMatrix (pderivRescaled a l (X ∪ Y) z q) X (Y.erase z) (l - 1) a₀
    let c : Fin r → F := fun s => L A' hA' z s
    let u' : {s : Fin r // s ≠ s₀} → ({A : Finset (Fin n) // A ∈ X.powersetCard a₀} → F) :=
      fun s A => (∏ t ∈ A.1, (a t - a z))⁻¹ * (u s.1 A - (c s.1 / c s₀) * u s₀ A)
    have hcol_mem : ∀ B : {B : Finset (Fin n) // B ∈ (Y.erase z).powersetCard (l - 1 + 1 - a₀)},
        M'.mulVecLin (Pi.single B 1) ∈ Submodule.span F (Set.range u') := by
      intro B
      have hBY : B.1 ⊆ Y.erase z := (Finset.mem_powersetCard.mp B.2).1
      have hzB : z ∉ B.1 := fun h => (Finset.mem_erase.mp (hBY h)).1 rfl
      let B' : {B : Finset (Fin n) // B ∈ Y.powersetCard (l + 1 - a₀)} :=
        ⟨insert z B.1, Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hzY
          (hBY.trans (Finset.erase_subset z Y)), by
          rw [Finset.card_insert_of_notMem hzB, (Finset.mem_powersetCard.mp B.2).2]; omega⟩⟩
      have hrel : ∑ s : Fin r, V s B' * c s = 0 :=
        hLV A' hA' B' z (Finset.mem_union_right A' (Finset.mem_insert_self z B.1))
      have hVs₀ : V s₀ B' = - ∑ s ∈ Finset.univ.erase s₀, (c s / c s₀) * V s B' := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun s => V s B' * c s) (Finset.mem_univ s₀)
        rw [hrel] at hsplit
        have h1 : V s₀ B' * c s₀ = - ∑ s ∈ Finset.univ.erase s₀, V s B' * c s :=
          eq_neg_of_add_eq_zero_left hsplit
        have h2 := congrArg (· / c s₀) h1
        rw [mul_div_cancel_right₀ _ hLne, neg_div, div_eq_mul_inv, Finset.sum_mul] at h2
        rw [h2]; congr 1
        refine Finset.sum_congr rfl fun s _ => by rw [div_eq_mul_inv]; ring
      let βB : F := (∏ t ∈ B.1, (a t - a z))⁻¹
      have hcol_eq : M'.mulVecLin (Pi.single B 1) =
          ∑ s : {s : Fin r // s ≠ s₀}, (βB * V s.1 B') • u' s := by
        ext A
        have hAX : A.1 ⊆ X := (Finset.mem_powersetCard.mp A.2).1
        have hdisjAB : Disjoint A.1 B.1 :=
          hdisj.mono hAX (hBY.trans (Finset.erase_subset z Y))
        have hcardAB : (A.1 ∪ B.1).card = l := by
          rw [Finset.card_union_of_disjoint hdisjAB, (Finset.mem_powersetCard.mp A.2).2,
            (Finset.mem_powersetCard.mp B.2).2]; omega
        have hsubAB : A.1 ∪ B.1 ⊆ (X ∪ Y).erase z := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxB
          · exact Finset.mem_erase.mpr
              ⟨fun h => hzX (h ▸ hAX hxA), Finset.mem_union_left Y (hAX hxA)⟩
          · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hBY hxB)).1,
              Finset.mem_union_right X (Finset.mem_of_mem_erase (hBY hxB))⟩
        have hunion : insert z (A.1 ∪ B.1) = A.1 ∪ B'.1 := by
          ext x; simp only [B', Finset.mem_insert, Finset.mem_union]; tauto
        have hM'A : (M'.mulVecLin (Pi.single B 1)) A =
            (∏ t ∈ A.1, (a t - a z))⁻¹ * βB * M A B' := by
          have h1 : (M'.mulVecLin (Pi.single B 1)) A = M' A B := by
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
              mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [h1]
          simp only [M', blockMatrix, Matrix.of_apply, pderivRescaled,
            ite_eq_left (And.intro hcardAB hsubAB), hunion, Finset.prod_union hdisjAB,
            div_eq_mul_inv, mul_inv, βB, M]
          ring
        rw [hM'A, hMV A B']
        have hsum_er : ∑ s : Fin r, V s B' * u s A =
            ∑ s ∈ Finset.univ.erase s₀, V s B' * (u s A - (c s / c s₀) * u s₀ A) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), hVs₀, neg_mul,
            Finset.sum_mul, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hsum_er]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, u']
        have hsum_bij :
            ∑ s : {s : Fin r // s ≠ s₀},
                βB * V s.1 B' * ((∏ t ∈ A.1, (a t - a z))⁻¹ * (u s.1 A - c s.1 / c s₀ * u s₀ A)) =
              ∑ s ∈ Finset.univ.erase s₀,
                βB * V s B' * ((∏ t ∈ A.1, (a t - a z))⁻¹ * (u s A - c s / c s₀ * u s₀ A)) :=
          Finset.sum_bij (fun s _ => s.1)
            (fun s _ => Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun s hs => ⟨⟨s, (Finset.mem_erase.mp hs).1⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hsum_bij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hcol_eq]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    have hrange_le : LinearMap.range M'.mulVecLin ≤ Submodule.span F (Set.range u') := by
      rintro _ ⟨w, rfl⟩
      have hw : w = ∑ B, w B • Pi.single B (1 : F) := by ext B; simp [Pi.single_apply]
      rw [hw, map_sum]
      exact Submodule.sum_mem _ fun B _ => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (hcol_mem B)
    have hle : Matrix.rank M' ≤ r - 1 := by
      calc Matrix.rank M'
          = Module.finrank F (LinearMap.range M'.mulVecLin) := rfl
        _ ≤ Module.finrank F (Submodule.span F (Set.range u')) := Submodule.finrank_mono hrange_le
        _ ≤ Fintype.card {s : Fin r // s ≠ s₀} := finrank_span_le_card (Set.range u') |>.trans
            (Set.toFinset_range u' ▸ Finset.card_image_le)
        _ = r - 1 := by
            rw [show Fintype.card {s : Fin r // s ≠ s₀} = (Finset.univ.erase s₀).card from by
              rw [← Fintype.card_coe]
              exact Fintype.card_congr (Equiv.subtypeEquivRight fun s => by simp)]
            rw [Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, Fintype.card_fin]
    change Matrix.rank M' < r
    omega
  · -- Otherwise, `L A' hA' z s = 0` for all `A'`, `z ∈ activeVarsY`, and `s : Fin r`.
    right
    push Not at hex
    -- Pick `s₀ : Fin r` and `A₀ ∈ X.powersetCard a₀` with `u s₀ A₀ ≠ 0`.
    let s₀ : Fin r := ⟨0, hr_pos⟩
    have hu_ne : u s₀ ≠ 0 := fun h0 =>
      bCol.ne_zero (Fin.cast hfinrank.symm s₀) (Subtype.ext h0)
    have hexA₀ : ∃ A₀, u s₀ A₀ ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hu_ne (funext hnone)
    rcases hexA₀ with ⟨A₀, huA₀⟩
    -- Every `A` with `u s₀ A ≠ 0` satisfies `A ⊆ activeVarsX q X Y l a₀`.
    have hu_supp : ∀ A, u s₀ A ≠ 0 → A.1 ⊆ activeVarsX q X Y l a₀ := by
      intro A huA x hxA
      have hmem : u s₀ ∈ LinearMap.range M.mulVecLin := (bCol (Fin.cast hfinrank.symm s₀)).2
      rcases hmem with ⟨w, hw⟩
      have hsum_ne : ∑ B, M A B * w B ≠ 0 := by
        have h1 : (M.mulVecLin w) A = u s₀ A := congrFun hw A
        have h2 : (M.mulVecLin w) A = ∑ B, M A B * w B := rfl
        rw [← h2, h1]
        exact huA
      have hexB : ∃ B, M A B ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hsum_ne (Finset.sum_eq_zero fun B _ => by rw [hnone B, zero_mul])
      rcases hexB with ⟨B, hMAB⟩
      exact mem_activeVarsX_iff.mpr
        ⟨(Finset.mem_powersetCard.mp A.2).1 hxA, A.1, A.2, B.1, B.2, hxA, hMAB⟩
    -- Pick `x₀ ∈ A₀` and set `A' := A₀.erase x₀`.
    have hA₀_ne : A₀.1.Nonempty := Finset.card_pos.mp (by
      rw [(Finset.mem_powersetCard.mp A₀.2).2]; omega)
    rcases hA₀_ne with ⟨x₀, hx₀A₀⟩
    let A' := A₀.1.erase x₀
    have hA'_sub_act : A' ⊆ activeVarsX q X Y l a₀ :=
      (Finset.erase_subset x₀ A₀.1).trans (hu_supp A₀ huA₀)
    have hA'mem : A' ∈ X.powersetCard (a₀ - 1) := Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset x₀ A₀.1).trans (Finset.mem_powersetCard.mp A₀.2).1, by
        rw [Finset.card_erase_of_mem hx₀A₀, (Finset.mem_powersetCard.mp A₀.2).2]⟩
    -- Also `L A' hA'mem z s₀ = 0` for every `z ∈ A'`, by `hV_ind` and `hLV`.
    have hL_A' : ∀ z ∈ A', L A' hA'mem z s₀ = 0 := fun z hzA' =>
      hV_ind (fun s => L A' hA'mem z s)
        (fun B => by
          have h := hLV A' hA'mem B z (Finset.mem_union_left B.1 hzA')
          rw [← h]
          exact Finset.sum_congr rfl fun s _ => mul_comm _ _) s₀
    -- Apply `cauchy_support_gt` to `P := A' ∪ activeVarsY` and `Q := activeVarsX \ A'`.
    let P := A' ∪ activeVarsY q X Y l a₀
    let Q := activeVarsX q X Y l a₀ \ A'
    have hactX_sub : activeVarsX q X Y l a₀ ⊆ X := activeVarsX_subset q X Y l a₀
    have hactY_sub : activeVarsY q X Y l a₀ ⊆ Y := activeVarsY_subset q X Y l a₀
    have hdisjPQ : Disjoint P Q := by
      refine Finset.disjoint_left.mpr fun x hxP hxQ => ?_
      rcases Finset.mem_union.mp hxP with hxA' | hxY
      · exact (Finset.mem_sdiff.mp hxQ).2 hxA'
      · exact Finset.disjoint_left.mp hdisj
          (hactX_sub (Finset.mem_sdiff.mp hxQ).1) (hactY_sub hxY)
    let w : Fin n → F := fun i =>
      if hi : i ∈ X \ A' then
        u s₀ ⟨insert i A', Finset.mem_powersetCard.mpr ⟨Finset.insert_subset
          (Finset.mem_sdiff.mp hi).1 (Finset.mem_powersetCard.mp hA'mem).1, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi).2,
            (Finset.mem_powersetCard.mp hA'mem).2]; omega⟩⟩
      else 0
    have hw_ne : ∃ x ∈ Q, w x ≠ 0 := by
      refine ⟨x₀, Finset.mem_sdiff.mpr ⟨hu_supp A₀ huA₀ hx₀A₀, Finset.notMem_erase x₀ A₀.1⟩, ?_⟩
      have hx₀X : x₀ ∈ X \ A' := Finset.mem_sdiff.mpr
        ⟨(Finset.mem_powersetCard.mp A₀.2).1 hx₀A₀, Finset.notMem_erase x₀ A₀.1⟩
      simp only [w, hx₀X, ↓reduceDIte]
      have hins : (⟨insert x₀ A', Finset.mem_powersetCard.mpr ⟨Finset.insert_subset
          (Finset.mem_sdiff.mp hx₀X).1 (Finset.mem_powersetCard.mp hA'mem).1, by
          rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx₀X).2,
            (Finset.mem_powersetCard.mp hA'mem).2]; omega⟩⟩ :
          {A : Finset (Fin n) // A ∈ X.powersetCard a₀}) = A₀ :=
        Subtype.ext (Finset.insert_erase hx₀A₀)
      rw [hins]; exact huA₀
    have hw_orth : ∀ z ∈ P, ∑ i ∈ Q, w i / (a i - a z) = 0 := fun z hzP => by
      have hQ_sub : Q ⊆ X \ A' := Finset.sdiff_subset_sdiff hactX_sub Finset.Subset.rfl
      have hsum_eq : ∑ i ∈ Q, w i / (a i - a z) = L A' hA'mem z s₀ := by
        rw [Finset.sum_subset hQ_sub fun i hi hiQ => ?_]
        · simp only [L, ← Finset.sum_attach (X \ A') (fun i => w i / (a i - a z))]
          refine Finset.sum_congr rfl fun i _ => by simp only [w, i.2, ↓reduceDIte]
        · have hw0 : w i = 0 := by
            simp only [w, hi, ↓reduceDIte]
            by_contra hu_nz
            have hi_act := hu_supp _ hu_nz (Finset.mem_insert_self i A')
            exact hiQ (Finset.mem_sdiff.mpr ⟨hi_act, (Finset.mem_sdiff.mp hi).2⟩)
          rw [hw0, zero_div]
      rw [hsum_eq]
      rcases Finset.mem_union.mp hzP with hzA' | hzY_act
      · exact hL_A' z hzA'
      · exact hex A' hA'mem z hzY_act s₀
    have hlt := cauchy_support_gt ha hdisjPQ hw_ne hw_orth
    have hcardP : P.card = A'.card + (activeVarsY q X Y l a₀).card :=
      Finset.card_union_of_disjoint (hdisj.mono (Finset.mem_powersetCard.mp hA'mem).1 hactY_sub)
    have hcardQ : Q.card = (activeVarsX q X Y l a₀).card - A'.card :=
      Finset.card_sdiff_of_subset hA'_sub_act
    have hcardA' : A'.card = a₀ - 1 := (Finset.mem_powersetCard.mp hA'mem).2
    have hleA' : A'.card ≤ (activeVarsX q X Y l a₀).card := Finset.card_le_card hA'_sub_act
    omega

/-- **Core Bipartite Rank Lower Bound**: no nonzero solution `q` of the Cauchy system supported on
blocks `[a₀, b₀]` can have total block rank `R ≤ min(a₀, l + 1 - b₀)`. -/
theorem core_bipartite_rank_impossible {a : Fin n → F} (ha : Function.Injective a) :
    ∀ R : ℕ, ∀ (l a₀ b₀ : ℕ) (X Y : Finset (Fin n)) (q : Finset (Fin n) → F),
      Disjoint X Y →
      SatisfiesCauchySystem a l (X ∪ Y) q →
      1 ≤ a₀ → a₀ ≤ b₀ → b₀ ≤ l →
      (∀ k ≤ l + 1, (k < a₀ ∨ b₀ < k) → blockMatrix q X Y l k = 0) →
      (∃ k ∈ Finset.Icc a₀ b₀, blockMatrix q X Y l k ≠ 0) →
      (∑ k ∈ Finset.Icc a₀ b₀, blockRank q X Y l k) ≤ R →
      R ≤ a₀ → R ≤ l + 1 - b₀ →
      False := by
  intro R
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro l a₀ b₀ X Y q hdisj hq ha1 hab hbl hout hne hRsum hRa hRb
    -- Base case `R = 0`: every block has rank 0, contradicting `hne`.
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · rcases hne with ⟨k, hk, hkne⟩
      have hle0 : blockRank q X Y l k ≤ 0 :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk).trans hRsum
      exact hkne ((blockRank_eq_zero_iff q X Y l k).mp (Nat.eq_zero_of_le_zero hle0))
    -- Shrink `[a₀, b₀]` to `[a', b']` where `M_{a'} ≠ 0` and `M_{b'} ≠ 0`.
    classical
    let S := (Finset.Icc a₀ b₀).filter fun k => blockMatrix q X Y l k ≠ 0
    have hSne : S.Nonempty := by
      rcases hne with ⟨k, hk, hkne⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkne⟩⟩
    obtain ⟨a', ha'_eq⟩ : ∃ x, x = S.min' hSne := ⟨_, rfl⟩
    obtain ⟨b', hb'_eq⟩ : ∃ x, x = S.max' hSne := ⟨_, rfl⟩
    have ha'_mem : a' ∈ S := ha'_eq ▸ Finset.min'_mem S hSne
    have hb'_mem : b' ∈ S := hb'_eq ▸ Finset.max'_mem S hSne
    have ha'_Icc : a' ∈ Finset.Icc a₀ b₀ := (Finset.mem_filter.mp ha'_mem).1
    have hb'_Icc : b' ∈ Finset.Icc a₀ b₀ := (Finset.mem_filter.mp hb'_mem).1
    have ha'_ne : blockMatrix q X Y l a' ≠ 0 := (Finset.mem_filter.mp ha'_mem).2
    have hb'_ne : blockMatrix q X Y l b' ≠ 0 := (Finset.mem_filter.mp hb'_mem).2
    have ha'b' : a' ≤ b' := by
      rw [ha'_eq]; exact Finset.min'_le S b' hb'_mem
    have ha₀a' : a₀ ≤ a' := (Finset.mem_Icc.mp ha'_Icc).1
    have hb'b₀ : b' ≤ b₀ := (Finset.mem_Icc.mp hb'_Icc).2
    have hout' : ∀ k ≤ l + 1, (k < a' ∨ b' < k) → blockMatrix q X Y l k = 0 := by
      intro k hkl hk
      by_cases hkI : k ∈ Finset.Icc a₀ b₀
      · by_contra hknz
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hkI, hknz⟩
        rcases hk with hlt | hgt
        · have := Finset.min'_le S k hkS; omega
        · have := Finset.le_max' S k hkS; omega
      · rw [Finset.mem_Icc] at hkI
        exact hout k hkl (by omega)
    have hRsum' : ∑ k ∈ Finset.Icc a' b', blockRank q X Y l k ≤ R :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc ha₀a' hb'b₀) fun _ _ _ => Nat.zero_le _).trans hRsum
    -- Case 1: some interior block `k₀ ∈ (a', b')` vanishes -> truncate to `[a', k₀ - 1]`.
    by_cases hgap : ∃ k₀ ∈ Finset.Ioo a' b', blockMatrix q X Y l k₀ = 0
    · rcases hgap with ⟨k₀, hk₀Ioo, hk₀zero⟩
      have hk₀_gt : a' < k₀ := (Finset.mem_Ioo.mp hk₀Ioo).1
      have hk₀_lt : k₀ < b' := (Finset.mem_Ioo.mp hk₀Ioo).2
      have htr := cauchySystem_truncate_left hdisj hq (by omega : k₀ ≤ l + 1) hk₀zero
      dsimp only at htr
      let q₁ : Finset (Fin n) → F := fun T => if (T ∩ X).card < k₀ then q T else 0
      have hb'_rank_pos : 1 ≤ blockRank q X Y l b' :=
        Nat.pos_of_ne_zero fun h => hb'_ne ((blockRank_eq_zero_iff q X Y l b').mp h)
      have hsum_q₁ : ∑ k ∈ Finset.Icc a' (k₀ - 1), blockRank q₁ X Y l k ≤ R - 1 := by
        have hcongr : ∑ k ∈ Finset.Icc a' (k₀ - 1), blockRank q₁ X Y l k =
            ∑ k ∈ Finset.Icc a' (k₀ - 1), blockRank q X Y l k :=
          Finset.sum_congr rfl fun k hk => by
            rw [blockRank, blockRank,
              htr.2.1 k (by have := (Finset.mem_Icc.mp hk).2; omega)]
        rw [hcongr]
        have hsub : Finset.Icc a' (k₀ - 1) ⊆ (Finset.Icc a' b').erase b' := fun k hk =>
          Finset.mem_erase.mpr ⟨by have := (Finset.mem_Icc.mp hk).2; omega,
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
              by have := (Finset.mem_Icc.mp hk).2; omega⟩⟩
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => blockRank q X Y l k)
          hsub fun _ _ _ => Nat.zero_le _
        have h2 := Finset.add_sum_erase (Finset.Icc a' b') (fun k => blockRank q X Y l k)
          (Finset.mem_Icc.mpr ⟨ha'b', le_rfl⟩)
        omega
      exact ih (R - 1) (by omega) l a' (k₀ - 1) X Y q₁ hdisj htr.1
        (by omega) (by omega) (by omega)
        (fun k hkl hk => by
          rcases hk with hlt | hgt
          · by_cases hkk₀ : k < k₀
            · rw [htr.2.1 k hkk₀]; exact hout' k hkl (Or.inl hlt)
            · exact htr.2.2 k (by omega)
          · exact htr.2.2 k (by omega))
        ⟨a', Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [htr.2.1 a' hk₀_gt]; exact ha'_ne⟩
        hsum_q₁ (by omega) (by omega)
    -- Otherwise, every block in `[a', b']` is nonzero.
    push Not at hgap
    have hall_ne : ∀ k ∈ Finset.Icc a' b', blockMatrix q X Y l k ≠ 0 := fun k hk => by
      have h1 := (Finset.mem_Icc.mp hk).1
      have h2 := (Finset.mem_Icc.mp hk).2
      rcases lt_or_eq_of_le h1 with hlt1 | rfl
      · rcases lt_or_eq_of_le h2 with hlt2 | rfl
        · exact hgap k (Finset.mem_Ioo.mpr ⟨hlt1, hlt2⟩)
        · exact hb'_ne
      · exact ha'_ne
    -- Helper: if `z ∈ Y` gives a nonzero `q'` with a strict rank drop at some `k₀ ∈ [a', b']`.
    have hdropY : ∀ z ∈ Y,
        (∃ k₁ ∈ Finset.Icc a' b',
          blockMatrix (pderivRescaled a l (X ∪ Y) z q) X (Y.erase z) (l - 1) k₁ ≠ 0) →
        (∃ k₀ ∈ Finset.Icc a' b',
          blockRank (pderivRescaled a l (X ∪ Y) z q) X (Y.erase z) (l - 1) k₀ <
            blockRank q X Y l k₀) → False := by
      intro z hzY hne' ⟨k₀, hk₀, hlt₀⟩
      have hl1 : 1 ≤ l := by omega
      have hq' := cauchySystem_pderiv ha hl1 (Finset.mem_union_right X hzY) hq
      have hUeq : (X ∪ Y).erase z = X ∪ Y.erase z := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hxz, hxX | hxY⟩
          · exact Or.inl hxX
          · exact Or.inr ⟨hxz, hxY⟩
        · rintro (hxX | ⟨hxz, hxY⟩)
          · exact ⟨fun h => Finset.disjoint_left.mp hdisj hxX (h ▸ hzY), Or.inl hxX⟩
          · exact ⟨hxz, Or.inr hxY⟩
      rw [hUeq] at hq'
      have hdisj' : Disjoint X (Y.erase z) := hdisj.mono_right (Finset.erase_subset z Y)
      let q' := pderivRescaled a l (X ∪ Y) z q
      have hlt₀' : blockRank q' X (Y.erase z) (l - 1) k₀ < blockRank q X Y l k₀ := hlt₀
      have hsum' : ∑ k ∈ Finset.Icc a' b', blockRank q' X (Y.erase z) (l - 1) k ≤ R - 1 := by
        have hle_each : ∀ k ∈ (Finset.Icc a' b').erase k₀,
            blockRank q' X (Y.erase z) (l - 1) k ≤ blockRank q X Y l k := fun k hk =>
          blockRank_pderiv_Y_le hl1
            (by have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).2; omega) hdisj hzY q
        have h1 := Finset.sum_le_sum hle_each
        have h2 := Finset.add_sum_erase (Finset.Icc a' b')
          (fun k => blockRank q' X (Y.erase z) (l - 1) k) hk₀
        have h3 := Finset.add_sum_erase (Finset.Icc a' b')
          (fun k => blockRank q X Y l k) hk₀
        omega
      have hout_q' : ∀ k ≤ l - 1 + 1, (k < a' ∨ b' < k) →
          blockMatrix q' X (Y.erase z) (l - 1) k = 0 := fun k hkl hk => by
        rw [← blockRank_eq_zero_iff]
        have hle : blockRank q' X (Y.erase z) (l - 1) k ≤ blockRank q X Y l k :=
          blockRank_pderiv_Y_le hl1 (by omega) hdisj hzY q
        have h0 : blockRank q X Y l k = 0 :=
          (blockRank_eq_zero_iff q X Y l k).mpr (hout' k (by omega) hk)
        omega
      rcases Nat.eq_zero_or_pos (R - 1) with hR1 | hR1pos
      · rcases hne' with ⟨k₁, hk₁, hne₁⟩
        have h0 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk₁).trans (hR1 ▸ hsum')
        exact hne₁ ((blockRank_eq_zero_iff _ _ _ _ _).mp (Nat.eq_zero_of_le_zero h0))
      · exact ih (R - 1) (by omega) (l - 1) a' b' X (Y.erase z) q' hdisj' hq'
          (by omega) ha'b' (by omega) hout_q' hne' hsum' (by omega) (by omega)
    -- Symmetric helper for `z ∈ X`.
    have hdropX : ∀ z ∈ X,
        (∃ k₁ ∈ Finset.Icc a' b',
          blockMatrix (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y (l - 1) (k₁ - 1) ≠ 0) →
        (∃ k₀ ∈ Finset.Icc a' b',
          blockRank (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y (l - 1) (k₀ - 1) <
            blockRank q X Y l k₀) → False := by
      intro z hzX hne' ⟨k₀, hk₀, hlt₀⟩
      have hl1 : 1 ≤ l := by omega
      have hq' := cauchySystem_pderiv ha hl1 (Finset.mem_union_left Y hzX) hq
      have hUeq : (X ∪ Y).erase z = X.erase z ∪ Y := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hxz, hxX | hxY⟩
          · exact Or.inl ⟨hxz, hxX⟩
          · exact Or.inr hxY
        · rintro (⟨hxz, hxX⟩ | hxY)
          · exact ⟨hxz, Or.inl hxX⟩
          · exact ⟨fun h => Finset.disjoint_right.mp hdisj hxY (h ▸ hzX), Or.inr hxY⟩
      rw [hUeq] at hq'
      have hdisj' : Disjoint (X.erase z) Y := hdisj.mono_left (Finset.erase_subset z X)
      let q' := pderivRescaled a l (X ∪ Y) z q
      have hlt₀' : blockRank q' (X.erase z) Y (l - 1) (k₀ - 1) < blockRank q X Y l k₀ := hlt₀
      have hsum_shift : ∑ k ∈ Finset.Icc (a' - 1) (b' - 1), blockRank q' (X.erase z) Y (l - 1) k =
          ∑ k ∈ Finset.Icc a' b', blockRank q' (X.erase z) Y (l - 1) (k - 1) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; refine ⟨k - 1, Finset.mem_Icc.mpr ?_, ?_⟩ <;>
            (rw [Finset.mem_Icc] at hk; omega)
        · intro k _; simp only [Nat.add_sub_cancel]
      have hsum' : ∑ k ∈ Finset.Icc (a' - 1) (b' - 1), blockRank q' (X.erase z) Y (l - 1) k ≤
          R - 1 := by
        rw [hsum_shift]
        have hle_each : ∀ k ∈ (Finset.Icc a' b').erase k₀,
            blockRank q' (X.erase z) Y (l - 1) (k - 1) ≤ blockRank q X Y l k := fun k hk =>
          blockRank_pderiv_X_le hl1
            (by have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).1; omega)
            (by have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).2; omega) hdisj hzX q
        have h1 := Finset.sum_le_sum hle_each
        have h2 := Finset.add_sum_erase (Finset.Icc a' b')
          (fun k => blockRank q' (X.erase z) Y (l - 1) (k - 1)) hk₀
        have h3 := Finset.add_sum_erase (Finset.Icc a' b')
          (fun k => blockRank q X Y l k) hk₀
        omega
      have hout_q' : ∀ k ≤ l - 1 + 1, (k < a' - 1 ∨ b' - 1 < k) →
          blockMatrix q' (X.erase z) Y (l - 1) k = 0 := fun k hkl hk => by
        rw [← blockRank_eq_zero_iff]
        have hle : blockRank q' (X.erase z) Y (l - 1) k ≤ blockRank q X Y l (k + 1) := by
          have h := blockRank_pderiv_X_le (a := a) hl1 (k := k + 1) (by omega) (by omega)
            hdisj hzX q
          rwa [Nat.add_sub_cancel] at h
        have h0 : blockRank q X Y l (k + 1) = 0 :=
          (blockRank_eq_zero_iff q X Y l (k + 1)).mpr (hout' (k + 1) (by omega) (by omega))
        omega
      rcases hne' with ⟨k₁, hk₁, hne₁⟩
      have hne_shift : ∃ k ∈ Finset.Icc (a' - 1) (b' - 1),
          blockMatrix q' (X.erase z) Y (l - 1) k ≠ 0 :=
        ⟨k₁ - 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk₁).1; omega,
          by have := (Finset.mem_Icc.mp hk₁).2; omega⟩, hne₁⟩
      rcases Nat.eq_zero_or_pos (R - 1) with hR1 | hR1pos
      · rcases hne_shift with ⟨k, hk, hnek⟩
        have h0 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk).trans (hR1 ▸ hsum')
        exact hnek ((blockRank_eq_zero_iff _ _ _ _ _).mp (Nat.eq_zero_of_le_zero h0))
      · exact ih (R - 1) (by omega) (l - 1) (a' - 1) (b' - 1) (X.erase z) Y q' hdisj' hq'
          (by omega) (by omega) (by omega) hout_q' hne_shift hsum' (by omega) (by omega)
    -- Case 2: Monotonicity of active variable sets across consecutive blocks in `[a', b']`.
    have hsubY_step : ∀ k ∈ Finset.Ico a' b',
        activeVarsY q X Y l (k + 1) ⊆ activeVarsY q X Y l k := by
      intro k hk z hz
      by_contra hnot
      have hzY : z ∈ Y := activeVarsY_subset q X Y l (k + 1) hz
      have hk1 : k + 1 ≤ l := by have := (Finset.mem_Ico.mp hk).2; omega
      have hne_k1 := blockMatrix_pderiv_Y_ne_zero ha (by omega : 1 ≤ l) hk1 hdisj hz
      have h0_k := blockMatrix_pderiv_Y_eq_zero (a := a) (by omega : 1 ≤ l)
        (by omega : k ≤ l) hzY hnot
      have hrk_pos : 0 < blockRank q X Y l k := Nat.pos_of_ne_zero fun h =>
        hall_ne k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,
          le_of_lt (Finset.mem_Ico.mp hk).2⟩) ((blockRank_eq_zero_iff _ _ _ _ _).mp h)
      exact hdropY z hzY
        ⟨k + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
          (Finset.mem_Ico.mp hk).2⟩, hne_k1⟩
        ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, le_of_lt (Finset.mem_Ico.mp hk).2⟩, by
          rw [(blockRank_eq_zero_iff _ _ _ _ _).mpr h0_k]; exact hrk_pos⟩
    have hsubX_step : ∀ k ∈ Finset.Ico a' b',
        activeVarsX q X Y l k ⊆ activeVarsX q X Y l (k + 1) := by
      intro k hk z hz
      by_contra hnot
      have hzX : z ∈ X := activeVarsX_subset q X Y l k hz
      have hkl : k ≤ l := by have := (Finset.mem_Ico.mp hk).2; omega
      have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
      have hswap_z : z ∈ activeVarsY q Y X l (l + 1 - k) := by
        rwa [activeVarsY_swap q X Y (by omega)]
      have hne_swap := blockMatrix_pderiv_Y_ne_zero ha (by omega : 1 ≤ l) (by omega) hdisj.symm
        hswap_z
      have hne_k :
          blockMatrix (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y (l - 1) (k - 1) ≠ 0 := by
        intro h0
        apply hne_swap
        rw [Finset.union_comm Y X]
        have hsw := (blockMatrix_swap_eq_zero_iff (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y
          (l := l - 1) (k := k - 1) (by omega)).mpr h0
        have heq : l - 1 + 1 - (k - 1) = l + 1 - k := by omega
        rwa [heq] at hsw
      have hnot_swap : z ∉ activeVarsY q Y X l (l + 1 - (k + 1)) := by
        rwa [activeVarsY_swap q X Y (by omega)]
      have h0_swap := blockMatrix_pderiv_Y_eq_zero (a := a) (by omega : 1 ≤ l) (by omega)
        hzX hnot_swap
      have h0_k1 : blockMatrix (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y (l - 1) k = 0 := by
        rw [Finset.union_comm Y X] at h0_swap
        have hsw := (blockMatrix_swap_eq_zero_iff (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y
          (l := l - 1) (k := k) (by omega)).mp
        have heq : l - 1 + 1 - k = l + 1 - (k + 1) := by omega
        rw [← heq] at h0_swap
        exact hsw h0_swap
      have hrk1_pos : 0 < blockRank q X Y l (k + 1) := Nat.pos_of_ne_zero fun h =>
        hall_ne (k + 1) (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
          (Finset.mem_Ico.mp hk).2⟩) ((blockRank_eq_zero_iff _ _ _ _ _).mp h)
      exact hdropX z hzX
        ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1, le_of_lt (Finset.mem_Ico.mp hk).2⟩, hne_k⟩
        ⟨k + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hk).1; omega,
          (Finset.mem_Ico.mp hk).2⟩, by
          rw [Nat.add_sub_cancel, (blockRank_eq_zero_iff _ _ _ _ _).mpr h0_k1]; exact hrk1_pos⟩
    have hchain : ∀ m, a' + m ≤ b' →
        activeVarsX q X Y l a' ⊆ activeVarsX q X Y l (a' + m) ∧
        activeVarsY q X Y l (a' + m) ⊆ activeVarsY q X Y l a' := by
      intro m
      induction m with
      | zero => intro _; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      | succ m ihm =>
        intro hm
        rcases ihm (by omega) with ⟨hX, hY⟩
        have hmem : a' + m ∈ Finset.Ico a' b' := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        exact ⟨hX.trans (hsubX_step _ hmem), (hsubY_step _ hmem).trans hY⟩
    have hXab : activeVarsX q X Y l a' ⊆ activeVarsX q X Y l b' := by
      have h := (hchain (b' - a') (by omega)).1
      rwa [Nat.add_sub_cancel' ha'b'] at h
    have hYba : activeVarsY q X Y l b' ⊆ activeVarsY q X Y l a' := by
      have h := (hchain (b' - a') (by omega)).2
      rwa [Nat.add_sub_cancel' ha'b'] at h
    -- Case 3: Left boundary `(X, Y, a')` and right boundary `(Y, X, l + 1 - b')`.
    have hleft := left_boundary_rank_drop_or_var_card_bound ha (by omega : 1 ≤ a')
      (by omega : a' ≤ l) hdisj hq (hout' (a' - 1) (by omega) (Or.inl (by omega))) ha'_ne
    have hineqA : (activeVarsY q X Y l a').card + 2 * a' ≤ (activeVarsX q X Y l a').card + 1 := by
      rcases hleft with ⟨z, hz, hlt⟩ | hineq
      · exfalso
        have hzY : z ∈ Y := activeVarsY_subset q X Y l a' hz
        have hne_a' := blockMatrix_pderiv_Y_ne_zero ha (by omega) (by omega) hdisj hz
        exact hdropY z hzY ⟨a', Finset.mem_Icc.mpr ⟨le_rfl, ha'b'⟩, hne_a'⟩
          ⟨a', Finset.mem_Icc.mpr ⟨le_rfl, ha'b'⟩, hlt⟩
      · exact hineq
    have hq_swap : SatisfiesCauchySystem a l (Y ∪ X) q := by rwa [Finset.union_comm Y X]
    have hprev_swap : blockMatrix q Y X l (l + 1 - b' - 1) = 0 := by
      have heq : l + 1 - b' - 1 = l + 1 - (b' + 1) := by omega
      rw [heq, blockMatrix_swap_eq_zero_iff q X Y (by omega)]
      exact hout' (b' + 1) (by omega) (Or.inr (by omega))
    have hne_swap : blockMatrix q Y X l (l + 1 - b') ≠ 0 := by
      intro h0
      exact hb'_ne ((blockMatrix_swap_eq_zero_iff q X Y (by omega)).mp h0)
    have hright := left_boundary_rank_drop_or_var_card_bound ha (by omega : 1 ≤ l + 1 - b')
      (by omega : l + 1 - b' ≤ l) hdisj.symm hq_swap hprev_swap hne_swap
    have hineqB : (activeVarsX q X Y l b').card + 2 * (l + 1 - b') ≤
        (activeVarsY q X Y l b').card + 1 := by
      rcases hright with ⟨z, hz, hlt⟩ | hineq
      · exfalso
        rw [activeVarsY_swap q X Y (by omega)] at hz
        have hzX : z ∈ X := activeVarsX_subset q X Y l b' hz
        have hne_b' : blockMatrix (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y (l - 1)
            (b' - 1) ≠ 0 := by
          have hz' : z ∈ activeVarsY q Y X l (l + 1 - b') := by
            rwa [activeVarsY_swap q X Y (by omega)]
          have hne_s := blockMatrix_pderiv_Y_ne_zero ha (by omega) (by omega) hdisj.symm hz'
          intro h0
          apply hne_s
          rw [Finset.union_comm Y X]
          have hsw := (blockMatrix_swap_eq_zero_iff (pderivRescaled a l (X ∪ Y) z q)
            (X.erase z) Y (l := l - 1) (k := b' - 1) (by omega)).mpr h0
          have heq : l - 1 + 1 - (b' - 1) = l + 1 - b' := by omega
          rwa [heq] at hsw
        have hlt_b' : blockRank (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y (l - 1) (b' - 1) <
            blockRank q X Y l b' := by
          have h1 : blockRank (pderivRescaled a l (X ∪ Y) z q) (X.erase z) Y (l - 1) (b' - 1) =
              blockRank (pderivRescaled a l (Y ∪ X) z q) Y (X.erase z) (l - 1) (l + 1 - b') := by
            rw [Finset.union_comm X Y]
            have hsw := blockRank_swap (pderivRescaled a l (Y ∪ X) z q) (X.erase z) Y
              (l := l - 1) (k := b' - 1) (by omega)
            have heq : l - 1 + 1 - (b' - 1) = l + 1 - b' := by omega
            rw [heq] at hsw
            exact hsw.symm
          rw [h1, ← blockRank_swap q X Y (by omega)]
          exact hlt
        exact hdropX z hzX ⟨b', Finset.mem_Icc.mpr ⟨ha'b', le_rfl⟩, hne_b'⟩
          ⟨b', Finset.mem_Icc.mpr ⟨ha'b', le_rfl⟩, hlt_b'⟩
      · rwa [activeVarsY_swap q X Y (by omega), activeVarsX_swap q X Y (by omega)] at hineq
    have hcX : (activeVarsX q X Y l a').card ≤ (activeVarsX q X Y l b').card :=
      Finset.card_le_card hXab
    have hcY : (activeVarsY q X Y l b').card ≤ (activeVarsY q X Y l a').card :=
      Finset.card_le_card hYba
    omega

end CslibFrontier.Computability.Circuit.Arithmetic
