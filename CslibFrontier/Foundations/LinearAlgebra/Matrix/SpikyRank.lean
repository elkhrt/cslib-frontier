module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blocky Rank, Spiky Rank, and Matrix Rigidity

A matrix is *blocky* if it is a `{0, 1}`-matrix whose support is a finite union of combinatorial
rectangles with pairwise disjoint row sets and pairwise disjoint column sets (equivalently, after
row and column permutations, a block-diagonal matrix of all-ones blocks and zero blocks). A matrix
is *spiky* if it is the entrywise (Hadamard) product of a blocky matrix and a rank-at-most-one
matrix.

The *blocky rank* `blockyRank M` is the minimum number of blocky matrices whose linear combination
equals `M`, and the *spiky rank* `spikyRank M` is the minimum number of spiky matrices whose sum
equals `M`. Both quantities are subadditive, monotone under passing to submatrices, and satisfy
`spikyRank M ≤ blockyRank M` and `spikyRank M ≤ M.rank`.

Any `m`-sparse matrix over a field satisfies `spikyRank M ≤ 2 * Nat.sqrt m` (and hence
`spikyRank M ^ 2 ≤ 4 * m` and `(spikyRank M : ℝ) ≤ 2 * √m`), proved by splitting rows into heavy
and light rows at threshold `Nat.sqrt m` and decomposing each part into spiky matrices. Combining
this sparsity upper bound with subadditivity and `spikyRank L ≤ L.rank` yields a direct lower
bound on matrix rigidity (`Matrix.rigidity`): for every matrix `M` over a field and every target
rank `r`, `(spikyRank M - r) ^ 2 ≤ 4 * M.rigidity r`.

## Main definitions

* `CslibFrontier.Matrix.IsBlocky M`: `M` is a `{0, 1}`-matrix supported on a disjoint union of
  combinatorial rectangles.
* `CslibFrontier.Matrix.IsSpiky M`: `M` is the entrywise product of a blocky matrix and an outer
  product `Matrix.vecMulVec u v`.
* `CslibFrontier.Matrix.blockyRank M`: minimum number of blocky matrices spanning `M`.
* `CslibFrontier.Matrix.spikyRank M`: minimum number of spiky matrices summing to `M`.

## Main results

* `CslibFrontier.Matrix.spikyRank_add_le`, `CslibFrontier.Matrix.blockyRank_add_le`:
  subadditivity of spiky rank and blocky rank.
* `CslibFrontier.Matrix.spikyRank_le_blockyRank`, `CslibFrontier.Matrix.spikyRank_le_rank`:
  comparison with blocky rank and linear-algebraic rank.
* `CslibFrontier.Matrix.spikyRank_submatrix_le`: monotonicity under passing to submatrices.
* `CslibFrontier.Matrix.spikyRank_le_two_mul_natSqrt_diffCount_zero`,
  `CslibFrontier.Matrix.spikyRank_sq_le_four_mul_diffCount_zero`,
  `CslibFrontier.Matrix.spikyRank_le_two_mul_sqrt_diffCount_zero`: square-root sparsity upper
  bounds on spiky rank.
* `CslibFrontier.Matrix.spikyRank_sub_sq_le_four_mul_rigidity`,
  `CslibFrontier.Matrix.rigidity_ge_spikyRank_sub_sq_div_four`: matrix rigidity lower bounds in
  terms of spiky rank.
-/

public section

open Matrix Function
open scoped BigOperators

namespace CslibFrontier.Matrix

variable {m n m' n' K : Type*}

/-- A matrix `M` is *blocky* if there exist finitely many pairwise disjoint row sets `R_0, ...,
R_{k-1}` and pairwise disjoint column sets `C_0, ..., C_{k-1}` such that `M i j = 1` iff
`∃ l, i ∈ R l ∧ j ∈ C l`, and `0` otherwise. -/
@[expose] def IsBlocky [Zero K] [One K] (M : Matrix m n K) : Prop :=
  ∃ (k : ℕ) (R : Fin k → Set m) (C : Fin k → Set n),
    Pairwise (Disjoint on R) ∧
    Pairwise (Disjoint on C) ∧
    ∀ i j, M i j = @ite K (∃ l, i ∈ R l ∧ j ∈ C l) (Classical.propDecidable _) 1 0

/-- A matrix `M` is *spiky* if it is the entrywise (Hadamard) product of a blocky matrix `B` and
an outer product `Matrix.vecMulVec u v`. -/
@[expose] def IsSpiky [Semiring K] (M : Matrix m n K) : Prop :=
  ∃ (B : Matrix m n K) (u : m → K) (v : n → K),
    IsBlocky B ∧ ∀ i j, M i j = B i j * (u i * v j)

/-- The *blocky rank* of a matrix `M` is the minimum `r : ℕ` such that `M` is a linear combination
of `r` blocky matrices. -/
@[expose] noncomputable def blockyRank [Semiring K] (M : Matrix m n K) : ℕ :=
  sInf {r : ℕ | ∃ (c : Fin r → K) (B : Fin r → Matrix m n K),
    (∀ t, IsBlocky (B t)) ∧ M = ∑ t : Fin r, c t • B t}

/-- The *spiky rank* of a matrix `M` is the minimum `r : ℕ` such that `M` is a sum of `r` spiky
matrices. -/
@[expose] noncomputable def spikyRank [Semiring K] (M : Matrix m n K) : ℕ :=
  sInf {r : ℕ | ∃ (S : Fin r → Matrix m n K),
    (∀ t, IsSpiky (S t)) ∧ M = ∑ t : Fin r, S t}

/-- The zero matrix is blocky (with zero blocks). -/
theorem isBlocky_zero [Zero K] [One K] : IsBlocky (0 : Matrix m n K) :=
  ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0,
    fun _ _ => by simp⟩

/-- A single combinatorial rectangle indicator is blocky. -/
theorem isBlocky_rect [Zero K] [One K] (S : Set m) (T : Set n) :
    IsBlocky (Matrix.of fun i j =>
      @ite K (i ∈ S ∧ j ∈ T) (Classical.propDecidable _) 1 0) := by
  refine ⟨1, fun _ => S, fun _ => T, fun a b h => absurd (Subsingleton.elim a b) h,
    fun a b h => absurd (Subsingleton.elim a b) h, fun i j => ?_⟩
  simp only [Matrix.of_apply]
  congr 1
  exact propext ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

/-- The all-ones matrix is blocky. -/
theorem isBlocky_allOnes [Zero K] [One K] :
    IsBlocky (Matrix.of fun (_ : m) (_ : n) => (1 : K)) :=
  ⟨1, fun _ => Set.univ, fun _ => Set.univ, fun a b h => absurd (Subsingleton.elim a b) h,
    fun a b h => absurd (Subsingleton.elim a b) h, fun _ _ => by simp⟩

/-- The identity matrix on a finite index type is blocky. -/
theorem isBlocky_one [Finite n] [DecidableEq n] [Zero K] [One K] :
    IsBlocky (1 : Matrix n n K) := by
  have := Fintype.ofFinite n
  let e := Fintype.equivFin n
  refine ⟨Fintype.card n, fun l => {e.symm l}, fun l => {e.symm l}, ?_, ?_, fun i j => ?_⟩
  · intro a b hab
    exact Set.disjoint_singleton.mpr (fun h => hab (e.symm.injective h))
  · intro a b hab
    exact Set.disjoint_singleton.mpr (fun h => hab (e.symm.injective h))
  · classical
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq]
      split_ifs with hex
      · rfl
      · exact absurd ⟨e i, (e.symm_apply_apply i).symm, (e.symm_apply_apply i).symm⟩ hex
    · rw [Matrix.one_apply_ne h]
      split_ifs with hex
      · rcases hex with ⟨l, hi, hj⟩
        simp only [Set.mem_singleton_iff] at hi hj
        exact absurd (hi.trans hj.symm) h
      · rfl

/-- Passing to a submatrix along arbitrary row/column maps preserves blockiness. -/
theorem IsBlocky.submatrix [Zero K] [One K] {M : Matrix m n K} (hM : IsBlocky M)
    (f : m' → m) (g : n' → n) : IsBlocky (M.submatrix f g) := by
  rcases hM with ⟨k, S, T, hS, hT, h⟩
  refine ⟨k, fun l => f ⁻¹' S l, fun l => g ⁻¹' T l, ?_, ?_, fun i j => ?_⟩
  · intro a b hab
    exact (hS hab).preimage f
  · intro a b hab
    exact (hT hab).preimage g
  · simp only [Matrix.submatrix_apply, Set.mem_preimage]
    exact h (f i) (g j)

/-- The entrywise (Hadamard) product of two blocky matrices is blocky. -/
theorem IsBlocky.hadamard [MulZeroOneClass K] {A B : Matrix m n K}
    (hA : IsBlocky A) (hB : IsBlocky B) :
    IsBlocky (Matrix.of fun i j => A i j * B i j) := by
  rcases hA with ⟨k₁, S₁, T₁, hS₁, hT₁, hAeq⟩
  rcases hB with ⟨k₂, S₂, T₂, hS₂, hT₂, hBeq⟩
  let e : Fin k₁ × Fin k₂ ≃ Fin (k₁ * k₂) := finProdFinEquiv
  refine ⟨k₁ * k₂, fun l => S₁ (e.symm l).1 ∩ S₂ (e.symm l).2,
    fun l => T₁ (e.symm l).1 ∩ T₂ (e.symm l).2, ?_, ?_, fun i j => ?_⟩
  · intro a b hab
    have hne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
    by_cases h1 : (e.symm a).1 ≠ (e.symm b).1
    · exact (hS₁ h1).mono Set.inter_subset_left Set.inter_subset_left
    · push Not at h1
      have h2 : (e.symm a).2 ≠ (e.symm b).2 := fun h2 => hne (Prod.ext h1 h2)
      exact (hS₂ h2).mono Set.inter_subset_right Set.inter_subset_right
  · intro a b hab
    have hne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
    by_cases h1 : (e.symm a).1 ≠ (e.symm b).1
    · exact (hT₁ h1).mono Set.inter_subset_left Set.inter_subset_left
    · push Not at h1
      have h2 : (e.symm a).2 ≠ (e.symm b).2 := fun h2 => hne (Prod.ext h1 h2)
      exact (hT₂ h2).mono Set.inter_subset_right Set.inter_subset_right
  · classical
    rw [Matrix.of_apply, hAeq i j, hBeq i j]
    have hiff : (∃ l, i ∈ S₁ (e.symm l).1 ∩ S₂ (e.symm l).2 ∧
        j ∈ T₁ (e.symm l).1 ∩ T₂ (e.symm l).2) ↔
        (∃ l₁, i ∈ S₁ l₁ ∧ j ∈ T₁ l₁) ∧ (∃ l₂, i ∈ S₂ l₂ ∧ j ∈ T₂ l₂) := by
      constructor
      · rintro ⟨l, ⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
        exact ⟨⟨(e.symm l).1, hi1, hj1⟩, ⟨(e.symm l).2, hi2, hj2⟩⟩
      · rintro ⟨⟨l₁, hi1, hj1⟩, ⟨l₂, hi2, hj2⟩⟩
        exact ⟨e (l₁, l₂), by simp [hi1, hi2], by simp [hj1, hj2]⟩
    simp only [hiff]
    by_cases h1 : ∃ l₁, i ∈ S₁ l₁ ∧ j ∈ T₁ l₁ <;>
      by_cases h2 : ∃ l₂, i ∈ S₂ l₂ ∧ j ∈ T₂ l₂ <;>
      simp [h1, h2]

/-- The zero matrix is spiky. -/
theorem isSpiky_zero [Semiring K] : IsSpiky (0 : Matrix m n K) :=
  ⟨0, 0, 0, isBlocky_zero, fun _ _ => by simp⟩

/-- Every blocky matrix is spiky. -/
theorem IsBlocky.isSpiky [Semiring K] {B : Matrix m n K} (hB : IsBlocky B) : IsSpiky B :=
  ⟨B, fun _ => 1, fun _ => 1, hB, fun _ _ => by simp⟩

/-- Every outer product `Matrix.vecMulVec u v` is spiky. -/
theorem isSpiky_vecMulVec [Semiring K] (u : m → K) (v : n → K) :
    IsSpiky (Matrix.vecMulVec u v) :=
  ⟨Matrix.of fun _ _ => 1, u, v, isBlocky_allOnes, fun _ _ => by
    simp [Matrix.vecMulVec_apply]⟩

/-- Scalar multiples of spiky matrices are spiky over a commutative semiring. -/
theorem IsSpiky.smul [CommSemiring K] {M : Matrix m n K} (hM : IsSpiky M) (c : K) :
    IsSpiky (c • M) := by
  rcases hM with ⟨B, u, v, hB, hM⟩
  refine ⟨B, fun i => c * u i, v, hB, fun i j => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, hM i j]
  ring

/-- Passing to a submatrix preserves spikiness. -/
theorem IsSpiky.submatrix [Semiring K] {M : Matrix m n K} (hM : IsSpiky M)
    (f : m' → m) (g : n' → n) : IsSpiky (M.submatrix f g) := by
  rcases hM with ⟨B, u, v, hB, hM⟩
  exact ⟨B.submatrix f g, u ∘ f, v ∘ g, hB.submatrix f g, fun i j => by
    simpa [Matrix.submatrix_apply] using hM (f i) (g j)⟩

/-- Every finite diagonal matrix is spiky. -/
theorem isSpiky_diagonal [Finite n] [DecidableEq n] [Semiring K] (w : n → K) :
    IsSpiky (Matrix.diagonal w) := by
  refine ⟨1, w, fun _ => 1, isBlocky_one, fun i j => ?_⟩
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Every finite matrix decomposes into a linear combination of blocky matrices. -/
theorem exists_blocky_decomp [Finite m] [Finite n] [Semiring K] (M : Matrix m n K) :
    ∃ (r : ℕ) (c : Fin r → K) (B : Fin r → Matrix m n K),
      (∀ t, IsBlocky (B t)) ∧ M = ∑ t : Fin r, c t • B t := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  let e : Fin (Fintype.card (m × n)) ≃ m × n := (Fintype.equivFin (m × n)).symm
  refine ⟨Fintype.card (m × n),
    fun t => M (e t).1 (e t).2,
    fun t => Matrix.of fun i j =>
      @ite K (i ∈ ({(e t).1} : Set m) ∧ j ∈ ({(e t).2} : Set n)) (Classical.propDecidable _) 1 0,
    fun t => isBlocky_rect {(e t).1} {(e t).2}, ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  have hterm : ∀ t : Fin (Fintype.card (m × n)),
      (M (e t).1 (e t).2 •
        (Matrix.of fun i' j' =>
          @ite K (i' ∈ ({(e t).1} : Set m) ∧ j' ∈ ({(e t).2} : Set n))
            (Classical.propDecidable _) 1 0)) i j =
      if t = e.symm (i, j) then M i j else 0 := by
    intro t
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Set.mem_singleton_iff]
    by_cases ht : t = e.symm (i, j)
    · subst ht
      simp
    · have hne : ¬ (i = (e t).1 ∧ j = (e t).2) := by
        rintro ⟨h1, h2⟩
        apply ht
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext h1.symm h2.symm
      simp [ht, hne]
  simp_rw [hterm]
  simp

/-- Every finite matrix decomposes into a sum of spiky matrices. -/
theorem exists_spiky_decomp [Finite m] [Finite n] [CommSemiring K] (M : Matrix m n K) :
    ∃ (r : ℕ) (S : Fin r → Matrix m n K), (∀ t, IsSpiky (S t)) ∧ M = ∑ t : Fin r, S t := by
  rcases exists_blocky_decomp M with ⟨r, c, B, hB, hM⟩
  exact ⟨r, fun t => c t • B t, fun t => (hB t).isSpiky.smul (c t), hM⟩

/-- Characterization of `blockyRank M ≤ r`. -/
theorem blockyRank_le_iff [Finite m] [Finite n] [Semiring K] {M : Matrix m n K} {r : ℕ} :
    blockyRank M ≤ r ↔
      ∃ (c : Fin r → K) (B : Fin r → Matrix m n K),
        (∀ t, IsBlocky (B t)) ∧ M = ∑ t : Fin r, c t • B t := by
  constructor
  · intro h
    set k := blockyRank M with hk
    have hne : {j : ℕ | ∃ (c : Fin j → K) (B : Fin j → Matrix m n K),
        (∀ t, IsBlocky (B t)) ∧ M = ∑ t, c t • B t}.Nonempty := by
      rcases exists_blocky_decomp M with ⟨j, c, B, hB, hM⟩
      exact ⟨j, c, B, hB, hM⟩
    have hmem : k ∈ {j : ℕ | ∃ (c : Fin j → K) (B : Fin j → Matrix m n K),
        (∀ t, IsBlocky (B t)) ∧ M = ∑ t, c t • B t} := hk ▸ Nat.sInf_mem hne
    rcases hmem with ⟨c, B, hB, hM⟩
    refine ⟨fun i => if hi : i.val < k then c ⟨i.val, hi⟩ else 0,
      fun i => if hi : i.val < k then B ⟨i.val, hi⟩ else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hB _
      · exact isBlocky_zero
    · rw [hM]
      symm
      refine Finset.sum_bij_ne_zero (fun i _ hi => (⟨i.val, by
        by_contra hge
        exact hi (by simp [hge])⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro a _ _; exact Finset.mem_univ _
      · intro a₁ _ _ a₂ _ _ hEq
        exact Fin.ext (congrArg (Fin.val (n := k)) hEq)
      · intro b _ hb
        refine ⟨⟨b.val, lt_of_lt_of_le b.isLt h⟩, Finset.mem_univ _, ?_, ?_⟩
        · simpa [b.isLt] using hb
        · ext; rfl
      · intro a _ ha
        have hlt : a.val < k := by
          by_contra hge
          exact ha (by simp [hge])
        simp [hlt]
  · rintro ⟨c, B, hB, hM⟩
    exact Nat.sInf_le ⟨c, B, hB, hM⟩

/-- Characterization of `spikyRank M ≤ r`. -/
theorem spikyRank_le_iff [Finite m] [Finite n] [CommSemiring K] {M : Matrix m n K} {r : ℕ} :
    spikyRank M ≤ r ↔
      ∃ (S : Fin r → Matrix m n K), (∀ t, IsSpiky (S t)) ∧ M = ∑ t : Fin r, S t := by
  constructor
  · intro h
    set k := spikyRank M with hk
    have hne : {j : ℕ | ∃ S : Fin j → Matrix m n K,
        (∀ t, IsSpiky (S t)) ∧ M = ∑ t, S t}.Nonempty := by
      rcases exists_spiky_decomp M with ⟨j, S, hS, hM⟩
      exact ⟨j, S, hS, hM⟩
    have hmem : k ∈ {j : ℕ | ∃ S : Fin j → Matrix m n K,
        (∀ t, IsSpiky (S t)) ∧ M = ∑ t, S t} := hk ▸ Nat.sInf_mem hne
    rcases hmem with ⟨S, hS, hM⟩
    refine ⟨fun i => if hi : i.val < k then S ⟨i.val, hi⟩ else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hS _
      · exact isSpiky_zero
    · rw [hM]
      symm
      refine Finset.sum_bij_ne_zero (fun i _ hi => (⟨i.val, by
        by_contra hge
        exact hi (by simp [hge])⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro a _ _; exact Finset.mem_univ _
      · intro a₁ _ _ a₂ _ _ hEq
        exact Fin.ext (congrArg (Fin.val (n := k)) hEq)
      · intro b _ hb
        refine ⟨⟨b.val, lt_of_lt_of_le b.isLt h⟩, Finset.mem_univ _, ?_, ?_⟩
        · simpa [b.isLt] using hb
        · ext; rfl
      · intro a _ ha
        have hlt : a.val < k := by
          by_contra hge
          exact ha (by simp [hge])
        simp [hlt]
  · rintro ⟨S, hS, hM⟩
    exact Nat.sInf_le ⟨S, hS, hM⟩

/-- Subadditivity of spiky rank. -/
theorem spikyRank_add_le [Finite m] [Finite n] [CommSemiring K] (A B : Matrix m n K) :
    spikyRank (A + B) ≤ spikyRank A + spikyRank B := by
  rcases (spikyRank_le_iff (M := A)).mp le_rfl with ⟨SA, hSA, hA⟩
  rcases (spikyRank_le_iff (M := B)).mp le_rfl with ⟨SB, hSB, hB⟩
  rw [spikyRank_le_iff]
  refine ⟨Fin.append SA SB, fun t => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · simpa [Fin.append_left] using hSA i
    · simpa [Fin.append_right] using hSB j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← hA, ← hB]

/-- Subadditivity of blocky rank. -/
theorem blockyRank_add_le [Finite m] [Finite n] [Semiring K] (A B : Matrix m n K) :
    blockyRank (A + B) ≤ blockyRank A + blockyRank B := by
  rcases (blockyRank_le_iff (M := A)).mp le_rfl with ⟨cA, BA, hBA, hA⟩
  rcases (blockyRank_le_iff (M := B)).mp le_rfl with ⟨cB, BB, hBB, hB⟩
  rw [blockyRank_le_iff]
  refine ⟨Fin.append cA cB, Fin.append BA BB, fun t => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · simpa [Fin.append_left] using hBA i
    · simpa [Fin.append_right] using hBB j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← hA, ← hB]

/-- Spiky rank is bounded above by blocky rank. -/
theorem spikyRank_le_blockyRank [Finite m] [Finite n] [CommSemiring K] (A : Matrix m n K) :
    spikyRank A ≤ blockyRank A := by
  rcases (blockyRank_le_iff (M := A)).mp le_rfl with ⟨c, B, hB, hA⟩
  exact spikyRank_le_iff.mpr ⟨fun t => c t • B t, fun t => (hB t).isSpiky.smul (c t), hA⟩

/-- Spiky rank is bounded above by linear-algebraic rank. -/
theorem spikyRank_le_rank [Finite m] [Fintype n] [Field K] (A : Matrix m n K) :
    spikyRank A ≤ A.rank := by
  classical
  set r := A.rank
  let b := Module.finBasisOfFinrankEq K (LinearMap.range A.mulVecLin) (rfl : _ = r)
  let u : Fin r → m → K := fun k => (b k).1
  let v : Fin r → n → K := fun k j => b.repr ⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩ k
  rw [spikyRank_le_iff]
  refine ⟨fun k => Matrix.vecMulVec (u k) (v k), fun k => isSpiky_vecMulVec _ _, ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  have hrep := b.sum_repr ⟨A *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩
  have hval : (∑ k : Fin r, v k j * u k i) = (A *ᵥ Pi.single j (1 : K)) i := by
    have h := congrFun (congrArg Subtype.val hrep) i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    exact h
  have hcol : (A *ᵥ Pi.single j (1 : K)) i = A i j := by
    simp [Matrix.mulVec_single]
  rw [← hcol, ← hval]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Passing to a submatrix does not increase spiky rank. -/
theorem spikyRank_submatrix_le [Finite m] [Finite n] [Finite m'] [Finite n'] [CommSemiring K]
    (A : Matrix m n K) (f : m' → m) (g : n' → n) :
    spikyRank (A.submatrix f g) ≤ spikyRank A := by
  rcases (spikyRank_le_iff (M := A)).mp le_rfl with ⟨S, hS, hA⟩
  rw [spikyRank_le_iff]
  refine ⟨fun t => (S t).submatrix f g, fun t => (hS t).submatrix f g, ?_⟩
  ext i j
  simp [hA, Matrix.submatrix_apply, Matrix.sum_apply]

/-- A matrix with at most one nonzero entry per row is spiky. -/
private theorem isSpiky_of_row_card_le_one [Finite n] [Field K] (M : Matrix m n K)
    (hrow : ∀ i : m, ∀ j₁ j₂ : n, M i j₁ ≠ 0 → M i j₂ ≠ 0 → j₁ = j₂) :
    IsSpiky M := by
  classical
  have : Fintype n := Fintype.ofFinite n
  let e := Fintype.equivFin n
  let B : Matrix m n K := Matrix.of fun i j => if M i j ≠ 0 then 1 else 0
  have hB : IsBlocky B := by
    refine ⟨Fintype.card n, fun l => {i | M i (e.symm l) ≠ 0}, fun l => {e.symm l},
      ?_, ?_, fun i j => ?_⟩
    · intro a b hab
      refine Set.disjoint_left.mpr fun i ha hb => hab ?_
      exact e.symm.injective (hrow i _ _ ha hb)
    · intro a b hab
      exact Set.disjoint_singleton.mpr fun h => hab (e.symm.injective h)
    · simp only [B, Matrix.of_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      by_cases hM : M i j ≠ 0
      · have hex : ∃ l, M i (e.symm l) ≠ 0 ∧ j = e.symm l :=
          ⟨e j, by simpa using hM, (e.symm_apply_apply j).symm⟩
        simp [hM, hex]
      · have hnex : ¬ ∃ l, M i (e.symm l) ≠ 0 ∧ j = e.symm l := by
          rintro ⟨l, hl, rfl⟩; exact hM hl
        simp [hM, hnex]
  refine ⟨B, fun i => ∑ j, M i j, fun _ => 1, hB, fun i j => ?_⟩
  simp only [B, Matrix.of_apply, mul_one]
  split_ifs with hM
  · rw [one_mul]
    symm
    refine Finset.sum_eq_single j (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ j) h)
    by_contra hMb
    exact hb (hrow i b j hMb hM)
  · push Not at hM
    simp [hM]

/-- A matrix with at most `k` nonzero entries in every row has spiky rank at most `k`. -/
private theorem spikyRank_le_of_row_card_le [Finite m] [Fintype n] [DecidableEq K] [Field K]
    (M : Matrix m n K) (k : ℕ)
    (hrow : ∀ i : m, (Finset.univ.filter fun j => M i j ≠ 0).card ≤ k) :
    spikyRank M ≤ k := by
  classical
  induction k generalizing M with
  | zero =>
    have hM0 : M = 0 := by
      ext i j
      by_contra hne
      have hmem : j ∈ Finset.univ.filter (fun j => M i j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      have hpos : 0 < (Finset.univ.filter (fun j => M i j ≠ 0)).card :=
        Finset.card_pos.mpr ⟨j, hmem⟩
      have := hrow i
      omega
    subst hM0
    exact spikyRank_le_iff.mpr ⟨Fin.elim0, fun t => t.elim0, by simp⟩
  | succ k ih =>
    let pick : m → Option n := fun i =>
      if h : (Finset.univ.filter fun j => M i j ≠ 0).Nonempty then
        some h.choose
      else none
    let S : Matrix m n K := Matrix.of fun i j =>
      if pick i = some j then M i j else 0
    have hS_spiky : IsSpiky S := by
      refine isSpiky_of_row_card_le_one S fun i j₁ j₂ h1 h2 => ?_
      have hp1 : pick i = some j₁ := by
        by_contra hne; exact h1 (by simp [S, hne])
      have hp2 : pick i = some j₂ := by
        by_contra hne; exact h2 (by simp [S, hne])
      exact Option.some.inj (hp1.symm.trans hp2)
    have hrem : ∀ i : m, (Finset.univ.filter fun j => (M - S) i j ≠ 0).card ≤ k := by
      intro i
      by_cases hne : (Finset.univ.filter fun j => M i j ≠ 0).Nonempty
      · set j₀ := hne.choose
        have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j => M i j ≠ 0) := hne.choose_spec
        have hpick : pick i = some j₀ := by simp [pick, hne, j₀]
        have hsub : (Finset.univ.filter fun j => (M - S) i j ≠ 0) ⊆
            (Finset.univ.filter fun j => M i j ≠ 0).erase j₀ := by
          intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          rw [Matrix.sub_apply] at hj'
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hEq
            subst hEq
            simp [S, hpick] at hj'
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h0 => hj' ?_⟩
            simp [S, h0]
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_erase_of_mem hj₀_mem).le
        have := hrow i
        omega
      · have hfilt0 : (Finset.univ.filter fun j => M i j ≠ 0) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hne
        have hpick : pick i = none := by simp [pick, hne]
        have hsub : (Finset.univ.filter fun j => (M - S) i j ≠ 0) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.sub_apply, S,
            Matrix.of_apply, hpick, reduceCtorEq, ↓reduceIte, sub_zero, Finset.notMem_empty,
            iff_false, not_not]
          by_contra hMj
          have hmem : j ∈ Finset.univ.filter (fun j => M i j ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hMj⟩
          rw [hfilt0] at hmem
          exact Finset.notMem_empty j hmem
        rw [hsub]
        simp
    have hsplit : M = S + (M - S) := by ext i j; simp
    calc spikyRank M = spikyRank (S + (M - S)) := by rw [← hsplit]
      _ ≤ spikyRank S + spikyRank (M - S) := spikyRank_add_le S (M - S)
      _ ≤ 1 + k := Nat.add_le_add (Nat.sInf_le ⟨fun _ => S, fun _ => hS_spiky, by simp⟩)
          (ih (M - S) hrem)
      _ = k + 1 := Nat.add_comm 1 k

/-- **Sparsity upper bound (integer form)**: every matrix `M` over a field satisfies
`spikyRank M ≤ 2 * Nat.sqrt (Matrix.diffCount M 0)`. -/
theorem spikyRank_le_two_mul_natSqrt_diffCount_zero [Finite m] [Finite n] [Field K]
    (M : Matrix m n K) :
    spikyRank M ≤ 2 * Nat.sqrt (Matrix.diffCount M 0) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  set t := Nat.sqrt (Matrix.diffCount M 0)
  let heavy : m → Prop := fun i => t < (Finset.univ.filter fun j => M i j ≠ 0).card
  let A : Matrix m n K := Matrix.of fun i j => if heavy i then M i j else 0
  let B : Matrix m n K := Matrix.of fun i j => if heavy i then 0 else M i j
  have hM_eq : M = A + B := by
    ext i j
    simp only [Matrix.add_apply, A, B, Matrix.of_apply]
    by_cases h : heavy i <;> simp [h]
  have hB_le : spikyRank B ≤ t := by
    refine spikyRank_le_of_row_card_le B t fun i => ?_
    by_cases h : heavy i
    · have hempty : (Finset.univ.filter fun j => B i j ≠ 0) = ∅ := by
        ext j; simp [B, h]
      simp [hempty]
    · have hle : (Finset.univ.filter fun j => M i j ≠ 0).card ≤ t := Nat.not_lt.mp h
      have heq : (Finset.univ.filter fun j => B i j ≠ 0) =
          (Finset.univ.filter fun j => M i j ≠ 0) := by
        ext j; simp [B, h]
      rw [heq]; exact hle
  have hheavy_card : (Finset.univ.filter heavy).card ≤ t := by
    have hsum_le : (Finset.univ.filter heavy).card * (t + 1) ≤ Matrix.diffCount M 0 := by
      calc (Finset.univ.filter heavy).card * (t + 1)
          = ∑ _i ∈ Finset.univ.filter heavy, (t + 1) := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter heavy, (Finset.univ.filter fun j => M i j ≠ 0).card := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : m, (Finset.univ.filter fun j => M i j ≠ 0).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = Matrix.diffCount M 0 := (Matrix.diffCount_eq_sum M 0).symm
    have hlt_sq : Matrix.diffCount M 0 < (t + 1) * (t + 1) := Nat.lt_succ_sqrt _
    by_contra hgt
    have hge : t + 1 ≤ (Finset.univ.filter heavy).card := Nat.not_le.mp hgt
    have : (t + 1) * (t + 1) ≤ (Finset.univ.filter heavy).card * (t + 1) :=
      Nat.mul_le_mul_right (t + 1) hge
    omega
  have hA_le : spikyRank A ≤ (Finset.univ.filter heavy).card := by
    have hA_rank : A.rank ≤ (Finset.univ.filter heavy).card := by
      rw [← Matrix.rank_transpose A]
      let S : Finset m := Finset.univ.filter heavy
      have hrange : LinearMap.range Aᵀ.mulVecLin ≤
          Submodule.span K (Set.range fun i : S => A i) := by
        rintro v ⟨x, rfl⟩
        have hv : Aᵀ.mulVecLin x = ∑ i ∈ S, x i • A i := by
          ext j
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          · intro i _ hiS
            have hnh : ¬ heavy i := fun hh => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hh⟩)
            simp [A, hnh]
        rw [hv]
        refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      calc Aᵀ.rank = Module.finrank K (LinearMap.range Aᵀ.mulVecLin) := rfl
        _ ≤ Module.finrank K (Submodule.span K (Set.range fun i : S => A i)) :=
            Submodule.finrank_mono hrange
        _ ≤ (Set.range fun i : S => A i).toFinset.card :=
            finrank_span_le_card (R := K) (Set.range fun i : S => A i)
        _ = (Finset.univ.image fun i : S => A i).card := by congr 1; ext; simp
        _ ≤ Fintype.card S := Finset.card_image_le
        _ = S.card := Fintype.card_coe S
    exact (spikyRank_le_rank A).trans hA_rank
  calc spikyRank M = spikyRank (A + B) := by rw [← hM_eq]
    _ ≤ spikyRank A + spikyRank B := spikyRank_add_le A B
    _ ≤ t + t := Nat.add_le_add (hA_le.trans hheavy_card) hB_le
    _ = 2 * t := by ring

/-- **Sparsity upper bound (quadratic form)**: `spikyRank M ^ 2 ≤ 4 * Matrix.diffCount M 0`. -/
theorem spikyRank_sq_le_four_mul_diffCount_zero [Finite m] [Finite n] [Field K]
    (M : Matrix m n K) :
    spikyRank M ^ 2 ≤ 4 * Matrix.diffCount M 0 := by
  have h1 := spikyRank_le_two_mul_natSqrt_diffCount_zero M
  have h2 : Nat.sqrt (Matrix.diffCount M 0) * Nat.sqrt (Matrix.diffCount M 0) ≤
      Matrix.diffCount M 0 := Nat.sqrt_le _
  nlinarith

/-- **Sparsity upper bound (real square-root form)**:
`(spikyRank M : ℝ) ≤ 2 * Real.sqrt (Matrix.diffCount M 0)`. -/
theorem spikyRank_le_two_mul_sqrt_diffCount_zero [Finite m] [Finite n] [Field K]
    (M : Matrix m n K) :
    (spikyRank M : ℝ) ≤ 2 * Real.sqrt (Matrix.diffCount M 0 : ℝ) := by
  have hsq : (spikyRank M : ℝ) ^ 2 ≤ (2 * Real.sqrt (Matrix.diffCount M 0 : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hnat : (spikyRank M : ℝ) ^ 2 ≤ 4 * (Matrix.diffCount M 0 : ℝ) := by
      exact_mod_cast spikyRank_sq_le_four_mul_diffCount_zero M
    linarith
  nlinarith [Real.sqrt_nonneg (Matrix.diffCount M 0 : ℝ), Nat.cast_nonneg (α := ℝ) (spikyRank M)]

/-- **Matrix rigidity lower bound from spiky rank (integer form)**: for any finite matrix `M` over
a field and any target rank `r`, `(spikyRank M - r) ^ 2 ≤ 4 * M.rigidity r`. -/
theorem spikyRank_sub_sq_le_four_mul_rigidity [Finite m] [Fintype n] [Field K]
    (M : Matrix m n K) (r : ℕ) :
    (spikyRank M - r) ^ 2 ≤ 4 * M.rigidity r := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨L, hLrank, hLdiff⟩ := Matrix.exists_rigidity_eq M r
  have hdiff_eq : Matrix.diffCount M L = Matrix.diffCount (M - L) 0 := by
    rw [Matrix.diffCount_eq_card_filter, Matrix.diffCount_eq_card_filter]
    congr 1; ext p; simp [Matrix.sub_apply, sub_ne_zero]
  have htri : spikyRank M ≤ spikyRank L + spikyRank (M - L) := by
    have hsplit : M = L + (M - L) := by ext i j; simp
    conv_lhs => rw [hsplit]
    exact spikyRank_add_le L (M - L)
  have hLsp : spikyRank L ≤ r := (spikyRank_le_rank L).trans hLrank
  have hsub_le : spikyRank M - r ≤ spikyRank (M - L) := by omega
  have hsq : (spikyRank M - r) ^ 2 ≤ spikyRank (M - L) ^ 2 := Nat.pow_le_pow_left hsub_le 2
  have hsp : spikyRank (M - L) ^ 2 ≤ 4 * Matrix.diffCount (M - L) 0 :=
    spikyRank_sq_le_four_mul_diffCount_zero (M - L)
  rw [← hdiff_eq, hLdiff] at hsp
  exact hsq.trans hsp

/-- **Matrix rigidity lower bound from spiky rank (real division form)**: for any finite matrix `M`
over a field and any `r ≤ spikyRank M`, `((spikyRank M : ℝ) - r) ^ 2 / 4 ≤ M.rigidity r`. -/
theorem rigidity_ge_spikyRank_sub_sq_div_four [Finite m] [Fintype n] [Field K]
    (M : Matrix m n K) {r : ℕ} (hr : r ≤ spikyRank M) :
    (((spikyRank M : ℝ) - (r : ℝ)) ^ 2) / 4 ≤ (M.rigidity r : ℝ) := by
  have hnat : ((spikyRank M - r : ℕ) : ℝ) ^ 2 ≤ 4 * (M.rigidity r : ℝ) := by
    exact_mod_cast spikyRank_sub_sq_le_four_mul_rigidity M r
  rw [Nat.cast_sub hr] at hnat
  linarith

end CslibFrontier.Matrix
