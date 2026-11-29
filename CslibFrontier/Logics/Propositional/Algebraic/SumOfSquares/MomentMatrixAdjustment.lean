module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Slack and Perturbation Stability of Subset-Indexed Moment Matrices

This module proves that coordinate-wise noise smoothing `M'_{AB} = (1 - ε)^{|A Δ B|} M_{AB}`
adds quantitative diagonal spectral slack to any positive semidefinite moment matrix indexed by
subsets of `Fin n` of cardinality at most `D` whose diagonal entries are at least `1 / 2` and
whose entries lie in `[-2, 2]`.

The smoothing operator decomposes as a nonnegative combination of rescaled principal submatrices
`M_S` indexed by subsets `S` (`|S| ≤ D`). A weighted Cauchy-Schwarz bound on each `M_S` yields
strict diagonal lower bounds at every degree level `k ≤ D`, which in turn implies perturbation
stability: any symmetric perturbation within entrywise distance
`(1 / 16) * (ε / (32 * D * n)) ^ D` of the smoothed matrix remains positive semidefinite.

## Main definitions

* `SubsetIdx`: subsets of `Fin n` of cardinality at most `D`.
* `diagSubsetId`: diagonal indicator matrix on subsets containing `S` of cardinality `k`.
* `diagSizeId`: diagonal indicator matrix on subsets of cardinality `k`.
* `randomizedMomentMatrix`: coordinate-randomized moment matrix
  `M'_{AB} = (1 - ε)^{|A Δ B|} M_{AB}`.
* `rescaledSubmatrix`: rescaled principal submatrix
  `(M_S)_{AB} = α^{|A \ S| + |B \ S|} M_{AB}` supported on `S ⊆ A ∩ B`.

## Main results

* `rescaledSubmatrix_posSemidef`: `rescaledSubmatrix α S M ⪰ 0` whenever `M ⪰ 0`.
* `rescaledSubmatrix_lower_bound`: spectral lower bound on each rescaled submatrix `M_S`.
* `randomizedMomentMatrix_eq_sum_rescaledSubmatrix`: decomposition of `randomizedMomentMatrix ε M`
  into a nonnegative sum of rescaled submatrices.
* `randomizedMomentMatrix_posSemidef_slack`: explicit diagonal spectral slack lower bound for
  `randomizedMomentMatrix ε M`.
* `perturbed_randomizedMomentMatrix_posSemidef`: perturbation stability of
  `randomizedMomentMatrix ε M` under entrywise `L_∞` perturbations.
-/

public section

namespace CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares

open Finset Matrix
open scoped BigOperators Matrix symmDiff

/-- Subsets of `Fin n` of cardinality at most `D`, indexing degree-`≤ D` multilinear moments. -/
abbrev SubsetIdx (n D : ℕ) := {I : Finset (Fin n) // I.card ≤ D}

/-- Diagonal indicator matrix `Id_{S, k}` on `SubsetIdx n D`: `1` at `(A, A)` when `S ⊆ A` and
`|A| = k`, and `0` otherwise. -/
def diagSubsetId {n D : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ :=
  Matrix.diagonal fun A => if S ⊆ A.1 ∧ A.1.card = k then 1 else 0

/-- Diagonal indicator matrix `Id_k = Id_{∅, k}`. -/
def diagSizeId {n D : ℕ} (k : ℕ) : Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ :=
  diagSubsetId (n := n) (D := D) ∅ k

/-- Randomized moment matrix `M'_{AB} = (1 - ε)^{|A Δ B|} M_{AB}`. -/
def randomizedMomentMatrix {n D : ℕ} (ε : ℝ)
    (M : Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ) :
    Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ :=
  Matrix.of fun A B => (1 - ε) ^ (A.1 ∆ B.1).card * M A B

/-- Rescaled submatrix `(M_S)_{AB} = α^{|A \ S| + |B \ S|} M_{AB}` if `S ⊆ A ∩ B` else `0`. -/
def rescaledSubmatrix {n D : ℕ} (α : ℝ) (S : Finset (Fin n))
    (M : Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ) :
    Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ :=
  Matrix.of fun A B =>
    if S ⊆ A.1 ∧ S ⊆ B.1 then α ^ ((A.1 \ S).card + (B.1 \ S).card) * M A B else 0

private lemma quadForm_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    star x ⬝ᵥ M.mulVec x = ∑ A : ι, ∑ B : ι, x A * M A B * x B := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring

private lemma isHermitian_smul {ι : Type*} (c : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    (c • M).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
  have hAB : M B A = M A B := by
    have := congrFun (congrFun hM A) B
    simpa [Matrix.conjTranspose_apply] using this
  rw [hAB]

private lemma diagSubsetId_isHermitian {n D : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    (diagSubsetId (n := n) (D := D) S k).IsHermitian := by
  ext A B; unfold diagSubsetId
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.diagonal_apply]
  by_cases h : A = B
  · subst h; rfl
  · simp [h, Ne.symm h]

private lemma quadForm_diagSubsetId {n D : ℕ} (S : Finset (Fin n)) (k : ℕ)
    (x : SubsetIdx n D → ℝ) :
    star x ⬝ᵥ (diagSubsetId (n := n) (D := D) S k).mulVec x =
      ∑ A : SubsetIdx n D, if S ⊆ A.1 ∧ A.1.card = k then (x A) ^ 2 else 0 := by
  rw [quadForm_eq]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_eq_single A]
  · unfold diagSubsetId; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> ring
  · intro B _ hBA; unfold diagSubsetId; simp [Matrix.diagonal_apply_ne _ (Ne.symm hBA)]
  · intro h; exact absurd (mem_univ A) h

private lemma rescaledSubmatrix_isHermitian {n D : ℕ} {α : ℝ} {S : Finset (Fin n)}
    {M : Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ} (hM : M.IsHermitian) :
    (rescaledSubmatrix α S M).IsHermitian := by
  ext A B
  simp only [Matrix.conjTranspose_apply, star_trivial, rescaledSubmatrix, Matrix.of_apply]
  have hAB : M B A = M A B := by
    have := congrFun (congrFun hM A) B
    simpa [Matrix.conjTranspose_apply] using this
  by_cases h : S ⊆ A.1 ∧ S ⊆ B.1
  · simp [h, add_comm, hAB]
  · have h' : ¬ (S ⊆ B.1 ∧ S ⊆ A.1) := fun ⟨hb, ha⟩ => h ⟨ha, hb⟩
    simp [h, h']

/-- `rescaledSubmatrix α S M` is PSD whenever `M` is PSD. -/
theorem rescaledSubmatrix_posSemidef {n D : ℕ} {α : ℝ} {S : Finset (Fin n)}
    {M : Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ} (hM : M.PosSemidef) :
    (rescaledSubmatrix α S M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rescaledSubmatrix_isHermitian hM.1, fun x => ?_⟩
  let y : SubsetIdx n D → ℝ := fun A => if S ⊆ A.1 then α ^ (A.1 \ S).card * x A else 0
  have heq : star x ⬝ᵥ (rescaledSubmatrix α S M).mulVec x = star y ⬝ᵥ M.mulVec y := by
    rw [quadForm_eq, quadForm_eq]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    dsimp only [rescaledSubmatrix, Matrix.of_apply, y]
    by_cases hA : S ⊆ A.1 <;> by_cases hB : S ⊆ B.1
    · simp only [hA, hB, and_self, ↓reduceIte, pow_add]; ring
    · simp [hA, hB]
    · simp [hA, hB]
    · simp [hA, hB]
  rw [heq]; exact hM.dotProduct_mulVec_nonneg y

/-- Number of `A : SubsetIdx n D` with `S ⊆ A` and `|A \ S| = j` is at most `n^j`. -/
private lemma card_sdiff_eq_le_pow {n D : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (Finset.univ.filter fun A : SubsetIdx n D => S ⊆ A.1 ∧ (A.1 \ S).card = j).card ≤
      n ^ j := by
  let f : SubsetIdx n D → Finset (Fin n) := fun A => A.1 \ S
  have hinj : Set.InjOn f
      (Finset.univ.filter fun A : SubsetIdx n D => S ⊆ A.1 ∧ (A.1 \ S).card = j : Set _) := by
    intro A hA B hB hAB
    have hSA : S ⊆ A.1 := (mem_filter.mp hA).2.1
    have hSB : S ⊆ B.1 := (mem_filter.mp hB).2.1
    dsimp only [f] at hAB
    apply Subtype.ext
    rw [← Finset.sdiff_union_of_subset hSA, ← Finset.sdiff_union_of_subset hSB, hAB]
  have himg : (Finset.univ.filter fun A : SubsetIdx n D =>
        S ⊆ A.1 ∧ (A.1 \ S).card = j).image f ⊆ (Finset.univ : Finset (Fin n)).powersetCard j := by
    intro T hT
    rcases mem_image.mp hT with ⟨A, hA, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_filter.mp hA).2.2⟩
  calc (Finset.univ.filter fun A : SubsetIdx n D => S ⊆ A.1 ∧ (A.1 \ S).card = j).card
      = ((Finset.univ.filter fun A : SubsetIdx n D => S ⊆ A.1 ∧
        (A.1 \ S).card = j).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).powersetCard j).card := Finset.card_le_card himg
    _ = n.choose j := by simp
    _ ≤ n ^ j := Nat.choose_le_pow n j

/-- Sharp rescaling inequality: for `M ⪰ 0` with `M_{AA} ≥ 1/2`, `|M_{AB}| ≤ 2`, `0 ≤ α ≤ 1`,
`M_S ⪰ (1/4) Id_{S, |S|} - ∑_{j=1}^{D - |S|} (3 n)^j Id_{S, |S| + j}`. -/
theorem rescaledSubmatrix_lower_bound {n D : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {M : Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ} (hM : M.PosSemidef)
    (hdiag : ∀ A : SubsetIdx n D, (1 / 2 : ℝ) ≤ M A A)
    (hbound : ∀ A B : SubsetIdx n D, |M A B| ≤ 2)
    {S : Finset (Fin n)} (hS : S.card ≤ D) :
    (rescaledSubmatrix α S M +
      ∑ j ∈ Finset.Icc 1 (D - S.card), ((3 * (n : ℝ)) ^ j) • diagSubsetId S (S.card + j) -
      (1 / 4 : ℝ) • diagSubsetId S S.card).PosSemidef := by
  set MS := rescaledSubmatrix α S M
  have hMS : MS.PosSemidef := rescaledSubmatrix_posSemidef hM
  have hherm : (MS + ∑ j ∈ Finset.Icc 1 (D - S.card),
      ((3 * (n : ℝ)) ^ j) • diagSubsetId S (S.card + j) -
      (1 / 4 : ℝ) • diagSubsetId S S.card).IsHermitian := by
    refine ((hMS.1.add ?_).sub (isHermitian_smul _ (diagSubsetId_isHermitian S S.card)))
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ),
        (∀ j ∈ s, (f j).IsHermitian) → (∑ j ∈ s, f j).IsHermitian := by
      classical
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hf a (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))
    exact hsum _ _ fun j _ => isHermitian_smul _ (diagSubsetId_isHermitian S (S.card + j))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun x => ?_⟩
  -- Define `M'_S` via diagonal scaling `u(S) = 1/√2`, `u(A) = √2` for `S ⊂neq A`, else `0`.
  let u : SubsetIdx n D → ℝ := fun A =>
    if A.1 = S then (Real.sqrt 2)⁻¹ else if S ⊆ A.1 then Real.sqrt 2 else 0
  have hM'_nn : 0 ≤ star (fun A => u A * x A) ⬝ᵥ MS.mulVec (fun A => u A * x A) :=
    hMS.dotProduct_mulVec_nonneg (fun A => u A * x A)
  -- Express `xᵀ M'_S x - xᵀ M_S x`:
  have hdiff : star (fun A => u A * x A) ⬝ᵥ MS.mulVec (fun A => u A * x A) -
      star x ⬝ᵥ MS.mulVec x =
      ∑ A : SubsetIdx n D, ∑ B : SubsetIdx n D,
        (u A * u B - 1) * (x A * MS A B * x B) := by
    rw [quadForm_eq, quadForm_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => by ring
  let strictSup : Finset (SubsetIdx n D) :=
    Finset.univ.filter fun A : SubsetIdx n D => S ⊆ A.1 ∧ A.1 ≠ S
  have hMS_le2 : ∀ A B : SubsetIdx n D, |MS A B| ≤ 2 := fun A B => by
    dsimp only [MS, rescaledSubmatrix, Matrix.of_apply]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (pow_nonneg hα0 _)]
      have hpow : α ^ ((A.1 \ S).card + (B.1 \ S).card) ≤ 1 := pow_le_one₀ hα0 hα1
      calc α ^ ((A.1 \ S).card + (B.1 \ S).card) * |M A B|
          ≤ 1 * 2 := mul_le_mul hpow (hbound A B) (abs_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    · simp
  have hMS_SS : (1 / 2 : ℝ) ≤ MS ⟨S, hS⟩ ⟨S, hS⟩ := by
    dsimp only [MS, rescaledSubmatrix, Matrix.of_apply]
    simpa using hdiag ⟨S, hS⟩
  -- Evaluate term-by-term bound on `xᵀ M'_S x - xᵀ M_S x`:
  have hdiff_le : star (fun A => u A * x A) ⬝ᵥ MS.mulVec (fun A => u A * x A) -
      star x ⬝ᵥ MS.mulVec x ≤
      -(1 / 4 : ℝ) * (x ⟨S, hS⟩) ^ 2 +
        2 * (∑ A ∈ strictSup, |x A|) ^ 2 := by
    rw [hdiff]
    have hsq_expand : 2 * (∑ A ∈ strictSup, |x A|) ^ 2 =
        ∑ A : SubsetIdx n D, ∑ B : SubsetIdx n D,
          if (S ⊆ A.1 ∧ A.1 ≠ S) ∧ (S ⊆ B.1 ∧ B.1 ≠ S) then 2 * |x A| * |x B| else 0 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      have h1 : ∑ A ∈ strictSup, 2 * (|x A| * ∑ B ∈ strictSup, |x B|) =
          ∑ A ∈ strictSup, ∑ B ∈ strictSup, 2 * |x A| * |x B| :=
        Finset.sum_congr rfl fun A _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => by ring
      rw [h1]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hA : S ⊆ A.1 ∧ A.1 ≠ S
      · simp [hA.1, hA.2, strictSup, Finset.sum_filter]
      · simp [hA]
    have hS_term : -(1 / 4 : ℝ) * (x ⟨S, hS⟩) ^ 2 =
        ∑ A : SubsetIdx n D, ∑ B : SubsetIdx n D,
          if A.1 = S ∧ B.1 = S then -(1 / 4 : ℝ) * (x A) ^ 2 else 0 := by
      rw [Finset.sum_eq_single ⟨S, hS⟩]
      · rw [Finset.sum_eq_single ⟨S, hS⟩]
        · simp
        · intro B _ hB
          have : B.1 ≠ S := fun h => hB (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (mem_univ _) h
      · intro A _ hA
        have : A.1 ≠ S := fun h => hA (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    rw [hS_term, hsq_expand, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun B _ => ?_
    by_cases hAS : A.1 = S <;> by_cases hBS : B.1 = S
    · have hAeq : A = ⟨S, hS⟩ := Subtype.ext hAS
      have hBeq : B = ⟨S, hS⟩ := Subtype.ext hBS
      subst hAeq; subst hBeq
      have hu : u ⟨S, hS⟩ * u ⟨S, hS⟩ - 1 = -(1 / 2 : ℝ) := by
        dsimp only [u]; simp only [↓reduceIte]
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      simp only [ne_eq, not_true_eq_false, and_false, and_self, ↓reduceIte, add_zero]
      rw [hu]
      nlinarith [sq_nonneg (x ⟨S, hS⟩), hMS_SS]
    · by_cases hSB : S ⊆ B.1
      · have hu : u A * u B - 1 = 0 := by
          dsimp only [u]; simp only [hAS, hBS, hSB, ↓reduceIte]
          rw [inv_mul_cancel₀ (by positivity), sub_self]
        simp [hu, hAS, hBS]
      · have hMS0 : MS A B = 0 := by dsimp only [MS, rescaledSubmatrix]; simp [hSB]
        simp [hMS0, hAS, hBS, hSB]
    · by_cases hSA : S ⊆ A.1
      · have hu : u A * u B - 1 = 0 := by
          dsimp only [u]; simp only [hAS, hBS, hSA, ↓reduceIte]
          rw [mul_inv_cancel₀ (by positivity), sub_self]
        simp [hu, hAS, hBS]
      · have hMS0 : MS A B = 0 := by dsimp only [MS, rescaledSubmatrix]; simp [hSA]
        simp [hMS0, hAS, hBS, hSA]
    · by_cases hSA : S ⊆ A.1 <;> by_cases hSB : S ⊆ B.1
      · have hu : u A * u B - 1 = 1 := by
          dsimp only [u]; simp only [hAS, hBS, hSA, hSB, ↓reduceIte]
          rw [Real.mul_self_sqrt (by norm_num)]; norm_num
        simp only [hAS, hBS, hSA, hSB, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]
        rw [hu, one_mul]
        calc x A * MS A B * x B ≤ |x A * MS A B * x B| := le_abs_self _
          _ = |x A| * |MS A B| * |x B| := by rw [abs_mul, abs_mul]
          _ ≤ |x A| * 2 * |x B| := by gcongr; exact hMS_le2 A B
          _ = 2 * |x A| * |x B| := by ring
      · have hMS0 : MS A B = 0 := by dsimp only [MS, rescaledSubmatrix]; simp [hSB]
        simp [hMS0, hAS, hBS, hSB]
      · have hMS0 : MS A B = 0 := by dsimp only [MS, rescaledSubmatrix]; simp [hSA]
        simp [hMS0, hAS, hBS, hSA]
      · have hMS0 : MS A B = 0 := by dsimp only [MS, rescaledSubmatrix]; simp [hSA]
        simp [hMS0, hAS, hBS, hSA]
  -- Weighted Cauchy-Schwarz on `2 * (∑_{A ∈ strictSup} |x A|)^2` with weight `(3 n)^{-|A \ S|/2}`:
  have hcs_bound : 2 * (∑ A ∈ strictSup, |x A|) ^ 2 ≤
      ∑ j ∈ Finset.Icc 1 (D - S.card), (3 * (n : ℝ)) ^ j *
        (∑ A : SubsetIdx n D, if S ⊆ A.1 ∧ A.1.card = S.card + j then (x A) ^ 2 else 0) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    let w : SubsetIdx n D → ℝ := fun A => Real.sqrt (((3 * (n : ℝ)) ^ (A.1 \ S).card)⁻¹)
    let v : SubsetIdx n D → ℝ := fun A => Real.sqrt ((3 * (n : ℝ)) ^ (A.1 \ S).card) * |x A|
    have hwv : ∀ A ∈ strictSup, |x A| = w A * v A := fun A _ => by
      dsimp only [w, v]
      rw [← mul_assoc, ← Real.sqrt_mul (by positivity), inv_mul_cancel₀ (by positivity),
        Real.sqrt_one, one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq strictSup w v
    rw [Finset.sum_congr rfl hwv]
    have hw_sq : ∑ A ∈ strictSup, (w A) ^ 2 ≤ 1 / 2 := by
      have hsq : ∀ A ∈ strictSup, (w A) ^ 2 = ((3 * (n : ℝ)) ^ (A.1 \ S).card)⁻¹ := fun A _ =>
        Real.sq_sqrt (by positivity)
      rw [Finset.sum_congr rfl hsq]
      have hmaps : ∀ A ∈ strictSup, (A.1 \ S).card ∈ Finset.Icc 1 (D - S.card) := by
        intro A hA
        have ⟨hSA, hne⟩ := (mem_filter.mp hA).2
        have hcard : (A.1 \ S).card = A.1.card - S.card := Finset.card_sdiff_of_subset hSA
        have hpos : 1 ≤ (A.1 \ S).card := by
          by_contra h0
          have h0' : (A.1 \ S).card = 0 := by omega
          have hempty : A.1 \ S = ∅ := Finset.card_eq_zero.mp h0'
          have hsub : A.1 ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hempty
          exact hne (Finset.Subset.antisymm hsub hSA)
        exact Finset.mem_Icc.mpr ⟨hpos, by have := A.2; omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      calc ∑ j ∈ Finset.Icc 1 (D - S.card),
              ∑ A ∈ strictSup.filter (fun A => (A.1 \ S).card = j),
                ((3 * (n : ℝ)) ^ (A.1 \ S).card)⁻¹
          = ∑ j ∈ Finset.Icc 1 (D - S.card),
              ((strictSup.filter (fun A => (A.1 \ S).card = j)).card : ℝ) *
                ((3 * (n : ℝ)) ^ j)⁻¹ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hc : ∀ A ∈ strictSup.filter (fun A => (A.1 \ S).card = j),
                ((3 * (n : ℝ)) ^ (A.1 \ S).card)⁻¹ = ((3 * (n : ℝ)) ^ j)⁻¹ := fun A hA => by
              rw [(mem_filter.mp hA).2]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc 1 (D - S.card), (n : ℝ) ^ j * ((3 * (n : ℝ)) ^ j)⁻¹ := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (strictSup.filter (fun A => (A.1 \ S).card = j)).card ≤ n ^ j :=
              (Finset.card_le_card fun A hA => by
                have h1 := mem_filter.mp hA
                exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h1.1).2.1, h1.2⟩).trans
                (card_sdiff_eq_le_pow S j)
            exact_mod_cast hle
        _ = ∑ j ∈ Finset.Icc 1 (D - S.card), ((1 / 3 : ℝ)) ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, mul_inv, one_div, inv_pow]
            field_simp [hn_pos.ne']
        _ ≤ 1 / 2 := by
            have hgeom : ∑ j ∈ Finset.Icc 1 (D - S.card), (1 / 3 : ℝ) ^ j ≤
                ∑ j ∈ Finset.range (D - S.card + 1), (1 / 3 : ℝ) ^ j - 1 := by
              have hsub : Finset.Icc 1 (D - S.card) ⊆ (Finset.range (D - S.card + 1)).erase 0 := by
                intro j hj
                have ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
                exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
              have h0 : (0 : ℕ) ∈ Finset.range (D - S.card + 1) := Finset.mem_range.mpr (by omega)
              have hsum_er := Finset.add_sum_erase (Finset.range (D - S.card + 1))
                (fun j => (1 / 3 : ℝ) ^ j) h0
              have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (1 / 3 : ℝ) ^ j)
                hsub fun _ _ _ => by positivity
              simp only [pow_zero] at hsum_er
              linarith
            have hval := geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1) (D - S.card + 1)
            have hrew : ((1 / 3 : ℝ) ^ (D - S.card + 1) - 1) / ((1 / 3 : ℝ) - 1) =
                (3 / 2 : ℝ) * (1 - (1 / 3 : ℝ) ^ (D - S.card + 1)) := by ring
            have hpow_nn : 0 ≤ (1 / 3 : ℝ) ^ (D - S.card + 1) := by positivity
            rw [hrew] at hval
            linarith
    have hv_sq : ∑ A ∈ strictSup, (v A) ^ 2 =
        ∑ j ∈ Finset.Icc 1 (D - S.card), (3 * (n : ℝ)) ^ j *
          (∑ A : SubsetIdx n D, if S ⊆ A.1 ∧ A.1.card = S.card + j then (x A) ^ 2 else 0) := by
      have hsq : ∀ A ∈ strictSup, (v A) ^ 2 = (3 * (n : ℝ)) ^ (A.1 \ S).card * (x A) ^ 2 :=
        fun A _ => by dsimp only [v]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      rw [Finset.sum_congr rfl hsq]
      have hmaps : ∀ A ∈ strictSup, (A.1 \ S).card ∈ Finset.Icc 1 (D - S.card) := by
        intro A hA
        have ⟨hSA, hne⟩ := (mem_filter.mp hA).2
        have hcard : (A.1 \ S).card = A.1.card - S.card := Finset.card_sdiff_of_subset hSA
        have hpos : 1 ≤ (A.1 \ S).card := by
          by_contra h0
          have hempty : A.1 \ S = ∅ := Finset.card_eq_zero.mp (by omega)
          exact hne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hSA)
        exact Finset.mem_Icc.mpr ⟨hpos, by have := A.2; omega⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [Finset.mul_sum]
      have hfilt : strictSup.filter (fun A => (A.1 \ S).card = j) =
          Finset.univ.filter (fun A : SubsetIdx n D => S ⊆ A.1 ∧ A.1.card = S.card + j) := by
        ext A; simp only [strictSup, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨hSA, _⟩, hcard⟩
          refine ⟨hSA, ?_⟩
          have := Finset.card_sdiff_of_subset hSA
          have := Finset.card_le_card hSA
          omega
        · rintro ⟨hSA, hcard⟩
          have hsdiff : (A.1 \ S).card = j := by
            rw [Finset.card_sdiff_of_subset hSA]; omega
          refine ⟨⟨hSA, ?_⟩, hsdiff⟩
          intro hEq; rw [hEq] at hcard; omega
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs with hA
      · have hsdiff : (A.1 \ S).card = j := by rw [Finset.card_sdiff_of_subset hA.1]; omega
        rw [hsdiff]
      · simp
    calc 2 * (∑ A ∈ strictSup, w A * v A) ^ 2
        ≤ 2 * ((∑ A ∈ strictSup, (w A) ^ 2) * (∑ A ∈ strictSup, (v A) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 2 * ((1 / 2) * (∑ A ∈ strictSup, (v A) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hw_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (by norm_num)
      _ = ∑ A ∈ strictSup, (v A) ^ 2 := by ring
      _ = _ := hv_sq
  -- Evaluate quadratic form of the target matrix:
  have hquad_rhs : star x ⬝ᵥ (MS +
      ∑ j ∈ Finset.Icc 1 (D - S.card), ((3 * (n : ℝ)) ^ j) • diagSubsetId S (S.card + j) -
      (1 / 4 : ℝ) • diagSubsetId S S.card).mulVec x =
      star x ⬝ᵥ MS.mulVec x +
        (∑ j ∈ Finset.Icc 1 (D - S.card), (3 * (n : ℝ)) ^ j *
          (∑ A : SubsetIdx n D, if S ⊆ A.1 ∧ A.1.card = S.card + j then (x A) ^ 2 else 0)) -
        (1 / 4 : ℝ) * (x ⟨S, hS⟩) ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_diagSubsetId]
    have hdiagS : (∑ A : SubsetIdx n D, if S ⊆ A.1 ∧ A.1.card = S.card then (x A) ^ 2 else 0) =
        (x ⟨S, hS⟩) ^ 2 := by
      rw [Finset.sum_eq_single ⟨S, hS⟩]
      · simp
      · intro A _ hA
        have hnot : ¬ (S ⊆ A.1 ∧ A.1.card = S.card) := fun ⟨hsub, hcard⟩ =>
          hA (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.le).symm)
        simp [hnot]
      · intro h; exact absurd (mem_univ _) h
    rw [hdiagS]
    congr 2
    have hsum_mv : ∀ (s : Finset ℕ) (f : ℕ → Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ),
        star x ⬝ᵥ (∑ j ∈ s, f j).mulVec x = ∑ j ∈ s, star x ⬝ᵥ (f j).mulVec x := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih, Finset.sum_insert ha]
    rw [hsum_mv]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_diagSubsetId]
  rw [hquad_rhs]
  linarith


/-- Decomposition `M' = ∑_{S : SubsetIdx n D} (1 - α^2)^{|S|} M_S`. -/
theorem randomizedMomentMatrix_eq_sum_rescaledSubmatrix {n D : ℕ} (ε : ℝ)
    (M : Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ) :
    randomizedMomentMatrix ε M =
      ∑ S : SubsetIdx n D,
        ((1 - (1 - ε) ^ 2) ^ S.1.card) • rescaledSubmatrix (1 - ε) S.1 M := by
  set α : ℝ := 1 - ε
  ext A B
  simp only [randomizedMomentMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, rescaledSubmatrix]
  have hfilt : ∑ S : SubsetIdx n D,
        (1 - α ^ 2) ^ S.1.card *
          (if S.1 ⊆ A.1 ∧ S.1 ⊆ B.1 then α ^ ((A.1 \ S.1).card + (B.1 \ S.1).card) * M A B else 0) =
      ∑ T ∈ (A.1 ∩ B.1).powerset,
        (1 - α ^ 2) ^ T.card * (α ^ ((A.1 \ T).card + (B.1 \ T).card) * M A B) := by
    have h1 : ∀ S : SubsetIdx n D,
        (1 - α ^ 2) ^ S.1.card *
          (if S.1 ⊆ A.1 ∧ S.1 ⊆ B.1 then α ^ ((A.1 \ S.1).card + (B.1 \ S.1).card) * M A B else 0) =
        if S.1 ⊆ A.1 ∩ B.1 then
          (1 - α ^ 2) ^ S.1.card * (α ^ ((A.1 \ S.1).card + (B.1 \ S.1).card) * M A B) else 0 :=
      fun S => by simp only [Finset.subset_inter_iff]; split_ifs <;> ring
    simp_rw [h1, ← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => S.1) ?_ ?_ ?_ ?_
    · intro S hS; exact Finset.mem_powerset.mpr (mem_filter.mp hS).2
    · intro S₁ _ S₂ _ h; exact Subtype.ext h
    · intro T hT
      have hsub : T ⊆ A.1 ∩ B.1 := Finset.mem_powerset.mp hT
      have hle : T.card ≤ D := (Finset.card_le_card (hsub.trans Finset.inter_subset_left)).trans A.2
      exact ⟨⟨T, hle⟩, mem_filter.mpr ⟨mem_univ _, hsub⟩, rfl⟩
    · intro _ _; rfl
  rw [hfilt]
  have hcard_id : ∀ T ∈ (A.1 ∩ B.1).powerset,
      (A.1 \ T).card + (B.1 \ T).card =
        (A.1 ∆ B.1).card + 2 * ((A.1 ∩ B.1).card - T.card) := by
    intro T hT
    have hsub : T ⊆ A.1 ∩ B.1 := Finset.mem_powerset.mp hT
    have hTA : T ⊆ A.1 := hsub.trans Finset.inter_subset_left
    have hTB : T ⊆ B.1 := hsub.trans Finset.inter_subset_right
    have hsymm : (A.1 ∆ B.1).card = (A.1 \ B.1).card + (B.1 \ A.1).card := by
      rw [symmDiff_def, Finset.card_union_of_disjoint]
      exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hA_split : (A.1 \ B.1).card + (A.1 ∩ B.1).card = A.1.card :=
      Finset.card_sdiff_add_card_inter A.1 B.1
    have hB_split : (B.1 \ A.1).card + (A.1 ∩ B.1).card = B.1.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter B.1 A.1
    have hTA_c := Finset.card_sdiff_of_subset hTA
    have hTB_c := Finset.card_sdiff_of_subset hTB
    have hTc := Finset.card_le_card hsub
    omega
  have hrew : ∑ T ∈ (A.1 ∩ B.1).powerset,
        (1 - α ^ 2) ^ T.card * (α ^ ((A.1 \ T).card + (B.1 \ T).card) * M A B) =
      α ^ (A.1 ∆ B.1).card * M A B *
        ∑ T ∈ (A.1 ∩ B.1).powerset,
          (1 - α ^ 2) ^ T.card * (α ^ 2) ^ ((A.1 ∩ B.1).card - T.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [hcard_id T hT, pow_add, pow_mul]; ring
  rw [hrew]
  -- Binomial expansion on powerset: `∑_{T ⊆ I} x^{|T|} y^{|I| - |T|} = (x + y)^{|I|}`!
  have hbinom : ∀ (I : Finset (Fin n)) (x y : ℝ),
      ∑ T ∈ I.powerset, x ^ T.card * y ^ (I.card - T.card) = (x + y) ^ I.card := by
    intro I x y
    induction I using Finset.induction_on with
    | empty => simp
    | insert a I ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ h => by
          have ha1 : a ∉ T₁ := fun hmem => ha (Finset.mem_powerset.mp hT₁ hmem)
          have ha2 : a ∉ T₂ := fun hmem => ha (Finset.mem_powerset.mp hT₂ hmem)
          have h' := congrArg (fun s => s.erase a) h
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h')]
        have hcard_ins : (insert a I).card = I.card + 1 := Finset.card_insert_of_notMem ha
        have h1 : ∑ T ∈ I.powerset, x ^ T.card * y ^ ((insert a I).card - T.card) =
            y * ∑ T ∈ I.powerset, x ^ T.card * y ^ (I.card - T.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hle : T.card ≤ I.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
          have heq : (insert a I).card - T.card = (I.card - T.card) + 1 := by omega
          rw [heq, pow_succ']; ring
        have h2 : ∑ T ∈ I.powerset,
              x ^ (insert a T).card * y ^ ((insert a I).card - (insert a T).card) =
            x * ∑ T ∈ I.powerset, x ^ T.card * y ^ (I.card - T.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun hmem => ha (Finset.mem_powerset.mp hT hmem)
          rw [Finset.card_insert_of_notMem haT, hcard_ins, Nat.add_sub_add_right, pow_succ']; ring
        rw [h1, h2, ih, hcard_ins, pow_succ']; ring
      · exact Finset.disjoint_left.mpr fun T hT1 hT2 => by
          rcases mem_image.mp hT2 with ⟨T', _, rfl⟩
          exact ha (Finset.mem_powerset.mp hT1 (mem_insert_self a T'))
  rw [hbinom (A.1 ∩ B.1) (1 - α ^ 2) (α ^ 2)]
  simp [α]

/-- Coordinate randomization spectral slack: if `M ⪰ 0` on `SubsetIdx n D` has diagonal entries
`≥ 1/2` and all entries in `[-2, 2]`, then for any `ε ∈ (0, 1]` and `n, D ≥ 1`,
`randomizedMomentMatrix ε M ⪰ (ε^D / 8) ∑_{k=0}^D (32 D n)^{-(D - k)} Id_k`. -/
theorem randomizedMomentMatrix_posSemidef_slack {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    {M : Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ} (hM : M.PosSemidef)
    (hdiag : ∀ A : SubsetIdx n D, (1 / 2 : ℝ) ≤ M A A)
    (hbound : ∀ A B : SubsetIdx n D, |M A B| ≤ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (randomizedMomentMatrix ε M -
      (ε ^ D / 8 : ℝ) •
        ∑ k ∈ Finset.range (D + 1),
          (((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹) • diagSizeId (n := n) (D :=
            D) k).PosSemidef := by
  set α : ℝ := 1 - ε
  have hα0 : 0 ≤ α := by dsimp only [α]; linarith
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have h32_ge1 : (1 : ℝ) ≤ 32 * (D : ℝ) * (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hM'_herm : (randomizedMomentMatrix ε M).IsHermitian := by
    rw [randomizedMomentMatrix_eq_sum_rescaledSubmatrix]
    have hsum : ∀ (s : Finset (SubsetIdx n D))
        (f : SubsetIdx n D → Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ),
        (∀ S ∈ s, (f S).IsHermitian) → (∑ S ∈ s, f S).IsHermitian := by
      classical
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hf a (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))
    exact hsum _ _ fun S _ => isHermitian_smul _ (rescaledSubmatrix_isHermitian hM.1)
  have hdiag_herm : ((ε ^ D / 8 : ℝ) •
      ∑ k ∈ Finset.range (D + 1),
        (((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹) • diagSizeId (n := n) (D := D) k).IsHermitian := by
    refine isHermitian_smul _ ?_
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ),
        (∀ k ∈ s, (f k).IsHermitian) → (∑ k ∈ s, f k).IsHermitian := by
      classical
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hf a (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))
    exact hsum _ _ fun k _ => isHermitian_smul _ (diagSubsetId_isHermitian ∅ k)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM'_herm.sub hdiag_herm, fun x => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, randomizedMomentMatrix_eq_sum_rescaledSubmatrix]
  have hsum_mv : ∀ {ι : Type} (s : Finset ι)
      (f : ι → Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ),
      star x ⬝ᵥ (∑ i ∈ s, f i).mulVec x = ∑ i ∈ s, star x ⬝ᵥ (f i).mulVec x := by
    classical
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih, Finset.sum_insert ha]
  rw [hsum_mv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hsum_mv]
  -- Weight `w(S) = ε^D * (32 D n)^{-(D - |S|)} ≤ (1 - α^2)^{|S|}`!
  let w : SubsetIdx n D → ℝ := fun S => ε ^ D * ((32 * (D : ℝ) * (n : ℝ)) ^ (D - S.1.card))⁻¹
  have hw_le : ∀ S : SubsetIdx n D, w S ≤ (1 - α ^ 2) ^ S.1.card := fun S => by
    have h1 : ε ≤ 1 - α ^ 2 := by dsimp only [α]; nlinarith
    have h2 : ε ^ D ≤ ε ^ S.1.card := pow_le_pow_of_le_one hε0.le hε1 S.2
    have h3 : ((32 * (D : ℝ) * (n : ℝ)) ^ (D - S.1.card))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ h32_ge1)
    calc w S ≤ ε ^ D * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ε ^ D := mul_one _
      _ ≤ ε ^ S.1.card := h2
      _ ≤ (1 - α ^ 2) ^ S.1.card := pow_le_pow_left₀ hε0.le h1 S.1.card
  -- Step 1: lower bound each `(1 - α^2)^{|S|} xᵀ M_S x ≥ w(S) xᵀ M_S x`:
  have hstep1 : ∑ S : SubsetIdx n D, w S * (star x ⬝ᵥ (rescaledSubmatrix α S.1 M).mulVec x) ≤
      ∑ S : SubsetIdx n D,
        star x ⬝ᵥ (((1 - α ^ 2) ^ S.1.card) • rescaledSubmatrix α S.1 M).mulVec x := by
    refine Finset.sum_le_sum fun S _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hw_le S)
      ((rescaledSubmatrix_posSemidef hM).dotProduct_mulVec_nonneg x)
  -- Step 2: apply `rescaledSubmatrix_lower_bound` to each `M_S`:
  have hstep2 : ∑ S : SubsetIdx n D, w S *
        ((1 / 4 : ℝ) * (x S) ^ 2 -
          ∑ j ∈ Finset.Icc 1 (D - S.1.card), (3 * (n : ℝ)) ^ j *
            ∑ A : SubsetIdx n D,
              if S.1 ⊆ A.1 ∧ A.1.card = S.1.card + j then (x A) ^ 2 else 0) ≤
      ∑ S : SubsetIdx n D, w S * (star x ⬝ᵥ (rescaledSubmatrix α S.1 M).mulVec x) := by
    refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hres :=
      (rescaledSubmatrix_lower_bound hn hα0 hα1 hM hdiag hbound S.2).dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_diagSubsetId,
        hsum_mv] at hres
    have hdiagS : (∑ A : SubsetIdx n D,
        if S.1 ⊆ A.1 ∧ A.1.card = S.1.card then (x A) ^ 2 else 0) = (x S) ^ 2 := by
      rw [Finset.sum_eq_single S]
      · simp
      · intro A _ hA
        rw [ite_eq_right_iff]
        intro ⟨hsub, hcard⟩
        exact absurd (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.le).symm) hA
      · intro h; exact absurd (mem_univ _) h
    have hsumj : ∑ j ∈ Finset.Icc 1 (D - S.1.card),
          star x ⬝ᵥ (((3 * (n : ℝ)) ^ j) • diagSubsetId S.1 (S.1.card + j)).mulVec x =
        ∑ j ∈ Finset.Icc 1 (D - S.1.card), (3 * (n : ℝ)) ^ j *
          ∑ A : SubsetIdx n D, if S.1 ⊆ A.1 ∧ A.1.card = S.1.card + j then (x A) ^ 2 else 0 :=
      Finset.sum_congr rfl fun j _ => by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_diagSubsetId]
    rw [hdiagS, hsumj] at hres
    linarith
  -- Step 3: swap sums and bound the negative coefficient of `(x A)^2` by `(3 / 29) w(A) < (1/8)
  -- w(A)`:
  have hneg_swap : ∑ S : SubsetIdx n D, w S *
        (∑ j ∈ Finset.Icc 1 (D - S.1.card), (3 * (n : ℝ)) ^ j *
          ∑ A : SubsetIdx n D,
            if S.1 ⊆ A.1 ∧ A.1.card = S.1.card + j then (x A) ^ 2 else 0) =
      ∑ A : SubsetIdx n D, (x A) ^ 2 *
        (∑ S ∈ Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1),
          w S * (3 * (n : ℝ)) ^ (A.1.card - S.1.card)) := by
    have hinner : ∀ S : SubsetIdx n D,
        w S * (∑ j ∈ Finset.Icc 1 (D - S.1.card), (3 * (n : ℝ)) ^ j *
            ∑ A : SubsetIdx n D,
              if S.1 ⊆ A.1 ∧ A.1.card = S.1.card + j then (x A) ^ 2 else 0) =
        ∑ A : SubsetIdx n D,
          if S.1 ⊂ A.1 then (x A) ^ 2 * (w S * (3 * (n : ℝ)) ^ (A.1.card - S.1.card)) else 0 := by
      intro S
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.Icc 1 (D - S.1.card),
              w S * ((3 * (n : ℝ)) ^ j *
                ∑ A : SubsetIdx n D,
                  if S.1 ⊆ A.1 ∧ A.1.card = S.1.card + j then (x A) ^ 2 else 0)
          = ∑ j ∈ Finset.Icc 1 (D - S.1.card), ∑ A : SubsetIdx n D,
              if S.1 ⊆ A.1 ∧ A.1.card = S.1.card + j then
                (x A) ^ 2 * (w S * (3 * (n : ℝ)) ^ j) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by split_ifs <;> ring
        _ = ∑ A : SubsetIdx n D, ∑ j ∈ Finset.Icc 1 (D - S.1.card),
              if S.1 ⊆ A.1 ∧ A.1.card = S.1.card + j then
                (x A) ^ 2 * (w S * (3 * (n : ℝ)) ^ j) else 0 := Finset.sum_comm
        _ = ∑ A : SubsetIdx n D,
              if S.1 ⊂ A.1 then (x A) ^ 2 * (w S * (3 * (n : ℝ)) ^ (A.1.card - S.1.card))
              else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases hSA : S.1 ⊂ A.1
            · simp only [hSA, ↓reduceIte]
              have hsub : S.1 ⊆ A.1 := hSA.subset
              have hlt : S.1.card < A.1.card := Finset.card_lt_card hSA
              have hmem : A.1.card - S.1.card ∈ Finset.Icc 1 (D - S.1.card) :=
                Finset.mem_Icc.mpr ⟨by omega, by have := A.2; omega⟩
              rw [Finset.sum_eq_single (A.1.card - S.1.card)]
              · have hadd : S.1.card + (A.1.card - S.1.card) = A.1.card := by omega
                simp [hsub, hadd]
              · intro j _ hj
                have : A.1.card ≠ S.1.card + j := by omega
                simp [this]
              · intro h; exact absurd hmem h
            · simp only [hSA, ↓reduceIte]
              refine Finset.sum_eq_zero fun j hj => ?_
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              rw [ite_eq_right_iff]
              intro ⟨hsub, hcard⟩
              exact absurd (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,
                fun heq => by rw [heq] at hcard; omega⟩) hSA
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
  -- Bound the inner sum over `S ⊂ A` by `(1/8) w(A)`:
  have hcoeff_le : ∀ A : SubsetIdx n D,
      (∑ S ∈ Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1),
        w S * (3 * (n : ℝ)) ^ (A.1.card - S.1.card)) ≤ (1 / 8 : ℝ) * w A := by
    intro A
    have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hterm : ∀ S ∈ Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1),
        w S * (3 * (n : ℝ)) ^ (A.1.card - S.1.card) =
          w A * (3 / (32 * (D : ℝ))) ^ (A.1.card - S.1.card) := by
      intro S hS
      have hlt : S.1.card < A.1.card := Finset.card_lt_card (mem_filter.mp hS).2
      have hleA : A.1.card ≤ D := A.2
      have hsplit : D - S.1.card = (D - A.1.card) + (A.1.card - S.1.card) := by omega
      dsimp only [w]
      rw [hsplit, pow_add, mul_inv, div_pow]
      have h32 : (32 * (D : ℝ) * (n : ℝ)) ^ (A.1.card - S.1.card) =
          (32 * (D : ℝ)) ^ (A.1.card - S.1.card) * (n : ℝ) ^ (A.1.card - S.1.card) := mul_pow _ _ _
      rw [h32, mul_inv, mul_pow]
      have hn_pow : (n : ℝ) ^ (A.1.card - S.1.card) ≠ 0 := by positivity
      have hD_pow : (32 * (D : ℝ)) ^ (A.1.card - S.1.card) ≠ 0 := by positivity
      field_simp [hn_pow, hD_pow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_comm (w A)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    -- Group `S ⊂ A` by `k = A.card - S.card ∈ Icc 1 A.card`:
    have hmaps : ∀ S ∈ Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1),
        A.1.card - S.1.card ∈ Finset.Icc 1 A.1.card := by
      intro S hS
      have hlt : S.1.card < A.1.card := Finset.card_lt_card (mem_filter.mp hS).2
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ k ∈ Finset.Icc 1 A.1.card,
            ∑ S ∈ (Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1)).filter
                (fun S => A.1.card - S.1.card = k),
              (3 / (32 * (D : ℝ))) ^ (A.1.card - S.1.card)
        = ∑ k ∈ Finset.Icc 1 A.1.card,
            (((Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1)).filter
                (fun S => A.1.card - S.1.card = k)).card : ℝ) *
              (3 / (32 * (D : ℝ))) ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hc : ∀ S ∈ (Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1)).filter
              (fun S => A.1.card - S.1.card = k),
              (3 / (32 * (D : ℝ))) ^ (A.1.card - S.1.card) = (3 / (32 * (D : ℝ))) ^ k :=
            fun S hS => by rw [(mem_filter.mp hS).2]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 A.1.card, (D : ℝ) ^ k * (3 / (32 * (D : ℝ))) ^ k := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_le : ((Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1)).filter
              (fun S => A.1.card - S.1.card = k)).card ≤ D ^ k := by
            let f : SubsetIdx n D → Finset (Fin n) := fun S => A.1 \ S.1
            have hinj : Set.InjOn f
                ((Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1)).filter
                  (fun S => A.1.card - S.1.card = k) : Set _) := by
              intro S₁ h1 S₂ h2 heq
              have hsub1 : S₁.1 ⊆ A.1 := (mem_filter.mp (mem_filter.mp h1).1).2.subset
              have hsub2 : S₂.1 ⊆ A.1 := (mem_filter.mp (mem_filter.mp h2).1).2.subset
              dsimp only [f] at heq
              apply Subtype.ext
              rw [← Finset.sdiff_sdiff_eq_self hsub1, ← Finset.sdiff_sdiff_eq_self hsub2, heq]
            have himg : ((Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1)).filter
                (fun S => A.1.card - S.1.card = k)).image f ⊆ A.1.powersetCard k := by
              intro T hT
              rcases mem_image.mp hT with ⟨S, hS, rfl⟩
              have hsub : S.1 ⊆ A.1 := (mem_filter.mp (mem_filter.mp hS).1).2.subset
              refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
              rw [Finset.card_sdiff_of_subset hsub, (mem_filter.mp hS).2]
            calc ((Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1)).filter
                    (fun S => A.1.card - S.1.card = k)).card
                = (((Finset.univ.filter (fun S : SubsetIdx n D => S.1 ⊂ A.1)).filter
                    (fun S => A.1.card - S.1.card = k)).image f).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (A.1.powersetCard k).card := Finset.card_le_card himg
              _ = A.1.card.choose k := Finset.card_powersetCard k A.1
              _ ≤ A.1.card ^ k := Nat.choose_le_pow A.1.card k
              _ ≤ D ^ k := Nat.pow_le_pow_left A.2 k
          exact_mod_cast hcard_le
      _ = ∑ k ∈ Finset.Icc 1 A.1.card, (3 / 32 : ℝ) ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← mul_pow]; congr 1; field_simp [hD_pos.ne']
      _ ≤ 1 / 8 := by
          have hsub : Finset.Icc 1 A.1.card ⊆ (Finset.range (A.1.card + 1)).erase 0 := by
            intro k hk
            have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          have h0 : (0 : ℕ) ∈ Finset.range (A.1.card + 1) := Finset.mem_range.mpr (by omega)
          have hsum_er := Finset.add_sum_erase (Finset.range (A.1.card + 1))
            (fun k => (3 / 32 : ℝ) ^ k) h0
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => (3 / 32 : ℝ) ^ k)
            hsub fun _ _ _ => by positivity
          have hval := geom_sum_eq (by norm_num : (3 / 32 : ℝ) ≠ 1) (A.1.card + 1)
          have hrew : ((3 / 32 : ℝ) ^ (A.1.card + 1) - 1) / ((3 / 32 : ℝ) - 1) =
              (32 / 29 : ℝ) * (1 - (3 / 32 : ℝ) ^ (A.1.card + 1)) := by ring
          have hpow_nn : 0 ≤ (3 / 32 : ℝ) ^ (A.1.card + 1) := by positivity
          rw [hrew] at hval
          simp only [pow_zero] at hsum_er
          linarith
  -- Step 4: Match RHS quadratic form:
  have hrhs_eq : (ε ^ D / 8 : ℝ) * ∑ k ∈ Finset.range (D + 1),
        star x ⬝ᵥ ((((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹) • diagSizeId (n := n) (D :=
          D) k).mulVec x =
      ∑ A : SubsetIdx n D, (1 / 8 : ℝ) * w A * (x A) ^ 2 := by
    have h1 : ∀ k ∈ Finset.range (D + 1),
        star x ⬝ᵥ ((((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹) • diagSizeId (n := n) (D :=
          D) k).mulVec x =
          (((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹) *
            ∑ A : SubsetIdx n D, if A.1.card = k then (x A) ^ 2 else 0 := fun k _ => by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, diagSizeId, quadForm_diagSubsetId]
      simp
    rw [Finset.sum_congr rfl h1, Finset.mul_sum]
    have h2 : ∑ k ∈ Finset.range (D + 1),
          (ε ^ D / 8 : ℝ) * ((((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹) *
            ∑ A : SubsetIdx n D, if A.1.card = k then (x A) ^ 2 else 0) =
        ∑ k ∈ Finset.range (D + 1), ∑ A : SubsetIdx n D,
          if A.1.card = k then (1 / 8 : ℝ) * w A * (x A) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      split_ifs with hk
      · dsimp only [w]; rw [hk]; ring
      · simp
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single A.1.card]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le A.2)) h
  rw [hrhs_eq]
  have hcomb : ∑ A : SubsetIdx n D, (1 / 8 : ℝ) * w A * (x A) ^ 2 ≤
      ∑ S : SubsetIdx n D, w S *
        ((1 / 4 : ℝ) * (x S) ^ 2 -
          ∑ j ∈ Finset.Icc 1 (D - S.1.card), (3 * (n : ℝ)) ^ j *
            ∑ A : SubsetIdx n D,
              if S.1 ⊆ A.1 ∧ A.1.card = S.1.card + j then (x A) ^ 2 else 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hneg_swap]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun A _ => ?_
    have hc := hcoeff_le A
    nlinarith [sq_nonneg (x A)]
  linarith

/-- Perturbation stability of randomized moment matrices: under the setup of
`randomizedMomentMatrix_posSemidef_slack`, any symmetric perturbation `M''` with
`|M'' A B - (randomizedMomentMatrix ε M) A B| ≤ (1 / 16) * (ε / (32 D n))^D` for all `A, B`
remains positive semidefinite. -/
theorem perturbed_randomizedMomentMatrix_posSemidef {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    {M M'' : Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ} (hM : M.PosSemidef)
    (hdiag : ∀ A : SubsetIdx n D, (1 / 2 : ℝ) ≤ M A A)
    (hbound : ∀ A B : SubsetIdx n D, |M A B| ≤ 2)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM''_herm : M''.IsHermitian)
    (hpert : ∀ A B : SubsetIdx n D,
      |M'' A B - randomizedMomentMatrix ε M A B| ≤
        (1 / 16 : ℝ) * (ε / (32 * (D : ℝ) * (n : ℝ))) ^ D) :
    M''.PosSemidef := by
  have hslack := randomizedMomentMatrix_posSemidef_slack hn hD hM hdiag hbound hε0 hε1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM''_herm, fun x => ?_⟩
  have h1 := hslack.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h1
  have hsum_mv : ∀ (s : Finset ℕ) (f : ℕ → Matrix (SubsetIdx n D) (SubsetIdx n D) ℝ),
      star x ⬝ᵥ (∑ k ∈ s, f k).mulVec x = ∑ k ∈ s, star x ⬝ᵥ (f k).mulVec x := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih, Finset.sum_insert ha]
  rw [hsum_mv] at h1
  -- Evaluate the diagonal slack quadratic form:
  have hdiag_val : ∑ k ∈ Finset.range (D + 1),
        star x ⬝ᵥ ((((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹) •
          diagSizeId (n := n) (D := D) k).mulVec x =
      ∑ A : SubsetIdx n D, ((32 * (D : ℝ) * (n : ℝ)) ^ (D - A.1.card))⁻¹ * (x A) ^ 2 := by
    have h2 : ∀ k ∈ Finset.range (D + 1),
        star x ⬝ᵥ ((((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹) •
          diagSizeId (n := n) (D := D) k).mulVec x =
        ∑ A : SubsetIdx n D,
          if A.1.card = k then ((32 * (D : ℝ) * (n : ℝ)) ^ (D -
            A.1.card))⁻¹ * (x A) ^ 2 else 0 := by
      intro k _
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, diagSizeId, quadForm_diagSubsetId,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp only [Finset.empty_subset, true_and]
      split_ifs with hk
      · rw [hk]
      · simp
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_eq_single A.1.card]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le A.2)) h
  rw [hdiag_val] at h1
  -- Bound `|xᵀ (M'' - M') x| ≤ (ε^D / 8) * ∑_A (32 D n)^{-(D - |A|)} (x A)^2` via Cauchy-Schwarz!
  have hdiff_le : |star x ⬝ᵥ M''.mulVec x - star x ⬝ᵥ (randomizedMomentMatrix ε M).mulVec x| ≤
      (ε ^ D / 8 : ℝ) *
        ∑ A : SubsetIdx n D, ((32 * (D : ℝ) * (n : ℝ)) ^ (D - A.1.card))⁻¹ * (x A) ^ 2 := by
    have hdiff_eq : star x ⬝ᵥ M''.mulVec x - star x ⬝ᵥ (randomizedMomentMatrix ε M).mulVec x =
        ∑ A : SubsetIdx n D, ∑ B : SubsetIdx n D,
          x A * (M'' A B - randomizedMomentMatrix ε M A B) * x B := by
      rw [quadForm_eq, quadForm_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B _ => by ring
    rw [hdiff_eq]
    have hstep1 : |∑ A : SubsetIdx n D, ∑ B : SubsetIdx n D,
          x A * (M'' A B - randomizedMomentMatrix ε M A B) * x B| ≤
        (1 / 16 : ℝ) * (ε / (32 * (D : ℝ) * (n : ℝ))) ^ D *
          (∑ A : SubsetIdx n D, |x A|) ^ 2 := by
      have htri : |∑ A : SubsetIdx n D, ∑ B : SubsetIdx n D,
            x A * (M'' A B - randomizedMomentMatrix ε M A B) * x B| ≤
          ∑ A : SubsetIdx n D, ∑ B : SubsetIdx n D,
            |x A| * ((1 / 16 : ℝ) * (ε / (32 * (D : ℝ) * (n : ℝ))) ^ D) * |x B| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun B _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpert A B) (abs_nonneg _)) (abs_nonneg _)
      refine htri.trans_eq ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => by ring
    let w : SubsetIdx n D → ℝ := fun A => Real.sqrt ((32 * (D : ℝ) * (n : ℝ)) ^ (D - A.1.card))
    let v : SubsetIdx n D → ℝ := fun A =>
      Real.sqrt (((32 * (D : ℝ) * (n : ℝ)) ^ (D - A.1.card))⁻¹) * |x A|
    have hwv : ∀ A : SubsetIdx n D, |x A| = w A * v A := fun A => by
      dsimp only [w, v]
      rw [← mul_assoc, ← Real.sqrt_mul (by positivity), mul_inv_cancel₀ (by positivity),
        Real.sqrt_one, one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SubsetIdx n D)) w v
    have hw_bound : ((32 * (D : ℝ) * (n : ℝ)) ^ D)⁻¹ * ∑ A : SubsetIdx n D, (w A) ^ 2 ≤ 2 := by
      have hwsq : ∀ A : SubsetIdx n D, (w A) ^ 2 = (32 * (D : ℝ) * (n : ℝ)) ^ (D - A.1.card) :=
        fun A => Real.sq_sqrt (by positivity)
      simp_rw [hwsq]
      have hmaps : ∀ A ∈ (Finset.univ : Finset (SubsetIdx n D)),
          A.1.card ∈ Finset.range (D + 1) := fun A _ =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le A.2)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      have h32_pos : (0 : ℝ) < 32 * (D : ℝ) * (n : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
      calc ∑ k ∈ Finset.range (D + 1),
              ((32 * (D : ℝ) * (n : ℝ)) ^ D)⁻¹ *
                ∑ A ∈ Finset.univ.filter (fun A : SubsetIdx n D => A.1.card = k),
                  (32 * (D : ℝ) * (n : ℝ)) ^ (D - A.1.card)
          = ∑ k ∈ Finset.range (D + 1),
              ((Finset.univ.filter (fun A : SubsetIdx n D => A.1.card = k)).card : ℝ) *
                ((32 * (D : ℝ) * (n : ℝ)) ^ k)⁻¹ := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hc : ∀ A ∈ Finset.univ.filter (fun A : SubsetIdx n D => A.1.card = k),
                (32 * (D : ℝ) * (n : ℝ)) ^ (D - A.1.card) =
                  (32 * (D : ℝ) * (n : ℝ)) ^ (D - k) := fun A hA => by rw [(mem_filter.mp hA).2]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
            have hDsplit : D = (D - k) + k := by omega
            have hpow : (32 * (D : ℝ) * (n : ℝ)) ^ D =
                (32 * (D : ℝ) * (n : ℝ)) ^ (D - k) * (32 * (D : ℝ) * (n : ℝ)) ^ k := by
              rw [← pow_add, ← hDsplit]
            rw [hpow, mul_inv]
            have hne : (32 * (D : ℝ) * (n : ℝ)) ^ (D - k) ≠ 0 := by positivity
            calc (((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹ *
                    ((32 * (D : ℝ) * (n : ℝ)) ^ k)⁻¹) *
                  (((Finset.univ.filter (fun A : SubsetIdx n D => A.1.card = k)).card : ℝ) *
                    (32 * (D : ℝ) * (n : ℝ)) ^ (D - k))
                = (((32 * (D : ℝ) * (n : ℝ)) ^ (D - k))⁻¹ *
                    (32 * (D : ℝ) * (n : ℝ)) ^ (D - k)) *
                  (((Finset.univ.filter (fun A : SubsetIdx n D => A.1.card = k)).card : ℝ) *
                    ((32 * (D : ℝ) * (n : ℝ)) ^ k)⁻¹) := by ring
              _ = ((Finset.univ.filter (fun A : SubsetIdx n D => A.1.card = k)).card : ℝ) *
                    ((32 * (D : ℝ) * (n : ℝ)) ^ k)⁻¹ := by
                  rw [inv_mul_cancel₀ hne, one_mul]
        _ ≤ ∑ k ∈ Finset.range (D + 1), (n : ℝ) ^ k * ((32 * (D : ℝ) * (n : ℝ)) ^ k)⁻¹ := by
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : (Finset.univ.filter (fun A : SubsetIdx n D => A.1.card = k)).card ≤
                n ^ k := by
              have h1 := card_sdiff_eq_le_pow (n := n) (D := D) ∅ k
              convert h1 using 2
              ext A; simp
            exact_mod_cast hle
        _ = ∑ k ∈ Finset.range (D + 1), (1 / (32 * (D : ℝ))) ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_pow, mul_inv, one_div, inv_pow]
            field_simp [hn_pos.ne', hD_pos.ne']
        _ ≤ ∑ k ∈ Finset.range (D + 1), (1 / 32 : ℝ) ^ k := by
            refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by positivity) ?_ k
            have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
            exact one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 32 : ℝ) ≠ 1)]
            have hrew : ((1 / 32 : ℝ) ^ (D + 1) - 1) / ((1 / 32 : ℝ) - 1) =
                (32 / 31 : ℝ) * (1 - (1 / 32 : ℝ) ^ (D + 1)) := by ring
            have hnn : 0 ≤ (1 / 32 : ℝ) ^ (D + 1) := by positivity
            rw [hrew]; linarith
    have hv_eq : ∑ A : SubsetIdx n D, (v A) ^ 2 =
        ∑ A : SubsetIdx n D, ((32 * (D : ℝ) * (n : ℝ)) ^ (D - A.1.card))⁻¹ * (x A) ^ 2 :=
      Finset.sum_congr rfl fun A _ => by
        dsimp only [v]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    calc |∑ A : SubsetIdx n D, ∑ B : SubsetIdx n D,
            x A * (M'' A B - randomizedMomentMatrix ε M A B) * x B|
        ≤ (1 / 16 : ℝ) * (ε / (32 * (D : ℝ) * (n : ℝ))) ^ D *
            (∑ A : SubsetIdx n D, w A * v A) ^ 2 := by
          simpa only [← hwv] using hstep1
      _ ≤ (1 / 16 : ℝ) * (ε / (32 * (D : ℝ) * (n : ℝ))) ^ D *
            ((∑ A : SubsetIdx n D, (w A) ^ 2) * (∑ A : SubsetIdx n D, (v A) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (1 / 16 : ℝ) * ε ^ D *
            (((32 * (D : ℝ) * (n : ℝ)) ^ D)⁻¹ * ∑ A : SubsetIdx n D, (w A) ^ 2) *
            (∑ A : SubsetIdx n D, (v A) ^ 2) := by
          rw [div_pow, div_eq_mul_inv]; ring
      _ ≤ (1 / 16 : ℝ) * ε ^ D * 2 * (∑ A : SubsetIdx n D, (v A) ^ 2) := by
          have hnn : 0 ≤ ∑ A : SubsetIdx n D, (v A) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          gcongr
      _ = (ε ^ D / 8 : ℝ) *
            ∑ A : SubsetIdx n D, ((32 * (D : ℝ) * (n : ℝ)) ^ (D - A.1.card))⁻¹ * (x A) ^ 2 := by
          rw [hv_eq]; ring
  have hlow := (abs_le.mp hdiff_le).1
  linarith


end CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares
