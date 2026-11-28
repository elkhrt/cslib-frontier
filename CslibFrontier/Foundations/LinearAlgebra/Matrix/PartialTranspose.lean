module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring

/-!
# Partial Transposition, Tensor-Product Kronecker Actions, and Partial Transpose Rank

This module develops the linear-algebraic theory of partial transposition on `n^d × n^d` matrices
indexed by `Fin d → Fin n`, together with `d`-fold Kronecker products (`piKronecker`) and partial
transpose rank (`ptRank`), the minimum number of matrices with a rank-1 partial transpose summing
to a given matrix.

## Main definitions

* `CslibFrontier.Matrix.piKronecker`: the `d`-fold Kronecker product of a family of `n × n`
  matrices.
* `CslibFrontier.Matrix.partialTranspose`: partial transposition swapping row and column indices
  on a subset `κ ⊆ Fin d` of tensor coordinates.
* `CslibFrontier.Matrix.IsFullySymmetric`: invariance of an `n^d × n^d` matrix under all partial
  transpositions.
* `CslibFrontier.Matrix.IsPTBasic`: matrices admitting a rank-1 partial transpose.
* `CslibFrontier.Matrix.ptRank`: minimum number of `IsPTBasic` summands representing a matrix.

## Main results

* `CslibFrontier.Matrix.partialTranspose_partialTranspose`: composition of partial transposes
  corresponds to symmetric difference of coordinate sets.
* `CslibFrontier.Matrix.ptRank_eq_sInf_sum_rank_half`: characterization of `ptRank` as a minimum
  sum of partial-transpose ranks over subsets avoiding the last coordinate.
* `CslibFrontier.Matrix.rank_partialTranspose_le` and `exists_rank_partialTranspose_eq`: tight
  rank blow-up bound `rank(M^{⊤_κ}) ≤ n^{2 min(|κ|, d - |κ|)} * rank(M)`.
* `CslibFrontier.Matrix.partialTranspose_piKronecker_mul`, `ptRank_piKronecker_mul`, and
  `ptRank_gl_invariant`: transformation law under `d`-fold Kronecker products and two-sided
  `GL(n)^d`-invariance of `ptRank`.
* `CslibFrontier.Matrix.ptRank_reblock_le`: monotonicity of `ptRank` under coordinate reblocking
  from `[n^p]^q` to `[n]^{pq}`.
-/

public section

open scoped BigOperators Matrix

namespace CslibFrontier.Matrix

/-- The `d`-fold Kronecker product of a family of `n × n` matrices, indexed by `Fin d → Fin n`. -/
def piKronecker {K : Type*} [CommMonoid K] {d n : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin d → Fin n) (Fin d → Fin n) K :=
  Matrix.of fun i j => ∏ k : Fin d, B k (i k) (j k)

@[simp]
theorem piKronecker_apply {K : Type*} [CommMonoid K] {d n : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) K) (i j : Fin d → Fin n) :
    piKronecker B i j = ∏ k : Fin d, B k (i k) (j k) := by
  rw [piKronecker, Matrix.of_apply]

/-- The `d`-fold Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem piKronecker_one {K : Type*} [CommSemiring K] {d n : ℕ} :
    piKronecker (fun _ : Fin d => (1 : Matrix (Fin n) (Fin n) K)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h
    rw [piKronecker_apply, Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)

/-- The `d`-fold Kronecker product distributes over matrix multiplication. -/
theorem piKronecker_mul {K : Type*} [CommSemiring K] {d n : ℕ}
    (A B : Fin d → Matrix (Fin n) (Fin n) K) :
    piKronecker (fun k => A k * B k) = piKronecker A * piKronecker B := by
  ext i j
  simp only [piKronecker_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun m _ => Finset.prod_mul_distrib

/-- Transposition distributes over `piKronecker`. -/
@[simp]
theorem piKronecker_transpose {K : Type*} [CommMonoid K] {d n : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) K) :
    (piKronecker B)ᵀ = piKronecker (fun k => (B k)ᵀ) := by
  ext i j; simp

/-- A `d`-fold Kronecker product of invertible matrices is invertible. -/
theorem isUnit_piKronecker {K : Type*} [CommRing K] {d n : ℕ}
    {B : Fin d → Matrix (Fin n) (Fin n) K} (hB : ∀ k, IsUnit (B k)) :
    IsUnit (piKronecker B) := by
  choose U hU using hB
  refine isUnit_iff_exists.mpr ⟨piKronecker (fun k => ((U k)⁻¹).val), ?_, ?_⟩
  · rw [← piKronecker_mul]
    have hmul : (fun k => B k * ((U k)⁻¹).val) =
        fun _ => (1 : Matrix (Fin n) (Fin n) K) := by
      funext k; rw [← hU k]; exact Units.mul_inv (U k)
    rw [hmul, piKronecker_one]
  · rw [← piKronecker_mul]
    have hmul : (fun k => ((U k)⁻¹).val * B k) =
        fun _ => (1 : Matrix (Fin n) (Fin n) K) := by
      funext k; rw [← hU k]; exact Units.inv_mul (U k)
    rw [hmul, piKronecker_one]

/-- Partial transposition of an `n^d × n^d` matrix along coordinate subset `κ ⊆ Fin d`. -/
def partialTranspose {K : Type*} {d n : ℕ} (κ : Finset (Fin d))
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    Matrix (Fin d → Fin n) (Fin d → Fin n) K :=
  Matrix.of fun i j =>
    M (fun k => if k ∈ κ then j k else i k) (fun k => if k ∈ κ then i k else j k)

@[simp]
theorem partialTranspose_apply {K : Type*} {d n : ℕ} (κ : Finset (Fin d))
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) (i j : Fin d → Fin n) :
    partialTranspose κ M i j =
      M (fun k => if k ∈ κ then j k else i k) (fun k => if k ∈ κ then i k else j k) := by
  rw [partialTranspose, Matrix.of_apply]

@[simp]
theorem partialTranspose_empty {K : Type*} {d n : ℕ}
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    partialTranspose ∅ M = M := by
  ext i j; simp

@[simp]
theorem partialTranspose_univ {K : Type*} {d n : ℕ}
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    partialTranspose Finset.univ M = Mᵀ := by
  ext i j; simp

/-- Composition of partial transposes corresponds to symmetric difference of index sets. -/
theorem partialTranspose_partialTranspose {K : Type*} {d n : ℕ} (κ₁ κ₂ : Finset (Fin d))
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    partialTranspose κ₁ (partialTranspose κ₂ M) = partialTranspose (symmDiff κ₁ κ₂) M := by
  ext i j
  simp only [partialTranspose_apply, Finset.mem_symmDiff]
  congr 1 <;> funext k <;> by_cases h₁ : k ∈ κ₁ <;> by_cases h₂ : k ∈ κ₂ <;> simp [h₁, h₂]

@[simp]
theorem partialTranspose_involutive {K : Type*} {d n : ℕ} (κ : Finset (Fin d))
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    partialTranspose κ (partialTranspose κ M) = M := by
  rw [partialTranspose_partialTranspose, symmDiff_self, Finset.bot_eq_empty, partialTranspose_empty]

theorem partialTranspose_compl {K : Type*} {d n : ℕ} (κ : Finset (Fin d))
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    partialTranspose κᶜ M = (partialTranspose κ M)ᵀ := by
  rw [← partialTranspose_univ, partialTranspose_partialTranspose]
  congr 1; ext k; simp [Finset.mem_symmDiff]

@[simp]
theorem partialTranspose_zero {K : Type*} [Zero K] {d n : ℕ} (κ : Finset (Fin d)) :
    partialTranspose κ (0 : Matrix (Fin d → Fin n) (Fin d → Fin n) K) = 0 := by
  ext i j; simp

theorem partialTranspose_sum {K ι : Type*} [AddCommMonoid K] {d n : ℕ} (κ : Finset (Fin d))
    (s : Finset ι) (f : ι → Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    partialTranspose κ (∑ t ∈ s, f t) = ∑ t ∈ s, partialTranspose κ (f t) := by
  ext i j; simp [Matrix.sum_apply]

/-- A matrix on `Fin d → Fin n` is *fully symmetric* when invariant under every single-coordinate
partial transpose. -/
def IsFullySymmetric {K : Type*} {d n : ℕ}
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) : Prop :=
  ∀ k : Fin d, partialTranspose {k} M = M

/-- Full symmetry is equivalent to invariance under every subset partial transpose. -/
theorem isFullySymmetric_iff {K : Type*} {d n : ℕ}
    {M : Matrix (Fin d → Fin n) (Fin d → Fin n) K} :
    IsFullySymmetric M ↔ ∀ κ : Finset (Fin d), partialTranspose κ M = M := by
  refine ⟨fun h κ => ?_, fun h k => h {k}⟩
  induction κ using Finset.induction_on with
  | empty => exact partialTranspose_empty M
  | insert a s ha ih =>
    have hsd : symmDiff ({a} : Finset (Fin d)) s = insert a s := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [ha]
      · simp [hxa]
    rw [← hsd, ← partialTranspose_partialTranspose, ih]
    exact h a

/-- A matrix is *PT-basic* if some partial transpose has rank `1`. -/
def IsPTBasic {K : Type*} [Field K] {d n : ℕ}
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) : Prop :=
  ∃ κ : Finset (Fin d), (partialTranspose κ M).rank = 1

/-- The *partial transpose rank* of `M` is the minimum number of PT-basic matrices summing to
`M`. -/
noncomputable def ptRank {K : Type*} [Field K] {d n : ℕ}
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) : ℕ :=
  sInf { r : ℕ | ∃ P : Fin r → Matrix (Fin d → Fin n) (Fin d → Fin n) K,
    (∀ t, IsPTBasic (P t)) ∧ M = ∑ t : Fin r, P t }

private theorem rank_sum_le {K m n ι : Type*} [Field K] [Fintype n] (s : Finset ι)
    (f : ι → Matrix m n K) : (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem rank_vecMulVec_le_one {K m n : Type*} [Field K] [Fintype n]
    (u : m → K) (v : n → K) : (Matrix.of fun i j => u i * v j).rank ≤ 1 := by
  have hfac : (Matrix.of fun i j => u i * v j) =
      Matrix.of (fun i (_ : Fin 1) => u i) * Matrix.of (fun (_ : Fin 1) j => v j) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

private theorem rank_vecMulVec_eq_one {K m n : Type*} [Field K] [Fintype n]
    {u : m → K} {v : n → K} {i₀ : m} {j₀ : n} (hu : u i₀ ≠ 0) (hv : v j₀ ≠ 0) :
    (Matrix.of fun i j => u i * v j).rank = 1 := by
  have hle := rank_vecMulVec_le_one u v
  have hne : (Matrix.of fun i j => u i * v j).rank ≠ 0 := by
    intro h0
    have hz := congrFun (congrFun (Matrix.rank_eq_zero_iff.mp h0) i₀) j₀
    simp only [Matrix.of_apply, Matrix.zero_apply] at hz
    exact mul_ne_zero hu hv hz
  omega

private theorem rank_submatrix_equiv {K m₁ m₂ n₁ n₂ : Type*} [Field K]
    [Fintype n₁] [Fintype n₂] (A : Matrix m₁ n₁ K) (e₁ : m₂ ≃ m₁) (e₂ : n₂ ≃ n₁) :
    (A.submatrix e₁ e₂).rank = A.rank := by
  apply le_antisymm
  · exact Matrix.rank_submatrix_le A e₁ e₂
  · have hback : A = (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by ext i j; simp
    conv_lhs => rw [hback]
    exact Matrix.rank_submatrix_le _ e₁.symm e₂.symm

private theorem rank_mul_isUnit_left {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    [DecidableEq m] {L : Matrix m m K} (hL : IsUnit L) (M : Matrix m n K) :
    (L * M).rank = M.rank := by
  obtain ⟨U, rfl⟩ := hL
  apply le_antisymm
  · exact Matrix.rank_mul_le_right _ _
  · have h := Matrix.rank_mul_le_right (U⁻¹).val (U.val * M)
    rwa [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h

private theorem rank_mul_isUnit_right {K m n : Type*} [Field K] [Fintype n]
    [DecidableEq n] (M : Matrix m n K) {R : Matrix n n K} (hR : IsUnit R) :
    (M * R).rank = M.rank := by
  obtain ⟨U, rfl⟩ := hR
  apply le_antisymm
  · exact Matrix.rank_mul_le_left _ _
  · have h := Matrix.rank_mul_le_left (M * U.val) (U⁻¹).val
    rwa [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h

private theorem isUnit_transpose {K m : Type*} [CommRing K] [Fintype m] [DecidableEq m]
    {A : Matrix m m K} (hA : IsUnit A) : IsUnit Aᵀ := by
  obtain ⟨U, rfl⟩ := hA
  refine isUnit_iff_exists.mpr ⟨(U⁻¹).valᵀ, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

private theorem exists_eq_sum_rank_one {K m n : Type*} [Field K] [Fintype n] (M : Matrix m n K) :
    ∃ P : Fin M.rank → Matrix m n K, (∀ t, (P t).rank = 1) ∧ M = ∑ t : Fin M.rank, P t := by
  obtain ⟨C, D, hCD⟩ := Matrix.exists_eq_mul_rank M
  let P : Fin M.rank → Matrix m n K := fun t => Matrix.of fun i j => C i t * D t j
  have hsum : M = ∑ t : Fin M.rank, P t := by
    refine hCD.trans ?_; ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, P]
  have hle : ∀ t, (P t).rank ≤ 1 := fun t => rank_vecMulVec_le_one (fun i => C i t) (fun j => D t j)
  have hne : ∀ t, (P t).rank ≠ 0 := by
    intro t ht
    have hP0 : P t = 0 := Matrix.rank_eq_zero_iff.mp ht
    have hlt : M.rank < M.rank := by
      calc M.rank = (∑ s : Fin M.rank, P s).rank := congrArg Matrix.rank hsum
        _ = (∑ s ∈ Finset.univ.erase t, P s).rank := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), hP0, zero_add]
        _ ≤ ∑ s ∈ Finset.univ.erase t, (P s).rank := rank_sum_le _ _
        _ ≤ ∑ _s ∈ Finset.univ.erase t, 1 := Finset.sum_le_sum fun s _ => hle s
        _ = (Finset.univ.erase t).card := by simp
        _ < M.rank := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
            exact Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos t).ne') Nat.one_pos
    exact lt_irrefl _ hlt
  exact ⟨P, fun t => le_antisymm (hle t) (Nat.pos_of_ne_zero (hne t)), hsum⟩

/-- Upper bound on `ptRank` from an explicit decomposition into PT-basic matrices. -/
theorem ptRank_le_of_decomp {K : Type*} [Field K] {d n r : ℕ}
    {M : Matrix (Fin d → Fin n) (Fin d → Fin n) K}
    (P : Fin r → Matrix (Fin d → Fin n) (Fin d → Fin n) K)
    (hP : ∀ t, IsPTBasic (P t)) (hM : M = ∑ t : Fin r, P t) :
    ptRank M ≤ r :=
  Nat.sInf_le ⟨P, hP, hM⟩

/-- Partial transpose rank never exceeds ordinary matrix rank. -/
theorem ptRank_le_rank {K : Type*} [Field K] {d n : ℕ}
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    ptRank M ≤ M.rank := by
  obtain ⟨P, hP, hsum⟩ := exists_eq_sum_rank_one M
  exact Nat.sInf_le ⟨P, fun t => ⟨∅, by simpa using hP t⟩, hsum⟩

/-- Every matrix admits a PT-basic decomposition attaining `ptRank M`. -/
theorem exists_ptRank_decomp {K : Type*} [Field K] {d n : ℕ}
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    ∃ P : Fin (ptRank M) → Matrix (Fin d → Fin n) (Fin d → Fin n) K,
      (∀ t, IsPTBasic (P t)) ∧ M = ∑ t : Fin (ptRank M), P t := by
  obtain ⟨P, hP, hsum⟩ := exists_eq_sum_rank_one M
  have hne : { r : ℕ | ∃ Q : Fin r → Matrix (Fin d → Fin n) (Fin d → Fin n) K,
      (∀ t, IsPTBasic (Q t)) ∧ M = ∑ t : Fin r, Q t }.Nonempty :=
    ⟨M.rank, P, fun t => ⟨∅, by simpa using hP t⟩, hsum⟩
  exact Nat.sInf_mem hne

@[simp]
theorem ptRank_zero {K : Type*} [Field K] {d n : ℕ} :
    ptRank (0 : Matrix (Fin d → Fin n) (Fin d → Fin n) K) = 0 :=
  Nat.eq_zero_of_le_zero ((ptRank_le_rank 0).trans (by simp))

/-- A matrix has partial transpose rank `0` if and only if it is the zero matrix. -/
theorem ptRank_eq_zero_iff {K : Type*} [Field K] {d n : ℕ}
    {M : Matrix (Fin d → Fin n) (Fin d → Fin n) K} :
    ptRank M = 0 ↔ M = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ ptRank_zero⟩
  obtain ⟨P, _, hM⟩ := exists_ptRank_decomp M
  have hEmpty : IsEmpty (Fin (ptRank M)) := by rw [h]; infer_instance
  exact hM.trans (Fintype.sum_empty _)

/-- Partial transpose rank is subadditive. -/
theorem ptRank_add_le {K : Type*} [Field K] {d n : ℕ}
    (M N : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    ptRank (M + N) ≤ ptRank M + ptRank N := by
  obtain ⟨P, hP, hM⟩ := exists_ptRank_decomp M
  obtain ⟨Q, hQ, hN⟩ := exists_ptRank_decomp N
  refine Nat.sInf_le ⟨Fin.append P Q, ?_, ?_⟩
  · intro t; exact Fin.addCases (fun i => by simp [hP i]) (fun j => by simp [hQ j]) t
  · calc M + N = (∑ t : Fin (ptRank M), P t) + ∑ t : Fin (ptRank N), Q t := by rw [← hM, ← hN]
      _ = ∑ t : Fin (ptRank M + ptRank N), Fin.append P Q t := by rw [Fin.sum_univ_add]; simp

/-- Partial transpose rank is subadditive over finite sums. -/
theorem ptRank_sum_le {K ι : Type*} [Field K] {d n : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    ptRank (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ptRank (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ptRank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Partial transpose rank is invariant under any partial transposition. -/
@[simp]
theorem ptRank_partialTranspose {K : Type*} [Field K] {d n : ℕ} (κ : Finset (Fin d))
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    ptRank (partialTranspose κ M) = ptRank M := by
  have hle : ∀ N : Matrix (Fin d → Fin n) (Fin d → Fin n) K,
      ptRank (partialTranspose κ N) ≤ ptRank N := fun N => by
    obtain ⟨P, hP, hN⟩ := exists_ptRank_decomp N
    refine Nat.sInf_le ⟨fun t => partialTranspose κ (P t), fun t => ?_, ?_⟩
    · obtain ⟨μ, hμ⟩ := hP t
      exact ⟨symmDiff μ κ, by rw [partialTranspose_partialTranspose,
        symmDiff_symmDiff_cancel_right]; exact hμ⟩
    · exact (congrArg (partialTranspose κ) hN).trans (partialTranspose_sum κ _ _)
  exact le_antisymm (hle M) (by simpa using hle (partialTranspose κ M))

/-- The subsets of `Fin d` avoiding the last coordinate `d - 1`. -/
def halfSubsets (d : ℕ) (hd : 0 < d) : Finset (Finset (Fin d)) :=
  (Finset.univ.erase ⟨d - 1, by omega⟩).powerset

private theorem mem_halfSubsets {d : ℕ} (hd : 0 < d) {κ : Finset (Fin d)} :
    κ ∈ halfSubsets d hd ↔ (⟨d - 1, by omega⟩ : Fin d) ∉ κ := by
  rw [halfSubsets, Finset.mem_powerset, Finset.subset_iff]
  constructor
  · intro h hmem; exact (Finset.mem_erase.mp (h hmem)).1 rfl
  · intro hnot x hx; exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hx), Finset.mem_univ x⟩

/-- For `d ≥ 1`, `ptRank M` equals the minimum of `∑_{κ ∈ halfSubsets d} rank(N_κ^{⊤_κ})` over
decompositions `M = ∑_{κ ∈ halfSubsets d} N_κ`. -/
theorem ptRank_eq_sInf_sum_rank_half {K : Type*} [Field K] {d n : ℕ} (hd : 0 < d)
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    ptRank M = sInf { r : ℕ | ∃ N : Finset (Fin d) → Matrix (Fin d → Fin n) (Fin d → Fin n) K,
      M = ∑ κ ∈ halfSubsets d hd, N κ ∧
      r = ∑ κ ∈ halfSubsets d hd, (partialTranspose κ (N κ)).rank } := by
  classical
  have hne : { r : ℕ | ∃ N : Finset (Fin d) → Matrix (Fin d → Fin n) (Fin d → Fin n) K,
      M = ∑ κ ∈ halfSubsets d hd, N κ ∧
      r = ∑ κ ∈ halfSubsets d hd, (partialTranspose κ (N κ)).rank }.Nonempty := by
    refine ⟨M.rank, fun κ => if κ = ∅ then M else 0, ?_, ?_⟩
    · rw [Finset.sum_eq_single ∅]
      · simp
      · intro κ _ hκ; simp [hκ]
      · intro h; exact absurd ((mem_halfSubsets hd).mpr (Finset.notMem_empty _)) h
    · rw [Finset.sum_eq_single ∅]
      · simp
      · intro κ _ hκ; simp [hκ]
      · intro h; exact absurd ((mem_halfSubsets hd).mpr (Finset.notMem_empty _)) h
  apply le_antisymm
  · obtain ⟨N, hM, hr⟩ := Nat.sInf_mem hne
    rw [hr]
    calc ptRank M = ptRank (∑ κ ∈ halfSubsets d hd, N κ) := congrArg ptRank hM
      _ ≤ ∑ κ ∈ halfSubsets d hd, ptRank (N κ) := ptRank_sum_le (halfSubsets d hd) N
      _ ≤ ∑ κ ∈ halfSubsets d hd, (partialTranspose κ (N κ)).rank := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [← ptRank_partialTranspose κ (N κ)]
          exact ptRank_le_rank _
  · obtain ⟨P, hP, hM⟩ := exists_ptRank_decomp M
    choose κ₀ hκ₀ using hP
    let κ : Fin (ptRank M) → Finset (Fin d) := fun t =>
      if (⟨d - 1, by omega⟩ : Fin d) ∉ κ₀ t then κ₀ t else (κ₀ t)ᶜ
    have hκ_mem : ∀ t, κ t ∈ halfSubsets d hd := by
      intro t; rw [mem_halfSubsets]; dsimp only [κ]
      by_cases h : (⟨d - 1, by omega⟩ : Fin d) ∉ κ₀ t
      · rw [ite_eq_left h]; exact h
      · rw [ite_eq_right h]; simp [not_not.mp h]
    have hκ_rank : ∀ t, (partialTranspose (κ t) (P t)).rank = 1 := by
      intro t; dsimp only [κ]
      by_cases h : (⟨d - 1, by omega⟩ : Fin d) ∉ κ₀ t
      · rw [ite_eq_left h]; exact hκ₀ t
      · rw [ite_eq_right h, partialTranspose_compl, Matrix.rank_transpose]; exact hκ₀ t
    let N : Finset (Fin d) → Matrix (Fin d → Fin n) (Fin d → Fin n) K := fun μ =>
      ∑ t ∈ Finset.univ.filter (fun t => κ t = μ), P t
    have hsumM : M = ∑ μ ∈ halfSubsets d hd, N μ := by
      rw [hM]; exact (Finset.sum_fiberwise_of_maps_to (fun t _ => hκ_mem t) P).symm
    have hle : ∑ μ ∈ halfSubsets d hd, (partialTranspose μ (N μ)).rank ≤ ptRank M := by
      calc ∑ μ ∈ halfSubsets d hd, (partialTranspose μ (N μ)).rank
          = ∑ μ ∈ halfSubsets d hd,
              (∑ t ∈ Finset.univ.filter (fun t => κ t = μ), partialTranspose μ (P t)).rank := by
            refine Finset.sum_congr rfl fun μ _ => by rw [partialTranspose_sum]
        _ ≤ ∑ μ ∈ halfSubsets d hd,
              ∑ t ∈ Finset.univ.filter (fun t => κ t = μ), (partialTranspose μ (P t)).rank :=
            Finset.sum_le_sum fun μ _ => rank_sum_le _ _
        _ = ∑ μ ∈ halfSubsets d hd,
              ∑ t ∈ Finset.univ.filter (fun t => κ t = μ), 1 := by
            refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun t ht => ?_
            have hEq : κ t = μ := (Finset.mem_filter.mp ht).2
            rw [← hEq, hκ_rank t]
        _ = ∑ _t : Fin (ptRank M), 1 :=
            Finset.sum_fiberwise_of_maps_to (fun t _ => hκ_mem t) (fun _ => 1)
        _ = ptRank M := by simp
    have hmem : (∑ μ ∈ halfSubsets d hd, (partialTranspose μ (N μ)).rank) ∈
        { r : ℕ | ∃ N' : Finset (Fin d) → Matrix (Fin d → Fin n) (Fin d → Fin n) K,
          M = ∑ κ ∈ halfSubsets d hd, N' κ ∧
          r = ∑ κ ∈ halfSubsets d hd, (partialTranspose κ (N' κ)).rank } :=
      ⟨N, hsumM, rfl⟩
    exact (Nat.sInf_le hmem).trans hle

private theorem rank_partialTranspose_vecMulVec_le {K : Type*} [Field K] {d n : ℕ}
    (κ : Finset (Fin d)) (u v : (Fin d → Fin n) → K) :
    (partialTranspose κ (Matrix.of fun i j => u i * v j)).rank ≤ n ^ (2 * κ.card) := by
  classical
  let C : Matrix (Fin d → Fin n) ((κ → Fin n) × (κ → Fin n)) K :=
    Matrix.of fun i p =>
      if (fun k : κ => i k.1) = p.1 then
        u (fun k => if hk : k ∈ κ then p.2 ⟨k, hk⟩ else i k)
      else 0
  let D : Matrix ((κ → Fin n) × (κ → Fin n)) (Fin d → Fin n) K :=
    Matrix.of fun p j =>
      if (fun k : κ => j k.1) = p.2 then
        v (fun k => if hk : k ∈ κ then p.1 ⟨k, hk⟩ else j k)
      else 0
  have hfac : partialTranspose κ (Matrix.of fun i j => u i * v j) = C * D := by
    ext i j
    simp only [partialTranspose_apply, Matrix.of_apply, Matrix.mul_apply, C, D]
    rw [Finset.sum_eq_single ((fun k : κ => i k.1), (fun k : κ => j k.1))]
    · simp only [↓reduceIte]; congr 1
    · intro p _ hp
      by_cases h1 : (fun k : κ => i k.1) = p.1
      · have h2 : (fun k : κ => j k.1) ≠ p.2 := fun h2 => hp (Prod.ext h1.symm h2.symm)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfac]
  calc (C * D).rank ≤ C.rank := Matrix.rank_mul_le_left C D
    _ ≤ Fintype.card ((κ → Fin n) × (κ → Fin n)) := Matrix.rank_le_card_width C
    _ = n ^ (2 * κ.card) := by simp [Fintype.card_prod, two_mul, pow_add]

/-- Partial transposition along `κ ⊆ Fin d` multiplies matrix rank by at most
`n ^ (2 * min |κ| (d - |κ|))`. -/
theorem rank_partialTranspose_le {K : Type*} [Field K] {d n : ℕ} (κ : Finset (Fin d))
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    (partialTranspose κ M).rank ≤ n ^ (2 * min κ.card (d - κ.card)) * M.rank := by
  have hbound : ∀ μ : Finset (Fin d),
      (partialTranspose μ M).rank ≤ n ^ (2 * μ.card) * M.rank := by
    intro μ
    obtain ⟨C, D, hCD⟩ := Matrix.exists_eq_mul_rank M
    have hsum : M = ∑ t : Fin M.rank, Matrix.of fun i j => C i t * D t j := by
      refine hCD.trans ?_; ext i j; simp [Matrix.mul_apply, Matrix.sum_apply]
    calc (partialTranspose μ M).rank
        = (∑ t : Fin M.rank,
            partialTranspose μ (Matrix.of fun i j => C i t * D t j)).rank := by
          rw [← partialTranspose_sum, ← hsum]
      _ ≤ ∑ t : Fin M.rank,
            (partialTranspose μ (Matrix.of fun i j => C i t * D t j)).rank :=
          rank_sum_le _ _
      _ ≤ ∑ _t : Fin M.rank, n ^ (2 * μ.card) :=
          Finset.sum_le_sum fun t _ => rank_partialTranspose_vecMulVec_le μ _ _
      _ = n ^ (2 * μ.card) * M.rank := by simp [mul_comm]
  rcases le_total κ.card (d - κ.card) with h | h
  · rw [min_eq_left h]; exact hbound κ
  · rw [min_eq_right h, ← Matrix.rank_transpose, ← partialTranspose_compl]
    have hcard : κᶜ.card = d - κ.card := by rw [Finset.card_compl, Fintype.card_fin]
    simpa [hcard] using hbound κᶜ

/-- Sharpness of the partial-transpose rank blow-up bound: for every `d`, `n ≥ 1`, and `κ ⊆ Fin d`,
there exists a rank-1 matrix attaining `rank(M^{⊤_κ}) = n ^ (2 * min |κ| (d - |κ|))`. -/
theorem exists_rank_partialTranspose_eq {K : Type*} [Field K] {d n : ℕ} (hn : 0 < n)
    (κ : Finset (Fin d)) :
    ∃ M : Matrix (Fin d → Fin n) (Fin d → Fin n) K,
      M.rank = 1 ∧ (partialTranspose κ M).rank = n ^ (2 * min κ.card (d - κ.card)) := by
  classical
  suffices hmain : ∀ μ : Finset (Fin d), μ.card ≤ d - μ.card →
      ∃ M : Matrix (Fin d → Fin n) (Fin d → Fin n) K,
        M.rank = 1 ∧ (partialTranspose μ M).rank = n ^ (2 * μ.card) by
    rcases le_total κ.card (d - κ.card) with h | h
    · rw [min_eq_left h]; exact hmain κ h
    · have hcard : κᶜ.card = d - κ.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hle : κᶜ.card ≤ d - κᶜ.card := by
        have hκle : κ.card ≤ d := by simpa using Finset.card_le_univ κ
        omega
      obtain ⟨M, hr1, hr2⟩ := hmain κᶜ hle
      refine ⟨M, hr1, ?_⟩
      rw [min_eq_right h, ← Matrix.rank_transpose, ← partialTranspose_compl, hr2, hcard]
  intro μ hμ
  have hle_card : Fintype.card μ ≤ Fintype.card (μᶜ : Finset (Fin d)) := by
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]; exact hμ
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hle_card
  let u : (Fin d → Fin n) → K := fun i => if ∀ k : μ, i k.1 = i (φ k).1 then 1 else 0
  let M : Matrix (Fin d → Fin n) (Fin d → Fin n) K := Matrix.of fun i j => u i * u j
  have hM1 : M.rank = 1 :=
    rank_vecMulVec_eq_one (i₀ := fun _ => ⟨0, hn⟩) (j₀ := fun _ => ⟨0, hn⟩)
      (by simp [u]) (by simp [u])
  have hle : (partialTranspose μ M).rank ≤ n ^ (2 * μ.card) := by
    have h := rank_partialTranspose_le μ M
    rw [min_eq_left hμ, hM1, mul_one] at h; exact h
  let rowIdx : (μ → Fin n) × (μ → Fin n) → (Fin d → Fin n) := fun p k =>
    if hk : k ∈ μ then p.1 ⟨k, hk⟩
    else if hφ : ∃ m : μ, (φ m).1 = k then p.2 (Classical.choose hφ)
    else ⟨0, hn⟩
  let colIdx : (μ → Fin n) × (μ → Fin n) → (Fin d → Fin n) := fun q k =>
    if hk : k ∈ μ then q.2 ⟨k, hk⟩
    else if hφ : ∃ m : μ, (φ m).1 = k then q.1 (Classical.choose hφ)
    else ⟨0, hn⟩
  have hφ_notMem : ∀ m : μ, (φ m).1 ∉ μ := fun m => Finset.mem_compl.mp (φ m).2
  have hrow_φ : ∀ p (m : μ), rowIdx p (φ m).1 = p.2 m := by
    intro p m
    have hnot := hφ_notMem m
    have hex : ∃ m' : μ, (φ m').1 = (φ m).1 := ⟨m, rfl⟩
    simp only [rowIdx, hnot, ↓reduceDIte, hex]
    exact congrArg p.2 (φ.injective (Subtype.ext (Classical.choose_spec hex)))
  have hcol_φ : ∀ q (m : μ), colIdx q (φ m).1 = q.1 m := by
    intro q m
    have hnot := hφ_notMem m
    have hex : ∃ m' : μ, (φ m').1 = (φ m).1 := ⟨m, rfl⟩
    simp only [colIdx, hnot, ↓reduceDIte, hex]
    exact congrArg q.1 (φ.injective (Subtype.ext (Classical.choose_spec hex)))
  have hsub : (partialTranspose μ M).submatrix rowIdx colIdx =
      (1 : Matrix ((μ → Fin n) × (μ → Fin n)) ((μ → Fin n) × (μ → Fin n)) K) := by
    ext p q
    simp only [Matrix.submatrix_apply, partialTranspose_apply, M, Matrix.of_apply,
      Matrix.one_apply, u]
    have hc1 : (∀ k : μ, (if k.1 ∈ μ then colIdx q k.1 else rowIdx p k.1) =
        (if (φ k).1 ∈ μ then colIdx q (φ k).1 else rowIdx p (φ k).1)) ↔ q.2 = p.2 := by
      rw [funext_iff]
      refine forall_congr' fun k => by simp [k.2, hφ_notMem k, colIdx, hrow_φ]
    have hc2 : (∀ k : μ, (if k.1 ∈ μ then rowIdx p k.1 else colIdx q k.1) =
        (if (φ k).1 ∈ μ then rowIdx p (φ k).1 else colIdx q (φ k).1)) ↔ p.1 = q.1 := by
      rw [funext_iff]
      refine forall_congr' fun k => by simp [k.2, hφ_notMem k, rowIdx, hcol_φ]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left (hc1.mpr rfl), ite_eq_left (hc2.mpr rfl), ite_eq_left rfl, mul_one]
    · simp only [hpq, ↓reduceIte]
      by_cases h2 : q.2 = p.2
      · have h1 : p.1 ≠ q.1 := fun h1 => hpq (Prod.ext h1 h2.symm)
        have hnot2 : ¬ ∀ k : μ, (if k.1 ∈ μ then rowIdx p k.1 else colIdx q k.1) =
            (if (φ k).1 ∈ μ then rowIdx p (φ k).1 else colIdx q (φ k).1) :=
          fun h => h1 (hc2.mp h)
        simp only [hc1.mpr h2, hnot2, ↓reduceIte, mul_zero]
      · have hnot1 : ¬ ∀ k : μ, (if k.1 ∈ μ then colIdx q k.1 else rowIdx p k.1) =
            (if (φ k).1 ∈ μ then colIdx q (φ k).1 else rowIdx p (φ k).1) :=
          fun h => h2 (hc1.mp h)
        simp only [hnot1, ↓reduceIte, zero_mul]
  have hge : n ^ (2 * μ.card) ≤ (partialTranspose μ M).rank := by
    have h1 := Matrix.rank_submatrix_le (partialTranspose μ M) rowIdx colIdx
    rw [hsub, Matrix.rank_one] at h1
    simpa [Fintype.card_prod, two_mul, pow_add] using h1
  exact ⟨M, hM1, le_antisymm hle hge⟩

/-- Transformation of a partial transpose under left multiplication by a `d`-fold Kronecker
product. -/
theorem partialTranspose_piKronecker_mul {K : Type*} [CommSemiring K] {d n : ℕ}
    (κ : Finset (Fin d)) (B : Fin d → Matrix (Fin n) (Fin n) K)
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    partialTranspose κ (piKronecker B * M) =
      piKronecker (fun k => if k ∈ κ then 1 else B k) *
        partialTranspose κ M *
        piKronecker (fun k => if k ∈ κ then (B k)ᵀ else 1) := by
  classical
  ext i j
  simp only [partialTranspose_apply, Matrix.mul_apply, piKronecker_apply]
  have hL : ∀ a : Fin d → Fin n,
      (∏ k : Fin d, (if k ∈ κ then (1 : Matrix (Fin n) (Fin n) K) else B k) (i k) (a k)) =
        if ∀ k ∈ κ, a k = i k then ∏ k ∈ κᶜ, B k (i k) (a k) else 0 := by
    intro a
    by_cases h : ∀ k ∈ κ, a k = i k
    · rw [ite_eq_left h, ← Finset.prod_mul_prod_compl κ]
      have h1 : ∏ k ∈ κ, (if k ∈ κ then (1 : Matrix (Fin n) (Fin n) K) else B k) (i k) (a k) = 1 :=
        Finset.prod_eq_one fun k hk => by rw [ite_eq_left hk, h k hk, Matrix.one_apply_eq]
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun k hk => by simp [Finset.mem_compl.mp hk]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨k, hk, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by
        simp [hk, Matrix.one_apply_ne (Ne.symm hne)])
  have hR : ∀ b : Fin d → Fin n,
      (∏ k : Fin d, (if k ∈ κ then (B k)ᵀ else (1 : Matrix (Fin n) (Fin n) K)) (b k) (j k)) =
        if ∀ k ∉ κ, b k = j k then ∏ k ∈ κ, B k (j k) (b k) else 0 := by
    intro b
    by_cases h : ∀ k ∉ κ, b k = j k
    · rw [ite_eq_left h, ← Finset.prod_mul_prod_compl κ]
      have h2 : ∏ k ∈ κᶜ,
          (if k ∈ κ then (B k)ᵀ else (1 : Matrix (Fin n) (Fin n) K)) (b k) (j k) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hnk := Finset.mem_compl.mp hk
          rw [ite_eq_right hnk, h k hnk, Matrix.one_apply_eq]
      rw [h2, mul_one]
      refine Finset.prod_congr rfl fun k hk => by simp [hk]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨k, hk, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, Matrix.one_apply_ne hne])
  conv_rhs =>
    arg 2; ext b
    rw [hR b]
    arg 1; arg 2; ext a
    rw [hL a]
  simp only [Finset.sum_mul]
  symm
  rw [← Fintype.sum_prod_type']
  let S : Finset ((Fin d → Fin n) × (Fin d → Fin n)) :=
    Finset.univ.image fun m : Fin d → Fin n =>
      (fun k => if k ∈ κ then m k else j k, fun k => if k ∈ κ then i k else m k)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have ha : ∀ k ∈ κ, (if k ∈ κ then i k else m k) = i k := fun k hk => by simp [hk]
      have hb : ∀ k ∉ κ, (if k ∈ κ then m k else j k) = j k := fun k hk => by simp [hk]
      rw [ite_eq_left ha, ite_eq_left hb]
      have hM : M (fun k => if k ∈ κ then (if k ∈ κ then m k else j k)
            else (if k ∈ κ then i k else m k))
          (fun k => if k ∈ κ then (if k ∈ κ then i k else m k)
            else (if k ∈ κ then m k else j k)) =
          M m (fun k => if k ∈ κ then i k else j k) := by
        congr 1 <;> funext k <;> by_cases hk : k ∈ κ <;> simp [hk]
      rw [hM]
      have hprod : (∏ k ∈ κᶜ, B k (i k) (if k ∈ κ then i k else m k)) *
          (∏ k ∈ κ, B k (j k) (if k ∈ κ then m k else j k)) =
          ∏ k : Fin d, B k (if k ∈ κ then j k else i k) (m k) := by
        rw [← Finset.prod_mul_prod_compl κ, mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun k hk => by simp [hk]
        · refine Finset.prod_congr rfl fun k hk => by simp [Finset.mem_compl.mp hk]
      rw [← hprod]; ring
    · intro m₁ _ m₂ _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      funext k
      by_cases hk : k ∈ κ
      · simpa [hk] using congrFun h1 k
      · simpa [hk] using congrFun h2 k
  · rintro ⟨b, a⟩ _ hnot
    by_cases ha : ∀ k ∈ κ, a k = i k
    · by_cases hb : ∀ k ∉ κ, b k = j k
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨fun k => if k ∈ κ then b k else a k, Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ ?_
        · funext k; by_cases hk : k ∈ κ <;> simp [hk, hb]
        · funext k; by_cases hk : k ∈ κ <;> simp [hk, ha]
      · simp [hb]
    · simp [ha]

/-- Left multiplication by a `d`-fold Kronecker product never increases `ptRank`. -/
theorem ptRank_piKronecker_mul_le {K : Type*} [Field K] {d n : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) K)
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    ptRank (piKronecker B * M) ≤ ptRank M := by
  obtain ⟨P, hP, hM⟩ := exists_ptRank_decomp M
  have hsum : piKronecker B * M = ∑ t : Fin (ptRank M), piKronecker B * P t := by
    calc piKronecker B * M = piKronecker B * ∑ t : Fin (ptRank M), P t := congrArg _ hM
      _ = ∑ t : Fin (ptRank M), piKronecker B * P t := Matrix.mul_sum _ _ _
  calc ptRank (piKronecker B * M)
      = ptRank (∑ t : Fin (ptRank M), piKronecker B * P t) := congrArg ptRank hsum
    _ ≤ ∑ t : Fin (ptRank M), ptRank (piKronecker B * P t) := ptRank_sum_le _ _
    _ ≤ ∑ _t : Fin (ptRank M), 1 := by
        refine Finset.sum_le_sum fun t _ => ?_
        obtain ⟨κ, hκ⟩ := hP t
        rw [← ptRank_partialTranspose κ]
        refine (ptRank_le_rank _).trans ?_
        rw [partialTranspose_piKronecker_mul]
        exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
          (le_of_eq hκ)
    _ = ptRank M := by simp

/-- Left `GL(n)^d`-invariance of partial transpose rank. -/
theorem ptRank_piKronecker_mul {K : Type*} [Field K] {d n : ℕ}
    {B : Fin d → Matrix (Fin n) (Fin n) K} (hB : ∀ k, IsUnit (B k))
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    ptRank (piKronecker B * M) = ptRank M := by
  apply le_antisymm (ptRank_piKronecker_mul_le B M)
  choose U hU using hB
  have hinv : piKronecker (fun k => ((U k)⁻¹).val) * (piKronecker B * M) = M := by
    rw [← Matrix.mul_assoc, ← piKronecker_mul]
    have h1 : (fun k => ((U k)⁻¹).val * B k) = fun _ => (1 : Matrix (Fin n) (Fin n) K) := by
      funext k; rw [← hU k]; exact Units.inv_mul (U k)
    rw [h1, piKronecker_one, Matrix.one_mul]
  conv_lhs => rw [← hinv]
  exact ptRank_piKronecker_mul_le _ _

/-- Two-sided `GL(n)^d`-invariance of partial transpose rank. -/
theorem ptRank_gl_invariant {K : Type*} [Field K] {d n : ℕ}
    {A B : Fin d → Matrix (Fin n) (Fin n) K} (hA : ∀ k, IsUnit (A k)) (hB : ∀ k, IsUnit (B k))
    (M : Matrix (Fin d → Fin n) (Fin d → Fin n) K) :
    ptRank (piKronecker A * M * piKronecker B) = ptRank M := by
  have hright : ∀ N : Matrix (Fin d → Fin n) (Fin d → Fin n) K,
      ptRank (N * piKronecker B) = ptRank N := fun N => by
    have hT : ptRank (N * piKronecker B) = ptRank ((N * piKronecker B)ᵀ) := by
      rw [← partialTranspose_univ, ptRank_partialTranspose]
    rw [hT, Matrix.transpose_mul, piKronecker_transpose,
      ptRank_piKronecker_mul (fun k => isUnit_transpose (hB k)),
      ← partialTranspose_univ, ptRank_partialTranspose]
  rw [hright, ptRank_piKronecker_mul hA]

/-- Canonical reblocking equivalence `(Fin (p * q) → Fin n) ≃ (Fin q → Fin (n ^ p))`. -/
noncomputable def reblockEquiv (p q n : ℕ) : (Fin (p * q) → Fin n) ≃ (Fin q → Fin (n ^ p)) :=
  let eBlock : (Fin p → Fin n) ≃ Fin (n ^ p) := Fintype.equivFinOfCardEq (by simp)
  { toFun := fun x l => eBlock (fun k => x (finProdFinEquiv (k, l)))
    invFun := fun y idx =>
      (eBlock.symm (y (finProdFinEquiv.symm idx).2)) (finProdFinEquiv.symm idx).1
    left_inv := fun x => by
      funext idx
      simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    right_inv := fun y => by
      funext l
      dsimp only
      have h : (fun k : Fin p => (eBlock.symm (y (finProdFinEquiv.symm
          (finProdFinEquiv (k, l))).2)) (finProdFinEquiv.symm (finProdFinEquiv (k, l))).1) =
          eBlock.symm (y l) := by
        funext k; simp
      rw [h, Equiv.apply_symm_apply] }

/-- Refining coordinate blocks from `[n^p]^q` to `[n]^{pq}` never increases partial transpose
rank. -/
theorem ptRank_reblock_le {K : Type*} [Field K] {p q n : ℕ}
    (N : Matrix (Fin q → Fin (n ^ p)) (Fin q → Fin (n ^ p)) K) :
    ptRank (N.submatrix (reblockEquiv p q n) (reblockEquiv p q n)) ≤ ptRank N := by
  classical
  have hPT : ∀ (lam : Finset (Fin q)) (A : Matrix (Fin q → Fin (n ^ p)) (Fin q → Fin (n ^ p)) K),
      partialTranspose (Finset.univ.filter fun idx : Fin (p * q) =>
          (finProdFinEquiv.symm idx).2 ∈ lam)
        (A.submatrix (reblockEquiv p q n) (reblockEquiv p q n)) =
      (partialTranspose lam A).submatrix (reblockEquiv p q n) (reblockEquiv p q n) := by
    intro lam A
    ext i j
    simp only [partialTranspose_apply, Matrix.submatrix_apply]
    have hmem : ∀ (k : Fin p) (l : Fin q),
        finProdFinEquiv (k, l) ∈ (Finset.univ.filter fun idx : Fin (p * q) =>
          (finProdFinEquiv.symm idx).2 ∈ lam) ↔ l ∈ lam := by
      intro k l
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    congr 1
    · funext l
      by_cases hl : l ∈ lam
      · simp only [hl, ↓reduceIte, reblockEquiv, Equiv.coe_fn_mk]
        congr 1; funext k; simp only [(hmem k l).mpr hl, ↓reduceIte]
      · simp only [hl, ↓reduceIte, reblockEquiv, Equiv.coe_fn_mk]
        congr 1; funext k
        have hn : finProdFinEquiv (k, l) ∉ Finset.univ.filter (fun idx : Fin (p * q) =>
            (finProdFinEquiv.symm idx).2 ∈ lam) := fun h => hl ((hmem k l).mp h)
        simp only [hn, ↓reduceIte]
    · funext l
      by_cases hl : l ∈ lam
      · simp only [hl, ↓reduceIte, reblockEquiv, Equiv.coe_fn_mk]
        congr 1; funext k; simp only [(hmem k l).mpr hl, ↓reduceIte]
      · simp only [hl, ↓reduceIte, reblockEquiv, Equiv.coe_fn_mk]
        congr 1; funext k
        have hn : finProdFinEquiv (k, l) ∉ Finset.univ.filter (fun idx : Fin (p * q) =>
            (finProdFinEquiv.symm idx).2 ∈ lam) := fun h => hl ((hmem k l).mp h)
        simp only [hn, ↓reduceIte]
  obtain ⟨P, hP, hN⟩ := exists_ptRank_decomp N
  refine ptRank_le_of_decomp
    (fun t => (P t).submatrix (reblockEquiv p q n) (reblockEquiv p q n)) (fun t => ?_) ?_
  · obtain ⟨lam, hlam⟩ := hP t
    refine ⟨Finset.univ.filter fun idx : Fin (p * q) => (finProdFinEquiv.symm idx).2 ∈ lam, ?_⟩
    rw [hPT lam (P t), rank_submatrix_equiv, hlam]
  · ext i j; simp [hN, Matrix.sum_apply]

end CslibFrontier.Matrix
