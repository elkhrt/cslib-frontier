module
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Hom.PowersetCard
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Samuelson–Berkowitz Characteristic Polynomial and Univariate Full-Rank Criterion

Proves two algebraic foundations for parallel linear algebra over arbitrary commutative rings and
fields:

* **Samuelson–Berkowitz theorem** (`CslibFrontier.LinearAlgebra.berkowitz_charpoly_eq_prod`,
  `CslibFrontier.LinearAlgebra.berkowitz_det_eq_prod_entry`): over any commutative ring `R`, the
  reversed characteristic polynomial coefficients of an `m × m` matrix `A` appear as column `0` of
  the product of `m` padded `(m + 1) × (m + 1)` Toeplitz matrices whose entries are `1`, `-A k k`,
  and `-r_k M_k^e c_k`.
* **Univariate Cauchy–Binet full-rank criterion**
  (`CslibFrontier.LinearAlgebra.det_gramPoly_ne_zero_iff_rank_eq`,
  `CslibFrontier.LinearAlgebra.rank_eq_iff_exists_eval_binaryField_det_ne_zero`): over any field
  `F`, an `m × n` matrix `M` has full row rank `m` iff
  `det(M · diag(1, X, …, X^{n-1}) · Mᵀ) ∈ F[X]` is nonzero. Over `𝔽₂`, evaluating at all elements of
  `BinaryField d` (`2^d > m * n`) reduces full
  row-rank testing to checking whether some `m × m` matrix over `BinaryField d` has nonzero
  determinant.
-/

public section

namespace CslibFrontier.LinearAlgebra

open Finset Matrix Polynomial Cslib
open scoped BigOperators

/-! ### Part 1: Bordered determinant and adjugate of `X I - M` -/

section SamuelsonBerkowitz

variable {R : Type*} [CommRing R]

omit [CommRing R] in
/-- The permutation `(Fin.cycleRange j).symm` reorders columns of `M.updateCol j c` to match
`A.submatrix Fin.succ j.succ.succAbove`. -/
private theorem submatrix_succ_succAbove_eq_updateCol {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin n) :
    A.submatrix Fin.succ j.succ.succAbove =
      ((A.submatrix Fin.succ Fin.succ).updateCol j (fun i => A i.succ 0)).submatrix
        id (Fin.cycleRange j).symm := by
  have : NeZero n := ⟨Nat.ne_of_gt (Fin.pos j)⟩
  ext i k
  simp only [submatrix_apply, id_eq, updateCol_apply]
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : (Fin.cycleRange j).symm 0 = j := by
      rw [Equiv.symm_apply_eq]
      exact (Fin.cycleRange_self j).symm
    simp [h0]
  · have hpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
    have hne : (Fin.cycleRange j).symm k ≠ j := by
      intro h
      rw [Equiv.symm_apply_eq, Fin.cycleRange_self] at h
      exact hk0 h
    rw [ite_eq_right hne]
    by_cases hkj : k.val ≤ j.val
    · have hlt : (⟨k.val - 1, by omega⟩ : Fin n) < j := by
        rw [Fin.lt_def]; simp; omega
      have hkpos : 1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk0 (Fin.ext h)
      have hcy : (Fin.cycleRange j).symm k = ⟨k.val - 1, by omega⟩ := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        rw [Fin.coe_cycleRange_of_lt hlt]
        simp only
        omega
      rw [hcy]
      have hsa : j.succ.succAbove k = k.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Nat.lt_succ_of_le hkj)
      rw [hsa]
      congr 1
      apply Fin.ext
      dsimp only [Fin.val_castSucc, Fin.val_succ]
      omega
    · have hgt : j < k := Nat.lt_of_not_ge hkj
      have hcy : (Fin.cycleRange j).symm k = k := by
        rw [Equiv.symm_apply_eq]
        exact (Fin.cycleRange_of_gt hgt).symm
      rw [hcy]
      have hsa : j.succ.succAbove k = k.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Nat.succ_le_of_lt hgt)
      rw [hsa]

/-- Expanding `(M.updateCol j c).det` linearly in `c` via `M.adjugate`. -/
private theorem det_updateCol_eq_sum_adjugate {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (j : Fin n) (c : Fin n → R) :
    (M.updateCol j c).det = ∑ i : Fin n, c i * M.adjugate j i := by
  have hc : c = ∑ i : Fin n, c i • Pi.single (M := fun _ => R) i (1 : R) := by
    ext k
    simp [Pi.single_apply]
  have htr : (M.updateCol j c)ᵀ = Mᵀ.updateRow j c := by
    ext a b
    by_cases h : a = j
    · subst h; simp [Matrix.updateCol_self, Matrix.updateRow_self]
    · simp [Matrix.updateCol_ne h, Matrix.updateRow_ne h]
  have hsum_row : ∀ s : Finset (Fin n),
      (Mᵀ.updateRow j (∑ i ∈ s, c i • Pi.single (M := fun _ => R) i (1 : R))).det =
        ∑ i ∈ s, c i * M.adjugate j i := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero j (by simp [Matrix.updateRow_self])
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add, ih,
        Matrix.det_updateRow_smul, ← Matrix.adjugate_apply, ← Matrix.adjugate_transpose,
        Matrix.transpose_apply]
  rw [← Matrix.det_transpose, htr]
  conv_lhs => rw [hc]
  exact hsum_row Finset.univ

/-- **Bordered determinant expansion**: expanding `A : Matrix (Fin (n + 1)) (Fin (n + 1)) R`
along row `0` and column `0` expresses `A.det` in terms of `A 0 0`, the border vectors, and
the adjugate of the trailing `n × n` principal submatrix. -/
theorem det_succ_eq_sub_sum_adjugate {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    let M : Matrix (Fin n) (Fin n) R := A.submatrix Fin.succ Fin.succ
    A.det = A 0 0 * M.det -
      ∑ i : Fin n, ∑ j : Fin n, A 0 j.succ * M.adjugate j i * A i.succ 0 := by
  intro M
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ]
  have htail :
      ∑ j : Fin n, (-1 : R) ^ (j.val + 1) * A 0 j.succ *
          (A.submatrix Fin.succ j.succ.succAbove).det =
        -(∑ i : Fin n, ∑ j : Fin n, A 0 j.succ * M.adjugate j i * A i.succ 0) := by
    rw [Finset.sum_comm (s := (univ : Finset (Fin n))), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [submatrix_succ_succAbove_eq_updateCol A j, Matrix.det_permute',
      Equiv.Perm.sign_symm, Fin.sign_cycleRange, det_updateCol_eq_sum_adjugate]
    have hsign_coe : ((((-1 : ℤˣ) ^ j.val : ℤˣ) : ℤ) : R) = (-1 : R) ^ j.val := by
      simp
    rw [hsign_coe]
    have hsign : (-1 : R) ^ (j.val + 1) * (-1 : R) ^ j.val = -1 := by
      rw [pow_succ, mul_right_comm, ← mul_pow]
      norm_num
    rw [mul_assoc, mul_left_comm (A 0 j.succ), ← mul_assoc ((-1 : R) ^ (j.val + 1)),
      hsign, neg_one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [htail, sub_eq_add_neg]

/-- Left multiplication by `charmatrix M = X I - M` is injective on polynomial matrices over any
commutative ring. -/
private theorem eq_zero_of_charmatrix_mul_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    {H : Matrix (Fin n) (Fin n) R[X]} (hH : charmatrix M * H = 0) : H = 0 := by
  have hstep : ∀ k : ℕ, (∀ i j, (H i j).coeff (k + 1) = 0) → ∀ i j, (H i j).coeff k = 0 := by
    intro k hk i j
    have hij : (charmatrix M * H) i j = 0 := by rw [hH]; rfl
    have hcoeff := congrArg (fun p : R[X] => p.coeff (k + 1)) hij
    simp only [Matrix.mul_apply, charmatrix_apply, diagonal_apply, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
    have hsum0 : ∑ x : Fin n, M i x * (H x j).coeff (k + 1) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hk x j, mul_zero]
    rw [hsum0, sub_zero] at hcoeff
    exact hcoeff
  let D : ℕ := Finset.univ.sup fun p : Fin n × Fin n => (H p.1 p.2).natDegree + 1
  have htop : ∀ d, D ≤ d → ∀ i j, (H i j).coeff d = 0 := by
    intro d hd i j
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    have hle : (H i j).natDegree + 1 ≤ D :=
      Finset.le_sup (f := fun p : Fin n × Fin n => (H p.1 p.2).natDegree + 1)
        (Finset.mem_univ (i, j))
    omega
  have hdown : ∀ m : ℕ, ∀ i j, (H i j).coeff (D - m) = 0 := by
    intro m
    induction m with
    | zero => simpa using htop D le_rfl
    | succ m ih =>
      by_cases hm : m < D
      · have hEq : D - m = (D - (m + 1)) + 1 := by omega
        rw [hEq] at ih
        exact hstep (D - (m + 1)) ih
      · have h0 : D - (m + 1) = D - m := by omega
        rw [h0]
        exact ih
  apply Matrix.ext
  intro i j
  rw [Matrix.zero_apply]
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k < D
  · have hEq : D - (D - k) = k := by omega
    rw [← hEq]
    exact hdown (D - k) i j
  · exact htop k (by omega) i j

/-- Explicit polynomial expansion of `(charmatrix M).adjugate` in terms of the powers of `M` and
the coefficients of `M.charpoly`, proved via Cayley–Hamilton. -/
theorem adjugate_charmatrix_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (charmatrix M).adjugate =
      ∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n,
        (Polynomial.C (M.charpoly.coeff k) : R[X]) •
          ((Polynomial.X ^ d : R[X]) • (M ^ (k - 1 - d)).map Polynomial.C) := by
  nontriviality R
  set Q : Matrix (Fin n) (Fin n) R[X] :=
    ∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n,
      (Polynomial.C (M.charpoly.coeff k) : R[X]) •
        ((Polynomial.X ^ d : R[X]) • (M ^ (k - 1 - d)).map Polynomial.C)
  have hmul : charmatrix M * Q = Matrix.scalar (Fin n) M.charpoly := by
    have htele : ∀ k : ℕ,
        charmatrix M * (∑ d ∈ Finset.range k,
            (Polynomial.X ^ d : R[X]) • (M ^ (k - 1 - d)).map Polynomial.C) =
          (Polynomial.X ^ k : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) -
            (M ^ k).map Polynomial.C := by
      intro k
      rw [Matrix.mul_sum]
      have hterm : ∀ d ∈ Finset.range k,
          charmatrix M * ((Polynomial.X ^ d : R[X]) • (M ^ (k - 1 - d)).map Polynomial.C) =
            (Polynomial.X ^ (d + 1) : R[X]) • (M ^ (k - 1 - d)).map Polynomial.C -
              (Polynomial.X ^ d : R[X]) • (M ^ (k - d)).map Polynomial.C := by
        intro d hd
        have hdk : d < k := Finset.mem_range.mp hd
        have hexp : k - 1 - d + 1 = k - d := by omega
        apply Matrix.ext
        intro i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
          charmatrix_apply, Matrix.diagonal_apply, Matrix.map_apply, sub_mul, ite_mul, zero_mul,
          Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul,
          ← hexp, pow_succ', Matrix.mul_apply, map_sum, map_mul]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl hterm]
      have hsub := Finset.sum_range_sub'
        (fun d => (Polynomial.X ^ (k - d) : R[X]) • (M ^ d).map Polynomial.C) k
      have hrev :
          ∑ d ∈ Finset.range k,
              ((Polynomial.X ^ (d + 1) : R[X]) • (M ^ (k - 1 - d)).map Polynomial.C -
                (Polynomial.X ^ d : R[X]) • (M ^ (k - d)).map Polynomial.C) =
            ∑ d ∈ Finset.range k,
              ((Polynomial.X ^ (k - d) : R[X]) • (M ^ d).map Polynomial.C -
                (Polynomial.X ^ (k - (d + 1)) : R[X]) • (M ^ (d + 1)).map Polynomial.C) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdk : d < k := Finset.mem_range.mp hd
        have h1 : k - 1 - d + 1 = k - d := by omega
        have h2 : k - 1 - (k - 1 - d) = d := by omega
        have h3 : k - (k - 1 - d) = d + 1 := by omega
        have h4 : k - 1 - d = k - (d + 1) := by omega
        rw [h1, h2, h3, ← h4]
      rw [hrev, hsub]
      simp [Matrix.map_one]
    have hswap :
        Q = ∑ k ∈ Finset.range (n + 1), (Polynomial.C (M.charpoly.coeff k) : R[X]) •
          ∑ d ∈ Finset.range k,
            (Polynomial.X ^ d : R[X]) • (M ^ (k - 1 - d)).map Polynomial.C := by
      simp only [Q, Finset.smul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega
      · intro p₁ _ p₂ _ h
        cases p₁; cases p₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega,
          rfl⟩
      · intro _ _; rfl
    rw [hswap, Matrix.mul_sum]
    have hterm2 : ∀ k ∈ Finset.range (n + 1),
        charmatrix M * ((Polynomial.C (M.charpoly.coeff k) : R[X]) •
            ∑ d ∈ Finset.range k,
              (Polynomial.X ^ d : R[X]) • (M ^ (k - 1 - d)).map Polynomial.C) =
          (Polynomial.C (M.charpoly.coeff k) : R[X]) •
            ((Polynomial.X ^ k : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) -
              (M ^ k).map Polynomial.C) := by
      intro k _
      rw [Matrix.mul_smul, htele k]
    rw [Finset.sum_congr rfl hterm2]
    simp only [smul_sub, Finset.sum_sub_distrib]
    have hdeg : M.charpoly.natDegree = n := by simp [Matrix.charpoly_natDegree_eq_dim]
    have h1 :
        ∑ k ∈ Finset.range (n + 1),
            (Polynomial.C (M.charpoly.coeff k) : R[X]) •
              ((Polynomial.X ^ k : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X])) =
          Matrix.scalar (Fin n) M.charpoly := by
      have hpoly : M.charpoly = ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (M.charpoly.coeff k) * Polynomial.X ^ k := by
        have h := M.charpoly.as_sum_range_C_mul_X_pow
        rwa [hdeg] at h
      rw [hpoly, map_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      apply Matrix.ext
      intro i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, hkn]
    have h2 :
        ∑ k ∈ Finset.range (n + 1),
            (Polynomial.C (M.charpoly.coeff k) : R[X]) • (M ^ k).map Polynomial.C = 0 := by
      have hch : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
      have hsum_aeval :
          Polynomial.aeval M M.charpoly =
            ∑ k ∈ Finset.range (n + 1), M.charpoly.coeff k • M ^ k := by
        rw [Polynomial.aeval_eq_sum_range' (by omega : M.charpoly.natDegree < n + 1)]
      rw [hsum_aeval] at hch
      apply Matrix.ext
      intro i j
      have hij : (∑ k ∈ Finset.range (n + 1), M.charpoly.coeff k • M ^ k) i j = 0 := by
        rw [hch]; rfl
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Matrix.zero_apply] at hij ⊢
      simp only [← map_mul, ← map_sum, hij, map_zero]
    rw [h1, h2, sub_zero]
  have hscalar :
      Matrix.scalar (Fin n) M.charpoly = M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X]) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  have hdiff : charmatrix M * (Q - (charmatrix M).adjugate) = 0 := by
    rw [Matrix.mul_sub, hmul, hscalar, Matrix.mul_adjugate, Matrix.charpoly, sub_self]
  exact (sub_eq_zero.mp (eq_zero_of_charmatrix_mul_eq_zero M hdiff)).symm

/-! ### Part 2: Padded Berkowitz Toeplitz matrices and product identity -/

/-- The `m × m` matrix obtained from `A` by zeroing out all rows and columns with index `≤ k`. -/
def berkowitzTail {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k : Fin m) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun u v => if k < u ∧ k < v then A u v else 0

/-- Entry formula for `berkowitzTail`. -/
theorem berkowitzTail_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k u v : Fin m) :
    berkowitzTail A k u v = if k < u ∧ k < v then A u v else 0 := by
  rfl

/-- The `k`-th border row of `A`, restricted to indices `> k`. -/
def berkowitzRow {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k : Fin m) : Fin m → R :=
  fun u => if k < u then A k u else 0

/-- Entry formula for `berkowitzRow`. -/
theorem berkowitzRow_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k u : Fin m) :
    berkowitzRow A k u = if k < u then A k u else 0 := by
  rfl

/-- The `k`-th border column of `A`, restricted to indices `> k`. -/
def berkowitzCol {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k : Fin m) : Fin m → R :=
  fun v => if k < v then A v k else 0

/-- Entry formula for `berkowitzCol`. -/
theorem berkowitzCol_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k v : Fin m) :
    berkowitzCol A k v = if k < v then A v k else 0 := by
  rfl

/-- The Berkowitz scalar entry `r_k · M_k^e · c_k` computed in fixed `m × m` padded coordinates. -/
def berkowitzTerm {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k : Fin m) (e : ℕ) : R :=
  ∑ u : Fin m, ∑ v : Fin m, berkowitzRow A k u * (berkowitzTail A k ^ e) u v * berkowitzCol A k v

/-- Expansion of `berkowitzTerm` as a double sum over `Fin m`. -/
theorem berkowitzTerm_eq_sum {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k : Fin m) (e : ℕ) :
    berkowitzTerm A k e =
      ∑ u : Fin m, ∑ v : Fin m,
        berkowitzRow A k u * (berkowitzTail A k ^ e) u v * berkowitzCol A k v := by
  rfl

/-- The `k`-th Berkowitz Toeplitz matrix, embedded in the top-left `(m + 1 - k) × (m - k)` block
of an `(m + 1) × (m + 1)` matrix and padded with zeros outside. -/
def berkowitzToeplitz {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k : Fin m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if i.val ≤ m - k.val ∧ j.val < m - k.val then
      if i.val = j.val then 1
      else if i.val = j.val + 1 then -A k k
      else if j.val + 2 ≤ i.val then -berkowitzTerm A k (i.val - j.val - 2)
      else 0
    else 0

/-- Entry formula for `berkowitzToeplitz`. -/
theorem berkowitzToeplitz_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (k : Fin m)
    (i j : Fin (m + 1)) :
    berkowitzToeplitz A k i j =
      if i.val ≤ m - k.val ∧ j.val < m - k.val then
        if i.val = j.val then 1
        else if i.val = j.val + 1 then -A k k
        else if j.val + 2 ≤ i.val then -berkowitzTerm A k (i.val - j.val - 2)
        else 0
      else 0 := by
  rfl

/-- Reversed characteristic polynomial coefficient vector of `A`, padded with zeros beyond `n`. -/
noncomputable def charpolyRevVec {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (r : ℕ) : R :=
  if r ≤ n then A.charpoly.coeff (n - r) else 0

/-- Coefficient of `X^k` in `X * p` written as a conditional. -/
private theorem coeff_X_mul_ite (p : R[X]) (k : ℕ) :
    (Polynomial.X * p).coeff k = if k = 0 then 0 else p.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp

/-- Powers of `berkowitzTail A 0` agree with powers of `A.submatrix Fin.succ Fin.succ` on
successor indices. -/
private theorem berkowitzTail_zero_pow_succ {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (e : ℕ) (u v : Fin n) :
    (berkowitzTail A 0 ^ e) u.succ v.succ = ((A.submatrix Fin.succ Fin.succ) ^ e) u v := by
  induction e generalizing u v with
  | zero =>
    simp [Matrix.one_apply]
  | succ e ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : (berkowitzTail A 0 ^ e) u.succ 0 * berkowitzTail A 0 0 v.succ = 0 := by
      simp [berkowitzTail]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih u w]
    simp [berkowitzTail, Fin.succ_pos]

/-- `berkowitzTerm A 0 e` equals the quadratic form `r_0 · M^e · c_0` of the trailing `n × n`
submatrix `M = A.submatrix Fin.succ Fin.succ`. -/
private theorem berkowitzTerm_zero_eq {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (e : ℕ) :
    berkowitzTerm A 0 e =
      ∑ u : Fin n, ∑ v : Fin n,
        A 0 u.succ * ((A.submatrix Fin.succ Fin.succ) ^ e) u v * A v.succ 0 := by
  rw [berkowitzTerm, Fin.sum_univ_succ]
  have hu0 :
      ∑ v : Fin (n + 1), berkowitzRow A 0 0 * (berkowitzTail A 0 ^ e) 0 v *
          berkowitzCol A 0 v = 0 :=
    Finset.sum_eq_zero fun v _ => by simp [berkowitzRow]
  rw [hu0, zero_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fin.sum_univ_succ]
  have hv0 :
      berkowitzRow A 0 u.succ * (berkowitzTail A 0 ^ e) u.succ 0 * berkowitzCol A 0 0 = 0 := by
    simp [berkowitzCol]
  rw [hv0, zero_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [berkowitzTail_zero_pow_succ]
  simp [berkowitzRow, berkowitzCol, Fin.succ_pos]

/-- Single-step Samuelson–Berkowitz recurrence: multiplying `berkowitzToeplitz A 0` by the
reversed characteristic polynomial vector of `M = A.submatrix Fin.succ Fin.succ` produces the
reversed characteristic polynomial vector of `A`. -/
private theorem berkowitz_step {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 2)) :
    charpolyRevVec A i.val =
      ∑ j : Fin (n + 2), berkowitzToeplitz A 0 i j *
        charpolyRevVec (A.submatrix Fin.succ Fin.succ) j.val := by
  nontriviality R
  set M : Matrix (Fin n) (Fin n) R := A.submatrix Fin.succ Fin.succ
  have hchar :
      A.charpoly =
        (Polynomial.X - Polynomial.C (A 0 0)) * M.charpoly -
          ∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n,
            Polynomial.C (M.charpoly.coeff k * berkowitzTerm A 0 (k - 1 - d)) *
              Polynomial.X ^ d := by
    have hdet := det_succ_eq_sub_sum_adjugate (charmatrix A)
    have hsub : (charmatrix A).submatrix Fin.succ Fin.succ = charmatrix M := by
      ext u v
      simp [M, charmatrix_apply, Matrix.diagonal_apply]
    have h00 : charmatrix A 0 0 = Polynomial.X - Polynomial.C (A 0 0) := by
      simp
    have h0j : ∀ j : Fin n, charmatrix A 0 j.succ = -Polynomial.C (A 0 j.succ) := fun j => by
      simp [(Fin.succ_ne_zero j).symm]
    have hi0 : ∀ i : Fin n, charmatrix A i.succ 0 = -Polynomial.C (A i.succ 0) := fun i => by
      simp [Fin.succ_ne_zero i]
    change (charmatrix A).det = _
    rw [hdet, hsub, h00]
    simp only [h0j, hi0, neg_mul, mul_neg, neg_neg, adjugate_charmatrix_eq]
    congr 1
    let term (v u : Fin n) (d k : ℕ) : R[X] :=
      Polynomial.C (A 0 u.succ) *
        (Polynomial.C (M.charpoly.coeff k) *
          (Polynomial.X ^ d * Polynomial.C ((M ^ (k - 1 - d)) u v))) *
        Polynomial.C (A v.succ 0)
    have hlhs :
        ∑ v : Fin n, ∑ u : Fin n,
            Polynomial.C (A 0 u.succ) *
              (∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n,
                (Polynomial.C (M.charpoly.coeff k) : R[X]) •
                  ((Polynomial.X ^ d : R[X]) • (M ^ (k - 1 - d)).map Polynomial.C)) u v *
              Polynomial.C (A v.succ 0) =
          ∑ v : Fin n, ∑ u : Fin n, ∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n,
            term v u d k := by
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul, term]
    have hrhs :
        ∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n,
            Polynomial.C (M.charpoly.coeff k * berkowitzTerm A 0 (k - 1 - d)) * Polynomial.X ^ d =
          ∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n, ∑ v : Fin n, ∑ u : Fin n,
            term v u d k := by
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
      rw [berkowitzTerm_zero_eq, Finset.sum_comm]
      simp only [Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, term]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hlhs, hrhs]
    calc ∑ v : Fin n, ∑ u : Fin n, ∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n, term v u d k
        = ∑ v : Fin n, ∑ d ∈ Finset.range n, ∑ u : Fin n, ∑ k ∈ Finset.Icc (d + 1) n,
            term v u d k := Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ d ∈ Finset.range n, ∑ v : Fin n, ∑ u : Fin n, ∑ k ∈ Finset.Icc (d + 1) n,
            term v u d k := Finset.sum_comm
      _ = ∑ d ∈ Finset.range n, ∑ v : Fin n, ∑ k ∈ Finset.Icc (d + 1) n, ∑ u : Fin n,
            term v u d k := Finset.sum_congr rfl fun d _ =>
              Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n, ∑ v : Fin n, ∑ u : Fin n,
            term v u d k := Finset.sum_congr rfl fun d _ => Finset.sum_comm
  have hdegM : M.charpoly.natDegree = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hi_le : i.val ≤ n + 1 := Nat.le_of_lt_succ i.isLt
  have hcoeff_lhs :
      charpolyRevVec A i.val =
        (if i.val ≤ n then M.charpoly.coeff (n - i.val) else 0) -
          (if 1 ≤ i.val then A 0 0 * M.charpoly.coeff (n + 1 - i.val) else 0) -
          ∑ j ∈ Finset.range (i.val - 1),
            berkowitzTerm A 0 (i.val - j - 2) * M.charpoly.coeff (n - j) := by
    rw [charpolyRevVec, ite_eq_left hi_le, hchar, Polynomial.coeff_sub, sub_mul,
      Polynomial.coeff_sub, coeff_X_mul_ite, Polynomial.coeff_C_mul]
    have h1 :
        (if n + 1 - i.val = 0 then (0 : R) else M.charpoly.coeff (n + 1 - i.val - 1)) =
          if i.val ≤ n then M.charpoly.coeff (n - i.val) else 0 := by
      by_cases h : i.val ≤ n
      · rw [ite_eq_left h, ite_eq_right (by omega)]
        congr 1; omega
      · rw [ite_eq_right h, ite_eq_left (by omega)]
    have h2 :
        A 0 0 * M.charpoly.coeff (n + 1 - i.val) =
          if 1 ≤ i.val then A 0 0 * M.charpoly.coeff (n + 1 - i.val) else 0 := by
      by_cases h : 1 ≤ i.val
      · rw [ite_eq_left h]
      · have hi0 : i.val = 0 := by omega
        rw [ite_eq_right h, hi0, Nat.sub_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : M.charpoly.natDegree < n + 1),
          mul_zero]
    have h3 :
        (∑ d ∈ Finset.range n, ∑ k ∈ Finset.Icc (d + 1) n,
            Polynomial.C (M.charpoly.coeff k * berkowitzTerm A 0 (k - 1 - d)) *
              Polynomial.X ^ d).coeff (n + 1 - i.val) =
          ∑ j ∈ Finset.range (i.val - 1),
            berkowitzTerm A 0 (i.val - j - 2) * M.charpoly.coeff (n - j) := by
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hlt : n + 1 - i.val < n
      · rw [Finset.sum_eq_single (n + 1 - i.val)]
        · simp only [↓reduceIte]
          refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
            omega
          · intro k₁ hk₁ k₂ hk₂ h
            simp only [Finset.mem_Icc] at hk₁ hk₂
            omega
          · intro j hj
            simp only [Finset.mem_range] at hj
            exact ⟨n - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            have he1 : n - (n - k) = k := by omega
            have he2 : i.val - (n - k) - 2 = k - 1 - (n + 1 - i.val) := by omega
            rw [he1, he2, mul_comm]
        · intro d _ hd
          exact Finset.sum_eq_zero fun k _ => ite_eq_right (Ne.symm hd)
        · intro hmem
          exact absurd (Finset.mem_range.mpr hlt) hmem
      · have hr : Finset.range (i.val - 1) = ∅ := by
          rw [show i.val - 1 = 0 by omega, Finset.range_zero]
        rw [hr, Finset.sum_empty]
        refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun k _ => ?_
        have hdlt : d < n := Finset.mem_range.mp hd
        exact ite_eq_right (by omega)
    conv_lhs => rw [h1, h2, h3]
  rw [hcoeff_lhs]
  have htsum :
      ∑ j : Fin (n + 2), berkowitzToeplitz A 0 i j * charpolyRevVec M j.val =
        ∑ j ∈ Finset.range (n + 1),
          (if i.val = j then 1
            else if i.val = j + 1 then -A 0 0
            else if j + 2 ≤ i.val then -berkowitzTerm A 0 (i.val - j - 2)
            else 0) * M.charpoly.coeff (n - j) := by
    rw [Fin.sum_univ_castSucc]
    have hlast :
        berkowitzToeplitz A 0 i (Fin.last (n + 1)) * charpolyRevVec M (Fin.last (n + 1)).val =
          0 := by
      simp [berkowitzToeplitz]
    rw [hlast, add_zero]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [berkowitzToeplitz, charpolyRevVec, Matrix.of_apply, Fin.val_zero, Nat.sub_zero,
      Fin.val_castSucc]
    rw [ite_eq_left ⟨hi_le, j.isLt⟩, ite_eq_left (Nat.le_of_lt_succ j.isLt)]
  rw [htsum]
  have hsplit : ∀ j ∈ Finset.range (n + 1),
      (if i.val = j then 1
        else if i.val = j + 1 then -A 0 0
        else if j + 2 ≤ i.val then -berkowitzTerm A 0 (i.val - j - 2)
        else 0) * M.charpoly.coeff (n - j) =
      (if i.val = j then M.charpoly.coeff (n - j) else 0) -
        (if i.val = j + 1 then A 0 0 * M.charpoly.coeff (n - j) else 0) -
        (if j + 2 ≤ i.val then berkowitzTerm A 0 (i.val - j - 2) * M.charpoly.coeff (n - j)
          else 0) := by
    intro j _
    by_cases h1 : i.val = j
    · simp [h1]
    · by_cases h2 : i.val = j + 1
      · simp [h2]
      · by_cases h3 : j + 2 ≤ i.val
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · by_cases h : i.val ≤ n
      · rw [ite_eq_left h, Finset.sum_eq_single i.val]
        · simp
        · intro j _ hj; exact ite_eq_right (Ne.symm hj)
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right h]
        exact (Finset.sum_eq_zero fun j hj =>
          ite_eq_right (by have := Finset.mem_range.mp hj; omega)).symm
    · by_cases h : 1 ≤ i.val
      · rw [ite_eq_left h, Finset.sum_eq_single (i.val - 1)]
        · rw [ite_eq_left (by omega)]
          congr 2; omega
        · intro j _ hj; exact ite_eq_right (by omega)
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right h]
        exact (Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)).symm
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega

/-- Shifting `berkowitzToeplitz` to a trailing submatrix embeds cleanly into the top-left corner. -/
private theorem berkowitzToeplitz_succ_eq {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin n) (i j : Fin (n + 2)) :
    berkowitzToeplitz A k.succ i j =
      if hi : i.val < n + 1 then
        if hj : j.val < n + 1 then
          berkowitzToeplitz (A.submatrix Fin.succ Fin.succ) k ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else 0
      else 0 := by
  have hterm : ∀ e, berkowitzTerm A k.succ e =
      berkowitzTerm (A.submatrix Fin.succ Fin.succ) k e := by
    intro e
    have hpow : ∀ u v : Fin n,
        (berkowitzTail A k.succ ^ e) u.succ v.succ =
          (berkowitzTail (A.submatrix Fin.succ Fin.succ) k ^ e) u v := by
      induction e with
      | zero => intro u v; simp [Matrix.one_apply]
      | succ e ih =>
        intro u v
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ]
        have h0 : (berkowitzTail A k.succ ^ e) u.succ 0 * berkowitzTail A k.succ 0 v.succ = 0 := by
          simp [berkowitzTail]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [ih u w]
        simp [berkowitzTail]
    rw [berkowitzTerm, Fin.sum_univ_succ]
    have hu0 :
        ∑ v : Fin (n + 1), berkowitzRow A k.succ 0 * (berkowitzTail A k.succ ^ e) 0 v *
            berkowitzCol A k.succ v = 0 :=
      Finset.sum_eq_zero fun v _ => by simp [berkowitzRow]
    rw [hu0, zero_add, berkowitzTerm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.sum_univ_succ]
    have hv0 :
        berkowitzRow A k.succ u.succ * (berkowitzTail A k.succ ^ e) u.succ 0 *
            berkowitzCol A k.succ 0 = 0 := by
      simp [berkowitzCol]
    rw [hv0, zero_add]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hpow u v]
    simp [berkowitzRow, berkowitzCol]
  simp only [berkowitzToeplitz, Matrix.of_apply, Fin.val_succ, Nat.succ_sub_succ_eq_sub, hterm,
    Matrix.submatrix_apply]
  by_cases hi : i.val < n + 1
  · by_cases hj : j.val < n + 1
    · rw [dite_eq_left hi, dite_eq_left hj]
    · rw [dite_eq_left hi, dite_eq_right hj, ite_eq_right (by omega)]
  · rw [dite_eq_right hi, ite_eq_right (by omega)]

/-- **Samuelson–Berkowitz theorem** over any commutative ring `R`: column `0` of the product
`T₀ · T₁ · … · T_{m-1}` of the `m` padded `(m + 1) × (m + 1)` Berkowitz Toeplitz matrices holds
the reversed coefficients of `A.charpoly`. -/
theorem berkowitz_charpoly_eq_prod :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) R) (i : Fin (m + 1)),
      (List.ofFn (berkowitzToeplitz A)).prod i 0 = A.charpoly.coeff (m - i.val)
  | 0, A, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp [Matrix.charpoly_isEmpty]
  | n + 1, A, i => by
    set M : Matrix (Fin n) (Fin n) R := A.submatrix Fin.succ Fin.succ
    have hlift : ∀ (l : List (Fin n)) (j : Fin (n + 2)),
        (l.map fun k => berkowitzToeplitz A k.succ).prod j 0 =
          if hj : j.val < n + 1 then (l.map (berkowitzToeplitz M)).prod ⟨j.val, hj⟩ 0 else 0 := by
      intro l
      induction l with
      | nil =>
        intro j
        simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
        by_cases hj : j.val < n + 1
        · rw [dite_eq_left hj]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · have hne : (⟨j.val, hj⟩ : Fin (n + 1)) ≠ 0 := fun h =>
              hj0 (Fin.ext (by simpa using congrArg Fin.val h))
            simp [hj0, hne]
        · rw [dite_eq_right hj, ite_eq_right (fun h => by subst h; simp at hj)]
      | cons k ks ih =>
        intro j
        simp only [List.map_cons, List.prod_cons, Matrix.mul_apply]
        by_cases hj : j.val < n + 1
        · rw [dite_eq_left hj, Fin.sum_univ_castSucc]
          have hlast :
              berkowitzToeplitz A k.succ j (Fin.last (n + 1)) *
                (ks.map fun r => berkowitzToeplitz A r.succ).prod (Fin.last (n + 1)) 0 = 0 := by
            rw [berkowitzToeplitz_succ_eq, dite_eq_left hj, dite_eq_right (by simp), zero_mul]
          rw [hlast, add_zero]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [berkowitzToeplitz_succ_eq, dite_eq_left hj, ih r.castSucc]
          simp only [Fin.val_castSucc, r.isLt, dite_true, Fin.eta]
          rfl
        · rw [dite_eq_right hj]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [berkowitzToeplitz_succ_eq, dite_eq_right hj, zero_mul]
    have hstep := berkowitz_step A i
    rw [charpolyRevVec, ite_eq_left (Nat.le_of_lt_succ i.isLt)] at hstep
    rw [hstep, List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hmap : List.ofFn (fun k : Fin n => berkowitzToeplitz A k.succ) =
        (List.finRange n).map fun k => berkowitzToeplitz A k.succ := by
      rw [← List.ofFn_eq_map]
    have hmapM : List.ofFn (berkowitzToeplitz M) =
        (List.finRange n).map (berkowitzToeplitz M) := by
      rw [← List.ofFn_eq_map]
    rw [hmap, hlift (List.finRange n) j, ← hmapM, charpolyRevVec]
    by_cases hj : j.val < n + 1
    · rw [dite_eq_left hj, ite_eq_left (Nat.le_of_lt_succ hj)]
      exact berkowitz_charpoly_eq_prod M ⟨j.val, hj⟩
    · rw [dite_eq_right hj, ite_eq_right (by omega)]

/-- **Samuelson–Berkowitz determinant formula**: entry `(m, 0)` of the Berkowitz product equals
`(-1)^m * A.det`. -/
theorem berkowitz_det_eq_prod_entry {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    (List.ofFn (berkowitzToeplitz A)).prod (Fin.last m) 0 = (-1) ^ m * A.det := by
  rw [berkowitz_charpoly_eq_prod, Fin.val_last, Nat.sub_self]
  have h := Matrix.det_eq_sign_charpoly_coeff A
  simp only [Fintype.card_fin] at h
  rw [h, ← mul_assoc, ← mul_pow]
  norm_num

/-- Over a ring of characteristic `2`, entry `(m, 0)` of the Berkowitz product equals `A.det`. -/
theorem berkowitz_det_eq_prod_entry_charTwo [CharP R 2] {m : ℕ} (A : Matrix (Fin m) (Fin m) R) :
    (List.ofFn (berkowitzToeplitz A)).prod (Fin.last m) 0 = A.det := by
  rw [berkowitz_det_eq_prod_entry]
  have hneg1 : (-1 : R) = 1 := by
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have h11 : (1 : R) + 1 = 0 := by
      rw [← two_mul, mul_one]
      exact h2
    exact neg_eq_iff_add_eq_zero.mpr h11
  rw [hneg1, one_pow, one_mul]

end SamuelsonBerkowitz

/-! ### Part 3: Univariate polynomial full-rank criterion over any field -/

section UnivariateFullRank

variable {F : Type*} [Field F]

/-- The univariate polynomial Gram matrix `M · diag(1, X, …, X^{n-1}) · Mᵀ ∈ M_{m×m}(F[X])`. -/
noncomputable def gramPoly {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin m) F[X] :=
  M.map Polynomial.C * Matrix.diagonal (fun j : Fin n => Polynomial.X ^ (j : ℕ)) *
    (M.map Polynomial.C)ᵀ

/-- Cauchy–Binet expansion of `det(gramPoly M)` as a sum of squared `m × m` minors weighted by
`X^{∑_{j ∈ S} j}`. -/
theorem det_gramPoly_eq_sum {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    (gramPoly M).det =
      ∑ s : Set.powersetCard (Fin n) m,
        Polynomial.C ((M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ^ 2) *
          Polynomial.X ^ (∑ i : Fin m, (Set.powersetCard.ofFinEmbEquiv.symm s i : ℕ)) := by
  rw [gramPoly, Matrix.mul_assoc, Matrix.det_mul_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun s _ => ?_
  set f : Fin m ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm s
  have hleft : ((M.map Polynomial.C).submatrix id f).det =
      Polynomial.C (M.submatrix id f).det := by
    have hEq : (M.map Polynomial.C).submatrix id f = Polynomial.C.mapMatrix (M.submatrix id f) :=
      rfl
    rw [hEq, ← RingHom.map_det]
  have hright :
      ((Matrix.diagonal (fun j : Fin n => Polynomial.X ^ (j : ℕ)) *
          (M.map Polynomial.C)ᵀ).submatrix f id).det =
        Polynomial.X ^ (∑ i : Fin m, (f i : ℕ)) * Polynomial.C (M.submatrix id f).det := by
    have hmat :
        (Matrix.diagonal (fun j : Fin n => Polynomial.X ^ (j : ℕ)) *
            (M.map Polynomial.C)ᵀ).submatrix f id =
          Matrix.diagonal (fun i : Fin m => Polynomial.X ^ (f i : ℕ)) *
            (Polynomial.C.mapMatrix (M.submatrix id f))ᵀ := by
      ext i j
      simp [Matrix.diagonal_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, ← RingHom.map_det,
      Finset.prod_pow_eq_pow_sum]
  rw [hleft, hright, map_pow, sq]
  ring

/-- Degree bound for `det(gramPoly M)`: every exponent `∑_{i < m} f i` is at most `m * n`, so
`(gramPoly M).det.natDegree ≤ m * n`. -/
theorem natDegree_det_gramPoly_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    (gramPoly M).det.natDegree ≤ m * n := by
  rw [det_gramPoly_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_X_pow_le _).trans ?_
  calc ∑ i : Fin m, (Set.powersetCard.ofFinEmbEquiv.symm s i : ℕ)
      ≤ ∑ _i : Fin m, n := Finset.sum_le_sum fun i _ =>
        Nat.le_of_lt (Set.powersetCard.ofFinEmbEquiv.symm s i).isLt
    _ = m * n := by simp

/-- Helper: a square matrix over a field has nonzero determinant iff its columns are linearly
independent. -/
private theorem det_ne_zero_iff_col_linearIndependent {m : ℕ} (A : Matrix (Fin m) (Fin m) F) :
    A.det ≠ 0 ↔ LinearIndependent F A.col := by
  constructor
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmv : A.mulVec c = 0 := by
      ext r
      have hr := congrFun hc r
      simpa [Matrix.mulVec, dotProduct, mul_comm, Matrix.col_apply] using hr
    have hadj : (A.adjugate * A).mulVec c = 0 := by
      rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left hdet
  · intro hli
    have hinj : Function.Injective A.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hsum : ∑ i : Fin m, c i • A.col i = 0 := by
        ext r
        have hr := congrFun hc r
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm, Matrix.col_apply]
          using hr
      funext i
      exact Fintype.linearIndependent_iff.mp hli c hsum i
    have hbij : Function.Bijective A.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : (Fin m → F) ≃ₗ[F] (Fin m → F) := LinearEquiv.ofBijective A.mulVecLin hbij
    let B : Matrix (Fin m) (Fin m) F := LinearMap.toMatrix' e.symm.toLinearMap
    have hAB : A * B = 1 := by
      ext r c
      have h1 := congrFun (e.apply_symm_apply (Pi.single c (1 : F))) r
      have hB : e.symm (Pi.single c (1 : F)) = B.col c := by
        ext k
        simp [B, LinearMap.toMatrix'_apply]
      simpa [e, hB, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
        eq_comm] using h1
    intro h0
    have hdet1 : (A * B).det = 1 := by rw [hAB, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at hdet1
    exact zero_ne_one hdet1

/-- Helper: a `Fin m × Fin m` submatrix of `M` is nonsingular iff the selected columns of `M` are
linearly independent. -/
private theorem det_submatrix_ne_zero_iff_linearIndependent {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) (f : Fin m → Fin n) :
    (M.submatrix id f).det ≠ 0 ↔ LinearIndependent F (fun i : Fin m => M.col (f i)) :=
  det_ne_zero_iff_col_linearIndependent (M.submatrix id f)

/-- Helper: strict matroid basis exchange — if `M` has full row rank `m`, then the minimum-weight
`m`-element basis of columns of `M` is strictly unique. -/
private theorem exists_unique_min_weight_basis {m n : ℕ} (M : Matrix (Fin m) (Fin n) F)
    (hfull : M.rank = m) :
    ∃ s₀ : Set.powersetCard (Fin n) m,
      (M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s₀)).det ≠ 0 ∧
      ∀ s : Set.powersetCard (Fin n) m,
        (M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ≠ 0 →
        s ≠ s₀ →
        ∑ i : Fin m, (Set.powersetCard.ofFinEmbEquiv.symm s₀ i : ℕ) <
          ∑ i : Fin m, (Set.powersetCard.ofFinEmbEquiv.symm s i : ℕ) := by
  classical
  have hspan : Submodule.span F (Set.range M.col) = ⊤ := by
    have hrange : LinearMap.range M.mulVecLin = Submodule.span F (Set.range M.col) := by
      rw [Matrix.range_mulVecLin]
    have hfr : Module.finrank F (LinearMap.range M.mulVecLin) = m := by
      simpa [Matrix.rank] using hfull
    rw [← hrange]
    exact Submodule.eq_top_of_finrank_eq (by simpa using hfr)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent F (Set.range M.col)
  have ht_top : Submodule.span F t = ⊤ := ht_span.trans hspan
  let b : Module.Basis t F (Fin m → F) := Module.Basis.mk ht_li (by simp [ht_top])
  have ht_fin : t.Finite := (Set.finite_range M.col).subset ht_sub
  have : Finite t := ht_fin.to_subtype
  let _ : Fintype t := Fintype.ofFinite t
  have ht_card : Fintype.card t = m := by
    have h := Module.finrank_eq_card_basis b
    simp only [Module.finrank_fin_fun] at h
    exact h.symm
  have hcol_ex : ∀ v : t, ∃ j : Fin n, M.col j = v.1 := fun v => ht_sub v.2
  choose idx hidx using hcol_ex
  have hidx_inj : Function.Injective idx := by
    intro v₁ v₂ heq
    apply Subtype.ext
    rw [← hidx v₁, ← hidx v₂, heq]
  let S_init : Finset (Fin n) := Finset.univ.image idx
  have hS_init_card : S_init.card = m := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, ht_card]
  have hS_init_li : LinearIndependent F (fun j : S_init => M.col j.1) := by
    let hequiv : t ≃ S_init :=
      Equiv.ofBijective (fun v => ⟨idx v, Finset.mem_image_of_mem idx (Finset.mem_univ v)⟩)
        ⟨fun v₁ v₂ h => hidx_inj (congrArg Subtype.val h),
         fun ⟨j, hj⟩ => by
           obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hj
           exact ⟨v, rfl⟩⟩
    have hli' : LinearIndependent F (fun v : t => M.col (idx v)) := by
      convert ht_li using 1
      funext v; exact hidx v
    exact (linearIndependent_equiv' hequiv (by funext v; rfl)).mp hli'
  have hweight : ∀ s : Set.powersetCard (Fin n) m,
      ∑ i : Fin m, (Set.powersetCard.ofFinEmbEquiv.symm s i : ℕ) =
        ∑ j ∈ s.val, (j : ℕ) := fun s => by
    set f := Set.powersetCard.ofFinEmbEquiv.symm s
    have himg : Finset.univ.image (fun i : Fin m => f i) = s.val := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j
    rw [← himg, Finset.sum_image (fun a _ b _ h => f.injective h)]
  let good : Finset (Set.powersetCard (Fin n) m) :=
    Finset.univ.filter fun s => (M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det ≠ 0
  have hgood_ne : good.Nonempty := by
    let s_init : Set.powersetCard (Fin n) m := ⟨S_init, hS_init_card⟩
    refine ⟨s_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [det_submatrix_ne_zero_iff_linearIndependent]
    set f := Set.powersetCard.ofFinEmbEquiv.symm s_init
    have hmem : ∀ i : Fin m, f i ∈ S_init := fun i =>
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s_init (f i)).mp ⟨i, rfl⟩
    exact hS_init_li.comp (fun i : Fin m => ⟨f i, hmem i⟩)
      (fun i₁ i₂ h => f.injective (congrArg Subtype.val h))
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
    Finset.exists_min_image good (fun s => ∑ j ∈ s.val, (j : ℕ)) hgood_ne
  refine ⟨s₀, (Finset.mem_filter.mp hs₀_mem).2, fun s hs hne => ?_⟩
  rw [hweight s₀, hweight s]
  have hle : ∑ j ∈ s₀.val, (j : ℕ) ≤ ∑ j ∈ s.val, (j : ℕ) :=
    hs₀_min s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  refine lt_of_le_of_ne hle fun heq_w => ?_
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm : m = 0 := by omega
    apply hne
    apply Subtype.ext
    have h1 : s.val = ∅ := Finset.card_eq_zero.mp (s.prop.trans hm)
    have h2 : s₀.val = ∅ := Finset.card_eq_zero.mp (s₀.prop.trans hm)
    rw [h1, h2]
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hsd_ne : (symmDiff s₀.val s.val).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ← Finset.bot_eq_empty, ne_eq, symmDiff_eq_bot]
    intro h
    exact hne (Subtype.ext h.symm)
  let a : Fin n := (symmDiff s₀.val s.val).min' hsd_ne
  have ha_mem : a ∈ symmDiff s₀.val s.val := Finset.min'_mem _ hsd_ne
  have hexchange : ∀ (sA sB : Set.powersetCard (Fin n) m),
      (M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm sA)).det ≠ 0 →
      (M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm sB)).det ≠ 0 →
      ∀ u ∈ sA.val \ sB.val,
        ∃ v ∈ sB.val \ sA.val,
          ∃ sB' : Set.powersetCard (Fin n) m,
            sB'.val = insert u (sB.val.erase v) ∧
            (M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm sB')).det ≠ 0 := by
    intro sA sB hA hB u hu
    rw [det_submatrix_ne_zero_iff_linearIndependent] at hA hB
    set fA := Set.powersetCard.ofFinEmbEquiv.symm sA
    set fB := Set.powersetCard.ofFinEmbEquiv.symm sB
    let bB : Module.Basis (Fin m) F (Fin m → F) :=
      basisOfLinearIndependentOfCardEqFinrank hB (by simp)
    have hu_eq : M.col u = ∑ i : Fin m, bB.repr (M.col u) i • M.col (fB i) := by
      have h := (bB.sum_repr (M.col u)).symm
      simpa [bB] using h
    have hex_i : ∃ i : Fin m, fB i ∉ sA.val ∧ bB.repr (M.col u) i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hmem_span :
          M.col u ∈
            Submodule.span F ((fun k : Fin m => M.col (fA k)) '' {k : Fin m | fA k ≠ u}) := by
        rw [hu_eq]
        refine Submodule.sum_mem _ fun i _ => ?_
        by_cases hci : bB.repr (M.col u) i = 0
        · rw [hci, zero_smul]; exact Submodule.zero_mem _
        · have hfBi_in : fB i ∈ sA.val := by
            by_contra hnot; exact hci (hall i hnot)
          obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sA (fB i)).mpr
            hfBi_in
          have hk' : fA k = fB i := hk
          have hne_u : fA k ≠ u := by
            rw [hk']
            intro heq
            have hfBi_B : fB i ∈ sB.val :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sB (fB i)).mp ⟨i, rfl⟩
            rw [heq] at hfBi_B
            exact (Finset.mem_sdiff.mp hu).2 hfBi_B
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hne_u, by dsimp only; rw [hk']⟩)
      obtain ⟨k₀, hk₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sA u).mpr
        (Finset.mem_sdiff.mp hu).1
      have hk₀' : fA k₀ = u := hk₀
      rw [← hk₀'] at hmem_span
      have hnot := hA.notMem_span_image (x := k₀) (s := {k : Fin m | fA k ≠ fA k₀}) (by simp)
      exact hnot hmem_span
    obtain ⟨i₀, hi₀_notA, hi₀_ne0⟩ := hex_i
    have hv_in_B : fB i₀ ∈ sB.val :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sB (fB i₀)).mp ⟨i₀, rfl⟩
    let S' : Finset (Fin n) := insert u (sB.val.erase (fB i₀))
    have hu_not_erase : u ∉ sB.val.erase (fB i₀) :=
      fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_of_mem_erase h)
    have hS'_card : S'.card = m := by
      rw [Finset.card_insert_of_notMem hu_not_erase, Finset.card_erase_of_mem hv_in_B, sB.prop]
      omega
    let sB' : Set.powersetCard (Fin n) m := ⟨S', hS'_card⟩
    refine ⟨fB i₀, Finset.mem_sdiff.mpr ⟨hv_in_B, hi₀_notA⟩, sB', rfl, ?_⟩
    rw [det_submatrix_ne_zero_iff_linearIndependent]
    set fB' := Set.powersetCard.ofFinEmbEquiv.symm sB'
    have hspanB' : ⊤ ≤ Submodule.span F (Set.range fun i : Fin m => M.col (fB' i)) := by
      rw [← bB.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hbi : bB i = M.col (fB i) := by simp [bB]
      rw [hbi]
      rcases eq_or_ne i i₀ with rfl | hi
      · have hsolve :
            M.col (fB i) =
              (bB.repr (M.col u) i)⁻¹ •
                (M.col u - ∑ j ∈ Finset.univ.erase i, bB.repr (M.col u) j • M.col (fB j)) := by
          have hsum := Finset.add_sum_erase Finset.univ
            (fun j => bB.repr (M.col u) j • M.col (fB j)) (Finset.mem_univ i)
          rw [← hsum] at hu_eq
          have hsub : M.col u - ∑ j ∈ Finset.univ.erase i, bB.repr (M.col u) j • M.col (fB j) =
              bB.repr (M.col u) i • M.col (fB i) := sub_eq_of_eq_add hu_eq
          rw [hsub, inv_smul_smul₀ hi₀_ne0]
        rw [hsolve]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun j hj => ?_))
        · obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sB' u).mpr
            (Finset.mem_insert_self u _)
          have hk' : fB' k = u := hk
          exact Submodule.subset_span ⟨k, by dsimp only; rw [hk']⟩
        · have hne_j : fB j ≠ fB i := fun h => (Finset.mem_erase.mp hj).1 (fB.injective h)
          have hfBj_B : fB j ∈ sB.val :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sB (fB j)).mp ⟨j, rfl⟩
          obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sB' (fB j)).mpr
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_j, hfBj_B⟩))
          have hk' : fB' k = fB j := hk
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, by dsimp only; rw [hk']⟩)
      · have hne_i : fB i ≠ fB i₀ := fun h => hi (fB.injective h)
        have hfBi_B : fB i ∈ sB.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sB (fB i)).mp ⟨i, rfl⟩
        obtain ⟨k, hk⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem sB' (fB i)).mpr
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_i, hfBi_B⟩))
        have hk' : fB' k = fB i := hk
        exact Submodule.subset_span ⟨k, by dsimp only; rw [hk']⟩
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hspanB' (by simp)
  rw [Finset.mem_symmDiff] at ha_mem
  rcases ha_mem with ⟨ha0, han⟩ | ⟨han, ha0⟩
  · obtain ⟨b, hb, s', hs'_eq, hs'_det⟩ :=
      hexchange s₀ s (Finset.mem_filter.mp hs₀_mem).2 hs a (Finset.mem_sdiff.mpr ⟨ha0, han⟩)
    have hb_sd : b ∈ symmDiff s₀.val s.val :=
      Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hb))
    have hab_le : a ≤ b := Finset.min'_le _ b hb_sd
    have hab_ne : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha0)
    have hab : a.val < b.val := lt_of_le_of_ne hab_le (fun h => hab_ne (Fin.ext h))
    have ha_not : a ∉ s.val.erase b := fun h => han (Finset.mem_of_mem_erase h)
    have hb_in : b ∈ s.val := (Finset.mem_sdiff.mp hb).1
    have hsum := Finset.add_sum_erase s.val (fun j : Fin n => (j : ℕ)) hb_in
    have hw_lt : ∑ j ∈ s'.val, (j : ℕ) < ∑ j ∈ s.val, (j : ℕ) := by
      rw [hs'_eq, Finset.sum_insert ha_not, ← hsum]
      exact Nat.add_lt_add_right hab _
    have hmin := hs₀_min s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_det⟩)
    omega
  · obtain ⟨b, hb, s', hs'_eq, hs'_det⟩ :=
      hexchange s s₀ hs (Finset.mem_filter.mp hs₀_mem).2 a (Finset.mem_sdiff.mpr ⟨han, ha0⟩)
    have hb_sd : b ∈ symmDiff s₀.val s.val :=
      Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hb))
    have hab_le : a ≤ b := Finset.min'_le _ b hb_sd
    have hab_ne : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ han)
    have hab : a.val < b.val := lt_of_le_of_ne hab_le (fun h => hab_ne (Fin.ext h))
    have ha_not : a ∉ s₀.val.erase b := fun h => ha0 (Finset.mem_of_mem_erase h)
    have hb_in : b ∈ s₀.val := (Finset.mem_sdiff.mp hb).1
    have hsum := Finset.add_sum_erase s₀.val (fun j : Fin n => (j : ℕ)) hb_in
    have hw_lt : ∑ j ∈ s'.val, (j : ℕ) < ∑ j ∈ s₀.val, (j : ℕ) := by
      rw [hs'_eq, Finset.sum_insert ha_not, ← hsum]
      exact Nat.add_lt_add_right hab _
    have hmin := hs₀_min s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_det⟩)
    omega

/-- **Univariate polynomial full-rank criterion over any field `F`**: an `m × n` matrix `M` over
a field `F` has full row rank `m` iff `det(M · diag(1, X, …, X^{n-1}) · Mᵀ) ≠ 0` in `F[X]`. -/
theorem det_gramPoly_ne_zero_iff_rank_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) F) :
    (gramPoly M).det ≠ 0 ↔ M.rank = m := by
  constructor
  · intro hdet
    by_contra hne
    have hlt : M.rank < m := lt_of_le_of_ne (M.rank_le_height.trans (by simp)) hne
    have hker : LinearMap.ker Mᵀ.mulVecLin ≠ ⊥ := by
      intro hbot
      have hfr := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
      rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hfr
      have hrt : Mᵀ.rank = M.rank := Matrix.rank_transpose M
      have hr : Module.finrank F (LinearMap.range Mᵀ.mulVecLin) = Mᵀ.rank := rfl
      omega
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hvM : v ᵥ* M = 0 := by
      have h := LinearMap.mem_ker.mp hv_ker
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using h
    let vP : Fin m → F[X] := fun i => Polynomial.C (v i)
    have hvP_ne : vP ≠ 0 := by
      intro h
      apply hv_ne
      funext i
      exact Polynomial.C_injective (by simpa [vP] using congrFun h i)
    have hvP_gram : vP ᵥ* gramPoly M = 0 := by
      have hvP_M : vP ᵥ* M.map Polynomial.C = 0 := by
        funext j
        have hj := congrFun hvM j
        simp only [vP, Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
        simp only [← map_mul, ← map_sum, hj, map_zero]
      rw [gramPoly, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvP_M, Matrix.zero_vecMul,
        Matrix.zero_vecMul]
    have hmul_adj : vP ᵥ* (gramPoly M * (gramPoly M).adjugate) = 0 := by
      rw [← Matrix.vecMul_vecMul, hvP_gram, Matrix.zero_vecMul]
    rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul_adj
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hvP_ne
    have h0 := congrFun hmul_adj i₀
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0
    exact hdet (h0.resolve_right hi₀)
  · intro hfull
    obtain ⟨s₀, hs₀_det, hs₀_uniq⟩ := exists_unique_min_weight_basis M hfull
    set w₀ : ℕ := ∑ i : Fin m, (Set.powersetCard.ofFinEmbEquiv.symm s₀ i : ℕ)
    intro hzero
    have hcoeff := congrArg (fun p : F[X] => p.coeff w₀) hzero
    rw [det_gramPoly_eq_sum, Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
    rw [Finset.sum_eq_single s₀] at hcoeff
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, w₀, ↓reduceIte, mul_one] at hcoeff
      exact pow_ne_zero 2 hs₀_det hcoeff
    · intro s _ hs_ne
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hdet_s : (M.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm s)).det = 0
      · simp [hdet_s]
      · have hlt := hs₀_uniq s hdet_s hs_ne
        rw [ite_eq_right (ne_of_lt hlt), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ s₀) hmem

/-- Evaluating the univariate Gram matrix of an `𝔽₂` matrix `M` at `α ∈ BinaryField d`. -/
noncomputable def evalGramMatrix {m n d : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (α : BinaryField d) : Matrix (Fin m) (Fin m) (BinaryField d) :=
  let M' := M.map (algebraMap (ZMod 2) (BinaryField d))
  M' * Matrix.diagonal (fun j : Fin n => α ^ (j : ℕ)) * M'ᵀ

/-- Entry formula for `evalGramMatrix M α`. -/
theorem evalGramMatrix_apply {m n d : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (α : BinaryField d) (i j : Fin m) :
    evalGramMatrix M α i j =
      ∑ ℓ : Fin n, algebraMap (ZMod 2) (BinaryField d) (M i ℓ * M j ℓ) * α ^ ℓ.val := by
  simp only [evalGramMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
    Matrix.map_apply, map_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.sum_eq_single ℓ]
  · simp only [↓reduceIte]; ring
  · intro k _ hk; simp [hk]
  · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem

/-- Evaluating `gramPoly M` at `α ∈ BinaryField d` agrees with `evalGramMatrix M α`. -/
theorem eval_det_gramPoly_eq_det_evalGramMatrix {m n d : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (α : BinaryField d) :
    ((gramPoly M).det.map (algebraMap (ZMod 2) (BinaryField d))).eval α =
      (evalGramMatrix M α).det := by
  let ev : (ZMod 2)[X] →+* BinaryField d :=
    Polynomial.eval₂RingHom (algebraMap (ZMod 2) (BinaryField d)) α
  have hev : ∀ p : (ZMod 2)[X], ev p = (p.map (algebraMap (ZMod 2) (BinaryField d))).eval α := by
    intro p
    simp [ev, Polynomial.eval_map]
  rw [← hev, RingHom.map_det]
  congr 1
  change (gramPoly M).map ev = evalGramMatrix M α
  rw [gramPoly, evalGramMatrix, Matrix.map_mul, Matrix.map_mul]
  congr 1
  · congr 1
    · ext i j; simp [ev]
    · ext i j
      by_cases h : i = j <;> simp [ev, h]
  · ext i j; simp [ev]

/-- **Binary-field evaluation criterion for `𝔽₂` full rank**: for any `d ≠ 0` with `m * n < 2 ^ d`,
an `m × n` matrix `M` over `𝔽₂` has full row rank `m` iff `det(evalGramMatrix M α) ≠ 0` for some
`α ∈ BinaryField d`. -/
theorem rank_eq_iff_exists_eval_binaryField_det_ne_zero {m n d : ℕ} (hd : d ≠ 0)
    (hcard : m * n < 2 ^ d) (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    M.rank = m ↔ ∃ α : BinaryField d, (evalGramMatrix M α).det ≠ 0 := by
  rw [← det_gramPoly_ne_zero_iff_rank_eq]
  set p : (BinaryField d)[X] := (gramPoly M).det.map (algebraMap (ZMod 2) (BinaryField d))
  have hinj : Function.Injective (algebraMap (ZMod 2) (BinaryField d)) :=
    RingHom.injective _
  have hp_ne : p ≠ 0 ↔ (gramPoly M).det ≠ 0 := by
    constructor
    · intro h h0; exact h (by simp [p, h0])
    · intro h h0
      apply h
      exact (Polynomial.map_eq_zero_iff hinj).mp h0
  rw [← hp_ne]
  constructor
  · intro hp0
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (BinaryField d)) ⊆ p.roots.toFinset := by
      intro α _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def,
        eval_det_gramPoly_eq_det_evalGramMatrix]
      exact hall α
    have hle1 : Fintype.card (BinaryField d) ≤ p.roots.card := by
      calc Fintype.card (BinaryField d)
          = (Finset.univ : Finset (BinaryField d)).card := rfl
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
    have hle2 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
    have hle3 : p.natDegree ≤ m * n :=
      Polynomial.natDegree_map_le.trans (natDegree_det_gramPoly_le M)
    rw [BinaryField.card hd] at hle1
    omega
  · rintro ⟨α, hα⟩ h0
    have hev := eval_det_gramPoly_eq_det_evalGramMatrix M α
    change p.eval α = _ at hev
    rw [h0, Polynomial.eval_zero] at hev
    exact hα hev.symm

end UnivariateFullRank

end CslibFrontier.LinearAlgebra
