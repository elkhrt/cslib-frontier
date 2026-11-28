module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Berkowitz's Characteristic Polynomial Algorithm

Over any commutative ring `R`, the characteristic polynomial of an `n × n` matrix `A` is computed
as the first column of a product of `n` Toeplitz matrices whose entries are quadratic forms
`r · M ^ k · c` (`berkowitzVec_eq_charpoly_coeff`, `berkowitzDet_eq_det`,
`berkowitzPadded_listProd_col0`).
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra

open Matrix Polynomial

/-! ### Berkowitz's Characteristic Polynomial Theorem over Any `CommRing` -/

section Berkowitz

variable {R : Type*} [CommRing R]

/-- The `(n + 2) × (n + 1)` Berkowitz Toeplitz matrix associated with an `(n + 1) × (n + 1)` matrix
`A = fromBlocks a r c M`. -/
def berkowitzToeplitz (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin (n + 2)) (Fin (n + 1)) R :=
  let a : R := A 0 0
  let r : Fin n → R := fun j ↦ A 0 j.succ
  let c : Fin n → R := fun i ↦ A i.succ 0
  let M : Matrix (Fin n) (Fin n) R := A.submatrix Fin.succ Fin.succ
  fun i j ↦
    if i.val < j.val then 0
    else if i.val = j.val then 1
    else if i.val = j.val + 1 then -a
    else -(r ⬝ᵥ (M ^ (i.val - j.val - 2) *ᵥ c))

/-- Recursive Berkowitz coefficient vector `(c_n, c_{n-1}, …, c_0)` of `A.charpoly`. -/
def berkowitzVec : ∀ (n : ℕ), Matrix (Fin n) (Fin n) R → (Fin (n + 1) → R)
  | 0, _ => fun _ ↦ 1
  | n + 1, A => berkowitzToeplitz n A *ᵥ berkowitzVec n (A.submatrix Fin.succ Fin.succ)

/-- Padded `(n + 1) × (n + 1)` square matrix for the `s`-th Berkowitz Toeplitz factor (`0 ≤ s < n`),
enabling balanced-tree square matrix multiplication. -/
def berkowitzPadded (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (s : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  let m : ℕ := n - 1 - s.val
  let subA : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    fun i j ↦ A ⟨s.val + i.val, by omega⟩ ⟨s.val + j.val, by omega⟩
  fun i j ↦
    if hi : i.val < m + 2 then
      if hj : j.val < m + 1 then berkowitzToeplitz m subA ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Entry formula for `berkowitzToeplitz`. -/
theorem berkowitzToeplitz_apply (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 2)) (j : Fin (n + 1)) :
    berkowitzToeplitz n A i j =
      if i.val < j.val then 0
      else if i.val = j.val then 1
      else if i.val = j.val + 1 then -A 0 0
      else -((fun t : Fin n ↦ A 0 t.succ) ⬝ᵥ
        ((A.submatrix Fin.succ Fin.succ) ^ (i.val - j.val - 2) *ᵥ
          fun t : Fin n ↦ A t.succ 0)) := by rfl

/-- Entry formula for `berkowitzPadded`. -/
theorem berkowitzPadded_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (s : Fin n)
    (i j : Fin (n + 1)) :
    berkowitzPadded n A s i j =
      if hi : i.val < (n - 1 - s.val) + 2 then
        if hj : j.val < (n - 1 - s.val) + 1 then
          berkowitzToeplitz (n - 1 - s.val)
            (fun a b ↦ A ⟨s.val + a.val, by omega⟩ ⟨s.val +
              b.val, by omega⟩) ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else 0
      else 0 := by rfl

/-- Polynomial formula for `adjugate (charmatrix M)` via Cayley–Hamilton. -/
private theorem adjugate_charmatrix_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix.adjugate (Matrix.charmatrix M) =
      ∑ j ∈ Finset.range n,
        (Polynomial.X : R[X]) ^ j •
          (∑ d ∈ Finset.Icc (j + 1) n,
            Polynomial.C (M.charpoly.coeff d) • (M ^ (d - 1 - j)).map Polynomial.C) := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact Subsingleton.elim _ _
  set Q : Matrix (Fin n) (Fin n) R[X] :=
    ∑ j ∈ Finset.range n,
      (Polynomial.X : R[X]) ^ j •
        (∑ d ∈ Finset.Icc (j + 1) n,
          Polynomial.C (M.charpoly.coeff d) • (M ^ (d - 1 - j)).map Polynomial.C)
  have hcm : Matrix.charmatrix M = (Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) -
      M.map Polynomial.C := by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]
    · simp [hij]
  have hmul : Matrix.charmatrix M * Q = M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X]) := by
    rw [hcm, sub_mul, Matrix.smul_mul, Matrix.one_mul]
    have h1 : (Polynomial.X : R[X]) • Q =
        ∑ k ∈ Finset.Icc 1 n,
          (Polynomial.X : R[X]) ^ k •
            (∑ d ∈ Finset.Icc k n,
              Polynomial.C (M.charpoly.coeff d) • (M ^ (d - k)).map Polynomial.C) := by
      dsimp only [Q]
      rw [Finset.smul_sum]
      have hbij : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hk1, hkn⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, ← pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show d - 1 - j = d - (j + 1) by omega]
    have h2 : M.map Polynomial.C * Q =
        ∑ j ∈ Finset.range n,
          (Polynomial.X : R[X]) ^ j •
            (∑ d ∈ Finset.Icc (j + 1) n,
              Polynomial.C (M.charpoly.coeff d) • (M ^ (d - j)).map Polynomial.C) := by
      dsimp only [Q]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_ge : j + 1 ≤ d := (Finset.mem_Icc.mp hd).1
      rw [Matrix.mul_smul, ← Matrix.map_mul, ← pow_succ', show d - 1 - j + 1 = d - j by omega]
    rw [h1, h2]
    have hch : ∑ d ∈ Finset.range (n + 1),
        Polynomial.C (M.charpoly.coeff d) • (M ^ d).map Polynomial.C = 0 := by
      have hae : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
      have hdeg : M.charpoly.natDegree ≤ n := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hsum : Polynomial.aeval M M.charpoly =
          ∑ d ∈ Finset.range (n + 1), M.charpoly.coeff d • M ^ d :=
        Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg) M
      rw [hsum] at hae
      have hmap0 : (∑ d ∈ Finset.range (n + 1), M.charpoly.coeff d • M ^ d).map Polynomial.C =
        0 := by
        rw [hae]; ext i j; simp
      rw [← hmap0]
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sum,
        map_mul]
    -- Compare coefficients of `X ^ k` for `k = 0, …, n`.
    have hpoly_eq : M.charpoly • (1 : Matrix (Fin n) (Fin n) R[X]) =
        ∑ k ∈ Finset.range (n + 1),
          (Polynomial.X : R[X]) ^ k • (Polynomial.C (M.charpoly.coeff k) •
            (1 : Matrix (Fin n) (Fin n) R[X])) := by
      have hdeg : M.charpoly.natDegree < n + 1 := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
      conv_lhs => rw [Polynomial.as_sum_range' M.charpoly (n + 1) hdeg]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm, mul_smul]
    rw [hpoly_eq]
    -- Split `Finset.range (n + 1)` into `{0}` and `Finset.Icc 1 n`.
    have hsplit_lhs : ∀ (F : ℕ → Matrix (Fin n) (Fin n) R[X]),
        ∑ k ∈ Finset.range (n + 1), F k = F 0 + ∑ k ∈ Finset.Icc 1 n, F k := by
      intro F
      rw [Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      have hbij : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hbij, Finset.sum_image (fun a _ b _ h ↦ by omega)]
    rw [hsplit_lhs]
    cases n with
    | zero =>
      simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.range_zero, Finset.sum_empty,
        sub_zero, pow_zero, one_smul, add_zero]
      ext i j; exact i.elim0
    | succ m =>
      have hsplit_r : ∑ j ∈ Finset.range (m + 1),
          (Polynomial.X : R[X]) ^ j • (∑ d ∈ Finset.Icc (j + 1) (m + 1),
            Polynomial.C (M.charpoly.coeff d) • (M ^ (d - j)).map Polynomial.C) =
          (∑ d ∈ Finset.Icc 1 (m + 1),
            Polynomial.C (M.charpoly.coeff d) • (M ^ d).map Polynomial.C) +
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (Polynomial.X : R[X]) ^ k • (∑ d ∈ Finset.Icc (k + 1) (m + 1),
              Polynomial.C (M.charpoly.coeff d) • (M ^ (d - k)).map Polynomial.C) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_smul, Nat.sub_zero, add_comm]
        congr 1
        have hbij : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        have htop : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [htop, Finset.sum_insert (by simp), Finset.Icc_eq_empty (by omega : ¬(m + 2 ≤ m + 1)),
          Finset.sum_empty, smul_zero, zero_add, hbij,
          Finset.sum_image (fun a _ b _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show 1 + (j + 1) = j + 1 + 1 by omega]
      rw [hsplit_r]
      have h0_eq : -(∑ d ∈ Finset.Icc 1 (m + 1),
          Polynomial.C (M.charpoly.coeff d) • (M ^ d).map Polynomial.C) =
          (Polynomial.X : R[X]) ^ 0 • (Polynomial.C (M.charpoly.coeff 0) •
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) := by
        rw [hsplit_lhs] at hch
        simp only [pow_zero, one_smul]
        have h1map : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R).map Polynomial.C = 1 := by
          ext i j; simp [Matrix.one_apply]
        rw [pow_zero, h1map] at hch
        exact neg_eq_of_add_eq_zero_left hch
      have htail_eq :
          (∑ k ∈ Finset.Icc 1 (m + 1), (Polynomial.X : R[X]) ^ k •
            ∑ d ∈ Finset.Icc k (m + 1),
              Polynomial.C (M.charpoly.coeff d) • (M ^ (d - k)).map Polynomial.C) -
          (∑ k ∈ Finset.Icc 1 (m + 1), (Polynomial.X : R[X]) ^ k •
            ∑ d ∈ Finset.Icc (k + 1) (m + 1),
              Polynomial.C (M.charpoly.coeff d) • (M ^ (d - k)).map Polynomial.C) =
          ∑ k ∈ Finset.Icc 1 (m + 1),
            (Polynomial.X : R[X]) ^ k • (Polynomial.C (M.charpoly.coeff k) •
              (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R[X])) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
        rw [← smul_sub]
        congr 1
        have hins : Finset.Icc k (m + 1) = insert k (Finset.Icc (k + 1) (m + 1)) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), add_sub_cancel_right, Nat.sub_self, pow_zero]
        have h1map : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R).map Polynomial.C = 1 := by
          ext i j; simp [Matrix.one_apply]
        rw [h1map]
      calc (∑ k ∈ Finset.Icc 1 (m + 1), (Polynomial.X : R[X]) ^ k •
              ∑ d ∈ Finset.Icc k (m + 1),
                Polynomial.C (M.charpoly.coeff d) • (M ^ (d - k)).map Polynomial.C) -
            ((∑ d ∈ Finset.Icc 1 (m + 1),
                Polynomial.C (M.charpoly.coeff d) • (M ^ d).map Polynomial.C) +
              ∑ k ∈ Finset.Icc 1 (m + 1), (Polynomial.X : R[X]) ^ k •
                ∑ d ∈ Finset.Icc (k + 1) (m + 1),
                  Polynomial.C (M.charpoly.coeff d) • (M ^ (d - k)).map Polynomial.C)
          = -(∑ d ∈ Finset.Icc 1 (m + 1),
                Polynomial.C (M.charpoly.coeff d) • (M ^ d).map Polynomial.C) +
            ((∑ k ∈ Finset.Icc 1 (m + 1), (Polynomial.X : R[X]) ^ k •
                ∑ d ∈ Finset.Icc k (m + 1),
                  Polynomial.C (M.charpoly.coeff d) • (M ^ (d - k)).map Polynomial.C) -
              (∑ k ∈ Finset.Icc 1 (m + 1), (Polynomial.X : R[X]) ^ k •
                ∑ d ∈ Finset.Icc (k + 1) (m + 1),
                  Polynomial.C (M.charpoly.coeff d) • (M ^ (d - k)).map Polynomial.C)) := by
              abel
        _ = _ := by rw [h0_eq, htail_eq]
  have hcancel : M.charpoly • Matrix.adjugate (Matrix.charmatrix M) = M.charpoly • Q := by
    have hdet : (Matrix.charmatrix M).det = M.charpoly := rfl
    calc M.charpoly • Matrix.adjugate (Matrix.charmatrix M)
        = Matrix.adjugate (Matrix.charmatrix M) * (M.charpoly • 1) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
      _ = Matrix.adjugate (Matrix.charmatrix M) * (Matrix.charmatrix M * Q) := by rw [hmul]
      _ = (Matrix.adjugate (Matrix.charmatrix M) * Matrix.charmatrix M) * Q :=
            (Matrix.mul_assoc _ _ _).symm
      _ = (M.charpoly • 1) * Q := by rw [Matrix.adjugate_mul, hdet]
      _ = M.charpoly • Q := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hreg : IsRegular M.charpoly := (Matrix.charpoly_monic M).isRegular
  apply Matrix.ext; intro i j
  have hij := congrArg (fun X : Matrix (Fin n) (Fin n) R[X] ↦ X i j) hcancel
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact hreg.left hij

/-- One-step Berkowitz polynomial identity for `A : Matrix (Fin (n + 1)) (Fin (n + 1)) R`. -/
private theorem charpoly_succ_berkowitz {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    let a : R := A 0 0
    let r : Fin n → R := fun j ↦ A 0 j.succ
    let c : Fin n → R := fun i ↦ A i.succ 0
    let M : Matrix (Fin n) (Fin n) R := A.submatrix Fin.succ Fin.succ
    A.charpoly =
      (Polynomial.X - Polynomial.C a) * M.charpoly -
        ∑ j ∈ Finset.range n,
          Polynomial.X ^ j *
            ∑ d ∈ Finset.Icc (j + 1) n,
              Polynomial.C (M.charpoly.coeff d * (r ⬝ᵥ (M ^ (d - 1 - j) *ᵥ c))) := by
  intro a r c M
  let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
    (Equiv.sumCongr (Equiv.equivPUnit (Fin 1)).symm (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))
  have he_inl : e (Sum.inl ()) = 0 := by
    change finCongr (by omega) (finSumFinEquiv (Sum.inl 0)) = 0
    ext; simp [finSumFinEquiv]
  have he_inr (i : Fin n) : e (Sum.inr i) = i.succ := by
    change finCongr (by omega) (finSumFinEquiv (Sum.inr i)) = i.succ
    ext; simp [finSumFinEquiv]
  let A11 : Matrix Unit Unit R[X] := Matrix.of fun _ _ ↦ Polynomial.X - Polynomial.C a
  let A12 : Matrix Unit (Fin n) R[X] := Matrix.of fun _ j ↦ -Polynomial.C (r j)
  let A21 : Matrix (Fin n) Unit R[X] := Matrix.of fun i _ ↦ -Polynomial.C (c i)
  let B : Matrix (Fin n) (Fin n) R[X] := Matrix.charmatrix M
  have hsub : (Matrix.charmatrix A).submatrix e e = Matrix.fromBlocks A11 A12 A21 B := by
    apply Matrix.ext; intro x y
    cases x with
    | inl u =>
      cases y with
      | inl v =>
        simp [he_inl, A11, a, Matrix.charmatrix_apply_eq]
      | inr j =>
        simp [he_inl, he_inr, A12, r, Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_ne_zero j).symm]
    | inr i =>
      cases y with
      | inl v =>
        simp [he_inl, he_inr, A21, c]
      | inr j =>
        by_cases hij : i = j
        · subst hij; simp [he_inr, B, M, Matrix.charmatrix_apply_eq]
        · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
          simp [he_inr, B, M, Matrix.charmatrix_apply_ne _ _ _ hij,
            Matrix.charmatrix_apply_ne _ _ _ hne]
  have hBdet : B.det = M.charpoly := rfl
  let Rmat : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) R[X] :=
    Matrix.fromBlocks (B.det • (1 : Matrix Unit Unit R[X])) 0
      (Matrix.adjugate B * (-A21)) (1 : Matrix (Fin n) (Fin n) R[X])
  have hprod : Matrix.fromBlocks A11 A12 A21 B * Rmat =
      Matrix.fromBlocks (A11 * (B.det • 1) + A12 * (Matrix.adjugate B * (-A21))) A12 0 B := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_zero, zero_add, Matrix.mul_one]
    · rw [Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_adjugate,
        Matrix.smul_mul, Matrix.one_mul, smul_neg]
      abel
    · rw [Matrix.mul_zero, zero_add, Matrix.mul_one]
  have hdet_eq : A.charpoly * M.charpoly =
      ((Polynomial.X - Polynomial.C a) * M.charpoly +
        (A12 * (Matrix.adjugate B * (-A21))) () ()) * M.charpoly := by
    have h1 : (Matrix.fromBlocks A11 A12 A21 B).det = A.charpoly := by
      rw [← hsub, Matrix.det_submatrix_equiv_self]
      rfl
    have h2 : Rmat.det = M.charpoly := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_smul,
        Fintype.card_unit, pow_one, Matrix.det_one, mul_one, hBdet]
    have h3 : (Matrix.fromBlocks (A11 * (B.det • 1) + A12 * (Matrix.adjugate B * (-A21)))
        A12 0 B).det =
        ((Polynomial.X - Polynomial.C a) * M.charpoly +
          (A12 * (Matrix.adjugate B * (-A21))) () ()) * M.charpoly := by
      rw [Matrix.det_fromBlocks_zero₂₁, hBdet]
      congr 1
      rw [Matrix.det_unique]
      simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
        A11, Matrix.of_apply, smul_eq_mul, mul_comm]
    calc A.charpoly * M.charpoly
        = (Matrix.fromBlocks A11 A12 A21 B).det * Rmat.det := by rw [h1, h2]
      _ = (Matrix.fromBlocks A11 A12 A21 B * Rmat).det := (Matrix.det_mul _ _).symm
      _ = _ := by rw [hprod, h3]
  have hreg : IsRegular M.charpoly := (Matrix.charpoly_monic M).isRegular
  have hmain : A.charpoly =
      (Polynomial.X - Polynomial.C a) * M.charpoly +
        (A12 * (Matrix.adjugate B * (-A21))) () () := hreg.right hdet_eq
  rw [hmain]
  rw [sub_eq_add_neg ((Polynomial.X - Polynomial.C a) * M.charpoly)]
  congr 1
  -- Expand `(A12 * (adjugate B * (-A21))) () ()` using `adjugate_charmatrix_eq`.
  rw [adjugate_charmatrix_eq M]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.neg_apply,
    A12, A21, Matrix.of_apply, neg_neg, smul_eq_mul, Matrix.map_apply]
  rw [← Finset.sum_neg_distrib]
  trans ∑ x : Fin n, ∑ x_1 : Fin n, ∑ j ∈ Finset.range n,
      ∑ d ∈ Finset.Icc (j + 1) n,
        -((Polynomial.X : R[X]) ^ j * (Polynomial.C (M.charpoly.coeff d) *
          (Polynomial.C (r x) * Polynomial.C ((M ^ (d - 1 - j)) x x_1) *
            Polynomial.C (c x_1))))
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  · have hswap1 :
        (∑ x : Fin n, ∑ x_1 : Fin n, ∑ j ∈ Finset.range n, ∑ d ∈ Finset.Icc (j + 1) n,
          -((Polynomial.X : R[X]) ^ j * (Polynomial.C (M.charpoly.coeff d) *
            (Polynomial.C (r x) * Polynomial.C ((M ^ (d - 1 - j)) x x_1) *
              Polynomial.C (c x_1))))) =
        ∑ j ∈ Finset.range n, ∑ x : Fin n, ∑ x_1 : Fin n, ∑ d ∈ Finset.Icc (j + 1) n,
          -((Polynomial.X : R[X]) ^ j * (Polynomial.C (M.charpoly.coeff d) *
            (Polynomial.C (r x) * Polynomial.C ((M ^ (d - 1 - j)) x x_1) *
              Polynomial.C (c x_1)))) := by
      calc _ = ∑ x : Fin n, ∑ j ∈ Finset.range n, ∑ x_1 : Fin n, ∑ d ∈ Finset.Icc (j + 1) n,
              -((Polynomial.X : R[X]) ^ j * (Polynomial.C (M.charpoly.coeff d) *
                (Polynomial.C (r x) * Polynomial.C ((M ^ (d - 1 - j)) x x_1) *
                  Polynomial.C (c x_1)))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hswap2 :
        (∑ x : Fin n, ∑ x_1 : Fin n, ∑ d ∈ Finset.Icc (j + 1) n,
          -((Polynomial.X : R[X]) ^ j * (Polynomial.C (M.charpoly.coeff d) *
            (Polynomial.C (r x) * Polynomial.C ((M ^ (d - 1 - j)) x x_1) *
              Polynomial.C (c x_1))))) =
        ∑ d ∈ Finset.Icc (j + 1) n, ∑ x : Fin n, ∑ x_1 : Fin n,
          -((Polynomial.X : R[X]) ^ j * (Polynomial.C (M.charpoly.coeff d) *
            (Polynomial.C (r x) * Polynomial.C ((M ^ (d - 1 - j)) x x_1) *
              Polynomial.C (c x_1)))) := by
      calc _ = ∑ x : Fin n, ∑ d ∈ Finset.Icc (j + 1) n, ∑ x_1 : Fin n,
              -((Polynomial.X : R[X]) ^ j * (Polynomial.C (M.charpoly.coeff d) *
                (Polynomial.C (r x) * Polynomial.C ((M ^ (d - 1 - j)) x x_1) *
                  Polynomial.C (c x_1)))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap2, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp_rw [Finset.sum_neg_distrib]
    congr 1
    simp_rw [← Finset.mul_sum]
    rw [map_mul]
    congr 2
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, map_mul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦ by ring

/-- **Berkowitz's theorem** over any `CommRing R`: `berkowitzVec n A k` equals the
`(n - k)`-th coefficient of `A.charpoly`. -/
theorem berkowitzVec_eq_charpoly_coeff :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (k : Fin (n + 1)),
      berkowitzVec n A k = A.charpoly.coeff (n - k.val)
  | 0, A, k => by
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    have hch : A.charpoly = 1 := Matrix.det_isEmpty
    rw [hch]
    simp [berkowitzVec]
  | n + 1, A, k => by
    rcases subsingleton_or_nontrivial R with hsub | _
    · exact Subsingleton.elim _ _
    let a : R := A 0 0
    let r : Fin n → R := fun j ↦ A 0 j.succ
    let c : Fin n → R := fun i ↦ A i.succ 0
    let M : Matrix (Fin n) (Fin n) R := A.submatrix Fin.succ Fin.succ
    have ih := berkowitzVec_eq_charpoly_coeff n M
    have hch := charpoly_succ_berkowitz A
    have hXmul (p : R[X]) (m : ℕ) :
        (Polynomial.X * p).coeff m = if m = 0 then 0 else p.coeff (m - 1) := by
      cases m <;> simp
    change (berkowitzToeplitz n A *ᵥ berkowitzVec n M) k = A.charpoly.coeff (n + 1 - k.val)
    rw [hch, Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub, hXmul,
      Polynomial.coeff_C_mul]
    have hsum_coeff :
        (∑ j ∈ Finset.range n, Polynomial.X ^ j *
          ∑ d ∈ Finset.Icc (j + 1) n,
            Polynomial.C (M.charpoly.coeff d * (r ⬝ᵥ (M ^ (d - 1 - j) *ᵥ c)))).coeff
          (n + 1 - k.val) =
        if n + 1 - k.val < n then
          ∑ d ∈ Finset.Icc (n + 1 - k.val + 1) n,
            M.charpoly.coeff d * (r ⬝ᵥ (M ^ (d - 1 - (n + 1 - k.val)) *ᵥ c))
        else 0 := by
      change (Polynomial.lcoeff R (n + 1 - k.val)) _ = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply]
      have hterm (j : ℕ) :
          (Polynomial.X ^ j * ∑ d ∈ Finset.Icc (j + 1) n,
            Polynomial.C (M.charpoly.coeff d * (r ⬝ᵥ (M ^ (d - 1 - j) *ᵥ c)))).coeff
            (n + 1 - k.val) =
          if n + 1 - k.val = j then
            ∑ d ∈ Finset.Icc (j + 1) n,
              M.charpoly.coeff d * (r ⬝ᵥ (M ^ (d - 1 - j) *ᵥ c))
          else 0 := by
        rw [← map_sum Polynomial.C, Polynomial.coeff_X_pow_mul']
        by_cases hge : j ≤ n + 1 - k.val
        · simp only [hge, ↓reduceIte, Polynomial.coeff_C]
          by_cases heq : n + 1 - k.val = j
          · simp [heq]
          · simp [heq, show n + 1 - k.val - j ≠ 0 by omega]
        · simp [hge, show n + 1 - k.val ≠ j by omega]
      simp_rw [hterm]
      by_cases hlt : n + 1 - k.val < n
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single (n + 1 - k.val)]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < n := Finset.mem_range.mp hj
        simp [show n + 1 - k.val ≠ j by omega]
    rw [hsum_coeff]
    have hM_deg : M.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hM_gt : M.charpoly.coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    -- Evaluate LHS = `∑ j : Fin (n + 1), berkowitzToeplitz n A k j * M.charpoly.coeff (n - j.val)`.
    simp only [Matrix.mulVec, dotProduct, ih]
    -- Split `Finset.univ : Finset (Fin (n + 1))` by `j.val` relative to `k.val`.
    have hlhs : ∑ j : Fin (n + 1), berkowitzToeplitz n A k j * M.charpoly.coeff (n - j.val) =
        (if hk : k.val < n + 1 then M.charpoly.coeff (n - k.val) else 0) +
        (if hk1 : 1 ≤ k.val then (-a) * M.charpoly.coeff (n - (k.val - 1)) else 0) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val + 2 ≤ k.val),
          -(r ⬝ᵥ (M ^ (k.val - j.val - 2) *ᵥ c)) * M.charpoly.coeff (n - j.val) := by
      have hpart (j : Fin (n + 1)) :
          berkowitzToeplitz n A k j * M.charpoly.coeff (n - j.val) =
          (if j.val = k.val then M.charpoly.coeff (n - j.val) else 0) +
          (if j.val + 1 = k.val then (-a) * M.charpoly.coeff (n - j.val) else 0) +
          (if j.val + 2 ≤ k.val then
            -(r ⬝ᵥ (M ^ (k.val - j.val - 2) *ᵥ c)) * M.charpoly.coeff (n - j.val) else 0) := by
        dsimp only [berkowitzToeplitz]
        by_cases hlt : k.val < j.val
        · simp [hlt, show j.val ≠ k.val by omega, show j.val + 1 ≠ k.val by omega,
            show ¬(j.val + 2 ≤ k.val) by omega]
        · by_cases heq : k.val = j.val
          · simp [heq]
          · by_cases h1 : k.val = j.val + 1
            · simp [h1, a]
            · simp [hlt, heq, h1, show j.val ≠ k.val by omega, show j.val + 1 ≠ k.val by omega,
                show j.val + 2 ≤ k.val by omega, r, c, M]
      simp_rw [hpart, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · by_cases hk : k.val < n + 1
          · simp only [hk, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨k.val, hk⟩]
            · simp
            · intro j _ hj; simp [show j.val ≠ k.val from fun h ↦ hj (Fin.ext h)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hk, ↓reduceDIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [show j.val ≠ k.val by omega]
        · by_cases hk1 : 1 ≤ k.val
          · simp only [hk1, ↓reduceDIte]
            have hlt : k.val - 1 < n + 1 := by omega
            rw [Finset.sum_eq_single ⟨k.val - 1, hlt⟩]
            · simp [show k.val - 1 + 1 = k.val by omega]
            · intro j _ hj
              simp [show j.val + 1 ≠ k.val from fun h ↦ hj (Fin.ext (by dsimp only; omega))]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hk1, ↓reduceDIte]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [show j.val + 1 ≠ k.val by omega]
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hlhs]
    -- Match the third sum with `∑ d ∈ Icc (n + 1 - k.val + 1) n, ...` via `d = n - j.val`.
    have hthird :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val + 2 ≤ k.val),
          -(r ⬝ᵥ (M ^ (k.val - j.val - 2) *ᵥ c)) * M.charpoly.coeff (n - j.val) =
        -(if n + 1 - k.val < n then
          ∑ d ∈ Finset.Icc (n + 1 - k.val + 1) n,
            M.charpoly.coeff d * (r ⬝ᵥ (M ^ (d - 1 - (n + 1 - k.val)) *ᵥ c))
        else 0) := by
      by_cases hlt : n + 1 - k.val < n
      · simp only [hlt, ↓reduceIte]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij'
          (fun j ↦ n - j.val)
          (fun d ↦ ⟨n - d, by omega⟩)
          (fun j hj ↦ ?_) (fun d hd ↦ ?_) (fun j hj ↦ ?_) (fun d hd ↦ ?_) (fun j hj ↦ ?_)
        · have hj2 : j.val + 2 ≤ k.val := (Finset.mem_filter.mp hj).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hd1 : n + 1 - k.val + 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd2 : d ≤ n := (Finset.mem_Icc.mp hd).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · exact Fin.ext (by dsimp only; omega)
        · have hd2 : d ≤ n := (Finset.mem_Icc.mp hd).2
          dsimp only; omega
        · have hj2 : j.val + 2 ≤ k.val := (Finset.mem_filter.mp hj).2
          have hexp : k.val - j.val - 2 = n - j.val - 1 - (n + 1 - k.val) := by omega
          rw [hexp]; ring
      · simp only [hlt, ↓reduceIte, neg_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj2 : j.val + 2 ≤ k.val := (Finset.mem_filter.mp hj).2
        omega
    rw [hthird]
    dsimp only [a, r, c, M] at hM_gt ⊢
    by_cases hk0 : k.val = 0
    · simp only [hk0, Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_zero,
        show ¬(1 ≤ (0 : ℕ)) by omega, show ¬(n + 1 = 0) by omega, ↓reduceIte,
        show n + 1 - 1 = n by omega, hM_gt, mul_zero, sub_zero, show ¬(n + 1 < n) by omega,
        neg_zero, add_zero]
    · by_cases hkn : k.val = n + 1
      · simp only [hkn, lt_self_iff_false, ↓reduceDIte, show 1 ≤ n + 1 by omega,
          Nat.add_sub_cancel, Nat.sub_self, ↓reduceIte, zero_add, Matrix.mulVec, dotProduct]
        ring
      · have hk_lt : k.val < n + 1 := by omega
        have hk1 : 1 ≤ k.val := by omega
        have hnz : n + 1 - k.val ≠ 0 := by omega
        simp only [hk_lt, hk1, ↓reduceDIte, hnz, ↓reduceIte,
          show n + 1 - k.val - 1 = n - k.val by omega,
          show n - (k.val - 1) = n + 1 - k.val by omega, Matrix.mulVec, dotProduct]
        ring

/-- Determinant extraction from `berkowitzVec`: `(-1) ^ n * berkowitzVec n A ⟨n, _⟩ = A.det`. -/
theorem berkowitzDet_eq_det (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    (-1 : R) ^ n * berkowitzVec n A ⟨n, Nat.lt_succ_self n⟩ = A.det := by
  have h0 : A.charpoly.coeff 0 = (-1 : R) ^ n * A.det := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.charpoly]
    change (Polynomial.evalRingHom (0 : R)) (Matrix.charmatrix A).det = _
    rw [RingHom.map_det]
    have hmap : (Polynomial.evalRingHom (0 : R)).mapMatrix (Matrix.charmatrix A) = -A := by
      apply Matrix.ext; intro i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne _ _ _ hij]
    rw [hmap, Matrix.det_neg, Fintype.card_fin]
  rw [berkowitzVec_eq_charpoly_coeff, Nat.sub_self, h0, ← mul_assoc, ← mul_pow]
  simp

/-- Balanced product of `n` padded `(n + 1) × (n + 1)` Berkowitz Toeplitz matrices reproduces
`berkowitzVec n A` in column `0`. -/
theorem berkowitzPadded_listProd_col0 :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (k : Fin (n + 1)),
      ((List.ofFn (berkowitzPadded n A)).prod) k 0 = berkowitzVec n A k
  | 0, A, k => by
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    simp [berkowitzVec]
  | n + 1, A, k => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    let M : Matrix (Fin n) (Fin n) R := A.submatrix Fin.succ Fin.succ
    -- The tail product `(List.ofFn (fun i : Fin n ↦ berkowitzPadded (n + 1) A i.succ)).prod`
    -- embeds `(List.ofFn (berkowitzPadded n M)).prod` in the top-left `(n + 1) × (n + 1)` block!
    have htail_entry : ∀ (L : List (Fin n)) (i j : Fin (n + 2)),
        (L.map (fun s : Fin n ↦ berkowitzPadded (n + 1) A s.succ)).prod i j =
          if hi : i.val < n + 1 then
            if hj : j.val < n + 1 then
              (L.map (berkowitzPadded n M)).prod ⟨i.val, hi⟩ ⟨j.val, hj⟩
            else 0
          else if L = [] ∧ i = j then 1 else 0 := by
      intro L
      induction L with
      | nil =>
        intro i j
        simp only [List.map_nil, List.prod_nil, Matrix.one_apply, true_and]
        by_cases hi : i.val < n + 1
        · by_cases hj : j.val < n + 1
          · simp [hi, hj, Fin.ext_iff]
          · simp [hi, hj, show i ≠ j by intro h; subst h; exact hj hi]
        · simp [hi]
      | cons s L ih =>
        intro i j
        simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, List.cons_ne_nil, false_and,
          ↓reduceIte]
        have hs_eq (a b : Fin (n + 2)) :
            berkowitzPadded (n + 1) A s.succ a b =
              if ha : a.val < n + 1 then
                if hb : b.val < n + 1 then
                  berkowitzPadded n M s ⟨a.val, ha⟩ ⟨b.val, hb⟩
                else 0
              else 0 := by
          dsimp only [berkowitzPadded]
          have hm : n + 1 - 1 - s.succ.val = n - 1 - s.val := by
            simp only [Fin.val_succ]; omega
          have hm_lt1 : n - 1 - s.val + 2 ≤ n + 1 := by omega
          have hm_lt2 : n - 1 - s.val + 1 ≤ n + 1 := by omega
          by_cases ha : a.val < n + 1
          · by_cases hb : b.val < n + 1
            · simp only [ha, hb, ↓reduceDIte]
              by_cases ha' : a.val < n - 1 - s.val + 2
              · by_cases hb' : b.val < n - 1 - s.val + 1
                · simp only [show a.val < n + 1 - 1 - s.succ.val + 2 by omega,
                    show b.val < n + 1 - 1 - s.succ.val + 1 by omega, ha', hb', ↓reduceDIte]
                  have hsub : ∀ (m1 m2 : ℕ) (hm : m1 = m2)
                      (S1 : Matrix (Fin (m1 + 1)) (Fin (m1 + 1)) R)
                      (S2 : Matrix (Fin (m2 + 1)) (Fin (m2 + 1)) R)
                      (hS : ∀ x y : Fin (m1 + 1), S1 x y = S2 ⟨x.val, by omega⟩ ⟨y.val, by omega⟩)
                      (ia : Fin (m1 + 2)) (jb : Fin (m1 + 1)),
                      berkowitzToeplitz m1 S1 ia jb =
                        berkowitzToeplitz m2 S2 ⟨ia.val, by omega⟩ ⟨jb.val, by omega⟩ := by
                    rintro m1 _ rfl S1 S2 hS ia jb
                    have : S1 = S2 := by ext x y; exact hS x y
                    subst this; rfl
                  exact hsub _ _ hm _ _ (fun x y ↦ by
                    dsimp only [M, Matrix.submatrix_apply]
                    congr 1 <;> (ext; simp [Fin.val_succ]; omega)) _ _
                · simp only [hb', ↓reduceDIte]
                  split_ifs <;> first | rfl | omega
              · simp only [ha', ↓reduceDIte]
                split_ifs <;> first | rfl | omega
            · simp only [hb, ↓reduceDIte]
              split_ifs <;> first | rfl | omega
          · simp only [ha, ↓reduceDIte]
            split_ifs <;> first | rfl | omega
        by_cases hi : i.val < n + 1
        · by_cases hj : j.val < n + 1
          · simp only [hi, hj, ↓reduceDIte]
            have hsum_cast :
                ∑ x : Fin (n + 2),
                  berkowitzPadded (n + 1) A s.succ i x *
                    (L.map fun s ↦ berkowitzPadded (n + 1) A s.succ).prod x j =
                ∑ x : Fin (n + 1),
                  berkowitzPadded n M s ⟨i.val, hi⟩ x *
                    (L.map (berkowitzPadded n M)).prod x ⟨j.val, hj⟩ := by
              rw [Fin.sum_univ_castSucc]
              have hlast : berkowitzPadded (n + 1) A s.succ i (Fin.last (n + 1)) = 0 := by
                rw [hs_eq]; simp
              rw [hlast, zero_mul, add_zero]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [hs_eq, ih]
              simp [hi, hj, x.isLt]
            exact hsum_cast
          · simp only [hi, hj, ↓reduceDIte]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            rw [hs_eq, ih]
            by_cases hx : x.val < n + 1
            · simp [hi, hx, hj]
            · simp [hi, hx]
        · simp only [hi, ↓reduceDIte]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [hs_eq]; simp [hi]
    have hmap : List.ofFn (fun i : Fin n ↦ berkowitzPadded (n + 1) A i.succ) =
        (List.finRange n).map (fun s : Fin n ↦ berkowitzPadded (n + 1) A s.succ) := by
      rw [List.ofFn_eq_map]
    have hmapM : List.ofFn (berkowitzPadded n M) =
        (List.finRange n).map (berkowitzPadded n M) := by
      rw [List.ofFn_eq_map]
    rw [hmap]
    have h0_eq (x : Fin (n + 2)) :
        berkowitzPadded (n + 1) A 0 k x =
          if hx : x.val < n + 1 then berkowitzToeplitz n A k ⟨x.val, hx⟩ else 0 := by
      dsimp only [berkowitzPadded]
      have hm0 : n + 1 - 1 - (0 : Fin (n + 1)).val = n := by simp
      by_cases hx : x.val < n + 1
      · simp only [hx, ↓reduceDIte, show k.val < n + 1 - 1 - (0 : Fin (n + 1)).val + 2 by omega,
          show x.val < n + 1 - 1 - (0 : Fin (n + 1)).val + 1 by omega]
        have hsub : ∀ (m1 m2 : ℕ) (hm : m1 = m2)
            (S1 : Matrix (Fin (m1 + 1)) (Fin (m1 + 1)) R)
            (S2 : Matrix (Fin (m2 + 1)) (Fin (m2 + 1)) R)
            (hS : ∀ a b : Fin (m1 + 1), S1 a b = S2 ⟨a.val, by omega⟩ ⟨b.val, by omega⟩)
            (ia : Fin (m1 + 2)) (jb : Fin (m1 + 1)),
            berkowitzToeplitz m1 S1 ia jb =
              berkowitzToeplitz m2 S2 ⟨ia.val, by omega⟩ ⟨jb.val, by omega⟩ := by
          rintro m1 _ rfl S1 S2 hS ia jb
          have : S1 = S2 := by ext a b; exact hS a b
          subst this; rfl
        exact hsub _ _ hm0 _ _ (fun a b ↦ by
          congr 1 <;> (ext; simp)) _ _
      · simp only [hx, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
    rw [Fin.sum_univ_castSucc]
    have hlast : berkowitzPadded (n + 1) A 0 k (Fin.last (n + 1)) = 0 := by rw [h0_eq]; simp
    rw [hlast, zero_mul, add_zero]
    change ∑ x : Fin (n + 1), _ = (berkowitzToeplitz n A *ᵥ berkowitzVec n M) k
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [h0_eq, htail_entry]
    simp only [Fin.val_castSucc, x.isLt, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
    rw [← hmapM]
    exact congrArg (berkowitzToeplitz n A k x * ·) (berkowitzPadded_listProd_col0 n M x)

end Berkowitz

end CslibFrontier.Foundations.LinearAlgebra
