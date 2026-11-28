/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Quadratic Companion-Matrix Upper Bounds and Positive-Characteristic Constructions

Explicit companion-matrix determinantal representations establishing quadratic upper bounds for
power-sum polynomials `∑ i, X_i^d`, together with a prime-characteristic Frobenius linear-size
representation, a corank-one tangency example, and homogenization/degree-bound lemmas.

## Main results

* `hasDetRep_powerSum`, `determinantalComplexity_powerSum_le`: exact size `m * (d - 1) + 1`
  companion-matrix determinantal representation of `powerSum K m d`.
* `hasSymDetRep_powerSum`, `symDeterminantalComplexity_powerSum_le`: exact symmetric size
  `2 * m * (d - 1) + 1` representation over characteristic-zero fields.
* `hasSymDetRep_powerSum_charP`: diagonal symmetric size `p ^ k` representation in prime
  characteristic `p` when `d = p ^ k`.
* `degree_le_of_inZariskiClosureDetRep_powerSum`: total-degree lower bound `d ≤ r` in the
  Zariski closure of size-`r` affine determinants.
* `tangency_example_corank_one_vanishing_pairing`, `homogenize_eval_scale`,
  `specialFiber_pderiv_at_one`: corank-one tangency and special-fiber derivative identities.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

open scoped Matrix

/-! ## 1. Unitriangular Companion Matrix Inverses and Matching `O(n²)` Upper Bounds -/

/-- Upper-unitriangular companion matrix of size `n × n` with `1` on the diagonal and `-x` on the
superdiagonal. -/
@[expose]
noncomputable def companionUnitriang {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    Matrix (Fin n) (Fin n) R :=
  fun a b ↦ if a.val = b.val then 1 else if a.val + 1 = b.val then -x else 0

/-- Two-sided inverse `(V_x)_{a, b} = x^(b - a)` (`a ≤ b`) of `companionUnitriang n x`. -/
@[expose]
noncomputable def companionUnitriangInv {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    Matrix (Fin n) (Fin n) R :=
  fun a b ↦ if a.val ≤ b.val then x ^ (b.val - a.val) else 0

/-- Right-inverse identity `companionUnitriang n x * companionUnitriangInv n x = 1`. -/
theorem companionUnitriang_mul_inv {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    companionUnitriang n x * companionUnitriangInv n x = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · simp [companionUnitriang, companionUnitriangInv]
    · intro k _ hka
      simp only [companionUnitriang, companionUnitriangInv]
      have hne : a.val ≠ k.val := fun h ↦ hka (Fin.ext h).symm
      rw [ite_eq_right hne]
      by_cases h1 : a.val + 1 = k.val
      · rw [ite_eq_left h1, ite_eq_right (by omega), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
  · rw [ite_eq_right hab]
    by_cases hle : a.val < b.val
    · have ha1_lt : a.val + 1 < n := by have := b.2; omega
      let a1 : Fin n := ⟨a.val + 1, ha1_lt⟩
      have hpair : ∀ k : Fin n, k ≠ a → k ≠ a1 →
          companionUnitriang n x a k * companionUnitriangInv n x k b = 0 := by
        intro k hka hka1
        have h1 : a.val ≠ k.val := fun h ↦ hka (Fin.ext h.symm)
        have h2 : a.val + 1 ≠ k.val := fun h ↦ hka1 (Fin.ext h.symm)
        simp [companionUnitriang, h1, h2]
      have ha_ne_a1 : a ≠ a1 := by
        intro h; have := congrArg Fin.val h; dsimp [a1] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha_ne_a1.symm, Finset.mem_univ a1⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase a).erase a1,
          companionUnitriang n x a k * companionUnitriangInv n x k b = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases Finset.mem_erase.mp hk with ⟨hk1, hk2⟩
        exact hpair k (Finset.mem_erase.mp hk2).1 hk1
      rw [hrest, add_zero]
      have hterm1 : companionUnitriang n x a a * companionUnitriangInv n x a b =
          x ^ (b.val - a.val) := by
        simp [companionUnitriang, companionUnitriangInv, le_of_lt hle]
      have hterm2 : companionUnitriang n x a a1 * companionUnitriangInv n x a1 b =
          -x * x ^ (b.val - (a.val + 1)) := by
        have ha1_le : a1.val ≤ b.val := by dsimp [a1]; omega
        simp [companionUnitriang, companionUnitriangInv, a1, ha1_le]
      rw [hterm1, hterm2]
      have hexp : b.val - a.val = (b.val - (a.val + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · have hgt : b.val < a.val := by
        have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        omega
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [companionUnitriang, companionUnitriangInv]
      by_cases h1 : a.val = k.val
      · rw [ite_eq_left h1, ite_eq_right (by omega), mul_zero]
      · rw [ite_eq_right h1]
        by_cases h2 : a.val + 1 = k.val
        · rw [ite_eq_left h2, ite_eq_right (by omega), mul_zero]
        · rw [ite_eq_right h2, zero_mul]

/-- Left-inverse identity `companionUnitriangInv n x * companionUnitriang n x = 1`. -/
theorem inv_mul_companionUnitriang {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    companionUnitriangInv n x * companionUnitriang n x = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · simp [companionUnitriang, companionUnitriangInv]
    · intro k _ hka
      simp only [companionUnitriang, companionUnitriangInv]
      by_cases hak : a.val ≤ k.val
      · have hlt : a.val < k.val := lt_of_le_of_ne hak (fun h ↦ hka (Fin.ext h.symm))
        rw [ite_eq_left hak, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
      · rw [ite_eq_right hak, zero_mul]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ a))
  · rw [ite_eq_right hab]
    by_cases hle : a.val < b.val
    · have hb_pos : 1 ≤ b.val := by omega
      let b0 : Fin n := ⟨b.val - 1, by have := b.2; omega⟩
      have hb_ne_b0 : b ≠ b0 := by
        intro h; have := congrArg Fin.val h; dsimp [b0] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hb_ne_b0, Finset.mem_univ b⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase b0).erase b,
          companionUnitriangInv n x a k * companionUnitriang n x k b = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rcases Finset.mem_erase.mp hk with ⟨hkb, hk0⟩
        have hkb0 : k ≠ b0 := (Finset.mem_erase.mp hk0).1
        have h1 : k.val ≠ b.val := fun h ↦ hkb (Fin.ext h)
        have h2 : k.val + 1 ≠ b.val := by
          intro h; apply hkb0; ext; dsimp [b0]; omega
        simp [companionUnitriang, h1, h2]
      rw [hrest, add_zero]
      have ht1 : companionUnitriangInv n x a b0 * companionUnitriang n x b0 b =
          x ^ (b0.val - a.val) * (-x) := by
        have ha_le : a.val ≤ b0.val := by dsimp [b0]; omega
        have hne1 : b0.val ≠ b.val := by dsimp [b0]; omega
        have heq2 : b0.val + 1 = b.val := by dsimp [b0]; omega
        simp [companionUnitriang, companionUnitriangInv, ha_le, hne1, heq2]
      have ht2 : companionUnitriangInv n x a b * companionUnitriang n x b b =
          x ^ (b.val - a.val) := by
        simp [companionUnitriang, companionUnitriangInv, le_of_lt hle]
      rw [ht1, ht2]
      have hexp : b.val - a.val = (b0.val - a.val) + 1 := by dsimp [b0]; omega
      rw [hexp, pow_succ]
      ring
    · have hgt : b.val < a.val := by
        have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
        omega
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hak : a.val ≤ k.val
      · have h1 : k.val ≠ b.val := by omega
        have h2 : k.val + 1 ≠ b.val := by omega
        simp [companionUnitriang, h1, h2]
      · simp [companionUnitriangInv, hak]

private noncomputable def companionBlockDiag (K : Type*) [CommRing K] (m q : ℕ) :
    Matrix (Fin m × Fin q) (Fin m × Fin q) (MvPolynomial (Fin m) K) :=
  Matrix.of fun p₁ p₂ ↦
    if p₁.1 = p₂.1 then companionUnitriang q (MvPolynomial.X p₁.1) p₁.2 p₂.2 else 0

private noncomputable def companionBlockDiagInv (K : Type*) [CommRing K] (m q : ℕ) :
    Matrix (Fin m × Fin q) (Fin m × Fin q) (MvPolynomial (Fin m) K) :=
  Matrix.of fun p₁ p₂ ↦
    if p₁.1 = p₂.1 then companionUnitriangInv q (MvPolynomial.X p₁.1) p₁.2 p₂.2 else 0

private theorem companionBlockDiag_mul_inv (K : Type*) [CommRing K] (m q : ℕ) :
    companionBlockDiag K m q * companionBlockDiagInv K m q = 1 := by
  refine Matrix.ext fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [Finset.sum_eq_single i₁]
    · have h1 := congrFun
        (congrFun (companionUnitriang_mul_inv q (MvPolynomial.X i₁ : MvPolynomial (Fin m) K)) k₁)
        k₂
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simpa [companionBlockDiag, companionBlockDiagInv, Prod.ext_iff] using h1
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [companionBlockDiag, Ne.symm hji]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
  · rw [ite_eq_right (fun h ↦ hi (Prod.ext_iff.mp h).1)]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hij : i₁ = j
    · subst hij; simp [companionBlockDiagInv, hi]
    · simp [companionBlockDiag, hij]

private theorem companionBlockDiagInv_mul (K : Type*) [CommRing K] (m q : ℕ) :
    companionBlockDiagInv K m q * companionBlockDiag K m q = 1 := by
  refine Matrix.ext fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hi : i₁ = i₂
  · subst hi
    rw [Finset.sum_eq_single i₁]
    · have h1 := congrFun
        (congrFun (inv_mul_companionUnitriang q (MvPolynomial.X i₁ : MvPolynomial (Fin m) K)) k₁)
        k₂
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simpa [companionBlockDiag, companionBlockDiagInv, Prod.ext_iff] using h1
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [companionBlockDiagInv, Ne.symm hji]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
  · rw [ite_eq_right (fun h ↦ hi (Prod.ext_iff.mp h).1)]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hij : i₁ = j
    · subst hij; simp [companionBlockDiag, hi]
    · simp [companionBlockDiagInv, hij]

private theorem companionBlockDiag_det (K : Type*) [CommRing K] (m q : ℕ) :
    (companionBlockDiag K m q).det = 1 := by
  let lexEquiv : (Fin m × Fin q) ≃ Fin (m * q) := finProdFinEquiv
  rw [← Matrix.det_submatrix_equiv_self lexEquiv.symm, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun a _ ↦ ?_
    simp [companionBlockDiag, companionUnitriang, Matrix.submatrix_apply]
  · intro a b hlt
    change b.val < a.val at hlt
    let p₁ := lexEquiv.symm a
    let p₂ := lexEquiv.symm b
    change companionBlockDiag K m q p₁ p₂ = 0
    by_cases hi : p₁.1 = p₂.1
    · simp only [companionBlockDiag, Matrix.of_apply, hi, ↓reduceIte]
      have hk_gt : p₂.2.val < p₁.2.val := by
        have ha : finProdFinEquiv p₁ = a := lexEquiv.apply_symm_apply a
        have hb : finProdFinEquiv p₂ = b := lexEquiv.apply_symm_apply b
        have hva : a.val = p₁.1.val * q + p₁.2.val := by
          rw [← ha]; simp [finProdFinEquiv]; ring
        have hvb : b.val = p₂.1.val * q + p₂.2.val := by
          rw [← hb]; simp [finProdFinEquiv]; ring
        rw [hi] at hva; omega
      have h1 : p₁.2.val ≠ p₂.2.val := by omega
      have h2 : p₁.2.val + 1 ≠ p₂.2.val := by omega
      simp [companionUnitriang, h1, h2]
    · simp [companionBlockDiag, hi]

private theorem companion_schur_sum (K : Type*) [CommRing K] {m d : ℕ} (hd : 2 ≤ d) :
    let q := d - 1
    let B_row : Matrix Unit (Fin m × Fin q) (MvPolynomial (Fin m) K) :=
      Matrix.of fun _ p ↦ if p.2.val = 0 then -MvPolynomial.X p.1 else 0
    let C_col : Matrix (Fin m × Fin q) Unit (MvPolynomial (Fin m) K) :=
      Matrix.of fun p _ ↦ if p.2.val = q - 1 then MvPolynomial.X p.1 else 0
    (B_row * companionBlockDiagInv K m q * C_col) () () = -powerSum K m d := by
  intro q B_row C_col
  have hq : 1 ≤ q := by omega
  have hinner : ∀ (i : Fin m) (k : Fin q),
      (∑ i' : Fin m, ∑ k' : Fin q,
        B_row () (i', k') * companionBlockDiagInv K m q (i', k') (i, k)) =
        -(MvPolynomial.X i) ^ (k.val + 1) := by
    intro i k
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single ⟨0, hq⟩]
      · simp only [B_row, companionBlockDiagInv, companionUnitriangInv, Matrix.of_apply, ↓reduceIte,
          Nat.zero_le, Nat.sub_zero]
        rw [pow_succ']
        ring
      · intro k' _ hk0
        have hkv : k'.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        simp [B_row, hkv]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro i' _ hii'
      refine Finset.sum_eq_zero fun k' _ ↦ ?_
      simp [companionBlockDiagInv, hii']
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  unfold powerSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single ⟨q - 1, by omega⟩]
  · rw [hinner]
    simp only [C_col, Matrix.of_apply, ↓reduceIte]
    have hd_eq : q - 1 + 1 + 1 = d := by omega
    calc
      -MvPolynomial.X i ^ (q - 1 + 1) * MvPolynomial.X i
        = -(MvPolynomial.X i ^ (q - 1 + 1) * MvPolynomial.X i) := by ring
      _ = -MvPolynomial.X i ^ d := by rw [← pow_succ, hd_eq]
  · intro k _ hkq
    have hkv : k.val ≠ q - 1 := fun h ↦ hkq (Fin.ext h)
    simp [C_col, hkv]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- **Matching Quadratic Upper Bound (`hasDetRep_powerSum`)**:
For every commutative ring `K`, `m ≥ 0`, and `d ≥ 2`, `powerSum K m d = ∑_{i=1}^m X_i^d` has an
explicit exact affine determinantal representation of size `m * (d - 1) + 1` (hence `O(n²)`
for `d = m = n`), witnessing non-vacuity and quadratic asymptotic tightness in the nonsymmetric
model. -/
theorem hasDetRep_powerSum (K : Type*) [CommRing K] {m d : ℕ} (hd : 2 ≤ d) :
    HasDetRep K (powerSum K m d) (m * (d - 1) + 1) := by
  let q := d - 1
  have hcard : Fintype.card (Unit ⊕ (Fin m × Fin q)) = m * (d - 1) + 1 := by
    simp [q, Fintype.card_sum, Fintype.card_prod]
    omega
  let eIdx : (Unit ⊕ (Fin m × Fin q)) ≃ Fin (m * (d - 1) + 1) :=
    (Fintype.equivFin (Unit ⊕ (Fin m × Fin q))).trans (finCongr hcard)
  let A0_blk : Matrix (Unit ⊕ (Fin m × Fin q)) (Unit ⊕ (Fin m × Fin q)) K :=
    Matrix.fromBlocks 0 0 0 (Matrix.of fun p₁ p₂ ↦
      if p₁.1 = p₂.1 ∧ p₁.2 = p₂.2 then 1 else 0)
  let Ai_blk : Fin m → Matrix (Unit ⊕ (Fin m × Fin q)) (Unit ⊕ (Fin m × Fin q)) K := fun i ↦
    Matrix.fromBlocks 0
      (Matrix.of fun _ p ↦ if p.1 = i ∧ p.2.val = 0 then -1 else 0)
      (Matrix.of fun p _ ↦ if p.1 = i ∧ p.2.val = q - 1 then 1 else 0)
      (Matrix.of fun p₁ p₂ ↦ if p₁.1 = i ∧ p₂.1 = i ∧ p₁.2.val + 1 = p₂.2.val then -1 else 0)
  let P : AffineMatrixPencil K m (m * (d - 1) + 1) :=
    { constMat := A0_blk.submatrix eIdx.symm eIdx.symm
      varMat := fun i ↦ (Ai_blk i).submatrix eIdx.symm eIdx.symm }
  refine ⟨P, ?_⟩
  unfold AffineMatrixPencil.evalPoly
  let D_mat := companionBlockDiag K m q
  let D_inv := companionBlockDiagInv K m q
  let B_row : Matrix Unit (Fin m × Fin q) (MvPolynomial (Fin m) K) :=
    Matrix.of fun _ p ↦ if p.2.val = 0 then -MvPolynomial.X p.1 else 0
  let C_col : Matrix (Fin m × Fin q) Unit (MvPolynomial (Fin m) K) :=
    Matrix.of fun p _ ↦ if p.2.val = q - 1 then MvPolynomial.X p.1 else 0
  let M_blk : Matrix (Unit ⊕ (Fin m × Fin q)) (Unit ⊕ (Fin m × Fin q)) (MvPolynomial (Fin m) K) :=
    Matrix.fromBlocks 0 B_row C_col D_mat
  have hP_sub : P.toPolyMatrix = M_blk.submatrix eIdx.symm eIdx.symm := by
    refine Matrix.ext fun r s ↦ ?_
    simp only [AffineMatrixPencil.toPolyMatrix, P, Matrix.add_apply, Matrix.map_apply,
      Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rcases eIdx.symm r with (u | ⟨i₁, k₁⟩) <;>
      rcases eIdx.symm s with (v | ⟨i₂, k₂⟩)
    · simp [A0_blk, Ai_blk, M_blk]
    · simp only [A0_blk, Ai_blk, M_blk, B_row, Matrix.fromBlocks_apply₁₂, Matrix.of_apply,
        Matrix.zero_apply, map_zero, zero_add]
      by_cases hk0 : k₂.val = 0
      · rw [ite_eq_left hk0, Finset.sum_eq_single i₂]
        · simp [hk0]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₂))
      · rw [ite_eq_right hk0]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hk0]
    · simp only [A0_blk, Ai_blk, M_blk, C_col, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
        Matrix.zero_apply, map_zero, zero_add]
      by_cases hkq : k₁.val = q - 1
      · rw [ite_eq_left hkq, Finset.sum_eq_single i₁]
        · simp [hkq]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
      · rw [ite_eq_right hkq]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hkq]
    · simp only [A0_blk, Ai_blk, M_blk, D_mat, companionBlockDiag, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [ite_eq_left rfl]
        by_cases hk_eq : k₁ = k₂
        · subst hk_eq
          have hsum0 : (∑ j : Fin m, MvPolynomial.X j *
              MvPolynomial.C (if i₁ = j ∧ i₁ = j ∧ k₁.val + 1 = k₁.val then (-1 : K) else 0)) =
              0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp
          rw [hsum0, add_zero]
          simp [companionUnitriang]
        · have hkv_ne : k₁.val ≠ k₂.val := fun h ↦ hk_eq (Fin.ext h)
          simp only [true_and, hk_eq, ↓reduceIte, map_zero, zero_add, companionUnitriang, hkv_ne]
          by_cases hk1 : k₁.val + 1 = k₂.val
          · rw [ite_eq_left hk1, Finset.sum_eq_single i₁]
            · simp [hk1]
            · intro j _ hji; simp [Ne.symm hji]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
          · rw [ite_eq_right hk1]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [hk1]
      · rw [ite_eq_right hi, ite_eq_right (fun h ↦ hi h.1), map_zero, zero_add]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬(i₁ = j ∧ i₂ = j ∧ k₁.val + 1 = k₂.val) := by
          rintro ⟨rfl, h2, _⟩; exact hi h2.symm
        simp [hnot]
  rw [hP_sub, Matrix.det_submatrix_equiv_self eIdx.symm]
  let instInvD : Invertible D_mat :=
    ⟨D_inv, companionBlockDiagInv_mul K m q, companionBlockDiag_mul_inv K m q⟩
  have hdet_blk : M_blk.det = D_mat.det * (0 - B_row * D_inv * C_col).det :=
    @Matrix.det_fromBlocks₂₂ Unit (Fin m × Fin q) (MvPolynomial (Fin m) K) _ _ _ _ _
      0 B_row C_col D_mat instInvD
  rw [hdet_blk, companionBlockDiag_det K m q, one_mul, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub]
  change -((B_row * D_inv * C_col) () ()) = powerSum K m d
  rw [companion_schur_sum K hd, neg_neg]

/-- Matching quadratic upper bound on `Cslib.Circuits.Arithmetic.determinantalComplexity`. -/
theorem determinantalComplexity_powerSum_le (K : Type*) [CommRing K] {m d : ℕ} (hd : 2 ≤ d) :
    Cslib.Circuits.Arithmetic.determinantalComplexity (powerSum K m d) ≤ (m * (d - 1) + 1 : ℕ) :=
  Cslib.Circuits.Arithmetic.determinantalComplexity_le
    ((hasDetRep_iff_hasDeterminantalRepresentation (powerSum K m d)).mp (hasDetRep_powerSum K hd))

/-- **Matching Symmetric Quadratic Upper Bound (`hasSymDetRep_powerSum`)**:
Over any field `K` of characteristic zero, `powerSum K m d` admits an explicit symmetric affine
determinantal representation of size `2 * m * (d - 1) + 1` (hence `O(n²)` for `d = m = n`),
witnessing non-vacuity and quadratic asymptotic tightness in the symmetric model. -/
theorem hasSymDetRep_powerSum (K : Type*) [Field K] [CharZero K] {m d : ℕ} (hd : 2 ≤ d) :
    HasSymDetRep K (powerSum K m d) (2 * m * (d - 1) + 1) := by
  let q := d - 1
  have hcard : Fintype.card (Unit ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin q))) =
      2 * m * (d - 1) + 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
    dsimp only [q]
    ring
  let eIdx : (Unit ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin q))) ≃ Fin (2 * m * (d - 1) + 1) :=
    (Fintype.equivFin (Unit ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin q)))).trans (finCongr hcard)
  let J_K : Matrix ((Fin m × Fin q) ⊕ (Fin m × Fin q)) ((Fin m × Fin q) ⊕ (Fin m × Fin q)) K :=
    Matrix.fromBlocks 0 1 1 0
  have hJ_sq : J_K * J_K = 1 := by simp [J_K, Matrix.fromBlocks_multiply]
  let σ₀ : K := J_K.det
  have hσ_sq : σ₀ * σ₀ = 1 := by
    dsimp only [σ₀]
    rw [← Matrix.det_mul, hJ_sq, Matrix.det_one]
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero
  let c : K := σ₀ * (2 : K)⁻¹
  let A0_blk : Matrix (Unit ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin q)))
      (Unit ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin q))) K :=
    Matrix.fromBlocks 0 0 0 J_K
  let u_blk : Fin m → Matrix Unit ((Fin m × Fin q) ⊕ (Fin m × Fin q)) K := fun i ↦
    Matrix.of fun _ z ↦
      match z with
      | Sum.inl p => if p.1 = i ∧ p.2.val = 0 then -c else 0
      | Sum.inr p => if p.1 = i ∧ p.2.val = q - 1 then 1 else 0
  let d_blk : Fin m → Matrix (Fin m × Fin q) (Fin m × Fin q) K := fun i ↦
    Matrix.of fun p₁ p₂ ↦
      if p₁.1 = i ∧ p₂.1 = i ∧ p₁.2.val + 1 = p₂.2.val then -1 else 0
  let Ai_blk : Fin m → Matrix (Unit ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin q)))
      (Unit ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin q))) K := fun i ↦
    Matrix.fromBlocks 0 (u_blk i) (u_blk i).transpose
      (Matrix.fromBlocks 0 (d_blk i).transpose (d_blk i) 0)
  let P : AffineMatrixPencil K m (2 * m * (d - 1) + 1) :=
    { constMat := A0_blk.submatrix eIdx.symm eIdx.symm
      varMat := fun i ↦ (Ai_blk i).submatrix eIdx.symm eIdx.symm }
  have hsym : P.IsSymmetric := by
    refine ⟨?_, fun i ↦ ?_⟩
    · refine Matrix.ext fun r s ↦ ?_
      simp only [P, A0_blk, J_K, Matrix.transpose_apply, Matrix.submatrix_apply]
      rcases eIdx.symm r with (_ | (_ | _)) <;> rcases eIdx.symm s with (_ | (_ | _)) <;>
        simp [Matrix.one_apply, eq_comm]
    · refine Matrix.ext fun r s ↦ ?_
      simp only [P, Ai_blk, Matrix.transpose_apply, Matrix.submatrix_apply]
      rcases eIdx.symm r with (_ | (_ | _)) <;> rcases eIdx.symm s with (_ | (_ | _)) <;>
        simp
  refine ⟨P, hsym, ?_⟩
  unfold AffineMatrixPencil.evalPoly
  let D_mat := companionBlockDiag K m q
  let D_inv := companionBlockDiagInv K m q
  let B_row : Matrix Unit (Fin m × Fin q) (MvPolynomial (Fin m) K) :=
    Matrix.of fun _ p ↦ if p.2.val = 0 then -MvPolynomial.X p.1 else 0
  let C_col : Matrix (Fin m × Fin q) Unit (MvPolynomial (Fin m) K) :=
    Matrix.of fun p _ ↦ if p.2.val = q - 1 then MvPolynomial.X p.1 else 0
  let U_row : Matrix Unit ((Fin m × Fin q) ⊕ (Fin m × Fin q)) (MvPolynomial (Fin m) K) :=
    Matrix.of fun _ z ↦
      match z with
      | Sum.inl p => MvPolynomial.C c * B_row () p
      | Sum.inr p => C_col p ()
  let S_big : Matrix ((Fin m × Fin q) ⊕ (Fin m × Fin q)) ((Fin m × Fin q) ⊕ (Fin m × Fin q))
      (MvPolynomial (Fin m) K) := Matrix.fromBlocks 0 D_mat.transpose D_mat 0
  let S_inv : Matrix ((Fin m × Fin q) ⊕ (Fin m × Fin q)) ((Fin m × Fin q) ⊕ (Fin m × Fin q))
      (MvPolynomial (Fin m) K) := Matrix.fromBlocks 0 D_inv D_inv.transpose 0
  let M_blk : Matrix (Unit ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin q)))
      (Unit ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin q))) (MvPolynomial (Fin m) K) :=
    Matrix.fromBlocks 0 U_row U_row.transpose S_big
  have hP_sub : P.toPolyMatrix = M_blk.submatrix eIdx.symm eIdx.symm := by
    refine Matrix.ext fun r s ↦ ?_
    simp only [AffineMatrixPencil.toPolyMatrix, P, Matrix.add_apply, Matrix.map_apply,
      Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rcases eIdx.symm r with (u | (⟨i₁, k₁⟩ | ⟨i₁, k₁⟩)) <;>
      rcases eIdx.symm s with (v | (⟨i₂, k₂⟩ | ⟨i₂, k₂⟩))
    · simp [A0_blk, Ai_blk, M_blk]
    · simp only [A0_blk, Ai_blk, u_blk, M_blk, U_row, B_row, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply, Matrix.zero_apply, map_zero, zero_add]
      by_cases hk0 : k₂.val = 0
      · rw [ite_eq_left hk0, Finset.sum_eq_single i₂]
        · simp [hk0]; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₂))
      · rw [ite_eq_right hk0, mul_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hk0]
    · simp only [A0_blk, Ai_blk, u_blk, M_blk, U_row, C_col, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply, Matrix.zero_apply, map_zero, zero_add]
      by_cases hkq : k₂.val = q - 1
      · rw [ite_eq_left hkq, Finset.sum_eq_single i₂]
        · simp [hkq]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₂))
      · rw [ite_eq_right hkq]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hkq]
    · simp only [A0_blk, Ai_blk, u_blk, M_blk, U_row, B_row, Matrix.fromBlocks_apply₂₁,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply, map_zero, zero_add]
      by_cases hk0 : k₁.val = 0
      · rw [ite_eq_left hk0, Finset.sum_eq_single i₁]
        · simp [hk0]; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
      · rw [ite_eq_right hk0, mul_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hk0]
    · simp [A0_blk, Ai_blk, J_K, M_blk, S_big]
    · simp only [A0_blk, Ai_blk, d_blk, J_K, M_blk, S_big, D_mat, companionBlockDiag,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
      by_cases hi : i₂ = i₁
      · subst hi
        rw [ite_eq_left rfl]
        by_cases hk_eq : k₂ = k₁
        · subst hk_eq
          have hsum0 : (∑ j : Fin m, MvPolynomial.X j *
              MvPolynomial.C (if i₂ = j ∧ i₂ = j ∧ k₂.val + 1 = k₂.val then (-1 : K) else 0)) =
              0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp
          rw [hsum0, add_zero]
          simp [companionUnitriang]
        · have hkv_ne : k₂.val ≠ k₁.val := fun h ↦ hk_eq (Fin.ext h)
          have hkv_ne' : k₁ ≠ k₂ := Ne.symm hk_eq
          simp only [true_and, hkv_ne', ↓reduceIte, map_zero, zero_add, companionUnitriang, hkv_ne]
          by_cases hk1 : k₂.val + 1 = k₁.val
          · rw [ite_eq_left hk1, Finset.sum_eq_single i₂]
            · simp [hk1]
            · intro j _ hji; simp [Ne.symm hji]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ i₂))
          · rw [ite_eq_right hk1]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [hk1]
      · have hi' : i₁ ≠ i₂ := Ne.symm hi
        rw [ite_eq_right hi, ite_eq_right (fun h ↦ hi' h.1), map_zero, zero_add]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬(i₂ = j ∧ i₁ = j ∧ k₂.val + 1 = k₁.val) := by
          rintro ⟨rfl, h2, _⟩; exact hi h2.symm
        simp [hnot]
    · simp only [A0_blk, Ai_blk, u_blk, J_K, M_blk, U_row, C_col, Matrix.fromBlocks_apply₂₁,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply, map_zero, zero_add]
      by_cases hkq : k₁.val = q - 1
      · rw [ite_eq_left hkq, Finset.sum_eq_single i₁]
        · simp [hkq]
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
      · rw [ite_eq_right hkq]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hkq]
    · simp only [A0_blk, Ai_blk, d_blk, J_K, M_blk, S_big, D_mat, companionBlockDiag,
        Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.one_apply,
        Prod.ext_iff]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [ite_eq_left rfl]
        by_cases hk_eq : k₁ = k₂
        · subst hk_eq
          have hsum0 : (∑ j : Fin m, MvPolynomial.X j *
              MvPolynomial.C (if i₁ = j ∧ i₁ = j ∧ k₁.val + 1 = k₁.val then (-1 : K) else 0)) =
              0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp
          rw [hsum0, add_zero]
          simp [companionUnitriang]
        · have hkv_ne : k₁.val ≠ k₂.val := fun h ↦ hk_eq (Fin.ext h)
          simp only [true_and, hk_eq, ↓reduceIte, map_zero, zero_add, companionUnitriang, hkv_ne]
          by_cases hk1 : k₁.val + 1 = k₂.val
          · rw [ite_eq_left hk1, Finset.sum_eq_single i₁]
            · simp [hk1]
            · intro j _ hji; simp [Ne.symm hji]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ i₁))
          · rw [ite_eq_right hk1]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            simp [hk1]
      · rw [ite_eq_right hi, ite_eq_right (fun h ↦ hi h.1), map_zero, zero_add]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnot : ¬(i₁ = j ∧ i₂ = j ∧ k₁.val + 1 = k₂.val) := by
          rintro ⟨rfl, h2, _⟩; exact hi h2.symm
        simp [hnot]
    · simp [A0_blk, Ai_blk, J_K, M_blk, S_big]
  rw [hP_sub, Matrix.det_submatrix_equiv_self eIdx.symm]
  have hD_mul : D_mat * D_inv = 1 := companionBlockDiag_mul_inv K m q
  have hinv_D : D_inv * D_mat = 1 := companionBlockDiagInv_mul K m q
  have hD_det : D_mat.det = 1 := companionBlockDiag_det K m q
  have hS_mul : S_big * S_inv = 1 := by
    have hDt : D_mat.transpose * D_inv.transpose = 1 := by
      rw [← Matrix.transpose_mul, hinv_D, Matrix.transpose_one]
    simp [S_big, S_inv, Matrix.fromBlocks_multiply, hDt, hD_mul]
  have hinv_S : S_inv * S_big = 1 := by
    have hDt : D_inv.transpose * D_mat.transpose = 1 := by
      rw [← Matrix.transpose_mul, hD_mul, Matrix.transpose_one]
    simp [S_big, S_inv, Matrix.fromBlocks_multiply, hinv_D, hDt]
  have hS_det : S_big.det = MvPolynomial.C σ₀ := by
    let J_R : Matrix ((Fin m × Fin q) ⊕ (Fin m × Fin q)) ((Fin m × Fin q) ⊕ (Fin m × Fin q))
        (MvPolynomial (Fin m) K) := Matrix.fromBlocks 0 1 1 0
    have hS_prod : J_R * Matrix.fromBlocks D_mat 0 0 D_mat.transpose = S_big := by
      simp [J_R, S_big, Matrix.fromBlocks_multiply]
    have hJ_map : J_R = ((MvPolynomial.C : K →+* MvPolynomial (Fin m) K).mapMatrix J_K) := by
      refine Matrix.ext fun z₁ z₂ ↦ ?_
      rcases z₁ with (_ | _) <;> rcases z₂ with (_ | _) <;>
        simp [J_R, J_K, Matrix.one_apply, apply_ite]
    rw [← hS_prod, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose,
        hD_det, mul_one, mul_one, hJ_map, ← RingHom.map_det]
  let instInvS : Invertible S_big := ⟨S_inv, hinv_S, hS_mul⟩
  have hdet_blk : M_blk.det = S_big.det * (0 - U_row * S_inv * U_row.transpose).det :=
    @Matrix.det_fromBlocks₂₂ Unit ((Fin m × Fin q) ⊕ (Fin m × Fin q)) (MvPolynomial (Fin m) K)
      _ _ _ _ _ 0 U_row U_row.transpose S_big instInvS
  rw [hdet_blk, hS_det, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub]
  have hquad : (U_row * S_inv * U_row.transpose) () () =
      MvPolynomial.C (2 * c) * (-powerSum K m d) := by
    have hbdc : (B_row * D_inv * C_col) () () = -powerSum K m d := companion_schur_sum K hd
    have hUS_inl : ∀ p : Fin m × Fin q,
        (U_row * S_inv) () (Sum.inl p) = (C_col.transpose * D_inv.transpose) () p := by
      intro p
      simp [U_row, S_inv, Matrix.mul_apply, Fintype.sum_sum_type]
    have hUS_inr : ∀ p : Fin m × Fin q,
        (U_row * S_inv) () (Sum.inr p) = MvPolynomial.C c * (B_row * D_inv) () p := by
      intro p
      simp [U_row, S_inv, Matrix.mul_apply, Fintype.sum_sum_type, Finset.mul_sum, mul_assoc]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [hUS_inl, hUS_inr]
    have h1 : (∑ p : Fin m × Fin q, (C_col.transpose * D_inv.transpose) () p *
        U_row.transpose (Sum.inl p) ()) =
        MvPolynomial.C c * (B_row * D_inv * C_col) () () := by
      simp only [U_row, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
      calc
        (∑ p : Fin m × Fin q,
            (∑ p' : Fin m × Fin q, C_col p' () * D_inv p p') *
              (MvPolynomial.C c * B_row () p))
          = ∑ p : Fin m × Fin q, ∑ p' : Fin m × Fin q,
              C_col p' () * D_inv p p' * (MvPolynomial.C c * B_row () p) := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_mul _ _ _
        _ = ∑ p' : Fin m × Fin q, ∑ p : Fin m × Fin q,
              C_col p' () * D_inv p p' * (MvPolynomial.C c * B_row () p) :=
            Finset.sum_comm
        _ = ∑ p' : Fin m × Fin q,
              MvPolynomial.C c *
                ((∑ p : Fin m × Fin q, B_row () p * D_inv p p') * C_col p' ()) := by
            refine Finset.sum_congr rfl fun p' _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = MvPolynomial.C c *
              ∑ p' : Fin m × Fin q,
                (∑ p : Fin m × Fin q, B_row () p * D_inv p p') * C_col p' () := by
            rw [← Finset.mul_sum]
    have h2 : (∑ p : Fin m × Fin q, MvPolynomial.C c * (B_row * D_inv) () p *
        U_row.transpose (Sum.inr p) ()) =
        MvPolynomial.C c * (B_row * D_inv * C_col) () () := by
      simp only [U_row, Matrix.transpose_apply, Matrix.of_apply]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have h2c : (2 * c : K) = c + c := by ring
    rw [h1, h2, hbdc, h2c, map_add]
    ring
  change MvPolynomial.C σ₀ * -((U_row * S_inv * U_row.transpose) () ()) = powerSum K m d
  rw [hquad]
  have hc_cancel : σ₀ * (2 * c) = 1 := by
    dsimp only [c]
    calc
      σ₀ * (2 * (σ₀ * (2 : K)⁻¹)) = (σ₀ * σ₀) * (2 * (2 : K)⁻¹) := by ring
      _ = 1 * 1 := by rw [hσ_sq, mul_inv_cancel₀ h2_ne]
      _ = 1 := mul_one 1
  calc
    MvPolynomial.C σ₀ * -(MvPolynomial.C (2 * c) * -powerSum K m d)
      = (MvPolynomial.C σ₀ * MvPolynomial.C (2 * c)) * powerSum K m d := by ring
    _ = MvPolynomial.C (σ₀ * (2 * c)) * powerSum K m d := by rw [← map_mul]
    _ = powerSum K m d := by rw [hc_cancel, map_one, one_mul]

/-- Matching symmetric quadratic upper bound on `symDeterminantalComplexity`. -/
theorem symDeterminantalComplexity_powerSum_le (K : Type*) [Field K] [CharZero K] {m d : ℕ}
    (hd : 2 ≤ d) :
    symDeterminantalComplexity (powerSum K m d) ≤ (2 * m * (d - 1) + 1 : ℕ) :=
  iInf₂_le (2 * m * (d - 1) + 1) (hasSymDetRep_powerSum K hd)

/-! ## 2. Positive-Characteristic Sharpness -/

/-- Over a commutative ring of prime characteristic `p`, for `d = p ^ k`, the Frobenius identity
gives `powerSum K m (p ^ k) = (∑ i, X_i) ^ (p ^ k)`, admitting a diagonal symmetric determinantal
representation of linear size `p ^ k`. -/
theorem hasSymDetRep_powerSum_charP (K : Type*) [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (m k : ℕ) :
    HasSymDetRep K (powerSum K m (p ^ k)) (p ^ k) := by
  let P : AffineMatrixPencil K m (p ^ k) :=
    { constMat := 0
      varMat := fun _ ↦ 1 }
  have hsym : P.IsSymmetric := ⟨Matrix.isSymm_zero, fun _ ↦ Matrix.isSymm_one⟩
  refine ⟨P, hsym, ?_⟩
  unfold AffineMatrixPencil.evalPoly
  have hto : P.toPolyMatrix =
      (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) K)) •
        (1 : Matrix (Fin (p ^ k)) _ _) := by
    ext a b
    simp only [AffineMatrixPencil.toPolyMatrix, P, Matrix.add_apply, Matrix.map_apply,
      Matrix.zero_apply, map_zero, zero_add, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, apply_ite, map_one, map_zero, mul_one, mul_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [hto, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have : CharP (MvPolynomial (Fin m) K) p :=
    charP_of_injective_ringHom (MvPolynomial.C_injective (σ := Fin m) (R := K)) p
  unfold powerSum
  exact sum_pow_char_pow p k Finset.univ
    (fun i : Fin m ↦ (MvPolynomial.X i : MvPolynomial (Fin m) K))

/-! ## 3. Tangency Example and Homogenization Lemmas -/

/-- The `2 × 2` upper-triangular tangential pencil `[[x₁, x₂], [0, x₁]]`: along `{x₁ = 0}` with
`x₂ ≠ 0`, it has corank `1` with left kernel `e₂` and right
kernel `e₁`, yet its determinant is `x₁²` (multiplicity `2`), and every kernel pairing
`uᵀ A_i v` vanishes identically. -/
theorem tangency_example_corank_one_vanishing_pairing (K : Type*) [CommRing K] :
    let A : AffineMatrixPencil K 2 2 :=
      { constMat := 0
        varMat := fun i ↦
          if i = 0 then Matrix.of (fun a b : Fin 2 ↦ if a = b then (1 : K) else 0)
          else Matrix.of (fun a b : Fin 2 ↦ if a = 0 ∧ b = 1 then (1 : K) else 0) }
    A.evalPoly = (MvPolynomial.X (0 : Fin 2)) ^ 2 ∧
    (∀ x₂ : K,
      let u : Fin 2 → K := ![0, 1]
      let v : Fin 2 → K := ![1, 0]
      A.evalAt ![0, x₂] *ᵥ v = 0 ∧
      (A.evalAt ![0, x₂]).transpose *ᵥ u = 0 ∧
      (∀ i : Fin 2, dotProduct u (A.varMat i *ᵥ v) = 0) ∧
      (∀ j : Fin 2, MvPolynomial.eval ![0, x₂] (MvPolynomial.pderiv j A.evalPoly) = 0)) := by
  intro A
  have heval : A.evalPoly = (MvPolynomial.X (0 : Fin 2)) ^ 2 := by
    unfold AffineMatrixPencil.evalPoly
    rw [Matrix.det_fin_two]
    simp [AffineMatrixPencil.toPolyMatrix, A, Fin.sum_univ_two]
    ring
  refine ⟨heval, fun x₂ ↦ ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a
    fin_cases a <;>
      simp [AffineMatrixPencil.evalAt, A, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  · ext a
    fin_cases a <;>
      simp [AffineMatrixPencil.evalAt, A, Fin.sum_univ_two, Matrix.mulVec, dotProduct]
  · intro i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro j
    rw [heval, sq, Derivation.leibniz]
    fin_cases j <;> simp [MvPolynomial.pderiv_X]

/-- Degree-`r` homogenization specialization: setting `x₀ = 1` in
`P.homogenize.evalPoly` recovers `P.evalPoly`, and more generally `P.homogenize` evaluates at
`(x₀, x₀ • y)` to `x₀ ^ r * eval y P.evalPoly`. -/
theorem homogenize_eval_scale {R : Type*} [CommRing R] {n r : ℕ}
    (P : AffineMatrixPencil R n r) (x₀ : R) (y : Fin n → R) :
    MvPolynomial.eval (Fin.cons x₀ (fun i ↦ x₀ * y i)) P.homogenize.evalPoly =
      x₀ ^ r * MvPolynomial.eval y P.evalPoly := by
  rw [← P.homogenize.evalAt_det, ← P.evalAt_det]
  have hmat : P.homogenize.evalAt (Fin.cons x₀ (fun i ↦ x₀ * y i)) = x₀ • P.evalAt y := by
    ext a b
    simp only [AffineMatrixPencil.evalAt, AffineMatrixPencil.homogenize, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, Matrix.add_apply,
      Matrix.zero_apply, zero_add, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- Degree lower bound: if `powerSum K m d` (`1 ≤ m`) lies in the
Zariski closure `InZariskiClosureDetRep K (powerSum K m d) r`, then `d ≤ r`. -/
theorem degree_le_of_inZariskiClosureDetRep_powerSum {K : Type*} [Field K] {m d r : ℕ}
    (hm : 1 ≤ m) (h : InZariskiClosureDetRep K (powerSum K m d) r) :
    d ≤ r := by
  by_cases hd0 : d = 0
  · omega
  · have hdeg : d ≤ (powerSum K m d).totalDegree := by
      let i₀ : Fin m := ⟨0, hm⟩
      let mon : Fin m →₀ ℕ := Finsupp.single i₀ d
      have hcoeff : (powerSum K m d).coeff mon = 1 := by
        unfold powerSum
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i₀]
        · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
        · intro j _ hji
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
          intro heq
          have hv := Finsupp.ext_iff.mp heq j
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at hv
          exact hd0 hv
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
      have hmem : mon ∈ (powerSum K m d).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact one_ne_zero
      have hle := MvPolynomial.le_totalDegree hmem
      simpa [mon] using hle
    exact le_trans hdeg h.1

/-- Special-fiber limit covector: for
`Ĝ₀ = X₀^k * ∑_{i=1}^n X_i^n` (in particular `k = r - n`), evaluating the partial derivatives
of `Ĝ₀` at `(1, x*)` where `∑_{i=1}^n (x*_i)^n = 0` gives `∂₀ Ĝ₀(1, x*) = 0` and
`∂_i Ĝ₀(1, x*) = n * (x*_i)^(n - 1)`. -/
theorem specialFiber_pderiv_at_one {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (x : Fin n → K) (hzero : ∑ i : Fin n, (x i) ^ n = 0) :
    let Ftilde : MvPolynomial (Fin (n + 1)) K :=
      ∑ i : Fin n, (MvPolynomial.X i.succ) ^ n
    let G0 : MvPolynomial (Fin (n + 1)) K :=
      (MvPolynomial.X (0 : Fin (n + 1))) ^ k * Ftilde
    MvPolynomial.eval (Fin.cons 1 x) (MvPolynomial.pderiv 0 G0) = 0 ∧
    ∀ i : Fin n,
      MvPolynomial.eval (Fin.cons 1 x) (MvPolynomial.pderiv i.succ G0) =
        (n : K) * (x i) ^ (n - 1) := by
  intro Ftilde G0
  have hF_eval : MvPolynomial.eval (Fin.cons 1 x) Ftilde = 0 := by
    simp only [Ftilde, map_sum, map_pow, MvPolynomial.eval_X, Fin.cons_succ]
    exact hzero
  have hpderiv_pow : ∀ (a b : Fin (n + 1)) (k : ℕ),
      MvPolynomial.pderiv a ((MvPolynomial.X b : MvPolynomial (Fin (n + 1)) K) ^ (k + 1)) =
        if b = a then MvPolynomial.C ((k + 1 : ℕ) : K) * MvPolynomial.X b ^ k else 0 := by
    intro a b k
    induction k with
    | zero =>
      simp only [pow_one, pow_zero, Nat.zero_add, Nat.cast_one, map_one, mul_one,
        MvPolynomial.pderiv_X]
      by_cases hba : b = a
      · subst hba; simp
      · rw [ite_eq_right hba, Pi.single_eq_of_ne hba]
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, ih, MvPolynomial.pderiv_X]
      by_cases hba : b = a
      · subst hba
        simp only [↓reduceIte, Pi.single_eq_same, smul_eq_mul, Nat.cast_add, Nat.cast_one,
          map_add, map_one]
        rw [pow_succ]; ring
      · simp [hba]
  have hF_pderiv0 : MvPolynomial.pderiv (0 : Fin (n + 1)) Ftilde = 0 := by
    dsimp only [Ftilde]
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpow : (MvPolynomial.X i.succ : MvPolynomial (Fin (n + 1)) K) ^ n =
        MvPolynomial.X i.succ ^ ((n - 1) + 1) := by congr 1; omega
    rw [hpow, hpderiv_pow 0 i.succ (n - 1)]
    exact ite_eq_right (Fin.succ_ne_zero i)
  refine ⟨?_, fun i ↦ ?_⟩
  · dsimp only [G0]
    rw [Derivation.leibniz, hF_pderiv0, smul_zero, zero_add, smul_eq_mul, MvPolynomial.eval_mul,
      hF_eval, zero_mul]
  · dsimp only [G0]
    have hX0_pd : MvPolynomial.pderiv i.succ
        ((MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K) ^ k) = 0 := by
      cases k with
      | zero => simp
      | succ k' =>
        rw [hpderiv_pow i.succ 0 k', ite_eq_right (Fin.succ_ne_zero i).symm]
    rw [Derivation.leibniz, hX0_pd, smul_zero, add_zero, smul_eq_mul, MvPolynomial.eval_mul,
      map_pow, MvPolynomial.eval_X, Fin.cons_zero, one_pow, one_mul]
    dsimp only [Ftilde]
    have hpd_n : ∀ b : Fin (n + 1),
        MvPolynomial.pderiv i.succ ((MvPolynomial.X b : MvPolynomial (Fin (n + 1)) K) ^ n) =
          if b = i.succ then MvPolynomial.C (n : K) * MvPolynomial.X b ^ (n - 1) else 0 := by
      intro b
      have hpow : (MvPolynomial.X b : MvPolynomial (Fin (n + 1)) K) ^ n =
          MvPolynomial.X b ^ ((n - 1) + 1) := by congr 1; omega
      rw [hpow, hpderiv_pow i.succ b (n - 1)]
      have hcast : ((n - 1 + 1 : ℕ) : K) = (n : K) := by congr 1; omega
      rw [hcast]
    rw [map_sum, map_sum, Finset.sum_eq_single i]
    · rw [hpd_n i.succ, ite_eq_left rfl]
      simp
    · intro j _ hji
      rw [hpd_n j.succ, ite_eq_right (fun h ↦ hji (Fin.succ_injective _ h)), map_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

end CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
