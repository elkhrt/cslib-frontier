module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduced Vandermonde Matrices, Sylvester Hadamard Matrices, and Small Kernel Vectors

Standalone integer matrix constructions and algebraic bounds:

* `CslibFrontier.reducedVandermonde`: the `(a - 1) × b` integer matrix with entries
  `((i + 1)^j mod a)`, its full-rank property for every `b × b` row-induced submatrix when `a` is
  prime (`reducedVandermonde_submatrix_det_ne_zero`), and the resulting left-kernel support lower
  bound (`card_support_gt_of_vecMul_reducedVandermonde_eq_zero`).
* `CslibFrontier.sylvesterHadamard`: the inductive `2^k × 2^k` Sylvester Hadamard matrix over `ℤ`,
  its explicit bitwise entry formula (`sylvesterHadamard_eq_bitFormula`), entry-magnitude identity
  (`sylvesterHadamard_entry_abs`), row orthogonality (`sylvesterHadamard_mul_transpose`), and exact
  squared-Euclidean-norm scaling (`sum_sq_vecMul_sylvesterHadamard`).
* `CslibFrontier.exists_small_kernel_of_nonneg` and `CslibFrontier.exists_small_kernel_of_abs_le`:
  pigeonhole existence of a nonzero `{-1, 0, 1}` left-kernel vector for bounded integer matrices
  when the column count is sufficiently small relative to the row count.
-/

public section

namespace CslibFrontier

open scoped BigOperators Matrix

/-! ### Reduced Vandermonde Matrices -/

/-- The `(a - 1) × b` integer reduced Vandermonde matrix with entry `((i + 1)^j mod a)`. -/
def reducedVandermonde (a b : ℕ) : Matrix (Fin (a - 1)) (Fin b) ℤ :=
  Matrix.of fun i j ↦ (((i.1 + 1) ^ j.1 % a : ℕ) : ℤ)

theorem reducedVandermonde_apply (a b : ℕ) (i : Fin (a - 1)) (j : Fin b) :
    reducedVandermonde a b i j = (((i.1 + 1) ^ j.1 % a : ℕ) : ℤ) := by
  rfl

theorem reducedVandermonde_nonneg (a b : ℕ) (i : Fin (a - 1)) (j : Fin b) :
    0 ≤ reducedVandermonde a b i j := by
  simp only [reducedVandermonde, Matrix.of_apply]
  exact Nat.cast_nonneg _

theorem reducedVandermonde_lt {a b : ℕ} (ha : 0 < a) (i : Fin (a - 1)) (j : Fin b) :
    reducedVandermonde a b i j < a := by
  simp only [reducedVandermonde, Matrix.of_apply]
  exact_mod_cast Nat.mod_lt _ ha

/-- For prime `a` and `b < a`, every `b × b` row-induced submatrix of `reducedVandermonde a b` has
nonzero integer determinant. -/
theorem reducedVandermonde_submatrix_det_ne_zero {a b : ℕ} (ha : a.Prime)
    {r : Fin b → Fin (a - 1)} (hr : Function.Injective r) :
    ((reducedVandermonde a b).submatrix r id).det ≠ 0 := by
  let _ : Fact a.Prime := ⟨ha⟩
  intro hdet0
  have hmap :
      ((Int.castRingHom (ZMod a)).mapMatrix
        ((reducedVandermonde a b).submatrix r id)).det = 0 := by
    rw [← RingHom.map_det, hdet0, map_zero]
  have hvand :
      (Int.castRingHom (ZMod a)).mapMatrix ((reducedVandermonde a b).submatrix r id) =
        Matrix.vandermonde (fun i : Fin b ↦ (((r i).1 + 1 : ℕ) : ZMod a)) := by
    ext i j
    simp [reducedVandermonde, Matrix.vandermonde_apply]
  rw [hvand, Matrix.det_vandermonde_eq_zero_iff] at hmap
  obtain ⟨i, j, hij, hne⟩ := hmap
  have hlt_i : (r i).1 + 1 < a := by have := (r i).2; omega
  have hlt_j : (r j).1 + 1 < a := by have := (r j).2; omega
  have hval := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt hlt_i, ZMod.val_natCast_of_lt hlt_j] at hval
  exact hne (hr (Fin.ext (by omega)))

/-- If `a` is prime, `b < a`, and `v ∈ ℤ^{a - 1}` is nonzero with `v ᵥ* reducedVandermonde a b = 0`,
then `v` has strictly more than `b` nonzero coordinates. -/
theorem card_support_gt_of_vecMul_reducedVandermonde_eq_zero {a b : ℕ} (ha : a.Prime) (hba : b < a)
    {v : Fin (a - 1) → ℤ} (hv : v ≠ 0) (hmul : v ᵥ* reducedVandermonde a b = 0) :
    b < (Finset.univ.filter fun i : Fin (a - 1) ↦ v i ≠ 0).card := by
  classical
  by_contra hle
  push Not at hle
  set supp : Finset (Fin (a - 1)) := Finset.univ.filter fun i ↦ v i ≠ 0
  have hb_le : b ≤ Fintype.card (Fin (a - 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨S, hsuppS, hScard⟩ := Finset.exists_superset_card_eq hle hb_le
  let e : Fin b ≃ S := (Fintype.equivFinOfCardEq (by simpa using hScard)).symm
  let r : Fin b → Fin (a - 1) := fun i ↦ (e i).1
  have hr : Function.Injective r := fun i j h ↦ e.injective (Subtype.ext h)
  let M : Matrix (Fin b) (Fin b) ℤ := (reducedVandermonde a b).submatrix r id
  let Mq : Matrix (Fin b) (Fin b) ℚ := (Int.castRingHom ℚ).mapMatrix M
  let vq : Fin b → ℚ := fun i ↦ (v (r i) : ℚ)
  have hdet_ne : Mq.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr (reducedVandermonde_submatrix_det_ne_zero ha hr)
  have hmul_sub : Mqᵀ *ᵥ vq = 0 := by
    funext j
    have hj : (v ᵥ* reducedVandermonde a b) j = 0 := congrFun hmul j
    have hsum_eq : ∑ i : Fin b, v (r i) * reducedVandermonde a b (r i) j =
        ∑ k : Fin (a - 1), v k * reducedVandermonde a b k j := by
      have himg : ∑ i : Fin b, v (r i) * reducedVandermonde a b (r i) j =
          ∑ k ∈ S, v k * reducedVandermonde a b k j := by
        refine Finset.sum_bij (fun i _ ↦ r i) (fun i _ ↦ (e i).2)
          (fun i1 _ i2 _ h ↦ hr h) ?_ (fun _ _ ↦ rfl)
        intro k hk
        exact ⟨e.symm ⟨k, hk⟩, Finset.mem_univ _, by simp [r]⟩
      rw [himg]
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ ?_
      have hvk : v k = 0 := by
        by_contra hne
        exact hkS (hsuppS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      simp [hvk]
    have hj_sub : ∑ i : Fin b, v (r i) * reducedVandermonde a b (r i) j = 0 := by
      simpa [Matrix.vecMul, dotProduct] using hsum_eq.trans hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Mq, M, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.submatrix_apply, id_eq, eq_intCast, vq, Pi.zero_apply]
    have hcast : ∑ i : Fin b, (reducedVandermonde a b (r i) j : ℚ) * (v (r i) : ℚ) =
        ((∑ i : Fin b, v (r i) * reducedVandermonde a b (r i) j : ℤ) : ℚ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcast, hj_sub, Int.cast_zero]
  have hvq0 : vq = 0 := by
    have hdetT : Mqᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
    have hunit : IsUnit Mqᵀ.det := isUnit_iff_ne_zero.mpr hdetT
    have hinv := congrArg (Mqᵀ⁻¹ *ᵥ ·) hmul_sub
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit] using hinv
  apply hv
  funext k
  by_cases hvk : v k = 0
  · exact hvk
  · have hkS : k ∈ S := hsuppS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvk⟩)
    let i := e.symm ⟨k, hkS⟩
    have hi : r i = k := by simp [r, i]
    have h0 : (v k : ℚ) = 0 := by
      have := congrFun hvq0 i
      simpa [vq, hi] using this
    exact Int.cast_eq_zero.mp h0

/-! ### Sylvester Hadamard Matrices -/

/-- Equivalence splitting `Fin (2 ^ (k + 1))` into its lower and upper halves of size `2^k`. -/
def splitPowTwoEquiv (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ k) ⊕ Fin (2 ^ k) :=
  (finCongr (by ring : 2 ^ (k + 1) = 2 ^ k + 2 ^ k)).trans finSumFinEquiv.symm

/-- The `2^k × 2^k` Sylvester Hadamard matrix over `ℤ`, defined inductively by `H_0 = [1]` and
`H_{k+1} = [[H_k, -H_k], [H_k, H_k]]`. -/
def sylvesterHadamard : (k : ℕ) → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ
  | 0 => Matrix.of fun _ _ ↦ 1
  | k + 1 =>
    (Matrix.fromBlocks (sylvesterHadamard k) (-sylvesterHadamard k)
      (sylvesterHadamard k) (sylvesterHadamard k)).submatrix
      (splitPowTwoEquiv k) (splitPowTwoEquiv k)

/-- Explicit bitwise entry formula for `sylvesterHadamard k`: `(-1)^m`, where `m` counts bit
positions `b < k` with `r.testBit b = false` and `c.testBit b = true`. -/
def hadamardBitEntry (k r c : ℕ) : ℤ :=
  (-1 : ℤ) ^ ((Finset.range k).filter fun b ↦ (!r.testBit b) && c.testBit b).card

theorem sylvesterHadamard_eq_bitFormula (k : ℕ) (r c : Fin (2 ^ k)) :
    sylvesterHadamard k r c = hadamardBitEntry k r.1 c.1 := by
  induction k with
  | zero => simp [sylvesterHadamard, hadamardBitEntry]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    simp only [sylvesterHadamard, Matrix.submatrix_apply, splitPowTwoEquiv, Equiv.trans_apply,
      finCongr_apply]
    have hsplit : ∀ (x : Fin (2 ^ (k + 1))), (hx : x.1 < 2 ^ k) →
        finSumFinEquiv.symm (Fin.cast hpow x) = Sum.inl ⟨x.1, hx⟩ := fun x hx ↦
      finSumFinEquiv.injective (by simp [Fin.ext_iff])
    have hsplit_ge : ∀ (x : Fin (2 ^ (k + 1))), (hx : 2 ^ k ≤ x.1) →
        finSumFinEquiv.symm (Fin.cast hpow x) = Sum.inr ⟨x.1 - 2 ^ k, by have := x.2; omega⟩ :=
      fun x hx ↦ finSumFinEquiv.injective (by simp [Fin.ext_iff]; omega)
    have htest_lt : ∀ (x : ℕ), x < 2 ^ k → x.testBit k = false := fun x hx ↦ by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]; rfl
    have htest_ge : ∀ (x : ℕ), 2 ^ k ≤ x → x < 2 ^ (k + 1) → x.testBit k = true := by
      intro x hx1 hx2
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpos : 0 < 2 ^ k := by positivity
      have h1 : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : x / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by
        rw [pow_succ, mul_comm] at hx2; exact hx2)
      have hdiv : x / 2 ^ k = 1 := by omega
      simp [hdiv]
    have htest_sub : ∀ (x b : ℕ), 2 ^ k ≤ x → x < 2 ^ (k + 1) → b < k →
        (x - 2 ^ k).testBit b = x.testBit b := by
      intro x b hx1 hx2 hb
      have hsum : x = (x - 2 ^ k) + 2 ^ k := (Nat.sub_add_cancel hx1).symm
      obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hb.le
      have hq_even : 2 ∣ q := by
        have h2 : 2 ^ (b + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 hb
        rw [pow_succ, hq] at h2
        exact (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ b)).mp h2
      obtain ⟨m, rfl⟩ := hq_even
      have hdiv_eq : x / 2 ^ b = (x - 2 ^ k) / 2 ^ b + 2 * m := by
        have hq' : 2 ^ k = (2 * m) * 2 ^ b := by linarith
        have hx_eq : x = (x - 2 ^ k) + (2 * m) * 2 ^ b := by rw [← hq']; exact hsum
        conv_lhs => rw [hx_eq]
        exact Nat.add_mul_div_right (x - 2 ^ k) (2 * m) (Nat.pow_pos (show 0 < 2 by decide))
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv_eq]
      simp [Nat.add_mod]
    have hfilter_succ : ∀ (a d : ℕ),
        ((Finset.range (k + 1)).filter fun b ↦ (!a.testBit b) && d.testBit b).card =
          ((Finset.range k).filter fun b ↦ (!a.testBit b) && d.testBit b).card +
            if (!a.testBit k) && d.testBit k then 1 else 0 := by
      intro a d
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    by_cases hr : r.1 < 2 ^ k <;> by_cases hc : c.1 < 2 ^ k
    · rw [hsplit r hr, hsplit c hc, Matrix.fromBlocks_apply₁₁, ih ⟨r.1, hr⟩ ⟨c.1, hc⟩,
          hadamardBitEntry, hadamardBitEntry, hfilter_succ, htest_lt r.1 hr, htest_lt c.1 hc]
      simp
    · push Not at hc
      rw [hsplit r hr, hsplit_ge c hc, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
          ih ⟨r.1, hr⟩ ⟨c.1 - 2 ^ k, by omega⟩, hadamardBitEntry, hadamardBitEntry,
          hfilter_succ, htest_lt r.1 hr, htest_ge c.1 hc c.2]
      have hfilt : ((Finset.range k).filter fun b ↦ (!r.1.testBit b) && (c.1 - 2 ^ k).testBit b) =
          (Finset.range k).filter fun b ↦ (!r.1.testBit b) && c.1.testBit b :=
        Finset.filter_congr fun b hb ↦ by rw [htest_sub c.1 b hc c.2 (Finset.mem_range.mp hb)]
      rw [hfilt]; simp [pow_succ]
    · push Not at hr
      rw [hsplit_ge r hr, hsplit c hc, Matrix.fromBlocks_apply₂₁,
          ih ⟨r.1 - 2 ^ k, by omega⟩ ⟨c.1, hc⟩, hadamardBitEntry, hadamardBitEntry,
          hfilter_succ, htest_ge r.1 hr r.2, htest_lt c.1 hc]
      have hfilt : ((Finset.range k).filter fun b ↦ (!(r.1 - 2 ^ k).testBit b) && c.1.testBit b) =
          (Finset.range k).filter fun b ↦ (!r.1.testBit b) && c.1.testBit b :=
        Finset.filter_congr fun b hb ↦ by rw [htest_sub r.1 b hr r.2 (Finset.mem_range.mp hb)]
      rw [hfilt]; simp
    · push Not at hr hc
      rw [hsplit_ge r hr, hsplit_ge c hc, Matrix.fromBlocks_apply₂₂,
          ih ⟨r.1 - 2 ^ k, by omega⟩ ⟨c.1 - 2 ^ k, by omega⟩, hadamardBitEntry, hadamardBitEntry,
          hfilter_succ, htest_ge r.1 hr r.2, htest_ge c.1 hc c.2]
      have hfilt : ((Finset.range k).filter fun b ↦
          (!(r.1 - 2 ^ k).testBit b) && (c.1 - 2 ^ k).testBit b) =
          (Finset.range k).filter fun b ↦ (!r.1.testBit b) && c.1.testBit b :=
        Finset.filter_congr fun b hb ↦ by
          rw [htest_sub r.1 b hr r.2 (Finset.mem_range.mp hb),
            htest_sub c.1 b hc c.2 (Finset.mem_range.mp hb)]
      rw [hfilt]; simp

theorem sylvesterHadamard_entry_abs (k : ℕ) (r c : Fin (2 ^ k)) :
    |sylvesterHadamard k r c| = 1 := by
  rw [sylvesterHadamard_eq_bitFormula, hadamardBitEntry, abs_pow]
  simp

/-- Row orthogonality of Sylvester Hadamard matrices: `H_k * H_kᵀ = 2^k · I`. -/
theorem sylvesterHadamard_mul_transpose (k : ℕ) :
    sylvesterHadamard k * (sylvesterHadamard k)ᵀ = (2 ^ k : ℤ) • (1 : Matrix (Fin (2 ^ k)) _ ℤ) :=
  by
  induction k with
  | zero =>
    ext i j; fin_cases i; fin_cases j; simp [sylvesterHadamard, Matrix.mul_apply]
  | succ k ih =>
    let e := splitPowTwoEquiv k
    let B := Matrix.fromBlocks (sylvesterHadamard k) (-sylvesterHadamard k)
      (sylvesterHadamard k) (sylvesterHadamard k)
    have hH : sylvesterHadamard (k + 1) = B.submatrix e e := rfl
    have hmul : (B.submatrix e e) * (B.submatrix e e)ᵀ = (B * Bᵀ).submatrix e e := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
      exact e.sum_comp (fun x ↦ B (e i) x * B (e j) x)
    have hBB : B * Bᵀ = (2 ^ (k + 1) : ℤ) • (1 : Matrix _ _ ℤ) := by
      simp only [B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ih]
      have hadd : (2 ^ k : ℤ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ) +
          (2 ^ k : ℤ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ) =
          (2 ^ (k + 1) : ℤ) • (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ) := by
        rw [← add_smul]; congr 1; ring
      rw [hadd, add_neg_cancel, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    rw [hH, hmul, hBB]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.injective.eq_iff]

/-- Exact squared-Euclidean-norm scaling for Sylvester Hadamard matrices:
`∑ j, ((v ᵥ* H_k) j)² = 2^k · ∑ i, (v i)²`. -/
theorem sum_sq_vecMul_sylvesterHadamard (k : ℕ) (v : Fin (2 ^ k) → ℤ) :
    ∑ j : Fin (2 ^ k), ((v ᵥ* sylvesterHadamard k) j) ^ 2 =
      (2 ^ k : ℤ) * ∑ i : Fin (2 ^ k), (v i) ^ 2 := by
  calc ∑ j : Fin (2 ^ k), ((v ᵥ* sylvesterHadamard k) j) ^ 2
      = ∑ j : Fin (2 ^ k),
          (∑ i1 : Fin (2 ^ k), v i1 * sylvesterHadamard k i1 j) *
          (∑ i2 : Fin (2 ^ k), v i2 * sylvesterHadamard k i2 j) := by
        simp [Matrix.vecMul, dotProduct, sq]
    _ = ∑ i1 : Fin (2 ^ k), ∑ i2 : Fin (2 ^ k),
          v i1 * v i2 * (sylvesterHadamard k * (sylvesterHadamard k)ᵀ) i1 i2 := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i1 _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i2 _ ↦ ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.transpose_apply]; ring
    _ = ∑ i1 : Fin (2 ^ k), ∑ i2 : Fin (2 ^ k),
          v i1 * v i2 * ((2 ^ k : ℤ) * if i1 = i2 then 1 else 0) := by
        rw [sylvesterHadamard_mul_transpose]; simp [Matrix.one_apply]
    _ = (2 ^ k : ℤ) * ∑ i : Fin (2 ^ k), (v i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i1 _ ↦ ?_
        rw [Finset.sum_eq_single i1]
        · simp [sq, mul_comm]
        · intro i2 _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-! ### Small Integer Kernel Vectors via Pigeonhole -/

/-- If `M ∈ ℤ^{n × k}` has entries in `[0, B]` and `(n * B + 1) ^ k < 2 ^ n`, then there exists a
nonzero `v ∈ {-1, 0, 1}^n` with `v ᵥ* M = 0`. -/
theorem exists_small_kernel_of_nonneg {n k B : ℕ} (M : Matrix (Fin n) (Fin k) ℤ)
    (h0 : ∀ i j, 0 ≤ M i j) (hB : ∀ i j, M i j ≤ B)
    (hpigeon : (n * B + 1) ^ k < 2 ^ n) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ v ᵥ* M = 0 := by
  let f : (Fin n → Fin 2) → (Fin k → Fin (n * B + 1)) := fun w j ↦
    ⟨((∑ i : Fin n, (w i).1 * (M i j).toNat) : ℕ), by
      have hle : ∑ i : Fin n, (w i).1 * (M i j).toNat ≤ ∑ _ : Fin n, B := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hw : (w i).1 ≤ 1 := by omega
        have hm : (M i j).toNat ≤ B := by have := hB i j; omega
        calc (w i).1 * (M i j).toNat ≤ 1 * B := Nat.mul_le_mul hw hm
          _ = B := one_mul B
      simpa using Nat.lt_succ_of_le hle⟩
  have hcard : Fintype.card (Fin k → Fin (n * B + 1)) < Fintype.card (Fin n → Fin 2) := by
    simpa [Fintype.card_pi, Fintype.card_fin] using hpigeon
  obtain ⟨w1, w2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun i ↦ ((w1 i).1 : ℤ) - ((w2 i).1 : ℤ), ?_, ?_, ?_⟩
  · intro h0_vec
    apply hne
    funext i
    have hi : ((w1 i).1 : ℤ) - ((w2 i).1 : ℤ) = 0 := congrFun h0_vec i
    exact Fin.ext (by omega)
  · intro i
    have h1 : (w1 i).1 = 0 ∨ (w1 i).1 = 1 := by omega
    have h2 : (w2 i).1 = 0 ∨ (w2 i).1 = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  · funext j
    have hj : (f w1 j).1 = (f w2 j).1 := congrArg Fin.val (congrFun heq j)
    have hcast : ∀ w : Fin n → Fin 2,
        ((f w j).1 : ℤ) = ∑ i : Fin n, ((w i).1 : ℤ) * M i j := fun w ↦ by
      simp only [f]; push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Int.toNat_of_nonneg (h0 i j)]
    have hdiff : ((f w1 j).1 : ℤ) - ((f w2 j).1 : ℤ) = 0 := by rw [hj, sub_self]
    rw [hcast w1, hcast w2, ← Finset.sum_sub_distrib] at hdiff
    simpa [Matrix.vecMul, dotProduct, sub_mul] using hdiff

/-- If `M ∈ ℤ^{n × k}` has entries in `[-B, B]` and `(2 * n * B + 1) ^ k < 2 ^ n`, then there
exists a nonzero `v ∈ {-1, 0, 1}^n` with `v ᵥ* M = 0`. -/
theorem exists_small_kernel_of_abs_le {n k B : ℕ} (M : Matrix (Fin n) (Fin k) ℤ)
    (hB : ∀ i j, |M i j| ≤ B) (hpigeon : (2 * n * B + 1) ^ k < 2 ^ n) :
    ∃ v : Fin n → ℤ, v ≠ 0 ∧ (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧ v ᵥ* M = 0 := by
  let f : (Fin n → Fin 2) → (Fin k → Fin (2 * n * B + 1)) := fun w j ↦
    ⟨((∑ i : Fin n, ((w i).1 : ℤ) * M i j) + (n * B : ℤ)).toNat, by
      have habs : |∑ i : Fin n, ((w i).1 : ℤ) * M i j| ≤ (n * B : ℤ) := by
        calc |∑ i : Fin n, ((w i).1 : ℤ) * M i j|
            ≤ ∑ i : Fin n, |((w i).1 : ℤ) * M i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, (B : ℤ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have hw : |((w i).1 : ℤ)| ≤ 1 := by
                have := (w i).2; rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega
              calc |((w i).1 : ℤ)| * |M i j| ≤ 1 * (B : ℤ) :=
                    mul_le_mul hw (hB i j) (abs_nonneg _) zero_le_one
                _ = B := one_mul _
          _ = (n * B : ℤ) := by simp
      have hlo : -(n * B : ℤ) ≤ ∑ i : Fin n, ((w i).1 : ℤ) * M i j := (abs_le.mp habs).1
      have hhi : ∑ i : Fin n, ((w i).1 : ℤ) * M i j ≤ (n * B : ℤ) := (abs_le.mp habs).2
      have htoNat :
          (((∑ i : Fin n, ((w i).1 : ℤ) * M i j) + (n * B : ℤ)).toNat : ℤ) =
            (∑ i : Fin n, ((w i).1 : ℤ) * M i j) + (n * B : ℤ) :=
        Int.toNat_of_nonneg (by linarith)
      have hltZ :
          (((∑ i : Fin n, ((w i).1 : ℤ) * M i j) + (n * B : ℤ)).toNat : ℤ) <
            ((2 * n * B + 1 : ℕ) : ℤ) := by
        rw [htoNat]; push_cast; linarith
      exact_mod_cast hltZ⟩
  have hcard : Fintype.card (Fin k → Fin (2 * n * B + 1)) < Fintype.card (Fin n → Fin 2) := by
    simpa [Fintype.card_pi, Fintype.card_fin] using hpigeon
  obtain ⟨w1, w2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨fun i ↦ ((w1 i).1 : ℤ) - ((w2 i).1 : ℤ), ?_, ?_, ?_⟩
  · intro h0_vec
    apply hne
    funext i
    have hi : ((w1 i).1 : ℤ) - ((w2 i).1 : ℤ) = 0 := congrFun h0_vec i
    exact Fin.ext (by omega)
  · intro i
    have h1 : (w1 i).1 = 0 ∨ (w1 i).1 = 1 := by omega
    have h2 : (w2 i).1 = 0 ∨ (w2 i).1 = 1 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  · funext j
    have hj : (f w1 j).1 = (f w2 j).1 := congrArg Fin.val (congrFun heq j)
    have hnn : ∀ w : Fin n → Fin 2, 0 ≤ (∑ i : Fin n, ((w i).1 : ℤ) * M i j) + (n * B : ℤ) := by
      intro w
      have habs : |∑ i : Fin n, ((w i).1 : ℤ) * M i j| ≤ (n * B : ℤ) := by
        calc |∑ i : Fin n, ((w i).1 : ℤ) * M i j|
            ≤ ∑ i : Fin n, |((w i).1 : ℤ) * M i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : Fin n, (B : ℤ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have hw : |((w i).1 : ℤ)| ≤ 1 := by
                have := (w i).2; rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega
              calc |((w i).1 : ℤ)| * |M i j| ≤ 1 * (B : ℤ) :=
                    mul_le_mul hw (hB i j) (abs_nonneg _) zero_le_one
                _ = B := one_mul _
          _ = (n * B : ℤ) := by simp
      linarith [(abs_le.mp habs).1]
    have h1 := Int.toNat_of_nonneg (hnn w1)
    have h2 := Int.toNat_of_nonneg (hnn w2)
    have hsum_eq : (∑ i : Fin n, ((w1 i).1 : ℤ) * M i j) =
        ∑ i : Fin n, ((w2 i).1 : ℤ) * M i j := by
      have hcast : ((f w1 j).1 : ℤ) = ((f w2 j).1 : ℤ) := by exact_mod_cast hj
      simp only [f] at hcast; linarith
    have hdiff : (∑ i : Fin n, ((w1 i).1 : ℤ) * M i j) -
        (∑ i : Fin n, ((w2 i).1 : ℤ) * M i j) = 0 := sub_eq_zero.mpr hsum_eq
    rw [← Finset.sum_sub_distrib] at hdiff
    simpa [Matrix.vecMul, dotProduct, sub_mul] using hdiff

end CslibFrontier
