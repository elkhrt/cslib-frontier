module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rational PSD Factorization and Sums of Squares

This module proves exact rational positive semidefinite matrix factorization and rational
sum-of-squares representations under standard Lean axioms:

- `rat_nonneg_eq_sum_four_sq`: every nonnegative rational number is a sum of four rational
  squares.
- `rational_psd_ldl`: every symmetric rational positive semidefinite matrix `M` admits a unit
  lower-triangular rational matrix `L` and nonnegative rational diagonal `d` satisfying
  `M = L * Matrix.diagonal d * Lᵀ`.
- `rational_psd_quadForm_sum_squares`, `rational_psd_quadForm_real_sum_squares`: every symmetric
  rational PSD quadratic form is an explicit sum of squares of rational linear forms.
-/

public section

namespace CslibFrontier.Algebra

open Finset Matrix
open scoped BigOperators

/-! ### Four-square decomposition of nonnegative rationals -/

/-- Every nonnegative rational number is a sum of four rational squares (Lagrange's four-square
theorem applied to `q.num.natAbs * q.den`). -/
theorem rat_nonneg_eq_sum_four_sq {q : ℚ} (hq : 0 ≤ q) :
    ∃ r : Fin 4 → ℚ, q = ∑ j : Fin 4, (r j) ^ 2 := by
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnum_eq : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
    have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nn
    conv_lhs => rw [← h1]
    rw [Int.cast_natCast]
  have hq_eq : q = ((q.num.natAbs * q.den : ℕ) : ℚ) / (q.den : ℚ) ^ 2 := by
    conv_lhs => rw [← Rat.num_div_den q, hnum_eq]
    rw [Nat.cast_mul, sq, mul_div_mul_right _ _ hden_pos.ne']
  rcases Nat.sum_four_squares (q.num.natAbs * q.den) with ⟨a, b, c, d, h4⟩
  let r : Fin 4 → ℚ := fun j ↦ match j with
    | ⟨0, _⟩ => (a : ℚ) / (q.den : ℚ)
    | ⟨1, _⟩ => (b : ℚ) / (q.den : ℚ)
    | ⟨2, _⟩ => (c : ℚ) / (q.den : ℚ)
    | ⟨3, _⟩ => (d : ℚ) / (q.den : ℚ)
  refine ⟨r, ?_⟩
  rw [hq_eq, Fin.sum_univ_four]
  have h4q : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2 =
      ((q.num.natAbs * q.den : ℕ) : ℚ) := by exact_mod_cast h4
  dsimp only [r]
  rw [← h4q]
  field_simp [hden_pos.ne']

/-! ### Rational PSD Cauchy–Schwarz and unpermuted LDLᵀ factorization -/

/-- Rational symmetric PSD predicate: `M` is symmetric and `vᵀ (M *ᵥ v) ≥ 0` for all `v`. -/
def IsRatPSD {ι : Type*} [Fintype ι] (M : Matrix ι ι ℚ) : Prop :=
  Matrix.IsSymm M ∧ ∀ v : ι → ℚ, 0 ≤ dotProduct v (M *ᵥ v)

/-- Definitional characterization of `IsRatPSD`. -/
theorem isRatPSD_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℚ} :
    IsRatPSD M ↔ Matrix.IsSymm M ∧ ∀ v : ι → ℚ, 0 ≤ dotProduct v (M *ᵥ v) := by rfl

/-- Diagonal entries of a rational PSD matrix are nonnegative. -/
theorem IsRatPSD.diag_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℚ}
    (hM : IsRatPSD M) (i : ι) : 0 ≤ M i i := by
  classical
  have h := hM.2 (Pi.single i (1 : ℚ))
  have heval : dotProduct (Pi.single i (1 : ℚ)) (M *ᵥ Pi.single i (1 : ℚ)) = M i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rwa [heval] at h

/-- If a diagonal entry of a rational symmetric PSD matrix vanishes, its entire row and column
vanish (`|M_{ij}|^2 ≤ M_{ii} M_{jj}`). -/
theorem IsRatPSD.eq_zero_of_diag_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℚ} (hM : IsRatPSD M) {i : ι} (hii : M i i = 0) (j : ι) : M i j = 0 := by
  classical
  by_cases hij : i = j
  · rwa [← hij]
  · by_contra hne
    let t : ℚ := -(M j j + 1) / (2 * M i j)
    let v : ι → ℚ := fun k ↦ if k = i then t else if k = j then 1 else 0
    have hq := hM.2 v
    have hMji : M j i = M i j := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hM.1 i) j
    have heval : dotProduct v (M *ᵥ v) = t ^ 2 * M i i + 2 * t * M i j + M j j := by
      have hv_mul : ∀ k : ι, (M *ᵥ v) k = t * M k i + M k j := fun k ↦ by
        simp only [Matrix.mulVec, dotProduct, v]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
            M k x * (if x = i then t else if x = j then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
          have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hxi, hxj]
        simp only [↓reduceIte, Ne.symm hij, mul_one, hrest, add_zero]
        ring
      simp only [dotProduct, hv_mul, v]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase i).erase j,
          (if x = i then t else if x = j then 1 else 0) * (t * M x i + M x j) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
        have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxi, hxj]
      simp only [↓reduceIte, Ne.symm hij, one_mul, hrest, add_zero, hMji]
      ring
    rw [heval, hii] at hq
    have h2ne : 2 * M i j ≠ 0 := mul_ne_zero (by norm_num) hne
    have hcalc : t ^ 2 * 0 + 2 * t * M i j + M j j = -1 := by
      dsimp only [t]; field_simp [h2ne]; ring
    linarith

/-- Helper: quadratic form of a block-`1 + N` matrix evaluated on `Fin.cons v₀ w`. -/
private theorem dotProduct_mulVec_cons {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ)
    (hSym : M.IsSymm) (v₀ : ℚ) (w : Fin N → ℚ) :
    dotProduct (Fin.cons v₀ w) (M *ᵥ Fin.cons v₀ w) =
      v₀ ^ 2 * M 0 0 + 2 * v₀ * (∑ i : Fin N, M i.succ 0 * w i) +
      dotProduct w ((Matrix.of fun i j : Fin N ↦ M i.succ j.succ) *ᵥ w) := by
  have hM0 : ∀ i : Fin N, M 0 i.succ = M i.succ 0 := fun i ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSym i.succ) 0
  have hmul0 : (M *ᵥ Fin.cons v₀ w) 0 = M 0 0 * v₀ + ∑ j : Fin N, M j.succ 0 * w j := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hM0 j]
  have hmuls : ∀ i : Fin N, (M *ᵥ Fin.cons v₀ w) i.succ =
      M i.succ 0 * v₀ + ((Matrix.of fun a b : Fin N ↦ M a.succ b.succ) *ᵥ w) i := fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hmul0, hmuls,
    mul_add, Finset.sum_add_distrib]
  have hcross : (∑ i : Fin N, w i * (M i.succ 0 * v₀)) =
      v₀ * ∑ i : Fin N, M i.succ 0 * w i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcross]
  ring

/-- Every symmetric rational positive semidefinite matrix `M` on
`Fin N` admits a rational unit lower-triangular matrix `L` and a nonnegative rational diagonal `d`
such that `M = L * Matrix.diagonal d * Lᵀ`. (In particular, `Πᵀ M Π = L Λ Lᵀ` holds with `Π =
  1`.) -/
theorem rational_psd_ldl :
    ∀ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ), IsRatPSD M →
      ∃ (L : Matrix (Fin N) (Fin N) ℚ) (d : Fin N → ℚ),
        (∀ i, L i i = 1) ∧
        (∀ i j, i < j → L i j = 0) ∧
        (∀ i, 0 ≤ d i) ∧
        M = L * Matrix.diagonal d * Lᵀ
  | 0, M, _ =>
    ⟨1, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      by ext i; exact i.elim0⟩
  | N + 1, M, hM => by
    have hdiag0 : 0 ≤ M 0 0 := hM.diag_nonneg 0
    rcases eq_or_lt_of_le hdiag0 with h0 | hpos
    · have hrow0 : ∀ j : Fin (N + 1), M 0 j = 0 := hM.eq_zero_of_diag_eq_zero h0.symm
      have hcol0 : ∀ i : Fin (N + 1), M i 0 = 0 := fun i ↦ by
        have hs : M i 0 = M 0 i := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hM.1 0) i
        rw [hs, hrow0 i]
      let M' : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ M i.succ j.succ
      have hM' : IsRatPSD M' := by
        refine ⟨?_, ?_⟩
        · ext i j
          simpa [M', Matrix.transpose_apply] using congrFun (congrFun hM.1 i.succ) j.succ
        · intro w
          have hq := hM.2 (Fin.cons 0 w)
          rw [dotProduct_mulVec_cons M hM.1 0 w] at hq
          simpa [M'] using hq
      rcases rational_psd_ldl M' hM' with ⟨L', d', hL'1, hL'0, hd', hfac'⟩
      let L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ :=
        Matrix.of fun i j ↦
          Fin.cases (Fin.cases (1 : ℚ) (fun _ ↦ 0) j)
            (fun i' ↦ Fin.cases (0 : ℚ) (fun j' ↦ L' i' j') j) i
      let d : Fin (N + 1) → ℚ := Fin.cons 0 d'
      refine ⟨L, d, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases (by simp [L]) (fun i' ↦ by simpa [L] using hL'1 i') i
      · intro i j hij
        revert hij
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j' _ ↦ by simp [L]) j
        · intro i'
          refine Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim)
            (fun j' h ↦ by simpa [L] using hL'0 i' j' (Fin.succ_lt_succ_iff.mp h)) j
      · intro i; exact Fin.cases le_rfl hd' i
      · ext i j
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [L, d, h0.symm]
          · simp [L, d, hrow0 j'.succ]
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [L, d, hcol0 i'.succ]
          · have hsub := congrFun (congrFun hfac' i') j'
            rw [Matrix.mul_apply] at hsub
            simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply] at hsub
            simpa [M', L, d] using hsub
    · let a : ℚ := M 0 0
      have ha_ne : a ≠ 0 := hpos.ne'
      let c : Fin N → ℚ := fun i ↦ M i.succ 0 / a
      let S : Matrix (Fin N) (Fin N) ℚ := Matrix.of fun i j ↦ M i.succ j.succ - a * c i * c j
      have hS : IsRatPSD S := by
        refine ⟨?_, ?_⟩
        · ext i j
          have hs : M j.succ i.succ = M i.succ j.succ := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hM.1 i.succ) j.succ
          simp only [S, Matrix.transpose_apply, Matrix.of_apply, hs]; ring
        · intro w
          let v₀ : ℚ := -(∑ i : Fin N, c i * w i)
          have hq := hM.2 (Fin.cons v₀ w)
          rw [dotProduct_mulVec_cons M hM.1 v₀ w] at hq
          have hlin : ∑ i : Fin N, M i.succ 0 * w i = -a * v₀ := by
            dsimp only [v₀, c]
            rw [mul_neg, neg_mul, neg_neg, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [ha_ne]
          have hSchur : dotProduct w (S *ᵥ w) =
              dotProduct w ((Matrix.of fun i j : Fin N ↦ M i.succ j.succ) *ᵥ w) - a * v₀ ^ 2 := by
            simp only [dotProduct, Matrix.mulVec, S, Matrix.of_apply, sub_mul,
              Finset.sum_sub_distrib,
              mul_sub]
            congr 1
            have hsum_c : (∑ i : Fin N, w i * ∑ j : Fin N, a * c i * c j * w j) =
                a * (∑ i : Fin N, c i * w i) ^ 2 := by
              rw [sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum_c]; dsimp only [v₀]; ring
          rw [hlin] at hq
          have hval : v₀ ^ 2 * a + 2 * v₀ * (-a * v₀) +
              dotProduct w ((Matrix.of fun i j : Fin N ↦ M i.succ j.succ) *ᵥ w) =
              dotProduct w ((Matrix.of fun i j : Fin N ↦ M i.succ j.succ) *ᵥ w) - a * v₀ ^ 2 := by
            ring
          rw [hSchur]; linarith
      rcases rational_psd_ldl S hS with ⟨L', d', hL'1, hL'0, hd', hfac'⟩
      let L : Matrix (Fin (N + 1)) (Fin (N + 1)) ℚ :=
        Matrix.of fun i j ↦
          Fin.cases (Fin.cases (1 : ℚ) (fun _ ↦ 0) j)
            (fun i' ↦ Fin.cases (c i') (fun j' ↦ L' i' j') j) i
      let d : Fin (N + 1) → ℚ := Fin.cons a d'
      refine ⟨L, d, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases (by simp [L]) (fun i' ↦ by simpa [L] using hL'1 i') i
      · intro i j hij
        revert hij
        refine Fin.cases ?_ ?_ i
        · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j' _ ↦ by simp [L]) j
        · intro i'
          refine Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim)
            (fun j' h ↦ by simpa [L] using hL'0 i' j' (Fin.succ_lt_succ_iff.mp h)) j
      · intro i; exact Fin.cases hpos.le hd' i
      · ext i j
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [L, d, a]
          · have hsym : M 0 j'.succ = M j'.succ 0 := by
              simpa [Matrix.transpose_apply] using congrFun (congrFun hM.1 j'.succ) 0
            simp only [L, d, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
              one_mul, zero_mul, Finset.sum_const_zero, add_zero, c]
            rw [hsym]; field_simp [ha_ne]
        · refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp only [L, d, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
              mul_one, mul_zero, Finset.sum_const_zero, add_zero, c]
            field_simp [ha_ne]
          · have hsub := congrFun (congrFun hfac' i') j'
            rw [Matrix.mul_apply] at hsub
            simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply] at hsub
            simp only [S, Matrix.of_apply] at hsub
            simp only [L, d, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
              Fin.cons_succ]
            rw [← hsub]; ring

/-- Explicit sum-of-squares form over `ℚ`: every rational symmetric PSD quadratic form
`xᵀ M x` is a sum of squares of `4 * N` rational linear forms. -/
theorem rational_psd_quadForm_sum_squares {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ) (hM : IsRatPSD M) :
    ∃ coeff : Fin N × Fin 4 → Fin N → ℚ,
      ∀ x : Fin N → ℚ,
        dotProduct x (M *ᵥ x) =
          ∑ p : Fin N × Fin 4, (∑ j : Fin N, coeff p j * x j) ^ 2 := by
  classical
  rcases rational_psd_ldl M hM with ⟨L, d, _, _, hd, hfac⟩
  have hfour : ∀ i : Fin N, ∃ r : Fin 4 → ℚ, d i = ∑ a : Fin 4, (r a) ^ 2 :=
    fun i ↦ rat_nonneg_eq_sum_four_sq (hd i)
  choose r hr using hfour
  refine ⟨fun p j ↦ r p.1 p.2 * L j p.1, fun x ↦ ?_⟩
  rw [hfac]
  have hquad : dotProduct x ((L * Matrix.diagonal d * Lᵀ) *ᵥ x) =
      ∑ i : Fin N, d i * (∑ j : Fin N, L j i * x j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec]
    have hL : ∀ j : Fin N, (∑ k : Fin N, (L * Matrix.diagonal d * Lᵀ) j k * x k) =
        ∑ i : Fin N, L j i * d i * ∑ k : Fin N, L k i * x k := fun j ↦ by
      have hent : ∀ k : Fin N,
          (L * Matrix.diagonal d * Lᵀ) j k = ∑ i : Fin N, L j i * d i * L k i := fun k ↦ by
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
      simp_rw [hent, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hL, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hr i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcoef : (∑ j : Fin N, (r i a * L j i) * x j) = r i a * ∑ j : Fin N, L j i * x j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcoef, mul_pow]

/-- Real-valued specialization of `rational_psd_quadForm_sum_squares`: for every symmetric rational
PSD matrix `M`, the real quadratic form `xᵀ (M.map Rat.cast) x` equals a sum of squares of linear
forms with rational coefficients. -/
theorem rational_psd_quadForm_real_sum_squares {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ)
    (hM : IsRatPSD M) :
    ∃ coeff : Fin N × Fin 4 → Fin N → ℚ,
      ∀ x : Fin N → ℝ,
        dotProduct x ((M.map (Rat.cast : ℚ → ℝ)) *ᵥ x) =
          ∑ p : Fin N × Fin 4, (∑ j : Fin N, (coeff p j : ℝ) * x j) ^ 2 := by
  classical
  rcases rational_psd_ldl M hM with ⟨L, d, _, _, hd, hfac⟩
  have hfour : ∀ i : Fin N, ∃ r : Fin 4 → ℚ, d i = ∑ a : Fin 4, (r a) ^ 2 :=
    fun i ↦ rat_nonneg_eq_sum_four_sq (hd i)
  choose r hr using hfour
  refine ⟨fun p j ↦ r p.1 p.2 * L j p.1, fun x ↦ ?_⟩
  have hfacR : M.map (Rat.cast : ℚ → ℝ) =
      L.map (Rat.cast : ℚ → ℝ) * Matrix.diagonal (fun i ↦ (d i : ℝ)) *
        (L.map (Rat.cast : ℚ → ℝ))ᵀ := by
    ext i j
    have hij := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hfac i) j)
    rw [Matrix.mul_apply] at hij ⊢
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply] at hij ⊢
    simpa [Matrix.map_apply, Rat.cast_sum, Rat.cast_mul] using hij
  rw [hfacR]
  have hquad : dotProduct x ((L.map (Rat.cast : ℚ → ℝ) * Matrix.diagonal (fun i ↦ (d i : ℝ)) *
        (L.map (Rat.cast : ℚ → ℝ))ᵀ) *ᵥ x) =
      ∑ i : Fin N, (d i : ℝ) * (∑ j : Fin N, (L j i : ℝ) * x j) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec]
    have hL : ∀ j : Fin N,
        (∑ k : Fin N, (L.map (Rat.cast : ℚ → ℝ) * Matrix.diagonal (fun i ↦ (d i : ℝ)) *
          (L.map (Rat.cast : ℚ → ℝ))ᵀ) j k * x k) =
        ∑ i : Fin N, (L j i : ℝ) * (d i : ℝ) * ∑ k : Fin N, (L k i : ℝ) * x k := fun j ↦ by
      have hent : ∀ k : Fin N,
          (L.map (Rat.cast : ℚ → ℝ) * Matrix.diagonal (fun i ↦ (d i : ℝ)) *
            (L.map (Rat.cast : ℚ → ℝ))ᵀ) j k =
          ∑ i : Fin N, (L j i : ℝ) * (d i : ℝ) * (L k i : ℝ) := fun k ↦ by
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply,
          Matrix.map_apply]
      simp_rw [hent, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hL, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hri : (d i : ℝ) = ∑ a : Fin 4, ((r i a : ℚ) : ℝ) ^ 2 := by
    have := congrArg (Rat.cast : ℚ → ℝ) (hr i)
    simpa [sq, Rat.cast_sum, Rat.cast_mul] using this
  rw [hri, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcoef : (∑ j : Fin N, ((r i a * L j i : ℚ) : ℝ) * x j) =
      (r i a : ℝ) * ∑ j : Fin N, (L j i : ℝ) * x j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [hcoef, mul_pow]

/-- Exact rational PSD certificate implies real quadratic-form nonnegativity. -/
theorem IsRatPSD.real_quadForm_nonneg {N : ℕ} {M : Matrix (Fin N) (Fin N) ℚ} (hM : IsRatPSD M)
    (x : Fin N → ℝ) : 0 ≤ dotProduct x ((M.map (Rat.cast : ℚ → ℝ)) *ᵥ x) := by
  rcases rational_psd_quadForm_real_sum_squares M hM with ⟨coeff, hcoeff⟩
  rw [hcoeff x]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact rational spectral-pencil enclosure: if `θ • G - A` and `θ • G + A` are both rational
PSD, then `|xᵀ A x| ≤ θ * xᵀ G x` for every real vector `x`. -/
theorem rational_pencil_two_sided_bound {N : ℕ} (A G : Matrix (Fin N) (Fin N) ℚ) (θ : ℚ)
    (hpos : IsRatPSD (θ • G - A)) (hneg : IsRatPSD (θ • G + A)) (x : Fin N → ℝ) :
    |dotProduct x ((A.map (Rat.cast : ℚ → ℝ)) *ᵥ x)| ≤
      (θ : ℝ) * dotProduct x ((G.map (Rat.cast : ℚ → ℝ)) *ᵥ x) := by
  have h1 := hpos.real_quadForm_nonneg x
  have h2 := hneg.real_quadForm_nonneg x
  have hsub : (θ • G - A).map (Rat.cast : ℚ → ℝ) =
      (θ : ℝ) • G.map (Rat.cast : ℚ → ℝ) - A.map (Rat.cast : ℚ → ℝ) := by
    ext i j; simp
  have hadd : (θ • G + A).map (Rat.cast : ℚ → ℝ) =
      (θ : ℝ) • G.map (Rat.cast : ℚ → ℝ) + A.map (Rat.cast : ℚ → ℝ) := by
    ext i j; simp
  rw [hsub, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h1
  rw [hadd, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end CslibFrontier.Algebra
