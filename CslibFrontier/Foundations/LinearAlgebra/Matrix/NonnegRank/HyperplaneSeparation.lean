module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonnegRank
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperplane Separation Lower Bound for Nonnegative Rank

This module establishes the hyperplane separation (Frobenius duality) lower bound on the
nonnegative rank of finite real matrices: for any real weight matrix `W` and any entrywise
nonnegative matrix `S` admitting a nonnegative factorization of inner dimension `r`,
`⟨W, S⟩ ≤ r * ‖S‖_∞ * max_{u, v ∈ {0, 1}} ⟨W, u vᵀ⟩`.

## Main definitions

* `CslibFrontier.frobInner`: Frobenius inner product `∑ i, ∑ j, W i j * S i j`.
* `CslibFrontier.rectInner`: Frobenius inner product of `W` with a Boolean rank-one rectangle.
* `CslibFrontier.matrixLInfNorm`: entrywise infinity norm `‖S‖_∞` of a finite real matrix.
* `CslibFrontier.maxRectInner`: maximum of `rectInner W u v` over Boolean rectangles `(u, v)`.

## Main results

* `CslibFrontier.frobInner_le_mul_matrixLInfNorm_mul_maxRectInner`: multiplicative hyperplane
  separation bound `⟨W, S⟩ ≤ r * ‖S‖_∞ * maxRectInner W`.
* `CslibFrontier.frobInner_div_le_of_hasNonnegFactorization`: quotient form bounding any
  nonnegative factorization dimension from below.
* `CslibFrontier.natCast_le_nonnegRank_of_hyperplane`: `ℕ∞`-valued lower bound on
  `Matrix.nonnegRank S`.
-/

public section

namespace CslibFrontier

open Finset Matrix

variable {l m : Type*} [Fintype l] [Fintype m]

/-- Frobenius inner product `⟨W, S⟩ = ∑ i, ∑ j, W i j * S i j`. -/
def frobInner (W S : Matrix l m ℝ) : ℝ :=
  ∑ i : l, ∑ j : m, W i j * S i j

/-- Frobenius inner product of `W` with the `0/1` rank-one rectangle `u vᵀ`. -/
def rectInner (W : Matrix l m ℝ) (u : l → Bool) (v : m → Bool) : ℝ :=
  ∑ i : l, ∑ j : m, if u i = true ∧ v j = true then W i j else 0

/-- Formula for `frobInner`. -/
theorem frobInner_eq (W S : Matrix l m ℝ) :
    frobInner W S = ∑ i : l, ∑ j : m, W i j * S i j := by rfl

/-- Formula for `rectInner`. -/
theorem rectInner_eq (W : Matrix l m ℝ) (u : l → Bool) (v : m → Bool) :
    rectInner W u v = ∑ i : l, ∑ j : m, if u i = true ∧ v j = true then W i j else 0 := by rfl

/-- Entrywise infinity norm `‖S‖_∞ = max(0, max_{i,j} |S i j|)` of a finite real matrix. -/
noncomputable def matrixLInfNorm (S : Matrix l m ℝ) : ℝ :=
  (insert (0 : ℝ) (Finset.univ.image fun p : l × m ↦ |S p.1 p.2|)).max'
    (Finset.insert_nonempty _ _)

/-- `matrixLInfNorm S` is nonnegative. -/
theorem matrixLInfNorm_nonneg (S : Matrix l m ℝ) : 0 ≤ matrixLInfNorm S :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

/-- Every entry satisfies `|S i j| ≤ matrixLInfNorm S`. -/
theorem abs_entry_le_matrixLInfNorm (S : Matrix l m ℝ) (i : l) (j : m) :
    |S i j| ≤ matrixLInfNorm S := by
  refine Finset.le_max' _ |S i j| (Finset.mem_insert_of_mem ?_)
  exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-- Upper bound criterion for `matrixLInfNorm S`. -/
theorem matrixLInfNorm_le {S : Matrix l m ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ i j, |S i j| ≤ M) : matrixLInfNorm S ≤ M := by
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hM
  · rcases Finset.mem_image.mp hx with ⟨⟨i, j⟩, _, rfl⟩
    exact hS i j

/-- Maximum of `⟨W, u vᵀ⟩` over all Boolean rectangles `(u, v) ∈ {0,1}^l × {0,1}^m`. -/
noncomputable def maxRectInner (W : Matrix l m ℝ) : ℝ := by
  classical
  exact (Finset.univ.image fun p : (l → Bool) × (m → Bool) ↦ rectInner W p.1 p.2).max'
    (Finset.image_nonempty.mpr ⟨(fun _ ↦ false, fun _ ↦ false), Finset.mem_univ _⟩)

/-- Every Boolean rectangle satisfies `rectInner W u v ≤ maxRectInner W`. -/
theorem rectInner_le_maxRectInner (W : Matrix l m ℝ) (u : l → Bool) (v : m → Bool) :
    rectInner W u v ≤ maxRectInner W := by
  classical
  dsimp only [maxRectInner]
  refine Finset.le_max' _ (rectInner W u v) ?_
  exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩

/-- `maxRectInner W` is always nonnegative (taking the empty rectangle). -/
theorem maxRectInner_nonneg (W : Matrix l m ℝ) : 0 ≤ maxRectInner W := by
  have h0 : rectInner W (fun _ ↦ false) (fun _ ↦ false) = 0 := by
    simp [rectInner]
  rw [← h0]
  exact rectInner_le_maxRectInner W _ _

/-- If `W` has a positive entry `W i₀ j₀ > 0`, then `maxRectInner W > 0`. -/
theorem maxRectInner_pos_of_exists_pos {W : Matrix l m ℝ} (hpos : ∃ i j, 0 < W i j) :
    0 < maxRectInner W := by
  classical
  rcases hpos with ⟨i₀, j₀, hij⟩
  let u : l → Bool := fun i ↦ decide (i = i₀)
  let v : m → Bool := fun j ↦ decide (j = j₀)
  have hval : rectInner W u v = W i₀ j₀ := by
    simp only [rectInner, u, v, decide_eq_true_eq]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  exact hij.trans_le (hval ▸ rectInner_le_maxRectInner W u v)

/-- Upper bound criterion for `maxRectInner W`. -/
theorem maxRectInner_le {W : Matrix l m ℝ} {B : ℝ}
    (hB : ∀ u v, rectInner W u v ≤ B) : maxRectInner W ≤ B := by
  classical
  dsimp only [maxRectInner]
  refine Finset.max'_le _ _ _ fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨⟨u, v⟩, _, rfl⟩
  exact hB u v

/-- Bilinear maximization on `[0, 1]^l × [0, 1]^m`. -/
private theorem bilinear_unitCube_le_maxRectInner (W : Matrix l m ℝ)
    {a : l → ℝ} {b : m → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1) :
    ∑ i : l, ∑ j : m, W i j * (a i * b j) ≤ maxRectInner W := by
  classical
  let u : l → Bool := fun i ↦ decide (0 ≤ ∑ j : m, W i j * b j)
  let v : m → Bool := fun j ↦ decide (0 ≤ ∑ i : l, if u i = true then W i j else 0)
  have hstep1 : ∑ i : l, a i * (∑ j : m, W i j * b j) ≤
      ∑ i : l, (if u i = true then (1 : ℝ) else 0) * (∑ j : m, W i j * b j) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases h : 0 ≤ ∑ j : m, W i j * b j
    · simp only [u, decide_eq_true h, ↓reduceIte, one_mul]
      exact mul_le_of_le_one_left h (ha1 i)
    · simp only [u, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (ha0 i) (le_of_not_ge h)
  have hstep2 : ∑ j : m, b j * (∑ i : l, if u i = true then W i j else 0) ≤
      ∑ j : m, (if v j = true then (1 : ℝ) else 0) *
        (∑ i : l, if u i = true then W i j else 0) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases h : 0 ≤ ∑ i : l, if u i = true then W i j else 0
    · simp only [v, decide_eq_true h, ↓reduceIte, one_mul]
      exact mul_le_of_le_one_left h (hb1 j)
    · simp only [v, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (hb0 j) (le_of_not_ge h)
  have heq1 : ∑ i : l, ∑ j : m, W i j * (a i * b j) =
      ∑ i : l, a i * (∑ j : m, W i j * b j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have heq2 : ∑ i : l, (if u i = true then (1 : ℝ) else 0) * (∑ j : m, W i j * b j) =
      ∑ j : m, b j * (∑ i : l, if u i = true then W i j else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    cases u i <;> simp [mul_comm]
  have heq3 : ∑ j : m, (if v j = true then (1 : ℝ) else 0) *
      (∑ i : l, if u i = true then W i j else 0) = rectInner W u v := by
    simp_rw [Finset.mul_sum, rectInner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    cases u i <;> cases v j <;> simp
  calc ∑ i : l, ∑ j : m, W i j * (a i * b j)
      = ∑ i : l, a i * (∑ j : m, W i j * b j) := heq1
    _ ≤ ∑ i : l, (if u i = true then (1 : ℝ) else 0) * (∑ j : m, W i j * b j) := hstep1
    _ = ∑ j : m, b j * (∑ i : l, if u i = true then W i j else 0) := heq2
    _ ≤ ∑ j : m, (if v j = true then (1 : ℝ) else 0) *
          (∑ i : l, if u i = true then W i j else 0) := hstep2
    _ = rectInner W u v := heq3
    _ ≤ maxRectInner W := rectInner_le_maxRectInner W u v

/-- Single rank-one term bound on Frobenius inner product. -/
private theorem rankOne_frobInner_le (W : Matrix l m ℝ) {a : l → ℝ} {b : m → ℝ} {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hM : 0 ≤ M) (hab : ∀ i j, a i * b j ≤ M) :
    ∑ i : l, ∑ j : m, W i j * (a i * b j) ≤ M * maxRectInner W := by
  let α : ℝ := (insert (0 : ℝ) (Finset.univ.image a)).max' (Finset.insert_nonempty _ _)
  let β : ℝ := (insert (0 : ℝ) (Finset.univ.image b)).max' (Finset.insert_nonempty _ _)
  have hα0 : 0 ≤ α := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hβ0 : 0 ≤ β := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
  have hα_le : ∀ i, a i ≤ α := fun i ↦
    Finset.le_max' _ (a i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  have hβ_le : ∀ j, b j ≤ β := fun j ↦
    Finset.le_max' _ (b j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem b (Finset.mem_univ j)))
  by_cases hαβ : α = 0 ∨ β = 0
  · have hzero : ∀ i j, a i * b j = 0 := by
      intro i j
      rcases hαβ with hα | hβ
      · have : a i = 0 := le_antisymm (hα ▸ hα_le i) (ha i)
        simp [this]
      · have : b j = 0 := le_antisymm (hβ ▸ hβ_le j) (hb j)
        simp [this]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg hM (maxRectInner_nonneg W)
  · push Not at hαβ
    have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαβ.1)
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hαβ.2)
    have hα_mem : α ∈ Finset.univ.image a := by
      have hm := Finset.max'_mem (insert (0 : ℝ) (Finset.univ.image a))
        (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp hm with h0 | hmem
      · exact absurd h0 hαβ.1
      · exact hmem
    have hβ_mem : β ∈ Finset.univ.image b := by
      have hm := Finset.max'_mem (insert (0 : ℝ) (Finset.univ.image b))
        (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp hm with h0 | hmem
      · exact absurd h0 hαβ.2
      · exact hmem
    rcases Finset.mem_image.mp hα_mem with ⟨i₀, _, hi₀⟩
    rcases Finset.mem_image.mp hβ_mem with ⟨j₀, _, hj₀⟩
    have hαβ_le : α * β ≤ M := by
      rw [← hi₀, ← hj₀]
      exact hab i₀ j₀
    have hscale : ∑ i : l, ∑ j : m, W i j * (a i * b j) =
        (α * β) * ∑ i : l, ∑ j : m, W i j * ((a i / α) * (b j / β)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hα_pos.ne', hβ_pos.ne']
    rw [hscale]
    have hcube := bilinear_unitCube_le_maxRectInner W
      (a := fun i ↦ a i / α) (b := fun j ↦ b j / β)
      (fun i ↦ div_nonneg (ha i) hα0)
      (fun i ↦ (div_le_one hα_pos).mpr (hα_le i))
      (fun j ↦ div_nonneg (hb j) hβ0)
      (fun j ↦ (div_le_one hβ_pos).mpr (hβ_le j))
    calc (α * β) * ∑ i : l, ∑ j : m, W i j * ((a i / α) * (b j / β))
        ≤ (α * β) * maxRectInner W :=
          mul_le_mul_of_nonneg_left hcube (mul_nonneg hα0 hβ0)
      _ ≤ M * maxRectInner W :=
          mul_le_mul_of_nonneg_right hαβ_le (maxRectInner_nonneg W)

/-- Hyperplane separation lower bound on nonnegative rank (multiplicative form):
if `S` has a nonnegative factorization of inner dimension `r`, then
`⟨W, S⟩ ≤ r * ‖S‖_∞ * max_{u,v ∈ {0,1}} ⟨W, u vᵀ⟩`. -/
theorem frobInner_le_mul_matrixLInfNorm_mul_maxRectInner (S W : Matrix l m ℝ) {r : ℕ}
    (hfac : S.HasNonnegFactorization (Fin r)) :
    frobInner W S ≤ (r : ℝ) * matrixLInfNorm S * maxRectInner W := by
  rcases hfac with ⟨T, U, hT, hU, hTU⟩
  have hS : ∀ i j, S i j = ∑ k : Fin r, T i k * U k j := fun i j ↦ by
    rw [← hTU, Matrix.mul_apply]
  have hdecomp : frobInner W S =
      ∑ k : Fin r, ∑ i : l, ∑ j : m, W i j * (T i k * U k j) := by
    simp only [frobInner, hS, Finset.mul_sum]
    calc ∑ i : l, ∑ j : m, ∑ k : Fin r, W i j * (T i k * U k j)
        = ∑ i : l, ∑ k : Fin r, ∑ j : m, W i j * (T i k * U k j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : Fin r, ∑ i : l, ∑ j : m, W i j * (T i k * U k j) := Finset.sum_comm
  rw [hdecomp]
  have hterm : ∀ k : Fin r,
      ∑ i : l, ∑ j : m, W i j * (T i k * U k j) ≤ matrixLInfNorm S * maxRectInner W := by
    intro k
    refine rankOne_frobInner_le W (fun i ↦ hT i k) (fun j ↦ hU k j) (matrixLInfNorm_nonneg S)
      fun i j ↦ ?_
    have hle : T i k * U k j ≤ S i j := by
      rw [hS i j]
      exact Finset.single_le_sum (fun k' _ ↦ mul_nonneg (hT i k') (hU k' j)) (Finset.mem_univ k)
    exact hle.trans ((le_abs_self _).trans (abs_entry_le_matrixLInfNorm S i j))
  calc ∑ k : Fin r, ∑ i : l, ∑ j : m, W i j * (T i k * U k j)
      ≤ ∑ _k : Fin r, matrixLInfNorm S * maxRectInner W :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (r : ℝ) * matrixLInfNorm S * maxRectInner W := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Hyperplane separation lower bound in quotient form: for any nonnegative factorization of `S`
with inner dimension `r`, `⟨W, S⟩ / (‖S‖_∞ * max_{u,v} ⟨W, u vᵀ⟩) ≤ r`. -/
theorem frobInner_div_le_of_hasNonnegFactorization (S W : Matrix l m ℝ)
    (hS_pos : 0 < matrixLInfNorm S) (hW_pos : ∃ i j, 0 < W i j) {r : ℕ}
    (hfac : S.HasNonnegFactorization (Fin r)) :
    frobInner W S / (matrixLInfNorm S * maxRectInner W) ≤ (r : ℝ) := by
  have hrect_pos : 0 < maxRectInner W := maxRectInner_pos_of_exists_pos hW_pos
  have hden_pos : 0 < matrixLInfNorm S * maxRectInner W := mul_pos hS_pos hrect_pos
  rw [div_le_iff₀ hden_pos]
  calc frobInner W S
      ≤ (r : ℝ) * matrixLInfNorm S * maxRectInner W :=
        frobInner_le_mul_matrixLInfNorm_mul_maxRectInner S W hfac
    _ = (r : ℝ) * (matrixLInfNorm S * maxRectInner W) := by ring

/-- `ℕ∞`-valued hyperplane separation lower bound on `Matrix.nonnegRank S`. -/
theorem natCast_le_nonnegRank_of_hyperplane (S W : Matrix l m ℝ) (hS_pos : 0 < matrixLInfNorm S)
    (hW_pos : ∃ i j, 0 < W i j) {N : ℕ}
    (hN : (N : ℝ) ≤ frobInner W S / (matrixLInfNorm S * maxRectInner W)) :
    (N : ℕ∞) ≤ S.nonnegRank := by
  refine Matrix.le_nonnegRank_iff.mpr fun r hr ↦ ?_
  have hle : (N : ℝ) ≤ (r : ℝ) :=
    hN.trans (frobInner_div_le_of_hasNonnegFactorization S W hS_pos hW_pos hr)
  exact_mod_cast hle

end CslibFrontier
