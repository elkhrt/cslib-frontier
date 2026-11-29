module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path-Graph Spectral Gap Inequalities

Elementary Cauchy–Schwarz lower bounds for the discrete Dirichlet energy on a finite path graph
`Fin n`: the spectral gap `1 / n²` for mean-zero complex vectors and the pinned lower bound
`1 / (4 n²)` for vectors penalized at a single boundary or interior vertex.

## Main results

- `pathLaplacian_spectralGap`: for `n ≥ 1` and `∑ i, x i = 0`,
  `(1 / n²) ∑ ‖x i‖² ≤ (1 / 2) ∑ ‖x (k + 1) - x k‖²`.
- `pinnedPath_lowerBound`: for `n ≥ 1` and any vertex `v₀ : Fin n`,
  `(1 / (4 n²)) ∑ ‖x i‖² ≤ ‖x v₀‖² + (1 / 2) ∑ ‖x (k + 1) - x k‖²`.
-/

public section

namespace CslibFrontier.Analysis

open Finset
open scoped BigOperators

private theorem finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 =
      2 * (s.card : ℝ) * ∑ a ∈ s, f a ^ 2 - 2 * (∑ a ∈ s, f a) ^ 2 := by
    have h1 : ∀ a b : ι, (f a - f b) ^ 2 = f a ^ 2 + f b ^ 2 - 2 * (f a * f b) := fun a b => by
      ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    simp only [← Finset.mul_sum]
    ring
  linarith

private theorem norm_sq_sub_le_path_sum {n : ℕ} (x : Fin n → ℂ) (i j : Fin n)
    (hij : i.val ≤ j.val) :
    ‖x j - x i‖ ^ 2 ≤
      (n : ℝ) * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
  let d : ℕ → ℂ := fun k =>
    if hk : k + 1 < n then x ⟨k + 1, hk⟩ - x ⟨k, by omega⟩ else 0
  have htel : ∀ m : ℕ, (hm : i.val + m < n) →
      x ⟨i.val + m, hm⟩ - x i = ∑ r ∈ Finset.range m, d (i.val + r) := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hdm : d (i.val + m) =
          x ⟨i.val + m + 1, by omega⟩ - x ⟨i.val + m, by omega⟩ := by
        simp only [d, show i.val + m + 1 < n by omega, ↓reduceDIte]
      rw [hdm]
      have heq : (⟨i.val + (m + 1), hm⟩ : Fin n) = ⟨i.val + m + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq]; ring
  let m := j.val - i.val
  have hm : i.val + m < n := by have := j.isLt; dsimp only [m]; omega
  have hj_eq : j = ⟨i.val + m, hm⟩ := Fin.ext (by dsimp only [m]; omega)
  have hdiff : x j - x i = ∑ r ∈ Finset.range m, d (i.val + r) := by
    rw [hj_eq]; exact htel m hm
  rw [hdiff]
  have h1 : ‖∑ r ∈ Finset.range m, d (i.val + r)‖ ≤
      ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ := norm_sum_le _ _
  have h2 : (∑ r ∈ Finset.range m, ‖d (i.val + r)‖) ^ 2 ≤
      (m : ℝ) * ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ ^ 2 := by
    simpa [Finset.card_range] using
      finset_sq_sum_le_card_mul_sum_sq (Finset.range m) (fun r => ‖d (i.val + r)‖)
  have h3 : ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ ^ 2 ≤
      ∑ k : Fin (n - 1), ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
    let shiftEmb : ℕ ↪ ℕ := ⟨fun r => i.val + r, fun a b h => by dsimp only at h; omega⟩
    have hsub : ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ ^ 2 =
        ∑ k ∈ (Finset.range m).map shiftEmb, ‖d k‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hsub]
    have hsubset : (Finset.range m).map shiftEmb ⊆ Finset.range (n - 1) := by
      intro k hk
      simp only [Finset.mem_map, Finset.mem_range] at hk ⊢
      obtain ⟨r, hr, rfl⟩ := hk
      change i.val + r < n - 1
      have := j.isLt; dsimp only [m] at hr; omega
    calc ∑ k ∈ (Finset.range m).map shiftEmb, ‖d k‖ ^ 2
        ≤ ∑ k ∈ Finset.range (n - 1), ‖d k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset fun _ _ _ => sq_nonneg _
      _ = ∑ k : Fin (n - 1), ‖d k.val‖ ^ 2 :=
          (Fin.sum_univ_eq_sum_range (fun k => ‖d k‖ ^ 2) (n - 1)).symm
      _ = ∑ k : Fin (n - 1), ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [d, show k.val + 1 < n by omega, ↓reduceDIte]
  have hm_le : (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show m ≤ n by have := j.isLt; dsimp only [m]; omega)
  calc ‖∑ r ∈ Finset.range m, d (i.val + r)‖ ^ 2
      ≤ (∑ r ∈ Finset.range m, ‖d (i.val + r)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (m : ℝ) * ∑ r ∈ Finset.range m, ‖d (i.val + r)‖ ^ 2 := h2
    _ ≤ (n : ℝ) * ∑ k : Fin (n - 1),
          ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 :=
        mul_le_mul hm_le h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)

private theorem norm_sq_sub_le_path_sum_any {n : ℕ} (x : Fin n → ℂ) (i j : Fin n) :
    ‖x j - x i‖ ^ 2 ≤
      (n : ℝ) * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
  rcases le_total i.val j.val with hij | hji
  · exact norm_sq_sub_le_path_sum x i j hij
  · rw [← norm_neg, neg_sub]
    exact norm_sq_sub_le_path_sum x j i hji

/-- Path-graph spectral gap for mean-zero complex vectors: if `∑ i, x i = 0` on `Fin n` (`n ≥ 1`),
then `(1 / n²) ∑ ‖x i‖² ≤ (1 / 2) ∑ ‖x (k + 1) - x k‖²`. -/
theorem pathLaplacian_spectralGap {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℂ)
    (hsum : ∑ i : Fin n, x i = 0) :
    (1 : ℝ) / (n : ℝ) ^ 2 * ∑ i : Fin n, ‖x i‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hident : ∑ i : Fin n, ∑ j : Fin n, ‖x j - x i‖ ^ 2 =
      2 * (n : ℝ) * ∑ i : Fin n, ‖x i‖ ^ 2 := by
    have hexp (a b : ℂ) : ‖b - a‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2 - 2 * (b * star a).re := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
      have hre : (b * star a).re = b.re * a.re + b.im * a.im := by
        simp [Complex.mul_re]
      have hre' : (b * (starRingEnd ℂ) a).re = b.re * a.re + b.im * a.im := by
        simp [Complex.mul_re]
      linarith
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross : ∑ i : Fin n, ∑ j : Fin n, (x j * star (x i)).re = 0 := by
      have h1 : ∑ i : Fin n, ∑ j : Fin n, x j * star (x i) = 0 := by
        simp_rw [← Finset.sum_mul, hsum, zero_mul, Finset.sum_const_zero]
      have h2 := congrArg Complex.re h1
      simpa only [Complex.re_sum, Complex.zero_re] using h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcross,
      mul_zero, sub_zero, ← Finset.mul_sum]
    ring
  have hbound : ∑ i : Fin n, ∑ j : Fin n, ‖x j - x i‖ ^ 2 ≤
      (n : ℝ) ^ 3 * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, ‖x j - x i‖ ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n,
            (n : ℝ) * ∑ k : Fin (n - 1),
              ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            norm_sq_sub_le_path_sum_any x i j
      _ = (n : ℝ) ^ 3 * ∑ k : Fin (n - 1),
            ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hident] at hbound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Pinned path-graph lower bound: for any vertex `v₀ : Fin n` (`n ≥ 1`) and `x : Fin n → ℂ`,
`(1 / (4 n²)) ∑ ‖x i‖² ≤ ‖x v₀‖² + (1 / 2) ∑ ‖x (k + 1) - x k‖²`. -/
theorem pinnedPath_lowerBound {n : ℕ} (hn : 1 ≤ n) (v₀ : Fin n) (x : Fin n → ℂ) :
    (1 : ℝ) / (4 * (n : ℝ) ^ 2) * ∑ i : Fin n, ‖x i‖ ^ 2 ≤
      ‖x v₀‖ ^ 2 +
      (1 / 2 : ℝ) * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpoint (i : Fin n) :
      ‖x i‖ ^ 2 ≤ 2 * ‖x v₀‖ ^ 2 +
        2 * (n : ℝ) * ∑ k : Fin (n - 1),
          ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
    have htri : ‖x i‖ ≤ ‖x v₀‖ + ‖x i - x v₀‖ := by
      simpa [add_sub_cancel] using norm_add_le (x v₀) (x i - x v₀)
    have hsq : ‖x i‖ ^ 2 ≤ 2 * ‖x v₀‖ ^ 2 + 2 * ‖x i - x v₀‖ ^ 2 := by
      have h1 : ‖x i‖ ^ 2 ≤ (‖x v₀‖ + ‖x i - x v₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : 0 ≤ (‖x v₀‖ - ‖x i - x v₀‖) ^ 2 := sq_nonneg _
      nlinarith
    have hpath := norm_sq_sub_le_path_sum_any x v₀ i
    nlinarith
  have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤
      2 * (n : ℝ) * ‖x v₀‖ ^ 2 +
      2 * (n : ℝ) ^ 2 * ∑ k : Fin (n - 1),
        ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, (2 * ‖x v₀‖ ^ 2 +
            2 * (n : ℝ) * ∑ k : Fin (n - 1),
              ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hpoint i
      _ = 2 * (n : ℝ) * ‖x v₀‖ ^ 2 +
          2 * (n : ℝ) ^ 2 * ∑ k : Fin (n - 1),
            ‖x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2n : 2 * (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
  have hnn1 : 0 ≤ ‖x v₀‖ ^ 2 := sq_nonneg _
  nlinarith

end CslibFrontier.Analysis
