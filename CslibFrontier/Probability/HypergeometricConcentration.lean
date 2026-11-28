module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Hypergeometric Concentration

Provides self-contained Vandermonde summation, adjacent-term ratio bounds, and an explicit
two-sided exponential tail bound for the hypergeometric distribution
$H(M, \Delta, k, j) = \binom{\Delta}{j}\binom{M - \Delta}{k - j}$ outside the $1\%$ interval
$[0.99 \mu, 1.01 \mu]$ around the mean $\mu = \Delta k / M$.

## Main definitions

- `CslibFrontier.Probability.hypergeomTerm`: the unnormalized hypergeometric weight
  $\binom{\Delta}{j}\binom{M - \Delta}{k - j}$.

## Main results

- `CslibFrontier.Probability.hypergeom_sum_eq_choose`: Vandermonde identity
  $\sum_{j=0}^{k} H(M, \Delta, k, j) = \binom{M}{k}$.
- `CslibFrontier.Probability.hypergeom_ratio_upper`: upper-tail adjacent-term ratio bound above the
  mean.
- `CslibFrontier.Probability.hypergeom_ratio_lower`: lower-tail adjacent-term ratio bound below the
  mean.
- `CslibFrontier.Probability.hypergeom_two_sided_tail`: explicit geometric two-sided $1\%$ tail
  bound.
-/

public section

namespace CslibFrontier.Probability

open Finset

/-- Unnormalized hypergeometric weight $\binom{\Delta}{j}\binom{M - \Delta}{k - j}$. -/
@[expose] def hypergeomTerm (M Δ k j : ℕ) : ℕ :=
  Δ.choose j * (M - Δ).choose (k - j)

/-- Vandermonde identity for `hypergeomTerm`: summing over `j ≤ k` yields `M.choose k`. -/
theorem hypergeom_sum_eq_choose {M Δ k : ℕ} (hΔ : Δ ≤ M) :
    ∑ j ∈ range (k + 1), hypergeomTerm M Δ k j = M.choose k := by
  have h := Nat.add_choose_eq Δ (M - Δ) k
  rw [Nat.add_sub_of_le hΔ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h.symm

private theorem hypergeom_step_nat {M Δ k j : ℕ} (hΔ : Δ ≤ M) (_hj_Δ : j < Δ) (hj_k : j < k)
    (hrem : k - j ≤ M - Δ) :
    (j + 1) * (M - Δ + j + 1 - k) * hypergeomTerm M Δ k (j + 1) =
      (Δ - j) * (k - j) * hypergeomTerm M Δ k j := by
  have h1 : Δ.choose (j + 1) * (j + 1) = Δ.choose j * (Δ - j) := by
    have := Nat.choose_succ_right_eq Δ j
    omega
  have h2 : (M - Δ).choose (k - j) * (k - j) =
      (M - Δ).choose (k - (j + 1)) * (M - Δ - (k - (j + 1))) := by
    have hkj : k - j = (k - (j + 1)) + 1 := by omega
    rw [hkj]
    exact Nat.choose_succ_right_eq (M - Δ) (k - (j + 1))
  have hsub : M - Δ - (k - (j + 1)) = M - Δ + j + 1 - k := by omega
  rw [hsub] at h2
  calc (j + 1) * (M - Δ + j + 1 - k) * (Δ.choose (j + 1) * (M - Δ).choose (k - (j + 1)))
      = (Δ.choose (j + 1) * (j + 1)) *
          ((M - Δ).choose (k - (j + 1)) * (M - Δ + j + 1 - k)) := by ring
    _ = (Δ.choose j * (Δ - j)) * ((M - Δ).choose (k - j) * (k - j)) := by rw [h1, ← h2]
    _ = (Δ - j) * (k - j) * (Δ.choose j * (M - Δ).choose (k - j)) := by ring

/-- Upper-tail adjacent-term ratio: whenever $j \ge \mu = \Delta k / M$,
$H(j+1) \le \frac{\mu}{j+1} H(j)$. -/
theorem hypergeom_ratio_upper {M Δ k j : ℕ} (hΔ : Δ ≤ M) (hj_k : j < k)
    (hge : Δ * k ≤ M * j) :
    (M : ℝ) * (j + 1 : ℝ) * (hypergeomTerm M Δ k (j + 1) : ℝ) ≤
      (Δ : ℝ) * (k : ℝ) * (hypergeomTerm M Δ k j : ℝ) := by
  by_cases hj_Δ : j < Δ
  · have hrem : k - j ≤ M - Δ := by
      by_contra hlt
      have h1 : M + j < Δ + k := by omega
      have h2 : (M : ℤ) * (j : ℤ) < (Δ : ℤ) * (k : ℤ) := by
        nlinarith [show (j : ℤ) < Δ by exact_mod_cast hj_Δ,
          show (j : ℤ) < k by exact_mod_cast hj_k,
          show (M : ℤ) + j + 1 ≤ Δ + k by exact_mod_cast h1]
      have : (Δ : ℤ) * (k : ℤ) ≤ (M : ℤ) * (j : ℤ) := by exact_mod_cast hge
      omega
    have hstep := hypergeom_step_nat hΔ hj_Δ hj_k hrem
    have hstepR : ((j + 1 : ℕ) : ℝ) * ((M - Δ + j + 1 - k : ℕ) : ℝ) *
        (hypergeomTerm M Δ k (j + 1) : ℝ) =
        ((Δ - j : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) * (hypergeomTerm M Δ k j : ℝ) := by
      exact_mod_cast hstep
    have hpos : (0 : ℝ) < ((M - Δ + j + 1 - k : ℕ) : ℝ) := by
      have : 0 < M - Δ + j + 1 - k := by omega
      positivity
    have hcast1 : ((Δ - j : ℕ) : ℝ) = (Δ : ℝ) - j := Nat.cast_sub (le_of_lt hj_Δ)
    have hcast2 : ((k - j : ℕ) : ℝ) = (k : ℝ) - j := Nat.cast_sub (le_of_lt hj_k)
    have hcast3 : ((M - Δ + j + 1 - k : ℕ) : ℝ) = (M : ℝ) - Δ - k + j + 1 := by
      have hnat : M - Δ + j + 1 - k + (Δ + k) = M + j + 1 := by omega
      have hR : ((M - Δ + j + 1 - k : ℕ) : ℝ) + ((Δ : ℝ) + k) = (M : ℝ) + j + 1 := by
        exact_mod_cast hnat
      linarith
    have hpoly : (M : ℝ) * ((Δ : ℝ) - j) * ((k : ℝ) - j) ≤
        (Δ : ℝ) * (k : ℝ) * ((M : ℝ) - Δ - k + j + 1) := by
      have hgeR : (Δ : ℝ) * (k : ℝ) ≤ (M : ℝ) * (j : ℝ) := by exact_mod_cast hge
      have hΔj : (0 : ℝ) ≤ (Δ : ℝ) + k - j := by
        have : (j : ℝ) ≤ Δ := by exact_mod_cast (le_of_lt hj_Δ)
        have : (0 : ℝ) ≤ k := by positivity
        linarith
      nlinarith
    have hmul : ((M - Δ + j + 1 - k : ℕ) : ℝ) *
        ((M : ℝ) * (j + 1 : ℝ) * (hypergeomTerm M Δ k (j + 1) : ℝ)) ≤
        ((M - Δ + j + 1 - k : ℕ) : ℝ) *
          ((Δ : ℝ) * (k : ℝ) * (hypergeomTerm M Δ k j : ℝ)) := by
      have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
      have hHnonneg : (0 : ℝ) ≤ (hypergeomTerm M Δ k j : ℝ) := by positivity
      calc ((M - Δ + j + 1 - k : ℕ) : ℝ) *
            ((M : ℝ) * (j + 1 : ℝ) * (hypergeomTerm M Δ k (j + 1) : ℝ))
          = (M : ℝ) * (((j + 1 : ℕ) : ℝ) * ((M - Δ + j + 1 - k : ℕ) : ℝ) *
              (hypergeomTerm M Δ k (j + 1) : ℝ)) := by rw [hj1]; ring
        _ = (M : ℝ) * (((Δ - j : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) *
              (hypergeomTerm M Δ k j : ℝ)) := by rw [hstepR]
        _ = ((M : ℝ) * ((Δ : ℝ) - j) * ((k : ℝ) - j)) *
              (hypergeomTerm M Δ k j : ℝ) := by rw [hcast1, hcast2]; ring
        _ ≤ ((Δ : ℝ) * (k : ℝ) * ((M : ℝ) - Δ - k + j + 1)) *
              (hypergeomTerm M Δ k j : ℝ) :=
            mul_le_mul_of_nonneg_right hpoly hHnonneg
        _ = ((M - Δ + j + 1 - k : ℕ) : ℝ) *
              ((Δ : ℝ) * (k : ℝ) * (hypergeomTerm M Δ k j : ℝ)) := by rw [hcast3]; ring
    exact le_of_mul_le_mul_left hmul hpos
  · have hzero : hypergeomTerm M Δ k (j + 1) = 0 := by
      simp [hypergeomTerm, Nat.choose_eq_zero_of_lt (by omega : Δ < j + 1)]
    rw [hzero]; simp only [CharP.cast_eq_zero, mul_zero]; positivity

/-- Lower-tail adjacent-term ratio: whenever $1 \le j \le \mu = \Delta k / M$,
$H(j-1) \le \frac{j}{\mu} H(j)$. -/
theorem hypergeom_ratio_lower {M Δ k j : ℕ} (hΔ : Δ ≤ M) (hk : k ≤ M)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hle : M * j ≤ Δ * k) :
    (Δ : ℝ) * (k : ℝ) * (hypergeomTerm M Δ k (j - 1) : ℝ) ≤
      (M : ℝ) * (j : ℝ) * (hypergeomTerm M Δ k j : ℝ) := by
  by_cases hrem : k - (j - 1) ≤ M - Δ
  · have hj_Δ : j - 1 < Δ := by
      by_contra hlt
      have h1 : Δ + 1 ≤ j := by omega
      have : Δ * M < j * M := by
        have hMpos : 0 < M := by omega
        exact Nat.mul_lt_mul_of_pos_right (by omega : Δ < j) hMpos
      have : Δ * k ≤ Δ * M := Nat.mul_le_mul_left Δ hk
      nlinarith
    have hstep := hypergeom_step_nat hΔ hj_Δ (by omega : j - 1 < k) hrem
    have hsub1 : j - 1 + 1 = j := by omega
    rw [hsub1] at hstep
    have hstepR : (j : ℝ) * ((M - Δ + (j - 1) + 1 - k : ℕ) : ℝ) *
        (hypergeomTerm M Δ k j : ℝ) =
        ((Δ - (j - 1) : ℕ) : ℝ) * ((k - (j - 1) : ℕ) : ℝ) *
          (hypergeomTerm M Δ k (j - 1) : ℝ) := by
      exact_mod_cast hstep
    have hpos : (0 : ℝ) < ((Δ - (j - 1) : ℕ) : ℝ) * ((k - (j - 1) : ℕ) : ℝ) := by
      have : 0 < Δ - (j - 1) := by omega
      have : 0 < k - (j - 1) := by omega
      positivity
    have hcast1 : ((Δ - (j - 1) : ℕ) : ℝ) = (Δ : ℝ) - j + 1 := by
      have hnat : Δ - (j - 1) + j = Δ + 1 := by omega
      have hR : ((Δ - (j - 1) : ℕ) : ℝ) + j = (Δ : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hcast2 : ((k - (j - 1) : ℕ) : ℝ) = (k : ℝ) - j + 1 := by
      have hnat : k - (j - 1) + j = k + 1 := by omega
      have hR : ((k - (j - 1) : ℕ) : ℝ) + j = (k : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hcast3 : ((M - Δ + (j - 1) + 1 - k : ℕ) : ℝ) = (M : ℝ) - Δ - k + j := by
      have hnat : M - Δ + (j - 1) + 1 - k + (Δ + k) = M + j := by omega
      have hR : ((M - Δ + (j - 1) + 1 - k : ℕ) : ℝ) + ((Δ : ℝ) + k) = (M : ℝ) + j := by
        exact_mod_cast hnat
      linarith
    have hpoly : (Δ : ℝ) * (k : ℝ) * ((M : ℝ) - Δ - k + j) ≤
        (M : ℝ) * ((Δ : ℝ) - j + 1) * ((k : ℝ) - j + 1) := by
      have hleR : (M : ℝ) * (j : ℝ) ≤ (Δ : ℝ) * (k : ℝ) := by exact_mod_cast hle
      have hMΔ : (Δ : ℝ) ≤ M := by exact_mod_cast hΔ
      have hΔj : (1 : ℝ) ≤ (Δ : ℝ) - j + 1 := by
        have : (j : ℝ) ≤ Δ := by exact_mod_cast (by omega : j ≤ Δ)
        linarith
      have hkj : (1 : ℝ) ≤ (k : ℝ) - j + 1 := by
        have : (j : ℝ) ≤ k := by exact_mod_cast hjk
        linarith
      have hM0 : (0 : ℝ) ≤ M := by positivity
      have hk0 : (0 : ℝ) ≤ k := by positivity
      nlinarith
    have hmul : (((Δ - (j - 1) : ℕ) : ℝ) * ((k - (j - 1) : ℕ) : ℝ)) *
        ((Δ : ℝ) * (k : ℝ) * (hypergeomTerm M Δ k (j - 1) : ℝ)) ≤
        (((Δ - (j - 1) : ℕ) : ℝ) * ((k - (j - 1) : ℕ) : ℝ)) *
          ((M : ℝ) * (j : ℝ) * (hypergeomTerm M Δ k j : ℝ)) := by
      have hHnonneg : (0 : ℝ) ≤ (hypergeomTerm M Δ k j : ℝ) := by positivity
      calc (((Δ - (j - 1) : ℕ) : ℝ) * ((k - (j - 1) : ℕ) : ℝ)) *
            ((Δ : ℝ) * (k : ℝ) * (hypergeomTerm M Δ k (j - 1) : ℝ))
          = (Δ : ℝ) * (k : ℝ) * (((Δ - (j - 1) : ℕ) : ℝ) * ((k - (j - 1) : ℕ) : ℝ) *
              (hypergeomTerm M Δ k (j - 1) : ℝ)) := by ring
        _ = (Δ : ℝ) * (k : ℝ) * ((j : ℝ) * ((M - Δ + (j - 1) + 1 - k : ℕ) : ℝ) *
              (hypergeomTerm M Δ k j : ℝ)) := by rw [← hstepR]
        _ = ((Δ : ℝ) * (k : ℝ) * ((M : ℝ) - Δ - k + j)) *
              ((j : ℝ) * (hypergeomTerm M Δ k j : ℝ)) := by rw [hcast3]; ring
        _ ≤ ((M : ℝ) * ((Δ : ℝ) - j + 1) * ((k : ℝ) - j + 1)) *
              ((j : ℝ) * (hypergeomTerm M Δ k j : ℝ)) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = (((Δ - (j - 1) : ℕ) : ℝ) * ((k - (j - 1) : ℕ) : ℝ)) *
              ((M : ℝ) * (j : ℝ) * (hypergeomTerm M Δ k j : ℝ)) := by rw [hcast1, hcast2]; ring
    exact le_of_mul_le_mul_left hmul hpos
  · have hzero : hypergeomTerm M Δ k (j - 1) = 0 := by
      simp [hypergeomTerm, Nat.choose_eq_zero_of_lt (by omega : M - Δ < k - (j - 1))]
    rw [hzero]; simp only [CharP.cast_eq_zero, mul_zero]; positivity

private theorem sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    ∑ m ∈ range L, r ^ m ≤ (1 - r)⁻¹ := by
  have h1 : (1 - r) * ∑ m ∈ range L, r ^ m = 1 - r ^ L := by
    induction L with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos : 0 < 1 - r := by linarith
  have hpow : 0 ≤ r ^ L := pow_nonneg hr0 L
  rw [← one_div, le_div_iff₀' hpos]
  linarith

/-- Two-sided $1\%$ hypergeometric concentration bound: for `0 < M`, `Δ ≤ M`, `k ≤ M` with mean
`μ = Δ k / M ≥ 400`, setting `t = ⌊μ / 200⌋ - 1`, the total hypergeometric weight outside
`[0.99 μ, 1.01 μ]` is at most `402 * (200 / 201)^t * M.choose k`. -/
theorem hypergeom_two_sided_tail {M Δ k : ℕ} (hM : 0 < M) (hΔ : Δ ≤ M) (hk : k ≤ M)
    (hμ : 400 * M ≤ Δ * k) :
    (∑ j ∈ (range (k + 1)).filter
        (fun j => 100 * M * j < 99 * Δ * k ∨ 101 * Δ * k < 100 * M * j),
        (hypergeomTerm M Δ k j : ℝ)) ≤
      402 * ((200 : ℝ) / 201) ^ ((Δ * k) / (200 * M) - 1) * (M.choose k : ℝ) := by
  set t := (Δ * k) / (200 * M) - 1
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hΔk_pos : (0 : ℝ) < (Δ : ℝ) * k := by
    have : 0 < Δ * k := by omega
    exact_mod_cast this
  have hterm_le_all : ∀ j ≤ k, (hypergeomTerm M Δ k j : ℝ) ≤ (M.choose k : ℝ) := by
    intro j hj
    have hsum := hypergeom_sum_eq_choose (k := k) hΔ
    have hle : hypergeomTerm M Δ k j ≤ ∑ i ∈ range (k + 1), hypergeomTerm M Δ k i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
    rw [hsum] at hle
    exact_mod_cast hle
  let S_lo := (range (k + 1)).filter fun j => 100 * M * j < 99 * Δ * k
  let S_hi := (range (k + 1)).filter fun j => 101 * Δ * k < 100 * M * j
  have hsub : (range (k + 1)).filter
      (fun j => 100 * M * j < 99 * Δ * k ∨ 101 * Δ * k < 100 * M * j) ⊆ S_lo ∪ S_hi := by
    intro j hj
    simp only [mem_filter, mem_union, S_lo, S_hi] at hj ⊢
    rcases hj.2 with h | h
    · exact Or.inl ⟨hj.1, h⟩
    · exact Or.inr ⟨hj.1, h⟩
  have h_hi : ∑ j ∈ S_hi, (hypergeomTerm M Δ k j : ℝ) ≤
      201 * ((200 : ℝ) / 201) ^ t * (M.choose k : ℝ) := by
    let j₀ := (201 * Δ * k + 200 * M - 1) / (200 * M)
    have hj₀_ge : 201 * Δ * k ≤ 200 * M * j₀ := by
      have hdiv : 200 * M * j₀ + (201 * Δ * k + 200 * M - 1) % (200 * M) =
          201 * Δ * k + 200 * M - 1 := Nat.div_add_mod _ _
      have hmod := Nat.mod_lt (201 * Δ * k + 200 * M - 1) (by omega : 0 < 200 * M)
      have hsub1 : 201 * Δ * k + 200 * M - 1 + 1 = 201 * Δ * k + 200 * M := by omega
      linarith
    have hj₀_le : 200 * M * j₀ ≤ 201 * Δ * k + 200 * M - 1 := Nat.mul_div_le _ _
    by_cases hkj₀ : k < j₀
    · have hemp : S_hi = ∅ := by
        ext j; simp only [S_hi, mem_filter, mem_range, notMem_empty, iff_false, not_and]
        intro hjk hhi
        have h1 : 200 * M * j ≤ 200 * M * k := Nat.mul_le_mul_left _ (by omega)
        have h2 : 200 * M * k + 200 * M ≤ 200 * M * j₀ := by
          have := Nat.mul_le_mul_left (200 * M) (show k + 1 ≤ j₀ by omega)
          linarith
        have h3 : 200 * M * j₀ < 201 * Δ * k + 200 * M := by omega
        linarith
      rw [hemp, sum_empty]; positivity
    · have hstep_hi : ∀ m : ℕ, j₀ + m ≤ k →
          (hypergeomTerm M Δ k (j₀ + m) : ℝ) ≤
            ((200 : ℝ) / 201) ^ m * (hypergeomTerm M Δ k j₀ : ℝ) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hle
          have h1 := hypergeom_ratio_upper hΔ (by omega : j₀ + m < k) (by
            have : 200 * M * j₀ ≤ 200 * M * (j₀ + m) := Nat.mul_le_mul_left _ (by omega)
            nlinarith)
          have hden : (201 : ℝ) * (Δ : ℝ) * k ≤ 200 * (M : ℝ) * ((j₀ + m : ℕ) + 1 : ℝ) := by
            have hnat : 201 * Δ * k ≤ 200 * M * (j₀ + m + 1) := by
              have : 200 * M * j₀ ≤ 200 * M * (j₀ + m + 1) := Nat.mul_le_mul_left _ (by omega)
              omega
            have hR : (201 : ℝ) * Δ * k ≤ 200 * M * ((j₀ + m + 1 : ℕ) : ℝ) := by
              exact_mod_cast hnat
            push_cast at hR ⊢; linarith
          have hrat : (hypergeomTerm M Δ k (j₀ + m + 1) : ℝ) ≤
              ((200 : ℝ) / 201) * (hypergeomTerm M Δ k (j₀ + m) : ℝ) := by
            have hH0 : (0 : ℝ) ≤ (hypergeomTerm M Δ k (j₀ + m + 1) : ℝ) := by positivity
            have hmul1 : (201 : ℝ) * (Δ : ℝ) * k * (hypergeomTerm M Δ k (j₀ + m + 1) : ℝ) ≤
                (200 : ℝ) * (Δ : ℝ) * k * (hypergeomTerm M Δ k (j₀ + m) : ℝ) := by
              have hA := mul_le_mul_of_nonneg_right hden hH0
              have hB : (200 : ℝ) * ((M : ℝ) * ((j₀ + m : ℕ) + 1 : ℝ) *
                  (hypergeomTerm M Δ k (j₀ + m + 1) : ℝ)) ≤
                  (200 : ℝ) * ((Δ : ℝ) * (k : ℝ) * (hypergeomTerm M Δ k (j₀ + m) : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 (by norm_num)
              linarith
            nlinarith
          calc (hypergeomTerm M Δ k (j₀ + (m + 1)) : ℝ)
              = (hypergeomTerm M Δ k (j₀ + m + 1) : ℝ) := by ring_nf
            _ ≤ ((200 : ℝ) / 201) * (hypergeomTerm M Δ k (j₀ + m) : ℝ) := hrat
            _ ≤ ((200 : ℝ) / 201) * (((200 : ℝ) / 201) ^ m * (hypergeomTerm M Δ k j₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
            _ = ((200 : ℝ) / 201) ^ (m + 1) * (hypergeomTerm M Δ k j₀ : ℝ) := by ring
      have hgap : ∀ j ∈ S_hi, j₀ + t ≤ j := by
        intro j hj
        simp only [S_hi, mem_filter, mem_range] at hj
        have htd : 200 * M * ((Δ * k) / (200 * M)) ≤ Δ * k := Nat.mul_div_le _ _
        have h200t : 200 * M * t + 200 * M ≤ Δ * k := by
          have h2 : (Δ * k) / (200 * M) ≥ 2 := by
            have := Nat.div_le_div_right (c := 200 * M) hμ
            rw [show 400 * M = 2 * (200 * M) by ring,
              Nat.mul_div_cancel _ (by omega : 0 < 200 * M)] at this
            exact this
          have : 200 * M * t + 200 * M = 200 * M * ((Δ * k) / (200 * M)) := by
            rw [← mul_add_one]; congr 1; omega
          omega
        have h1 : 200 * M * (j₀ + t) ≤ 202 * Δ * k := by
          have : 200 * M * j₀ ≤ 201 * Δ * k + 200 * M := by omega
          nlinarith
        nlinarith
      calc ∑ j ∈ S_hi, (hypergeomTerm M Δ k j : ℝ)
          ≤ ∑ j ∈ S_hi, ((200 : ℝ) / 201) ^ (j - j₀) * (hypergeomTerm M Δ k j₀ : ℝ) := by
            refine sum_le_sum fun j hj => ?_
            have hge' := hgap j hj
            have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hj).1)
            have hjm : j₀ + (j - j₀) = j := by omega
            simpa [hjm] using hstep_hi (j - j₀) (by omega)
        _ = (∑ j ∈ S_hi, ((200 : ℝ) / 201) ^ (j - j₀)) * (hypergeomTerm M Δ k j₀ : ℝ) := by
            rw [← sum_mul]
        _ ≤ (∑ m ∈ range (k + 1), ((200 : ℝ) / 201) ^ (t + m)) * (M.choose k : ℝ) := by
            refine mul_le_mul ?_ (hterm_le_all j₀ (by omega)) (by positivity) (by positivity)
            have hinj : ∀ j ∈ S_hi, j - j₀ - t ∈ range (k + 1) := by
              intro j hj
              have hlt : j < k + 1 := mem_range.1 (mem_filter.1 hj).1
              exact mem_range.2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
                (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt))
            calc ∑ j ∈ S_hi, ((200 : ℝ) / 201) ^ (j - j₀)
                = ∑ j ∈ S_hi, ((200 : ℝ) / 201) ^ (t + (j - j₀ - t)) := by
                  refine sum_congr rfl fun j hj => ?_
                  have := hgap j hj; congr 1; omega
              _ = ∑ m ∈ S_hi.image (fun j => j - j₀ - t), ((200 : ℝ) / 201) ^ (t + m) := by
                  rw [sum_image]
                  intro a ha b hb hab
                  dsimp only at hab
                  have := hgap a ha; have := hgap b hb; omega
              _ ≤ ∑ m ∈ range (k + 1), ((200 : ℝ) / 201) ^ (t + m) :=
                  sum_le_sum_of_subset_of_nonneg
                    (fun m hm => by obtain ⟨j, hj, rfl⟩ := mem_image.1 hm; exact hinj j hj)
                    (fun _ _ _ => by positivity)
        _ = ((200 : ℝ) / 201) ^ t * (∑ m ∈ range (k + 1), ((200 : ℝ) / 201) ^ m) *
              (M.choose k : ℝ) := by
            simp_rw [pow_add, ← mul_sum]
        _ ≤ ((200 : ℝ) / 201) ^ t * (1 - (200 : ℝ) / 201)⁻¹ * (M.choose k : ℝ) := by
            have := sum_geom_le (r := (200 : ℝ) / 201) (by norm_num) (by norm_num) (k + 1)
            have hpow : (0 : ℝ) ≤ ((200 : ℝ) / 201) ^ t := by positivity
            have hch : (0 : ℝ) ≤ (M.choose k : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hpow) hch
        _ = 201 * ((200 : ℝ) / 201) ^ t * (M.choose k : ℝ) := by
            rw [show (1 - (200 : ℝ) / 201)⁻¹ = 201 by norm_num]; ring
  have h_lo : ∑ j ∈ S_lo, (hypergeomTerm M Δ k j : ℝ) ≤
      201 * ((200 : ℝ) / 201) ^ t * (M.choose k : ℝ) := by
    let j₀ := (199 * Δ * k) / (200 * M)
    have hj₀_le : 200 * M * j₀ ≤ 199 * Δ * k := Nat.mul_div_le _ _
    have hj₀_ge : 199 * Δ * k < 200 * M * (j₀ + 1) := by
      have hdiv : 200 * M * j₀ + (199 * Δ * k) % (200 * M) = 199 * Δ * k := Nat.div_add_mod _ _
      have hmod := Nat.mod_lt (199 * Δ * k) (by omega : 0 < 200 * M)
      have hmul : 200 * M * (j₀ + 1) = 200 * M * j₀ + 200 * M := by ring
      linarith
    have hj₀_lek : j₀ ≤ k := by
      have : Δ * k ≤ M * k := Nat.mul_le_mul_right k hΔ
      nlinarith
    have hstep_lo : ∀ m : ℕ, m ≤ j₀ →
        (hypergeomTerm M Δ k (j₀ - m) : ℝ) ≤
          ((199 : ℝ) / 200) ^ m * (hypergeomTerm M Δ k j₀ : ℝ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hle
        have h1 := hypergeom_ratio_lower hΔ hk (by omega : 1 ≤ j₀ - m) (by omega : j₀ - m ≤ k)
          (by
            have : 200 * M * (j₀ - m) ≤ 200 * M * j₀ := Nat.mul_le_mul_left _ (by omega)
            nlinarith)
        have hnum : 200 * (M : ℝ) * ((j₀ - m : ℕ) : ℝ) ≤ 199 * (Δ : ℝ) * k := by
          have hnat : 200 * M * (j₀ - m) ≤ 199 * Δ * k := by
            have : 200 * M * (j₀ - m) ≤ 200 * M * j₀ := Nat.mul_le_mul_left _ (by omega)
            omega
          exact_mod_cast hnat
        have hrat : (hypergeomTerm M Δ k (j₀ - m - 1) : ℝ) ≤
            ((199 : ℝ) / 200) * (hypergeomTerm M Δ k (j₀ - m) : ℝ) := by
          have hH0 : (0 : ℝ) ≤ (hypergeomTerm M Δ k (j₀ - m) : ℝ) := by positivity
          have hmul1 : 200 * (Δ : ℝ) * k * (hypergeomTerm M Δ k (j₀ - m - 1) : ℝ) ≤
              199 * (Δ : ℝ) * k * (hypergeomTerm M Δ k (j₀ - m) : ℝ) := by
            have hA := mul_le_mul_of_nonneg_right hnum hH0
            have hB : 200 * ((Δ : ℝ) * (k : ℝ) * (hypergeomTerm M Δ k (j₀ - m - 1) : ℝ)) ≤
                200 * ((M : ℝ) * ((j₀ - m : ℕ) : ℝ) * (hypergeomTerm M Δ k (j₀ - m) : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by norm_num)
            linarith
          nlinarith
        calc (hypergeomTerm M Δ k (j₀ - (m + 1)) : ℝ)
            = (hypergeomTerm M Δ k (j₀ - m - 1) : ℝ) := rfl
          _ ≤ ((199 : ℝ) / 200) * (hypergeomTerm M Δ k (j₀ - m) : ℝ) := hrat
          _ ≤ ((199 : ℝ) / 200) * (((199 : ℝ) / 200) ^ m * (hypergeomTerm M Δ k j₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
          _ = ((199 : ℝ) / 200) ^ (m + 1) * (hypergeomTerm M Δ k j₀ : ℝ) := by ring
    have hgap : ∀ j ∈ S_lo, j + t ≤ j₀ := by
      intro j hj
      simp only [S_lo, mem_filter, mem_range] at hj
      have htd : 200 * M * ((Δ * k) / (200 * M)) ≤ Δ * k := Nat.mul_div_le _ _
      have h200t : 200 * M * t + 200 * M ≤ Δ * k := by
        have h2 : (Δ * k) / (200 * M) ≥ 2 := by
          have := Nat.div_le_div_right (c := 200 * M) hμ
          rw [show 400 * M = 2 * (200 * M) by ring,
            Nat.mul_div_cancel _ (by omega : 0 < 200 * M)] at this
          exact this
        have : 200 * M * t + 200 * M = 200 * M * ((Δ * k) / (200 * M)) := by
          rw [← mul_add_one]; congr 1; omega
        omega
      nlinarith
    have hrle : (199 : ℝ) / 200 ≤ (200 : ℝ) / 201 := by norm_num
    calc ∑ j ∈ S_lo, (hypergeomTerm M Δ k j : ℝ)
        ≤ ∑ j ∈ S_lo, ((199 : ℝ) / 200) ^ (j₀ - j) * (hypergeomTerm M Δ k j₀ : ℝ) := by
          refine sum_le_sum fun j hj => ?_
          have hge' := hgap j hj
          have hjm : j₀ - (j₀ - j) = j := by omega
          simpa [hjm] using hstep_lo (j₀ - j) (by omega)
      _ = (∑ j ∈ S_lo, ((199 : ℝ) / 200) ^ (j₀ - j)) * (hypergeomTerm M Δ k j₀ : ℝ) := by
          rw [← sum_mul]
      _ ≤ (∑ m ∈ range (k + 1), ((199 : ℝ) / 200) ^ (t + m)) * (M.choose k : ℝ) := by
          refine mul_le_mul ?_ (hterm_le_all j₀ hj₀_lek) (by positivity) (by positivity)
          calc ∑ j ∈ S_lo, ((199 : ℝ) / 200) ^ (j₀ - j)
              = ∑ j ∈ S_lo, ((199 : ℝ) / 200) ^ (t + (j₀ - j - t)) := by
                refine sum_congr rfl fun j hj => ?_
                have := hgap j hj; congr 1; omega
            _ = ∑ m ∈ S_lo.image (fun j => j₀ - j - t), ((199 : ℝ) / 200) ^ (t + m) := by
                rw [sum_image]
                intro a ha b hb hab
                dsimp only at hab
                have := hgap a ha; have := hgap b hb; omega
            _ ≤ ∑ m ∈ range (k + 1), ((199 : ℝ) / 200) ^ (t + m) :=
                sum_le_sum_of_subset_of_nonneg
                  (fun m hm => by
                    obtain ⟨j, hj, rfl⟩ := mem_image.1 hm
                    exact mem_range.2 (by omega))
                  (fun _ _ _ => by positivity)
      _ = ((199 : ℝ) / 200) ^ t * (∑ m ∈ range (k + 1), ((199 : ℝ) / 200) ^ m) *
            (M.choose k : ℝ) := by
          simp_rw [pow_add, ← mul_sum]
      _ ≤ ((199 : ℝ) / 200) ^ t * (1 - (199 : ℝ) / 200)⁻¹ * (M.choose k : ℝ) := by
          have := sum_geom_le (r := (199 : ℝ) / 200) (by norm_num) (by norm_num) (k + 1)
          have hpow : (0 : ℝ) ≤ ((199 : ℝ) / 200) ^ t := by positivity
          have hch : (0 : ℝ) ≤ (M.choose k : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hpow) hch
      _ ≤ 201 * ((200 : ℝ) / 201) ^ t * (M.choose k : ℝ) := by
          have hpowle : ((199 : ℝ) / 200) ^ t ≤ ((200 : ℝ) / 201) ^ t :=
            pow_le_pow_left₀ (by norm_num) hrle t
          have hch : (0 : ℝ) ≤ (M.choose k : ℝ) := by positivity
          have hinv : (1 - (199 : ℝ) / 200)⁻¹ = (200 : ℝ) := by norm_num
          rw [hinv]
          have hpow0 : (0 : ℝ) ≤ ((200 : ℝ) / 201) ^ t := by positivity
          nlinarith
  calc ∑ j ∈ (range (k + 1)).filter
        (fun j => 100 * M * j < 99 * Δ * k ∨ 101 * Δ * k < 100 * M * j),
        (hypergeomTerm M Δ k j : ℝ)
      ≤ ∑ j ∈ S_lo ∪ S_hi, (hypergeomTerm M Δ k j : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ (∑ j ∈ S_lo, (hypergeomTerm M Δ k j : ℝ)) +
        ∑ j ∈ S_hi, (hypergeomTerm M Δ k j : ℝ) := by
        have h := Finset.sum_union_inter (s₁ := S_lo) (s₂ := S_hi)
          (f := fun j => (hypergeomTerm M Δ k j : ℝ))
        have h0 : (0 : ℝ) ≤ ∑ j ∈ S_lo ∩ S_hi, (hypergeomTerm M Δ k j : ℝ) := by positivity
        linarith
    _ ≤ 402 * ((200 : ℝ) / 201) ^ t * (M.choose k : ℝ) := by linarith

end CslibFrontier.Probability
