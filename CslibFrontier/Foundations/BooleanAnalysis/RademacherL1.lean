module

public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Rademacher $L_1$ Moments via Wallis' Product and Symmetric Linear Projections

Computes exact closed-form $L_1$ expectations of uniform Rademacher sums
$\sum_{i=1}^m \varepsilon_i$ ($\varepsilon_i \in \{\pm 1\}$) for even and odd $m$, connects the
central binomial probability $\binom{2k}{k} / 2^{2k}$ to Wallis' product `Real.Wallis.W`, and
proves the non-asymptotic $\sqrt{2/\pi} \sqrt{1 + 1/m}$ upper bound on the $L_2$ norm of
coordinate-symmetric degree-$1$ projections of bounded Boolean functions.

## Main definitions

* `rademacherSign`: maps `Bool` to `±1 : ℝ`.
* `rademacherSum`: sum $\sum_{i : \mathrm{Fin}\ m} \varepsilon_i$ of $m$ Rademacher variables.

## Main results

* `expect_abs_rademacherSum_even`, `expect_abs_rademacherSum_odd`: exact $L_1$ moments of uniform
  Rademacher sums.
* `centralBinom_div_pow_sq_eq_wallis`, `sqrt_two_div_pi_le_centralBinom_div_pow`: exact Wallis
  identity and non-asymptotic lower bound for $\binom{2k}{k} / 2^{2k}$.
* `expect_abs_rademacherSum_le`: $\mathbb{E}[|\sum_{i=1}^m \varepsilon_i|] \le
  \sqrt{2/\pi}\sqrt{m + 1}$.
* `l2_symmetric_linear_proj_le`: sharp $\sqrt{2/\pi}\sqrt{1 + 1/m}$ $L_2$ bound for bounded
  Boolean functions with equal degree-$1$ Fourier coefficients.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib.Probability
open scoped BigOperators ENNReal

/-- Maps a Boolean value to its Rademacher sign (`true ↦ 1`, `false ↦ -1`). -/
@[expose] def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Sum of `m` Rademacher signs `∑ i : Fin m, rademacherSign (x i)`. -/
@[expose] def rademacherSum (m : ℕ) (x : Fin m → Bool) : ℝ :=
  ∑ i : Fin m, rademacherSign (x i)

/-- Rewrites a Rademacher sum in terms of Hamming weight: `2 * wt(x) - m`. -/
theorem rademacherSum_eq_hamming (m : ℕ) (x : Fin m → Bool) :
    rademacherSum m x = 2 * ((univ.filter fun i : Fin m ↦ x i = true).card : ℝ) - (m : ℝ) := by
  classical
  have hpt (i : Fin m) : rademacherSign (x i) = (if x i = true then (2 : ℝ) else 0) - 1 := by
    cases x i <;> norm_num [rademacherSign]
  simp_rw [rademacherSum, hpt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (2 : ℝ)]

/-- Number of `x : Fin m → Bool` with exact Hamming weight `j` is `m.choose j`. -/
theorem card_hammingWeight (m j : ℕ) :
    ((univ : Finset (Fin m → Bool)).filter
      fun x ↦ (univ.filter fun i : Fin m ↦ x i = true).card = j).card = m.choose j := by
  classical
  let toSet (x : Fin m → Bool) : Finset (Fin m) := univ.filter fun i ↦ x i = true
  have hinj : Function.Injective toSet := fun x y h ↦ by
    funext i
    have hi : i ∈ toSet x ↔ i ∈ toSet y := by rw [h]
    simp only [toSet, mem_filter, mem_univ, true_and] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all
  have himg : ((univ : Finset (Fin m → Bool)).filter fun x ↦ (toSet x).card = j).image toSet =
      (univ : Finset (Fin m)).powersetCard j := by
    ext s
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hs
      refine ⟨fun i ↦ decide (i ∈ s), ?_, ?_⟩
      · have : toSet (fun i ↦ decide (i ∈ s)) = s := by ext i; simp [toSet]
        rw [this]; exact hs
      · ext i; simp [toSet]
  rw [← card_image_of_injective _ hinj, himg, card_powersetCard, card_univ, Fintype.card_fin]

private theorem binomial_telescope_term (n j : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) - 2 * (j : ℝ)) * (n.choose j : ℝ) =
      (n : ℝ) * (((n - 1).choose j : ℝ) - if j = 0 then 0 else ((n - 1).choose (j - 1) : ℝ)) := by
  cases j with
  | zero =>
    simp [Nat.choose_zero_right]
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    have hpas : ((m + 1).choose (j + 1) : ℝ) = (m.choose j : ℝ) + (m.choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m j
    have habs : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
      have h1 : (m + 1) * m.choose j = (m + 1).choose (j + 1) * (j + 1) :=
        Nat.add_one_mul_choose_eq m j
      have h2 : ((j + 1 : ℕ) * (m + 1).choose (j + 1) : ℕ) = (m + 1) * m.choose j := by
        linarith
      exact_mod_cast h2
    have h1 : ((m + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) -
        2 * (((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ)) =
        ((m + 1 : ℕ) : ℝ) * ((m.choose (j + 1) : ℝ) - (m.choose j : ℝ)) := by
      rw [habs, hpas]; ring
    linarith

private theorem sum_binomial_telescope (n r : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range (r + 1), ((n : ℝ) - 2 * (j : ℝ)) * (n.choose j : ℝ) =
      (n : ℝ) * ((n - 1).choose r : ℝ) := by
  induction r with
  | zero =>
    simp [Nat.choose_zero_right]
  | succ r ih =>
    rw [sum_range_succ, ih, binomial_telescope_term n (r + 1) hn]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- Exact $L_1$ moment of an even-length uniform Rademacher sum:
$\mathbb{E}[|\sum_{i=1}^{2k} \varepsilon_i|] = 2k \binom{2k}{k} / 2^{2k}$. -/
theorem expect_abs_rademacherSum_even (k : ℕ) :
    (∑ x : Fin (2 * k) → Bool,
      ((PMF.uniformOfFintype (Fin (2 * k) → Bool) x).toReal) * |rademacherSum (2 * k) x|) =
      (2 * (k : ℝ)) * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  classical
  cases k with
  | zero => simp [rademacherSum]
  | succ k =>
    set m := 2 * (k + 1)
    have hfib := sum_fiberwise_of_maps_to
      (s := (univ : Finset (Fin m → Bool))) (t := range (m + 1))
      (g := fun x ↦ (univ.filter fun i : Fin m ↦ x i = true).card)
      (f := fun x ↦ |rademacherSum m x|)
      (fun x _ ↦ mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))))
    have hsum : ∑ x : Fin m → Bool, |rademacherSum m x| =
        ∑ j ∈ range (m + 1), |(2 * (j : ℝ) - (m : ℝ))| * (m.choose j : ℝ) := by
      rw [← hfib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_congr rfl (fun x hx ↦ by
        rw [rademacherSum_eq_hamming, (mem_filter.mp hx).2]), sum_const, nsmul_eq_mul,
        card_hammingWeight, mul_comm]
    have hsplit : ∑ j ∈ range (m + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
        2 * ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
      have h1 : range (m + 1) = range (k + 1) ∪ (Icc (k + 1) m) := by
        ext j; simp only [mem_range, mem_union, mem_Icc, m]; omega
      have hdisj : Disjoint (range (k + 1)) (Icc (k + 1) m) := by
        rw [disjoint_left]; intro j h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
      rw [h1, sum_union hdisj]
      have hL : ∑ j ∈ range (k + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
          ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
        refine sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hle : 2 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * j ≤ m by omega)
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      have hR : ∑ j ∈ Icc (k + 1) m, |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
          ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
        have hmid : Icc (k + 1) m = insert (k + 1) (Icc (k + 2) m) := by
          ext j; simp only [mem_Icc, mem_insert, m]; omega
        rw [hmid, sum_insert (by simp)]
        have hzero : |2 * ((k + 1 : ℕ) : ℝ) - (m : ℝ)| * (m.choose (k + 1) : ℝ) = 0 := by
          have : 2 * ((k + 1 : ℕ) : ℝ) - (m : ℝ) = 0 := by dsimp only [m]; push_cast; ring
          rw [this, abs_zero, zero_mul]
        rw [hzero, zero_add]
        refine sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
        · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
        · intro r hr
          rw [mem_range] at hr
          exact ⟨m - r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [mem_Icc] at hj
          have hge : (m : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (show m ≤ 2 * j by omega)
          rw [abs_of_nonneg (sub_nonneg.mpr hge), Nat.choose_symm hj.2,
            Nat.cast_sub hj.2]
          ring
      rw [hL, hR]; ring
    have htel := sum_binomial_telescope m k (by omega)
    have hdouble : 2 * ((m - 1).choose k : ℝ) = (m.choose (k + 1) : ℝ) := by
      have hm1 : m - 1 = 2 * k + 1 := by omega
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this
      have hpas : m.choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
        Nat.choose_succ_succ (2 * k + 1) k
      rw [hm1, hpas, hsym]; push_cast; ring
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_sum, hsum, hsplit, htel]
    rw [show 2 * ((m : ℝ) * ((m - 1).choose k : ℝ)) =
        (m : ℝ) * (2 * ((m - 1).choose k : ℝ)) by ring, hdouble]
    dsimp only [m]
    push_cast
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]
    field_simp

/-- Exact $L_1$ moment of an odd-length uniform Rademacher sum:
$\mathbb{E}[|\sum_{i=1}^{2k+1} \varepsilon_i|] = (2k + 1) \binom{2k}{k} / 2^{2k}$. -/
theorem expect_abs_rademacherSum_odd (k : ℕ) :
    (∑ x : Fin (2 * k + 1) → Bool,
      ((PMF.uniformOfFintype (Fin (2 * k + 1) → Bool) x).toReal) *
        |rademacherSum (2 * k + 1) x|) =
      (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  classical
  set m := 2 * k + 1
  have hfib := sum_fiberwise_of_maps_to
    (s := (univ : Finset (Fin m → Bool))) (t := range (m + 1))
    (g := fun x ↦ (univ.filter fun i : Fin m ↦ x i = true).card)
    (f := fun x ↦ |rademacherSum m x|)
    (fun x _ ↦ mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))))
  have hsum : ∑ x : Fin m → Bool, |rademacherSum m x| =
      ∑ j ∈ range (m + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) := by
    rw [← hfib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_congr rfl (fun x hx ↦ by
      rw [rademacherSum_eq_hamming, (mem_filter.mp hx).2]), sum_const, nsmul_eq_mul,
      card_hammingWeight, mul_comm]
  have hsplit : ∑ j ∈ range (m + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
      2 * ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
    have h1 : range (m + 1) = range (k + 1) ∪ Icc (k + 1) m := by
      ext j; simp only [mem_range, mem_union, mem_Icc, m]; omega
    have hdisj : Disjoint (range (k + 1)) (Icc (k + 1) m) := by
      rw [disjoint_left]; intro j h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
    rw [h1, sum_union hdisj]
    have hL : ∑ j ∈ range (k + 1), |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
        ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
      refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hle : 2 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * j ≤ m by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    have hR : ∑ j ∈ Icc (k + 1) m, |2 * (j : ℝ) - (m : ℝ)| * (m.choose j : ℝ) =
        ∑ j ∈ range (k + 1), ((m : ℝ) - 2 * (j : ℝ)) * (m.choose j : ℝ) := by
      refine sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro r hr
        rw [mem_range] at hr
        exact ⟨m - r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [mem_Icc] at hj
        have hge : (m : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (show m ≤ 2 * j by omega)
        rw [abs_of_nonneg (sub_nonneg.mpr hge), Nat.choose_symm hj.2, Nat.cast_sub hj.2]
        ring
    rw [hL, hR]; ring
  have htel := sum_binomial_telescope m k (by omega)
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_sum, hsum, hsplit, htel]
  have hm1 : m - 1 = 2 * k := by omega
  rw [hm1]
  dsimp only [m]
  push_cast
  rw [pow_succ]
  field_simp

/-- Exact identity relating the central binomial probability to Wallis' product `Real.Wallis.W k`:
`((2k).choose k / 2^(2k)) ^ 2 = 1 / ((2k + 1) * W k)`. -/
theorem centralBinom_div_pow_sq_eq_wallis (k : ℕ) :
    (((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k)) ^ 2 =
      1 / ((2 * (k : ℝ) + 1) * Real.Wallis.W k) := by
  rw [Real.Wallis.W_eq_factorial_ratio]
  have hch : ((2 * k).choose k : ℝ) * ((k.factorial : ℝ) ^ 2) = ((2 * k).factorial : ℝ) := by
    have hnat : (2 * k).choose k * (k.factorial * k.factorial) = (2 * k).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rwa [show 2 * k - k = k by omega, mul_assoc] at h1
    have hcast : (((2 * k).choose k * (k.factorial * k.factorial) : ℕ) : ℝ) =
        ((2 * k).factorial : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith [show (k.factorial : ℝ) * (k.factorial : ℝ) = (k.factorial : ℝ) ^ 2 by ring]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k_ne : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have h2_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have h2k1_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hch_eq : ((2 * k).choose k : ℝ) = ((2 * k).factorial : ℝ) / (k.factorial : ℝ) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hk_ne)]; exact hch
  rw [hch_eq]
  have h4k : (2 : ℝ) ^ (4 * k) = ((2 : ℝ) ^ (2 * k)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [h4k]
  field_simp [hk_ne, h2k_ne, h2_ne, h2k1_ne]

/-- Non-asymptotic Wallis lower bound on the central binomial probability:
$\sqrt{2 / (\pi (2k + 1))} \le \binom{2k}{k} / 2^{2k}$. -/
theorem sqrt_two_div_pi_le_centralBinom_div_pow (k : ℕ) :
    Real.sqrt (2 / (Real.pi * (2 * (k : ℝ) + 1))) ≤ ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [centralBinom_div_pow_sq_eq_wallis]
  have hWpos : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
  have hWle : Real.Wallis.W k ≤ Real.pi / 2 := Real.Wallis.W_le k
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2k1 : 0 < 2 * (k : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ (mul_pos hpi h2k1) (mul_pos h2k1 hWpos)]
  nlinarith

/-- Non-asymptotic Wallis upper bound on the Rademacher $L_1$ moment for all `m : ℕ`:
$\mathbb{E}[|\sum_{i=1}^m \varepsilon_i|] \le \sqrt{2 / \pi} \cdot \sqrt{m + 1}$. -/
theorem expect_abs_rademacherSum_le (m : ℕ) :
    (∑ x : Fin m → Bool,
      ((PMF.uniformOfFintype (Fin m → Bool) x).toReal) * |rademacherSum m x|) ≤
      Real.sqrt (2 / Real.pi) * Real.sqrt ((m : ℝ) + 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, expect_abs_rademacherSum_even]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_div_assoc,
      mul_pow, centralBinom_div_pow_sq_eq_wallis]
    have hWpos : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
    have hleW : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (Real.pi / 2) ≤ Real.Wallis.W k :=
      Real.Wallis.le_W k
    have hden_pos : 0 < (2 * (k : ℝ) + 1) * Real.Wallis.W k := by positivity
    rw [mul_one_div, div_le_iff₀ hden_pos]
    have h1 : (2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) * (Real.pi / 2) ≤
        (2 * (k : ℝ) + 1) * Real.Wallis.W k := by
      calc (2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) * (Real.pi / 2)
          = (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (Real.pi / 2)) := by
            ring
        _ ≤ (2 * (k : ℝ) + 1) * Real.Wallis.W k := mul_le_mul_of_nonneg_left hleW (by positivity)
    have h2 : (2 / Real.pi) * ((2 * (k : ℝ) + 1) * Real.Wallis.W k) ≥
        (2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / Real.pi)
      have hsimp : 2 / Real.pi * ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) * (Real.pi / 2)) =
          (2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2) := by
        field_simp [hpi.ne']
      linarith
    have h3 : (2 * (k : ℝ)) ^ 2 ≤
        ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2)) * (2 * (k : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ) + 2)]
      nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    push_cast
    calc (2 * (k : ℝ)) ^ 2
        ≤ ((2 * (k : ℝ) + 1) ^ 2 / (2 * (k : ℝ) + 2)) * (2 * (k : ℝ) + 1) := h3
      _ ≤ (2 / Real.pi * ((2 * (k : ℝ) + 1) * Real.Wallis.W k)) * (2 * (k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 / Real.pi * (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) * Real.Wallis.W k) := by ring
  · rw [expect_abs_rademacherSum_odd]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_div_assoc,
      mul_pow, centralBinom_div_pow_sq_eq_wallis]
    have hWpos : 0 < Real.Wallis.W k := Real.Wallis.W_pos k
    have hleW : (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (Real.pi / 2) ≤ Real.Wallis.W k :=
      Real.Wallis.le_W k
    have hden_pos : 0 < (2 * (k : ℝ) + 1) * Real.Wallis.W k := by positivity
    rw [mul_one_div, div_le_iff₀ hden_pos]
    have hsimp : (2 / Real.pi) * (2 * (k : ℝ) + 2) *
          ((2 * (k : ℝ) + 1) * ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) * (Real.pi / 2))) =
        (2 * (k : ℝ) + 1) ^ 2 := by
      field_simp [hpi.ne', (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 2).ne']
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hleW (by positivity : 0 ≤ 2 * (k : ℝ) + 1))
      (by positivity : 0 ≤ 2 / Real.pi * (2 * (k : ℝ) + 2))
    push_cast
    linarith

/-- Sharp $\sqrt{2/\pi} \sqrt{1 + 1/m}$ bound on the $L_2$ norm of the degree-$1$ Fourier
projection of any bounded function $p : \{\pm 1\}^\iota \to [-1, 1]$ with equal degree-$1$
Fourier coefficients across all $m = |\iota| > 0$ coordinates. -/
theorem l2_symmetric_linear_proj_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {p : (ι → Bool) → ℝ} (hp : ∀ x, |p x| ≤ 1)
    (hsym : ∀ i j : ι,
      (∑ x : ι → Bool,
          ((PMF.uniformOfFintype (ι → Bool) x).toReal) * (p x * rademacherSign (x i))) =
        ∑ x : ι → Bool,
          ((PMF.uniformOfFintype (ι → Bool) x).toReal) * (p x * rademacherSign (x j))) :
    Real.sqrt (∑ x : ι → Bool,
        ((PMF.uniformOfFintype (ι → Bool) x).toReal) *
          (∑ i : ι,
            (∑ y : ι → Bool,
                ((PMF.uniformOfFintype (ι → Bool) y).toReal) *
                  (p y * rademacherSign (y i))) *
              rademacherSign (x i)) ^ 2) ≤
      Real.sqrt (2 / Real.pi) * Real.sqrt (1 + 1 / (Fintype.card ι : ℝ)) := by
  classical
  set m := Fintype.card ι
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let i₀ : ι := e.symm ⟨0, hι⟩
  set c : ℝ := ∑ x : ι → Bool,
    ((PMF.uniformOfFintype (ι → Bool) x).toReal) * (p x * rademacherSign (x i₀))
  have hc_eq (i : ι) :
      (∑ x : ι → Bool,
          ((PMF.uniformOfFintype (ι → Bool) x).toReal) * (p x * rademacherSign (x i))) = c :=
    hsym i i₀
  have hsign_sq (b : Bool) : rademacherSign b * rademacherSign b = 1 := by
    cases b <;> norm_num [rademacherSign]
  have horth : ∀ i j : ι,
      (∑ x : ι → Bool,
          ((PMF.uniformOfFintype (ι → Bool) x).toReal) *
            (rademacherSign (x i) * rademacherSign (x j))) =
        if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [hsign_sq, mul_one, ↓reduceIte]
      exact Cslib.Probability.PMF.sum_toReal (PMF.uniformOfFintype (ι → Bool))
    · simp only [hij, ↓reduceIte]
      let flip (x : ι → Bool) : ι → Bool := Function.update x i (!x i)
      have hinv : Function.Involutive flip := fun x ↦ by
        funext k
        by_cases hk : k = i
        · subst hk; simp [flip]
        · simp [flip, hk]
      have hsum : ∑ x : ι → Bool, rademacherSign (x i) * rademacherSign (x j) =
          ∑ x : ι → Bool, -(rademacherSign (x i) * rademacherSign (x j)) := by
        refine sum_bij (fun x _ ↦ flip x) (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ hinv.injective h)
          (fun y _ ↦ ⟨flip y, mem_univ _, hinv y⟩) fun x _ ↦ ?_
        have h1 : rademacherSign (flip x i) = -rademacherSign (x i) := by
          simp only [flip, Function.update_self]; cases x i <;> simp [rademacherSign]
        have h2 : flip x j = x j := Function.update_of_ne (Ne.symm hij) _ x
        rw [h1, h2]; ring
      rw [sum_neg_distrib] at hsum
      have h0 : ∑ x : ι → Bool, rademacherSign (x i) * rademacherSign (x j) = 0 := by linarith
      simp [PMF.uniformOfFintype_apply, ← mul_sum, h0]
  have hsq : (∑ x : ι → Bool,
        ((PMF.uniformOfFintype (ι → Bool) x).toReal) *
          (∑ i : ι,
            (∑ y : ι → Bool,
                ((PMF.uniformOfFintype (ι → Bool) y).toReal) *
                  (p y * rademacherSign (y i))) *
              rademacherSign (x i)) ^ 2) =
      (m : ℝ) * c ^ 2 := by
    simp_rw [hc_eq, ← mul_sum, mul_pow, ← mul_assoc, mul_comm _ (c ^ 2), mul_assoc, ← mul_sum]
    have hinner : (∑ x : ι → Bool,
          ((PMF.uniformOfFintype (ι → Bool) x).toReal) *
            (∑ i : ι, rademacherSign (x i)) ^ 2) = (m : ℝ) := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      trans ∑ i : ι, ∑ j : ι, ∑ x : ι → Bool,
          ((PMF.uniformOfFintype (ι → Bool) x).toReal) *
            (rademacherSign (x i) * rademacherSign (x j))
      · refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_comm]
      · simp_rw [horth]
        simp [m]
    rw [hinner, mul_comm]
  have hnorm : Real.sqrt (∑ x : ι → Bool,
        ((PMF.uniformOfFintype (ι → Bool) x).toReal) *
          (∑ i : ι,
            (∑ y : ι → Bool,
                ((PMF.uniformOfFintype (ι → Bool) y).toReal) *
                  (p y * rademacherSign (y i))) *
              rademacherSign (x i)) ^ 2) =
      Real.sqrt (m : ℝ) * |c| := by
    rw [hsq, Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq_eq_abs]
  have hc_le : |c| ≤ (1 / (m : ℝ)) *
      (∑ x : Fin m → Bool,
        ((PMF.uniformOfFintype (Fin m → Bool) x).toReal) * |rademacherSum m x|) := by
    have hsum_c : (m : ℝ) * c =
        ∑ x : ι → Bool,
          ((PMF.uniformOfFintype (ι → Bool) x).toReal) *
            (p x * ∑ i : ι, rademacherSign (x i)) := by
      have h1 : (m : ℝ) * c = ∑ i : ι,
          ∑ x : ι → Bool,
            ((PMF.uniformOfFintype (ι → Bool) x).toReal) * (p x * rademacherSign (x i)) := by
        simp_rw [hc_eq, sum_const, card_univ, nsmul_eq_mul]; rfl
      rw [h1, sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      simp_rw [mul_sum]
    have htransfer : (∑ x : ι → Bool,
          ((PMF.uniformOfFintype (ι → Bool) x).toReal) * |∑ i : ι, rademacherSign (x i)|) =
        ∑ x : Fin m → Bool,
          ((PMF.uniformOfFintype (Fin m → Bool) x).toReal) * |rademacherSum m x| := by
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← mul_sum, ← mul_sum]
      congr 1
      refine sum_bij (fun x _ j ↦ x (e.symm j)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      · intro x y _ _ h
        funext i
        have := congrFun h (e i)
        simpa using this
      · intro y _
        exact ⟨fun i ↦ y (e i), mem_univ _, by funext j; simp⟩
      · intro x _
        congr 1
        rw [rademacherSum]
        exact sum_bij (fun i _ ↦ e i) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ e.injective h)
          (fun j _ ↦ ⟨e.symm j, mem_univ _, by simp⟩) (fun i _ ↦ by simp)
    have habs_le : |(m : ℝ) * c| ≤
        ∑ x : Fin m → Bool,
          ((PMF.uniformOfFintype (Fin m → Bool) x).toReal) * |rademacherSum m x| := by
      rw [hsum_c, ← htransfer]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (hp x)) ENNReal.toReal_nonneg
    rw [abs_mul, abs_of_pos hm_pos] at habs_le
    rw [one_div_mul_eq_div, le_div_iff₀' hm_pos]
    exact habs_le
  rw [hnorm]
  calc Real.sqrt (m : ℝ) * |c|
      ≤ Real.sqrt (m : ℝ) * ((1 / (m : ℝ)) *
          (Real.sqrt (2 / Real.pi) * Real.sqrt ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left
          (hc_le.trans (mul_le_mul_of_nonneg_left (expect_abs_rademacherSum_le m) (by positivity)))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (2 / Real.pi) * Real.sqrt (1 + 1 / (m : ℝ)) := by
        have hsq_eq : Real.sqrt (m : ℝ) * (1 / (m : ℝ)) * Real.sqrt ((m : ℝ) + 1) =
            Real.sqrt (1 + 1 / (m : ℝ)) := by
          symm
          refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
          rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt (by positivity)]
          field_simp [hm_pos.ne']
        calc Real.sqrt (m : ℝ) * ((1 / (m : ℝ)) *
              (Real.sqrt (2 / Real.pi) * Real.sqrt ((m : ℝ) + 1)))
            = Real.sqrt (2 / Real.pi) *
                (Real.sqrt (m : ℝ) * (1 / (m : ℝ)) * Real.sqrt ((m : ℝ) + 1)) := by ring
          _ = Real.sqrt (2 / Real.pi) * Real.sqrt (1 + 1 / (m : ℝ)) := by rw [hsq_eq]

end CslibFrontier.Foundations.BooleanAnalysis
