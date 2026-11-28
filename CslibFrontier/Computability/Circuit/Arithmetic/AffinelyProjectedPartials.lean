module

public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Projections of Partials Complexity Measure

This module formalizes the Affine Projections of Partials (`APP_{k, n₀}`) complexity measure for
multivariate polynomials over a field, reusing `MvPolynomial.iteratedPDeriv` and
`MvPolynomial.partialDerivatives`, together with monomial-count inequalities, degree-residue
machinery, and the structural subspace containment and `APP` upper bound for products of
non-constant homogeneous polynomials.

## Main definitions

* `monomialCountExact`, `monomialCountLe`: exact and bounded-degree monomial counts `M(n, k)` and
  `M_≤(n, k)`.
* `distToInt`, `residue`: distance to the nearest integer and the degree-residue functional.
* `IsAffineMap`, `appSubspace`, `appMeasure`: affine projections of partial derivatives and the
  `APP_{k, n₀}(P)` complexity measure.
* `multisetPDeriv`, `setPDeriv`: order-independent multiset and finset iterated partial
  derivatives.
* `shiftDerivSpace`: shifted partial-derivative subspaces `⟨x^{ℓ₀} · ∂^{k₀}(∏_{i ∈ S} Q_i)⟩`.

## Main results

* `monomialCount_bounds`: binomial and ratio inequalities for `monomialCountExact` and
  `monomialCountLe`.
* `partialDerivatives_prod_homogeneous_le`: structural subspace containment for `k`-th partial
  derivatives of products of non-constant homogeneous polynomials.
* `appMeasure_prod_homogeneous_le`: upper bound on `APP_{k, n₀}(∏ Q_i)` in terms of `residue`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Finset

/-! ## 1. Monomial Counts `M(n, k)` and `M_≤(n, k)` -/

/-- Number `M(n, k) = (n + k - 1).choose k` of distinct degree-`k` monomials in `n` variables. -/
@[expose] def monomialCountExact (n k : ℕ) : ℕ :=
  (n + k - 1).choose k

/-- Number `M_≤(n, k) = (n + k).choose k` of distinct degree-`≤ k` monomials in `n` variables. -/
@[expose] def monomialCountLe (n k : ℕ) : ℕ :=
  (n + k).choose k

theorem monomialCountLe_eq_choose (n k : ℕ) : monomialCountLe n k = (n + k).choose k := rfl

theorem monomialCountExact_zero (n : ℕ) : monomialCountExact n 0 = 1 := by
  simp [monomialCountExact]

theorem monomialCountLe_zero (n : ℕ) : monomialCountLe n 0 = 1 := by
  simp [monomialCountLe]

theorem monomialCountExact_le_le (n k : ℕ) : monomialCountExact n k ≤ monomialCountLe n k :=
  Nat.choose_le_choose k (Nat.sub_le (n + k) 1)

theorem monomialCountExact_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 0 < monomialCountExact n k := by
  exact Nat.choose_pos (by omega)

theorem monomialCountExact_succ_mul {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    monomialCountExact n (k + 1) * (k + 1) = (n + k) * monomialCountExact n k := by
  unfold monomialCountExact
  have h1 : n + (k + 1) - 1 = (n + k - 1) + 1 := by omega
  have h2 : (n + k - 1) + 1 = n + k := by omega
  rw [h1, ← Nat.add_one_mul_choose_eq, h2]

theorem monomialCountExact_mul_factorial {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    monomialCountExact n k * k.factorial = ∏ j ∈ Finset.range k, (n + j) := by
  induction k with
  | zero => simp [monomialCountExact]
  | succ k ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    have hstep := monomialCountExact_succ_mul hn k
    calc monomialCountExact n (k + 1) * ((k + 1) * k.factorial)
        = (monomialCountExact n (k + 1) * (k + 1)) * k.factorial := by ring
      _ = ((n + k) * monomialCountExact n k) * k.factorial := by rw [hstep]
      _ = (monomialCountExact n k * k.factorial) * (n + k) := by ring
      _ = (∏ j ∈ Finset.range k, (n + j)) * (n + k) := by rw [ih]

private lemma factorial_mul_three_pow_ge (k : ℕ) :
    (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hrat : ((k + 2 : ℝ) / (k + 1 : ℝ)) ^ (k + 1) ≤ (3 : ℝ) := by
        have h1 : (k + 2 : ℝ) / (k + 1 : ℝ) = 1 + 1 / (k + 1 : ℝ) := by
          field_simp; ring
        rw [h1]
        have hexp : (1 + 1 / (k + 1 : ℝ)) ^ (k + 1) ≤ Real.exp 1 := by
          calc (1 + 1 / (k + 1 : ℝ)) ^ (k + 1)
              ≤ (Real.exp (1 / (k + 1 : ℝ))) ^ (k + 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (k +
                  1 : ℝ))])
                  (k + 1)
            _ = Real.exp (((k + 1 : ℕ) : ℝ) * (1 / (k + 1 : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp 1 := by congr 1; push_cast; field_simp
        linarith [Real.exp_one_lt_d9]
      have hpow : ((k + 2 : ℕ) : ℝ) ^ (k + 2) =
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℝ) / (k + 1 : ℝ)) ^ (k + 1) *
            ((k + 1 : ℕ) : ℝ) ^ (k + 1)) := by
        rw [pow_succ', div_pow]
        push_cast
        have hne : ((k : ℝ) + 1) ^ (k + 1) ≠ 0 := by positivity
        field_simp
      have hmul : (((k + 2 : ℝ) / (k + 1 : ℝ)) ^ (k + 1)) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≤
          3 * ((3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)) :=
        mul_le_mul hrat ih (by positivity) (by norm_num)
      have hstep := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) by positivity)
      calc ((k + 2 : ℕ) : ℝ) ^ (k + 2)
          = ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℝ) / (k + 1 : ℝ)) ^ (k + 1) *
              ((k + 1 : ℕ) : ℝ) ^ (k + 1)) := hpow
        _ ≤ ((k + 2 : ℕ) : ℝ) * (3 * ((3 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ))) := hstep
        _ = (3 : ℝ) ^ (k + 2) * ((k + 2).factorial : ℝ) := by
            have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
              exact_mod_cast Nat.factorial_succ (k + 1)
            rw [hfac, pow_succ]
            ring

/-- Binomial and ratio inequalities for exact and bounded-degree monomial counts:
for positive integers `n ≥ k ≥ ℓ` and any `m : ℕ`:
(i) `(n / k)^k ≤ M(n, k) ≤ M_≤(n, k) ≤ (6n / k)^k`;
(ii) `(n / 2k)^ℓ ≤ M(n, k + ℓ) / M(n, k) ≤ (2n / k)^ℓ`;
(iii) `(ℓ / k)^m ≤ M(ℓ, m) / M(k, m)`. -/
theorem monomialCount_bounds {n k ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k ≤ n) :
    (((n : ℝ) / (k : ℝ)) ^ k ≤ (monomialCountExact n k : ℝ) ∧
      (monomialCountExact n k : ℝ) ≤ (monomialCountLe n k : ℝ) ∧
      (monomialCountLe n k : ℝ) ≤ (6 * (n : ℝ) / (k : ℝ)) ^ k) ∧
    (((n : ℝ) / (2 * (k : ℝ))) ^ ℓ ≤
        (monomialCountExact n (k + ℓ) : ℝ) / (monomialCountExact n k : ℝ) ∧
      (monomialCountExact n (k + ℓ) : ℝ) / (monomialCountExact n k : ℝ) ≤
        (2 * (n : ℝ) / (k : ℝ)) ^ ℓ) ∧
    (((ℓ : ℝ) / (k : ℝ)) ^ m ≤
      (monomialCountExact ℓ m : ℝ) / (monomialCountExact k m : ℝ)) := by
  have hk1 : 1 ≤ k := hℓ.trans hℓk
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- (i) lower bound: `(n / k)^k ≤ M(n, k)`
    have hfac_nat : k.factorial = ∏ j ∈ Finset.range k, (j + 1) := by
      clear hℓ hℓk hkn hk1 hn1 hk_pos hn_pos
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.prod_range_succ, Nat.factorial_succ, ih, mul_comm]
    have hnum_nat := monomialCountExact_mul_factorial hn1 k
    have hprod_nat : n ^ k * k.factorial ≤ (∏ j ∈ Finset.range k, (n + j)) * k ^ k := by
      have h1 : n ^ k = ∏ _j ∈ Finset.range k, n := by simp
      have h2 : k ^ k = ∏ _j ∈ Finset.range k, k := by simp
      rw [hfac_nat, h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun j hj => ?_
      have hjlt : j < k := Finset.mem_range.mp hj
      nlinarith
    have hprod_le : (n : ℝ) ^ k * (k.factorial : ℝ) ≤
        ((monomialCountExact n k : ℝ) * (k : ℝ) ^ k) * (k.factorial : ℝ) := by
      have hnat' : n ^ k * k.factorial ≤ (monomialCountExact n k * k ^ k) * k.factorial := by
        calc n ^ k * k.factorial
            ≤ (∏ j ∈ Finset.range k, (n + j)) * k ^ k := hprod_nat
          _ = (monomialCountExact n k * k.factorial) * k ^ k := by rw [← hnum_nat]
          _ = (monomialCountExact n k * k ^ k) * k.factorial := by ring
      exact_mod_cast hnat'
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right hprod_le hfac_pos
  · -- (i) middle: `M(n, k) ≤ M_≤(n, k)`
    exact_mod_cast monomialCountExact_le_le n k
  · -- (i) upper bound: `M_≤(n, k) ≤ (6n / k)^k`
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hdesc : (monomialCountLe n k : ℝ) * (k.factorial : ℝ) ≤ (2 * (n : ℝ)) ^ k := by
      have hnat : monomialCountLe n k * k.factorial ≤ (2 * n) ^ k := by
        unfold monomialCountLe
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact (Nat.descFactorial_le_pow (n + k) k).trans (Nat.pow_le_pow_left (by omega) k)
      exact_mod_cast hnat
    have hfac := factorial_mul_three_pow_ge k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have h1 : ((monomialCountLe n k : ℝ) * (k : ℝ) ^ k) * (k.factorial : ℝ) ≤
        ((6 * (n : ℝ)) ^ k) * (k.factorial : ℝ) := by
      calc ((monomialCountLe n k : ℝ) * (k : ℝ) ^ k) * (k.factorial : ℝ)
          = ((monomialCountLe n k : ℝ) * (k.factorial : ℝ)) * (k : ℝ) ^ k := by ring
        _ ≤ (2 * (n : ℝ)) ^ k * ((3 : ℝ) ^ k * (k.factorial : ℝ)) :=
            mul_le_mul hdesc hfac (by positivity) (by positivity)
        _ = ((2 * (n : ℝ)) * 3) ^ k * (k.factorial : ℝ) := by rw [← mul_assoc, ← mul_pow]
        _ = (6 * (n : ℝ)) ^ k * (k.factorial : ℝ) := by congr 2; ring
    exact le_of_mul_le_mul_right h1 hfac_pos
  · -- (ii) lower bound: `(n / 2k)^ℓ ≤ M(n, k + ℓ) / M(n, k)`
    clear hℓ
    induction ℓ with
    | zero =>
      have hpos : (0 : ℝ) < (monomialCountExact n k : ℝ) := by
        exact_mod_cast monomialCountExact_pos hn1 k
      simp [div_self (ne_of_gt hpos)]
    | succ r ih =>
      have hrk : r ≤ k := Nat.le_of_succ_le hℓk
      have hstep : (monomialCountExact n (k + (r + 1)) : ℝ) / (monomialCountExact n k : ℝ) =
          (((n + (k + r) : ℕ) : ℝ) / ((k + r + 1 : ℕ) : ℝ)) *
            ((monomialCountExact n (k + r) : ℝ) / (monomialCountExact n k : ℝ)) := by
        have hmul : (monomialCountExact n (k + r + 1) : ℝ) * ((k + r + 1 : ℕ) : ℝ) =
            ((n + (k + r) : ℕ) : ℝ) * (monomialCountExact n (k + r) : ℝ) := by
          exact_mod_cast monomialCountExact_succ_mul hn1 (k + r)
        have hne : ((k + r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmk : (monomialCountExact n k : ℝ) ≠ 0 :=
          ne_of_gt (by exact_mod_cast monomialCountExact_pos hn1 k)
        rw [show k + (r + 1) = k + r + 1 by omega]
        field_simp
        linarith
      rw [pow_succ', hstep]
      have hfac : (n : ℝ) / (2 * (k : ℝ)) ≤ ((n + (k + r) : ℕ) : ℝ) / ((k + r + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hℓk
        push_cast
        nlinarith
      exact mul_le_mul hfac (ih hrk) (by positivity) (by positivity)
  · -- (ii) upper bound: `M(n, k + ℓ) / M(n, k) ≤ (2n / k)^ℓ`
    clear hℓ
    induction ℓ with
    | zero =>
      have hpos : (0 : ℝ) < (monomialCountExact n k : ℝ) := by
        exact_mod_cast monomialCountExact_pos hn1 k
      simp [div_self (ne_of_gt hpos)]
    | succ r ih =>
      have hrk : r ≤ k := Nat.le_of_succ_le hℓk
      have hstep : (monomialCountExact n (k + (r + 1)) : ℝ) / (monomialCountExact n k : ℝ) =
          (((n + (k + r) : ℕ) : ℝ) / ((k + r + 1 : ℕ) : ℝ)) *
            ((monomialCountExact n (k + r) : ℝ) / (monomialCountExact n k : ℝ)) := by
        have hmul : (monomialCountExact n (k + r + 1) : ℝ) * ((k + r + 1 : ℕ) : ℝ) =
            ((n + (k + r) : ℕ) : ℝ) * (monomialCountExact n (k + r) : ℝ) := by
          exact_mod_cast monomialCountExact_succ_mul hn1 (k + r)
        have hne : ((k + r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmk : (monomialCountExact n k : ℝ) ≠ 0 :=
          ne_of_gt (by exact_mod_cast monomialCountExact_pos hn1 k)
        rw [show k + (r + 1) = k + r + 1 by omega]
        field_simp
        linarith
      rw [pow_succ', hstep]
      have hfac : ((n + (k + r) : ℕ) : ℝ) / ((k + r + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hk_pos]
        have hknr : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        push_cast
        nlinarith
      exact mul_le_mul hfac (ih hrk) (by positivity) (by positivity)
  · -- (iii) ratio: `(ℓ / k)^m ≤ M(ℓ, m) / M(k, m)`
    clear hkn hn1 hn_pos
    induction m with
    | zero => simp [monomialCountExact]
    | succ r ih =>
      have hstep : (monomialCountExact ℓ (r + 1) : ℝ) / (monomialCountExact k (r + 1) : ℝ) =
          (((ℓ + r : ℕ) : ℝ) / ((k + r : ℕ) : ℝ)) *
            ((monomialCountExact ℓ r : ℝ) / (monomialCountExact k r : ℝ)) := by
        have h1 : (monomialCountExact ℓ (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
            ((ℓ + r : ℕ) : ℝ) * (monomialCountExact ℓ r : ℝ) := by
          exact_mod_cast monomialCountExact_succ_mul hℓ r
        have h2 : (monomialCountExact k (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
            ((k + r : ℕ) : ℝ) * (monomialCountExact k r : ℝ) := by
          exact_mod_cast monomialCountExact_succ_mul hk1 r
        have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hkr : ((k + r : ℕ) : ℝ) ≠ 0 := by positivity
        have hmk : (monomialCountExact k r : ℝ) ≠ 0 :=
          ne_of_gt (by exact_mod_cast monomialCountExact_pos hk1 r)
        have hmk1 : (monomialCountExact k (r + 1) : ℝ) ≠ 0 :=
          ne_of_gt (by exact_mod_cast monomialCountExact_pos hk1 (r + 1))
        field_simp
        nlinarith
      rw [pow_succ', hstep]
      have hfac : (ℓ : ℝ) / (k : ℝ) ≤ ((ℓ + r : ℕ) : ℝ) / ((k + r : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hk_pos (by positivity)]
        have hℓkr : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓk
        push_cast
        nlinarith
      exact mul_le_mul hfac ih (by positivity) (by positivity)

/-! ## 2. Distance to Integers and Degree Residue -/

/-- Distance from a real number `x` to the nearest integer. -/
@[expose] noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := by
  unfold distToInt
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  unfold distToInt
  rcases le_or_gt (Int.fract x) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem distToInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distToInt x ≤ |(z : ℝ) - x| := by
  unfold distToInt
  have hfl : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  rcases le_or_gt z ⌊x⌋ with hle | hgt
  · have h1 : (z : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hle
    have h2 : Int.fract x ≤ x - (z : ℝ) := by linarith
    exact (min_le_left _ _).trans (h2.trans (by rw [abs_sub_comm]; exact le_abs_self _))
  · have h1 : (⌊x⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have h2 : 1 - Int.fract x ≤ (z : ℝ) - x := by linarith
    exact (min_le_right _ _).trans (h2.trans (le_abs_self _))

theorem exists_int_abs_sub_eq_distToInt (x : ℝ) : ∃ z : ℤ, |(z : ℝ) - x| = distToInt x := by
  unfold distToInt
  have hfl : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases le_or_gt (Int.fract x) (1 / 2) with h | h
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left (by linarith), show (⌊x⌋ : ℝ) - x = -Int.fract x by linarith,
      abs_neg, abs_of_nonneg hf0]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right (by linarith), Int.cast_add, Int.cast_one,
      show (⌊x⌋ : ℝ) + 1 - x = 1 - Int.fract x by linarith, abs_of_nonneg (by linarith)]

theorem distToInt_zero : distToInt 0 = 0 := by
  simp [distToInt]

theorem distToInt_tri (x y : ℝ) : distToInt x ≤ distToInt y + |x - y| := by
  obtain ⟨z, hz⟩ := exists_int_abs_sub_eq_distToInt y
  calc distToInt x ≤ |(z : ℝ) - x| := distToInt_le_abs_sub_int x z
    _ = |((z : ℝ) - y) - (x - y)| := by ring_nf
    _ ≤ |(z : ℝ) - y| + |x - y| := abs_sub _ _
    _ = distToInt y + |x - y| := by rw [hz]

theorem distToInt_of_mem_Ico {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    distToInt x = min x (1 - x) := by
  unfold distToInt
  rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]

/-- Degree residue functional:
`residue_k(d_1, ..., d_t) = (1/2) * min_{k_1..k_t ∈ ℤ} ∑_j |k_j - (k / d) * d_j|`,
equivalently `(1/2) * ∑_j distToInt ((k / d) * d_j)`. -/
@[expose] noncomputable def residue (k : ℕ) {t : ℕ} (d : Fin t → ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin t, distToInt ((k : ℝ) / ((∑ i, d i : ℕ) : ℝ) * (d j : ℝ))

theorem residue_eq_half_sum_distToInt (k : ℕ) {t : ℕ} (d : Fin t → ℕ) :
    residue k d =
      (1 / 2 : ℝ) * ∑ j : Fin t, distToInt ((k : ℝ) / ((∑ i, d i : ℕ) : ℝ) * (d j : ℝ)) :=
  rfl

theorem residue_nonneg (k : ℕ) {t : ℕ} (d : Fin t → ℕ) : 0 ≤ residue k d := by
  unfold residue
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => distToInt_nonneg _)

theorem residue_le_half_sum_abs (k : ℕ) {t : ℕ} (d : Fin t → ℕ) (κ : Fin t → ℤ) :
    residue k d ≤
      (1 / 2 : ℝ) * ∑ j : Fin t, |(κ j : ℝ) - (k : ℝ) / ((∑ i, d i : ℕ) : ℝ) * (d j : ℝ)| := by
  unfold residue
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
  exact distToInt_le_abs_sub_int _ (κ j)

theorem exists_int_residue_eq (k : ℕ) {t : ℕ} (d : Fin t → ℕ) :
    ∃ κ : Fin t → ℤ,
      residue k d =
        (1 / 2 : ℝ) * ∑ j : Fin t, |(κ j : ℝ) - (k : ℝ) / ((∑ i, d i : ℕ) : ℝ) * (d j : ℝ)| := by
  have hex : ∀ j : Fin t,
      ∃ z : ℤ, |(z : ℝ) - (k : ℝ) / ((∑ i, d i : ℕ) : ℝ) * (d j : ℝ)| =
        distToInt ((k : ℝ) / ((∑ i, d i : ℕ) : ℝ) * (d j : ℝ)) :=
    fun j => exists_int_abs_sub_eq_distToInt _
  choose κ hκ using hex
  exact ⟨κ, by unfold residue; congr 1; exact Finset.sum_congr rfl fun j _ => (hκ j).symm⟩

/-! ## 3. Affine Projections of Partials (`APP_{k, n₀}`) -/

/-- A tuple of `n` affine forms in `n₀` variables (each polynomial has `totalDegree ≤ 1`). -/
@[expose] def IsAffineMap {K : Type*} [CommSemiring K] {n n₀ : ℕ}
    (L : Fin n → MvPolynomial (Fin n₀) K) : Prop :=
  ∀ i, (L i).totalDegree ≤ 1

/-- The subspace `⟨π_L(∂^k P)⟩` of affine projections of `k`-th partial derivatives of `P`. -/
@[expose] noncomputable def appSubspace {K : Type*} [Field K] {n n₀ : ℕ} (k : ℕ)
    (L : Fin n → MvPolynomial (Fin n₀) K) (P : MvPolynomial (Fin n) K) :
    Submodule K (MvPolynomial (Fin n₀) K) :=
  Submodule.map (aeval L).toLinearMap (LinearMap.range (partialDerivatives k P))

/-- The Affine Projections of Partials measure `APP_{k, n₀}(P)`:
the maximum dimension of `⟨π_L(∂^k P)⟩` over all tuples `L` of `n` affine forms in `n₀` variables.
-/
@[expose] noncomputable def appMeasure {K : Type*} [Field K] {n : ℕ} (k n₀ : ℕ)
    (P : MvPolynomial (Fin n) K) : ℕ :=
  sSup { m : ℕ | ∃ L : Fin n → MvPolynomial (Fin n₀) K,
    IsAffineMap L ∧ m = Module.finrank K (appSubspace k L P) }

theorem finrank_appSubspace_le_card {K : Type*} [Field K] {n n₀ : ℕ} (k : ℕ)
    (L : Fin n → MvPolynomial (Fin n₀) K) (P : MvPolynomial (Fin n) K) :
    Module.finrank K (appSubspace k L P) ≤ Fintype.card (Fin k → Fin n) := by
  let f : ((Fin k → Fin n) → K) →ₗ[K] MvPolynomial (Fin n₀) K :=
    (aeval L).toLinearMap.comp (partialDerivatives k P)
  have hrange : appSubspace k L P = LinearMap.range f := by
    ext p
    simp [appSubspace, f, Submodule.mem_map, LinearMap.mem_range]
  rw [hrange]
  exact (LinearMap.finrank_range_le f).trans_eq (Module.finrank_pi K)

theorem appMeasure_bddAbove {K : Type*} [Field K] {n : ℕ} (k n₀ : ℕ)
    (P : MvPolynomial (Fin n) K) :
    BddAbove { m : ℕ | ∃ L : Fin n → MvPolynomial (Fin n₀) K,
      IsAffineMap L ∧ m = Module.finrank K (appSubspace k L P) } := by
  refine ⟨Fintype.card (Fin k → Fin n), ?_⟩
  rintro m ⟨L, _, rfl⟩
  exact finrank_appSubspace_le_card k L P

theorem appMeasure_nonempty {K : Type*} [Field K] {n : ℕ} (k n₀ : ℕ)
    (P : MvPolynomial (Fin n) K) :
    ({ m : ℕ | ∃ L : Fin n → MvPolynomial (Fin n₀) K,
      IsAffineMap L ∧ m = Module.finrank K (appSubspace k L P) }).Nonempty :=
  ⟨Module.finrank K (appSubspace k (fun _ => 0) P), fun _ => 0, fun _ => by simp, rfl⟩

theorem le_appMeasure_of_affine {K : Type*} [Field K] {n n₀ : ℕ} {k : ℕ}
    {P : MvPolynomial (Fin n) K} {L : Fin n → MvPolynomial (Fin n₀) K}
    (hL : IsAffineMap L) :
    Module.finrank K (appSubspace k L P) ≤ appMeasure k n₀ P :=
  le_csSup (appMeasure_bddAbove k n₀ P) ⟨L, hL, rfl⟩

theorem appMeasure_le_of_forall {K : Type*} [Field K] {n n₀ : ℕ} {k B : ℕ}
    {P : MvPolynomial (Fin n) K}
    (hB : ∀ L : Fin n → MvPolynomial (Fin n₀) K, IsAffineMap L →
      Module.finrank K (appSubspace k L P) ≤ B) :
    appMeasure k n₀ P ≤ B :=
  csSup_le (appMeasure_nonempty k n₀ P) fun _ ⟨L, hL, hm⟩ => hm ▸ hB L hL

theorem appSubspace_finiteDimensional {K : Type*} [Field K] {n n₀ : ℕ} (k : ℕ)
    (L : Fin n → MvPolynomial (Fin n₀) K) (P : MvPolynomial (Fin n) K) :
    Module.Finite K (appSubspace k L P) := by
  let f : ((Fin k → Fin n) → K) →ₗ[K] MvPolynomial (Fin n₀) K :=
    (aeval L).toLinearMap.comp (partialDerivatives k P)
  have hrange : appSubspace k L P = LinearMap.range f := by
    ext p; simp [appSubspace, f, Submodule.mem_map, LinearMap.mem_range]
  rw [hrange]
  exact LinearMap.finiteDimensional_range f

private lemma finrank_sup_le_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s t : Submodule K V) [Module.Finite K s] [Module.Finite K t] :
    Module.finrank K ↥(s ⊔ t) ≤ Module.finrank K s + Module.finrank K t := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq s t
  omega

theorem appMeasure_add_le {K : Type*} [Field K] {n : ℕ} (k n₀ : ℕ)
    (P Q : MvPolynomial (Fin n) K) :
    appMeasure k n₀ (P + Q) ≤ appMeasure k n₀ P + appMeasure k n₀ Q := by
  refine appMeasure_le_of_forall fun L hL => ?_
  have := appSubspace_finiteDimensional k L P
  have := appSubspace_finiteDimensional k L Q
  have hsub : appSubspace k L (P + Q) ≤ appSubspace k L P ⊔ appSubspace k L Q := by
    rw [appSubspace, map_add]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    simp only [LinearMap.add_apply, map_add]
    exact Submodule.add_mem_sup
      (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v))
      (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v))
  have hle1 : Module.finrank K (appSubspace k L (P + Q)) ≤
      Module.finrank K ↥(appSubspace k L P ⊔ appSubspace k L Q) :=
    Submodule.finrank_mono hsub
  have hle2 : Module.finrank K ↥(appSubspace k L P ⊔ appSubspace k L Q) ≤
      Module.finrank K (appSubspace k L P) + Module.finrank K (appSubspace k L Q) :=
    finrank_sup_le_add _ _
  exact (hle1.trans hle2).trans
    (Nat.add_le_add (le_appMeasure_of_affine hL) (le_appMeasure_of_affine hL))

theorem appMeasure_sum_le {K : Type*} [Field K] {n : ℕ} {ι : Type*} (k n₀ : ℕ)
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) K) :
    appMeasure k n₀ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, appMeasure k n₀ (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine appMeasure_le_of_forall fun L _ => ?_
    have h0 : appSubspace k L (0 : MvPolynomial (Fin n) K) = ⊥ := by
      simp [appSubspace]
    rw [h0]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (appMeasure_add_le k n₀ (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-! ## 4. Order-Independent Multiset & Finset Iterated Partial Derivatives -/

private noncomputable def listPDeriv {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ] :
    List σ → Module.End R (MvPolynomial σ R)
  | [] => 1
  | i :: l => (pderiv i).toLinearMap.comp (listPDeriv l)

private lemma listPDeriv_perm {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    {l₁ l₂ : List σ} (h : l₁.Perm l₂) : listPDeriv (R := R) l₁ = listPDeriv l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [listPDeriv, ih]
  | swap x y l =>
    refine LinearMap.ext fun p => ?_
    simp only [listPDeriv, LinearMap.comp_apply, Derivation.coeFn_coe]
    exact pderiv_comm y x (listPDeriv l p)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Iterated partial derivative indexed by a `Multiset` of variables (well-defined because partial
derivatives commute). -/
noncomputable def multisetPDeriv {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ] :
    Multiset σ → Module.End R (MvPolynomial σ R) :=
  Quot.lift listPDeriv fun _ _ h => listPDeriv_perm h

theorem multisetPDeriv_zero {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ] :
    multisetPDeriv (R := R) (0 : Multiset σ) = 1 := by
  unfold multisetPDeriv; rfl

theorem multisetPDeriv_cons {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (i : σ) (m : Multiset σ) (p : MvPolynomial σ R) :
    multisetPDeriv (i ::ₘ m) p = pderiv i (multisetPDeriv m p) := by
  induction m using Quot.ind with
  | _ l => rfl

theorem multisetPDeriv_add {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (m₁ m₂ : Multiset σ) (p : MvPolynomial σ R) :
    multisetPDeriv (m₁ + m₂) p = multisetPDeriv m₁ (multisetPDeriv m₂ p) := by
  induction m₁ using Multiset.induction with
  | empty => simp [multisetPDeriv_zero]
  | cons a m₁ ih =>
    rw [Multiset.cons_add, multisetPDeriv_cons, multisetPDeriv_cons, ih]

theorem iteratedPDeriv_eq_multisetPDeriv {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    {k : ℕ} (μ : Fin k → σ) (p : MvPolynomial σ R) :
    iteratedPDeriv μ p = multisetPDeriv ((Finset.univ : Finset (Fin k)).val.map μ) p := by
  induction k with
  | zero =>
    rw [iteratedPDeriv_zero, one_apply_eq_self]
    simp [multisetPDeriv_zero]
  | succ k ih =>
    rw [iteratedPDeriv_succ_apply, ih (Fin.tail μ)]
    have hval : ((Finset.univ : Finset (Fin (k + 1))).val.map μ) =
        μ 0 ::ₘ ((Finset.univ : Finset (Fin k)).val.map (Fin.tail μ)) := by
      have h1 : (Finset.univ : Finset (Fin (k + 1))) =
          insert 0 ((Finset.univ : Finset (Fin k)).map ⟨Fin.succ, Fin.succ_injective k⟩) := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_iff]
        cases x using Fin.cases with
        | zero => exact Or.inl rfl
        | succ j => exact Or.inr ⟨j, trivial, rfl⟩
      rw [h1, Finset.insert_val_of_notMem]
      · simp only [Multiset.map_cons, Finset.map_val, Multiset.map_map]
        rfl
      · simp [Finset.mem_map]
    rw [hval, multisetPDeriv_cons]

theorem multisetPDeriv_eq_iteratedPDeriv {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    (m : Multiset σ) :
    ∃ μ : Fin m.card → σ, multisetPDeriv (R := R) m = iteratedPDeriv μ := by
  induction m using Quot.ind with
  | _ l =>
    refine ⟨fun j => l.get j, ?_⟩
    refine LinearMap.ext fun p => ?_
    rw [iteratedPDeriv_eq_multisetPDeriv]
    have hmap : ((Finset.univ : Finset (Fin l.length)).val.map (fun j => l.get j)) =
        (l : Multiset σ) := by
      have hlist : (List.finRange l.length).map (fun j => l.get j) = l := List.map_get_finRange l
      conv_rhs => rw [← hlist]
      rfl
    exact congrArg (fun m' => multisetPDeriv m' p) hmap.symm

/-- Iterated partial derivative along a subset `A ⊆ Fin k` of positions of `μ : Fin k → σ`. -/
noncomputable def setPDeriv {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ] {k : ℕ}
    (μ : Fin k → σ) (A : Finset (Fin k)) : Module.End R (MvPolynomial σ R) :=
  multisetPDeriv (A.val.map μ)

theorem setPDeriv_empty {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ] {k : ℕ}
    (μ : Fin k → σ) (p : MvPolynomial σ R) : setPDeriv μ ∅ p = p := by
  simp [setPDeriv, multisetPDeriv_zero]

theorem setPDeriv_insert {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ] {k : ℕ}
    (μ : Fin k → σ) {a : Fin k} {A : Finset (Fin k)} (ha : a ∉ A) (p : MvPolynomial σ R) :
    setPDeriv μ (insert a A) p = pderiv (μ a) (setPDeriv μ A p) := by
  unfold setPDeriv
  rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, multisetPDeriv_cons]

theorem setPDeriv_univ {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ] {k : ℕ}
    (μ : Fin k → σ) (p : MvPolynomial σ R) : setPDeriv μ Finset.univ p = iteratedPDeriv μ p :=
  (iteratedPDeriv_eq_multisetPDeriv μ p).symm

theorem setPDeriv_isHomogeneous {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ] {k : ℕ}
    (μ : Fin k → σ) (A : Finset (Fin k)) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (setPDeriv μ A p).IsHomogeneous (d - A.card) := by
  induction A using Finset.induction with
  | empty => simpa [setPDeriv_empty] using hp
  | insert a A ha ih =>
    rw [setPDeriv_insert μ ha, Finset.card_insert_of_notMem ha, Nat.sub_add_eq]
    exact ih.pderiv

private lemma pderiv_finset_prod {R : Type*} [CommSemiring R] {σ ι : Type*}
    [DecidableEq ι] (v : σ) (S : Finset ι) (f : ι → MvPolynomial σ R) :
    pderiv v (∏ i ∈ S, f i) = ∑ i ∈ S, pderiv v (f i) * ∏ j ∈ S.erase i, f j := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      mul_comm (∏ j ∈ S, f j), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

/-- Leibniz rule for `setPDeriv` on a finite product `∏ i ∈ S, Q i`: sums over all assignments
`f : Fin k → Fin t` with `f(A) ⊆ S` (represented via `f : {a // a ∈ A} → {i // i ∈ S}`). -/
theorem setPDeriv_prod {R : Type*} [CommSemiring R] {σ : Type*} [DecidableEq σ]
    {k t : ℕ} (μ : Fin k → σ) (A : Finset (Fin k)) (S : Finset (Fin t))
    (Q : Fin t → MvPolynomial σ R) :
    setPDeriv μ A (∏ i ∈ S, Q i) =
      ∑ f : {a : Fin k // a ∈ A} → {i : Fin t // i ∈ S},
        ∏ i ∈ S, setPDeriv μ (A.filter fun a => ∃ h : a ∈ A, (f ⟨a, h⟩ : Fin t) = i) (Q i) := by
  classical
  induction A using Finset.induction with
  | empty =>
    rw [setPDeriv_empty]
    have huniq : Unique ({a : Fin k // a ∈ (∅ : Finset (Fin k))} → {i : Fin t // i ∈ S}) :=
      { default := fun x => False.elim (Finset.notMem_empty x.1 x.2)
        uniq := fun f => funext fun x => False.elim (Finset.notMem_empty x.1 x.2) }
    rw [Fintype.sum_unique]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [setPDeriv_empty]
  | insert a A ha ih =>
    rw [setPDeriv_insert μ ha, ih, map_sum]
    have hsplit : ∀ f : {x // x ∈ A} → {i // i ∈ S},
        pderiv (μ a) (∏ i ∈ S,
            setPDeriv μ (A.filter fun x => ∃ h : x ∈ A, (f ⟨x, h⟩ : Fin t) = i) (Q i)) =
          ∑ i₀ : {i // i ∈ S},
            ∏ i ∈ S, setPDeriv μ ((insert a A).filter fun x =>
              ∃ h : x ∈ insert a A,
                (if hxa : x = a then i₀.1 else (f ⟨x, (Finset.mem_insert.mp h).resolve_left hxa⟩).1)
                  = i) (Q i) := by
      intro f
      rw [pderiv_finset_prod, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      have hi₀ : i₀.1 ∈ S := i₀.2
      rw [← Finset.mul_prod_erase S _ hi₀]
      have hterm_i₀ :
          pderiv (μ a) (setPDeriv μ (A.filter fun x => ∃ h : x ∈ A, (f ⟨x, h⟩ : Fin t) = i₀.1)
              (Q i₀.1)) =
          setPDeriv μ ((insert a A).filter fun x =>
            ∃ h : x ∈ insert a A,
              (if hxa : x = a then i₀.1 else (f ⟨x, (Finset.mem_insert.mp h).resolve_left hxa⟩).1)
                = i₀.1) (Q i₀.1) := by
        have hflt : ((insert a A).filter fun x =>
            ∃ h : x ∈ insert a A,
              (if hxa : x = a then i₀.1 else (f ⟨x, (Finset.mem_insert.mp h).resolve_left hxa⟩).1)
                = i₀.1) =
            insert a (A.filter fun x => ∃ h : x ∈ A, (f ⟨x, h⟩ : Fin t) = i₀.1) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxA, _, heq⟩
            · exact Or.inl rfl
            · have hne : x ≠ a := fun h => ha (h ▸ hxA)
              simp only [hne, ↓reduceDIte] at heq
              exact Or.inr ⟨hxA, hxA, heq⟩
          · rintro (rfl | ⟨hxA, _, heq⟩)
            · exact ⟨Or.inl rfl, Or.inl rfl, by simp⟩
            · have hne : x ≠ a := fun h => ha (h ▸ hxA)
              exact ⟨Or.inr hxA, Or.inr hxA, by simp [hne, heq]⟩
        rw [hflt, setPDeriv_insert μ (by simp [ha])]
      rw [hterm_i₀]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne_i : i ≠ i₀.1 := (Finset.mem_erase.mp hi).1
      have hflt : ((insert a A).filter fun x =>
          ∃ h : x ∈ insert a A,
            (if hxa : x = a then i₀.1 else (f ⟨x, (Finset.mem_insert.mp h).resolve_left hxa⟩).1)
              = i) =
          A.filter fun x => ∃ h : x ∈ A, (f ⟨x, h⟩ : Fin t) = i := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxA, _, heq⟩
          · simp only [↓reduceDIte] at heq; exact absurd heq.symm hne_i
          · have hne : x ≠ a := fun h => ha (h ▸ hxA)
            simp only [hne, ↓reduceDIte] at heq
            exact ⟨hxA, hxA, heq⟩
        · rintro ⟨hxA, _, heq⟩
          have hne : x ≠ a := fun h => ha (h ▸ hxA)
          exact ⟨Or.inr hxA, Or.inr hxA, by simp [hne, heq]⟩
      rw [hflt]
    simp_rw [hsplit]
    -- Reindex the double sum `(f, i₀)` by the bijection with `{x // x ∈ insert a A} → {i // i ∈
    -- S}`.
    let e : (({x // x ∈ A} → {i // i ∈ S}) × {i // i ∈ S}) ≃
        ({x // x ∈ insert a A} → {i // i ∈ S}) :=
      { toFun := fun ⟨f, i₀⟩ x =>
          if hxa : x.1 = a then i₀
          else f ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hxa⟩
        invFun := fun g =>
          (fun x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩, g ⟨a, Finset.mem_insert_self a A⟩)
        left_inv := fun ⟨f, i₀⟩ => by
          ext x
          · have hne : x.1 ≠ a := fun h => ha (h ▸ x.2)
            simp [hne]
          · simp
        right_inv := fun g => by
          funext x
          by_cases hxa : x.1 = a
          · simp only [hxa, ↓reduceDIte]; exact congrArg g (Subtype.ext hxa.symm)
          · simp [hxa] }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => Finset.prod_congr rfl fun i _ => ?_
    congr 2
    ext x
    simp only [Finset.mem_filter, e, Equiv.coe_fn_mk]
    constructor <;> rintro ⟨hx, hx', heq⟩ <;> refine ⟨hx, hx', ?_⟩
    · split_ifs at heq ⊢ <;> exact heq
    · split_ifs at heq ⊢ <;> exact heq

/-! ## 5. Structural Subspace Containment and APP Upper Bound -/

/-- The shift-derivative subspace `⟨x^{≤ ℓ₀} · ∂^{k₀}(∏_{i ∈ S} Q_i)⟩`, written via exact degree
`ℓ₀` monomials multiplied by `k₀`-th partial derivatives of `∏_{i ∈ S} Q_i`. -/
@[expose] noncomputable def shiftDerivSpace {K : Type*} [Field K] {n t : ℕ}
    (Q : Fin t → MvPolynomial (Fin n) K) (S : Finset (Fin t)) (k₀ ℓ₀ : ℕ) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K
    { p : MvPolynomial (Fin n) K |
      ∃ (m : MvPolynomial (Fin n) K) (α : Fin k₀ → Fin n),
        m.IsHomogeneous ℓ₀ ∧ p = m * iteratedPDeriv α (∏ i ∈ S, Q i) }

theorem shiftDerivSpace_le_iff {K : Type*} [Field K] {n t : ℕ}
    {Q : Fin t → MvPolynomial (Fin n) K} {S : Finset (Fin t)} {k₀ ℓ₀ : ℕ}
    {W : Submodule K (MvPolynomial (Fin n) K)} :
    shiftDerivSpace Q S k₀ ℓ₀ ≤ W ↔
      ∀ (m : MvPolynomial (Fin n) K) (α : Fin k₀ → Fin n),
        m.IsHomogeneous ℓ₀ → m * iteratedPDeriv α (∏ i ∈ S, Q i) ∈ W := by
  rw [shiftDerivSpace, Submodule.span_le]
  constructor
  · intro h m α hm; exact h ⟨m, α, hm, rfl⟩
  · rintro h _ ⟨m, α, hm, rfl⟩; exact h m α hm

/-- Structural subspace containment for partial derivatives of homogeneous products:
for non-constant homogeneous polynomials `Q_1, ..., Q_t` of degrees `d_1, ..., d_t` summing to
`d = ∑ d_i` and `k < d`, every `k`-th partial derivative of `Q_1 ··· Q_t` lies in the sum of
`⟨x^{ℓ₀} · ∂^{k₀}(∏_{i ∈ S} Q_i)⟩` over nonempty `S ⊆ [t]` and `k₀ < d, ℓ₀ < d` satisfying
`k₀ + (k / (d - k)) * ℓ₀ ≤ k - residue_k(d_1, ..., d_t)`. -/
theorem partialDerivatives_prod_homogeneous_le {K : Type*} [Field K] {n t : ℕ}
    (Q : Fin t → MvPolynomial (Fin n) K) (d : Fin t → ℕ)
    (hpos : ∀ i, 1 ≤ d i) (hhom : ∀ i, (Q i).IsHomogeneous (d i))
    {k : ℕ} (hkd : k < ∑ i, d i) :
    LinearMap.range (partialDerivatives k (∏ i : Fin t, Q i)) ≤
      ⨆ (S : Finset (Fin t)) (_ : S.Nonempty) (k₀ : Fin (∑ i, d i)) (ℓ₀ : Fin (∑ i, d i))
        (_ : (k₀ : ℝ) + (k : ℝ) / (((∑ i, d i : ℕ) : ℝ) - (k : ℝ)) * (ℓ₀ : ℝ) ≤
          (k : ℝ) - residue k d),
        shiftDerivSpace Q S k₀ ℓ₀ := by
  classical
  set D : ℕ := ∑ i : Fin t, d i with hD_def
  let V : Submodule K (MvPolynomial (Fin n) K) :=
    ⨆ (S : Finset (Fin t)) (_ : S.Nonempty) (k₀ : Fin D) (ℓ₀ : Fin D)
      (_ : (k₀ : ℝ) + (k : ℝ) / ((D : ℝ) - (k : ℝ)) * (ℓ₀ : ℝ) ≤ (k : ℝ) - residue k d),
      shiftDerivSpace Q S k₀ ℓ₀
  rw [range_partialDerivatives, Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  change iteratedPDeriv μ (∏ i : Fin t, Q i) ∈ V
  rw [← setPDeriv_univ μ]
  -- Define fiber of `f : Fin k → Fin t` and the threshold predicate `isSmall i c`.
  let fiber : (Fin k → Fin t) → Fin t → Finset (Fin k) :=
    fun f i => Finset.univ.filter fun a => f a = i
  let isSmall : Fin t → ℕ → Prop :=
    fun i c => (c : ℝ) ≤ (k : ℝ) / (D : ℝ) * (d i : ℝ)
  -- For `S ⊆ Fin t` and `κ0 : Fin t → Finset (Fin k)` specifying fibers on `Sᶜ`,
  -- define `R S κ0` as the sum over all `f : Fin k → Fin t` matching `κ0` on `Sᶜ` and small on `S`.
  let R : Finset (Fin t) → (Fin t → Finset (Fin k)) → MvPolynomial (Fin n) K :=
    fun S κ0 =>
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin t =>
          (∀ i ∈ Sᶜ, fiber f i = κ0 i) ∧ (∀ i ∈ S, isSmall i (fiber f i).card)),
        ∏ i : Fin t, setPDeriv μ (fiber f i) (Q i)
  -- Key induction on `S.card`: `R S κ0 ∈ V` whenever `κ0` has `¬ isSmall i (κ0 i).card` on `Sᶜ`.
  have hR_mem : ∀ (m : ℕ) (S : Finset (Fin t)), S.card = m →
      ∀ (κ0 : Fin t → Finset (Fin k)),
        (∀ i ∈ Sᶜ, ¬ isSmall i (κ0 i).card) → R S κ0 ∈ V := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro S hScard κ0 hlarge
      -- If no `f` satisfies the filter, `R S κ0 = 0 ∈ V`.
      by_cases hne_flt :
          (Finset.univ.filter (fun f : Fin k → Fin t =>
            (∀ i ∈ Sᶜ, fiber f i = κ0 i) ∧ (∀ i ∈ S, isSmall i (fiber f i).card))).Nonempty
      · obtain ⟨f₀, hf₀⟩ := hne_flt
        have hf₀' := (Finset.mem_filter.mp hf₀).2
        -- First show `S.Nonempty`: if `S = ∅`, then `∑_i |fiber f₀ i| > ∑_i (k/D) d_i = k`, absurd.
        have hSne : S.Nonempty := by
          by_contra hSe
          rw [Finset.not_nonempty_iff_eq_empty] at hSe
          have hsum_gt : (k : ℝ) < ∑ i : Fin t, ((fiber f₀ i).card : ℝ) := by
            have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
            have h1 : ∀ i : Fin t, (k : ℝ) / (D : ℝ) * (d i : ℝ) < ((fiber f₀ i).card : ℝ) := by
              intro i
              have hiSc : i ∈ Sᶜ := by simp [hSe]
              have hlt := not_le.mp (hlarge i hiSc)
              rwa [← hf₀'.1 i hiSc] at hlt
            have h2 : ∑ i : Fin t, (k : ℝ) / (D : ℝ) * (d i : ℝ) = (k : ℝ) := by
              rw [← Finset.mul_sum]
              have hsumD : ∑ i : Fin t, (d i : ℝ) = (D : ℝ) := by exact_mod_cast hD_def.symm
              rw [hsumD, div_mul_cancel₀ _ (ne_of_gt hD_pos)]
            have htne : (Finset.univ : Finset (Fin t)).Nonempty := by
              by_contra hte
              rw [Finset.not_nonempty_iff_eq_empty] at hte
              have : D = 0 := by rw [hD_def, hte, Finset.sum_empty]
              omega
            rw [← h2]
            exact Finset.sum_lt_sum_of_nonempty htne fun i _ => h1 i
          have hsum_eq : ∑ i : Fin t, (fiber f₀ i).card = k := by
            have h := Finset.card_eq_sum_card_fiberwise
              (f := f₀) (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin t)))
              (fun _ _ => Finset.mem_univ _)
            simpa [fiber] using h.symm
          have hsum_eqR : (∑ i : Fin t, ((fiber f₀ i).card : ℝ)) = (k : ℝ) := by
            exact_mod_cast hsum_eq
          linarith
        -- Define `P_S := (Finset.univ \ Sᶜ.biUnion κ0)` — the set of positions mapped into `S`.
        let P_S : Finset (Fin k) := Finset.univ.filter fun a => f₀ a ∈ S
        have hPS_eq : ∀ f : Fin k → Fin t, (∀ i ∈ Sᶜ, fiber f i = κ0 i) →
            (Finset.univ.filter fun a => f a ∈ S) = P_S := by
          intro f hf
          ext a
          simp only [P_S, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro haS
            by_contra haSc
            have hiSc : f₀ a ∈ Sᶜ := Finset.mem_compl.mpr haSc
            have ha_fib : a ∈ fiber f₀ (f₀ a) := by simp [fiber]
            rw [hf₀'.1 _ hiSc, ← hf _ hiSc] at ha_fib
            have hfa : f a = f₀ a := (Finset.mem_filter.mp ha_fib).2
            exact haSc (hfa ▸ haS)
          · intro haS
            by_contra haSc
            have hiSc : f a ∈ Sᶜ := Finset.mem_compl.mpr haSc
            have ha_fib : a ∈ fiber f (f a) := by simp [fiber]
            rw [hf _ hiSc, ← hf₀'.1 _ hiSc] at ha_fib
            have hfa : f₀ a = f a := (Finset.mem_filter.mp ha_fib).2
            exact haSc (hfa ▸ haS)
        -- Define `U := (setPDeriv μ P_S (∏ i ∈ S, Q i)) * ∏ i ∈ Sᶜ, setPDeriv μ (κ0 i) (Q i)`.
        let U : MvPolynomial (Fin n) K :=
          setPDeriv μ P_S (∏ i ∈ S, Q i) * ∏ i ∈ Sᶜ, setPDeriv μ (κ0 i) (Q i)
        -- Expand `U` using `setPDeriv_prod`: it equals the sum over ALL `f` matching `κ0` on `Sᶜ`.
        have hU_eq : U =
            ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin t => ∀ i ∈ Sᶜ, fiber f i = κ0 i),
              ∏ i : Fin t, setPDeriv μ (fiber f i) (Q i) := by
          dsimp only [U]
          rw [setPDeriv_prod μ P_S S Q, Finset.sum_mul]
          let eF : ({a // a ∈ P_S} → {i // i ∈ S}) → (Fin k → Fin t) :=
            fun g a => if ha : a ∈ P_S then (g ⟨a, ha⟩).1 else f₀ a
          have heF_inj : Function.Injective eF := by
            intro g₁ g₂ h
            funext ⟨a, ha⟩
            have := congrFun h a
            simp only [eF, ha, ↓reduceDIte] at this
            exact Subtype.ext this
          have heF_mem : ∀ g, eF g ∈ Finset.univ.filter
              (fun f : Fin k → Fin t => ∀ i ∈ Sᶜ, fiber f i = κ0 i) := by
            intro g
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun i hiSc => ?_⟩
            rw [← hf₀'.1 i hiSc]
            ext a
            simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, eF]
            by_cases ha : a ∈ P_S
            · simp only [ha, ↓reduceDIte]
              have h1 : (g ⟨a, ha⟩).1 ≠ i := fun heq =>
                (Finset.mem_compl.mp hiSc) (heq ▸ (g ⟨a, ha⟩).2)
              have h2 : f₀ a ≠ i := fun heq =>
                (Finset.mem_compl.mp hiSc) (heq ▸ (Finset.mem_filter.mp ha).2)
              simp [h1, h2]
            · simp [ha]
          have heF_surj : ∀ f ∈ Finset.univ.filter
              (fun f : Fin k → Fin t => ∀ i ∈ Sᶜ, fiber f i = κ0 i),
              ∃ g, eF g = f := by
            intro f hf
            have hf' := (Finset.mem_filter.mp hf).2
            have hPSf := hPS_eq f hf'
            refine ⟨fun a => ⟨f a.1, by
              have hmem : a.1 ∈ Finset.univ.filter (fun x => f x ∈ S) := hPSf.symm ▸ a.2
              exact (Finset.mem_filter.mp hmem).2⟩, ?_⟩
            funext a
            dsimp only [eF]
            by_cases ha : a ∈ P_S
            · simp [ha]
            · simp only [ha, ↓reduceDIte]
              have haSc : f₀ a ∈ Sᶜ :=
                Finset.mem_compl.mpr fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              have ha_fib : a ∈ fiber f₀ (f₀ a) := by simp [fiber]
              rw [hf₀'.1 _ haSc, ← hf' _ haSc] at ha_fib
              exact (Finset.mem_filter.mp ha_fib).2.symm
          refine Finset.sum_nbij eF (fun g _ => heF_mem g)
            (fun g₁ _ g₂ _ h => heF_inj h)
            (fun f hf => let ⟨g, hg⟩ := heF_surj f hf; ⟨g, Finset.mem_univ _, hg⟩) ?_
          intro g _
          rw [← Finset.prod_mul_prod_compl S (fun i => setPDeriv μ (fiber (eF g) i) (Q i))]
          congr 1
          · refine Finset.prod_congr rfl fun i hi => ?_
            congr 2
            ext a
            simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, eF]
            constructor
            · rintro ⟨ha, _, heq⟩; simp [ha, heq]
            · intro heq
              by_cases ha : a ∈ P_S
              · simp only [ha, ↓reduceDIte] at heq; exact ⟨ha, ha, heq⟩
              · simp only [ha, ↓reduceDIte] at heq
                exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hi⟩) ha
          · refine Finset.prod_congr rfl fun i hi => ?_
            rw [(Finset.mem_filter.mp (heF_mem g)).2 i hi]
        -- Partition the sum `U` by `T(f) = S.filter (fun i => isSmall i (fiber f i).card)`:
        -- the `T = S` slice is `R S κ0`, and each proper `T ⊊ S` slice is a sum of `R T κ'` ∈ V!
        have hU_mem : U ∈ V := by
          -- Compute `k₀ = P_S.card < D` and `ℓ₀ = ∑_{i ∈ Sᶜ} (d i - (κ0 i).card) < D`.
          let k₀ : ℕ := P_S.card
          let ℓ₀ : ℕ := ∑ i ∈ Sᶜ, (d i - (κ0 i).card)
          have hk₀_le_k : k₀ ≤ k := (Finset.card_le_univ P_S).trans (by simp)
          have hk₀_lt_D : k₀ < D := lt_of_le_of_lt hk₀_le_k hkd
          have hℓ₀_lt_D : ℓ₀ < D := by
            have h1 : ℓ₀ ≤ ∑ i ∈ Sᶜ, d i :=
              Finset.sum_le_sum fun i _ => Nat.sub_le (d i) (κ0 i).card
            have h2 : ∑ i ∈ S, d i + ∑ i ∈ Sᶜ, d i = D := by
              rw [Finset.sum_add_sum_compl, hD_def]
            obtain ⟨iS, hiS⟩ := hSne
            have h3 : 1 ≤ ∑ i ∈ S, d i :=
              (hpos iS).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hiS)
            omega
          -- First check if some `i ∈ Sᶜ` has `d i < (κ0 i).card`: then `U = 0 ∈ V`!
          by_cases hzero : ∃ i ∈ Sᶜ, d i < (κ0 i).card
          · obtain ⟨i₀, hi₀, hlt⟩ := hzero
            have hpderiv0 : ∀ (v : Fin n) (p : MvPolynomial (Fin n) K),
                p.IsHomogeneous 0 → pderiv v p = 0 := by
              intro v p hp
              rw [MvPolynomial.as_sum p, map_sum]
              refine Finset.sum_eq_zero fun e he => ?_
              have he0 : e = 0 := by
                have hsum0 : e.sum (fun _ c => c) = 0 := by
                  simpa [Finsupp.weight_apply,
                    Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp he)
                ext j
                rw [Finsupp.zero_apply]
                have hle : e j ≤ e.sum (fun _ c => c) := by
                  by_cases hj : j ∈ e.support
                  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
                  · simp [Finsupp.notMem_support_iff.mp hj]
                omega
              rw [he0, MvPolynomial.monomial_zero', pderiv_C]
            have hQ0 : setPDeriv μ (κ0 i₀) (Q i₀) = 0 := by
              have hkill : ∀ (A : Finset (Fin k)) (p : MvPolynomial (Fin n) K) (dp : ℕ),
                  p.IsHomogeneous dp → dp < A.card → setPDeriv μ A p = 0 := by
                intro A
                induction A using Finset.induction with
                | empty => intro _ _ _ h; simp at h
                | insert a A ha ihA =>
                  intro p dp hp hlt'
                  rw [setPDeriv_insert μ ha]
                  by_cases hdp0 : dp = 0
                  · subst hdp0
                    by_cases hAe : A = ∅
                    · subst hAe; rw [setPDeriv_empty]; exact hpderiv0 (μ a) p hp
                    · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hAe
                      rw [ihA p 0 hp (Finset.card_pos.mpr ⟨b, hb⟩), map_zero]
                  · rw [Finset.card_insert_of_notMem ha] at hlt'
                    by_cases hA_gt : dp < A.card
                    · rw [ihA p dp hp hA_gt, map_zero]
                    · have hEq : dp = A.card := by omega
                      have hhom0 : (setPDeriv μ A p).IsHomogeneous 0 := by
                        have := setPDeriv_isHomogeneous μ A hp
                        rwa [hEq, Nat.sub_self] at this
                      exact hpderiv0 (μ a) _ hhom0
              exact hkill (κ0 i₀) (Q i₀) (d i₀) (hhom i₀) hlt
            have hU0 : U = 0 := by
              dsimp only [U]
              rw [Finset.prod_eq_zero hi₀ hQ0, mul_zero]
            rw [hU0]
            exact Submodule.zero_mem V
          · push Not at hzero
            -- Every `i ∈ Sᶜ` has `(κ0 i).card ≤ d i`. Check the key inequality on `k₀, ℓ₀`!
            have hineq : (k₀ : ℝ) + (k : ℝ) / ((D : ℝ) - (k : ℝ)) * (ℓ₀ : ℝ) ≤
                (k : ℝ) - residue k d := by
              have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
              have hDk_pos : (0 : ℝ) < (D : ℝ) - (k : ℝ) := by
                have : (k : ℝ) < (D : ℝ) := by exact_mod_cast hkd
                linarith
              -- Express `k₀` and `k - k₀` via fibers of `f₀`.
              have hPS_sum : k₀ = ∑ i ∈ S, (fiber f₀ i).card := by
                have h := Finset.card_eq_sum_card_fiberwise
                  (f := f₀) (s := P_S) (t := S) (fun a ha => (Finset.mem_filter.mp ha).2)
                dsimp only [k₀]
                rw [h]
                refine Finset.sum_congr rfl fun i hi => ?_
                congr 1; ext a
                simp only [P_S, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨heq ▸ hi, heq⟩⟩
              have hSc_sum : ∑ i ∈ Sᶜ, (κ0 i).card = k - k₀ := by
                have htot : ∑ i ∈ S, (fiber f₀ i).card + ∑ i ∈ Sᶜ, (fiber f₀ i).card = k := by
                  rw [Finset.sum_add_sum_compl]
                  have h := Finset.card_eq_sum_card_fiberwise
                    (f := f₀) (s := (Finset.univ : Finset (Fin k)))
                    (t := (Finset.univ : Finset (Fin t))) (fun _ _ => Finset.mem_univ _)
                  simpa [fiber] using h.symm
                have hSc_eq : ∑ i ∈ Sᶜ, (fiber f₀ i).card = ∑ i ∈ Sᶜ, (κ0 i).card :=
                  Finset.sum_congr rfl fun i hi => congrArg Finset.card (hf₀'.1 i hi)
                omega
              have hSc_sumR : ∑ i ∈ Sᶜ, ((κ0 i).card : ℝ) = (k : ℝ) - (k₀ : ℝ) := by
                have h1 : (∑ i ∈ Sᶜ, (κ0 i).card : ℕ) + k₀ = k := by omega
                have h2 : (∑ i ∈ Sᶜ, ((κ0 i).card : ℝ)) + (k₀ : ℝ) = (k : ℝ) := by
                  exact_mod_cast h1
                linarith
              have hℓ₀_R : (ℓ₀ : ℝ) = ∑ i ∈ Sᶜ, ((d i : ℝ) - ((κ0 i).card : ℝ)) := by
                dsimp only [ℓ₀]
                rw [Nat.cast_sum]
                refine Finset.sum_congr rfl fun i hi => Nat.cast_sub (hzero i hi)
              have hdiff_eq :
                  (k : ℝ) - (k₀ : ℝ) - (k : ℝ) / ((D : ℝ) - (k : ℝ)) * (ℓ₀ : ℝ) =
                  (D : ℝ) / ((D : ℝ) - (k : ℝ)) *
                    ∑ i ∈ Sᶜ, (((κ0 i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) := by
                rw [← hSc_sumR, hℓ₀_R, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
                have hDkne : (D : ℝ) - (k : ℝ) ≠ 0 := ne_of_gt hDk_pos
                field_simp
                ring
              have hsum_Sc_nonneg :
                  0 ≤ ∑ i ∈ Sᶜ, (((κ0 i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) :=
                Finset.sum_nonneg fun i hi => by linarith [not_le.mp (hlarge i hi)]
              have hD_div_ge_one : 1 ≤ (D : ℝ) / ((D : ℝ) - (k : ℝ)) := by
                rw [one_le_div hDk_pos]; linarith
              have hge_Sc :
                  ∑ i ∈ Sᶜ, (((κ0 i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) ≤
                  (k : ℝ) - (k₀ : ℝ) - (k : ℝ) / ((D : ℝ) - (k : ℝ)) * (ℓ₀ : ℝ) := by
                rw [hdiff_eq]
                calc ∑ i ∈ Sᶜ, (((κ0 i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ))
                    = 1 * ∑ i ∈ Sᶜ, (((κ0 i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) :=
                      (one_mul _).symm
                  _ ≤ (D : ℝ) / ((D : ℝ) - (k : ℝ)) *
                        ∑ i ∈ Sᶜ, (((κ0 i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) :=
                      mul_le_mul_of_nonneg_right hD_div_ge_one hsum_Sc_nonneg
              -- Now relate `∑_{i ∈ Sᶜ} (|κ_i| - (k/D) d_i)` to `(1/2) ∑_{i} | |κ_i| - (k/D) d_i |`.
              let κ : Fin t → ℤ := fun i => ((fiber f₀ i).card : ℤ)
              have hsum_all_zero :
                  ∑ i : Fin t, (((fiber f₀ i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) = 0 := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
                have h1 : (∑ i : Fin t, ((fiber f₀ i).card : ℝ)) = (k : ℝ) := by
                  have h := Finset.card_eq_sum_card_fiberwise
                    (f := f₀) (s := (Finset.univ : Finset (Fin k)))
                    (t := (Finset.univ : Finset (Fin t))) (fun _ _ => Finset.mem_univ _)
                  have hnat : ∑ i : Fin t, (fiber f₀ i).card = k := by simpa [fiber] using h.symm
                  exact_mod_cast hnat
                have h2 : ∑ i : Fin t, (d i : ℝ) = (D : ℝ) := by exact_mod_cast hD_def.symm
                rw [h1, h2, div_mul_cancel₀ _ (ne_of_gt hD_pos), sub_self]
              have habs_eq :
                  (1 / 2 : ℝ) * ∑ i : Fin t,
                      |(κ i : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)| =
                  ∑ i ∈ Sᶜ, (((κ0 i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) := by
                rw [← Finset.sum_add_sum_compl S]
                have hS_abs : ∑ i ∈ S, |(κ i : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)| =
                    - ∑ i ∈ S, (((fiber f₀ i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun i hi => ?_
                  dsimp only [κ]
                  rw [Int.cast_natCast, abs_of_nonpos (by linarith [hf₀'.2 i hi]), neg_sub]
                have hSc_abs : ∑ i ∈ Sᶜ, |(κ i : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)| =
                    ∑ i ∈ Sᶜ, (((κ0 i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  dsimp only [κ]
                  rw [hf₀'.1 i hi, Int.cast_natCast,
                    abs_of_nonneg (by linarith [not_le.mp (hlarge i hi)])]
                have hSc_eq' : ∑ i ∈ Sᶜ, (((fiber f₀ i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) =
                    ∑ i ∈ Sᶜ, (((κ0 i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ)) :=
                  Finset.sum_congr rfl fun i hi => by rw [hf₀'.1 i hi]
                have hsplit0 :
                    (∑ i ∈ S, (((fiber f₀ i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ))) +
                    (∑ i ∈ Sᶜ, (((fiber f₀ i).card : ℝ) - (k : ℝ) / (D : ℝ) * (d i : ℝ))) = 0 := by
                  rw [Finset.sum_add_sum_compl]; exact hsum_all_zero
                rw [hS_abs, hSc_abs]
                linarith
              have hres_le := residue_le_half_sum_abs k d κ
              rw [← hD_def, habs_eq] at hres_le
              linarith
            -- Now show `U ∈ shiftDerivSpace Q S k₀ ℓ₀ ≤ V`.
            have hU_in_sd : U ∈ shiftDerivSpace Q S k₀ ℓ₀ := by
              obtain ⟨α, hα⟩ := multisetPDeriv_eq_iteratedPDeriv (R := K) (P_S.val.map μ)
              have hcard_eq : (P_S.val.map μ).card = k₀ := by simp [k₀]
              let α' : Fin k₀ → Fin n := fun j => α (Fin.cast hcard_eq.symm j)
              have hset_eq : setPDeriv μ P_S (∏ i ∈ S, Q i) =
                  iteratedPDeriv α' (∏ i ∈ S, Q i) := by
                change multisetPDeriv (P_S.val.map μ) (∏ i ∈ S, Q i) = _
                rw [hα]
                clear hα
                dsimp only [α']
                generalize (P_S.val.map μ).card = m₀ at hcard_eq α ⊢
                subst hcard_eq
                rfl
              have hm_hom : (∏ i ∈ Sᶜ, setPDeriv μ (κ0 i) (Q i)).IsHomogeneous ℓ₀ :=
                MvPolynomial.IsHomogeneous.prod Sᶜ _ _ fun i _ =>
                  setPDeriv_isHomogeneous μ (κ0 i) (hhom i)
              refine Submodule.subset_span ⟨∏ i ∈ Sᶜ, setPDeriv μ (κ0 i) (Q i), α', hm_hom, ?_⟩
              dsimp only [U]
              rw [hset_eq, mul_comm]
            have hleV : shiftDerivSpace Q S k₀ ℓ₀ ≤ V := by
              refine le_iSup_of_le S <| le_iSup_of_le hSne <|
                le_iSup_of_le ⟨k₀, hk₀_lt_D⟩ <| le_iSup_of_le ⟨ℓ₀, hℓ₀_lt_D⟩ <|
                  le_iSup_of_le hineq le_rfl
            exact hleV hU_in_sd
        -- Finally express `R S κ0 = U - ∑_{T ⊊ S} ...` and apply `ih` to each proper `T ⊊ S`.
        let F_all : Finset (Fin k → Fin t) :=
          Finset.univ.filter fun f => ∀ i ∈ Sᶜ, fiber f i = κ0 i
        let F_good : Finset (Fin k → Fin t) :=
          Finset.univ.filter fun f =>
            (∀ i ∈ Sᶜ, fiber f i = κ0 i) ∧ (∀ i ∈ S, isSmall i (fiber f i).card)
        let F_bad : Finset (Fin k → Fin t) := F_all \ F_good
        have hsub_gf : F_good ⊆ F_all := fun f hf =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2.1⟩
        have hR_eq : R S κ0 = U - ∑ f ∈ F_bad, ∏ i : Fin t, setPDeriv μ (fiber f i) (Q i) := by
          have hadd := Finset.sum_sdiff (f := fun f => ∏ i : Fin t, setPDeriv μ (fiber f i) (Q i))
            hsub_gf
          have h1 : R S κ0 = ∑ f ∈ F_good, ∏ i : Fin t, setPDeriv μ (fiber f i) (Q i) := rfl
          rw [h1, hU_eq]
          exact eq_sub_of_add_eq' hadd
        rw [hR_eq]
        refine Submodule.sub_mem V hU_mem ?_
        -- Group `F_bad` by `(T(f), κ'(f))` where `T(f) = S.filter (fun i => isSmall i (fiber f
        -- i).card)`.
        let keyOf : (Fin k → Fin t) → Finset (Fin t) × (Fin t → Finset (Fin k)) :=
          fun f =>
            (S.filter fun i => isSmall i (fiber f i).card,
              fun i => if i ∈ (S.filter fun j => isSmall j (fiber f j).card)ᶜ then fiber f i else ∅)
        rw [← Finset.sum_fiberwise_of_maps_to (t := F_bad.image keyOf) (g := keyOf)
          (fun f hf => Finset.mem_image_of_mem keyOf hf)]
        refine Submodule.sum_mem V fun p hp => ?_
        obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hp
        set T : Finset (Fin t) := S.filter fun i => isSmall i (fiber f₁ i).card
        set κ' : Fin t → Finset (Fin k) := fun i => if i ∈ Tᶜ then fiber f₁ i else ∅
        have hTsub : T ⊆ S := Finset.filter_subset _ S
        have hTssub : T ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, fun heq => ?_⟩
          have hf₁_all := (Finset.mem_sdiff.mp hf₁).1
          have hf₁_not := (Finset.mem_sdiff.mp hf₁).2
          refine hf₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hf₁_all).2, fun i hiS => ?_⟩)
          rw [← heq] at hiS
          exact (Finset.mem_filter.mp hiS).2
        have hTcard_lt : T.card < m := hScard ▸ Finset.card_lt_card hTssub
        have hκ'_large : ∀ i ∈ Tᶜ, ¬ isSmall i (κ' i).card := by
          intro i hiTc
          dsimp only [κ']
          simp only [hiTc, ↓reduceIte]
          by_cases hiS : i ∈ S
          · intro hsm
            exact (Finset.mem_compl.mp hiTc) (Finset.mem_filter.mpr ⟨hiS, hsm⟩)
          · have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
            have hf₁_all := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf₁).1).2
            rw [hf₁_all i hiSc]
            exact hlarge i hiSc
        -- The fiber of `keyOf` at `(T, κ')` in `F_bad` is EXACTLY the filter defining `R T κ'`!
        have hfib_eq : F_bad.filter (fun f => keyOf f = (T, κ')) =
            Finset.univ.filter (fun f : Fin k → Fin t =>
              (∀ i ∈ Tᶜ, fiber f i = κ' i) ∧ (∀ i ∈ T, isSmall i (fiber f i).card)) := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, F_bad, F_all, F_good,
            Finset.mem_sdiff, Prod.mk.injEq, keyOf]
          constructor
          · rintro ⟨⟨_, _⟩, hTeq, hκeq⟩
            refine ⟨fun i hiTc => ?_, fun i hiT => ?_⟩
            · have := congrFun hκeq i
              dsimp only [κ'] at this ⊢
              simp only [hTeq, hiTc, ↓reduceIte] at this ⊢
              exact this
            · rw [← hTeq] at hiT
              exact (Finset.mem_filter.mp hiT).2
          · rintro ⟨hκ, hsm⟩
            have hf_Sc : ∀ i ∈ Sᶜ, fiber f i = κ0 i := by
              intro i hiSc
              have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr fun hiT =>
                (Finset.mem_compl.mp hiSc) (hTsub hiT)
              have hf₁_all := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf₁).1).2
              rw [hκ i hiTc]
              dsimp only [κ']
              simp only [hiTc, ↓reduceIte, hf₁_all i hiSc]
            have hTeq : (S.filter fun i => isSmall i (fiber f i).card) = T := by
              ext i
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hiS, hsi⟩
                by_contra hiT
                have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
                rw [hκ i hiTc] at hsi
                exact hκ'_large i hiTc hsi
              · intro hiT
                exact ⟨hTsub hiT, hsm i hiT⟩
            have hnotgood : ¬ ((∀ i ∈ Sᶜ, fiber f i = κ0 i) ∧
              ∀ i ∈ S, isSmall i (fiber f i).card) := by
              rintro ⟨_, hallS⟩
              have hTS : T = S := by
                rw [← hTeq]
                ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hallS i
              exact hTssub.ne hTS
            refine ⟨⟨hf_Sc, hnotgood⟩, hTeq, ?_⟩
            funext i
            rw [hTeq]
            dsimp only [κ'] at hκ ⊢
            split_ifs with hiTc
            · simpa [hiTc] using hκ i hiTc
            · rfl
        rw [hfib_eq]
        exact ih T.card hTcard_lt T rfl κ' hκ'_large
      · dsimp only [R]
        rw [Finset.not_nonempty_iff_eq_empty.mp hne_flt, Finset.sum_empty]
        exact Submodule.zero_mem V
  -- Finally apply `hR_mem` by partitioning all `f : Fin k → Fin t` by `S(f) = {i | isSmall i |fib
  -- i|}`.
  have hprod := setPDeriv_prod μ (Finset.univ : Finset (Fin k)) (Finset.univ : Finset (Fin t)) Q
  -- Reindex `setPDeriv_prod` from `{a // a ∈ univ} → {i // i ∈ univ}` to `Fin k → Fin t`.
  let eU : (Fin k → Fin t) ≃
      ({a : Fin k // a ∈ (Finset.univ : Finset (Fin k))} →
        {i : Fin t // i ∈ (Finset.univ : Finset (Fin t))}) :=
    { toFun := fun f a => ⟨f a.1, Finset.mem_univ _⟩
      invFun := fun g a => (g ⟨a, Finset.mem_univ _⟩).1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hprod' : setPDeriv μ Finset.univ (∏ i : Fin t, Q i) =
      ∑ f : Fin k → Fin t, ∏ i : Fin t, setPDeriv μ (fiber f i) (Q i) := by
    rw [hprod, ← Equiv.sum_comp eU]
    refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun i _ => ?_
    congr 2; ext a; simp [fiber, eU]
  rw [hprod']
  let key0 : (Fin k → Fin t) → Finset (Fin t) × (Fin t → Finset (Fin k)) :=
    fun f =>
      (Finset.univ.filter fun i => isSmall i (fiber f i).card,
        fun i => if i ∈ (Finset.univ.filter fun j => isSmall j (fiber f j).card)ᶜ
          then fiber f i else ∅)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image key0) (g := key0)
    (fun f _ => Finset.mem_image_of_mem key0 (Finset.mem_univ f))]
  refine Submodule.sum_mem V fun p hp => ?_
  obtain ⟨f₁, _, rfl⟩ := Finset.mem_image.mp hp
  set S : Finset (Fin t) := Finset.univ.filter fun i => isSmall i (fiber f₁ i).card
  set κ0 : Fin t → Finset (Fin k) := fun i => if i ∈ Sᶜ then fiber f₁ i else ∅
  have hlarge : ∀ i ∈ Sᶜ, ¬ isSmall i (κ0 i).card := by
    intro i hiSc
    dsimp only [κ0]
    simp only [hiSc, ↓reduceIte]
    intro hsm
    exact (Finset.mem_compl.mp hiSc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩)
  have hfib_eq : Finset.univ.filter (fun f => key0 f = (S, κ0)) =
      Finset.univ.filter (fun f : Fin k → Fin t =>
        (∀ i ∈ Sᶜ, fiber f i = κ0 i) ∧ (∀ i ∈ S, isSmall i (fiber f i).card)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, key0]
    constructor
    · rintro ⟨hSeq, hκeq⟩
      refine ⟨fun i hiSc => ?_, fun i hiS => ?_⟩
      · have := congrFun hκeq i
        dsimp only [κ0] at this ⊢
        simp only [hSeq, hiSc, ↓reduceIte] at this ⊢
        exact this
      · rw [← hSeq] at hiS
        exact (Finset.mem_filter.mp hiS).2
    · rintro ⟨hκ, hsm⟩
      have hSeq : (Finset.univ.filter fun i => isSmall i (fiber f i).card) = S := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hsi
          by_contra hiS
          have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
          rw [hκ i hiSc] at hsi
          exact hlarge i hiSc hsi
        · exact hsm i
      refine ⟨hSeq, ?_⟩
      funext i
      rw [hSeq]
      dsimp only [κ0] at hκ ⊢
      split_ifs with hiSc
      · simpa [hiSc] using hκ i hiSc
      · rfl
  rw [hfib_eq]
  exact hR_mem S.card S rfl κ0 hlarge

private lemma totalDegree_aeval_le_of_affine {K : Type*} [Field K] {n n₀ ℓ₀ : ℕ}
    {L : Fin n → MvPolynomial (Fin n₀) K} (hL : IsAffineMap L)
    {m : MvPolynomial (Fin n) K} (hm : m.IsHomogeneous ℓ₀) :
    (aeval L m).totalDegree ≤ ℓ₀ := by
  have hm_deg : m.totalDegree ≤ ℓ₀ := hm.totalDegree_le
  rw [MvPolynomial.as_sum m, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun e he => ?_
  rw [MvPolynomial.monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
  have hprod_eq : (∏ x ∈ e.support, (aeval L) ((X x : MvPolynomial (Fin n) K) ^ e x)) =
      ∏ x ∈ e.support, (L x) ^ (e x) :=
    Finset.prod_congr rfl fun j _ => by rw [map_pow, aeval_X]
  rw [hprod_eq]
  have he_le : e.sum (fun _ v => v) ≤ ℓ₀ :=
    (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ v => v) he).trans hm_deg
  calc (C (m.coeff e) * ∏ j ∈ e.support, (L j) ^ (e j)).totalDegree
      ≤ (C (m.coeff e)).totalDegree + (∏ j ∈ e.support, (L j) ^ (e j)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ j ∈ e.support, ((L j) ^ (e j)).totalDegree := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) 0
    _ ≤ ∑ j ∈ e.support, e j * (L j).totalDegree := by
        rw [zero_add]
        exact Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow (L j) (e j)
    _ ≤ ∑ j ∈ e.support, e j * 1 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left (e j) (hL j)
    _ = e.sum (fun _ v => v) := by simp [Finsupp.sum]
    _ ≤ ℓ₀ := he_le

private lemma map_shiftDerivSpace_le_span {K : Type*} [Field K] {n n₀ t : ℕ}
    (Q : Fin t → MvPolynomial (Fin n) K) (S : Finset (Fin t)) (k₀ ℓ₀ : ℕ)
    (L : Fin n → MvPolynomial (Fin n₀) K) (hL : IsAffineMap L) :
    ∃ spanSet : Finset (MvPolynomial (Fin n₀) K),
      spanSet.card ≤ monomialCountExact n k₀ * monomialCountLe n₀ ℓ₀ ∧
      Submodule.map (aeval L).toLinearMap (shiftDerivSpace Q S k₀ ℓ₀) ≤
        Submodule.span K (spanSet : Set (MvPolynomial (Fin n₀) K)) := by
  classical
  let monOf : Sym (Option (Fin n₀)) ℓ₀ → MvPolynomial (Fin n₀) K :=
    fun s => (s.1.filterMap id).map (fun j => (X j : MvPolynomial (Fin n₀) K)) |>.prod
  let derOf : Sym (Fin n) k₀ → MvPolynomial (Fin n₀) K :=
    fun s => aeval L (multisetPDeriv s.1 (∏ i ∈ S, Q i))
  let spanSet : Finset (MvPolynomial (Fin n₀) K) :=
    (Finset.univ : Finset (Sym (Fin n) k₀ × Sym (Option (Fin n₀)) ℓ₀)).image
      fun p => monOf p.2 * derOf p.1
  refine ⟨spanSet, ?_, ?_⟩
  · calc spanSet.card
        ≤ (Finset.univ : Finset (Sym (Fin n) k₀ × Sym (Option (Fin n₀)) ℓ₀)).card :=
          Finset.card_image_le
      _ = Fintype.card (Sym (Fin n) k₀) * Fintype.card (Sym (Option (Fin n₀)) ℓ₀) := by
          simp [Fintype.card_prod]
      _ = (n + k₀ - 1).choose k₀ * (n₀ + 1 + ℓ₀ - 1).choose ℓ₀ := by
          rw [Sym.card_sym_eq_choose, Sym.card_sym_eq_choose]
          simp
      _ = monomialCountExact n k₀ * monomialCountLe n₀ ℓ₀ := by
          unfold monomialCountExact monomialCountLe
          congr 2; omega
  · rw [shiftDerivSpace, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨m, α, hm, rfl⟩, rfl⟩
    change aeval L (m * iteratedPDeriv α (∏ i ∈ S, Q i)) ∈ Submodule.span K (spanSet : Set _)
    rw [map_mul, iteratedPDeriv_eq_multisetPDeriv]
    let s₁ : Sym (Fin n) k₀ := ⟨(Finset.univ : Finset (Fin k₀)).val.map α, by simp⟩
    have hdeg_aeval : (aeval L m).totalDegree ≤ ℓ₀ := totalDegree_aeval_le_of_affine hL hm
    rw [MvPolynomial.as_sum (aeval L m), Finset.sum_mul]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [MvPolynomial.monomial_eq, mul_assoc, ← smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    have hd_sum : d.sum (fun _ v => v) ≤ ℓ₀ :=
      (Finset.le_sup (f := fun s : Fin n₀ →₀ ℕ => s.sum fun _ v => v) hd).trans hdeg_aeval
    let ms_some : Multiset (Option (Fin n₀)) :=
      d.support.val.bind fun j => Multiset.replicate (d j) (some j)
    have hms_card : ms_some.card = d.sum (fun _ v => v) := by
      simp only [ms_some, Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
      exact rfl
    let s₂ : Sym (Option (Fin n₀)) ℓ₀ :=
      ⟨ms_some + Multiset.replicate (ℓ₀ - d.sum fun _ v => v) none, by
        rw [Multiset.card_add, hms_card, Multiset.card_replicate]; omega⟩
    have hmon_eq : monOf s₂ = Finsupp.prod d fun j e => (X j : MvPolynomial (Fin n₀) K) ^ e := by
      dsimp only [monOf, s₂]
      rw [Multiset.filterMap_add]
      have hnone : Multiset.filterMap id
          (Multiset.replicate (ℓ₀ - d.sum fun _ v => v) (none : Option (Fin n₀))) = 0 := by
        induction (ℓ₀ - d.sum fun _ v => v) with
        | zero => simp
        | succ r ih => simp [Multiset.replicate_succ, ih]
      rw [hnone, add_zero]
      have hfm : Multiset.filterMap id ms_some =
          d.support.val.bind fun j => Multiset.replicate (d j) j := by
        dsimp only [ms_some]
        rw [Multiset.filterMap_bind]
        congr 1
        funext j
        induction (d j) with
        | zero => simp
        | succ r ih => simp [Multiset.replicate_succ, ih]
      rw [hfm, Multiset.map_bind, Multiset.prod_bind]
      simp only [Multiset.map_replicate, Multiset.prod_replicate]
      rfl
    have hmem : monOf s₂ * derOf s₁ ∈ (spanSet : Set (MvPolynomial (Fin n₀) K)) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(s₁, s₂), Finset.mem_univ _, rfl⟩)
    rw [← hmon_eq]
    exact Submodule.subset_span hmem

/-- Dimension bound for `π_L(shiftDerivSpace Q S k₀ ℓ₀)`: at most `M(n, k₀) * M_≤(n₀, ℓ₀)`. -/
theorem finrank_map_shiftDerivSpace_le {K : Type*} [Field K] {n n₀ t : ℕ}
    (Q : Fin t → MvPolynomial (Fin n) K) (S : Finset (Fin t)) (k₀ ℓ₀ : ℕ)
    (L : Fin n → MvPolynomial (Fin n₀) K) (hL : IsAffineMap L) :
    Module.finrank K (Submodule.map (aeval L).toLinearMap (shiftDerivSpace Q S k₀ ℓ₀)) ≤
      monomialCountExact n k₀ * monomialCountLe n₀ ℓ₀ := by
  obtain ⟨spanSet, hcard, hsub⟩ := map_shiftDerivSpace_le_span Q S k₀ ℓ₀ L hL
  let g : (spanSet → K) →ₗ[K] MvPolynomial (Fin n₀) K :=
    Fintype.linearCombination K fun x : spanSet => (x : MvPolynomial (Fin n₀) K)
  have hrg : LinearMap.range g = Submodule.span K (spanSet : Set (MvPolynomial (Fin n₀) K)) := by
    rw [Fintype.range_linearCombination]
    congr 1
    ext x; simp
  have hfin : Module.Finite K (Submodule.span K (spanSet : Set (MvPolynomial (Fin n₀) K))) := by
    rw [← hrg]; exact LinearMap.finiteDimensional_range g
  have hle1 : Module.finrank K (Submodule.map (aeval L).toLinearMap (shiftDerivSpace Q S k₀ ℓ₀)) ≤
      Module.finrank K (Submodule.span K (spanSet : Set (MvPolynomial (Fin n₀) K))) :=
    Submodule.finrank_mono hsub
  have hle2 : Module.finrank K (Submodule.span K (spanSet : Set (MvPolynomial (Fin n₀) K))) ≤
      spanSet.card := by
    rw [← hrg]
    exact (LinearMap.finrank_range_le g).trans_eq (by rw [Module.finrank_pi, Fintype.card_coe])
  exact (hle1.trans hle2).trans hcard

/-- APP upper bound for products of non-constant homogeneous polynomials:
for non-constant homogeneous `Q_1, ..., Q_t` of degrees `d_1, ..., d_t` summing to `d = ∑ d_i`,
and `k < d`, `n₀ ≤ n`, `APP_{k, n₀}(∏ Q_i) ≤ 2^t * d^2 * B` where `B` upper-bounds
`M(n, k₀) * M_≤(n₀, ℓ₀)` over all `k₀ + (k / (d - k)) ℓ₀ ≤ k - residue_k(d)`. -/
theorem appMeasure_prod_homogeneous_le {K : Type*} [Field K] {n t : ℕ}
    (Q : Fin t → MvPolynomial (Fin n) K) (d : Fin t → ℕ)
    (hpos : ∀ i, 1 ≤ d i) (hhom : ∀ i, (Q i).IsHomogeneous (d i))
    {k n₀ B : ℕ} (hkd : k < ∑ i, d i)
    (hB : ∀ k₀ ℓ₀ : ℕ,
      (k₀ : ℝ) + (k : ℝ) / (((∑ i, d i : ℕ) : ℝ) - (k : ℝ)) * (ℓ₀ : ℝ) ≤
        (k : ℝ) - residue k d →
      monomialCountExact n k₀ * monomialCountLe n₀ ℓ₀ ≤ B) :
    appMeasure k n₀ (∏ i : Fin t, Q i) ≤ 2 ^ t * (∑ i, d i) ^ 2 * B := by
  classical
  set D : ℕ := ∑ i : Fin t, d i with hD_def
  refine appMeasure_le_of_forall fun L hL => ?_
  have hstruct := partialDerivatives_prod_homogeneous_le Q d hpos hhom hkd
  let idxSet : Finset (Finset (Fin t) × Fin D × Fin D) :=
    Finset.univ.filter fun x =>
      x.1.Nonempty ∧
        (x.2.1 : ℝ) + (k : ℝ) / ((D : ℝ) - (k : ℝ)) * (x.2.2 : ℝ) ≤ (k : ℝ) - residue k d
  let M : Finset (Fin t) × Fin D × Fin D → Submodule K (MvPolynomial (Fin n₀) K) :=
    fun x => Submodule.map (aeval L).toLinearMap (shiftDerivSpace Q x.1 x.2.1 x.2.2)
  have hmap_sub : appSubspace k L (∏ i : Fin t, Q i) ≤ idxSet.sup M := by
    rw [appSubspace]
    refine (Submodule.map_mono hstruct).trans ?_
    simp only [Submodule.map_iSup]
    refine iSup_le fun S => iSup_le fun hSne => iSup_le fun k₀ => iSup_le fun ℓ₀ =>
      iSup_le fun hineq =>
      Finset.le_sup (f := M) (b := (S, k₀, ℓ₀))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hineq⟩)
  have hfd : ∀ x ∈ idxSet, Module.Finite K (M x) := by
    intro x _
    obtain ⟨spanSet, _, hsub_sp⟩ := map_shiftDerivSpace_le_span Q x.1 x.2.1 x.2.2 L hL
    have : Module.Finite K (Submodule.span K (spanSet : Set (MvPolynomial (Fin n₀) K))) :=
      FiniteDimensional.span_of_finite K spanSet.finite_toSet
    exact Submodule.finiteDimensional_of_le hsub_sp
  have hsup_le : ∀ (A : Finset (Finset (Fin t) × Fin D × Fin D)),
      (∀ x ∈ A, Module.Finite K (M x)) →
      Module.Finite K ↥(A.sup M) ∧
        Module.finrank K ↥(A.sup M) ≤ ∑ x ∈ A, Module.finrank K (M x) := by
    intro A
    induction A using Finset.induction with
    | empty => intro _; rw [Finset.sup_empty, Finset.sum_empty]; exact ⟨inferInstance, by simp⟩
    | insert a A ha ih =>
      intro hA
      have ha_fd := hA a (Finset.mem_insert_self a A)
      obtain ⟨hA_fd, hA_le⟩ := ih fun x hx => hA x (Finset.mem_insert_of_mem hx)
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact ⟨inferInstance, (finrank_sup_le_add _ _).trans (Nat.add_le_add_left hA_le _)⟩
  obtain ⟨hsup_fd, hsup_fin⟩ := hsup_le idxSet hfd
  calc Module.finrank K (appSubspace k L (∏ i : Fin t, Q i))
      ≤ Module.finrank K ↥(idxSet.sup M) := Submodule.finrank_mono hmap_sub
    _ ≤ ∑ x ∈ idxSet, Module.finrank K (M x) := hsup_fin
    _ ≤ ∑ x ∈ idxSet, B :=
        Finset.sum_le_sum fun x hx =>
          (finrank_map_shiftDerivSpace_le Q x.1 x.2.1 x.2.2 L hL).trans
            (hB x.2.1 x.2.2 (Finset.mem_filter.mp hx).2.2)
    _ = idxSet.card * B := by simp
    _ ≤ (2 ^ t * D ^ 2) * B := by
        refine Nat.mul_le_mul_right B ?_
        calc idxSet.card
            ≤ (Finset.univ : Finset (Finset (Fin t) × Fin D × Fin D)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ t * (D * D) := by simp [Fintype.card_prod]
          _ = 2 ^ t * D ^ 2 := by ring

end CslibFrontier.Computability.Circuit.Arithmetic
