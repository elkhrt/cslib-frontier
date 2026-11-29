module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balanced Prime-Coprime Decompositions of Even Integers

For every sufficiently large natural number `k ≥ 2 ^ 100`, there exist five pairwise distinct
odd primes `p : Fin 5 → ℕ` not dividing `2 * k`, complementary four-fold products
`r i = ∏ j ≠ i, p j`, and positive integer multiplicities `z : Fin 5 → ℕ` such that:

1. `∑ i : Fin 5, z i * r i = 2 * k`,
2. `2 ≤ r i` and `(r i : ℝ) ≤ (Real.logb 2 k) ^ 8` for every `i : Fin 5`,
3. `∑ i : Fin 5, |(z i * r i : ℝ) - 2 * k / 5| ≤ 10 * (Real.logb 2 k) ^ 10`,
4. any four of the products `r i` share a common prime divisor (`p m`) not dividing `2 * k`,
5. `∑ i ∈ S, 2 * (z i * r i) > 2 * k` for every 3-element subset `S ⊆ Fin 5`, and
6. `∑ i : Fin 5, z i ≥ 2 * k / (Real.logb 2 k) ^ 8`.

The proof combines Chebyshev's prime-counting lower bound with a greedy balance adjustment
on the residue classes modulo `r i`.
-/

public section

namespace CslibFrontier

open Finset

/-- A balanced prime-coprime decomposition of `2 * k` into five terms `∑ i, z i * r i = 2 * k`,
with pairwise-coprime five-prime products. -/
structure BalancedPrimeDecomp (k : ℕ) where
  /-- Five pairwise distinct odd primes not dividing `2 * k`. -/
  p : Fin 5 → ℕ
  /-- The products `r i = ∏ j ≠ i, p j`. -/
  r : Fin 5 → ℕ
  /-- Positive integer multiplicities `z i`. -/
  z : Fin 5 → ℕ
  /-- Each `p i` is prime. -/
  p_prime : ∀ i, (p i).Prime
  /-- The five primes are pairwise distinct. -/
  p_injective : Function.Injective p
  /-- None of the five primes divides `2 * k`. -/
  p_not_dvd_two_mul : ∀ i, ¬(p i ∣ 2 * k)
  /-- Each `p i` is bounded by `(log₂ k)²`. -/
  p_le_logb_sq : ∀ i, (p i : ℝ) ≤ (Real.logb 2 k) ^ 2
  /-- Formula `r i = ∏ j ≠ i, p j`. -/
  r_eq_prod : ∀ i, r i = ∏ j ∈ Finset.univ.erase i, p j
  /-- Each `r i` is at least `2`. -/
  two_le_r : ∀ i, 2 ≤ r i
  /-- Each `r i` is bounded by `(log₂ k)⁸`. -/
  r_le_logb_pow : ∀ i, (r i : ℝ) ≤ (Real.logb 2 k) ^ 8
  /-- Each `z i` is positive. -/
  z_pos : ∀ i, 0 < z i
  /-- Exact sum identity `∑ i, z i * r i = 2 * k`. -/
  sum_eq : ∑ i : Fin 5, z i * r i = 2 * k
  /-- Tight balance bound `∑ i, |z i * r i - 2k / 5| ≤ 10 * (log₂ k)^10`. -/
  balance_bound :
    ∑ i : Fin 5, |((z i * r i : ℕ) : ℝ) - 2 * (k : ℝ) / 5| ≤ 10 * (Real.logb 2 k) ^ 10
  /-- Any three groups doubled strictly exceed `2 * k` exceeds `2 * k`. -/
  three_group_gt : ∀ S : Finset (Fin 5), S.card = 3 → 2 * k < ∑ i ∈ S, 2 * (z i * r i)

namespace BalancedPrimeDecomp

/-- None of the five primes divides `k`. -/
theorem p_not_dvd {k : ℕ} (d : BalancedPrimeDecomp k) (i : Fin 5) : ¬(d.p i ∣ k) :=
  fun h ↦ d.p_not_dvd_two_mul i (dvd_mul_of_dvd_right h 2)

/-- Any four of the `r i`'s (those with `i ≠ m`) share the common prime factor `p m`, which does
not divide `2 * k` (or `k`). -/
theorem common_prime_of_ne {k : ℕ} (d : BalancedPrimeDecomp k) (m : Fin 5) :
    (d.p m).Prime ∧ ¬(d.p m ∣ 2 * k) ∧ ¬(d.p m ∣ k) ∧ ∀ i : Fin 5, i ≠ m → d.p m ∣ d.r i := by
  refine ⟨d.p_prime m, d.p_not_dvd_two_mul m, d.p_not_dvd m, fun i hi ↦ ?_⟩
  rw [d.r_eq_prod i]
  exact Finset.dvd_prod_of_mem d.p (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ m⟩)

/-- The total number of partitions `k' = ∑ i, z i` satisfies `k' ≥ 2k / (log₂ k)⁸`. -/
theorem sum_z_ge {k : ℕ} (hk : 2 ≤ k) (d : BalancedPrimeDecomp k) :
    2 * (k : ℝ) / (Real.logb 2 k) ^ 8 ≤ ((∑ i : Fin 5, d.z i : ℕ) : ℝ) := by
  have hlog : 0 < Real.logb 2 k := by
    rw [Real.logb]
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
      (Real.log_pos (by norm_num))
  rw [div_le_iff₀ (pow_pos hlog 8)]
  have hsum : (2 * (k : ℝ)) = ∑ i : Fin 5, (d.z i : ℝ) * (d.r i : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) d.sum_eq
    push_cast at h
    linarith
  rw [hsum, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (d.r_le_logb_pow i) (Nat.cast_nonneg _)

end BalancedPrimeDecomp

/-! ### Helper arithmetic and prime-counting bounds -/

private theorem fifty_mul_pow_ten_lt_two_pow : ∀ L : ℕ, 100 ≤ L → 50 * L ^ 10 < 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hstep : (m + 1) ^ 10 ≤ 2 * m ^ 10 := by
      have h101 : 100 * (m + 1) ≤ 101 * m := by omega
      have hpow : (100 * (m + 1)) ^ 10 ≤ (101 * m) ^ 10 := Nat.pow_le_pow_left h101 10
      rw [mul_pow, mul_pow] at hpow
      have hnum : 101 ^ 10 ≤ 2 * 100 ^ 10 := by norm_num
      have hmul : 100 ^ 10 * (m + 1) ^ 10 ≤ 100 ^ 10 * (2 * m ^ 10) := by
        calc 100 ^ 10 * (m + 1) ^ 10 ≤ 101 ^ 10 * m ^ 10 := hpow
          _ ≤ (2 * 100 ^ 10) * m ^ 10 := Nat.mul_le_mul_right _ hnum
          _ = 100 ^ 10 * (2 * m ^ 10) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    calc 50 * (m + 1) ^ 10 ≤ 50 * (2 * m ^ 10) := Nat.mul_le_mul_left 50 hstep
      _ = 2 * (50 * m ^ 10) := by ring
      _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih Nat.two_pos
      _ = 2 ^ (m + 1) := by rw [pow_succ']

private theorem card_primeFactors_le_log_add_one (n : ℕ) (hn : 0 < n) :
    n.primeFactors.card ≤ Nat.log 2 n + 1 := by
  have hprod_le : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card
        = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hlt : 2 ^ n.primeFactors.card < 2 ^ (Nat.log 2 n + 1) :=
    lt_of_le_of_lt hprod_le (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  exact Nat.le_of_lt_succ (Nat.lt_succ_of_lt ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hlt))

private theorem log_nat_le_linear (L : ℕ) (hL : 100 ≤ L) :
    2 * Real.log (L : ℝ) ≤ (L : ℝ) / 10 := by
  have hLpos : (0 : ℝ) < L := by positivity
  have hL100 : (100 : ℝ) ≤ L := by exact_mod_cast hL
  have hdiv : Real.log ((L : ℝ) / 100) ≤ (L : ℝ) / 100 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h100 : Real.log (100 : ℝ) ≤ 5 := by
    have h64 : (100 : ℝ) = (2 : ℝ) ^ 6 * ((100 : ℝ) / 64) := by norm_num
    rw [h64, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hfrac : Real.log ((100 : ℝ) / 64) ≤ (100 : ℝ) / 64 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    push_cast
    linarith
  have hlogL : Real.log (L : ℝ) = Real.log ((L : ℝ) / 100) + Real.log (100 : ℝ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  linarith

private theorem exists_five_odd_primes_not_dvd (k : ℕ) (hk : 2 ^ 100 ≤ k) :
    ∃ p : Fin 5 → ℕ, (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i, ¬(p i ∣ 2 * k)) ∧ ∀ i, p i ≤ (Nat.log 2 k) ^ 2 := by
  set L := Nat.log 2 k
  have hL : 100 ≤ L := Nat.le_log_of_pow_le Nat.one_lt_two hk
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  have hpi := Chebyshev.pi_ge_of_four_le hL2
  have hlog_sq_pos : 0 < Real.log ((L ^ 2 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by nlinarith : 1 < L ^ 2))
  have hlog_sq_eq : Real.log ((L ^ 2 : ℕ) : ℝ) = 2 * Real.log (L : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    rfl
  have hpi_ge : (L + 7 : ℝ) ≤ (Nat.primeCounting (L ^ 2) : ℝ) := by
    have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlin := log_nat_le_linear L hL
    have hLr : (100 : ℝ) ≤ L := by exact_mod_cast hL
    have hnum : (L + 7 : ℝ) * Real.log ((L ^ 2 : ℕ) : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) * Real.log 2 := by
      rw [hlog_sq_eq, Nat.cast_pow]
      have h1 : (L + 7 : ℝ) * (2 * Real.log (L : ℝ)) ≤ (L + 7 : ℝ) * ((L : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      have h2 : (L + 7 : ℝ) * ((L : ℝ) / 10) ≤ (L : ℝ) ^ 2 * 0.69 := by nlinarith
      have h3 : (L : ℝ) ^ 2 * 0.69 ≤ (L : ℝ) ^ 2 * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (by positivity)
      linarith
    exact ((le_div_iff₀ hlog_sq_pos).mpr hnum).trans hpi
  have hpi_nat : L + 7 ≤ Nat.primeCounting (L ^ 2) := by exact_mod_cast hpi_ge
  have h2k_pos : 0 < 2 * k := by omega
  have hlog2k : Nat.log 2 (2 * k) = L + 1 := by
    simpa [L, Nat.mul_comm] using Nat.log_mul_base Nat.one_lt_two (by omega : k ≠ 0)
  have hpf_le : (2 * k).primeFactors.card ≤ L + 2 := by
    have h := card_primeFactors_le_log_add_one (2 * k) h2k_pos
    omega
  set S : Finset ℕ := Nat.primesLE (L ^ 2) \ (2 * k).primeFactors
  have hScard : 5 ≤ S.card := by
    have hcard_le : (Nat.primesLE (L ^ 2)).card ≤ S.card + (2 * k).primeFactors.card := by
      have h1 := Finset.card_sdiff_add_card_inter (Nat.primesLE (L ^ 2)) (2 * k).primeFactors
      change S.card + (Nat.primesLE (L ^ 2) ∩ (2 * k).primeFactors).card =
        (Nat.primesLE (L ^ 2)).card at h1
      have hinter : (Nat.primesLE (L ^ 2) ∩ (2 * k).primeFactors).card ≤
          (2 * k).primeFactors.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hprimes_card : (Nat.primesLE (L ^ 2)).card = Nat.primeCounting (L ^ 2) :=
      Nat.primesLE_card_eq_primeCounting (L ^ 2)
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  let e := T.equivFinOfCardEq hTcard
  refine ⟨fun i ↦ (e.symm i).val, ?_, ?_, ?_, ?_⟩
  · intro i
    have hm : (e.symm i).val ∈ S := hTS (e.symm i).property
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hm).1).2
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro i hdvd
    have hm : (e.symm i).val ∈ S := hTS (e.symm i).property
    have hprime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hm).1).2
    have hnotmem := (Finset.mem_sdiff.mp hm).2
    exact hnotmem (Nat.mem_primeFactors.mpr ⟨hprime, hdvd, h2k_pos.ne'⟩)
  · intro i
    have hm : (e.symm i).val ∈ S := hTS (e.symm i).property
    exact (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hm).1).1

private theorem exists_int_linear_comb_one (r : Fin 5 → ℕ)
    (hcop : ∀ q : ℕ, q.Prime → ¬(∀ i : Fin 5, q ∣ r i)) :
    ∃ y : Fin 5 → ℤ, ∑ i : Fin 5, y i * (r i : ℤ) = 1 := by
  let g1 := Nat.gcd (r 0) (r 1)
  let g2 := Nat.gcd g1 (r 2)
  let g3 := Nat.gcd g2 (r 3)
  let g4 := Nat.gcd g3 (r 4)
  have hg4 : g4 = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
    apply hcop q hq
    intro i
    fin_cases i
    · exact hqdvd.trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))))
    · exact hqdvd.trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))))
    · exact hqdvd.trans ((Nat.gcd_dvd_left _ _).trans ((Nat.gcd_dvd_left _ _).trans
        (Nat.gcd_dvd_right _ _)))
    · exact hqdvd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    · exact hqdvd.trans (Nat.gcd_dvd_right _ _)
  have h1 : (g1 : ℤ) = r 0 * Nat.gcdA (r 0) (r 1) + r 1 * Nat.gcdB (r 0) (r 1) :=
    Nat.gcd_eq_gcd_ab (r 0) (r 1)
  have h2 : (g2 : ℤ) = g1 * Nat.gcdA g1 (r 2) + r 2 * Nat.gcdB g1 (r 2) :=
    Nat.gcd_eq_gcd_ab g1 (r 2)
  have h3 : (g3 : ℤ) = g2 * Nat.gcdA g2 (r 3) + r 3 * Nat.gcdB g2 (r 3) :=
    Nat.gcd_eq_gcd_ab g2 (r 3)
  have h4 : (g4 : ℤ) = g3 * Nat.gcdA g3 (r 4) + r 4 * Nat.gcdB g3 (r 4) :=
    Nat.gcd_eq_gcd_ab g3 (r 4)
  set a1 := Nat.gcdA (r 0) (r 1)
  set b1 := Nat.gcdB (r 0) (r 1)
  set a2 := Nat.gcdA g1 (r 2)
  set b2 := Nat.gcdB g1 (r 2)
  set a3 := Nat.gcdA g2 (r 3)
  set b3 := Nat.gcdB g2 (r 3)
  set a4 := Nat.gcdA g3 (r 4)
  set b4 := Nat.gcdB g3 (r 4)
  refine ⟨![a1 * a2 * a3 * a4, b1 * a2 * a3 * a4, b2 * a3 * a4, b3 * a4, b4], ?_⟩
  rw [Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h4' : (1 : ℤ) = g3 * a4 + r 4 * b4 := by
    rw [hg4] at h4
    exact_mod_cast h4
  calc a1 * a2 * a3 * a4 * (r 0 : ℤ) + b1 * a2 * a3 * a4 * (r 1 : ℤ) +
        b2 * a3 * a4 * (r 2 : ℤ) + b3 * a4 * (r 3 : ℤ) + b4 * (r 4 : ℤ)
      = (g3 : ℤ) * a4 + (r 4 : ℤ) * b4 := by rw [h3, h2, h1]; ring
    _ = 1 := h4'.symm

private theorem exists_balanced_int_sol (k : ℕ) (p r : Fin 5 → ℕ)
    (hp_pos : ∀ i, 0 < p i)
    (hr_prod : ∀ i, p i * r i = ∏ j : Fin 5, p j)
    (hex : ∃ z : Fin 5 → ℤ, ∑ i : Fin 5, z i * (r i : ℤ) = 2 * (k : ℤ)) :
    ∃ z : Fin 5 → ℤ, ∑ i : Fin 5, z i * (r i : ℤ) = 2 * (k : ℤ) ∧
      ∑ i : Fin 5, (5 * z i * (r i : ℤ) - 2 * (k : ℤ)).natAbs ≤ 50 * ∏ j : Fin 5, p j := by
  classical
  set P : ℕ := ∏ j : Fin 5, p j
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ hp_pos j
  let score (z : Fin 5 → ℤ) : ℕ :=
    ∑ i : Fin 5, (5 * z i * (r i : ℤ) - 2 * (k : ℤ)).natAbs
  let good : ℕ → Prop := fun m ↦
    ∃ z : Fin 5 → ℤ, ∑ i : Fin 5, z i * (r i : ℤ) = 2 * (k : ℤ) ∧ score z = m
  have hgood : ∃ m, good m := by
    obtain ⟨z₀, hz₀⟩ := hex
    exact ⟨score z₀, z₀, hz₀, rfl⟩
  let mMin := Nat.find hgood
  obtain ⟨z, hz_sum, hz_score⟩ := Nat.find_spec hgood
  refine ⟨z, hz_sum, ?_⟩
  by_contra hgt
  push Not at hgt
  let d : Fin 5 → ℤ := fun i ↦ 5 * z i * (r i : ℤ) - 2 * (k : ℤ)
  have hd_sum : ∑ i : Fin 5, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hmul : ∑ i : Fin 5, 5 * z i * (r i : ℤ) = 5 * ∑ i : Fin 5, z i * (r i : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, hz_sum]
    ring
  have hpos_sum_eq :
      2 * (∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), d i) =
        ∑ i : Fin 5, (d i).natAbs := by
    have hsplit_d :
        ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), d i +
          ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i)), d i = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not, hd_sum]
    have hsplit_abs :
        ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), (d i).natAbs +
          ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i)), (d i).natAbs =
          ∑ i : Fin 5, (d i).natAbs :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hpos_part :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), ((d i).natAbs : ℤ)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), d i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hdi : 0 < d i := (Finset.mem_filter.mp hi).2
        exact Int.natAbs_of_nonneg hdi.le
    have hneg_part :
        (∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i)), ((d i).natAbs : ℤ)) =
          -(∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i)), d i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        have hdi : d i ≤ 0 := not_lt.mp (Finset.mem_filter.mp hi).2
        omega
    have hcast := congrArg (Nat.cast (R := ℤ)) hsplit_abs
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hcast
    rw [hpos_part, hneg_part] at hcast
    linarith
  have hsum_gt : (50 * (P : ℤ)) < ((∑ i : Fin 5, (d i).natAbs : ℕ) : ℤ) := by
    exact_mod_cast hgt
  have hpos_gt : (25 * (P : ℤ)) < ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), d i := by
    linarith
  have hneg_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i)), d i < -(25 * (P : ℤ)) := by
    have hsplit_d :
        ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), d i +
          ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i)), d i = 0 := by
      rw [Finset.sum_filter_add_sum_filter_not, hd_sum]
    linarith
  have hex_pos : ∃ j : Fin 5, 5 * (P : ℤ) < d j := by
    by_contra hall
    push Not at hall
    have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), d i ≤ 25 * (P : ℤ) := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), d i
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i), (5 * (P : ℤ)) :=
            Finset.sum_le_sum fun i _ ↦ hall i
        _ = ((Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i)).card : ℤ) * (5 * (P : ℤ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 5 * (5 * (P : ℤ)) := by
            have hcard : (Finset.univ.filter (fun i : Fin 5 ↦ 0 < d i)).card ≤ 5 :=
              (Finset.card_filter_le _ _).trans (by simp)
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 25 * (P : ℤ) := by ring
    linarith
  have hex_neg : ∃ j' : Fin 5, d j' < -(5 * (P : ℤ)) := by
    by_contra hall
    push Not at hall
    have hge : -(25 * (P : ℤ)) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i)), d i := by
      calc -(25 * (P : ℤ)) = 5 * (-(5 * (P : ℤ))) := by ring
        _ ≤ ((Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i))).card : ℤ) * (-(5 * (P : ℤ))) := by
            have hcard : (Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i))).card ≤ 5 :=
              (Finset.card_filter_le _ _).trans (by simp)
            have hcard' : ((Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i))).card : ℤ) ≤ 5 := by
              exact_mod_cast hcard
            nlinarith
        _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i)), (-(5 * (P : ℤ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ ¬(0 < d i)), d i :=
            Finset.sum_le_sum fun i _ ↦ hall i
    linarith
  obtain ⟨j, hj⟩ := hex_pos
  obtain ⟨j', hj'⟩ := hex_neg
  have hne : j ≠ j' := fun h ↦ by subst h; linarith
  let z' : Fin 5 → ℤ := fun i ↦
    if i = j then z i - (p j : ℤ) else if i = j' then z i + (p j' : ℤ) else z i
  have hpr : ∀ i, (p i : ℤ) * (r i : ℤ) = (P : ℤ) := fun i ↦ by exact_mod_cast hr_prod i
  have hz'_sum : ∑ i : Fin 5, z' i * (r i : ℤ) = 2 * (k : ℤ) := by
    have hdiff : ∑ i : Fin 5, (z' i * (r i : ℤ) - z i * (r i : ℤ)) = 0 := by
      have hterm : ∀ i : Fin 5, z' i * (r i : ℤ) - z i * (r i : ℤ) =
          (if i = j then -(P : ℤ) else 0) + (if i = j' then (P : ℤ) else 0) := by
        intro i
        by_cases hij : i = j
        · subst hij
          simp only [z', ↓reduceIte, hne, add_zero]
          have := hpr i
          linarith
        · by_cases hij' : i = j'
          · subst hij'
            simp only [z', hij, ↓reduceIte, zero_add]
            have := hpr i
            linarith
          · simp [z', hij, hij']
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        neg_add_cancel]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
    rw [hdiff, hz_sum]
  have hscore_lt : score z' < score z := by
    have hle_i : ∀ i : Fin 5,
        (5 * z' i * (r i : ℤ) - 2 * (k : ℤ)).natAbs ≤
          (5 * z i * (r i : ℤ) - 2 * (k : ℤ)).natAbs := by
      intro i
      by_cases hij : i = j
      · subst hij
        change (5 * z' i * (r i : ℤ) - 2 * (k : ℤ)).natAbs ≤ (d i).natAbs
        have heq : 5 * z' i * (r i : ℤ) - 2 * (k : ℤ) = d i - 5 * (P : ℤ) := by
          simp only [z', d, ↓reduceIte]
          have := hpr i
          linarith
        rw [heq]
        omega
      · by_cases hij' : i = j'
        · subst hij'
          change (5 * z' i * (r i : ℤ) - 2 * (k : ℤ)).natAbs ≤ (d i).natAbs
          have heq : 5 * z' i * (r i : ℤ) - 2 * (k : ℤ) = d i + 5 * (P : ℤ) := by
            simp only [z', d, hij, ↓reduceIte]
            have := hpr i
            linarith
          rw [heq]
          omega
        · simp [z', hij, hij']
    have hlt_j :
        (5 * z' j * (r j : ℤ) - 2 * (k : ℤ)).natAbs <
          (5 * z j * (r j : ℤ) - 2 * (k : ℤ)).natAbs := by
      change (5 * z' j * (r j : ℤ) - 2 * (k : ℤ)).natAbs < (d j).natAbs
      have heq : 5 * z' j * (r j : ℤ) - 2 * (k : ℤ) = d j - 5 * (P : ℤ) := by
        simp only [z', d, ↓reduceIte]
        have := hpr j
        linarith
      rw [heq]
      omega
    exact Finset.sum_lt_sum (fun i _ ↦ hle_i i) ⟨j, Finset.mem_univ j, hlt_j⟩
  exact Nat.find_min hgood (hz_score ▸ hscore_lt) ⟨z', hz'_sum, rfl⟩

/-- There exists an explicit threshold `k⋆ = 2 ^ 100` such that every `k ≥ k⋆` admits a
`BalancedPrimeDecomp k` writing `2 * k = ∑ i : Fin 5, z i * r i` with positive `z i`,
`r i ≤ (log₂ k)⁸`, `∑ |z i * r i - 2k / 5| ≤ 10 * (log₂ k)¹⁰`, and any four `r i`'s sharing a
common prime factor not dividing `2 * k` (hence not dividing `k`). -/
theorem exists_balancedPrimeDecomp :
    ∃ kStar : ℕ, 2 ≤ kStar ∧ ∀ k : ℕ, kStar ≤ k → Nonempty (BalancedPrimeDecomp k) := by
  refine ⟨2 ^ 100, by norm_num, fun k hk ↦ ?_⟩
  set L := Nat.log 2 k
  have hL : 100 ≤ L := Nat.le_log_of_pow_le Nat.one_lt_two hk
  have hL_le_logb : (L : ℝ) ≤ Real.logb 2 k := by
    have hpow : (2 : ℝ) ^ L ≤ (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  obtain ⟨p, hp_prime, hp_inj, hp_ndvd, hp_le⟩ := exists_five_odd_primes_not_dvd k hk
  let r : Fin 5 → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, p j
  let P : ℕ := ∏ j : Fin 5, p j
  have hr_prod : ∀ i, p i * r i = P := fun i ↦
    Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)
  have hdvd_prod : ∀ {q : ℕ} (hq : q.Prime) (S : Finset (Fin 5)),
      q ∣ ∏ j ∈ S, p j → ∃ j ∈ S, q ∣ p j := by
    intro q hq S
    induction S using Finset.cons_induction with
    | empty =>
      intro h
      rw [Finset.prod_empty] at h
      exact absurd h hq.not_dvd_one
    | cons a s ha ih =>
      intro h
      rw [Finset.prod_cons] at h
      rcases hq.dvd_mul.mp h with hqa | hqs
      · exact ⟨a, Finset.mem_cons_self a s, hqa⟩
      · obtain ⟨j, hj, hqj⟩ := ih hqs
        exact ⟨j, Finset.mem_cons_of_mem hj, hqj⟩
  have hcop : ∀ q : ℕ, q.Prime → ¬(∀ i : Fin 5, q ∣ r i) := by
    intro q hq hall
    obtain ⟨j₀, _, hqj₀⟩ := hdvd_prod hq (Finset.univ.erase (0 : Fin 5)) (hall 0)
    have hq_eq : q = p j₀ := (Nat.prime_dvd_prime_iff_eq hq (hp_prime j₀)).mp hqj₀
    subst hq_eq
    obtain ⟨j₁, hj₁, hjj⟩ := hdvd_prod (hp_prime j₀) (Finset.univ.erase j₀) (hall j₀)
    have heq := hp_inj ((Nat.prime_dvd_prime_iff_eq (hp_prime j₀) (hp_prime j₁)).mp hjj)
    exact (Finset.mem_erase.mp hj₁).1 heq.symm
  obtain ⟨y, hy⟩ := exists_int_linear_comb_one r hcop
  have hex : ∃ z : Fin 5 → ℤ, ∑ i : Fin 5, z i * (r i : ℤ) = 2 * (k : ℤ) := by
    refine ⟨fun i ↦ 2 * (k : ℤ) * y i, ?_⟩
    calc ∑ i : Fin 5, 2 * (k : ℤ) * y i * (r i : ℤ)
        = 2 * (k : ℤ) * ∑ i : Fin 5, y i * (r i : ℤ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 * (k : ℤ) := by rw [hy, mul_one]
  obtain ⟨zInt, hz_sum, hz_bal⟩ :=
    exists_balanced_int_sol k p r (fun i ↦ (hp_prime i).pos) hr_prod hex
  have hP_le : P ≤ L ^ 10 := by
    calc P = ∏ j : Fin 5, p j := rfl
      _ ≤ ∏ _j : Fin 5, L ^ 2 := Finset.prod_le_prod fun j _ ↦ hp_le j
      _ = (L ^ 2) ^ 5 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = L ^ 10 := by ring
  have h50P_lt_k : 50 * P < k := by
    calc 50 * P ≤ 50 * L ^ 10 := Nat.mul_le_mul_left 50 hP_le
      _ < 2 ^ L := fifty_mul_pow_ten_lt_two_pow L hL
      _ ≤ k := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hr_two : ∀ i, 2 ≤ r i := by
    intro i
    have hne : (Finset.univ.erase i : Finset (Fin 5)).Nonempty := by
      have hcard : (Finset.univ.erase i : Finset (Fin 5)).card = 4 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨j, hj⟩ := hne
    calc 2 ≤ p j := (hp_prime j).two_le
      _ ≤ r i := Nat.le_of_dvd (Finset.prod_pos fun t _ ↦ (hp_prime t).pos)
          (Finset.dvd_prod_of_mem p hj)
  have hz_pos_int : ∀ i, 0 < zInt i := by
    intro i
    have hle_i : (5 * zInt i * (r i : ℤ) - 2 * (k : ℤ)).natAbs ≤ 50 * P :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hz_bal
    have hgt0 : (0 : ℤ) < 5 * zInt i * (r i : ℤ) := by omega
    have hr_pos : (0 : ℤ) < r i := by exact_mod_cast (by have := hr_two i; omega : 0 < r i)
    nlinarith
  let zNat : Fin 5 → ℕ := fun i ↦ (zInt i).toNat
  have hz_coe : ∀ i, (zNat i : ℤ) = zInt i := fun i ↦ Int.toNat_of_nonneg (hz_pos_int i).le
  have hsum_nat : ∑ i : Fin 5, zNat i * r i = 2 * k := by
    have hcast : ((∑ i : Fin 5, zNat i * r i : ℕ) : ℤ) = (2 * k : ℤ) := by
      push_cast
      simp only [hz_coe]
      exact hz_sum
    exact_mod_cast hcast
  have hbal_real :
      ∑ i : Fin 5, |((zNat i * r i : ℕ) : ℝ) - 2 * (k : ℝ) / 5| ≤ 10 * (Real.logb 2 k) ^ 10 := by
    have hterm : ∀ i : Fin 5,
        |((zNat i * r i : ℕ) : ℝ) - 2 * (k : ℝ) / 5| =
          ((5 * zInt i * (r i : ℤ) - 2 * (k : ℤ)).natAbs : ℝ) / 5 := by
      intro i
      have habs : (((5 * zInt i * (r i : ℤ) - 2 * (k : ℤ)).natAbs : ℕ) : ℝ) =
          |(5 * (zNat i : ℝ) * (r i : ℝ) - 2 * (k : ℝ))| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
        rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, ← hz_coe i]
        push_cast
        rfl
      rw [habs]
      have : ((zNat i * r i : ℕ) : ℝ) - 2 * (k : ℝ) / 5 =
          (5 * (zNat i : ℝ) * (r i : ℝ) - 2 * (k : ℝ)) / 5 := by push_cast; ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    simp only [hterm, ← Finset.sum_div]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
    have hbal_r : (∑ i : Fin 5, ((5 * zInt i * (r i : ℤ) - 2 * (k : ℤ)).natAbs : ℝ)) ≤
        50 * (P : ℝ) := by
      exact_mod_cast hz_bal
    have hP_r : (P : ℝ) ≤ (Real.logb 2 k) ^ 10 := by
      have h1 : (P : ℝ) ≤ (L : ℝ) ^ 10 := by exact_mod_cast hP_le
      have h2 : (L : ℝ) ^ 10 ≤ (Real.logb 2 k) ^ 10 :=
        pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le_logb 10
      linarith
    linarith
  have hthree : ∀ S : Finset (Fin 5), S.card = 3 → 2 * k < ∑ i ∈ S, 2 * (zNat i * r i) := by
    intro S hScard
    have hle_S : ∑ i ∈ S, (5 * zInt i * (r i : ℤ) - 2 * (k : ℤ)).natAbs ≤ 50 * P :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans hz_bal
    have hbound_S : (6 * (k : ℤ)) - 50 * (P : ℤ) ≤ ∑ i ∈ S, 5 * zInt i * (r i : ℤ) := by
      have h1 : ∑ i ∈ S, (2 * (k : ℤ) - 5 * zInt i * (r i : ℤ)) ≤
          ∑ i ∈ S, ((5 * zInt i * (r i : ℤ) - 2 * (k : ℤ)).natAbs : ℤ) :=
        Finset.sum_le_sum fun i _ ↦ by omega
      have h2 : ∑ i ∈ S, ((5 * zInt i * (r i : ℤ) - 2 * (k : ℤ)).natAbs : ℤ) ≤ 50 * (P : ℤ) := by
        exact_mod_cast hle_S
      rw [Finset.sum_sub_distrib, Finset.sum_const, hScard, nsmul_eq_mul] at h1
      push_cast at h1
      linarith
    have hmul5 : ∑ i ∈ S, 5 * zInt i * (r i : ℤ) = 5 * ∑ i ∈ S, ((zNat i * r i : ℕ) : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← hz_coe i]
        push_cast
        ring
    rw [hmul5] at hbound_S
    have hsum_eq : ∑ i ∈ S, 2 * (zNat i * r i) = 2 * ∑ i ∈ S, zNat i * r i := by
      rw [Finset.mul_sum]
    rw [hsum_eq]
    have h50P_z : (50 * (P : ℤ)) < (k : ℤ) := by exact_mod_cast h50P_lt_k
    have hsum_gt_z : (2 * (k : ℤ)) < 2 * (∑ i ∈ S, (zNat i * r i : ℕ) : ℤ) := by
      have : 5 * (k : ℤ) < 5 * ∑ i ∈ S, ((zNat i * r i : ℕ) : ℤ) := by linarith
      push_cast at this ⊢
      linarith
    exact_mod_cast hsum_gt_z
  refine ⟨⟨p, r, zNat, hp_prime, hp_inj, hp_ndvd, ?_, fun _ ↦ rfl, hr_two, ?_,
    fun i ↦ by have := hz_pos_int i; dsimp only [zNat]; omega, hsum_nat, hbal_real, hthree⟩⟩
  · intro i
    have h1 : (p i : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hp_le i
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le_logb 2)
  · intro i
    have hr_le : r i ≤ L ^ 8 := by
      calc r i = ∏ j ∈ Finset.univ.erase i, p j := rfl
        _ ≤ ∏ _j ∈ Finset.univ.erase i, L ^ 2 := Finset.prod_le_prod fun j _ ↦ hp_le j
        _ = (L ^ 2) ^ (Finset.univ.erase i : Finset (Fin 5)).card := Finset.prod_const _
        _ = (L ^ 2) ^ 4 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        _ = L ^ 8 := by ring
    have h1 : (r i : ℝ) ≤ (L : ℝ) ^ 8 := by exact_mod_cast hr_le
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg L) hL_le_logb 8)

end CslibFrontier
