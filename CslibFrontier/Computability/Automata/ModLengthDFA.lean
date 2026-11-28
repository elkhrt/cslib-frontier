module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Computability.DFA

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Primorial

/-!
# Distinguishing string lengths by small-state modulo-`p` DFAs

This module proves an explicit small-prime distinguishing bound for natural numbers and strings
using Chebyshev's first function `θ(x)`:

* `exists_prime_not_modEq`: for any `n ≥ 2` and distinct `k, m ≤ n`, there exists a prime
  `p ≤ 4.4 * Real.log n` such that `¬ k ≡ m [MOD p]`.
* `modLengthDFA` and `exists_modLengthDFA_ne`: for any `n ≥ 2` and two strings `x, y : List α`
  with distinct lengths `≤ n`, there exists a `p`-state deterministic finite automaton
  (`p ≤ 4.4 * Real.log n`) reaching distinct states on `x` and `y`.
-/

public section

namespace CslibFrontier.Computability.Automata

open Finset

private theorem list_prod_le_primorial (a : ℕ) (L : List ℕ) (hnd : L.Nodup)
    (hprime : ∀ p ∈ L, p.Prime) (hle : ∀ p ∈ L, p ≤ a) :
    L.prod ≤ primorial a := by
  rw [primorial]
  have hsub : L.toFinset ⊆ (Finset.range (a + 1)).filter Nat.Prime := by
    intro p hp
    have hpL : p ∈ L := List.mem_toFinset.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hle p hpL)), hprime p hpL⟩
  have hprod_eq : ∀ (M : List ℕ), M.Nodup → M.prod = ∏ p ∈ M.toFinset, p := by
    intro M
    induction M with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hM
      rw [List.nodup_cons] at hM
      rw [List.prod_cons, List.toFinset_cons, Finset.prod_insert (by simp [hM.1]), ih hM.2]
  rw [hprod_eq L hnd]
  exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
    Nat.Prime.one_le (Finset.mem_filter.mp hp).2

private theorem prime_of_lt_361 {p : ℕ} (h2 : 2 ≤ p) (hlt : p < 361)
    (hnd : ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ), d < p → p % d ≠ 0) : p.Prime := by
  by_contra hnp
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt19 : p.minFac < 19 := by nlinarith
  have hmf_lt_p : p.minFac < p := by
    have hge2 : 2 ≤ p.minFac := hmf_prime.two_le
    nlinarith
  have hmem : p.minFac ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
    have h19 : ∀ q : Fin 19, q.1.Prime → q.1 ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by decide
    exact h19 ⟨p.minFac, hmf_lt19⟩ hmf_prime
  exact hnd p.minFac hmem hmf_lt_p (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private def isStrictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlyInc (b :: t)

private theorem nodup_of_isStrictlyInc {L : List ℕ} (h : isStrictlyInc L = true) : L.Nodup := by
  have hpw : ∀ (M : List ℕ), isStrictlyInc M = true → M.Pairwise (· < ·) := by
    intro M
    induction M with
    | nil => intro _; exact List.Pairwise.nil
    | cons a t ih =>
      cases t with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons b rest =>
        intro hab
        simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at hab
        have htail := ih hab.2
        rw [List.pairwise_cons] at htail ⊢
        exact ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hab.1
          · exact lt_trans hab.1 (htail.1 x hx'),
          List.pairwise_cons.mpr htail⟩
  exact (hpw L h).imp Nat.ne_of_lt

private theorem div_lt_theta_of_three_le {x : ℝ} (hx : 3 ≤ x) :
    x / (4.4 : ℝ) < Chebyshev.theta x := by
  have hstep : ∀ (a : ℕ) (b : ℝ) (m d : ℕ), 0 < m → 0 < d →
      ∀ (L : List ℕ), L.Nodup → (∀ p ∈ L, p.Prime) → (∀ p ∈ L, p ≤ a) →
      b / (4.4 : ℝ) ≤ (m : ℝ) / d →
      (272 : ℕ) ^ m ≤ (100 : ℕ) ^ m * L.prod ^ d →
      (a : ℝ) ≤ x → x ≤ b → x / (4.4 : ℝ) < Chebyshev.theta x := by
    intro a b m d hm hd L hnd hprime hle hb hpow hlo hhi
    have hpr_le : L.prod ≤ primorial a := list_prod_le_primorial a L hnd hprime hle
    have hpr_pos : (0 : ℝ) < (primorial a : ℝ) := Nat.cast_pos.mpr (primorial_pos a)
    have hth_a : b / (4.4 : ℝ) < Chebyshev.theta a := by
      rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, Real.lt_log_iff_exp_lt hpr_pos]
      have hexp_lt : Real.exp 1 < (272 : ℝ) / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow_real : ((272 : ℝ) / 100) ^ m ≤ (primorial a : ℝ) ^ d := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have hnat : ((272 : ℕ) ^ m : ℝ) ≤ ((100 : ℕ) ^ m * (primorial a) ^ d : ℕ) := by
          exact_mod_cast le_trans hpow (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpr_le d))
        simpa [Nat.cast_mul, Nat.cast_pow, mul_comm] using hnat
      have hmul_lt : (Real.exp (b / (4.4 : ℝ))) ^ d < (primorial a : ℝ) ^ d := by
        have h1 : (Real.exp (b / (4.4 : ℝ))) ^ d = Real.exp ((d : ℝ) * (b / (4.4 : ℝ))) := by
          rw [← Real.exp_nat_mul]
        have h2 : (d : ℝ) * (b / (4.4 : ℝ)) ≤ (m : ℝ) := by
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
          calc (d : ℝ) * (b / (4.4 : ℝ)) ≤ (d : ℝ) * ((m : ℝ) / d) :=
                mul_le_mul_of_nonneg_left hb (le_of_lt hd_pos)
            _ = (m : ℝ) := mul_div_cancel₀ _ (ne_of_gt hd_pos)
        calc (Real.exp (b / (4.4 : ℝ))) ^ d
            = Real.exp ((d : ℝ) * (b / (4.4 : ℝ))) := h1
          _ ≤ Real.exp (m : ℝ) := Real.exp_le_exp.mpr h2
          _ = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
          _ < ((272 : ℝ) / 100) ^ m :=
              pow_lt_pow_left₀ hexp_lt (le_of_lt (Real.exp_pos 1)) (by omega)
          _ ≤ (primorial a : ℝ) ^ d := hpow_real
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (pow_le_pow_left₀ (le_of_lt hpr_pos) hge d) hmul_lt
    calc x / (4.4 : ℝ) ≤ b / (4.4 : ℝ) := div_le_div_of_nonneg_right hhi (by norm_num)
      _ < Chebyshev.theta a := hth_a
      _ ≤ Chebyshev.theta x := Chebyshev.theta_mono hlo
  have hstep4 : ∀ (a : ℕ) (b : ℝ) (m : ℕ), 0 < m →
      ∀ (L : List ℕ), L.Nodup → (∀ p ∈ L, p.Prime) → (∀ p ∈ L, p ≤ a) →
      b / (4.4 : ℝ) ≤ (4 * m : ℝ) →
      (55 : ℕ) ^ m ≤ L.prod →
      (a : ℝ) ≤ x → x ≤ b → x / (4.4 : ℝ) < Chebyshev.theta x := by
    intro a b m hm L hnd hprime hle hb hpow hlo hhi
    have hpr_le : L.prod ≤ primorial a := list_prod_le_primorial a L hnd hprime hle
    have hpr_pos : (0 : ℝ) < (primorial a : ℝ) := Nat.cast_pos.mpr (primorial_pos a)
    have hth_a : b / (4.4 : ℝ) < Chebyshev.theta a := by
      rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, Real.lt_log_iff_exp_lt hpr_pos]
      have hexp1 : Real.exp 1 < (272 : ℝ) / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp4 : Real.exp 4 < (55 : ℝ) := by
        have h4 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h4]
        calc (Real.exp 1) ^ (4 : ℕ)
            < ((272 : ℝ) / 100) ^ (4 : ℕ) :=
              pow_lt_pow_left₀ hexp1 (le_of_lt (Real.exp_pos 1)) (by decide)
          _ < 55 := by norm_num
      have hpow_real : ((55 : ℝ) ^ m) ≤ (primorial a : ℝ) := by
        exact_mod_cast le_trans hpow hpr_le
      calc Real.exp (b / (4.4 : ℝ))
          ≤ Real.exp (4 * m : ℝ) := Real.exp_le_exp.mpr hb
        _ = (Real.exp 4) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ < (55 : ℝ) ^ m := pow_lt_pow_left₀ hexp4 (le_of_lt (Real.exp_pos 4)) (by omega)
        _ ≤ (primorial a : ℝ) := hpow_real
    calc x / (4.4 : ℝ) ≤ b / (4.4 : ℝ) := div_le_div_of_nonneg_right hhi (by norm_num)
      _ < Chebyshev.theta a := hth_a
      _ ≤ Chebyshev.theta x := Chebyshev.theta_mono hlo
  by_cases h7 : x ≤ 7
  · exact hstep 3 7 8 5 (by decide) (by decide) [2, 3]
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num; linarith) h7
  · push Not at h7
    by_cases h23 : x ≤ 23
    · exact hstep 7 23 21 4 (by decide) (by decide) [2, 3, 5, 7]
        (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num; linarith) h23
    · push Not at h23
      by_cases h83 : x ≤ 83
      · exact hstep 23 83 19 1 (by decide) (by decide) [2, 3, 5, 7, 11, 13, 17, 19, 23]
          (by decide) (by decide) (by decide) (by norm_num) (by decide) (by norm_num; linarith) h83
      · push Not at h83
        by_cases h317 : x ≤ 317
        · exact hstep 83 317 73 1 (by decide) (by decide)
            [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
             83]
            (by decide) (by decide) (by decide) (by norm_num) (by decide)
            (by norm_num; linarith) h317
        · push Not at h317
          by_cases h1300 : x ≤ 1300
          · exact hstep4 317 1300 74 (by decide)
              [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
               83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
               173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
               269, 271, 277, 281, 283, 293, 307, 311, 313, 317]
              (nodup_of_isStrictlyInc (by decide))
              (fun p hp => by
                have hchk : ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
                    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
                    139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
                    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
                    311, 313, 317] : List ℕ),
                    2 ≤ q ∧ q < 361 ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ),
                      d < q → q % d ≠ 0 := by decide
                obtain ⟨h2, hlt, hnd⟩ := hchk p hp
                exact prime_of_lt_361 h2 hlt hnd)
              (by decide) (by norm_num) (by decide)
              (by norm_num; linarith) h1300
          · push Not at h1300
            have hx1 : 1 ≤ x := by linarith
            have hx0 : 0 < x := by linarith
            have hge := Chebyshev.theta_ge' hx1
            have hlog2_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
            have hlog2_lt : Real.log 2 < (0.7 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
            have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
            have hsqrt_ge : (36 : ℝ) ≤ Real.sqrt x := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 36)]
              exact Real.sqrt_le_sqrt (by linarith)
            have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
            have hlog_x : Real.log x ≤ Real.sqrt x / 8 + 3.6 := by
              have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
                rw [Real.log_sqrt (le_of_lt hx0)]; ring
              have h2 : Real.log (Real.sqrt x) = Real.log 16 + Real.log (Real.sqrt x / 16) := by
                rw [← Real.log_mul (by norm_num) (by positivity)]
                congr 1; ring
              have h3 : Real.log (Real.sqrt x / 16) ≤ Real.sqrt x / 16 - 1 :=
                Real.log_le_sub_one_of_pos (by positivity)
              have h4 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
                rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; ring
              linarith
            have hlog_x2 : Real.log (x + 2) ≤ x / 100 + 4.02 := by
              have h1 : Real.log (x + 2) = Real.log 100 + Real.log ((x + 2) / 100) := by
                rw [← Real.log_mul (by norm_num) (by positivity)]
                congr 1; ring
              have h2 : Real.log ((x + 2) / 100) ≤ (x + 2) / 100 - 1 :=
                Real.log_le_sub_one_of_pos (by positivity)
              have h100 : Real.log (100 : ℝ) ≤ 5 := by
                rw [Real.log_le_iff_le_exp (by norm_num)]
                have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
                have h5 : (100 : ℝ) ≤ (2.7 : ℝ) ^ (5 : ℕ) := by norm_num
                have he5 : (2.7 : ℝ) ^ (5 : ℕ) ≤ (Real.exp 1) ^ (5 : ℕ) :=
                  pow_le_pow_left₀ (by norm_num) (le_of_lt he) 5
                rw [← Real.exp_nat_mul, mul_one] at he5
                exact le_trans h5 (by simpa using he5)
              linarith
            have hmul_log : 2 * Real.sqrt x * Real.log x ≤ x / 4 + 7.2 * Real.sqrt x := by
              have h2s : (0 : ℝ) ≤ 2 * Real.sqrt x := by positivity
              have := mul_le_mul_of_nonneg_left hlog_x h2s
              nlinarith [hsq]
            have hlog2_mul : (693 / 1000 : ℝ) * x - 693 / 1000 < (x - 1) * Real.log 2 := by
              nlinarith [hlog2_gt]
            have h36 : 36 * Real.sqrt x ≤ x := by nlinarith [hsq, hsqrt_ge]
            have h44 : x / (4.4 : ℝ) = (5 / 22 : ℝ) * x := by ring
            rw [h44]
            linarith

/-- For any `n ≥ 2` and distinct `k, m ≤ n`, there exists a prime `p ≤ 4.4 * Real.log n` such
that `¬ k ≡ m [MOD p]`. -/
theorem exists_prime_not_modEq {n k m : ℕ} (hn : 2 ≤ n) (hne : k ≠ m) (hk : k ≤ n) (hm : m ≤ n) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ 4.4 * Real.log n ∧ ¬ k ≡ m [MOD p] := by
  have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hx3 : (3 : ℝ) ≤ 4.4 * Real.log n := by
    have := Real.log_two_gt_d9
    linarith
  have htheta := div_lt_theta_of_three_le hx3
  have hlog_lt : Real.log n < Chebyshev.theta (4.4 * Real.log n) := by
    have : 4.4 * Real.log n / 4.4 = Real.log n := by ring
    rwa [this] at htheta
  rw [Chebyshev.theta_eq_log_primorial] at hlog_lt
  let M := ⌊4.4 * Real.log n⌋₊
  have hn_lt_pr : n < primorial M := by
    have hlt_r : (n : ℝ) < (primorial M : ℝ) := by
      by_contra hge
      push Not at hge
      have hpr_pos : (0 : ℝ) < primorial M := Nat.cast_pos.mpr (primorial_pos M)
      exact not_lt_of_ge (Real.log_le_log hpr_pos hge) hlog_lt
    exact_mod_cast hlt_r
  let d := if m < k then k - m else m - k
  have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> omega
  have hd_le : d ≤ n := by dsimp [d]; split_ifs <;> omega
  have hex_ndvd : ∃ p ∈ (Finset.range (M + 1)).filter Nat.Prime, ¬ p ∣ d := by
    by_contra hall
    push Not at hall
    have hdvd : primorial M ∣ d := by
      rw [primorial]
      exact Finset.prod_primes_dvd d
        (fun p hp => (Finset.mem_filter.mp hp).2.prime)
        (fun p hp => hall p hp)
    have hle := Nat.le_of_dvd hd_pos hdvd
    omega
  obtain ⟨p, hp_mem, hp_ndvd⟩ := hex_ndvd
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2
  have hp_le_M : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1)
  have hp_le_real : (p : ℝ) ≤ 4.4 * Real.log n :=
    le_trans (Nat.cast_le.mpr hp_le_M) (Nat.floor_le (by linarith))
  refine ⟨p, hp_prime, hp_le_real, ?_⟩
  intro hmod
  apply hp_ndvd
  dsimp only [d]
  split_ifs with hlt
  · exact (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hmod.symm
  · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod

/-- Deterministic finite automaton computing string length modulo `p`. -/
def modLengthDFA (α : Type*) (p : ℕ) (hp : 0 < p) : DFA α (Fin p) where
  step q _ := ⟨(q.1 + 1) % p, Nat.mod_lt _ hp⟩
  start := ⟨0, hp⟩
  accept := Set.univ

/-- `modLengthDFA` tracks string length modulo `p`. -/
theorem modLengthDFA_eval {α : Type*} (p : ℕ) (hp : 0 < p) (w : List α) :
    (modLengthDFA α p hp).eval w = ⟨w.length % p, Nat.mod_lt _ hp⟩ := by
  have hfrom : ∀ (q : Fin p) (l : List α),
      (modLengthDFA α p hp).evalFrom q l = ⟨(q.1 + l.length) % p, Nat.mod_lt _ hp⟩ := by
    intro q l
    induction l generalizing q with
    | nil =>
      rw [DFA.evalFrom_nil]
      ext; simp [Nat.mod_eq_of_lt q.2]
    | cons a t ih =>
      rw [DFA.evalFrom_cons, ih]
      ext
      simp only [modLengthDFA, List.length_cons, Nat.mod_add_mod]
      congr 1; omega
  simpa [DFA.eval, modLengthDFA] using hfrom ⟨0, hp⟩ w

/-- For any `n ≥ 2` and two strings `x, y : List α` of distinct lengths `≤ n`, there exists a
`p`-state DFA (`p ≤ 4.4 * Real.log n`) reaching distinct states on `x` and `y`. -/
theorem exists_modLengthDFA_ne {α : Type*} {n : ℕ} (hn : 2 ≤ n) (x y : List α)
    (hne : x.length ≠ y.length) (hx : x.length ≤ n) (hy : y.length ≤ n) :
    ∃ (p : ℕ) (hp : 0 < p), (p : ℝ) ≤ 4.4 * Real.log n ∧
      (modLengthDFA α p hp).eval x ≠ (modLengthDFA α p hp).eval y := by
  obtain ⟨p, hp_prime, hp_le, hmod⟩ := exists_prime_not_modEq hn hne hx hy
  refine ⟨p, hp_prime.pos, hp_le, ?_⟩
  rw [modLengthDFA_eval, modLengthDFA_eval]
  intro heq
  exact hmod (congrArg Fin.val heq)

end CslibFrontier.Computability.Automata
