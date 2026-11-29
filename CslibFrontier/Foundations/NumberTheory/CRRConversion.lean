module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.CRTCircle
public import CslibFrontier.Foundations.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Foundations for Chinese Remainder Conversion and Division

Pure number-theoretic foundations underlying both the logarithmic-space and `NC¹` Chinese remainder
representation (CRR) to binary conversions and base-`q` modular arithmetic,
proved unconditionally under standard Lean axioms.

## Main definitions

* `CslibFrontier.CRR.modPow`: iterative binary modular exponentiation.
* `CslibFrontier.CRR.oddPrime`, `nthOddPrime`, `isPrimeBool`: odd prime enumeration and
  computable trial-division primality test.
* `CslibFrontier.CRR.crtCoeff`, `crtDyadicTerm`, `crtRank`, `crtFracApprox`, `crtBaseExt`:
  normalized CRT coefficients, dyadic rank, zero-wrap-around fractional approximation, and base
  extension.
* `CslibFrontier.CRR.rippleAddDiv2Pow`: LSB-to-MSB ripple-carry summation for computing
  high bits of sums of `B`-bit integers in logarithmic space.
* `CslibFrontier.CRR.crrBit_exact_parity`: exact bit-extraction correctness theorem via
  telescoping prime blocks.
-/

public section

namespace CslibFrontier.CRR

open Finset

/-! ### Part 1: Iterative Modular Exponentiation -/

/-- One binary-exponentiation step modulo `m` on `(acc, base, exp)`. -/
@[expose] def modPowStep (m : ℕ) (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if st.2.2 = 0 then st
  else
    let acc' := if st.2.2 % 2 = 1 then (st.1 * st.2.1) % m else st.1
    (acc', (st.2.1 * st.2.1) % m, st.2.2 / 2)

theorem modPowStep_eq (m : ℕ) (st : ℕ × ℕ × ℕ) :
    modPowStep m st =
      if st.2.2 = 0 then st
      else
        (if st.2.2 % 2 = 1 then (st.1 * st.2.1) % m else st.1,
         (st.2.1 * st.2.1) % m, st.2.2 / 2) := rfl

/-- Iterative modular exponentiation computing `a ^ e % m` in `Nat.log2 e + 1` steps. -/
@[expose] def modPow (a e m : ℕ) : ℕ :=
  ((modPowStep m)^[e.log2 + 1] (1 % m, a % m, e)).1

theorem modPow_eq_iterate (a e m : ℕ) :
    modPow a e m = ((modPowStep m)^[e.log2 + 1] (1 % m, a % m, e)).1 := rfl

private theorem modPowStep_inv (m : ℕ) (st : ℕ × ℕ × ℕ) :
    let st' := modPowStep m st
    (st'.1 * st'.2.1 ^ st'.2.2) % m = (st.1 * st.2.1 ^ st.2.2) % m := by
  rcases st with ⟨acc, b, e⟩
  dsimp only [modPowStep]
  split_ifs with h0 h1
  · rfl
  · have he : e = 2 * (e / 2) + 1 := by omega
    conv_rhs => rw [he, pow_add, pow_one, pow_mul]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hpow : ((b * b) % m) ^ (e / 2) % m = (b ^ 2) ^ (e / 2) % m := by
      rw [Nat.pow_mod, Nat.mod_mod, sq, ← Nat.pow_mod]
    rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
    congr 1; ring
  · have he : e = 2 * (e / 2) := by omega
    conv_rhs => rw [he, pow_mul]
    have hpow : ((b * b) % m) ^ (e / 2) % m = (b ^ 2) ^ (e / 2) % m := by
      rw [Nat.pow_mod, Nat.mod_mod, sq, ← Nat.pow_mod]
    rw [Nat.mul_mod, hpow, ← Nat.mul_mod]

private theorem modPowStep_iter_inv (m : ℕ) (k : ℕ) (st : ℕ × ℕ × ℕ) :
    let st' := (modPowStep m)^[k] st
    (st'.1 * st'.2.1 ^ st'.2.2) % m = (st.1 * st.2.1 ^ st.2.2) % m ∧
    st'.2.2 ≤ st.2.2 / 2 ^ k ∧
    (st.1 < m → st'.1 < m) ∧ (st.2.1 < m → st'.2.1 < m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hinv, hexp, hacc, hb⟩ := ih
    rw [Function.iterate_succ_apply']
    set cur := (modPowStep m)^[k] st
    have h1 := modPowStep_inv m cur
    refine ⟨h1.trans hinv, ?_, ?_, ?_⟩
    · dsimp only [modPowStep]
      split_ifs with h0
      · simp [h0]
      · rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hexp
      · rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hexp
    · intro hst1
      have hcur1 := hacc hst1
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hcur1
      dsimp only [modPowStep]
      split_ifs
      · exact hcur1
      · exact Nat.mod_lt _ hm
      · exact hcur1
    · intro hstb
      have hcurb := hb hstb
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hcurb
      dsimp only [modPowStep]
      split_ifs
      · exact hcurb
      · exact Nat.mod_lt _ hm
      · exact Nat.mod_lt _ hm

/-- `modPow a e m` equals `a ^ e % m` for all `a, e, m : ℕ`. -/
theorem modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · unfold modPow
    obtain ⟨hinv, hexp, -, -⟩ := modPowStep_iter_inv 0 (e.log2 + 1) (1 % 0, a % 0, e)
    have he0 : ((modPowStep 0)^[e.log2 + 1] (1 % 0, a % 0, e)).2.2 = 0 := by
      have hlt : e < 2 ^ (e.log2 + 1) := by
        rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two e
      exact Nat.eq_zero_of_le_zero (hexp.trans (Nat.div_eq_of_lt hlt).le)
    rw [he0, pow_zero, mul_one, Nat.mod_zero, Nat.mod_zero, Nat.mod_zero, Nat.mod_zero,
      one_mul] at hinv
    simpa using hinv
  · unfold modPow
    obtain ⟨hinv, hexp, hacc, -⟩ := modPowStep_iter_inv m (e.log2 + 1) (1 % m, a % m, e)
    have hlt : e < 2 ^ (e.log2 + 1) := by
      rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self one_lt_two e
    have he0 : ((modPowStep m)^[e.log2 + 1] (1 % m, a % m, e)).2.2 = 0 :=
      Nat.eq_zero_of_le_zero (hexp.trans (Nat.div_eq_of_lt hlt).le)
    have hacc_lt : ((modPowStep m)^[e.log2 + 1] (1 % m, a % m, e)).1 < m :=
      hacc (Nat.mod_lt _ hm)
    rw [he0, pow_zero, mul_one, Nat.mod_eq_of_lt hacc_lt] at hinv
    rw [hinv, Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod,
      one_mul]

/-- Intermediate states of `modPowStep` stay bounded by `(m, m, e)`. -/
theorem modPowStep_iter_bounds {a e m k : ℕ} (hm : 0 < m) :
    let st := (modPowStep m)^[k] (1 % m, a % m, e)
    st.1 < m ∧ st.2.1 < m ∧ st.2.2 ≤ e := by
  obtain ⟨-, hexp, hacc, hb⟩ := modPowStep_iter_inv m k (1 % m, a % m, e)
  exact ⟨hacc (Nat.mod_lt _ hm), hb (Nat.mod_lt _ hm), hexp.trans (Nat.div_le_self _ _)⟩

/-! ### Part 2: Odd Primes, Trial Division, and Product Bounds -/

/-- The `k`-th odd prime (`oddPrime 0 = 3`, `oddPrime 1 = 5`, ...). -/
noncomputable def oddPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k + 1)

theorem oddPrime_prime (k : ℕ) : (oddPrime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k + 1)

theorem oddPrime_strictMono : StrictMono oddPrime := fun _ _ h =>
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.add_lt_add_right h 1)

theorem oddPrime_injective : Function.Injective oddPrime :=
  oddPrime_strictMono.injective

theorem oddPrime_zero : oddPrime 0 = 3 := by
  unfold oddPrime
  rw [Nat.nth_eq_sInf]
  have h2 : Nat.nth Nat.Prime 0 = 2 := by
    rw [Nat.nth_eq_sInf]
    refine le_antisymm (Nat.sInf_le ⟨Nat.prime_two, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩) ?_
    exact le_csInf ⟨2, Nat.prime_two, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      fun p hp => hp.1.two_le
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨Nat.prime_three, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; rw [h2]; omega
  · refine le_csInf ⟨3, Nat.prime_three, fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [h2]; omega⟩ fun p hp => ?_
    have hgt : 2 < p := h2 ▸ hp.2 0 Nat.zero_lt_one
    omega

theorem oddPrime_odd (k : ℕ) : Odd (oddPrime k) := by
  have hge : 3 ≤ oddPrime k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [oddPrime_zero]
    · exact (oddPrime_zero ▸ oddPrime_strictMono hk).le
  exact (oddPrime_prime k).odd_of_ne_two (by omega)

theorem oddPrime_ge (k : ℕ) : 2 * k + 3 ≤ oddPrime k := by
  induction k with
  | zero => rw [oddPrime_zero]
  | succ k ih =>
    have hlt : oddPrime k < oddPrime (k + 1) := oddPrime_strictMono (Nat.lt_succ_self k)
    obtain ⟨a, ha⟩ := oddPrime_odd k
    obtain ⟨b, hb⟩ := oddPrime_odd (k + 1)
    omega

/-- Explicit upper bound on `oddPrime k` from Chebyshev's prime-counting bound. -/
@[expose] def oddPrimeBound (k : ℕ) : ℕ := (k + 3) * (2 * Nat.log 2 (k + 3) + 4)

theorem oddPrimeBound_eq (k : ℕ) : oddPrimeBound k = (k + 3) * (2 * Nat.log 2 (k + 3) + 4) := rfl

theorem oddPrimeBound_mono {a b : ℕ} (h : a ≤ b) : oddPrimeBound a ≤ oddPrimeBound b :=
  Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega))) 4)

theorem oddPrime_le_bound (k : ℕ) : oddPrime k ≤ oddPrimeBound k := by
  by_contra h
  push Not at h
  have hcard := Nat.le_card_primesLE_mul_log (k + 2)
  change k + 2 ≤ #(Nat.primesLE (oddPrimeBound k)) at hcard
  have hsub : Nat.primesLE (oddPrimeBound k) ⊆
      (Finset.range (k + 1)).image (Nat.nth Nat.Prime) := by
    intro p hp
    have hpB := Nat.mem_primesBelow.mp hp
    have hp' : p.Prime ∧ p ≤ oddPrimeBound k := ⟨hpB.2, by omega⟩
    have hlt : p < Nat.nth Nat.Prime (k + 1) := lt_of_le_of_lt hp'.2 h
    have hcnt : Nat.count Nat.Prime p < k + 1 := by
      have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime (k + 1)) = k + 1 :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k + 1)
      have h2 := Nat.count_strict_mono hp'.1 hlt
      omega
    exact Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr hcnt,
      Nat.nth_count hp'.1⟩
  have hle : #(Nat.primesLE (oddPrimeBound k)) ≤ k + 1 :=
    (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  omega

/-- Product of the first `2 * n` odd primes strictly exceeds `n ^ n` for every `n ≥ 1`. -/
theorem pow_self_lt_prod_oddPrime {n : ℕ} (hn : 1 ≤ n) :
    n ^ n < ∏ i ∈ Finset.range (2 * n), oddPrime i := by
  have hsub : Finset.Ico n (2 * n) ⊆ Finset.range (2 * n) := by
    intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
  have hpos : ∀ i ∈ Finset.range (2 * n), 1 ≤ oddPrime i := fun i _ => (oddPrime_prime i).pos
  have h1 : ∏ i ∈ Finset.Ico n (2 * n), (n + 1) ≤ ∏ i ∈ Finset.Ico n (2 * n), oddPrime i :=
    Finset.prod_le_prod fun i hi => by
      have hge := oddPrime_ge i
      simp only [Finset.mem_Ico] at hi
      omega
  have h2 : ∏ i ∈ Finset.Ico n (2 * n), oddPrime i ≤ ∏ i ∈ Finset.range (2 * n), oddPrime i := by
    rw [← Finset.prod_sdiff hsub]
    exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun i hi =>
      hpos i (Finset.sdiff_subset hi))
  have hcard : (Finset.Ico n (2 * n)).card = n := by simp; omega
  rw [Finset.prod_const, hcard] at h1
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)) (h1.trans h2)

/-- Product of the first `2 * n` primes (`2, 3, 5, ...`) also strictly exceeds `n ^ n` for `n ≥ 1`.
-/
theorem pow_self_lt_prod_nthPrime {n : ℕ} (hn : 1 ≤ n) :
    n ^ n < ∏ i ∈ Finset.range (2 * n), Nat.nth Nat.Prime i := by
  have hsub : Finset.Ico n (2 * n) ⊆ Finset.range (2 * n) := by
    intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
  have h1 : ∏ i ∈ Finset.Ico n (2 * n), (n + 1) ≤
      ∏ i ∈ Finset.Ico n (2 * n), Nat.nth Nat.Prime i :=
    Finset.prod_le_prod fun i hi => by
      simp only [Finset.mem_Ico] at hi
      have hge := oddPrime_ge (i - 1)
      have heq : Nat.nth Nat.Prime i = oddPrime (i - 1) := by
        unfold oddPrime; congr 1; omega
      rw [heq]; omega
  have h2 : ∏ i ∈ Finset.Ico n (2 * n), Nat.nth Nat.Prime i ≤
      ∏ i ∈ Finset.range (2 * n), Nat.nth Nat.Prime i := by
    rw [← Finset.prod_sdiff hsub]
    exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun i _ =>
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos)
  have hcard : (Finset.Ico n (2 * n)).card = n := by simp; omega
  rw [Finset.prod_const, hcard] at h1
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)) (h1.trans h2)

/-- One step of trial-division primality testing on `(n, d, hasDiv)`. -/
@[expose] def hasDivStep (st : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  let (n, d, found) := st
  (n, d + 1, found || (decide (2 ≤ d) && decide (d < n) && decide (n % d = 0)))

theorem hasDivStep_apply (n d : ℕ) (found : Bool) :
    hasDivStep (n, d, found) =
      (n, d + 1, found || (decide (2 ≤ d) && decide (d < n) && decide (n % d = 0))) := rfl

/-- Computable trial-division primality predicate implemented via `Nat.iterate`. -/
@[expose] def isPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n) && !(hasDivStep^[n] (n, 0, false)).2.2

private theorem hasDivStep_iter (n k : ℕ) :
    (hasDivStep^[k] (n, 0, false)).1 = n ∧
    (hasDivStep^[k] (n, 0, false)).2.1 = k ∧
    ((hasDivStep^[k] (n, 0, false)).2.2 = true ↔ ∃ d < k, 2 ≤ d ∧ d < n ∧ n % d = 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    have hst : hasDivStep (hasDivStep^[k] (n, 0, false)) =
        (n, k + 1, (hasDivStep^[k] (n, 0, false)).2.2 ||
          (decide (2 ≤ k) && decide (k < n) && decide (n % k = 0))) := by
      simp [hasDivStep, h1, h2]
    rw [hst]
    refine ⟨rfl, rfl, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h3]
    constructor
    · rintro (⟨d, hd, h2d, hdn, hmod⟩ | ⟨⟨h2k, hkn⟩, hmod⟩)
      · exact ⟨d, Nat.lt_succ_of_lt hd, h2d, hdn, hmod⟩
      · exact ⟨k, Nat.lt_succ_self k, h2k, hkn, hmod⟩
    · rintro ⟨d, hd, h2d, hdn, hmod⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd) with hlt | rfl
      · exact Or.inl ⟨d, hlt, h2d, hdn, hmod⟩
      · exact Or.inr ⟨⟨h2d, hdn⟩, hmod⟩

theorem isPrimeBool_eq_true_iff (n : ℕ) : isPrimeBool n = true ↔ n.Prime := by
  unfold isPrimeBool
  obtain ⟨-, -, h3⟩ := hasDivStep_iter n n
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rw [show ((hasDivStep^[n] (n, 0, false)).2.2 = false) ↔
      ¬ ((hasDivStep^[n] (n, 0, false)).2.2 = true) by
        cases (hasDivStep^[n] (n, 0, false)).2.2 <;> simp, h3]
  constructor
  · rintro ⟨hn2, hno⟩
    rw [Nat.prime_def_lt']
    refine ⟨hn2, fun d hd2 hdn hdvd => hno ⟨d, hdn, hd2, hdn, Nat.mod_eq_zero_of_dvd hdvd⟩⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro ⟨d, -, hd2, hdn, hmod⟩
    exact (Nat.prime_def_lt'.mp hp).2 d hd2 hdn (Nat.dvd_of_mod_eq_zero hmod)

/-- One step scanning odd integers for the `k`-th odd prime: state is `(target, count, cand)`. -/
@[expose] def nthOddPrimeStep (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (target, cnt, cand) := st
  if cnt = target + 1 then st
  else
    let nxt := cand + 1
    if isPrimeBool nxt && decide (3 ≤ nxt) then (target, cnt + 1, nxt)
    else (target, cnt, nxt)

theorem nthOddPrimeStep_apply (target cnt cand : ℕ) :
    nthOddPrimeStep (target, cnt, cand) =
      if cnt = target + 1 then (target, cnt, cand)
      else
        if isPrimeBool (cand + 1) && decide (3 ≤ cand + 1) then (target, cnt + 1, cand + 1)
        else (target, cnt, cand + 1) := rfl

/-- Computable `k`-th odd prime via bounded `Nat.iterate`. -/
@[expose] def nthOddPrime (k : ℕ) : ℕ :=
  (nthOddPrimeStep^[oddPrimeBound k] (k, 0, 0)).2.2

private theorem count_oddPrimes_eq (m : ℕ) :
    (Finset.filter (fun p => p.Prime ∧ 3 ≤ p) (Finset.range (m + 1))).card =
      if m < 2 then 0 else Nat.count Nat.Prime (m + 1) - 1 := by
  have h1 : Finset.filter (fun p => p.Prime ∧ 3 ≤ p) (Finset.range (m + 1)) =
      (Finset.filter Nat.Prime (Finset.range (m + 1))).erase 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hp1, hp2, hp3⟩; exact ⟨by omega, hp1, hp2⟩
    · rintro ⟨hne, hp1, hp2⟩; exact ⟨hp1, hp2, by have := hp2.two_le; omega⟩
  rw [h1]
  have hcnt :
      (Finset.filter Nat.Prime (Finset.range (m + 1))).card = Nat.count Nat.Prime (m + 1) := by
    rw [Nat.count_eq_card_filter_range]
  split_ifs with hm
  · have hnot : 2 ∉ Finset.filter Nat.Prime (Finset.range (m + 1)) := by simp; omega
    have hemp : Finset.filter Nat.Prime (Finset.range (m + 1)) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        not_and]
      intro hp1 hp2; have := hp2.two_le; omega
    rw [hemp]; simp
  · have hmem : 2 ∈ Finset.filter Nat.Prime (Finset.range (m + 1)) := by
      simp [Nat.prime_two]; omega
    rw [Finset.card_erase_of_mem hmem, hcnt]

private theorem nthOddPrimeStep_iter (k t : ℕ) :
    let st := nthOddPrimeStep^[t] (k, 0, 0)
    st.1 = k ∧
    st.2.2 ≤ t ∧
    (t < oddPrime k →
      st.2.2 = t ∧
      st.2.1 = (Finset.filter (fun p => p.Prime ∧ 3 ≤ p) (Finset.range (t + 1))).card ∧
      st.2.1 < k + 1) ∧
    (oddPrime k ≤ t → st.2.1 = k + 1 ∧ st.2.2 = oddPrime k) := by
  induction t with
  | zero =>
    have h0 : 0 < oddPrime k := (oddPrime_prime k).pos
    refine ⟨rfl, le_rfl, fun _ => ⟨rfl, ?_, by simp⟩, fun h => by omega⟩
    simp [Finset.filter_singleton]
  | succ t ih =>
    obtain ⟨h1, hle, hlt, hge⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases lt_trichotomy t (oddPrime k) with ht_lt | ht_eq | ht_gt
    · obtain ⟨hcand, hcnt, hcntLt⟩ := hlt ht_lt
      have hne : (nthOddPrimeStep^[t] (k, 0, 0)).2.1 ≠ k + 1 := by omega
      have hstep : nthOddPrimeStep (nthOddPrimeStep^[t] (k, 0, 0)) =
          if isPrimeBool (t + 1) && decide (3 ≤ t + 1) then
            (k, (nthOddPrimeStep^[t] (k, 0, 0)).2.1 + 1, t + 1)
          else (k, (nthOddPrimeStep^[t] (k, 0, 0)).2.1, t + 1) := by
        simp [nthOddPrimeStep, h1, hcand, hne]
      rw [hstep]
      have hfilter : (Finset.filter (fun p => p.Prime ∧ 3 ≤ p) (Finset.range (t + 2))).card =
          (Finset.filter (fun p => p.Prime ∧ 3 ≤ p) (Finset.range (t + 1))).card +
            if (t + 1).Prime ∧ 3 ≤ t + 1 then 1 else 0 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hp
        · rw [Finset.card_insert_of_notMem (by simp)]
        · simp
      have hcond : (isPrimeBool (t + 1) && decide (3 ≤ t + 1)) = true ↔
          (t + 1).Prime ∧ 3 ≤ t + 1 := by
        simp [Bool.and_eq_true, isPrimeBool_eq_true_iff]
      have hcard_next : (if isPrimeBool (t + 1) && decide (3 ≤ t + 1) then
            (k, (nthOddPrimeStep^[t] (k, 0, 0)).2.1 + 1, t + 1)
          else (k, (nthOddPrimeStep^[t] (k, 0, 0)).2.1, t + 1)).2.1 =
          (Finset.filter (fun p => p.Prime ∧ 3 ≤ p) (Finset.range (t + 2))).card := by
        rw [hfilter, hcnt]
        split_ifs with h1 h2 <;> simp_all
      have hcand_next : (if isPrimeBool (t + 1) && decide (3 ≤ t + 1) then
            (k, (nthOddPrimeStep^[t] (k, 0, 0)).2.1 + 1, t + 1)
          else (k, (nthOddPrimeStep^[t] (k, 0, 0)).2.1, t + 1)).2.2 = t + 1 := by
        split_ifs <;> rfl
      have h1_next : (if isPrimeBool (t + 1) && decide (3 ≤ t + 1) then
            (k, (nthOddPrimeStep^[t] (k, 0, 0)).2.1 + 1, t + 1)
          else (k, (nthOddPrimeStep^[t] (k, 0, 0)).2.1, t + 1)).1 = k := by
        split_ifs <;> rfl
      refine ⟨h1_next, by rw [hcand_next], fun hlt1 => ?_, fun hge1 => ?_⟩
      · refine ⟨hcand_next, hcard_next, ?_⟩
        rw [hcard_next, count_oddPrimes_eq]
        split_ifs with hm
        · omega
        · have hlt_cnt : Nat.count Nat.Prime (t + 2) ≤ k + 1 := by
            have hcnt_eq : Nat.count Nat.Prime (oddPrime k) = k + 1 :=
              Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k + 1)
            have hle' : t + 2 ≤ oddPrime k := hlt1
            exact (Nat.count_monotone Nat.Prime hle').trans hcnt_eq.le
          rw [show t + 1 + 1 = t + 2 by omega]
          omega
      · have ht1 : t + 1 = oddPrime k := by omega
        refine ⟨?_, by rw [hcand_next, ht1]⟩
        rw [hcard_next, count_oddPrimes_eq]
        have h3 : 3 ≤ oddPrime k := by have := oddPrime_ge k; omega
        have hnot2 : ¬ t + 1 < 2 := by omega
        simp only [hnot2, ↓reduceIte]
        rw [ht1]
        have hsucc := Nat.count_succ Nat.Prime (oddPrime k)
        have hp := oddPrime_prime k
        have hcnt_eq : Nat.count Nat.Prime (oddPrime k) = k + 1 :=
          Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k + 1)
        simp only [hp, ↓reduceIte, hcnt_eq] at hsucc
        omega
    · obtain ⟨hcnt, hcand⟩ := hge ht_eq.ge
      have hstep : nthOddPrimeStep (nthOddPrimeStep^[t] (k, 0, 0)) =
          nthOddPrimeStep^[t] (k, 0, 0) := by
        simp [nthOddPrimeStep, hcnt, h1]
      rw [hstep]
      exact ⟨h1, hle.trans (Nat.le_succ _), fun h => by omega, fun _ => ⟨hcnt, hcand⟩⟩
    · obtain ⟨hcnt, hcand⟩ := hge ht_gt.le
      have hstep : nthOddPrimeStep (nthOddPrimeStep^[t] (k, 0, 0)) =
          nthOddPrimeStep^[t] (k, 0, 0) := by
        simp [nthOddPrimeStep, hcnt, h1]
      rw [hstep]
      exact ⟨h1, hle.trans (Nat.le_succ _), fun h => by omega, fun _ => ⟨hcnt, hcand⟩⟩

theorem nthOddPrime_eq (k : ℕ) : nthOddPrime k = oddPrime k :=
  ((nthOddPrimeStep_iter k (oddPrimeBound k)).2.2.2 (oddPrime_le_bound k)).2

theorem nthOddPrimeStep_iter_bounds (k t : ℕ) :
    let st := nthOddPrimeStep^[t] (k, 0, 0)
    st.1 = k ∧ st.2.1 ≤ k + 1 ∧ st.2.2 ≤ t := by
  obtain ⟨h1, hle, hlt, hge⟩ := nthOddPrimeStep_iter k t
  refine ⟨h1, ?_, hle⟩
  rcases lt_or_ge t (oddPrime k) with h | h
  · exact (hlt h).2.2.le
  · exact (hge h).1.le

/-! ### Part 3: Ripple-Carry Summation and Bit Formula for `⌊2 ^ B * c / p⌋` -/

private theorem testBit_eq_decide_div_mod (n k : ℕ) :
    n.testBit k = decide (n / 2 ^ k % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (n / 2 ^ k % 2) <;> rfl

/-- Exact one-step formula for bit `b < B` of `⌊2 ^ B * c / p⌋`:
`((2 ^ B * c) / p).testBit b = decide (p ≤ 2 * ((c * 2 ^ (B - 1 - b)) % p))`. -/
theorem testBit_two_pow_mul_div {p c B b : ℕ} (hp : 0 < p) (hb : b < B) :
    ((2 ^ B * c) / p).testBit b = decide (p ≤ 2 * ((c * modPow 2 (B - 1 - b) p) % p)) := by
  rw [testBit_eq_decide_div_mod, Nat.div_div_eq_div_mul]
  have hsplit : 2 ^ B * c = (2 ^ (B - b) * c) * 2 ^ b := by
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hb.le]
  rw [hsplit, Nat.mul_div_mul_right _ _ (by positivity : 0 < 2 ^ b)]
  have h1 : B - b = (B - 1 - b) + 1 := by omega
  rw [h1, pow_succ, show 2 ^ (B - 1 - b) * 2 * c = 2 * (c * 2 ^ (B - 1 - b)) by ring]
  set m := c * 2 ^ (B - 1 - b)
  have hdiv : 2 * m / p = 2 * (m / p) + (2 * (m % p)) / p := by
    have hm : 2 * m = p * (2 * (m / p)) + 2 * (m % p) := by
      have := Nat.div_add_mod m p
      linarith
    conv_lhs => rw [hm]
    rw [Nat.mul_add_div hp]
  rw [hdiv, Nat.mul_add_mod]
  have hrem_lt : m % p < p := Nat.mod_lt m hp
  have hmod_eq : (c * modPow 2 (B - 1 - b) p) % p = m % p := by
    rw [modPow_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hmod_eq]
  have hq : (2 * (m % p)) / p = if p ≤ 2 * (m % p) then 1 else 0 := by
    split_ifs with hle
    · have : 2 * (m % p) = p * 1 + (2 * (m % p) - p) := by omega
      rw [this, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega)]
    · exact Nat.div_eq_of_lt (by omega)
  rw [hq]
  split_ifs with hle
  · simp [hle]
  · simp [show ¬ p ≤ 2 * (m % p) from hle]

/-- LSB-to-MSB ripple-carry accumulator computing `(initCarry + ∑ i, f i) / 2 ^ B`. -/
@[expose] def rippleAddDiv2Pow (colSum : ℕ → ℕ) (initCarry B : ℕ) : ℕ :=
  ((fun st : ℕ × ℕ => (st.1 + 1, (st.2 + colSum st.1) / 2))^[B] (0, initCarry)).2

theorem rippleAddDiv2Pow_eq_iterate (colSum : ℕ → ℕ) (initCarry B : ℕ) :
    rippleAddDiv2Pow colSum initCarry B =
      ((fun st : ℕ × ℕ => (st.1 + 1, (st.2 + colSum st.1) / 2))^[B] (0, initCarry)).2 := rfl

private theorem mod_two_pow_succ_testBit (z k : ℕ) :
    z % 2 ^ (k + 1) = z % 2 ^ k + (z.testBit k).toNat * 2 ^ k := by
  rw [testBit_eq_decide_div_mod, pow_succ]
  have hlt : z / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
  have hbit : (decide (z / 2 ^ k % 2 = 1)).toNat = z / 2 ^ k % 2 := by
    interval_cases (z / 2 ^ k % 2) <;> rfl
  rw [hbit, mul_comm (z / 2 ^ k % 2), ← Nat.mod_mul_right_div_self,
    ← Nat.mod_mul_right_mod z (2 ^ k) 2]
  exact (Nat.mod_add_div (z % (2 ^ k * 2)) (2 ^ k)).symm

private theorem rippleAddDiv2Pow_iter {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (initCarry k : ℕ) :
    let step : ℕ × ℕ → ℕ × ℕ := fun st =>
      (st.1 + 1, (st.2 + ∑ i ∈ s, ((f i).testBit st.1).toNat) / 2)
    (step^[k] (0, initCarry)) = (k, (initCarry + ∑ i ∈ s, f i % 2 ^ k) / 2 ^ k) := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    refine Prod.ext rfl ?_
    dsimp only
    have hsum : ∑ i ∈ s, f i % 2 ^ (k + 1) =
        (∑ i ∈ s, f i % 2 ^ k) + (∑ i ∈ s, ((f i).testBit k).toNat) * 2 ^ k := by
      simp_rw [mod_two_pow_succ_testBit]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsum, ← add_assoc, pow_succ, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ k)]

/-- Exactness of `rippleAddDiv2Pow`: for any finite family of `< 2 ^ B` naturals, rippling column
sums from bit `0` to `B - 1` produces `(initCarry + ∑ i, f i) / 2 ^ B`. -/
theorem rippleAddDiv2Pow_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) {B : ℕ}
    (hB : ∀ i ∈ s, f i < 2 ^ B) (initCarry : ℕ) :
    rippleAddDiv2Pow (fun b => ∑ i ∈ s, ((f i).testBit b).toNat) initCarry B =
      (initCarry + ∑ i ∈ s, f i) / 2 ^ B := by
  unfold rippleAddDiv2Pow
  rw [rippleAddDiv2Pow_iter]
  dsimp only
  congr 2
  exact Finset.sum_congr rfl fun i hi => Nat.mod_eq_of_lt (hB i hi)

/-- LSB-to-MSB bit-by-bit comparison of two `B`-bit integers: `ltStep` updates `lt` whenever the
bits at column `b` disagree. -/
@[expose] def bitsLt (bitA bitB : ℕ → Bool) (B : ℕ) : Bool :=
  ((fun st : ℕ × Bool =>
    let a := bitA st.1
    let b := bitB st.1
    (st.1 + 1, if a = b then st.2 else !a && b))^[B] (0, false)).2

theorem bitsLt_eq_decide_lt {x y B : ℕ} (hx : x < 2 ^ B) (hy : y < 2 ^ B) :
    bitsLt (fun b => x.testBit b) (fun b => y.testBit b) B = decide (x < y) := by
  have hinv : ∀ k, ((fun st : ℕ × Bool =>
      let a := x.testBit st.1
      let b := y.testBit st.1
      (st.1 + 1, if a = b then st.2 else !a && b))^[k] (0, false)) =
      (k, decide (x % 2 ^ k < y % 2 ^ k)) := by
    intro k
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      refine Prod.ext rfl ?_
      dsimp only
      have hxk : x % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      have hyk : y % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      rw [mod_two_pow_succ_testBit x k, mod_two_pow_succ_testBit y k]
      cases hxbit : x.testBit k <;> cases hybit : y.testBit k <;> simp <;> omega
  unfold bitsLt
  rw [hinv B, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-! ### Part 4: Exact CRT Rank, Base Extension, and Zero-Wrap Fractional Approximation -/

section CRT

variable {s : ℕ}

/-- Cofactor `∏_{j ≠ i} ps j` reduced modulo `ps i`. -/
@[expose] def crtCofactorMod (ps : Fin s → ℕ) (i : Fin s) : ℕ :=
  (∏ j ∈ Finset.univ.erase i, ps j) % ps i

theorem crtCofactorMod_eq_mod (ps : Fin s → ℕ) (i : Fin s) :
    crtCofactorMod ps i = (∏ j ∈ Finset.univ.erase i, ps j) % ps i := rfl

/-- Modular inverse of the `i`-th CRT cofactor modulo the prime `ps i`, via Fermat's Little
Theorem (`cofactor ^ (p - 2) mod p`). -/
@[expose] def crtInv (ps : Fin s → ℕ) (i : Fin s) : ℕ :=
  modPow (crtCofactorMod ps i) (ps i - 2) (ps i)

theorem crtInv_eq_modPow (ps : Fin s → ℕ) (i : Fin s) :
    crtInv ps i = modPow (crtCofactorMod ps i) (ps i - 2) (ps i) := rfl

/-- Normalized CRT coefficient `c_i = (r_i * u_i) % ps i ∈ [0, ps i)`. -/
@[expose] def crtCoeff (ps r : Fin s → ℕ) (i : Fin s) : ℕ :=
  (r i * crtInv ps i) % ps i

theorem crtCoeff_eq_mod (ps r : Fin s → ℕ) (i : Fin s) :
    crtCoeff ps r i = (r i * crtInv ps i) % ps i := rfl

/-- Dyadic-scaled CRT term `⌊2 ^ B * c_i / ps i⌋`. -/
@[expose] def crtDyadicTerm (ps r : Fin s → ℕ) (B : ℕ) (i : Fin s) : ℕ :=
  (2 ^ B * crtCoeff ps r i) / ps i

theorem crtDyadicTerm_eq_div (ps r : Fin s → ℕ) (B : ℕ) (i : Fin s) :
    crtDyadicTerm ps r B i = (2 ^ B * crtCoeff ps r i) / ps i := rfl

/-- Sum of dyadic-scaled CRT terms `∑_i ⌊2 ^ B * c_i / ps i⌋`. -/
@[expose] def crtDyadicSum (ps r : Fin s → ℕ) (B : ℕ) : ℕ :=
  ∑ i : Fin s, crtDyadicTerm ps r B i

theorem crtDyadicSum_eq_sum (ps r : Fin s → ℕ) (B : ℕ) :
    crtDyadicSum ps r B = ∑ i : Fin s, crtDyadicTerm ps r B i := rfl

/-- Exact CRT rank `k = ⌊(s + ∑_i ⌊2 ^ B * c_i / ps i⌋) / 2 ^ B⌋`. -/
@[expose] def crtRank (ps r : Fin s → ℕ) (B : ℕ) : ℕ :=
  (s + crtDyadicSum ps r B) / 2 ^ B

theorem crtRank_eq_div (ps r : Fin s → ℕ) (B : ℕ) :
    crtRank ps r B = (s + crtDyadicSum ps r B) / 2 ^ B := rfl

/-- Zero-wrap-around dyadic fractional approximation `(∑_i ⌊2 ^ B * c_i / ps i⌋) % 2 ^ B`. -/
@[expose] def crtFracApprox (ps r : Fin s → ℕ) (B : ℕ) : ℕ :=
  crtDyadicSum ps r B % 2 ^ B

/-- CRT base extension computing `x % q` from residues `(x % ps i)_i` at precision `B`. -/
@[expose] def crtBaseExt (ps r : Fin s → ℕ) (B q : ℕ) : ℕ :=
  let sumMod := (∑ i : Fin s,
    (crtCoeff ps r i * ((∏ j ∈ Finset.univ.erase i, ps j) % q)) % q) % q
  let subMod := (crtRank ps r B * ((∏ i : Fin s, ps i) % q)) % q
  (sumMod + (q - subMod)) % q

theorem crtCoeff_lt {ps r : Fin s → ℕ} {i : Fin s} (hp : 0 < ps i) :
    crtCoeff ps r i < ps i :=
  Nat.mod_lt _ hp

theorem crtDyadicTerm_lt {ps r : Fin s → ℕ} {B : ℕ} {i : Fin s} (hp : 0 < ps i) :
    crtDyadicTerm ps r B i < 2 ^ B := by
  unfold crtDyadicTerm
  rw [Nat.div_lt_iff_lt_mul hp]
  exact Nat.mul_lt_mul_of_pos_left (crtCoeff_lt hp) (by positivity)

theorem crtInv_mul_cofactor_mod {ps : Fin s → ℕ}
    (hp : ∀ i, (ps i).Prime) (hinj : Function.Injective ps) (i : Fin s) :
    (crtInv ps i * (∏ j ∈ Finset.univ.erase i, ps j)) % ps i = 1 := by
  have hpi : (ps i).Prime := hp i
  have : Fact (ps i).Prime := ⟨hpi⟩
  have hndvd : ¬ ps i ∣ ∏ j ∈ Finset.univ.erase i, ps j := by
    have hprod_dvd : ∀ S : Finset (Fin s), ps i ∣ ∏ j ∈ S, ps j → ∃ j ∈ S, ps i ∣ ps j := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; exact absurd h (by simp [hpi.not_dvd_one])
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, hpi.dvd_mul]
        rintro (h1 | h2)
        · exact ⟨a, Finset.mem_insert_self _ _, h1⟩
        · obtain ⟨j, hj, hjd⟩ := ih h2
          exact ⟨j, Finset.mem_insert_of_mem hj, hjd⟩
    intro hdvd
    obtain ⟨j, hj, hjdvd⟩ := hprod_dvd _ hdvd
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have heq : ps i = ps j := (Nat.prime_dvd_prime_iff_eq hpi (hp j)).mp hjdvd
    exact hne (hinj heq.symm)
  set A := ∏ j ∈ Finset.univ.erase i, ps j
  have hA0 : (A : ZMod (ps i)) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hflt : (A : ZMod (ps i)) ^ (ps i - 1) = 1 := ZMod.pow_card_sub_one_eq_one hA0
  have hpow : (A : ZMod (ps i)) ^ (ps i - 2) * (A : ZMod (ps i)) = 1 := by
    rw [← pow_succ, show ps i - 2 + 1 = ps i - 1 by have := hpi.two_le; omega]
    exact hflt
  have hnat : ((A ^ (ps i - 2) * A : ℕ) : ZMod (ps i)) = ((1 : ℕ) : ZMod (ps i)) := by
    push_cast; exact hpow
  have hmod : (A ^ (ps i - 2) * A) % ps i = 1 % ps i := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hnat
  rw [Nat.mod_eq_of_lt hpi.one_lt] at hmod
  unfold crtInv crtCofactorMod
  rw [modPow_eq, Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
  exact hmod

/-- **Exact CRT rank and reconstruction theorem** (building on `Cslib.crt_circle_identity`).
Whenever `0 < s`, `x < P = ∏ ps`, `r i = x % ps i`, and `s * P < 2 ^ B`:
1. `∑ c_i * (P / ps i) = crtRank ps r B * P + x`,
2. `crtRank ps r B < s`,
3. `crtDyadicSum ps r B = crtRank ps r B * 2 ^ B + crtFracApprox ps r B`,
4. `0 ≤ x / P - crtFracApprox / 2 ^ B < s / 2 ^ B` (zero wrap-around for all `x ∈ [0, P)`). -/
theorem crt_exact_identity {ps r : Fin s → ℕ} {x B : ℕ}
    (hs : 0 < s) (hp : ∀ i, (ps i).Prime) (hinj : Function.Injective ps)
    (hx : x < ∏ i : Fin s, ps i) (hr : ∀ i, r i = x % ps i)
    (hB : s * (∏ i : Fin s, ps i) < 2 ^ B) :
    (∑ i : Fin s, crtCoeff ps r i * ∏ j ∈ Finset.univ.erase i, ps j) =
      crtRank ps r B * (∏ i : Fin s, ps i) + x ∧
    crtRank ps r B < s ∧
    crtDyadicSum ps r B = crtRank ps r B * 2 ^ B + crtFracApprox ps r B ∧
    0 ≤ (x : ℚ) / (∏ i : Fin s, ps i : ℕ) - (crtFracApprox ps r B : ℚ) / (2 : ℚ) ^ B ∧
    (x : ℚ) / (∏ i : Fin s, ps i : ℕ) - (crtFracApprox ps r B : ℚ) / (2 : ℚ) ^ B <
      (s : ℚ) / (2 : ℚ) ^ B := by
  set P := ∏ i : Fin s, ps i
  have hPpos : 0 < P := Finset.prod_pos fun i _ => (hp i).pos
  have h2Bpos : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
  have hPposQ : (0 : ℚ) < (P : ℕ) := by exact_mod_cast hPpos
  -- Step 1: Apply `Cslib.crt_circle_identity`.
  have hcop : Pairwise fun i j : Fin s => IsCoprime (ps i : ℤ) (ps j : ℤ) := by
    intro i j hij
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h => hij (hinj h)) |>.isCoprime
  have hcong : ∀ i : Fin s,
      (crtCoeff ps r i : ℤ) * Cslib.crtCofactor (fun j => (ps j : ℤ)) i ≡
        (x : ℤ) [ZMOD (ps i : ℤ)] := by
    intro i
    change ((crtCoeff ps r i : ℤ) * (∏ j ∈ Finset.univ.erase i, (ps j : ℤ))) ≡
      (x : ℤ) [ZMOD (ps i : ℤ)]
    rw [← Nat.cast_prod, ← Nat.cast_mul, Int.natCast_modEq_iff]
    rw [Nat.ModEq, crtCoeff, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc, Nat.mul_mod,
      crtInv_mul_cofactor_mod hp hinj i, mul_one, Nat.mod_mod, hr i, Nat.mod_mod]
  obtain ⟨z, hz⟩ := Cslib.crt_circle_identity (fun i => (ps i : ℤ)) (fun i => (crtCoeff ps r i : ℤ))
    (x : ℤ) (fun i => by exact_mod_cast (hp i).pos) hcop hcong
  have hPcast : (∏ i : Fin s, (ps i : ℤ)) = (P : ℤ) := by simp [P]
  rw [hPcast] at hz
  -- Show `z` is a nonnegative integer `< s`.
  have hsum_nonneg : (0 : ℚ) ≤ ∑ i : Fin s, (crtCoeff ps r i : ℚ) / (ps i : ℚ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hsum_lt_s : (∑ i : Fin s, (crtCoeff ps r i : ℚ) / (ps i : ℚ)) < (s : ℚ) := by
    calc ∑ i : Fin s, (crtCoeff ps r i : ℚ) / (ps i : ℚ)
        < ∑ _i : Fin s, (1 : ℚ) := by
          refine Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩) fun i _ => ?_
          rw [div_lt_one (by exact_mod_cast (hp i).pos)]
          exact_mod_cast crtCoeff_lt (hp i).pos
      _ = (s : ℚ) := by simp
  have hxP_lt_one : (x : ℚ) / (P : ℚ) < 1 := by
    rw [div_lt_one hPposQ]; exact_mod_cast hx
  have hxP_nonneg : (0 : ℚ) ≤ (x : ℚ) / (P : ℚ) := by positivity
  have hz_eq : (∑ i : Fin s, (crtCoeff ps r i : ℚ) / (ps i : ℚ)) = (z : ℚ) + (x : ℚ) / (P : ℚ) := by
    have : (z : ℚ) = (∑ i : Fin s, (crtCoeff ps r i : ℚ) / (ps i : ℚ)) - (x : ℚ) / (P : ℚ) := by
      simpa using hz.symm
    linarith
  have hz_nonneg : 0 ≤ z := by
    have : (-1 : ℚ) < (z : ℚ) := by linarith
    have : (-1 : ℤ) < z := by exact_mod_cast this
    omega
  have hz_lt_s : z < (s : ℤ) := by
    have : (z : ℚ) < (s : ℚ) := by linarith
    exact_mod_cast this
  lift z to ℕ using hz_nonneg with k
  simp only [Int.cast_natCast] at hz_eq
  have hk_lt_s : k < s := by exact_mod_cast hz_lt_s
  -- Exact integer identity `∑ c_i * (P / p_i) = k * P + x`.
  have hIntId : (∑ i : Fin s, crtCoeff ps r i * ∏ j ∈ Finset.univ.erase i, ps j) = k * P + x := by
    have hQ : ((∑ i : Fin s, crtCoeff ps r i * ∏ j ∈ Finset.univ.erase i, ps j : ℕ) : ℚ) =
        ((k * P + x : ℕ) : ℚ) := by
      have hLHS : ((∑ i : Fin s, crtCoeff ps r i * ∏ j ∈ Finset.univ.erase i, ps j : ℕ) : ℚ) =
          (P : ℚ) * ∑ i : Fin s, (crtCoeff ps r i : ℚ) / (ps i : ℚ) := by
        rw [Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : ps i * ∏ j ∈ Finset.univ.erase i, ps j = P :=
          Finset.mul_prod_erase Finset.univ ps (Finset.mem_univ i)
        have hpiQ : (ps i : ℚ) ≠ 0 := by exact_mod_cast (hp i).ne_zero
        have hmulQ : (ps i : ℚ) * (∏ j ∈ Finset.univ.erase i, (ps j : ℚ)) = (P : ℚ) := by
          exact_mod_cast hmul
        rw [← hmulQ]; field_simp
      rw [hLHS, hz_eq]
      push_cast
      field_simp
    exact_mod_cast hQ
  -- Step 2: Dyadic rounding error bounds for `crtDyadicSum`.
  have hterm_bounds : ∀ i : Fin s,
      0 ≤ (2 : ℚ) ^ B * ((crtCoeff ps r i : ℚ) / (ps i : ℚ)) - (crtDyadicTerm ps r B i : ℚ) ∧
      (2 : ℚ) ^ B * ((crtCoeff ps r i : ℚ) / (ps i : ℚ)) - (crtDyadicTerm ps r B i : ℚ) < 1 := by
    intro i
    have hpiQ : (0 : ℚ) < (ps i : ℚ) := by exact_mod_cast (hp i).pos
    have hdivmod : 2 ^ B * crtCoeff ps r i =
        crtDyadicTerm ps r B i * ps i + (2 ^ B * crtCoeff ps r i) % ps i := by
      unfold crtDyadicTerm; linarith [Nat.div_add_mod (2 ^ B * crtCoeff ps r i) (ps i)]
    have hrem : (2 ^ B * crtCoeff ps r i) % ps i < ps i := Nat.mod_lt _ (hp i).pos
    have hdiff : (2 : ℚ) ^ B * ((crtCoeff ps r i : ℚ) / (ps i : ℚ)) -
        (crtDyadicTerm ps r B i : ℚ) =
        (((2 ^ B * crtCoeff ps r i) % ps i : ℕ) : ℚ) / (ps i : ℚ) := by
      have hdmQ : ((2 ^ B * crtCoeff ps r i : ℕ) : ℚ) =
          (crtDyadicTerm ps r B i : ℚ) * (ps i : ℚ) +
            (((2 ^ B * crtCoeff ps r i) % ps i : ℕ) : ℚ) := by exact_mod_cast hdivmod
      have : (2 : ℚ) ^ B * ((crtCoeff ps r i : ℚ) / (ps i : ℚ)) =
          ((2 ^ B * crtCoeff ps r i : ℕ) : ℚ) / (ps i : ℚ) := by push_cast; ring
      rw [this, hdmQ]; field_simp; ring
    rw [hdiff]
    exact ⟨by positivity, (div_lt_one hpiQ).mpr (by exact_mod_cast hrem)⟩
  have hsum_err_lo : (0 : ℚ) ≤
      (2 : ℚ) ^ B * ((k : ℚ) + (x : ℚ) / (P : ℚ)) - (crtDyadicSum ps r B : ℚ) := by
    rw [← hz_eq, Finset.mul_sum, crtDyadicSum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => (hterm_bounds i).1
  have hsum_err_hi :
      (2 : ℚ) ^ B * ((k : ℚ) + (x : ℚ) / (P : ℚ)) - (crtDyadicSum ps r B : ℚ) < (s : ℚ) := by
    rw [← hz_eq, Finset.mul_sum, crtDyadicSum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin s, ((2 : ℚ) ^ B * ((crtCoeff ps r i : ℚ) / (ps i : ℚ)) -
            (crtDyadicTerm ps r B i : ℚ))
        < ∑ _i : Fin s, (1 : ℚ) :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hs⟩⟩) fun i _ =>
            (hterm_bounds i).2
      _ = (s : ℚ) := by simp
  -- Step 3: Show `crtRank ps r B = k`.
  have hB_Q : (s : ℚ) * (P : ℚ) < (2 : ℚ) ^ B := by exact_mod_cast hB
  have hs_lt_2B_div_P : (s : ℚ) < (2 : ℚ) ^ B / (P : ℚ) := by
    rwa [lt_div_iff₀ hPposQ]
  have hx_bound : (2 : ℚ) ^ B * ((x : ℚ) / (P : ℚ)) + (s : ℚ) < (2 : ℚ) ^ B := by
    have hxle : (x : ℚ) ≤ (P : ℚ) - 1 := by
      have : x + 1 ≤ P := hx
      have : (x : ℚ) + 1 ≤ (P : ℚ) := by exact_mod_cast this
      linarith
    have hmul : (2 : ℚ) ^ B * ((x : ℚ) / (P : ℚ)) ≤ (2 : ℚ) ^ B * (((P : ℚ) - 1) / (P : ℚ)) := by
      apply mul_le_mul_of_nonneg_left _ h2Bpos.le
      exact div_le_div_of_nonneg_right hxle hPposQ.le
    have hsub : (2 : ℚ) ^ B * (((P : ℚ) - 1) / (P : ℚ)) = (2 : ℚ) ^ B - (2 : ℚ) ^ B / (P : ℚ) := by
      field_simp
    linarith
  have hrank_lo : k * 2 ^ B ≤ s + crtDyadicSum ps r B := by
    have : ((k * 2 ^ B : ℕ) : ℚ) < ((s + crtDyadicSum ps r B : ℕ) : ℚ) := by
      push_cast; nlinarith
    exact (Nat.cast_lt (α := ℚ).mp this).le
  have hrank_hi : s + crtDyadicSum ps r B < (k + 1) * 2 ^ B := by
    have : ((s + crtDyadicSum ps r B : ℕ) : ℚ) < (((k + 1) * 2 ^ B : ℕ) : ℚ) := by
      push_cast; nlinarith
    exact Nat.cast_lt (α := ℚ).mp this
  have hrank_eq : crtRank ps r B = k := by
    unfold crtRank
    exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hrank_hi))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr hrank_lo)
  -- Step 4: Zero-wrap-around fractional approximation `crtDyadicSum = k * 2^B + crtFracApprox`.
  have hdiv_eq : crtDyadicSum ps r B / 2 ^ B = k := by
    rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · have hc0 : ∀ i, crtCoeff ps r i = 0 := fun i => by simp [crtCoeff, hr i]
      have hsum0 : crtDyadicSum ps r B = 0 := by
        simp [crtDyadicSum, crtDyadicTerm, hc0]
      have hk0 : k = 0 := by
        have hkp : k * P = 0 := by
          have := hIntId.symm
          simp only [hc0, zero_mul, Finset.sum_const_zero, add_zero] at this
          exact this
        rcases Nat.mul_eq_zero.mp hkp with h | h
        · exact h
        · omega
      rw [hsum0, hk0, Nat.zero_div]
    · have h1le : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hxpos
      have hx_big : (s : ℚ) < (2 : ℚ) ^ B * ((x : ℚ) / (P : ℚ)) := by
        calc (s : ℚ) < (2 : ℚ) ^ B / (P : ℚ) := hs_lt_2B_div_P
          _ = (2 : ℚ) ^ B * ((1 : ℚ) / (P : ℚ)) := by ring
          _ ≤ (2 : ℚ) ^ B * ((x : ℚ) / (P : ℚ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1le hPposQ.le) h2Bpos.le
      have hlo : k * 2 ^ B ≤ crtDyadicSum ps r B := by
        have : ((k * 2 ^ B : ℕ) : ℚ) < (crtDyadicSum ps r B : ℚ) := by push_cast; linarith
        exact (Nat.cast_lt (α := ℚ).mp this).le
      have hhi : crtDyadicSum ps r B < (k + 1) * 2 ^ B := by
        have : (crtDyadicSum ps r B : ℚ) < (((k + 1) * 2 ^ B : ℕ) : ℚ) := by
          push_cast; nlinarith
        exact Nat.cast_lt (α := ℚ).mp this
      exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hhi))
        ((Nat.le_div_iff_mul_le (by positivity)).mpr hlo)
  have hdecomp : crtDyadicSum ps r B = k * 2 ^ B + crtFracApprox ps r B := by
    unfold crtFracApprox
    rw [← hdiv_eq, mul_comm (crtDyadicSum ps r B / 2 ^ B)]
    exact (Nat.div_add_mod _ _).symm
  have hfrac_lo : 0 ≤ (x : ℚ) / (P : ℕ) - (crtFracApprox ps r B : ℚ) / (2 : ℚ) ^ B := by
    have h1 : (crtDyadicSum ps r B : ℚ) = (k : ℚ) * (2 : ℚ) ^ B + (crtFracApprox ps r B : ℚ) := by
      exact_mod_cast hdecomp
    have h2 : (crtFracApprox ps r B : ℚ) ≤ (2 : ℚ) ^ B * ((x : ℚ) / (P : ℚ)) := by linarith
    have h3 : (crtFracApprox ps r B : ℚ) / (2 : ℚ) ^ B ≤ (x : ℚ) / (P : ℚ) := by
      rwa [div_le_iff₀ h2Bpos, mul_comm]
    linarith
  have hfrac_hi : (x : ℚ) / (P : ℕ) - (crtFracApprox ps r B : ℚ) / (2 : ℚ) ^ B <
      (s : ℚ) / (2 : ℚ) ^ B := by
    have h1 : (crtDyadicSum ps r B : ℚ) = (k : ℚ) * (2 : ℚ) ^ B + (crtFracApprox ps r B : ℚ) := by
      exact_mod_cast hdecomp
    have h2 : (2 : ℚ) ^ B * ((x : ℚ) / (P : ℚ)) - (crtFracApprox ps r B : ℚ) < (s : ℚ) := by
      linarith
    have h3 : (2 : ℚ) ^ B * ((x : ℚ) / (P : ℚ) - (crtFracApprox ps r B : ℚ) / (2 : ℚ) ^ B) <
        (s : ℚ) := by
      have : (2 : ℚ) ^ B * ((x : ℚ) / (P : ℚ) - (crtFracApprox ps r B : ℚ) / (2 : ℚ) ^ B) =
          (2 : ℚ) ^ B * ((x : ℚ) / (P : ℚ)) - (crtFracApprox ps r B : ℚ) := by field_simp
      linarith
    rwa [lt_div_iff₀ h2Bpos, mul_comm]
  rw [hrank_eq]
  exact ⟨hIntId, hk_lt_s, hdecomp, hfrac_lo, hfrac_hi⟩

/-- **Exact CRT Base Extension**: `crtBaseExt ps r B q = x % q` for any modulus `q ≥ 1`. -/
theorem crtBaseExt_eq {ps r : Fin s → ℕ} {x B q : ℕ}
    (hs : 0 < s) (hp : ∀ i, (ps i).Prime) (hinj : Function.Injective ps)
    (hx : x < ∏ i : Fin s, ps i) (hr : ∀ i, r i = x % ps i)
    (hB : s * (∏ i : Fin s, ps i) < 2 ^ B) (hq : 0 < q) :
    crtBaseExt ps r B q = x % q := by
  obtain ⟨hId, -, -, -, -⟩ := crt_exact_identity hs hp hinj hx hr hB
  unfold crtBaseExt
  set S := ∑ i : Fin s, crtCoeff ps r i * ∏ j ∈ Finset.univ.erase i, ps j
  set K := crtRank ps r B * (∏ i : Fin s, ps i)
  have hSmod : (∑ i : Fin s,
      (crtCoeff ps r i * ((∏ j ∈ Finset.univ.erase i, ps j) % q)) % q) % q = S % q := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hKmod : (crtRank ps r B * ((∏ i : Fin s, ps i) % q)) % q = K % q := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hSmod, hKmod, hId]
  have hKlt : K % q < q := Nat.mod_lt K hq
  have h2 : ((K + x) % q + (q - K % q)) % q = ((K % q + x % q) % q + (q - K % q)) % q := by
    rw [Nat.add_mod K x]
  rw [h2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show K % q + x % q + (q - K % q) = x % q + q by omega, Nat.add_mod_right, Nat.mod_mod]

/-- Exact comparison of two CRR integers `x, y < P` via their dyadic fractional approximations
when `4 * s * P < 2 ^ B`. -/
theorem crtFracApprox_lt_iff {ps : Fin s → ℕ} {x y B : ℕ}
    (hs : 0 < s) (hp : ∀ i, (ps i).Prime) (hinj : Function.Injective ps)
    (hx : x < ∏ i : Fin s, ps i) (hy : y < ∏ i : Fin s, ps i)
    (hB : 4 * s * (∏ i : Fin s, ps i) < 2 ^ B) :
    crtFracApprox ps (fun i => x % ps i) B < crtFracApprox ps (fun i => y % ps i) B ↔ x < y := by
  set P := ∏ i : Fin s, ps i
  have hPpos : (0 : ℚ) < (P : ℕ) := by exact_mod_cast Finset.prod_pos fun i _ => (hp i).pos
  have h2Bpos : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
  have hBs : s * P < 2 ^ B := lt_of_le_of_lt (Nat.mul_le_mul_right P (by omega : s ≤ 4 * s)) hB
  obtain ⟨-, -, -, hxlo, hxhi⟩ := crt_exact_identity hs hp hinj hx (fun _ => rfl) hBs
  obtain ⟨-, -, -, hylo, hyhi⟩ := crt_exact_identity hs hp hinj hy (fun _ => rfl) hBs
  have hgap : (s : ℚ) / (2 : ℚ) ^ B < (1 : ℚ) / (P : ℚ) := by
    rw [div_lt_div_iff₀ h2Bpos hPpos, one_mul]
    have h4 : (4 * s * P : ℚ) < (2 : ℚ) ^ B := by exact_mod_cast hB
    have hsp : (0 : ℚ) ≤ (s : ℚ) * (P : ℚ) := by positivity
    linarith
  set fx := crtFracApprox ps (fun i => x % ps i) B
  set fy := crtFracApprox ps (fun i => y % ps i) B
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact lt_irrefl _ hlt
    · have h1 : (y : ℚ) + 1 ≤ (x : ℚ) := by exact_mod_cast hgt
      have hdiff : (1 : ℚ) / (P : ℚ) ≤ (x : ℚ) / (P : ℚ) - (y : ℚ) / (P : ℚ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hPpos.le
      have hfl : (fx : ℚ) / (2 : ℚ) ^ B < (fy : ℚ) / (2 : ℚ) ^ B :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) h2Bpos
      linarith
  · intro hlt
    have h1 : (x : ℚ) + 1 ≤ (y : ℚ) := by exact_mod_cast hlt
    have hdiff : (1 : ℚ) / (P : ℚ) ≤ (y : ℚ) / (P : ℚ) - (x : ℚ) / (P : ℚ) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hPpos.le
    have hfl : (fx : ℚ) / (2 : ℚ) ^ B < (fy : ℚ) / (2 : ℚ) ^ B := by linarith
    have : (fx : ℚ) < (fy : ℚ) := (div_lt_div_iff_of_pos_right h2Bpos).mp hfl
    exact_mod_cast this

end CRT

/-! ### Part 5: Telescoping Prime-Block Bit Extraction (`crrBit`) -/

/-- Exact telescoping identity for `1 / 2 ^ K`: given any `T` positive block moduli `D r` and
exponents `L r ≥ K` with `v r = D r - 2 ^ (L r)`,
`1 / 2 ^ K = ∑_{j < T} (2 ^ (L j - K) * ∏_{r < j} v r) / (∏_{r ≤ j} D r) +
  (∏_{r < T} (v r / D r)) / 2 ^ K`. -/
theorem telescoping_two_pow_inv {K : ℕ} (D L : ℕ → ℕ)
    (hDpos : ∀ r, 0 < D r) (hKL : ∀ r, K ≤ L r) (hLD : ∀ r, 2 ^ L r ≤ D r) (T : ℕ) :
    (1 : ℚ) / (2 : ℚ) ^ K =
      (∑ j ∈ Finset.range T,
        ((2 ^ (L j - K) * ∏ r ∈ Finset.range j, (D r - 2 ^ L r) : ℕ) : ℚ) /
          ((∏ r ∈ Finset.range (j + 1), D r : ℕ) : ℚ)) +
      (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) / (2 : ℚ) ^ K := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hD_T : (D T : ℚ) ≠ 0 := by exact_mod_cast (hDpos T).ne'
    have h2K : (2 : ℚ) ^ K ≠ 0 := by positivity
    have hstep : (1 : ℚ) / (2 : ℚ) ^ K =
        ((2 ^ (L T - K) : ℕ) : ℚ) / (D T : ℚ) +
          (((D T - 2 ^ L T : ℕ) : ℚ) / (D T : ℚ)) / (2 : ℚ) ^ K := by
      have hsub : ((D T - 2 ^ L T : ℕ) : ℚ) = (D T : ℚ) - (2 : ℚ) ^ L T := by
        rw [Nat.cast_sub (hLD T)]; push_cast; rfl
      have hpow : (2 : ℚ) ^ (L T - K) * (2 : ℚ) ^ K = (2 : ℚ) ^ L T := by
        rw [← pow_add, Nat.sub_add_cancel (hKL T)]
      rw [hsub]
      push_cast
      field_simp
      linarith
    have hprod_eq : (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) =
        ((∏ r ∈ Finset.range T, (D r - 2 ^ L r) : ℕ) : ℚ) /
          ((∏ r ∈ Finset.range T, D r : ℕ) : ℚ) := by
      rw [Finset.prod_div_distrib]; push_cast; rfl
    have hPne : ((∏ r ∈ Finset.range T, D r : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos fun r _ => hDpos r).ne'
    have hprod_succ : ((∏ r ∈ Finset.range (T + 1), D r : ℕ) : ℚ) =
        ((∏ r ∈ Finset.range T, D r : ℕ) : ℚ) * (D T : ℚ) := by
      rw [Finset.prod_range_succ]; push_cast; rfl
    have hsplit : (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) / (2 : ℚ) ^ K =
        ((2 ^ (L T - K) * ∏ r ∈ Finset.range T, (D r - 2 ^ L r) : ℕ) : ℚ) /
          ((∏ r ∈ Finset.range (T + 1), D r : ℕ) : ℚ) +
        ((∏ r ∈ Finset.range (T + 1), ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ))) / (2 : ℚ) ^ K := by
      calc (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) / (2 : ℚ) ^ K
          = (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) *
              ((1 : ℚ) / (2 : ℚ) ^ K) := by ring
        _ = (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) *
              (((2 ^ (L T - K) : ℕ) : ℚ) / (D T : ℚ) +
                (((D T - 2 ^ L T : ℕ) : ℚ) / (D T : ℚ)) / (2 : ℚ) ^ K) := by rw [hstep]
        _ = ((2 ^ (L T - K) * ∏ r ∈ Finset.range T, (D r - 2 ^ L r) : ℕ) : ℚ) /
              ((∏ r ∈ Finset.range (T + 1), D r : ℕ) : ℚ) +
            ((∏ r ∈ Finset.range (T + 1), ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ))) /
              (2 : ℚ) ^ K := by
            rw [mul_add, hprod_succ, Finset.prod_range_succ]
            congr 1
            · rw [hprod_eq]; push_cast; field_simp
            · ring
    rw [ih, hsplit, Finset.sum_range_succ, add_assoc]

/-- Prime indexing for the telescoping blocks: block `r` uses `s` consecutive odd primes starting
at offset `base + r * s`. -/
@[expose] noncomputable def blockPrime (base s r j : ℕ) : ℕ :=
  oddPrime (base + r * s + j)

theorem blockPrime_eq (base s r j : ℕ) : blockPrime base s r j = oddPrime (base + r * s + j) := rfl

/-- Product of the `s` odd primes in block `r`. -/
@[expose] noncomputable def blockMod (base s r : ℕ) : ℕ :=
  ∏ j ∈ Finset.range s, blockPrime base s r j

theorem blockMod_eq_prod (base s r : ℕ) :
    blockMod base s r = ∏ j ∈ Finset.range s, blockPrime base s r j := rfl

/-- Cumulative prime tuple `P_j = D_0 ⋯ D_j` of `(j + 1) * s` distinct odd primes. -/
@[expose] noncomputable def cumPrimes (base s j : ℕ) : Fin ((j + 1) * s) → ℕ :=
  fun idx => oddPrime (base + idx.val)

theorem cumPrimes_apply (base s j : ℕ) (idx : Fin ((j + 1) * s)) :
    cumPrimes base s j idx = oddPrime (base + idx.val) := rfl

theorem prod_cumPrimes_eq (base s j : ℕ) :
    (∏ idx : Fin ((j + 1) * s), cumPrimes base s j idx) =
      ∏ r ∈ Finset.range (j + 1), blockMod base s r := by
  induction j with
  | zero =>
    unfold cumPrimes blockMod blockPrime
    rw [Fin.prod_univ_eq_prod_range (fun idx => oddPrime (base + idx))]
    simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih]
    unfold cumPrimes blockMod blockPrime
    rw [Fin.prod_univ_eq_prod_range (fun idx => oddPrime (base + idx)),
      Fin.prod_univ_eq_prod_range (fun idx => oddPrime (base + idx))]
    have hsplit : (j + 1 + 1) * s = (j + 1) * s + s := by ring
    rw [hsplit, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun idx _ => ?_
    simp [add_assoc]

theorem blockMod_ge_three_pow (base s r : ℕ) : 3 ^ s ≤ blockMod base s r := by
  unfold blockMod
  calc 3 ^ s = ∏ _j ∈ Finset.range s, 3 := by simp
    _ ≤ ∏ j ∈ Finset.range s, blockPrime base s r j :=
        Finset.prod_le_prod fun j _ => by
          unfold blockPrime; have := oddPrime_ge (base + r * s + j); omega

private theorem odd_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, Odd (f i)) : Odd (∏ i ∈ S, f i) :=
  Finset.prod_induction f Odd (fun _ _ ha hb => ha.mul hb) odd_one hf

theorem blockMod_odd (base s r : ℕ) : Odd (blockMod base s r) :=
  odd_finset_prod _ _ fun _ _ => oddPrime_odd _

/-- **Exact Logspace Bit-Extraction Formula for Odd-Prime CRR**.
Given `x < M = ∏_{i < m} oddPrime i < 2 ^ N` and a bit position `K < N`, let:
- `s = K + 1`, `T = N + 4`,
- `D r = blockMod m s r`, `L r = Nat.log 2 (D r)`,
- `A j = x * (∏_{r < j} (D r - 2 ^ L r)) * 2 ^ (L j - K)`,
- `R_j = A j % P_j` where `P_j = ∏_{r ≤ j} D r` (product of `(j + 1) * s` odd primes `cumPrimes`),
- precision `B` satisfying `2 ^ B > 16 * 2 ^ K * T * (T * s) * P_{T - 1}` (and `K + 2 ≤ B`).

Then the single ripple-carry quotient
`I_tot = (2 ^ (B - (K + 2)) + ∑_{j < T} crtDyadicSum (cumPrimes m s j) (A j % ·) B) / 2 ^ B`
satisfies:
`(x / 2 ^ K) % 2 = (I_tot + ∑_{j < T} (crtRank_j + crtBaseExt_j(2))) % 2`. -/
theorem crrBit_exact_parity {base N K B x : ℕ}
    (hx : x < 2 ^ N)
    (hB_ge : K + 2 ≤ B)
    (hB_big : 16 * 2 ^ K * (N + 4) * ((N + 4) * (K + 1)) *
      (∏ r ∈ Finset.range (N + 4), blockMod base (K + 1) r) < 2 ^ B) :
    let s := K + 1
    let T := N + 4
    let D := blockMod base s
    let L := fun r => Nat.log 2 (D r)
    let A := fun j => x * (∏ r ∈ Finset.range j, (D r - 2 ^ L r)) * 2 ^ (L j - K)
    let rA := fun j (idx : Fin ((j + 1) * s)) => A j % cumPrimes base s j idx
    let I_tot :=
      (2 ^ (B - (K + 2)) +
        ∑ j ∈ Finset.range T, crtDyadicSum (cumPrimes base s j) (rA j) B) / 2 ^ B
    (x / 2 ^ K) % 2 =
      (I_tot + ∑ j ∈ Finset.range T,
        (crtRank (cumPrimes base s j) (rA j) B +
          crtBaseExt (cumPrimes base s j) (rA j) B 2)) % 2 := by
  dsimp only
  set s := K + 1
  set T := N + 4
  set D := blockMod base s
  set L := fun r => Nat.log 2 (D r)
  set P := fun j => ∏ r ∈ Finset.range (j + 1), D r
  set A := fun j => x * (∏ r ∈ Finset.range j, (D r - 2 ^ L r)) * 2 ^ (L j - K)
  set rA := fun j (idx : Fin ((j + 1) * s)) => A j % cumPrimes base s j idx
  have hDpos : ∀ r, 0 < D r := fun r =>
    lt_of_lt_of_le (by positivity) (blockMod_ge_three_pow base s r)
  have hD_gt_pow : ∀ r, 2 ^ (K + 1) < D r := fun r =>
    lt_of_lt_of_le (Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega))
      (blockMod_ge_three_pow base s r)
  have hKL_strict : ∀ r, K + 1 ≤ L r := fun r =>
    Nat.le_log_of_pow_le one_lt_two (hD_gt_pow r).le
  have hKL : ∀ r, K ≤ L r := fun r => by have := hKL_strict r; omega
  have hLD : ∀ r, 2 ^ L r ≤ D r := fun r => Nat.pow_log_le_self 2 (hDpos r).ne'
  have hDL : ∀ r, D r < 2 ^ (L r + 1) := fun r => Nat.lt_pow_succ_log_self one_lt_two (D r)
  have hPpos : ∀ j, 0 < P j := fun j => Finset.prod_pos fun r _ => hDpos r
  have hPodd : ∀ j, Odd (P j) := fun j => odd_finset_prod _ _ fun r _ => blockMod_odd base s r
  have hPmono : ∀ j < T, P j ≤ ∏ r ∈ Finset.range T, D r := by
    intro j hj
    have hsub : Finset.range (j + 1) ⊆ Finset.range T := Finset.range_mono (by omega)
    rw [← Finset.prod_sdiff hsub]
    exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun r _ => hDpos r)
  -- Apply CRT theorem to `R_j = A j % P j` for every `j < T`.
  have hcrt : ∀ j < T,
      let Rj := A j % P j
      crtDyadicSum (cumPrimes base s j) (rA j) B =
        crtRank (cumPrimes base s j) (rA j) B * 2 ^ B +
          crtFracApprox (cumPrimes base s j) (rA j) B ∧
      0 ≤ (Rj : ℚ) / (P j : ℕ) - (crtFracApprox (cumPrimes base s j) (rA j) B : ℚ) / (2 : ℚ) ^ B ∧
      (Rj : ℚ) / (P j : ℕ) - (crtFracApprox (cumPrimes base s j) (rA j) B : ℚ) / (2 : ℚ) ^ B <
        (((j + 1) * s : ℕ) : ℚ) / (2 : ℚ) ^ B ∧
      crtBaseExt (cumPrimes base s j) (rA j) B 2 = Rj % 2 := by
    intro j hj
    have hprod : ∏ idx : Fin ((j + 1) * s), cumPrimes base s j idx = P j :=
      prod_cumPrimes_eq base s j
    have hrEq : ∀ idx : Fin ((j + 1) * s), rA j idx = (A j % P j) % cumPrimes base s j idx := by
      intro idx
      have hdvd : cumPrimes base s j idx ∣ P j := by
        rw [← hprod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ idx)
      exact (Nat.mod_mod_of_dvd (A j) hdvd).symm
    have hBj : ((j + 1) * s) * (∏ idx : Fin ((j + 1) * s), cumPrimes base s j idx) < 2 ^ B := by
      rw [hprod]
      have h1 : (j + 1) * s ≤ T * s := Nat.mul_le_mul_right s (by omega)
      have h2 := hPmono j hj
      have h3 : ((j + 1) * s) * P j ≤ (T * s) * (∏ r ∈ Finset.range T, D r) :=
        Nat.mul_le_mul h1 h2
      have h4 : 1 ≤ 16 * 2 ^ K * T := by
        have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
        have : 1 ≤ T := by omega
        nlinarith
      calc ((j + 1) * s) * P j
          ≤ 1 * ((T * s) * (∏ r ∈ Finset.range T, D r)) := by simpa using h3
        _ ≤ (16 * 2 ^ K * T) * ((T * s) * (∏ r ∈ Finset.range T, D r)) :=
            Nat.mul_le_mul_right _ h4
        _ = 16 * 2 ^ K * T * (T * s) * (∏ r ∈ Finset.range T, D r) := by ring
        _ < 2 ^ B := hB_big
    have hhp : ∀ idx : Fin ((j + 1) * s), (cumPrimes base s j idx).Prime := fun idx =>
      oddPrime_prime _
    have hhinj : Function.Injective (cumPrimes base s j) := fun a b hab =>
      Fin.ext (by have := oddPrime_injective hab; omega)
    have hRlt : A j % P j < ∏ idx : Fin ((j + 1) * s), cumPrimes base s j idx := by
      rw [hprod]; exact Nat.mod_lt _ (hPpos j)
    obtain ⟨-, -, hdec, hlo, hhi⟩ := crt_exact_identity (by positivity) hhp hhinj hRlt hrEq hBj
    have hbe := crtBaseExt_eq (by positivity) hhp hhinj hRlt hrEq hBj (by decide : 0 < 2)
    rw [hprod] at hlo hhi
    exact ⟨hdec, hlo, hhi, hbe⟩
  -- Telescoping bound on `S_rat = ∑_{j < T} A j / P j = x / 2^K - tail`.
  have htele := congrArg ((x : ℚ) * ·) (telescoping_two_pow_inv D L hDpos hKL hLD T)
  have hSrat : (x : ℚ) / (2 : ℚ) ^ K =
      (∑ j ∈ Finset.range T, (A j : ℚ) / (P j : ℚ)) +
        ((x : ℚ) / (2 : ℚ) ^ K) *
          (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) := by
    conv_lhs => rw [show (x : ℚ) / (2 : ℚ) ^ K = (x : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ K) by ring]
    rw [htele, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [A, P]; push_cast; ring
    · ring
  -- Bound the tail: `0 ≤ tail < 1 / 2 ^ (K + 4)`.
  set tail := ((x : ℚ) / (2 : ℚ) ^ K) *
      (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ))
  have htail_nonneg : 0 ≤ tail := Finset.prod_nonneg (fun _ _ => by positivity) |>
    mul_nonneg (by positivity)
  have htail_lt : tail < (1 : ℚ) / (2 : ℚ) ^ (K + 4) := by
    have hfac : ∀ r, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ) < (1 : ℚ) / 2 := by
      intro r
      have hDrPos : (0 : ℚ) < (D r : ℚ) := by exact_mod_cast hDpos r
      rw [div_lt_div_iff₀ hDrPos (by norm_num : (0 : ℚ) < 2)]
      have hlt : 2 * (D r - 2 ^ L r) < D r := by
        have h1 := hLD r
        have h2 := hDL r
        rw [pow_succ] at h2
        omega
      exact_mod_cast (by simpa [mul_comm] using hlt : (D r - 2 ^ L r) * 2 < 1 * D r)
    have hprod_lt : (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) <
        (1 : ℚ) / (2 : ℚ) ^ T := by
      have haux : ∀ n, 1 ≤ n →
          (∏ r ∈ Finset.range n, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) <
            (1 : ℚ) / (2 : ℚ) ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          rw [Finset.prod_range_succ, pow_succ]
          rcases Nat.eq_zero_or_pos n with rfl | hn'
          · simpa using hfac 0
          · have h1 := ih hn'
            have h2 := hfac n
            have hnn : (0 : ℚ) ≤ ∏ r ∈ Finset.range n, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ) :=
              Finset.prod_nonneg fun _ _ => by positivity
            calc (∏ r ∈ Finset.range n, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) *
                  (((D n - 2 ^ L n : ℕ) : ℚ) / (D n : ℚ))
                < ((1 : ℚ) / (2 : ℚ) ^ n) * ((1 : ℚ) / 2) :=
                  mul_lt_mul'' h1 h2 hnn (by positivity)
              _ = (1 : ℚ) / ((2 : ℚ) ^ n * 2) := by ring
      exact haux T (by omega)
    have hx_lt_2N : (x : ℚ) < (2 : ℚ) ^ N := by exact_mod_cast hx
    have h2Kpos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
    calc tail
        ≤ ((2 : ℚ) ^ N / (2 : ℚ) ^ K) *
            (∏ r ∈ Finset.range T, ((D r - 2 ^ L r : ℕ) : ℚ) / (D r : ℚ)) := by
          apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => by positivity)
          exact div_le_div_of_nonneg_right hx_lt_2N.le h2Kpos.le
      _ < ((2 : ℚ) ^ N / (2 : ℚ) ^ K) * ((1 : ℚ) / (2 : ℚ) ^ T) :=
          mul_lt_mul_of_pos_left hprod_lt (by positivity)
      _ = (1 : ℚ) / (2 : ℚ) ^ (K + 4) := by
          simp only [T, pow_add]; field_simp
  -- Split `A j = Q j * P j + R j`.
  set Q := fun j => A j / P j
  set R := fun j => A j % P j
  have hAQ : ∑ j ∈ Finset.range T, (A j : ℚ) / (P j : ℚ) =
      ((∑ j ∈ Finset.range T, Q j : ℕ) : ℚ) +
        ∑ j ∈ Finset.range T, (R j : ℚ) / (P j : ℚ) := by
    rw [Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdiv : A j = Q j * P j + R j := by
      dsimp only [Q, R]; linarith [Nat.div_add_mod (A j) (P j)]
    have hPj : (P j : ℚ) ≠ 0 := by exact_mod_cast (hPpos j).ne'
    have hdivQ : (A j : ℚ) = (Q j : ℚ) * (P j : ℚ) + (R j : ℚ) := by exact_mod_cast hdiv
    rw [hdivQ]; field_simp
  -- Sum the CRT fractional approximation errors across `j < T`.
  set Fsum := ∑ j ∈ Finset.range T, crtFracApprox (cumPrimes base s j) (rA j) B
  have hFerr_lo : (0 : ℚ) ≤
      (∑ j ∈ Finset.range T, (R j : ℚ) / (P j : ℚ)) - (Fsum : ℚ) / (2 : ℚ) ^ B := by
    rw [show (Fsum : ℚ) / (2 : ℚ) ^ B =
        ∑ j ∈ Finset.range T, (crtFracApprox (cumPrimes base s j) (rA j) B : ℚ) / (2 : ℚ) ^ B by
      simp only [Fsum, Nat.cast_sum, Finset.sum_div], ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun j hj => (hcrt j (Finset.mem_range.mp hj)).2.1
  have hFerr_hi :
      (∑ j ∈ Finset.range T, (R j : ℚ) / (P j : ℚ)) - (Fsum : ℚ) / (2 : ℚ) ^ B <
        (1 : ℚ) / (2 : ℚ) ^ (K + 4) := by
    rw [show (Fsum : ℚ) / (2 : ℚ) ^ B =
        ∑ j ∈ Finset.range T, (crtFracApprox (cumPrimes base s j) (rA j) B : ℚ) / (2 : ℚ) ^ B by
      simp only [Fsum, Nat.cast_sum, Finset.sum_div], ← Finset.sum_sub_distrib]
    have h1 : ∑ j ∈ Finset.range T,
        ((R j : ℚ) / (P j : ℚ) - (crtFracApprox (cumPrimes base s j) (rA j) B : ℚ) / (2 : ℚ) ^ B) <
        ∑ j ∈ Finset.range T, ((((j + 1) * s : ℕ) : ℚ) / (2 : ℚ) ^ B) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j hj =>
        (hcrt j (Finset.mem_range.mp hj)).2.2.1
    have h2 : ∑ j ∈ Finset.range T, ((((j + 1) * s : ℕ) : ℚ) / (2 : ℚ) ^ B) ≤
        ((T * (T * s) : ℕ) : ℚ) / (2 : ℚ) ^ B := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc ∑ j ∈ Finset.range T, (((j + 1) * s : ℕ) : ℚ)
          ≤ ∑ _j ∈ Finset.range T, ((T * s : ℕ) : ℚ) :=
            Finset.sum_le_sum fun j hj => by
              have hjl := Finset.mem_range.mp hj
              exact_mod_cast Nat.mul_le_mul_right s (by omega : j + 1 ≤ T)
        _ = ((T * (T * s) : ℕ) : ℚ) := by simp
    have h3 : ((T * (T * s) : ℕ) : ℚ) / (2 : ℚ) ^ B < (1 : ℚ) / (2 : ℚ) ^ (K + 4) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      have hP1 : 1 ≤ ∏ r ∈ Finset.range T, D r := Finset.prod_pos fun r _ => hDpos r
      have hnat : T * (T * s) * 2 ^ (K + 4) < 2 ^ B := by
        calc T * (T * s) * 2 ^ (K + 4)
            = 16 * 2 ^ K * T * (T * s) * 1 := by rw [pow_add]; ring
          _ ≤ 16 * 2 ^ K * T * (T * s) * (∏ r ∈ Finset.range T, D r) :=
              Nat.mul_le_mul_left _ hP1
          _ < 2 ^ B := hB_big
      exact_mod_cast hnat
    linarith
  -- Deduce exact integer quotient `(2^(B - (K + 2)) + Fsum) / 2^B = x / 2^K - ∑ Q j`.
  set Inum := (2 ^ (B - (K + 2)) + Fsum) / 2 ^ B
  have hshift : ((2 ^ (B - (K + 2)) : ℕ) : ℚ) / (2 : ℚ) ^ B = (1 : ℚ) / (2 : ℚ) ^ (K + 2) := by
    have hBsplit : (2 : ℚ) ^ B = (2 : ℚ) ^ (B - (K + 2)) * (2 : ℚ) ^ (K + 2) := by
      rw [← pow_add, Nat.sub_add_cancel hB_ge]
    rw [hBsplit]; push_cast; field_simp
  have hx_div_mod : (x : ℚ) / (2 : ℚ) ^ K =
      ((x / 2 ^ K : ℕ) : ℚ) + ((x % 2 ^ K : ℕ) : ℚ) / (2 : ℚ) ^ K := by
    have hdm : x = (x / 2 ^ K) * 2 ^ K + x % 2 ^ K := by linarith [Nat.div_add_mod x (2 ^ K)]
    have hdmQ : (x : ℚ) = ((x / 2 ^ K : ℕ) : ℚ) * (2 : ℚ) ^ K + ((x % 2 ^ K : ℕ) : ℚ) := by
      exact_mod_cast hdm
    rw [hdmQ]; field_simp
  have hxmod_hi : ((x % 2 ^ K : ℕ) : ℚ) / (2 : ℚ) ^ K ≤ 1 - (1 : ℚ) / (2 : ℚ) ^ K := by
    have hlt : x % 2 ^ K + 1 ≤ 2 ^ K := Nat.mod_lt x (by positivity)
    have hltQ : ((x % 2 ^ K : ℕ) : ℚ) ≤ (2 : ℚ) ^ K - 1 := by
      have : ((x % 2 ^ K : ℕ) : ℚ) + 1 ≤ (2 : ℚ) ^ K := by exact_mod_cast hlt
      linarith
    have h2K : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
    calc ((x % 2 ^ K : ℕ) : ℚ) / (2 : ℚ) ^ K
        ≤ ((2 : ℚ) ^ K - 1) / (2 : ℚ) ^ K := div_le_div_of_nonneg_right hltQ h2K.le
      _ = 1 - (1 : ℚ) / (2 : ℚ) ^ K := by field_simp
  have h2K4 : (1 : ℚ) / (2 : ℚ) ^ (K + 4) + (1 : ℚ) / (2 : ℚ) ^ (K + 4) <
      (1 : ℚ) / (2 : ℚ) ^ (K + 2) := by
    have h2Kpos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
    rw [pow_add, pow_add]
    field_simp
    norm_num
  have h2K2 : (1 : ℚ) / (2 : ℚ) ^ (K + 2) < (1 : ℚ) / (2 : ℚ) ^ K := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by omega)
  have htot_lo : ((x / 2 ^ K : ℕ) : ℚ) <
      ((∑ j ∈ Finset.range T, Q j : ℕ) : ℚ) +
        ((2 ^ (B - (K + 2)) + Fsum : ℕ) : ℚ) / (2 : ℚ) ^ B := by
    have hadd : ((2 ^ (B - (K + 2)) + Fsum : ℕ) : ℚ) / (2 : ℚ) ^ B =
        (1 : ℚ) / (2 : ℚ) ^ (K + 2) + (Fsum : ℚ) / (2 : ℚ) ^ B := by
      rw [Nat.cast_add, add_div, hshift]
    rw [hadd]
    have hxm : (0 : ℚ) ≤ ((x % 2 ^ K : ℕ) : ℚ) / (2 : ℚ) ^ K := by positivity
    linarith
  have htot_hi :
      ((∑ j ∈ Finset.range T, Q j : ℕ) : ℚ) +
        ((2 ^ (B - (K + 2)) + Fsum : ℕ) : ℚ) / (2 : ℚ) ^ B <
        ((x / 2 ^ K : ℕ) : ℚ) + 1 := by
    have hadd : ((2 ^ (B - (K + 2)) + Fsum : ℕ) : ℚ) / (2 : ℚ) ^ B =
        (1 : ℚ) / (2 : ℚ) ^ (K + 2) + (Fsum : ℚ) / (2 : ℚ) ^ B := by
      rw [Nat.cast_add, add_div, hshift]
    rw [hadd]
    linarith
  have hQ_le : ∑ j ∈ Finset.range T, Q j ≤ x / 2 ^ K := by
    have h1 : ((∑ j ∈ Finset.range T, Q j : ℕ) : ℚ) < ((x / 2 ^ K : ℕ) : ℚ) + 1 := by
      have : (0 : ℚ) ≤ ((2 ^ (B - (K + 2)) + Fsum : ℕ) : ℚ) / (2 : ℚ) ^ B := by positivity
      linarith
    have h2 : ∑ j ∈ Finset.range T, Q j < x / 2 ^ K + 1 := by exact_mod_cast h1
    omega
  have hInum_eq : ∑ j ∈ Finset.range T, Q j + Inum = x / 2 ^ K := by
    have h2Bpos : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
    have hloN : (x / 2 ^ K - ∑ j ∈ Finset.range T, Q j) * 2 ^ B ≤ 2 ^ (B - (K + 2)) + Fsum := by
      have : (((x / 2 ^ K - ∑ j ∈ Finset.range T, Q j) * 2 ^ B : ℕ) : ℚ) <
          ((2 ^ (B - (K + 2)) + Fsum : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hQ_le]
        have : ((x / 2 ^ K : ℕ) : ℚ) - ((∑ j ∈ Finset.range T, Q j : ℕ) : ℚ) <
            ((2 ^ (B - (K + 2)) + Fsum : ℕ) : ℚ) / (2 : ℚ) ^ B := by linarith
        rwa [lt_div_iff₀ h2Bpos] at this
      exact (Nat.cast_lt (α := ℚ).mp this).le
    have hhiN : 2 ^ (B - (K + 2)) + Fsum < (x / 2 ^ K - ∑ j ∈ Finset.range T, Q j + 1) * 2 ^ B := by
      have : ((2 ^ (B - (K + 2)) + Fsum : ℕ) : ℚ) <
          (((x / 2 ^ K - ∑ j ∈ Finset.range T, Q j + 1) * 2 ^ B : ℕ) : ℚ) := by
        have hsub : (((x / 2 ^ K - ∑ j ∈ Finset.range T, Q j + 1) * 2 ^ B : ℕ) : ℚ) =
            (((x / 2 ^ K : ℕ) : ℚ) - ((∑ j ∈ Finset.range T, Q j : ℕ) : ℚ) + 1) * (2 : ℚ) ^ B := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_sub hQ_le,
            Nat.cast_one]
        rw [hsub]
        have : ((2 ^ (B - (K + 2)) + Fsum : ℕ) : ℚ) / (2 : ℚ) ^ B <
            ((x / 2 ^ K : ℕ) : ℚ) - ((∑ j ∈ Finset.range T, Q j : ℕ) : ℚ) + 1 := by linarith
        rwa [div_lt_iff₀ h2Bpos] at this
      exact Nat.cast_lt (α := ℚ).mp this
    have hInum_val : Inum = x / 2 ^ K - ∑ j ∈ Finset.range T, Q j := by
      unfold Inum
      exact le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hhiN))
        ((Nat.le_div_iff_mul_le (by positivity)).mpr hloN)
    omega
  -- Relate `I_tot` to `Inum + ∑ crtRank_j`, and `Q j % 2` to `R j % 2`.
  have hItot_eq : (2 ^ (B - (K + 2)) +
      ∑ j ∈ Finset.range T, crtDyadicSum (cumPrimes base s j) (rA j) B) / 2 ^ B =
      (∑ j ∈ Finset.range T, crtRank (cumPrimes base s j) (rA j) B) + Inum := by
    have hsum : ∑ j ∈ Finset.range T, crtDyadicSum (cumPrimes base s j) (rA j) B =
        (∑ j ∈ Finset.range T, crtRank (cumPrimes base s j) (rA j) B) * 2 ^ B + Fsum := by
      calc ∑ j ∈ Finset.range T, crtDyadicSum (cumPrimes base s j) (rA j) B
          = ∑ j ∈ Finset.range T,
              (crtRank (cumPrimes base s j) (rA j) B * 2 ^ B +
                crtFracApprox (cumPrimes base s j) (rA j) B) :=
            Finset.sum_congr rfl fun j hj => (hcrt j (Finset.mem_range.mp hj)).1
        _ = (∑ j ∈ Finset.range T, crtRank (cumPrimes base s j) (rA j) B) * 2 ^ B + Fsum := by
            rw [Finset.sum_add_distrib, Finset.sum_mul]
    rw [hsum, show 2 ^ (B - (K + 2)) +
        ((∑ j ∈ Finset.range T, crtRank (cumPrimes base s j) (rA j) B) * 2 ^ B + Fsum) =
        (2 ^ (B - (K + 2)) + Fsum) +
          (∑ j ∈ Finset.range T, crtRank (cumPrimes base s j) (rA j) B) * 2 ^ B by ring,
      Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ B), add_comm]
  have hQmod2 : ∀ j < T, Q j % 2 = crtBaseExt (cumPrimes base s j) (rA j) B 2 := by
    intro j hj
    rw [(hcrt j hj).2.2.2]
    have hAeven : A j % 2 = 0 := by
      have hpos : 0 < L j - K := by have := hKL_strict j; omega
      have h2dvd : 2 ∣ 2 ^ (L j - K) := dvd_pow_self 2 (by omega)
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2dvd _)
    have hdiv : A j = Q j * P j + R j := by
      dsimp only [Q, R]; linarith [Nat.div_add_mod (A j) (P j)]
    have hP1 : P j % 2 = 1 := Nat.odd_iff.mp (hPodd j)
    have hmod := congrArg (· % 2) hdiv
    rw [hAeven, Nat.add_mod, Nat.mul_mod, hP1, mul_one, Nat.mod_mod] at hmod
    have hQ2 : Q j % 2 < 2 := Nat.mod_lt _ (by decide)
    have hR2 : R j % 2 < 2 := Nat.mod_lt _ (by decide)
    change Q j % 2 = R j % 2
    omega
  rw [← hInum_eq, hItot_eq, Finset.sum_add_distrib]
  set Ksum := ∑ j ∈ Finset.range T, crtRank (cumPrimes base s j) (rA j) B
  have hRQ : (∑ j ∈ Finset.range T, Q j) % 2 =
      (∑ j ∈ Finset.range T, crtBaseExt (cumPrimes base s j) (rA j) B 2) % 2 := by
    rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hQmod2 j (Finset.mem_range.mp hj), Nat.mod_eq_of_lt]
    rw [(hcrt j (Finset.mem_range.mp hj)).2.2.2]
    exact Nat.mod_lt _ (by decide)
  rw [Nat.add_mod, hRQ, ← Nat.add_mod]
  have h2K : (Ksum + Inum + (Ksum +
      ∑ j ∈ Finset.range T, crtBaseExt (cumPrimes base s j) (rA j) B 2)) =
      (∑ j ∈ Finset.range T, crtBaseExt (cumPrimes base s j) (rA j) B 2) +
        Inum + 2 * Ksum := by ring
  rw [h2K, Nat.add_mul_mod_self_left]

/-- For odd moduli, `(crtRank + crtBaseExt 2) % 2 = (∑ i, crtCoeff i) % 2`, eliminating the
need to compute individual per-block ranks in logspace bit extraction. -/
theorem crtRank_add_crtBaseExt_two_mod_two {s : ℕ} {ps r : Fin s → ℕ} {B : ℕ}
    (hodd : ∀ i, Odd (ps i)) :
    (crtRank ps r B + crtBaseExt ps r B 2) % 2 = (∑ i : Fin s, crtCoeff ps r i) % 2 := by
  unfold crtBaseExt
  have hprod_odd : Odd (∏ i : Fin s, ps i) := odd_finset_prod _ _ fun i _ => hodd i
  have hco_odd : ∀ i : Fin s, Odd (∏ j ∈ Finset.univ.erase i, ps j) := fun i =>
    odd_finset_prod _ _ fun j _ => hodd j
  have hprod2 : (∏ i : Fin s, ps i) % 2 = 1 := Nat.odd_iff.mp hprod_odd
  have hco2 : ∀ i : Fin s, (∏ j ∈ Finset.univ.erase i, ps j) % 2 = 1 := fun i =>
    Nat.odd_iff.mp (hco_odd i)
  simp_rw [hprod2, hco2, mul_one]
  set S := ∑ i : Fin s, crtCoeff ps r i
  set K := crtRank ps r B
  rw [← Finset.sum_nat_mod]
  have hKlt : K % 2 < 2 := Nat.mod_lt K (by decide)
  have hSlt : S % 2 < 2 := Nat.mod_lt S (by decide)
  omega

/-- Simplified odd-modulus parity identity:
`(x / 2 ^ K) % 2 = (I_tot + ∑ j < T, ∑ idx, crtCoeff (cumPrimes base s j) (rA j) idx) % 2`. -/
theorem crrBit_exact_parity_coeff {base N K B x : ℕ}
    (hx : x < 2 ^ N)
    (hB_ge : K + 2 ≤ B)
    (hB_big : 16 * 2 ^ K * (N + 4) * ((N + 4) * (K + 1)) *
      (∏ r ∈ Finset.range (N + 4), blockMod base (K + 1) r) < 2 ^ B) :
    let s := K + 1
    let T := N + 4
    let D := blockMod base s
    let L := fun r => Nat.log 2 (D r)
    let A := fun j => x * (∏ r ∈ Finset.range j, (D r - 2 ^ L r)) * 2 ^ (L j - K)
    let rA := fun j (idx : Fin ((j + 1) * s)) => A j % cumPrimes base s j idx
    let I_tot :=
      (2 ^ (B - (K + 2)) +
        ∑ j ∈ Finset.range T, crtDyadicSum (cumPrimes base s j) (rA j) B) / 2 ^ B
    (x / 2 ^ K) % 2 =
      (I_tot + ∑ j ∈ Finset.range T,
        ∑ idx : Fin ((j + 1) * s), crtCoeff (cumPrimes base s j) (rA j) idx) % 2 := by
  dsimp only
  rw [crrBit_exact_parity hx hB_ge hB_big, Nat.add_mod]
  conv_rhs => rw [Nat.add_mod]
  congr 1; congr 1
  rw [Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun j _ =>
    crtRank_add_crtBaseExt_two_mod_two fun idx => oddPrime_odd _

end CslibFrontier.CRR
