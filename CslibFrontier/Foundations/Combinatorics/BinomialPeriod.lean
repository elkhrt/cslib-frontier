/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimal Period of Binomial Coefficients Modulo `m`

For any modulus `m ≥ 1` and column index `x ≥ 1`, the sequence `n ↦ n.choose x % m` is purely
periodic with minimal positive period
`choosePeriod m x = m * ∏ p ∈ m.primeFactors, p ^ Nat.log p x`.
More generally, every positive period `T` of `n ↦ n.choose x % m` is a multiple of
`choosePeriod m x`, and `choosePeriod m s` simultaneously serves as a common period of
`n ↦ n.choose k % m` for every `k ≤ s`.
-/

namespace CslibFrontier.Foundations.Combinatorics

open scoped BigOperators

public section

/-- A sequence `f : ℕ → α` is purely periodic with positive period `ℓ`. -/
@[expose] def IsPeriodic {α : Type*} (f : ℕ → α) (ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ n : ℕ, f (n + ℓ) = f n

/-- A sequence `f : ℕ → α` is periodic with positive period `ℓ` on `{0, ..., N}`. -/
@[expose] def IsPeriodicOn {α : Type*} (f : ℕ → α) (N ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ n : ℕ, n + ℓ ≤ N → f (n + ℓ) = f n

/-- Minimal period of `n ↦ n.choose x % m` for `m ≥ 1` and `x ≥ 1`:
`m * ∏ p ∈ m.primeFactors, p ^ Nat.log p x`. -/
@[expose] def choosePeriod (m x : ℕ) : ℕ :=
  m * ∏ p ∈ m.primeFactors, p ^ Nat.log p x

/-- `choosePeriod m x` is positive whenever `0 < m`. -/
theorem choosePeriod_pos {m : ℕ} (hm : 0 < m) (x : ℕ) : 0 < choosePeriod m x := by
  unfold choosePeriod
  refine Nat.mul_pos hm (Finset.prod_pos fun p hp => ?_)
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- Monotonicity with respect to divisibility: `x ≤ y → choosePeriod m x ∣ choosePeriod m y`. -/
theorem choosePeriod_dvd_of_le (m : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    choosePeriod m x ∣ choosePeriod m y := by
  unfold choosePeriod
  refine mul_dvd_mul_left m (Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_)
  exact pow_dvd_pow p (Nat.log_mono_right hxy)

/-- Explicit upper bound `choosePeriod m s ≤ m * s ^ m.primeFactors.card` for `s ≥ 1`. -/
theorem choosePeriod_le_mul_pow {m s : ℕ} (hs : 1 ≤ s) :
    choosePeriod m s ≤ m * s ^ m.primeFactors.card := by
  unfold choosePeriod
  gcongr
  calc
    ∏ p ∈ m.primeFactors, p ^ Nat.log p s
        ≤ ∏ _p ∈ m.primeFactors, s :=
          Finset.prod_le_prod fun p _ => Nat.pow_log_le_self p (by omega)
    _ = s ^ m.primeFactors.card := by rw [Finset.prod_const]

private lemma prod_primeFactors_pow_factorization {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  simpa [Finsupp.prod, Nat.support_factorization] using h

/-- Prime-power product factorization of `choosePeriod m x` for `m ≠ 0`. -/
theorem choosePeriod_eq_prod_primeFactors {m : ℕ} (hm : m ≠ 0) (x : ℕ) :
    choosePeriod m x = ∏ p ∈ m.primeFactors, p ^ (m.factorization p + Nat.log p x) := by
  unfold choosePeriod
  have hm_eq := prod_primeFactors_pow_factorization hm
  calc
    m * ∏ p ∈ m.primeFactors, p ^ Nat.log p x
        = (∏ p ∈ m.primeFactors, p ^ m.factorization p) *
            ∏ p ∈ m.primeFactors, p ^ Nat.log p x := by rw [hm_eq]
    _ = ∏ p ∈ m.primeFactors, (p ^ m.factorization p * p ^ Nat.log p x) := by
          rw [Finset.prod_mul_distrib]
    _ = ∏ p ∈ m.primeFactors, p ^ (m.factorization p + Nat.log p x) := by
          refine Finset.prod_congr rfl fun p _ => (pow_add p _ _).symm

private lemma factorization_le_log {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    j.factorization p ≤ Nat.log p j := by
  have h1 : p ^ j.factorization p ∣ j := Nat.ordProj_dvd j p
  have h2 : p ^ j.factorization p ≤ j := Nat.le_of_dvd hj h1
  exact (Nat.le_log_iff_pow_le hp.one_lt hj.ne').2 h2

private lemma prime_pow_dvd_choose_prime_pow {p e d j : ℕ} (hp : p.Prime)
    (hj1 : 1 ≤ j) (hjd : j < p ^ (d + 1)) :
    p ^ e ∣ (p ^ (e + d)).choose j := by
  have hNpos : 0 < p ^ (e + d) := pow_pos hp.pos _
  by_cases hjN : p ^ (e + d) < j
  · rw [Nat.choose_eq_zero_of_lt hjN]
    exact dvd_zero _
  push Not at hjN
  have hmul : j * (p ^ (e + d)).choose j = p ^ (e + d) * (p ^ (e + d) - 1).choose (j - 1) := by
    have h := Nat.add_one_mul_choose_eq (p ^ (e + d) - 1) (j - 1)
    have heq1 : p ^ (e + d) - 1 + 1 = p ^ (e + d) := Nat.sub_add_cancel hNpos
    have heq2 : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    rw [heq1, heq2, mul_comm ((p ^ (e + d)).choose j) j] at h
    exact h.symm
  have hchpos : 0 < (p ^ (e + d)).choose j := Nat.choose_pos hjN
  have hrhs_ne : p ^ (e + d) * (p ^ (e + d) - 1).choose (j - 1) ≠ 0 := by
    rw [← hmul]
    exact Nat.mul_ne_zero (by omega) hchpos.ne'
  have hfac := congrArg (fun n => n.factorization p) hmul
  rw [Nat.factorization_mul (by omega) hchpos.ne',
    Nat.factorization_mul hNpos.ne' (right_ne_zero_of_mul hrhs_ne)] at hfac
  simp only [Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same] at hfac
  have hjlog : j.factorization p ≤ d := by
    have hlt : Nat.log p j < d + 1 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).2 hjd
    have hle : j.factorization p ≤ Nat.log p j := factorization_le_log (j := j) hp (by omega)
    omega
  have hch_fac : e ≤ ((p ^ (e + d)).choose j).factorization p := by omega
  exact (hp.pow_dvd_iff_le_factorization hchpos.ne').2 hch_fac

private lemma choose_add_prime_pow_modEq {p e x : ℕ} (hp : p.Prime) (n : ℕ) :
    (n + p ^ (e + Nat.log p x)).choose x ≡ n.choose x [MOD p ^ e] := by
  rw [Nat.add_choose_eq]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => n.choose i * (p ^ (e + Nat.log p x)).choose j)]
  rw [Finset.sum_range_succ]
  have hlast : n.choose x * (p ^ (e + Nat.log p x)).choose (x - x) = n.choose x := by simp
  rw [hlast]
  have hzero : ∑ k ∈ Finset.range x, n.choose k * (p ^ (e + Nat.log p x)).choose (x - k) ≡
      0 [MOD p ^ e] := by
    rw [Nat.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right ?_ _
    rw [Finset.mem_range] at hk
    have h1 : 1 ≤ x - k := by omega
    have hxlt : x < p ^ (Nat.log p x + 1) := Nat.lt_pow_succ_log_self hp.one_lt x
    exact prime_pow_dvd_choose_prime_pow hp h1 (by omega)
  simpa using hzero.add_right (n.choose x)

private lemma coprime_prod_right {a : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ x ∈ s, Nat.Coprime a (f x)) : Nat.Coprime a (∏ x ∈ s, f x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hxs ih =>
    rw [Finset.prod_cons]
    exact (h x (Finset.mem_cons_self x s)).mul_right
      (ih fun y hy => h y (Finset.mem_cons_of_mem hy))

private lemma modEq_prod_primeFactors {m a b : ℕ} (hm : m ≠ 0)
    (h : ∀ p ∈ m.primeFactors, a ≡ b [MOD p ^ m.factorization p]) :
    a ≡ b [MOD m] := by
  rw [← prod_primeFactors_pow_factorization hm]
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∀ p ∈ s, a ≡ b [MOD p ^ m.factorization p]) →
      a ≡ b [MOD ∏ p ∈ s, p ^ m.factorization p] from
    this m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) h
  intro s
  induction s using Finset.cons_induction with
  | empty => intro _ _; simp [Nat.modEq_one]
  | cons p s hps ih =>
    intro hpr hmod
    rw [Finset.prod_cons]
    have hp : p.Prime := hpr p (Finset.mem_cons_self p s)
    have h1 : a ≡ b [MOD p ^ m.factorization p] := hmod p (Finset.mem_cons_self p s)
    have h2 : a ≡ b [MOD ∏ q ∈ s, q ^ m.factorization q] :=
      ih (fun q hq => hpr q (Finset.mem_cons_of_mem hq))
        (fun q hq => hmod q (Finset.mem_cons_of_mem hq))
    have hcop : Nat.Coprime (p ^ m.factorization p) (∏ q ∈ s, q ^ m.factorization q) := by
      refine coprime_prod_right fun q hq => ?_
      have hq' : q.Prime := hpr q (Finset.mem_cons_of_mem hq)
      have hne : p ≠ q := fun heq => hps (heq ▸ hq)
      exact ((Nat.coprime_primes hp hq').2 hne).pow _ _
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2⟩

/-- `choosePeriod m s` is a common period of `n ↦ n.choose k % m` for all `k ≤ s`. -/
theorem choose_add_choosePeriod_modEq {m s k : ℕ} (hks : k ≤ s) (n : ℕ) :
    (n + choosePeriod m s).choose k ≡ n.choose k [MOD m] := by
  by_cases hm : m = 0
  · subst hm
    simp [choosePeriod]
  refine modEq_prod_primeFactors hm fun p hp => ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hstep : p ^ (m.factorization p + Nat.log p k) ∣ choosePeriod m s := by
    have h1 : p ^ (m.factorization p + Nat.log p k) ∣ p ^ (m.factorization p + Nat.log p s) :=
      pow_dvd_pow p (Nat.add_le_add_left (Nat.log_mono_right hks) _)
    have h2 : p ^ (m.factorization p + Nat.log p s) ∣ choosePeriod m s := by
      rw [choosePeriod_eq_prod_primeFactors hm s]
      exact Finset.dvd_prod_of_mem _ hp
    exact h1.trans h2
  rcases hstep with ⟨q, hq⟩
  rw [hq]
  clear hq
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    have hrw : n + p ^ (m.factorization p + Nat.log p k) * (q + 1) =
        (n + p ^ (m.factorization p + Nat.log p k) * q) +
          p ^ (m.factorization p + Nat.log p k) := by ring
    rw [hrw]
    exact (choose_add_prime_pow_modEq hprime _).trans ih

/-- For `m ≥ 1`, `n ↦ n.choose x % m` is periodic with period `choosePeriod m x`. -/
theorem choose_mod_isPeriodic {m : ℕ} (hm : 0 < m) (x : ℕ) :
    IsPeriodic (fun n => n.choose x % m) (choosePeriod m x) :=
  ⟨choosePeriod_pos hm x, fun n => choose_add_choosePeriod_modEq le_rfl n⟩

private lemma periodic_choose_pred {q x T : ℕ}
    (hper : ∀ n, (n + T).choose (x + 1) ≡ n.choose (x + 1) [MOD q]) :
    ∀ n, (n + T).choose x ≡ n.choose x [MOD q] := by
  intro n
  have h1 : ((n + 1) + T).choose (x + 1) ≡ (n + 1).choose (x + 1) [MOD q] := hper (n + 1)
  have h2 : (n + T).choose (x + 1) ≡ n.choose (x + 1) [MOD q] := hper n
  have hl : ((n + 1) + T).choose (x + 1) = (n + T).choose x + (n + T).choose (x + 1) := by
    have : (n + 1) + T = (n + T) + 1 := by omega
    rw [this, Nat.choose_succ_succ, add_comm]
  have hr : (n + 1).choose (x + 1) = n.choose x + n.choose (x + 1) := by
    rw [Nat.choose_succ_succ, add_comm]
  rw [hl, hr] at h1
  exact Nat.ModEq.add_right_cancel h2 h1

private lemma periodic_choose_of_le {q x j T : ℕ} (hjx : j ≤ x)
    (hper : ∀ n, (n + T).choose x ≡ n.choose x [MOD q]) :
    ∀ n, (n + T).choose j ≡ n.choose j [MOD q] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjx
  induction k with
  | zero => simpa using hper
  | succ k ih =>
    exact ih (by omega) (periodic_choose_pred (by simpa [Nat.add_assoc] using hper))

private lemma factorization_sub_eq_of_lt {p M i : ℕ} (hp : p.Prime)
    (hi : 0 < i) (hiM : i < M) (hlt : i.factorization p < M.factorization p) :
    (M - i).factorization p = i.factorization p := by
  set a := i.factorization p
  have hpa_i : p ^ a ∣ i := Nat.ordProj_dvd i p
  have hpa_M : p ^ (a + 1) ∣ M :=
    (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
  have hpa_sub : p ^ a ∣ M - i :=
    Nat.dvd_sub ((pow_dvd_pow p (Nat.le_succ a)).trans hpa_M) hpa_i
  have hge : a ≤ (M - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).1 hpa_sub
  by_contra hne
  have hgt : a + 1 ≤ (M - i).factorization p := by omega
  have hpa1_sub : p ^ (a + 1) ∣ M - i :=
    (hp.pow_dvd_iff_le_factorization (by omega)).2 hgt
  have hpa1_i : p ^ (a + 1) ∣ i := by
    have hsub : M - (M - i) = i := Nat.sub_sub_self hiM.le
    rw [← hsub]
    exact Nat.dvd_sub hpa_M hpa1_sub
  have hle := (hp.pow_dvd_iff_le_factorization hi.ne').1 hpa1_i
  omega

private lemma prod_range_add_one_eq_fact (k : ℕ) :
    ∏ i ∈ Finset.range k, (i + 1) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

private lemma factorization_choose_prime_pow_eq {p M d : ℕ} (hp : p.Prime)
    (hMd : p ^ d ≤ M) (hdM : d ≤ M.factorization p) :
    (M.choose (p ^ d)).factorization p = M.factorization p - d := by
  have hMpos : 0 < M := lt_of_lt_of_le (pow_pos hp.pos d) hMd
  have hchpos : 0 < M.choose (p ^ d) := Nat.choose_pos hMd
  have hdesc : M.choose (p ^ d) * (p ^ d).factorial = M.descFactorial (p ^ d) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc_eq : M.descFactorial (p ^ d) = ∏ i ∈ Finset.range (p ^ d), (M - i) :=
    Nat.descFactorial_eq_prod_range M (p ^ d)
  have h1 := congrArg (fun n => n.factorization p) hdesc
  rw [Nat.factorization_mul hchpos.ne' (Nat.factorial_ne_zero _),
    Finsupp.coe_add, Pi.add_apply] at h1
  rw [hdesc_eq] at h1
  have hprod_desc : (∏ i ∈ Finset.range (p ^ d), (M - i)).factorization p =
      ∑ i ∈ Finset.range (p ^ d), (M - i).factorization p := by
    rw [Nat.factorization_prod]
    · simp [Finset.sum_apply]
    · intro i hi
      rw [Finset.mem_range] at hi
      omega
  have hprod_fac : ((p ^ d).factorial).factorization p =
      ∑ i ∈ Finset.range (p ^ d), (i + 1).factorization p := by
    rw [← prod_range_add_one_eq_fact, Nat.factorization_prod]
    · simp [Finset.sum_apply]
    · intro i _
      omega
  rw [hprod_desc, hprod_fac] at h1
  have hsplit_desc : ∑ i ∈ Finset.range (p ^ d), (M - i).factorization p =
      M.factorization p + ∑ i ∈ Finset.Ico 1 (p ^ d), (M - i).factorization p := by
    have h0 : 0 < p ^ d := pow_pos hp.pos d
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 h0)]
    simp only [Nat.sub_zero]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  have hsplit_fac : ∑ i ∈ Finset.range (p ^ d), (i + 1).factorization p =
      d + ∑ i ∈ Finset.Ico 1 (p ^ d), i.factorization p := by
    have h0 : 0 < p ^ d := pow_pos hp.pos d
    have hshift : ∑ i ∈ Finset.range (p ^ d), (i + 1).factorization p =
        ∑ i ∈ Finset.Ico 1 (p ^ d + 1), i.factorization p := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
        omega
      · intro _ _ _ _ h; omega
      · intro b hb
        simp only [Finset.mem_Ico] at hb
        exact ⟨b - 1, Finset.mem_range.2 (by omega), by omega⟩
      · intro _ _; rfl
    rw [hshift, Finset.sum_Ico_succ_top (Nat.one_le_iff_ne_zero.2 h0.ne')]
    rw [hp.factorization_pow, Finsupp.single_eq_same, add_comm]
  have hrest : ∑ i ∈ Finset.Ico 1 (p ^ d), (M - i).factorization p =
      ∑ i ∈ Finset.Ico 1 (p ^ d), i.factorization p := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    have hlt : i.factorization p < d := by
      by_contra hge
      push Not at hge
      have hdvd : p ^ d ∣ i := (hp.pow_dvd_iff_le_factorization (by omega)).2 hge
      have hle : p ^ d ≤ i := Nat.le_of_dvd (by omega) hdvd
      omega
    exact factorization_sub_eq_of_lt hp (by omega) (by omega) (by omega)
  rw [hsplit_desc, hsplit_fac, hrest] at h1
  omega

/-- Every positive period `T` of `n ↦ n.choose x % m` (`m ≥ 1`, `x ≥ 1`) is divisible by
`choosePeriod m x`. -/
theorem choosePeriod_dvd_of_isPeriodic {m x T : ℕ} (hm : 0 < m) (hx : 1 ≤ x)
    (hper : IsPeriodic (fun n => n.choose x % m) T) :
    choosePeriod m x ∣ T := by
  have hTpos : 0 < T := hper.1
  have hmod : ∀ n, (n + T).choose x ≡ n.choose x [MOD m] := hper.2
  rw [← Nat.factorization_le_iff_dvd (choosePeriod_pos hm x).ne' hTpos.ne']
  intro p
  by_cases hp : p ∈ m.primeFactors
  · have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpe_dvd : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
    have hmod_pe : ∀ n, (n + T).choose x ≡ n.choose x [MOD p ^ m.factorization p] :=
      fun n => (hmod n).of_dvd hpe_dvd
    set e := m.factorization p
    set d := Nat.log p x
    have he_pos : 1 ≤ e :=
      Nat.Prime.factorization_pos_of_dvd hprime hm.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hfac_cp : (choosePeriod m x).factorization p = e + d := by
      rw [choosePeriod_eq_prod_primeFactors hm.ne' x]
      rw [Nat.factorization_prod
        (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      rw [Finset.sum_apply' (f := fun q => (q ^ (m.factorization q + Nat.log q x)).factorization)]
      rw [Finset.sum_eq_single p]
      · rw [hprime.factorization_pow, Finsupp.single_eq_same]
      · intro q hq hqp
        rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      · intro h; exact absurd hp h
    rw [hfac_cp]
    have hper1 : ∀ n, (n + T).choose 1 ≡ n.choose 1 [MOD p ^ e] :=
      periodic_choose_of_le hx hmod_pe
    have he_le_t : e ≤ T.factorization p := by
      have h0 := hper1 0
      simp only [zero_add, Nat.choose_one_right] at h0
      have hdvd : p ^ e ∣ T := Nat.modEq_zero_iff_dvd.1 h0
      exact (hprime.pow_dvd_iff_le_factorization hTpos.ne').1 hdvd
    by_contra hlt
    push Not at hlt
    set t := T.factorization p
    by_cases htd : t < d
    · have hjx : p ^ t ≤ x :=
        (pow_le_pow_right₀ hprime.one_lt.le htd.le).trans (Nat.pow_log_le_self p (by omega))
      have hperj := periodic_choose_of_le hjx hmod_pe 0
      simp only [zero_add] at hperj
      have h0j : (0 : ℕ).choose (p ^ t) = 0 :=
        Nat.choose_eq_zero_of_lt (pow_pos hprime.pos t)
      rw [h0j] at hperj
      have hdvd : p ^ e ∣ T.choose (p ^ t) := Nat.modEq_zero_iff_dvd.1 hperj
      have hpt_le_T : p ^ t ≤ T := Nat.le_of_dvd hTpos (Nat.ordProj_dvd T p)
      have hchpos : 0 < T.choose (p ^ t) := Nat.choose_pos hpt_le_T
      have hfac0 := factorization_choose_prime_pow_eq hprime hpt_le_T le_rfl
      have hle_e := (hprime.pow_dvd_iff_le_factorization hchpos.ne').1 hdvd
      omega
    · push Not at htd
      have hd_pos : 1 ≤ d := by omega
      have hpdx : p ^ d ≤ x := Nat.pow_log_le_self p (by omega)
      have hperd : ∀ n, (n + T).choose (p ^ d) ≡ n.choose (p ^ d) [MOD p ^ e] :=
        periodic_choose_of_le hpdx hmod_pe
      have hmul_per : ∀ k, (k * T).choose (p ^ d) ≡ 0 [MOD p ^ e] := by
        intro k
        induction k with
        | zero =>
          simp only [zero_mul]
          rw [Nat.choose_eq_zero_of_lt (pow_pos hprime.pos d)]
        | succ k ih =>
          rw [Nat.succ_mul]
          exact (hperd (k * T)).trans ih
      set M := (p ^ d + 1) * T
      have hM_dvd : p ^ e ∣ M.choose (p ^ d) := Nat.modEq_zero_iff_dvd.1 (hmul_per (p ^ d + 1))
      have hM_ge : p ^ d ≤ M := by
        have : p ^ d + 1 ≤ (p ^ d + 1) * T := Nat.le_mul_of_pos_right _ hTpos
        omega
      have hcop : ¬ p ∣ (p ^ d + 1) := by
        intro hdiv
        have hpd : p ∣ p ^ d := dvd_pow_self p (by omega)
        have h1 : p ∣ 1 := (Nat.dvd_add_right hpd).1 hdiv
        exact hprime.not_dvd_one h1
      have hMfac : M.factorization p = t := by
        rw [Nat.factorization_mul (by positivity) hTpos.ne', Finsupp.coe_add, Pi.add_apply]
        have h0 : (p ^ d + 1).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hcop
        rw [h0, zero_add]
      have hchpos : 0 < M.choose (p ^ d) := Nat.choose_pos hM_ge
      have hfacM := factorization_choose_prime_pow_eq hprime hM_ge (by omega)
      have hle_e := (hprime.pow_dvd_iff_le_factorization hchpos.ne').1 hM_dvd
      omega
  · have h0 : (choosePeriod m x).factorization p = 0 := by
      rw [choosePeriod_eq_prod_primeFactors hm.ne' x]
      rw [Nat.factorization_prod
        (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
      rw [Finset.sum_apply' (f := fun q => (q ^ (m.factorization q + Nat.log q x)).factorization)]
      rw [Finset.sum_eq_zero]
      intro q hq
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
    rw [h0]
    exact Nat.zero_le _

/-- `choosePeriod m x` is the unique minimal positive period of `n ↦ n.choose x % m` for all
`m ≥ 1` and `x ≥ 1`. -/
theorem choosePeriod_minimal {m x : ℕ} (hm : 0 < m) (hx : 1 ≤ x) :
    IsPeriodic (fun n => n.choose x % m) (choosePeriod m x) ∧
      ∀ T, IsPeriodic (fun n => n.choose x % m) T → choosePeriod m x ≤ T :=
  ⟨choose_mod_isPeriodic hm x, fun _ hT =>
    Nat.le_of_dvd hT.1 (choosePeriod_dvd_of_isPeriodic hm hx hT)⟩

end

end CslibFrontier.Foundations.Combinatorics
