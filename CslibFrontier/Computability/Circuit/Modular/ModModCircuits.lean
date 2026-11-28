/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bounded-Depth Modular and Affine Circuits, Representations, and Normal Forms

This module develops constant-depth modular and affine circuit models together with exact
`ℤ_p`-linear representation theorems and normal-form collapses:

- Radical / largest square-free divisor `rad` and the indicator `boolZeroInd : ZMod m → ZMod p`.
- Exact `ℤ_p`-linear representation of arbitrary functions `(Fin s → ZMod m) → ZMod p` by linear
  combinations of `boolZeroInd (∑ β_i x_i + u)` for square-free positive `m` and prime `p ∤ m`
  (`zpqe_representation`).
- Bounded-depth circuit structures: `AndGate`, `ModGate`, `SigmaGate`, `AndSigmaCircuit`,
  `ModAndCircuit`, `ModSigmaCircuit`, `ModModCircuit`, `AndModOrCircuit`, `AndModModCircuit`,
  and `FiveLevelCircuit`.
- Simulation of arbitrary Boolean-input functions `{0,1}^n → (Fin k → ZMod p)` by `AND_n ∘ Σ`
  circuits of size at most `2 ^ n` (`exists_andSigmaCircuit_of_fun`).
- Normal-form collapse of `MOD_m ∘ AND_d` circuits to `MOD_m ∘ Σ` circuits
  (`exists_modSigmaCircuit_of_modAndCircuit`) and `MOD_m ∘ MOD_p` circuits to `MOD_m ∘ Σ`
  circuits (`exists_modSigmaCircuit_of_modModCircuit`).
- Closure of `MOD_m ∘ MOD_p` and `AND_d ∘ MOD_m ∘ MOD_p` circuits under composition with arbitrary
  finite-arity Boolean functions (`exists_modModCircuit_comp`, `exists_andModModCircuit_comp`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Modular

open scoped BigOperators

/-! ### 1. Square-Free Radical and Modular Indicators -/

/-- The largest square-free divisor `δ(m)` of a natural number `m` (the product of its distinct
prime factors). -/
@[expose] def rad (m : ℕ) : ℕ :=
  ∏ q ∈ m.primeFactors, q

theorem rad_pos (m : ℕ) : 0 < rad m :=
  Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos

theorem rad_ne_zero (m : ℕ) : rad m ≠ 0 :=
  (rad_pos m).ne'

private theorem prime_dvd_finset_prod_iff {ι : Type*} {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → ℕ) : q ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    intro hdvd
    exact hq.ne_one (Nat.dvd_one.mp hdvd)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

theorem prime_dvd_rad_iff {m q : ℕ} (hq : q.Prime) : q ∣ rad m ↔ q ∣ m ∧ m ≠ 0 := by
  rw [rad, prime_dvd_finset_prod_iff hq]
  constructor
  · rintro ⟨r, hr, hqr⟩
    have hrp := Nat.prime_of_mem_primeFactors hr
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
    subst heq
    exact ⟨Nat.dvd_of_mem_primeFactors hr, (Nat.mem_primeFactors.mp hr).2.2⟩
  · rintro ⟨hdvd, hm⟩
    exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hdvd, hm⟩, dvd_rfl⟩

theorem squarefree_rad (m : ℕ) : Squarefree (rad m) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have hmem : p ∈ m.primeFactors := by
    have hd : p ∣ rad m := dvd_trans ⟨p, by ring⟩ hsq
    have ⟨hdvd, hm⟩ := (prime_dvd_rad_iff hp).mp hd
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm⟩
  rw [rad, ← Finset.mul_prod_erase _ _ hmem] at hsq
  have hdvd : p ∣ ∏ q ∈ m.primeFactors.erase p, q :=
    (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
  rw [prime_dvd_finset_prod_iff hp] at hdvd
  obtain ⟨r, hr, hpr⟩ := hdvd
  have hne : r ≠ p := (Finset.mem_erase.mp hr).1
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr).symm

theorem rad_dvd (m : ℕ) : rad m ∣ m :=
  Nat.prod_primeFactors_dvd m

theorem rad_eq_of_squarefree {m : ℕ} (hm : Squarefree m) : rad m = m :=
  Nat.prod_primeFactors_of_squarefree hm

theorem rad_div_prime_squarefree {m p : ℕ} (hp : p.Prime) (hdvd : p ∣ rad m) :
    Squarefree (rad m / p) := by
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Nat.mul_div_cancel_left _ hp.pos]
  have hsf := squarefree_rad m
  rw [hk] at hsf
  exact hsf.of_mul_right

theorem not_dvd_rad_div_prime {m p : ℕ} (hp : p.Prime) (hdvd : p ∣ rad m) :
    ¬ p ∣ rad m / p := by
  intro h2
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Nat.mul_div_cancel_left _ hp.pos] at h2
  have hsq : p * p ∣ rad m := by
    rw [hk]
    exact mul_dvd_mul_left p h2
  have hu : IsUnit p := (squarefree_rad m) p hsq
  exact hp.ne_one (Nat.isUnit_iff.mp hu)

/-- The indicator `b : ℤ_m → ℤ_p` taking `0 ↦ 1` and all nonzero elements to `0`.
-/
@[expose] def boolZeroInd (m p : ℕ) (x : ZMod m) : ZMod p :=
  if x = 0 then 1 else 0

@[simp] theorem boolZeroInd_zero (m p : ℕ) : boolZeroInd m p 0 = 1 := by
  simp [boolZeroInd]

@[simp] theorem boolZeroInd_of_ne_zero {m p : ℕ} {x : ZMod m} (hx : x ≠ 0) :
    boolZeroInd m p x = 0 := by
  simp [boolZeroInd, hx]

/-! ### 2. Modular Representation of Functions `ℤ_m^s → ℤ_p` -/

/-- Exact indicator of the all-zero vector in `ℤ_m^s` valued in `ℤ_p`. -/
@[expose] def zeroVecInd (m p s : ℕ) (x : Fin s → ZMod m) : ZMod p :=
  if x = 0 then 1 else 0

/-- Evaluation of a `zpqe` linear combination `∑ (β, u), μ(β, u) · b(∑ β_i x_i + u)`. -/
@[expose] def evalZpqe {m p s : ℕ} [NeZero m]
    (μ : ((Fin s → ZMod m) × ZMod m) → ZMod p) (x : Fin s → ZMod m) : ZMod p :=
  ∑ pbu : (Fin s → ZMod m) × ZMod m,
    μ pbu * boolZeroInd m p ((∑ i : Fin s, pbu.1 i * x i) + pbu.2)

/-- Recursive modular indicator `b_k^q` over `ZMod q` with values in `ZMod p` for `p ∤ q`. -/
private noncomputable def bPrimeRec (q p : ℕ) [NeZero q] : (k : ℕ) → (Fin k → ZMod q) → ZMod p
  | 0, _ => 1
  | 1, x => boolZeroInd q p (x 0)
  | k + 2, x =>
    let qinv : ZMod p := (q : ZMod p)⁻¹
    let xinit : Fin k → ZMod q := fun j => x j.castSucc.castSucc
    let xprev : ZMod q := x (Fin.last k).castSucc
    let xlast : ZMod q := x (Fin.last (k + 1))
    qinv * (
      (∑ i : ZMod q, bPrimeRec q p (k + 1)
        (Fin.snoc (α := fun _ => ZMod q) xinit (xprev + i * xlast))) -
      (∑ i ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        bPrimeRec q p (k + 1) (Fin.snoc (α := fun _ => ZMod q) xinit (xlast + i))))

private theorem bPrimeRec_eq_zeroVecInd {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hndvd : ¬ p ∣ q) [NeZero q] :
    ∀ (k : ℕ) (x : Fin k → ZMod q), bPrimeRec q p k x = zeroVecInd q p k x := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h
    exact hndvd ((ZMod.natCast_eq_zero_iff q p).mp h)
  intro k
  induction k with
  | zero =>
    intro x
    simp [bPrimeRec, zeroVecInd, Subsingleton.elim x 0]
  | succ k ih =>
    cases k with
    | zero =>
      intro x
      simp only [bPrimeRec, zeroVecInd, boolZeroInd]
      by_cases hx : x 0 = 0
      · have hx0 : x = 0 := funext fun i => by fin_cases i; exact hx
        simp [hx0]
      · have hx0 : x ≠ 0 := fun h => hx (congrFun h 0)
        simp [hx, hx0]
    | succ k =>
      intro x
      simp only [bPrimeRec]
      set xinit : Fin k → ZMod q := fun j => x j.castSucc.castSucc
      set xprev : ZMod q := x (Fin.last k).castSucc
      set xlast : ZMod q := x (Fin.last (k + 1))
      have hrewrite :
          ∀ z : ZMod q,
            bPrimeRec q p (k + 1) (Fin.snoc (α := fun _ => ZMod q) xinit z) =
              if xinit = 0 ∧ z = 0 then (1 : ZMod p) else 0 := by
        intro z
        rw [ih, zeroVecInd]
        have hiff : Fin.snoc (α := fun _ => ZMod q) xinit z = 0 ↔ xinit = 0 ∧ z = 0 := by
          constructor
          · intro h
            refine ⟨funext fun j => ?_, ?_⟩
            · have := congrFun h j.castSucc
              simpa [Fin.snoc_castSucc] using this
            · have := congrFun h (Fin.last k)
              simpa [Fin.snoc_last] using this
          · rintro ⟨h1, h2⟩
            funext j
            refine Fin.lastCases ?_ ?_ j
            · simp [Fin.snoc_last, h2]
            · intro i; simp [Fin.snoc_castSucc, h1]
        simp [hiff]
      simp_rw [hrewrite]
      by_cases hlast : xlast = 0
      · have hsum1 :
            (∑ i : ZMod q, if xinit = 0 ∧ xprev + i * xlast = 0 then (1 : ZMod p) else 0) =
              (q : ZMod p) * (if xinit = 0 ∧ xprev = 0 then 1 else 0) := by
          simp [hlast, Finset.sum_const, ZMod.card]
        have hsum2 :
            (∑ i ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              if xinit = 0 ∧ xlast + i = 0 then (1 : ZMod p) else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          simp [hlast, hi0]
        rw [hsum1, hsum2, sub_zero, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
        rw [zeroVecInd]
        have hxiff : x = 0 ↔ xinit = 0 ∧ xprev = 0 := by
          constructor
          · intro hx
            exact ⟨funext fun j => congrFun hx j.castSucc.castSucc,
              congrFun hx (Fin.last k).castSucc⟩
          · rintro ⟨h1, h2⟩
            funext j
            refine Fin.lastCases ?_ ?_ j
            · exact hlast
            · intro j'
              refine Fin.lastCases ?_ ?_ j'
              · exact h2
              · intro j''; exact congrFun h1 j''
        simp [hxiff]
      · have huniq1 : ∃! i : ZMod q, xprev + i * xlast = 0 := by
          refine ⟨-(xprev * xlast⁻¹), ?_, fun i hi => ?_⟩
          · dsimp only
            rw [neg_mul, mul_assoc, inv_mul_cancel₀ hlast, mul_one, add_neg_cancel]
          · have h1 : i * xlast = -xprev := eq_neg_of_add_eq_zero_right hi
            calc i = i * xlast * xlast⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hlast, mul_one]
              _ = -(xprev * xlast⁻¹) := by rw [h1, neg_mul]
        obtain ⟨i1, hi1, huniq1'⟩ := huniq1
        have hsum1 :
            (∑ i : ZMod q, if xinit = 0 ∧ xprev + i * xlast = 0 then (1 : ZMod p) else 0) =
              if xinit = 0 then (1 : ZMod p) else 0 := by
          rw [Finset.sum_eq_single i1]
          · simp [hi1]
          · intro i _ hne
            have : xprev + i * xlast ≠ 0 := fun h => hne (huniq1' i h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ i1) h
        have hi2mem : (-xlast) ∈ (Finset.univ : Finset (ZMod q)).erase 0 :=
          Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hlast, Finset.mem_univ _⟩
        have hsum2 :
            (∑ i ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              if xinit = 0 ∧ xlast + i = 0 then (1 : ZMod p) else 0) =
              if xinit = 0 then (1 : ZMod p) else 0 := by
          rw [Finset.sum_eq_single (-xlast)]
          · simp
          · intro i _ hne
            have : xlast + i ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_right h)
            simp [this]
          · intro h; exact absurd hi2mem h
        rw [hsum1, hsum2, sub_self, mul_zero, zeroVecInd]
        have hxne : x ≠ 0 := fun h => hlast (congrFun h (Fin.last (k + 1)))
        simp [hxne]

/-- Every `bPrimeRec q p k` is a `ℤ_p`-linear combination of `b(⊕ β_i x_i ⊕ u)`. -/
private theorem exists_zpqe_bPrimeRec {q p : ℕ} (hq : q.Prime) (hp : p.Prime) [NeZero q] :
    ∀ k : ℕ, ∃ μ : ((Fin k → ZMod q) × ZMod q) → ZMod p,
      ∀ x : Fin k → ZMod q, bPrimeRec q p k x = evalZpqe μ x := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  intro k
  induction k with
  | zero =>
    refine ⟨fun pbu => if pbu.2 = 0 then 1 else 0, fun x => ?_⟩
    simp only [bPrimeRec, evalZpqe, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rw [Finset.sum_eq_single ((Fin.elim0 : Fin 0 → ZMod q), (0 : ZMod q))]
    · simp
    · rintro ⟨β, u⟩ _ hne
      have hu : u ≠ 0 := by
        intro hu0
        apply hne
        exact Prod.ext (funext fun i => i.elim0) hu0
      simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨fun pbu => if pbu.1 0 = 1 ∧ pbu.2 = 0 then 1 else 0, fun x => ?_⟩
      simp only [bPrimeRec, evalZpqe]
      let target : (Fin 1 → ZMod q) × ZMod q := (fun _ => 1, 0)
      rw [Finset.sum_eq_single target]
      · simp [target]
      · rintro ⟨β, u⟩ _ hne
        have hcond : ¬ (β 0 = 1 ∧ u = 0) := by
          rintro ⟨h1, h2⟩
          apply hne
          exact Prod.ext (funext fun i => by fin_cases i; exact h1) h2
        simp [hcond]
      · intro h; exact absurd (Finset.mem_univ target) h
    | succ k =>
      obtain ⟨μ, hμ⟩ := ih
      let map1 (i : ZMod q) (pbu : (Fin (k + 1) → ZMod q) × ZMod q) :
          (Fin (k + 2) → ZMod q) × ZMod q :=
        (Fin.snoc (α := fun _ => ZMod q) pbu.1 (i * pbu.1 (Fin.last k)), pbu.2)
      let map2 (i : ZMod q) (pbu : (Fin (k + 1) → ZMod q) × ZMod q) :
          (Fin (k + 2) → ZMod q) × ZMod q :=
        (Fin.snoc (α := fun _ => ZMod q)
            (Fin.snoc (α := fun _ => ZMod q) (Fin.init pbu.1) 0) (pbu.1 (Fin.last k)),
          pbu.2 + i * pbu.1 (Fin.last k))
      let μ' : ((Fin (k + 2) → ZMod q) × ZMod q) → ZMod p := fun qbu =>
        (q : ZMod p)⁻¹ * (
          (∑ i : ZMod q, ∑ pbu : (Fin (k + 1) → ZMod q) × ZMod q,
            if map1 i pbu = qbu then μ pbu else 0) -
          (∑ i ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ∑ pbu : (Fin (k + 1) → ZMod q) × ZMod q,
              if map2 i pbu = qbu then μ pbu else 0))
      refine ⟨μ', fun x => ?_⟩
      simp only [bPrimeRec, hμ, evalZpqe, μ']
      have hlin1 (i : ZMod q) (pbu : (Fin (k + 1) → ZMod q) × ZMod q) :
          (∑ j : Fin (k + 1), pbu.1 j * Fin.snoc (α := fun _ => ZMod q)
              (fun r : Fin k => x r.castSucc.castSucc)
              (x (Fin.last k).castSucc + i * x (Fin.last (k + 1))) j) + pbu.2 =
            (∑ j : Fin (k + 2), (map1 i pbu).1 j * x j) + (map1 i pbu).2 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [map1, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      have hlin2 (i : ZMod q) (pbu : (Fin (k + 1) → ZMod q) × ZMod q) :
          (∑ j : Fin (k + 1), pbu.1 j * Fin.snoc (α := fun _ => ZMod q)
              (fun r : Fin k => x r.castSucc.castSucc)
              (x (Fin.last (k + 1)) + i) j) + pbu.2 =
            (∑ j : Fin (k + 2), (map2 i pbu).1 j * x j) + (map2 i pbu).2 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [map2, Fin.snoc_castSucc, Fin.snoc_last, Fin.init_def, zero_mul, add_zero]
        ring
      simp_rw [hlin1, hlin2]
      have hcollapse :
          ∀ (g : (Fin (k + 1) → ZMod q) × ZMod q → (Fin (k + 2) → ZMod q) × ZMod q),
            (∑ pbu, μ pbu * boolZeroInd q p ((∑ j, (g pbu).1 j * x j) + (g pbu).2)) =
              ∑ qbu, (∑ pbu, if g pbu = qbu then μ pbu else 0) *
                boolZeroInd q p ((∑ j, qbu.1 j * x j) + qbu.2) := by
        intro g
        simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun pbu _ => ?_
        rw [Finset.sum_eq_single (g pbu)]
        · simp
        · intro qbu _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcollapse]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      conv_rhs =>
        arg 2; ext qbu
        rw [mul_sub, sub_mul, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul,
          Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]

/-- Exact modular linear representation: let `m` be a square-free positive integer and
`p ∤ m` be a prime. Then every function `f : ℤ_m^s → ℤ_p` can be expressed as a `ℤ_p`-linear
combination of `b(⊕ β_i x_i ⊕ u)`. -/
theorem zpqe_representation {m p s : ℕ} [NeZero m] (hm : Squarefree m) (hp : p.Prime)
    (hndvd : ¬ p ∣ m) (f : (Fin s → ZMod m) → ZMod p) :
    ∃ μ : ((Fin s → ZMod m) × ZMod m) → ZMod p,
      ∀ x : Fin s → ZMod m, f x = evalZpqe μ x := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ∃ μ₀ : ((Fin s → ZMod m) × ZMod m) → ZMod p,
      ∀ x : Fin s → ZMod m, zeroVecInd m p s x = evalZpqe μ₀ x := by
    have hprod : ∀ (S : Finset ℕ) (N : ℕ) [NeZero N],
        N = ∏ q ∈ S, q → (∀ q ∈ S, q.Prime ∧ ¬ p ∣ q) →
        ∃ μ₀ : ((Fin s → ZMod N) × ZMod N) → ZMod p,
          ∀ x : Fin s → ZMod N, zeroVecInd N p s x = evalZpqe μ₀ x := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro N _ hN _
        simp only [Finset.prod_empty] at hN
        subst hN
        refine ⟨fun _ => 1, fun x => ?_⟩
        have hx0 : x = 0 := funext fun i => Subsingleton.elim (x i) 0
        have hsub : Subsingleton ((Fin s → ZMod 1) × ZMod 1) :=
          ⟨fun _ _ => Prod.ext (funext fun _ => Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
        simp only [zeroVecInd, hx0, ↓reduceIte, evalZpqe, one_mul]
        rw [Finset.sum_eq_single ((0 : Fin s → ZMod 1), (0 : ZMod 1))]
        · simp [boolZeroInd]
        · intro b _ hne
          exact absurd (Subsingleton.elim b (0, 0)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      | @insert q S hqS ih =>
        intro N _ hN hS
        have hqp : q.Prime := (hS q (Finset.mem_insert_self q S)).1
        have hqnd : ¬ p ∣ q := (hS q (Finset.mem_insert_self q S)).2
        have hS' : ∀ r ∈ S, r.Prime ∧ ¬ p ∣ r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
        set M := ∏ r ∈ S, r
        have hMpos : 0 < M := Finset.prod_pos fun r hr => (hS' r hr).1.pos
        have : NeZero M := ⟨hMpos.ne'⟩
        have : NeZero q := ⟨hqp.ne_zero⟩
        have hcop : Nat.Coprime q M := by
          refine Nat.Coprime.prod_right fun r hr => ?_
          have hrp := (hS' r hr).1
          exact (Nat.coprime_primes hqp hrp).mpr (fun h => hqS (h ▸ hr))
        have hprod_eq : N = q * M := hN.trans (Finset.prod_insert hqS)
        subst hprod_eq
        obtain ⟨μM, hμM⟩ := ih M rfl hS'
        obtain ⟨μq, hμq⟩ := exists_zpqe_bPrimeRec hqp hp s
        have hμq' : ∀ y : Fin s → ZMod q, zeroVecInd q p s y = evalZpqe μq y := by
          intro y
          rw [← bPrimeRec_eq_zeroVecInd hqp hp hqnd s y, hμq y]
        let e : ZMod (q * M) ≃+* ZMod q × ZMod M := ZMod.chineseRemainder hcop
        let comb (a : (Fin s → ZMod q) × ZMod q) (b : (Fin s → ZMod M) × ZMod M) :
            (Fin s → ZMod (q * M)) × ZMod (q * M) :=
          (fun i => e.symm (a.1 i, b.1 i), e.symm (a.2, b.2))
        let μ₀ : ((Fin s → ZMod (q * M)) × ZMod (q * M)) → ZMod p := fun c =>
          ∑ a : (Fin s → ZMod q) × ZMod q, ∑ b : (Fin s → ZMod M) × ZMod M,
            if comb a b = c then μq a * μM b else 0
        refine ⟨μ₀, fun x => ?_⟩
        let xq : Fin s → ZMod q := fun i => (e (x i)).1
        let xM : Fin s → ZMod M := fun i => (e (x i)).2
        have hprodInd :
            zeroVecInd (q * M) p s x = zeroVecInd q p s xq * zeroVecInd M p s xM := by
          simp only [zeroVecInd]
          have hiff : x = 0 ↔ xq = 0 ∧ xM = 0 := by
            constructor
            · intro hx; subst hx
              exact ⟨funext fun _ => by simp [xq], funext fun _ => by simp [xM]⟩
            · rintro ⟨h1, h2⟩
              funext i
              apply e.injective
              apply Prod.ext
              · simpa [xq] using congrFun h1 i
              · simpa [xM] using congrFun h2 i
          by_cases h1 : xq = 0 <;> by_cases h2 : xM = 0 <;> simp [hiff, h1, h2]
        rw [hprodInd, hμq' xq, hμM xM]
        simp only [evalZpqe, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hcomb_eval :
            ∀ (a : (Fin s → ZMod q) × ZMod q) (b : (Fin s → ZMod M) × ZMod M),
              boolZeroInd q p ((∑ i, a.1 i * xq i) + a.2) *
                boolZeroInd M p ((∑ i, b.1 i * xM i) + b.2) =
              boolZeroInd (q * M) p ((∑ i, (comb a b).1 i * x i) + (comb a b).2) := by
          intro a b
          have heval : e ((∑ i, (comb a b).1 i * x i) + (comb a b).2) =
              ((∑ i, a.1 i * xq i) + a.2, (∑ i, b.1 i * xM i) + b.2) := by
            simp only [map_add, map_sum, map_mul, comb, RingEquiv.apply_symm_apply]
            apply Prod.ext
            · simp [xq, Prod.fst_sum]
            · simp [xM, Prod.snd_sum]
          have hiff :
              ((∑ i, (comb a b).1 i * x i) + (comb a b).2 = 0) ↔
                ((∑ i, a.1 i * xq i) + a.2 = 0 ∧ (∑ i, b.1 i * xM i) + b.2 = 0) := by
            rw [← e.injective.eq_iff, map_zero, heval, Prod.mk_eq_zero]
          simp only [boolZeroInd]
          split_ifs with h1 h2 h3 <;> simp_all
        calc
          (∑ a, ∑ b, (μq a * boolZeroInd q p ((∑ i, a.1 i * xq i) + a.2)) *
              (μM b * boolZeroInd M p ((∑ i, b.1 i * xM i) + b.2)))
            = ∑ a, ∑ b, (μq a * μM b) *
                boolZeroInd (q * M) p ((∑ i, (comb a b).1 i * x i) + (comb a b).2) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [← hcomb_eval a b]; ring
          _ = ∑ c : (Fin s → ZMod (q * M)) × ZMod (q * M),
                μ₀ c * boolZeroInd (q * M) p ((∑ i, c.1 i * x i) + c.2) := by
              simp only [μ₀, Finset.sum_mul, ite_mul, zero_mul]
              symm
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single (comb a b)]
              · simp
              · intro c _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
    have hS : ∀ q ∈ m.primeFactors, q.Prime ∧ ¬ p ∣ q := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      refine ⟨hqp, fun hpq => hndvd ?_⟩
      exact dvd_trans hpq (Nat.dvd_of_mem_primeFactors hq)
    exact hprod m.primeFactors m (rad_eq_of_squarefree hm).symm hS
  obtain ⟨μ₀, hμ₀⟩ := hzero
  let μ : ((Fin s → ZMod m) × ZMod m) → ZMod p := fun pbu =>
    ∑ a : Fin s → ZMod m, f a * μ₀ (pbu.1, pbu.2 + ∑ i : Fin s, pbu.1 i * a i)
  refine ⟨μ, fun x => ?_⟩
  have hlag : f x = ∑ a : Fin s → ZMod m, f a * zeroVecInd m p s (x - a) := by
    rw [Finset.sum_eq_single x]
    · simp [zeroVecInd]
    · intro a _ hne
      have hsub : x - a ≠ 0 := sub_ne_zero.mpr hne.symm
      simp [zeroVecInd, hsub]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hlag]
  simp_rw [hμ₀, evalZpqe, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hreindex :
      ∀ (a : Fin s → ZMod m),
        (∑ pbu : (Fin s → ZMod m) × ZMod m,
          f a * (μ₀ pbu * boolZeroInd m p ((∑ i, pbu.1 i * (x - a) i) + pbu.2))) =
        ∑ pbu : (Fin s → ZMod m) × ZMod m,
          (f a * μ₀ (pbu.1, pbu.2 + ∑ i, pbu.1 i * a i)) *
            boolZeroInd m p ((∑ i, pbu.1 i * x i) + pbu.2) := by
    intro a
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => ?_
    let shift : ZMod m ≃ ZMod m := Equiv.addRight (∑ i, β i * a i)
    rw [← Equiv.sum_comp shift]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hlin : (∑ i : Fin s, β i * (x - a) i) + (u + ∑ i, β i * a i) =
        (∑ i : Fin s, β i * x i) + u := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    change f a * (μ₀ (β, u + ∑ i, β i * a i) *
        boolZeroInd m p ((∑ i, β i * (x - a) i) + (u + ∑ i, β i * a i))) = _
    rw [hlin, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [hreindex]
  rw [Finset.sum_comm]
  simp only [μ, Finset.sum_mul]

/-! ### 3. Bounded-Depth Modular and Affine Circuit Models -/

/-- A bounded-fan-in `AND_d` gate on `n` Boolean inputs, selecting a subset of at most `d` inputs.
-/
@[ext]
structure AndGate (d n : ℕ) where
  /-- Input wires fed into this conjunction gate. -/
  inputs : Finset (Fin n)
  /-- Fan-in bound: at most `d` inputs. -/
  card_le : inputs.card ≤ d

/-- Evaluation of an `AndGate`: `true` iff all selected input wires are `true`. -/
@[expose] def AndGate.eval {d n : ℕ} (g : AndGate d n) (x : Fin n → Bool) : Bool :=
  decide (∀ i ∈ g.inputs, x i = true)

@[simp] theorem AndGate.eval_eq_true {d n : ℕ} (g : AndGate d n) (x : Fin n → Bool) :
    g.eval x = true ↔ ∀ i ∈ g.inputs, x i = true := by
  simp [AndGate.eval]

/-- A `MOD_m` gate on `r` Boolean inputs with integer weights modulo `m` (modeling multiple wires)
and an accepting set `accept ⊆ ℤ_m`. -/
@[ext]
structure ModGate (m r : ℕ) where
  /-- Wire multiplicities in `ℤ_m` for each input wire. -/
  weights : Fin r → ZMod m
  /-- Accepting subset of residues in `ℤ_m`. -/
  accept : Finset (ZMod m)

/-- Evaluation of a `ModGate`: `true` iff the weighted sum mod `m` lies in `accept`. -/
@[expose] def ModGate.eval {m r : ℕ} (g : ModGate m r) (x : Fin r → Bool) : Bool :=
  decide ((∑ i : Fin r, if x i then g.weights i else 0) ∈ g.accept)

/-- A `Σ_{(p,ν)}` gate on `r` Boolean inputs computing `∑ α_i (b_i, ..., b_i) + shift` in `ℤ_p^ν`,
where each `α_i ∈ End(ℤ_p^ν)` is represented by its `ν × ν` entry table over `ℤ_p`. -/
@[ext]
structure SigmaGate (p ν r : ℕ) where
  /-- Endomorphism matrices `α_i ∈ End(ℤ_p^ν)` attached to each Boolean input wire. -/
  coeffs : Fin r → Fin ν → Fin ν → ZMod p
  /-- Affine shift `d ∈ ℤ_p^ν`. -/
  shift : Fin ν → ZMod p

/-- Evaluation of a `SigmaGate` in `ℤ_p^ν`. -/
@[expose] def SigmaGate.eval {p ν r : ℕ} (g : SigmaGate p ν r) (x : Fin r → Bool) :
    Fin ν → ZMod p :=
  fun t => (∑ i : Fin r, ∑ u : Fin ν, g.coeffs i t u * (if x i then (1 : ZMod p) else 0)) +
    g.shift t

/-- Boolean variant `Σ_{(p,ν)}^c` testing equality with `c ∈ ℤ_p^ν`. -/
@[expose] def SigmaGate.evalEq {p ν r : ℕ} (g : SigmaGate p ν r) (c : Fin ν → ZMod p)
    (x : Fin r → Bool) : Bool :=
  decide (g.eval x = c)

/-- Helper: diagonal endomorphism sending `(1, ..., 1)` to a target vector `v ∈ ℤ_p^ν`. -/
private def diagOfVec {p ν : ℕ} (v : Fin ν → ZMod p) : Fin ν → Fin ν → ZMod p :=
  fun t u => if t = u then v t else 0

private theorem sum_diagOfVec {p ν : ℕ} (v : Fin ν → ZMod p) (b : Bool) (t : Fin ν) :
    (∑ u : Fin ν, diagOfVec v t u * (if b then (1 : ZMod p) else 0)) =
      if b then v t else 0 := by
  rw [Finset.sum_eq_single t]
  · cases b <;> simp [diagOfVec]
  · intro u _ hne; simp [diagOfVec, hne.symm]
  · intro h; exact absurd (Finset.mem_univ t) h

/-- An `AND_n ∘ Σ_{(p,k)}`-circuit computing a function `{0,1}^n → ℤ_p^k`. -/
structure AndSigmaCircuit (n p k : ℕ) where
  /-- Number of bottom-layer `AND_n` gates. -/
  numAnd : ℕ
  /-- Bottom-layer `AND_n` gates. -/
  andGates : Fin numAnd → AndGate n n
  /-- Output `Σ_{(p,k)}` gate. -/
  outGate : SigmaGate p k numAnd

/-- Total gate count of an `AndSigmaCircuit`. -/
@[expose] def AndSigmaCircuit.size {n p k : ℕ} (C : AndSigmaCircuit n p k) : ℕ :=
  C.numAnd + 1

/-- Evaluation of an `AndSigmaCircuit`. -/
@[expose] def AndSigmaCircuit.eval {n p k : ℕ} (C : AndSigmaCircuit n p k) (x : Fin n → Bool) :
    Fin k → ZMod p :=
  C.outGate.eval (fun j => (C.andGates j).eval x)

/-- A `MOD_m ∘ AND_d`-circuit computing a Boolean function `{0,1}^n → {0,1}`. -/
structure ModAndCircuit (m d n : ℕ) where
  /-- Number of bottom-layer `MOD_m` gates (at most `d`). -/
  numMod : ℕ
  /-- Fan-in bound for the output `AND_d` gate. -/
  numMod_le : numMod ≤ d
  /-- Bottom-layer `MOD_m` gates. -/
  modGates : Fin numMod → ModGate m n

/-- Total gate count of a `ModAndCircuit`. -/
@[expose] def ModAndCircuit.size {m d n : ℕ} (C : ModAndCircuit m d n) : ℕ :=
  C.numMod + 1

/-- Evaluation of a `ModAndCircuit`. -/
@[expose] def ModAndCircuit.eval {m d n : ℕ} (C : ModAndCircuit m d n) (x : Fin n → Bool) : Bool :=
  decide (∀ j : Fin C.numMod, (C.modGates j).eval x = true)

/-- A `MOD_m ∘ Σ_{(p,1)}`-circuit computing a function `{0,1}^n → ℤ_p`. -/
structure ModSigmaCircuit (m p n : ℕ) where
  /-- Number of bottom-layer `MOD_m` gates. -/
  numMod : ℕ
  /-- Bottom-layer `MOD_m` gates. -/
  modGates : Fin numMod → ModGate m n
  /-- Output `Σ_{(p,1)}` gate. -/
  outGate : SigmaGate p 1 numMod

/-- Total gate count of a `ModSigmaCircuit`. -/
@[expose] def ModSigmaCircuit.size {m p n : ℕ} (C : ModSigmaCircuit m p n) : ℕ :=
  C.numMod + 1

/-- Evaluation of a `ModSigmaCircuit` valued in `ℤ_p`. -/
@[expose] def ModSigmaCircuit.eval {m p n : ℕ} (C : ModSigmaCircuit m p n) (x : Fin n → Bool) :
    ZMod p :=
  C.outGate.eval (fun j => (C.modGates j).eval x) 0

/-- A `MOD_m ∘ MOD_p`-circuit computing a Boolean function `{0,1}^n → {0,1}`. -/
structure ModModCircuit (m p n : ℕ) where
  /-- Number of bottom-layer `MOD_m` gates. -/
  numMod : ℕ
  /-- Bottom-layer `MOD_m` gates. -/
  modGates : Fin numMod → ModGate m n
  /-- Output `MOD_p` gate. -/
  outGate : ModGate p numMod

/-- Total gate count of a `ModModCircuit`. -/
@[expose] def ModModCircuit.size {m p n : ℕ} (C : ModModCircuit m p n) : ℕ :=
  C.numMod + 1

/-- Evaluation of a `ModModCircuit`. -/
@[expose] def ModModCircuit.eval {m p n : ℕ} (C : ModModCircuit m p n) (x : Fin n → Bool) : Bool :=
  C.outGate.eval (fun j => (C.modGates j).eval x)

/-- An `AND_d ∘ MOD_m ∘ OR_s`-circuit computing a Boolean function `{0,1}^n → {0,1}`. -/
structure AndModOrCircuit (d m s n : ℕ) where
  /-- Number of bottom-layer `AND_d` gates. -/
  numAnd : ℕ
  /-- Bottom-layer `AND_d` gates. -/
  andGates : Fin numAnd → AndGate d n
  /-- Number of middle-layer `MOD_m` gates (at most `s`). -/
  numMod : ℕ
  /-- Fan-in bound for the output `OR_s` gate. -/
  numMod_le : numMod ≤ s
  /-- Middle-layer `MOD_m` gates reading the `AND_d` layer. -/
  modGates : Fin numMod → ModGate m numAnd

/-- Total gate count of an `AndModOrCircuit`. -/
@[expose] def AndModOrCircuit.size {d m s n : ℕ} (C : AndModOrCircuit d m s n) : ℕ :=
  C.numAnd + C.numMod + 1

/-- Evaluation of an `AndModOrCircuit`. -/
@[expose] def AndModOrCircuit.eval {d m s n : ℕ} (C : AndModOrCircuit d m s n)
    (x : Fin n → Bool) : Bool :=
  decide (∃ j : Fin C.numMod, (C.modGates j).eval (fun i => (C.andGates i).eval x) = true)

/-- A 3-level `AND_d ∘ MOD_m ∘ MOD_p`-circuit computing a Boolean function `{0,1}^n → {0,1}`. -/
structure AndModModCircuit (d m p n : ℕ) where
  /-- Number of bottom-layer `AND_d` gates. -/
  numAnd : ℕ
  /-- Bottom-layer `AND_d` gates. -/
  andGates : Fin numAnd → AndGate d n
  /-- Number of middle-layer `MOD_m` gates. -/
  numMod : ℕ
  /-- Middle-layer `MOD_m` gates reading the `AND_d` layer. -/
  modGates : Fin numMod → ModGate m numAnd
  /-- Output `MOD_p` gate reading the `MOD_m` layer. -/
  outGate : ModGate p numMod

/-- Total gate count of an `AndModModCircuit`. -/
@[expose] def AndModModCircuit.size {d m p n : ℕ} (C : AndModModCircuit d m p n) : ℕ :=
  C.numAnd + C.numMod + 1

/-- Evaluation of an `AndModModCircuit`. -/
@[expose] def AndModModCircuit.eval {d m p n : ℕ} (C : AndModModCircuit d m p n)
    (x : Fin n → Bool) : Bool :=
  C.outGate.eval (fun j => (C.modGates j).eval (fun i => (C.andGates i).eval x))

/-- A 5-level `AND_d ∘ MOD_m ∘ MOD_p ∘ AND_{d'} ∘ Σ_{(p,ν)}^c`-circuit. -/
structure FiveLevelCircuit (d m p d' ν n : ℕ) (c : Fin ν → ZMod p) where
  /-- Layer 1: `AND_d` gates on the inputs. -/
  numAnd1 : ℕ
  /-- Layer 1 gate specifications. -/
  and1Gates : Fin numAnd1 → AndGate d n
  /-- Layer 2: `MOD_m` gates reading Layer 1. -/
  numMod1 : ℕ
  /-- Layer 2 gate specifications. -/
  mod1Gates : Fin numMod1 → ModGate m numAnd1
  /-- Layer 3: `MOD_p` gates reading Layer 2. -/
  numMod2 : ℕ
  /-- Layer 3 gate specifications. -/
  mod2Gates : Fin numMod2 → ModGate p numMod1
  /-- Layer 4: `AND_{d'}` gates reading Layer 3. -/
  numAnd2 : ℕ
  /-- Layer 4 gate specifications. -/
  and2Gates : Fin numAnd2 → AndGate d' numMod2
  /-- Layer 5: output `Σ_{(p,ν)}^c` gate reading Layer 4. -/
  outGate : SigmaGate p ν numAnd2

/-- Total gate count of a `FiveLevelCircuit`. -/
@[expose] def FiveLevelCircuit.size {d m p d' ν n : ℕ} {c : Fin ν → ZMod p}
    (C : FiveLevelCircuit d m p d' ν n c) : ℕ :=
  C.numAnd1 + C.numMod1 + C.numMod2 + C.numAnd2 + 1

/-- Evaluation of a `FiveLevelCircuit`. -/
@[expose] def FiveLevelCircuit.eval {d m p d' ν n : ℕ} {c : Fin ν → ZMod p}
    (C : FiveLevelCircuit d m p d' ν n c) (x : Fin n → Bool) : Bool :=
  let y1 : Fin C.numAnd1 → Bool := fun i => (C.and1Gates i).eval x
  let y2 : Fin C.numMod1 → Bool := fun j => (C.mod1Gates j).eval y1
  let y3 : Fin C.numMod2 → Bool := fun k => (C.mod2Gates k).eval y2
  let y4 : Fin C.numAnd2 → Bool := fun l => (C.and2Gates l).eval y3
  C.outGate.evalEq c y4

/-! ### 4. Circuit Normal Forms and Composition Closure -/

/-- Evaluation of `MvPolynomial.aeval` composes with `MvPolynomial.eval`. -/
theorem eval_aeval_mvPoly {σ τ R : Type*} [CommRing R] (f : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) (x : τ → R) :
    MvPolynomial.eval x (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ihp => simp [ihp]

/-- Boolean Möbius inversion on `Finset (Fin n)`: every function `{0,1}^n → M` into an abelian
group is a sum of monomials `∑ S, coeff S · 1_{S ⊆ supp(x)}`. -/
theorem bool_mobius_inversion {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : (Fin n → Bool) → M) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n),
      if ∀ i ∈ S, x i = true then
        ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (fun i => decide (i ∈ T))
      else 0 := by
  let A : Finset (Fin n) := Finset.univ.filter fun i => x i = true
  have hiff : ∀ S : Finset (Fin n), (∀ i ∈ S, x i = true) ↔ S ⊆ A := by
    intro S
    simp [A, Finset.subset_iff]
  have hstep1 :
      (∑ S : Finset (Fin n),
        if ∀ i ∈ S, x i = true then
          ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (fun i => decide (i ∈ T))
        else 0) =
      ∑ S ∈ A.powerset,
        ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (fun i => decide (i ∈ T)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp [hiff]
  rw [hstep1]
  have hswap :
      (∑ S ∈ A.powerset,
        ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (fun i => decide (i ∈ T))) =
      ∑ T ∈ A.powerset,
        (∑ S ∈ (A \ T).powerset, ((-1 : ℤ) ^ S.card)) • f (fun i => decide (i ∈ T)) := by
    have h1 : ∀ S ∈ A.powerset,
        (∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (fun i => decide (i ∈ T))) =
        ∑ T ∈ A.powerset, if T ⊆ S then
          ((-1 : ℤ) ^ (S.card - T.card)) • f (fun i => decide (i ∈ T)) else 0 := by
      intro S hS
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hTS => ⟨hTS.trans (Finset.mem_powerset.mp hS), hTS⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTA : T ⊆ A := Finset.mem_powerset.mp hT
    rw [← Finset.sum_filter, Finset.sum_smul]
    refine Finset.sum_bij (fun S _ => S \ T) ?_ ?_ ?_ ?_
    · intro S hS
      have hS' := Finset.mem_filter.mp hS
      rw [Finset.mem_powerset] at hS' ⊢
      exact Finset.sdiff_subset_sdiff hS'.1 (Finset.Subset.refl T)
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1' := (Finset.mem_filter.mp hS₁).2
      have h2' := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.sdiff_union_of_subset h1', ← Finset.sdiff_union_of_subset h2', hEq]
    · intro U hU
      have hU' : U ⊆ A \ T := Finset.mem_powerset.mp hU
      refine ⟨U ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_right⟩,
        ?_⟩
      · exact Finset.union_subset (hU'.trans Finset.sdiff_subset) hTA
      · exact Finset.union_sdiff_cancel_right
          (Finset.disjoint_of_subset_left hU' disjoint_sdiff_self_left)
    · intro S hS
      have hTS := (Finset.mem_filter.mp hS).2
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTS]
  rw [hswap]
  have hsum_alt : ∀ D : Finset (Fin n),
      (∑ U ∈ D.powerset, (-1 : ℤ) ^ U.card) = if D = ∅ then 1 else 0 := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | @insert a D haD ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun U₁ hU₁ U₂ hU₂ hEq => by
          have h1 : a ∉ U₁ := fun h => haD (Finset.mem_powerset.mp hU₁ h)
          have h2 : a ∉ U₂ := fun h => haD (Finset.mem_powerset.mp hU₂ h)
          have := congrArg (fun S => S.erase a) hEq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
        have hcards : ∀ U ∈ D.powerset,
            (-1 : ℤ) ^ (insert a U).card = -((-1 : ℤ) ^ U.card) := by
          intro U hU
          have haU : a ∉ U := fun h => haD (Finset.mem_powerset.mp hU h)
          rw [Finset.card_insert_of_notMem haU, pow_succ]
          ring
        rw [Finset.sum_congr rfl hcards, Finset.sum_neg_distrib, add_neg_cancel]
        simp
      · rw [Finset.disjoint_left]
        intro U hU hmem
        obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hmem
        exact haD (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))
  simp_rw [hsum_alt]
  rw [Finset.sum_eq_single A]
  · simp only [Finset.sdiff_self, ↓reduceIte, one_zsmul]
    congr 1
    funext i
    simp [A]
  · intro T hT hne
    have hTA : T ⊆ A := Finset.mem_powerset.mp hT
    have hsne : A \ T ≠ ∅ := by
      intro hemp
      exact hne (Finset.Subset.antisymm hTA (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    simp [hsne]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl A)) h

/-- Every function `{0,1}^n → ℤ_p^k` can be
computed by an `AND_n ∘ Σ_{(p,k)}`-circuit of size at most `2^n`. -/
theorem exists_andSigmaCircuit_of_fun {n p k : ℕ} (f : (Fin n → Bool) → (Fin k → ZMod p)) :
    ∃ C : AndSigmaCircuit n p k, C.size ≤ 2 ^ n ∧ ∀ x, C.eval x = f x := by
  let nonEmptySubs : Finset (Finset (Fin n)) := Finset.univ.erase ∅
  let e : Fin nonEmptySubs.card ≃ nonEmptySubs := (Fintype.equivFinOfCardEq (by simp)).symm
  let coeff (S : Finset (Fin n)) : Fin k → ZMod p :=
    ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (S.card - T.card)) • f (fun i => decide (i ∈ T))
  let C : AndSigmaCircuit n p k :=
    { numAnd := nonEmptySubs.card
      andGates := fun j => ⟨(e j).1, by simpa using Finset.card_le_univ (e j).1⟩
      outGate :=
        { coeffs := fun j => diagOfVec (coeff (e j).1)
          shift := coeff ∅ } }
  refine ⟨C, ?_, fun x => ?_⟩
  · have hcard : nonEmptySubs.card + 1 = 2 ^ n := by
      have hmem : (∅ : Finset (Fin n)) ∈ (Finset.univ : Finset (Finset (Fin n))) :=
        Finset.mem_univ _
      rw [Finset.card_erase_of_mem hmem, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    simp only [AndSigmaCircuit.size, C, hcard, le_rfl]
  · funext t
    rw [bool_mobius_inversion f x]
    simp only [AndSigmaCircuit.eval, SigmaGate.eval, C, sum_diagOfVec, Finset.sum_apply]
    have hsplit := Finset.add_sum_erase (s := (Finset.univ : Finset (Finset (Fin n))))
      (f := fun S => (if ∀ i ∈ S, x i = true then coeff S else 0) t) (Finset.mem_univ ∅)
    rw [← hsplit, add_comm]
    congr 1
    · simp
    · rw [← Finset.sum_attach nonEmptySubs]
      refine Fintype.sum_equiv e _ _ fun j => ?_
      simp only [AndGate.eval, decide_eq_true_eq]
      split_ifs <;> rfl

/-- Normal form for `MOD_m ∘ AND_d` circuits: for square-free positive `m` and prime
`p ∤ m`, every `MOD_m ∘ AND_d`-circuit can be replaced by a `MOD_m ∘ Σ_{(p,1)}`-circuit of size
at most `m^{d+1} + 1` (i.e. `O(m^{d+1})`). -/
theorem exists_modSigmaCircuit_of_modAndCircuit {m d n p : ℕ}
    (hm : Squarefree m) (hp : p.Prime) (hndvd : ¬ p ∣ m) (C : ModAndCircuit m d n) :
    ∃ C' : ModSigmaCircuit m p n,
      C'.size ≤ m ^ (d + 1) + 1 ∧
      ∀ x, C'.eval x = if C.eval x then 1 else 0 := by
  have : NeZero m := ⟨hm.ne_zero⟩
  let F : (Fin C.numMod → ZMod m) → ZMod p := fun y =>
    if ∀ j : Fin C.numMod, y j ∈ (C.modGates j).accept then 1 else 0
  obtain ⟨μ, hμ⟩ := zpqe_representation hm hp hndvd F
  let Idx := (Fin C.numMod → ZMod m) × ZMod m
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let C' : ModSigmaCircuit m p n :=
    { numMod := Fintype.card Idx
      modGates := fun k =>
        let pbu := e k
        { weights := fun i => ∑ j : Fin C.numMod, pbu.1 j * (C.modGates j).weights i
          accept := {-pbu.2} }
      outGate :=
        { coeffs := fun k => diagOfVec (fun _ => μ (e k))
          shift := 0 } }
  refine ⟨C', ?_, fun x => ?_⟩
  · have hcard : Fintype.card Idx = m ^ (C.numMod + 1) := by
      simp [Idx, ZMod.card, pow_succ]
    simp only [ModSigmaCircuit.size, C', hcard]
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm.ne_zero
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hm1 (Nat.add_le_add_right C.numMod_le 1)) 1
  · let y : Fin C.numMod → ZMod m := fun j =>
      ∑ i : Fin n, if x i then (C.modGates j).weights i else 0
    have hF : F y = if C.eval x then 1 else 0 := by
      simp [F, y, ModAndCircuit.eval, ModGate.eval]
    rw [← hF, hμ y, evalZpqe]
    simp only [ModSigmaCircuit.eval, SigmaGate.eval, C', sum_diagOfVec, Pi.zero_apply, add_zero]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    set pbu := e k
    have hsum_eq :
        (∑ i : Fin n, if x i then ∑ j : Fin C.numMod, pbu.1 j * (C.modGates j).weights i else 0) =
        ∑ j : Fin C.numMod, pbu.1 j * y j := by
      simp only [y, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> simp
    have hmem_iff :
        ((∑ i : Fin n, if x i then ∑ j : Fin C.numMod, pbu.1 j * (C.modGates j).weights i else 0) ∈
          ({-pbu.2} : Finset (ZMod m))) ↔
        (∑ j : Fin C.numMod, pbu.1 j * y j) + pbu.2 = 0 := by
      rw [hsum_eq, Finset.mem_singleton, eq_neg_iff_add_eq_zero]
    simp only [ModGate.eval, decide_eq_true_eq, hmem_iff, boolZeroInd]
    split_ifs <;> simp

/-- Helper: unary characteristic function `χ_T : ℤ_p → ℤ_p` represented as a univariate sum of
powers `∑_{k=0}^{p-1} c_k z^k` (using Fermat's little theorem `1 - (z - a)^{p-1}`). -/
private theorem exists_univariate_zmod_poly {p : ℕ} (hp : p.Prime) (T : Finset (ZMod p)) :
    ∃ c : Fin p → ZMod p,
      ∀ z : ZMod p, (∑ k : Fin p, c k * z ^ (k : ℕ)) = if z ∈ T then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let indPoly (a : ZMod p) (k : Fin p) : ZMod p :=
    (if (k : ℕ) = 0 then 1 else 0) -
      ((Nat.choose (p - 1) (k : ℕ) : ZMod p) * (-a) ^ (p - 1 - (k : ℕ)))
  have hind (a z : ZMod p) :
      (∑ k : Fin p, indPoly a k * z ^ (k : ℕ)) = if z = a then 1 else 0 := by
    simp only [indPoly, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ k : Fin p, (if (k : ℕ) = 0 then (1 : ZMod p) else 0) * z ^ (k : ℕ)) = 1 := by
      rw [Finset.sum_eq_single (⟨0, hp.pos⟩ : Fin p)]
      · simp
      · intro k _ hne
        have : (k : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 :
        (∑ k : Fin p,
          (Nat.choose (p - 1) (k : ℕ) : ZMod p) * (-a) ^ (p - 1 - (k : ℕ)) * z ^ (k : ℕ)) =
        (z - a) ^ (p - 1) := by
      rw [sub_eq_add_neg, add_pow]
      rw [Fin.sum_univ_eq_sum_range (f := fun k =>
        (Nat.choose (p - 1) k : ZMod p) * (-a) ^ (p - 1 - k) * z ^ k)]
      have hrange : Finset.range (p - 1 + 1) = Finset.range p := by
        rw [Nat.sub_add_cancel hp.one_le]
      rw [hrange]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h1, h2]
    by_cases hza : z = a
    · subst hza
      simp [zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)]
    · have hne : z - a ≠ 0 := sub_ne_zero.mpr hza
      simp [hza, ZMod.pow_card_sub_one_eq_one hne]
  refine ⟨fun k => ∑ a ∈ T, indPoly a k, fun z => ?_⟩
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [hind]
  by_cases hz : z ∈ T
  · rw [Finset.sum_eq_single z]
    · simp [hz]
    · intro a _ hne; simp [Ne.symm hne]
    · intro h; exact absurd hz h
  · simp only [hz, ↓reduceIte]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hne : z ≠ a := fun h => hz (h ▸ ha)
    simp [hne]

/-- Helper: a degree-`≤ d` polynomial `P` evaluated at Boolean inputs expands to a `ℤ_p`-linear
combination of at most `(r + 1)^d` `AND_d`-monomials. -/
theorem poly_of_linear_bool_expansion {p r d : ℕ}
    (P : MvPolynomial (Fin r) (ZMod p)) (hdeg : P.totalDegree ≤ d) :
    ∃ (coeffs : {S : Finset (Fin r) // S.card ≤ d} → ZMod p),
      ∀ x : Fin r → Bool,
        MvPolynomial.eval (fun i => if x i then (1 : ZMod p) else 0) P =
          ∑ S : {S : Finset (Fin r) // S.card ≤ d},
            coeffs S * if (∀ i ∈ S.1, x i = true) then 1 else 0 := by
  classical
  let coeffs : {S : Finset (Fin r) // S.card ≤ d} → ZMod p := fun S =>
    ∑ m ∈ P.support, if m.support = S.1 then P.coeff m else 0
  refine ⟨coeffs, fun x => ?_⟩
  rw [MvPolynomial.eval_eq']
  have hterm : ∀ m ∈ P.support,
      (∏ i ∈ m.support, (if x i then (1 : ZMod p) else 0) ^ (m i)) =
        if (∀ i ∈ m.support, x i = true) then (1 : ZMod p) else 0 := by
    intro m _
    by_cases hall : ∀ i ∈ m.support, x i = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      refine Finset.prod_eq_one fun i hi => ?_
      simp [hall i hi]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
      push Not at hall
      obtain ⟨i, hi, hxi⟩ := hall
      have hmi : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
      refine Finset.prod_eq_zero hi ?_
      simp [hxi, zero_pow hmi]
  have heq1 :
      (∑ m ∈ P.support, P.coeff m * ∏ i : Fin r, (if x i then (1 : ZMod p) else 0) ^ m i) =
      ∑ m ∈ P.support, P.coeff m * if (∀ i ∈ m.support, x i = true) then 1 else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hprod :
        (∏ i : Fin r, (if x i then (1 : ZMod p) else 0) ^ m i) =
        ∏ i ∈ m.support, (if x i then (1 : ZMod p) else 0) ^ m i := by
      symm
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hprod, hterm m hm]
  rw [heq1]
  simp only [coeffs, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hcard : m.support.card ≤ d := by
    have h1 : m.support.card ≤ m.sum fun _ e => e := by
      rw [Finsupp.sum]
      calc m.support.card = ∑ _ ∈ m.support, 1 := by simp
        _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i hi =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    exact h1.trans ((MvPolynomial.le_totalDegree hm).trans hdeg)
  rw [Finset.sum_eq_single ⟨m.support, hcard⟩]
  · simp
  · intro S _ hne
    have : m.support ≠ S.1 := fun h => hne (Subtype.ext h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Cardinality of subsets of `Fin r` of size at most `d` is at most `(r + 1)^d`. -/
theorem card_subsets_le_pow (r d : ℕ) :
    Fintype.card {S : Finset (Fin r) // S.card ≤ d} ≤ (r + 1) ^ d := by
  have hinj : ∀ S : {S : Finset (Fin r) // S.card ≤ d},
      ∃ f : Fin d → Option (Fin r),
        ∀ i : Fin r, i ∈ S.1 ↔ ∃ j : Fin d, f j = some i := by
    intro S
    let L := S.1.toList
    have hlen : L.length ≤ d := by simpa [L] using S.2
    refine ⟨fun j => L[j.val]?, fun i => ?_⟩
    constructor
    · intro hi
      have hiL : i ∈ L := Finset.mem_toList.mpr hi
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hiL
      exact ⟨⟨k, lt_of_lt_of_le hk hlen⟩, List.getElem?_eq_getElem hk⟩
    · rintro ⟨j, hj⟩
      exact Finset.mem_toList.mp (List.mem_of_getElem? hj)
  choose toFn htoFn using hinj
  have hfn_inj : Function.Injective toFn := by
    intro S₁ S₂ hEq
    apply Subtype.ext
    ext i
    rw [htoFn S₁ i, htoFn S₂ i, hEq]
  calc Fintype.card {S : Finset (Fin r) // S.card ≤ d}
      ≤ Fintype.card (Fin d → Option (Fin r)) := Fintype.card_le_of_injective toFn hfn_inj
    _ = (r + 1) ^ d := by simp [Fintype.card_option]

/-- Merging a finite `ℤ_p`-linear combination of `ModSigmaCircuit`s into a single
`ModSigmaCircuit` of size at most `∑ numMod + 1`. -/
private theorem merge_modSigmaCircuits {m p n t : ℕ}
    (w : Fin t → ZMod p) (Cs : Fin t → ModSigmaCircuit m p n) :
    ∃ C : ModSigmaCircuit m p n,
      C.size ≤ (∑ j : Fin t, (Cs j).numMod) + 1 ∧
      ∀ x, C.eval x = ∑ j : Fin t, w j * (Cs j).eval x := by
  let Idx := Σ j : Fin t, Fin (Cs j).numMod
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let C : ModSigmaCircuit m p n :=
    { numMod := Fintype.card Idx
      modGates := fun k => (Cs (e k).1).modGates (e k).2
      outGate :=
        { coeffs := fun k a b => w (e k).1 * (Cs (e k).1).outGate.coeffs (e k).2 a b
          shift := fun a => ∑ j : Fin t, w j * (Cs j).outGate.shift a } }
  refine ⟨C, ?_, fun x => ?_⟩
  · simp [ModSigmaCircuit.size, C, Idx, Fintype.card_sigma]
  · simp only [ModSigmaCircuit.eval, SigmaGate.eval, C, Fin.sum_univ_one, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_equiv e _ (fun y : Idx =>
      w y.1 * (Cs y.1).outGate.coeffs y.2 0 0 *
        if ((Cs y.1).modGates y.2).eval x = true then (1 : ZMod p) else 0) (fun _ => rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- Collapsing a degree-`≤ d` polynomial of `r` `ModGate m n` outputs into a
`ModSigmaCircuit m p n` of size at most `m ^ (d + 1) * (r + 1) ^ d + 1`. -/
theorem modSigmaCircuit_of_poly_of_modGates {m p n r d : ℕ}
    (hm : Squarefree m) (hp : p.Prime) (hndvd : ¬ p ∣ m)
    (gates : Fin r → ModGate m n) (P : MvPolynomial (Fin r) (ZMod p))
    (hdeg : P.totalDegree ≤ d) :
    ∃ C : ModSigmaCircuit m p n,
      C.size ≤ m ^ (d + 1) * (r + 1) ^ d + 1 ∧
      ∀ x, C.eval x = MvPolynomial.eval (fun i => if (gates i).eval x then 1 else 0) P := by
  obtain ⟨coeffs, hcoeffs⟩ := poly_of_linear_bool_expansion P hdeg
  let SubTy := {S : Finset (Fin r) // S.card ≤ d}
  have hsingle : ∀ S : SubTy,
      ∃ C : ModSigmaCircuit m p n,
        C.numMod ≤ m ^ (d + 1) ∧
        ∀ x, C.eval x = if (∀ i ∈ S.1, (gates i).eval x = true) then 1 else 0 := by
    intro S
    let eS : Fin S.1.card ≃ S.1 := (Fintype.equivFinOfCardEq (by simp)).symm
    let M : ModAndCircuit m d n :=
      { numMod := S.1.card
        numMod_le := S.2
        modGates := fun j => gates (eS j).1 }
    obtain ⟨C', hsize, heval⟩ := exists_modSigmaCircuit_of_modAndCircuit hm hp hndvd M
    refine ⟨C', by simp [ModSigmaCircuit.size] at hsize; omega, fun x => ?_⟩
    rw [heval x]
    have hiff : M.eval x = true ↔ ∀ i ∈ S.1, (gates i).eval x = true := by
      simp only [ModAndCircuit.eval, decide_eq_true_eq, M]
      constructor
      · intro h i hi
        have := h (eS.symm ⟨i, hi⟩)
        simpa using this
      · intro h j
        exact h (eS j).1 (eS j).2
    by_cases h : ∀ i ∈ S.1, (gates i).eval x = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)), ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun ht => h (hiff.mp ht)),
        ite_eq_right_of_eq_false _ _ (eq_false h)]
  choose Cs hCs_sz hCs_ev using hsingle
  let eSub : Fin (Fintype.card SubTy) ≃ SubTy := (Fintype.equivFin SubTy).symm
  obtain ⟨C, hsize, heval⟩ := merge_modSigmaCircuits
    (fun k => coeffs (eSub k)) (fun k => Cs (eSub k))
  refine ⟨C, ?_, fun x => ?_⟩
  · have hsum : (∑ k : Fin (Fintype.card SubTy), (Cs (eSub k)).numMod) ≤
        m ^ (d + 1) * (r + 1) ^ d := by
      calc (∑ k : Fin (Fintype.card SubTy), (Cs (eSub k)).numMod)
          ≤ ∑ _k : Fin (Fintype.card SubTy), m ^ (d + 1) :=
            Finset.sum_le_sum fun k _ => hCs_sz (eSub k)
        _ = Fintype.card SubTy * m ^ (d + 1) := by simp
        _ ≤ (r + 1) ^ d * m ^ (d + 1) :=
            Nat.mul_le_mul_right _ (card_subsets_le_pow r d)
        _ = m ^ (d + 1) * (r + 1) ^ d := Nat.mul_comm _ _
    omega
  · rw [heval x, hcoeffs (fun i => (gates i).eval x), ← Equiv.sum_comp eSub]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hCs_ev (eSub k) x]

/-- Unmod collapse for `MOD_m ∘ MOD_p` circuits: for square-free positive `m` and prime
`p ∤ m`, every `MOD_m ∘ MOD_p`-circuit of size `λ` can be computed by a `MOD_m ∘ Σ_{(p,1)}`-circuit
of size at most `m^p · λ^{p-1} + 1 ≤ 2 · m^p · λ^p` (i.e. `O(m^p λ^p)`). -/
theorem exists_modSigmaCircuit_of_modModCircuit {m p n : ℕ}
    (hm : Squarefree m) (hp : p.Prime) (hndvd : ¬ p ∣ m) (C : ModModCircuit m p n) :
    ∃ C' : ModSigmaCircuit m p n,
      C'.size ≤ 2 * m ^ p * C.size ^ p ∧
      ∀ x, C'.eval x = if C.eval x then 1 else 0 := by
  obtain ⟨c, hc⟩ := exists_univariate_zmod_poly hp C.outGate.accept
  let L : MvPolynomial (Fin C.numMod) (ZMod p) :=
    ∑ i : Fin C.numMod, MvPolynomial.C (C.outGate.weights i) * MvPolynomial.X i
  let P : MvPolynomial (Fin C.numMod) (ZMod p) :=
    ∑ k : Fin p, MvPolynomial.C (c k) * L ^ (k : ℕ)
  have hLdeg : L.totalDegree ≤ 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact MvPolynomial.totalDegree_X_le i)
  have hPdeg : P.totalDegree ≤ p - 1 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    calc (L ^ (k : ℕ)).totalDegree ≤ (k : ℕ) * L.totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ (k : ℕ) * 1 := Nat.mul_le_mul_left _ hLdeg
      _ = (k : ℕ) := Nat.mul_one _
      _ ≤ p - 1 := Nat.le_sub_one_of_lt k.isLt
  obtain ⟨C', hsize, heval⟩ :=
    modSigmaCircuit_of_poly_of_modGates hm hp hndvd C.modGates P hPdeg
  refine ⟨C', ?_, fun x => ?_⟩
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm.ne_zero
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    have hsz1 : 1 ≤ C.size := Nat.succ_le_succ (Nat.zero_le _)
    have hpow : C.size ^ (p - 1) ≤ C.size ^ p :=
      Nat.pow_le_pow_right hsz1 (Nat.sub_le p 1)
    have hmp : 1 ≤ m ^ p * C.size ^ p :=
      Nat.mul_pos (Nat.pow_pos hm1) (Nat.pow_pos hsz1)
    have h1 : C'.size ≤ m ^ p * C.size ^ (p - 1) + 1 := by
      simpa [ModModCircuit.size, hp1] using hsize
    have h2 : m ^ p * C.size ^ (p - 1) ≤ m ^ p * C.size ^ p :=
      Nat.mul_le_mul_left _ hpow
    calc C'.size ≤ m ^ p * C.size ^ (p - 1) + 1 := h1
      _ ≤ m ^ p * C.size ^ p + m ^ p * C.size ^ p := Nat.add_le_add h2 hmp
      _ = 2 * m ^ p * C.size ^ p := by ring
  · rw [heval x]
    simp only [P, L, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      mul_ite, mul_one, mul_zero]
    rw [hc]
    simp [ModModCircuit.eval, ModGate.eval]

/-- Turning a Boolean-valued `ModSigmaCircuit m p n` into a `ModModCircuit m p n` of the
same size (since `1 ≠ 0` in `ℤ_p` for prime `p`). -/
theorem modModCircuit_of_bool_modSigmaCircuit {m p n : ℕ} (hp : p.Prime)
    (C : ModSigmaCircuit m p n) (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, C.eval x = if f x then 1 else 0) :
    ∃ C' : ModModCircuit m p n, C'.size = C.size ∧ ∀ x, C'.eval x = f x := by
  have : Fact p.Prime := ⟨hp⟩
  let C' : ModModCircuit m p n :=
    { numMod := C.numMod
      modGates := C.modGates
      outGate :=
        { weights := fun j => C.outGate.coeffs j 0 0
          accept := {1 - C.outGate.shift 0} } }
  refine ⟨C', rfl, fun x => ?_⟩
  have hEv := hf x
  simp only [ModSigmaCircuit.eval, SigmaGate.eval, Fin.sum_univ_one] at hEv
  have hsum : (∑ j : Fin C.numMod, if (C.modGates j).eval x then C.outGate.coeffs j 0 0 else 0) =
      ∑ j : Fin C.numMod, C.outGate.coeffs j 0 0 *
        if (C.modGates j).eval x then (1 : ZMod p) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    cases (C.modGates j).eval x <;> simp
  have hiff :
      ((∑ j : Fin C.numMod, if (C.modGates j).eval x then C.outGate.coeffs j 0 0 else 0) ∈
        ({1 - C.outGate.shift 0} : Finset (ZMod p))) ↔ f x = true := by
    rw [Finset.mem_singleton, hsum, eq_sub_iff_add_eq, hEv]
    cases f x
    · simp [(zero_ne_one : (0 : ZMod p) ≠ 1)]
    · simp
  change decide ((∑ j : Fin C.numMod, if (C.modGates j).eval x then C.outGate.coeffs j 0 0 else 0) ∈
    ({1 - C.outGate.shift 0} : Finset (ZMod p))) = f x
  cases hf' : f x
  · exact decide_eq_false (by rw [hiff, hf']; decide)
  · exact decide_eq_true (hiff.mpr hf')

/-- Composition closure for `MOD_m ∘ MOD_p` circuits: let `m` be square-free positive,
`p ∤ m` prime, and `g : {0,1}^k → {0,1}` a `k`-ary Boolean function. If `f_1, ..., f_k` are
computed by `MOD_m ∘ MOD_p`-circuits of size at most `λ`, then `g(f_1, ..., f_k)` is computed by
a `MOD_m ∘ MOD_p`-circuit of size `O(λ^{kp})` (with constant depending only on `m, p, k`). -/
theorem exists_modModCircuit_comp {m p k : ℕ}
    (hm : Squarefree m) (hp : p.Prime) (hndvd : ¬ p ∣ m)
    (g : (Fin k → Bool) → Bool) :
    ∃ B : ℕ, ∀ (n lam : ℕ), 1 ≤ lam →
      ∀ (fs : Fin k → ModModCircuit m p n),
      (∀ j, (fs j).size ≤ lam) →
      ∃ C : ModModCircuit m p n,
        C.size ≤ B * lam ^ (k * p) ∧
        ∀ x, C.eval x = g (fun j => (fs j).eval x) := by
  have : Fact p.Prime := ⟨hp⟩
  let coeff (S : Finset (Fin k)) : ZMod p :=
    ∑ T ∈ S.powerset,
      ((-1 : ℤ) ^ (S.card - T.card)) • (if g (fun j => decide (j ∈ T)) then (1 : ZMod p) else 0)
  let Pg : MvPolynomial (Fin k) (ZMod p) :=
    ∑ S : Finset (Fin k), MvPolynomial.C (coeff S) * ∏ j ∈ S, MvPolynomial.X j
  have hPg_deg : Pg.totalDegree ≤ k := by
    refine MvPolynomial.totalDegree_finsetSum_le fun S _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc (∑ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin k) (ZMod p)).totalDegree)
        ≤ ∑ _ ∈ S, 1 := Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_X_le j
      _ = S.card := by simp
      _ ≤ k := by simpa using Finset.card_le_univ S
  have hPg_eval : ∀ b : Fin k → Bool,
      MvPolynomial.eval (fun j => if b j then (1 : ZMod p) else 0) Pg =
        if g b then 1 else 0 := by
    intro b
    have hmob := bool_mobius_inversion (fun y => if g y then (1 : ZMod p) else 0) b
    rw [hmob]
    simp only [Pg, map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : ∀ j ∈ S, b j = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hS)]
      have hprod1 : (∏ j ∈ S, if b j then (1 : ZMod p) else 0) = 1 :=
        Finset.prod_eq_one fun j hj => by simp [hS j hj]
      rw [hprod1, mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hS)]
      push Not at hS
      obtain ⟨j, hj, hbj⟩ := hS
      have hprod0 : (∏ i ∈ S, if b i then (1 : ZMod p) else 0) = 0 :=
        Finset.prod_eq_zero hj (by simp [hbj])
      rw [hprod0, mul_zero]
  let B : ℕ := m ^ (k + 1) * (2 * k * m ^ p + 1) ^ k + 1
  refine ⟨B, fun n lam hlam fs hfs => ?_⟩
  have hconv : ∀ j : Fin k, ∃ Cj : ModSigmaCircuit m p n,
      Cj.size ≤ 2 * m ^ p * lam ^ p ∧
      ∀ x, Cj.eval x = if (fs j).eval x then 1 else 0 := by
    intro j
    obtain ⟨Cj, hsz, hev⟩ := exists_modSigmaCircuit_of_modModCircuit hm hp hndvd (fs j)
    refine ⟨Cj, hsz.trans ?_, hev⟩
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hfs j) p)
  choose Cs hCs_sz hCs_ev using hconv
  let Idx := Σ j : Fin k, Fin (Cs j).numMod
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let allGates : Fin (Fintype.card Idx) → ModGate m n := fun idx =>
    (Cs (e idx).1).modGates (e idx).2
  let linForm (j : Fin k) : MvPolynomial (Fin (Fintype.card Idx)) (ZMod p) :=
    MvPolynomial.C ((Cs j).outGate.shift 0) +
      ∑ idx : Fin (Fintype.card Idx),
        if h : (e idx).1 = j then
          MvPolynomial.C ((Cs j).outGate.coeffs (h ▸ (e idx).2) 0 0) * MvPolynomial.X idx
        else 0
  have hlin_deg (j : Fin k) : (linForm j).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
    · refine MvPolynomial.totalDegree_finsetSum_le fun idx _ => ?_
      split_ifs
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact MvPolynomial.totalDegree_X_le idx)
      · simp
  have hlin_eval (j : Fin k) (x : Fin n → Bool) :
      MvPolynomial.eval (fun idx => if (allGates idx).eval x then 1 else 0) (linForm j) =
        (Cs j).eval x := by
    simp only [linForm, map_add, map_sum, MvPolynomial.eval_C, ModSigmaCircuit.eval,
      SigmaGate.eval, Fin.sum_univ_one]
    rw [add_comm]
    congr 1
    rw [Fintype.sum_equiv e _ (fun y : Idx =>
      if h : y.1 = j then
        (Cs j).outGate.coeffs (h ▸ y.2) 0 0 *
          if ((Cs y.1).modGates y.2).eval x = true then (1 : ZMod p) else 0
      else 0) (fun idx => by
        by_cases h : (e idx).1 = j
        · simp [h, allGates]
        · simp [h]), Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp
    · intro j' _ hne
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  let Q : MvPolynomial (Fin (Fintype.card Idx)) (ZMod p) := MvPolynomial.aeval linForm Pg
  have hQ_deg : Q.totalDegree ≤ k :=
    (MvPolynomial.totalDegree_aeval_le hlin_deg Pg).trans hPg_deg
  obtain ⟨Csum, hCsum_sz, hCsum_ev⟩ :=
    modSigmaCircuit_of_poly_of_modGates hm hp hndvd allGates Q hQ_deg
  have hCsum_bool : ∀ x, Csum.eval x = if g (fun j => (fs j).eval x) then 1 else 0 := by
    intro x
    rw [hCsum_ev x, ← hPg_eval (fun j => (fs j).eval x)]
    simp only [Q, eval_aeval_mvPoly]
    have hfn :
        (fun i : Fin k => MvPolynomial.eval (fun idx => if (allGates idx).eval x then 1 else 0)
          (linForm i)) = fun j => if (fs j).eval x then (1 : ZMod p) else 0 :=
      funext fun j => (hlin_eval j x).trans (hCs_ev j x)
    rw [hfn]
  obtain ⟨Cout, hCout_sz, hCout_ev⟩ :=
    modModCircuit_of_bool_modSigmaCircuit hp Csum (fun x => g (fun j => (fs j).eval x)) hCsum_bool
  refine ⟨Cout, ?_, hCout_ev⟩
  have hcard : Fintype.card Idx ≤ 2 * k * m ^ p * lam ^ p := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    calc (∑ j : Fin k, (Cs j).numMod)
        ≤ ∑ _ : Fin k, 2 * m ^ p * lam ^ p := Finset.sum_le_sum fun j _ => by
          have := hCs_sz j; simp only [ModSigmaCircuit.size] at this; omega
      _ = k * (2 * m ^ p * lam ^ p) := by simp
      _ = 2 * k * m ^ p * lam ^ p := by ring
  have hlam_pow : 1 ≤ lam ^ p := Nat.one_le_pow p lam hlam
  have hcard1 : Fintype.card Idx + 1 ≤ (2 * k * m ^ p + 1) * lam ^ p := by
    calc Fintype.card Idx + 1
        ≤ 2 * k * m ^ p * lam ^ p + 1 := Nat.add_le_add_right hcard 1
      _ ≤ 2 * k * m ^ p * lam ^ p + 1 * lam ^ p := by omega
      _ = (2 * k * m ^ p + 1) * lam ^ p := by ring
  have hpowk : (Fintype.card Idx + 1) ^ k ≤ (2 * k * m ^ p + 1) ^ k * lam ^ (k * p) := by
    calc (Fintype.card Idx + 1) ^ k
        ≤ ((2 * k * m ^ p + 1) * lam ^ p) ^ k := Nat.pow_le_pow_left hcard1 k
      _ = (2 * k * m ^ p + 1) ^ k * (lam ^ p) ^ k := mul_pow _ _ _
      _ = (2 * k * m ^ p + 1) ^ k * lam ^ (k * p) := by rw [← pow_mul, Nat.mul_comm p k]
  have hlam_kp : 1 ≤ lam ^ (k * p) := Nat.one_le_pow (k * p) lam hlam
  rw [hCout_sz]
  calc Csum.size
      ≤ m ^ (k + 1) * (Fintype.card Idx + 1) ^ k + 1 := hCsum_sz
    _ ≤ m ^ (k + 1) * ((2 * k * m ^ p + 1) ^ k * lam ^ (k * p)) + 1 * lam ^ (k * p) := by
        have := Nat.mul_le_mul_left (m ^ (k + 1)) hpowk
        omega
    _ = B * lam ^ (k * p) := by simp only [B]; ring

/-- Composition closure for 3-level `AND_d ∘ MOD_m ∘ MOD_p` circuits under a `k`-ary Boolean
function. -/
theorem exists_andModModCircuit_comp {d m p k : ℕ}
    (hm : Squarefree m) (hp : p.Prime) (hndvd : ¬ p ∣ m)
    (g : (Fin k → Bool) → Bool) :
    ∃ B : ℕ, ∀ (n lam : ℕ), 1 ≤ lam →
      ∀ (fs : Fin k → AndModModCircuit d m p n),
      (∀ j, (fs j).size ≤ lam) →
      ∃ C : AndModModCircuit d m p n,
        C.size ≤ B * lam ^ (k * p) ∧
        ∀ x, C.eval x = g (fun j => (fs j).eval x) := by
  obtain ⟨B₀, hB₀⟩ := exists_modModCircuit_comp hm hp hndvd g
  refine ⟨B₀ + k, fun n lam hlam fs hfs => ?_⟩
  let AndIdx := Σ j : Fin k, Fin (fs j).numAnd
  let eA : Fin (Fintype.card AndIdx) ≃ AndIdx := (Fintype.equivFin AndIdx).symm
  let pooledAnd : Fin (Fintype.card AndIdx) → AndGate d n := fun i =>
    (fs (eA i).1).andGates (eA i).2
  let topFs : Fin k → ModModCircuit m p (Fintype.card AndIdx) := fun j =>
    { numMod := (fs j).numMod
      modGates := fun r =>
        { weights := fun idx =>
            if h : (eA idx).1 = j then ((fs j).modGates r).weights (h ▸ (eA idx).2) else 0
          accept := ((fs j).modGates r).accept }
      outGate := (fs j).outGate }
  have htop_sz (j : Fin k) : (topFs j).size ≤ lam := by
    have := hfs j
    simp only [topFs, ModModCircuit.size, AndModModCircuit.size] at this ⊢
    omega
  obtain ⟨Ctop, hCtop_sz, hCtop_ev⟩ := hB₀ (Fintype.card AndIdx) lam hlam topFs htop_sz
  let C : AndModModCircuit d m p n :=
    { numAnd := Fintype.card AndIdx
      andGates := pooledAnd
      numMod := Ctop.numMod
      modGates := Ctop.modGates
      outGate := Ctop.outGate }
  refine ⟨C, ?_, fun x => ?_⟩
  · have hA_card : Fintype.card AndIdx ≤ k * lam := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      calc (∑ j : Fin k, (fs j).numAnd)
          ≤ ∑ _ : Fin k, lam := Finset.sum_le_sum fun j _ => by
            have := hfs j; simp only [AndModModCircuit.size] at this; omega
        _ = k * lam := by simp
    simp only [AndModModCircuit.size, C]
    simp only [ModModCircuit.size] at hCtop_sz
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hcard0 : Fintype.card AndIdx = 0 := by omega
      have hrhs : (B₀ + 0) * lam ^ (0 * p) = B₀ * lam ^ (0 * p) := by simp
      omega
    · have hkp : 0 < k * p := Nat.mul_pos hkpos hp.pos
      have hlam_le' : lam ≤ lam ^ (k * p) := Nat.le_self_pow hkp.ne' lam
      have hA_le : Fintype.card AndIdx ≤ k * lam ^ (k * p) :=
        hA_card.trans (Nat.mul_le_mul_left k hlam_le')
      calc Fintype.card AndIdx + Ctop.numMod + 1
          = Fintype.card AndIdx + (Ctop.numMod + 1) := by omega
        _ ≤ k * lam ^ (k * p) + B₀ * lam ^ (k * p) := Nat.add_le_add hA_le hCtop_sz
        _ = (B₀ + k) * lam ^ (k * p) := by ring
  · simp only [AndModModCircuit.eval, C]
    change Ctop.eval (fun i => (pooledAnd i).eval x) = g (fun j => (fs j).eval x)
    rw [hCtop_ev]
    congr 1
    funext j
    simp only [ModModCircuit.eval, AndModModCircuit.eval, topFs]
    congr 1
    funext r
    simp only [ModGate.eval]
    congr 1; congr 1
    rw [Fintype.sum_equiv eA _ (fun y : AndIdx =>
      if ((fs y.1).andGates y.2).eval x = true then
        if h : y.1 = j then ((fs j).modGates r).weights (h ▸ y.2) else 0
      else 0) (fun _ => rfl), Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun idx _ => ?_
      simp
    · intro j' _ hne
      refine Finset.sum_eq_zero fun idx _ => ?_
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h

end CslibFrontier.Computability.Circuit.Modular
