/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Binary Matrices, Surjective Codes, and Block Random-Restriction Bounds

This module formalizes three reusable combinatorial tools used across complexity theory and
propositional proof complexity:

1. **Universal and dual-universal binary matrices** (`IsUniversal`, `IsDualUniversal`): an `m × m`
   Boolean matrix whose rows (and columns, for dual-universality) attain all `2^k` binary patterns
   on every subset of at most `k` coordinates. Using the probabilistic method (via exact finite
   counting and union bounds), `exists_universal_and_dualUniversal` proves unconditionally that
   such a matrix exists whenever `m ≥ 2 ^ (4 * k)`.
2. **Restriction-resilient surjective codes** (`IsSurjectiveCode`): total functions
   `f : (Fin q → Bool) → α` that remain surjective onto `α` after fixing any `s` input bits.
   `exists_surjectiveCode_six_two` and `exists_surjectiveCode_fin` prove the unconditional
   existence of `2 * r`-surjective codes on `6 * r` input bits mapping onto `Fin r → Bool` (and
   onto `Fin m` for any `0 < m ≤ 2 ^ r`).
3. **Exact natural-number hypergeometric random-restriction miss bounds**
   (`choose_sub_mul_pow_le`, `blockRestrictions`, `card_blockRestrictions_miss_le`): among all
   partial assignments on `Fin N` fixing exactly `s ≤ N` coordinates, the fraction failing to
   satisfy a specified set of `#T` distinct literals satisfies the exact integer inequality
   `bad * (2 * N) ^ #T ≤ total * (2 * N - s) ^ #T`.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.IsUniversal`: `(m, k)`-universal Boolean matrix.
* `CslibFrontier.Foundations.Combinatorics.IsDualUniversal`: `(m, k)`-dual-universal Boolean
  matrix.
* `CslibFrontier.Foundations.Combinatorics.IsSurjectiveCode`: `s`-surjective Boolean function.
* `CslibFrontier.Foundations.Combinatorics.blockRestrictions`: partial Boolean assignments on
  `Fin N` with support of exact size `s`.

## Main results

* `CslibFrontier.Foundations.Combinatorics.exists_universal_and_dualUniversal`: existence of an
  `m × m` matrix that is simultaneously `(m, k)`-universal and `(m, k)`-dual-universal for
  `m ≥ 2 ^ (4 * k)`.
* `CslibFrontier.Foundations.Combinatorics.exists_surjectiveCode_six_two`: existence of a
  `2 * r`-surjective function `(Fin (6 * r) → Bool) → (Fin r → Bool)`.
* `CslibFrontier.Foundations.Combinatorics.exists_surjectiveCode_fin`: existence of a
  `2 * r`-surjective function `(Fin (6 * r) → Bool) → Fin m` for `0 < m ≤ 2 ^ r`.
* `CslibFrontier.Foundations.Combinatorics.choose_sub_mul_pow_le`: exact binomial without- vs.
  with-replacement inequality.
* `CslibFrontier.Foundations.Combinatorics.card_blockRestrictions_miss_le`: exact integer bound
  on the number of fixed-weight partial assignments missing a set of literals.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

open Finset

/-! ### 1. Universal and Dual-Universal Binary Matrices -/

/-- A binary `m × m` matrix `A` is `(m, k)`-universal if every projection onto at most `k` columns
attains every binary pattern. -/
@[expose] def IsUniversal {m : ℕ} (A : Fin m → Fin m → Bool) (k : ℕ) : Prop :=
  ∀ (J : Finset (Fin m)), J.card ≤ k → ∀ (p : Fin m → Bool),
    ∃ i : Fin m, ∀ j ∈ J, A i j = p j

/-- A binary `m × m` matrix `A` is `(m, k)`-dual-universal if its transpose is
`(m, k)`-universal. -/
@[expose] def IsDualUniversal {m : ℕ} (A : Fin m → Fin m → Bool) (k : ℕ) : Prop :=
  IsUniversal (fun i j => A j i) k

/-- From `(m, k)`-universality, any set of at most `k` columns has a row that is `false` on all of
them. -/
theorem IsUniversal.exists_all_false {m k : ℕ} {A : Fin m → Fin m → Bool}
    (hA : IsUniversal A k) (J : Finset (Fin m)) (hJ : J.card ≤ k) :
    ∃ r : Fin m, ∀ j ∈ J, A r j = false :=
  hA J hJ (fun _ => false)

/-- From `(m, k)`-dual-universality, any collection of at most `k` row indices (possibly with
repetitions) has a column where all of those rows are `true`. -/
theorem IsDualUniversal.exists_all_true {ι : Type*} {m k : ℕ}
    {A : Fin m → Fin m → Bool} (hA : IsDualUniversal A k)
    (I : Finset ι) (hI : I.card ≤ k) (row : ι → Fin m) :
    ∃ j : Fin m, ∀ i ∈ I, A (row i) j = true := by
  classical
  have hcard : (I.image row).card ≤ k := Finset.card_image_le.trans hI
  obtain ⟨j, hj⟩ := hA (I.image row) hcard (fun _ => true)
  exact ⟨j, fun i hi => hj (row i) (Finset.mem_image_of_mem row hi)⟩

/-- Monotonicity of universality in `k`. -/
theorem IsUniversal.mono {m k k' : ℕ} {A : Fin m → Fin m → Bool}
    (hA : IsUniversal A k) (hk : k' ≤ k) : IsUniversal A k' :=
  fun J hJ p => hA J (hJ.trans hk) p

/-- Monotonicity of dual-universality in `k`. -/
theorem IsDualUniversal.mono {m k k' : ℕ} {A : Fin m → Fin m → Bool}
    (hA : IsDualUniversal A k) (hk : k' ≤ k) : IsDualUniversal A k' :=
  IsUniversal.mono hA hk

private theorem log_ineq_universal {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ^ (4 * k) ≤ m) :
    Real.log 2 + (k : ℝ) * Real.log (m : ℝ) + (k : ℝ) * Real.log 2 <
      (m : ℝ) / (2 : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm_ge : (2 : ℝ) ^ (4 * k) ≤ (m : ℝ) := by exact_mod_cast hm
  have hu_ge : (8 : ℝ) ^ k ≤ (m : ℝ) / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ h2k_pos]
    have hpow : (8 : ℝ) ^ k * (2 : ℝ) ^ k = (2 : ℝ) ^ (4 * k) := by
      rw [← mul_pow]
      norm_num
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
    linarith [hpow]
  set u : ℝ := (m : ℝ) / (2 : ℝ) ^ k
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
  have hm_eq : (m : ℝ) = u * (2 : ℝ) ^ k := (div_mul_cancel₀ _ h2k_pos.ne').symm
  have hlogm : Real.log (m : ℝ) = Real.log u + (k : ℝ) * Real.log 2 := by
    rw [hm_eq, Real.log_mul hu_pos.ne' h2k_pos.ne', Real.log_pow]
  have hlog_u : Real.log u ≤ Real.log (4 * (k : ℝ)) + u / (4 * (k : ℝ)) - 1 := by
    have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos h4k_pos)
    rw [Real.log_div hu_pos.ne' h4k_pos.ne'] at h1
    linarith
  have hlog2_lt : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmain : ((k : ℝ) ^ 2 + (k : ℝ) + 1) * Real.log 2 +
      (k : ℝ) * Real.log (4 * (k : ℝ)) - (k : ℝ) < (3 / 4 : ℝ) * u := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hu8 : (8 : ℝ) ≤ u := by simpa using hu_ge
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
      push_cast
      rw [mul_one, hlog4]
      linarith
    · have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hlog4k : Real.log (4 * (k : ℝ)) ≤ 4 * (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hpoly_lt_pow : ∀ n : ℕ, 2 ≤ n → 5 * n ^ 2 + n + 1 < 3 * 8 ^ n / 4 := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ n hn ih =>
          have h1 : 4 * (5 * n ^ 2 + n + 1) < 3 * 8 ^ n := by omega
          have h2 : 8 * (3 * 8 ^ n) = 3 * 8 ^ (n + 1) := by ring
          have h3 : 5 * (n + 1) ^ 2 + (n + 1) + 1 ≤ 8 * (5 * n ^ 2 + n + 1) := by nlinarith
          omega
      have hpoly_real : (5 * (k : ℝ) ^ 2 + (k : ℝ) + 1) < (3 / 4 : ℝ) * (8 : ℝ) ^ k := by
        have hnat := hpoly_lt_pow k hk2
        have hnat' : 4 * (5 * k ^ 2 + k + 1) < 3 * 8 ^ k := by omega
        have hreal : (4 * (5 * k ^ 2 + k + 1) : ℝ) < (3 * 8 ^ k : ℝ) := by exact_mod_cast hnat'
        linarith
      have h1 : ((k : ℝ) ^ 2 + (k : ℝ) + 1) * Real.log 2 ≤ (k : ℝ) ^ 2 + (k : ℝ) + 1 := by
        nlinarith
      have h2 : (k : ℝ) * Real.log (4 * (k : ℝ)) ≤ (k : ℝ) * (4 * (k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hlog4k hk_pos.le
      nlinarith
  have hmul : (k : ℝ) * Real.log u ≤ (k : ℝ) * Real.log (4 * (k : ℝ)) + u / 4 - (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog_u hk_pos.le
    have hcancel : (k : ℝ) * (u / (4 * (k : ℝ))) = u / 4 := by
      field_simp
    linarith
  rw [hlogm]
  nlinarith

private theorem card_row_agree {m : ℕ} (J : Finset (Fin m)) (p : J → Bool) :
    (Finset.univ.filter fun r : Fin m → Bool => ∀ j : J, r j.1 = p j).card =
      2 ^ (m - J.card) := by
  classical
  let e : {r : Fin m → Bool // ∀ j : J, r j.1 = p j} ≃ ({j : Fin m // j ∉ J} → Bool) :=
    { toFun := fun r j => r.1 j.1
      invFun := fun g =>
        ⟨fun j => if hj : j ∈ J then p ⟨j, hj⟩ else g ⟨j, hj⟩, fun j => by simp [j.2]⟩
      left_inv := fun ⟨r, hr⟩ => by
        ext j
        by_cases hj : j ∈ J
        · simp [hj, hr ⟨j, hj⟩]
        · simp [hj]
      right_inv := fun g => by
        ext ⟨j, hj⟩
        simp [hj] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private theorem card_bad_universal_for {m : ℕ} (J : Finset (Fin m)) (p : J → Bool) :
    (Finset.univ.filter fun A : Fin m → Fin m → Bool =>
      ∀ i : Fin m, ¬ ∀ j : J, A i j.1 = p j).card = (2 ^ m - 2 ^ (m - J.card)) ^ m := by
  classical
  let badR : Finset (Fin m → Bool) :=
    Finset.univ.filter fun r : Fin m → Bool => ¬ ∀ j : J, r j.1 = p j
  have hbadR : badR.card = 2 ^ m - 2 ^ (m - J.card) := by
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → Bool))) (p := fun r => ∀ j : J, r j.1 = p j)
    rw [card_row_agree J p, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hcompl
    change (Finset.univ.filter fun r : Fin m → Bool => ¬ ∀ j : J, r j.1 = p j).card = _
    omega
  have hEq : (Finset.univ.filter fun A : Fin m → Fin m → Bool =>
      ∀ i : Fin m, ¬ ∀ j : J, A i j.1 = p j) = Fintype.piFinset (fun _ : Fin m => badR) := by
    ext A
    simp [badR, Fintype.mem_piFinset]
  rw [hEq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbadR]

/-- Whenever `m ≥ 1` and either `k = 0` or `2 ^ (4 * k) ≤ m`, there exists a binary `m × m` matrix
`A` that is simultaneously `(m, k)`-universal and `(m, k)`-dual-universal. -/
theorem exists_universal_and_dualUniversal {m k : ℕ} (hm_pos : 0 < m)
    (hmk : k = 0 ∨ 2 ^ (4 * k) ≤ m) :
    ∃ A : Fin m → Fin m → Bool, IsUniversal A k ∧ IsDualUniversal A k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun _ _ => false, ?_, ?_⟩
    · intro J hJ _
      have hJempty : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
      exact ⟨⟨0, hm_pos⟩, by simp [hJempty]⟩
    · intro J hJ _
      have hJempty : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
      exact ⟨⟨0, hm_pos⟩, by simp [hJempty]⟩
  · have hmk' : 2 ^ (4 * k) ≤ m := hmk.resolve_left hk.ne'
    have hkm : k ≤ m := by
      have : k < 2 ^ (4 * k) := lt_of_le_of_lt (by omega : k ≤ 4 * k) (Nat.lt_two_pow_self)
      omega
    let badU (J : Finset (Fin m)) (p : J → Bool) : Finset (Fin m → Fin m → Bool) :=
      Finset.univ.filter fun A => ∀ i : Fin m, ¬ ∀ j : J, A i j.1 = p j
    let badD (J : Finset (Fin m)) (p : J → Bool) : Finset (Fin m → Fin m → Bool) :=
      Finset.univ.filter fun A => ∀ j : Fin m, ¬ ∀ i : J, A i.1 j = p i
    let allBadU : Finset (Fin m → Fin m → Bool) :=
      ((Finset.univ : Finset (Fin m)).powersetCard k).biUnion fun J =>
        (Finset.univ : Finset (J → Bool)).biUnion fun p => badU J p
    let allBadD : Finset (Fin m → Fin m → Bool) :=
      ((Finset.univ : Finset (Fin m)).powersetCard k).biUnion fun J =>
        (Finset.univ : Finset (J → Bool)).biUnion fun p => badD J p
    have hcardU : allBadU.card ≤ m.choose k * 2 ^ k * (2 ^ m - 2 ^ (m - k)) ^ m := by
      calc allBadU.card
          ≤ ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
              ∑ p : J → Bool, (badU J p).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun J _ => Finset.card_biUnion_le)
        _ = ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
              ∑ _p : J → Bool, (2 ^ m - 2 ^ (m - k)) ^ m := by
            refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun p _ => ?_
            rw [card_bad_universal_for, (Finset.mem_powersetCard.mp hJ).2]
        _ = ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
              2 ^ k * (2 ^ m - 2 ^ (m - k)) ^ m := by
            refine Finset.sum_congr rfl fun J hJ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_coe, (Finset.mem_powersetCard.mp hJ).2, smul_eq_mul]
        _ = m.choose k * (2 ^ k * (2 ^ m - 2 ^ (m - k)) ^ m) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
        _ = m.choose k * 2 ^ k * (2 ^ m - 2 ^ (m - k)) ^ m := by ring
    have hcardD : allBadD.card ≤ m.choose k * 2 ^ k * (2 ^ m - 2 ^ (m - k)) ^ m := by
      have hbadD_eq : ∀ J p, (badD J p).card = (badU J p).card := by
        intro J p
        let tr : (Fin m → Fin m → Bool) ≃ (Fin m → Fin m → Bool) :=
          { toFun := fun A i j => A j i
            invFun := fun A i j => A j i
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa [badD, badU] using
          (Finset.card_bij (fun A _ => tr A) (fun A hA => by simpa [badD, badU, tr] using hA)
            (fun A₁ _ A₂ _ h => tr.injective h)
            (fun B hB => ⟨tr B, by simpa [badD, badU, tr] using hB, rfl⟩))
      calc allBadD.card
          ≤ ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
              ∑ p : J → Bool, (badD J p).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun J _ => Finset.card_biUnion_le)
        _ = ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
              ∑ p : J → Bool, (badU J p).card := by
            refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun p _ => hbadD_eq J p
        _ = m.choose k * 2 ^ k * (2 ^ m - 2 ^ (m - k)) ^ m := by
            trans ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
                ∑ _p : J → Bool, (2 ^ m - 2 ^ (m - k)) ^ m
            · refine Finset.sum_congr rfl fun J hJ => Finset.sum_congr rfl fun p _ => ?_
              rw [card_bad_universal_for, (Finset.mem_powersetCard.mp hJ).2]
            · trans ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
                  2 ^ k * (2 ^ m - 2 ^ (m - k)) ^ m
              · refine Finset.sum_congr rfl fun J hJ => ?_
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                  Fintype.card_coe, (Finset.mem_powersetCard.mp hJ).2, smul_eq_mul]
              · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_assoc]
    have hstrict : (allBadU ∪ allBadD).card <
        (Finset.univ : Finset (Fin m → Fin m → Bool)).card := by
      have huniv : (Finset.univ : Finset (Fin m → Fin m → Bool)).card = (2 ^ m) ^ m := by
        simp
      rw [huniv]
      refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
      have hsum : allBadU.card + allBadD.card ≤
          2 * m.choose k * 2 ^ k * (2 ^ m - 2 ^ (m - k)) ^ m := by
        linarith
      refine lt_of_le_of_lt hsum ?_
      suffices hreal : ((2 * m.choose k * 2 ^ k * (2 ^ m - 2 ^ (m - k)) ^ m : ℕ) : ℝ) <
          (((2 ^ m) ^ m : ℕ) : ℝ) by exact_mod_cast hreal
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hsub : ((2 ^ m - 2 ^ (m - k) : ℕ) : ℝ) = (2 : ℝ) ^ m * (1 - 1 / (2 : ℝ) ^ k) := by
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m k))]
        push_cast
        have hsplit : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkm]
        field_simp
        linarith
      have hchoose : (m.choose k : ℝ) ≤ (m : ℝ) ^ k :=
        (Nat.choose_le_pow_div k m).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k))
      have h0 : 0 ≤ 1 - 1 / (2 : ℝ) ^ k := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [sub_nonneg, div_le_one (by positivity)]
        exact this
      have hexp_step : (1 - 1 / (2 : ℝ) ^ k) ^ m ≤ Real.exp (-((m : ℝ) / (2 : ℝ) ^ k)) := by
        calc (1 - 1 / (2 : ℝ) ^ k) ^ m
            ≤ (Real.exp (-(1 / (2 : ℝ) ^ k))) ^ m :=
              pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ k))]) m
          _ = Real.exp (-((m : ℝ) / (2 : ℝ) ^ k)) := by
              rw [← Real.exp_nat_mul]; ring_nf
      have hlog := log_ineq_universal hk hmk'
      have hlt1 : 2 * (m : ℝ) ^ k * (2 : ℝ) ^ k * Real.exp (-((m : ℝ) / (2 : ℝ) ^ k)) < 1 := by
        have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
        have hlhs_pos : 0 < 2 * (m : ℝ) ^ k * (2 : ℝ) ^ k := by positivity
        rw [← Real.exp_log hlhs_pos, ← Real.exp_add]
        have hlog_lhs : Real.log (2 * (m : ℝ) ^ k * (2 : ℝ) ^ k) =
            Real.log 2 + (k : ℝ) * Real.log (m : ℝ) + (k : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        rw [hlog_lhs]
        exact Real.exp_lt_one_iff.mpr (by linarith)
      push_cast
      rw [hsub, mul_pow]
      have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ m := by positivity
      have h0m : 0 ≤ (1 - 1 / (2 : ℝ) ^ k) ^ m := pow_nonneg h0 m
      calc 2 * (m.choose k : ℝ) * (2 : ℝ) ^ k * (((2 : ℝ) ^ m) ^ m * (1 - 1 / (2 : ℝ) ^ k) ^ m)
          = (2 * (m.choose k : ℝ) * (2 : ℝ) ^ k * (1 - 1 / (2 : ℝ) ^ k) ^ m) * ((2 : ℝ) ^ m) ^ m :=
            by ring
        _ ≤ (2 * (m : ℝ) ^ k * (2 : ℝ) ^ k * Real.exp (-((m : ℝ) / (2 : ℝ) ^ k))) *
            ((2 : ℝ) ^ m) ^ m := by
            gcongr
        _ < 1 * ((2 : ℝ) ^ m) ^ m := mul_lt_mul_of_pos_right hlt1 hpow_pos
        _ = ((2 : ℝ) ^ m) ^ m := one_mul _
    obtain ⟨A, -, hAnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
    have hAnotU : A ∉ allBadU := fun h => hAnot (Finset.mem_union_left _ h)
    have hAnotD : A ∉ allBadD := fun h => hAnot (Finset.mem_union_right _ h)
    refine ⟨A, ?_, ?_⟩
    · intro J hJ p
      obtain ⟨J', hJJ', hJ'card⟩ := Finset.exists_superset_card_eq hJ (by simpa using hkm)
      by_contra hnone
      push Not at hnone
      refine hAnotU (Finset.mem_biUnion.mpr ⟨J', Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hJ'card⟩, Finset.mem_biUnion.mpr ⟨fun j => p j.1,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩⟩)
      obtain ⟨j, hj, hne⟩ := hnone i
      exact hne (hi ⟨j, hJJ' hj⟩)
    · intro J hJ p
      obtain ⟨J', hJJ', hJ'card⟩ := Finset.exists_superset_card_eq hJ (by simpa using hkm)
      by_contra hnone
      push Not at hnone
      refine hAnotD (Finset.mem_biUnion.mpr ⟨J', Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hJ'card⟩, Finset.mem_biUnion.mpr ⟨fun i => p i.1,
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩⟩⟩)
      obtain ⟨i, hi, hne⟩ := hnone j
      exact hne (hj ⟨i, hJJ' hi⟩)

/-! ### 2. Restriction-Resilient Surjective Codes -/

/-- A total function `f : (Fin q → Bool) → α` is **`s`-surjective** if for every partial assignment
`ρ : Fin q → Option Bool` fixing at most `s` coordinates, `f` remains surjective onto `α` on inputs
extending `ρ`. -/
@[expose] def IsSurjectiveCode {q : ℕ} {α : Type*} (f : (Fin q → Bool) → α) (s : ℕ) : Prop :=
  ∀ (ρ : Fin q → Option Bool),
    (Finset.univ.filter fun t => (ρ t).isSome).card ≤ s →
    ∀ y : α, ∃ x : Fin q → Bool, (∀ t b, ρ t = some b → x t = b) ∧ f x = y

/-- Monotonicity of `s`-surjectivity in `s`. -/
theorem IsSurjectiveCode.mono {q s s' : ℕ} {α : Type*} {f : (Fin q → Bool) → α}
    (hf : IsSurjectiveCode f s) (hs : s' ≤ s) : IsSurjectiveCode f s' :=
  fun ρ hρ => hf ρ (hρ.trans hs)

/-- Composing an `s`-surjective code with a surjection preserves `s`-surjectivity. -/
theorem IsSurjectiveCode.comp_surjective {q s : ℕ} {α β : Type*} {f : (Fin q → Bool) → α}
    {g : α → β} (hf : IsSurjectiveCode f s) (hg : Function.Surjective g) :
    IsSurjectiveCode (g ∘ f) s := by
  intro ρ hρ z
  obtain ⟨y, rfl⟩ := hg z
  obtain ⟨x, hxt, hfx⟩ := hf ρ hρ y
  exact ⟨x, hxt, congrArg g hfx⟩

/-- Fixing `s₀` coordinates via `ρ₀` reduces an `s`-surjective function to an `(s - s₀)`-surjective
function on extensions of `ρ₀`. -/
theorem IsSurjectiveCode.extend_union {q s s₀ s₁ : ℕ} {α : Type*} {f : (Fin q → Bool) → α}
    (hf : IsSurjectiveCode f s) {ρ₀ : Fin q → Option Bool}
    (hρ₀ : (Finset.univ.filter fun t => (ρ₀ t).isSome).card ≤ s₀)
    {d : Finset (Fin q)} (hd : d.card ≤ s₁) (hsum : s₀ + s₁ ≤ s)
    (σ : Fin q → Bool) (hcompat : ∀ t ∈ d, ∀ b, ρ₀ t = some b → σ t = b) (y : α) :
    ∃ x : Fin q → Bool,
      (∀ t b, ρ₀ t = some b → x t = b) ∧ (∀ t ∈ d, x t = σ t) ∧ f x = y := by
  classical
  let ρ : Fin q → Option Bool := fun t => if t ∈ d then some (σ t) else ρ₀ t
  have hsub : (Finset.univ.filter fun t => (ρ t).isSome) ⊆
      (Finset.univ.filter fun t => (ρ₀ t).isSome) ∪ d := by
    intro t ht
    rw [Finset.mem_filter] at ht
    by_cases htd : t ∈ d
    · exact Finset.mem_union_right _ htd
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ρ, htd] using ht.2⟩)
  have hcard : (Finset.univ.filter fun t => (ρ t).isSome).card ≤ s :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  obtain ⟨x, hx, hfx⟩ := hf ρ hcard y
  refine ⟨x, ?_, ?_, hfx⟩
  · intro t b htb
    by_cases htd : t ∈ d
    · have := hx t (σ t) (by simp [ρ, htd])
      rw [hcompat t htd b htb] at this
      exact this
    · exact hx t b (by simp [ρ, htd, htb])
  · intro t htd
    exact hx t (σ t) (by simp [ρ, htd])

private theorem card_functions_missing_on {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (E : Finset α) (y : β) :
    (Finset.univ.filter fun f : α → β => ∀ x ∈ E, f x ≠ y).card =
      (Fintype.card β - 1) ^ E.card * (Fintype.card β) ^ (Fintype.card α - E.card) := by
  classical
  let A : α → Finset β := fun x => if x ∈ E then Finset.univ.erase y else Finset.univ
  have hEq : (Finset.univ.filter fun f : α → β => ∀ x ∈ E, f x ≠ y) =
      Fintype.piFinset A := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, A]
    constructor
    · intro h x
      split_ifs with hx
      · exact Finset.mem_erase.mpr ⟨h x hx, Finset.mem_univ _⟩
      · exact Finset.mem_univ _
    · intro h x hx
      have := h x
      simp only [hx, ↓reduceIte, Finset.mem_erase] at this
      exact this.1
  rw [hEq, Fintype.card_piFinset]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset α)
    (fun x => x ∈ E) (fun x => (A x).card)
  rw [← hsplit]
  have h1 : (∏ x ∈ Finset.univ.filter (· ∈ E), (A x).card) = (Fintype.card β - 1) ^ E.card := by
    have hfilt : Finset.univ.filter (· ∈ E) = E := by ext x; simp
    rw [hfilt]
    trans ∏ _x ∈ E, (Fintype.card β - 1)
    · refine Finset.prod_congr rfl fun x hx => ?_
      simp [A, hx]
    · simp
  have h2 : (∏ x ∈ Finset.univ.filter (· ∉ E), (A x).card) =
      (Fintype.card β) ^ (Fintype.card α - E.card) := by
    trans ∏ _x ∈ Finset.univ.filter (· ∉ E), Fintype.card β
    · refine Finset.prod_congr rfl fun x hx => ?_
      have hnx : x ∉ E := (Finset.mem_filter.mp hx).2
      simp [A, hnx]
    · rw [Finset.prod_const]
      congr 1
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
        (p := (· ∈ E))
      have hfilt : Finset.univ.filter (· ∈ E) = E := by ext x; simp
      rw [hfilt, Finset.card_univ] at this
      omega
  rw [h1, h2]

private theorem nine_mul_log_two_lt_eight_pow (r : ℕ) (hr : 1 ≤ r) :
    9 * (r : ℝ) * Real.log 2 < (8 : ℝ) ^ r := by
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction r, hr using Nat.le_induction with
  | base =>
    norm_num
    linarith
  | succ r hr ih =>
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast
    rw [pow_succ]
    nlinarith

/-- For every `r : ℕ`, there exists a `2 * r`-surjective function
`(Fin (6 * r) → Bool) → (Fin r → Bool)`. -/
theorem exists_surjectiveCode_six_two (r : ℕ) :
    ∃ f : (Fin (6 * r) → Bool) → (Fin r → Bool), IsSurjectiveCode f (2 * r) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨fun _ i => Fin.elim0 i, fun ρ _ y => ?_⟩
    exact ⟨fun t => (ρ t).getD false, fun t b htb => by simp [htb], funext fun i => Fin.elim0 i⟩
  let q := 6 * r
  let s := 2 * r
  let bad (S : Finset (Fin q)) (a : S → Bool) (y : Fin r → Bool) :
      Finset ((Fin q → Bool) → (Fin r → Bool)) :=
    Finset.univ.filter fun f =>
      ∀ x ∈ Finset.univ.filter (fun x : Fin q → Bool => ∀ t : S, x t.1 = a t), f x ≠ y
  let allBad : Finset ((Fin q → Bool) → (Fin r → Bool)) :=
    ((Finset.univ : Finset (Fin q)).powersetCard s).biUnion fun S =>
      (Finset.univ : Finset (S → Bool)).biUnion fun a =>
        (Finset.univ : Finset (Fin r → Bool)).biUnion fun y => bad S a y
  have hcardBad : allBad.card ≤
      q.choose s * 2 ^ s * 2 ^ r *
        ((2 ^ r - 1) ^ (2 ^ (4 * r)) * (2 ^ r) ^ (2 ^ (6 * r) - 2 ^ (4 * r))) := by
    calc allBad.card
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin q)).powersetCard s,
            ∑ a : S → Bool, ∑ y : Fin r → Bool, (bad S a y).card :=
          Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun S _ =>
            Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
      _ = ∑ S ∈ (Finset.univ : Finset (Fin q)).powersetCard s,
            ∑ _a : S → Bool, ∑ _y : Fin r → Bool,
              ((2 ^ r - 1) ^ (2 ^ (4 * r)) * (2 ^ r) ^ (2 ^ (6 * r) - 2 ^ (4 * r))) := by
          refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun y _ => ?_
          rw [card_functions_missing_on, card_row_agree S a,
            (Finset.mem_powersetCard.mp hS).2]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, q, s]
          have h4r : 6 * r - 2 * r = 4 * r := by omega
          rw [h4r]
      _ = q.choose s * 2 ^ s * 2 ^ r *
            ((2 ^ r - 1) ^ (2 ^ (4 * r)) * (2 ^ r) ^ (2 ^ (6 * r) - 2 ^ (4 * r))) := by
          trans ∑ S ∈ (Finset.univ : Finset (Fin q)).powersetCard s,
              2 ^ s * (2 ^ r *
                ((2 ^ r - 1) ^ (2 ^ (4 * r)) * (2 ^ r) ^ (2 ^ (6 * r) - 2 ^ (4 * r))))
          · refine Finset.sum_congr rfl fun S hS => ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_coe, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2, smul_eq_mul]
          · rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
            ring
  have hstrict : allBad.card <
      (Finset.univ : Finset ((Fin q → Bool) → (Fin r → Bool))).card := by
    have huniv : (Finset.univ : Finset ((Fin q → Bool) → (Fin r → Bool))).card =
        (2 ^ r) ^ (2 ^ (6 * r)) := by
      simp [q]
    rw [huniv]
    refine lt_of_le_of_lt hcardBad ?_
    have hsplit : (2 ^ r) ^ (2 ^ (6 * r)) =
        (2 ^ r) ^ (2 ^ (4 * r)) * (2 ^ r) ^ (2 ^ (6 * r) - 2 ^ (4 * r)) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.pow_le_pow_right (by norm_num) (by omega))]
    rw [hsplit, ← mul_assoc]
    refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.pow_pos (Nat.pow_pos (by norm_num)))
    suffices hreal : ((q.choose s * 2 ^ s * 2 ^ r * (2 ^ r - 1) ^ (2 ^ (4 * r)) : ℕ) : ℝ) <
        (((2 ^ r) ^ (2 ^ (4 * r)) : ℕ) : ℝ) by exact_mod_cast hreal
    have hchoose : (q.choose s : ℝ) ≤ (2 : ℝ) ^ (6 * r) := by
      have : q.choose s ≤ 2 ^ q := by
        calc q.choose s ≤ ∑ i ∈ Finset.range (q + 1), q.choose i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ q := Nat.sum_range_choose q
      exact_mod_cast this
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hsub : ((2 ^ r - 1 : ℕ) : ℝ) = (2 : ℝ) ^ r * (1 - 1 / (2 : ℝ) ^ r) := by
      rw [Nat.cast_sub (Nat.one_le_pow r 2 (by norm_num))]
      push_cast
      field_simp
    have h0 : 0 ≤ 1 - 1 / (2 : ℝ) ^ r := by
      rw [sub_nonneg, div_le_one h2r_pos]
      exact one_le_pow₀ (by norm_num)
    have hexp : (1 - 1 / (2 : ℝ) ^ r) ^ (2 ^ (4 * r)) ≤ Real.exp (-((8 : ℝ) ^ r)) := by
      calc (1 - 1 / (2 : ℝ) ^ r) ^ (2 ^ (4 * r))
          ≤ (Real.exp (-(1 / (2 : ℝ) ^ r))) ^ (2 ^ (4 * r)) :=
            pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (-(1 / (2 : ℝ) ^ r))]) _
        _ = Real.exp (-((2 : ℝ) ^ (4 * r) / (2 : ℝ) ^ r)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
        _ = Real.exp (-((8 : ℝ) ^ r)) := by
            congr 2
            rw [div_eq_iff h2r_pos.ne', ← mul_pow]
            norm_num
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
    have hlt1 : (2 : ℝ) ^ (9 * r) * Real.exp (-((8 : ℝ) ^ r)) < 1 := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (9 * r) := by positivity
      rw [← Real.exp_log hpos, ← Real.exp_add, Real.log_pow]
      push_cast
      exact Real.exp_lt_one_iff.mpr (by linarith [nine_mul_log_two_lt_eight_pow r hr])
    push_cast
    rw [hsub, mul_pow]
    have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ r) ^ (2 ^ (4 * r)) := by positivity
    have h29 : (2 : ℝ) ^ (6 * r) * (2 : ℝ) ^ s * (2 : ℝ) ^ r = (2 : ℝ) ^ (9 * r) := by
      simp only [s, ← pow_add]
      congr 1; omega
    calc (q.choose s : ℝ) * (2 : ℝ) ^ s * (2 : ℝ) ^ r *
            (((2 : ℝ) ^ r) ^ (2 ^ (4 * r)) * (1 - 1 / (2 : ℝ) ^ r) ^ (2 ^ (4 * r)))
        = ((q.choose s : ℝ) * (2 : ℝ) ^ s * (2 : ℝ) ^ r *
            (1 - 1 / (2 : ℝ) ^ r) ^ (2 ^ (4 * r))) * ((2 : ℝ) ^ r) ^ (2 ^ (4 * r)) := by ring
      _ ≤ ((2 : ℝ) ^ (6 * r) * (2 : ℝ) ^ s * (2 : ℝ) ^ r * Real.exp (-((8 : ℝ) ^ r))) *
            ((2 : ℝ) ^ r) ^ (2 ^ (4 * r)) := by gcongr
      _ = ((2 : ℝ) ^ (9 * r) * Real.exp (-((8 : ℝ) ^ r))) * ((2 : ℝ) ^ r) ^ (2 ^ (4 * r)) := by
          rw [h29]
      _ < 1 * ((2 : ℝ) ^ r) ^ (2 ^ (4 * r)) := mul_lt_mul_of_pos_right hlt1 hpow_pos
      _ = ((2 : ℝ) ^ r) ^ (2 ^ (4 * r)) := one_mul _
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
  refine ⟨f, fun ρ hρ y => ?_⟩
  let S₀ : Finset (Fin q) := Finset.univ.filter fun t => (ρ t).isSome
  have hS₀ : S₀.card ≤ s := hρ
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq hS₀ (by simp [q, s]; omega)
  let a : S → Bool := fun t => (ρ t.1).getD false
  have hnotbad : f ∉ bad S a y := fun h =>
    hf (Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
      Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, h⟩⟩⟩)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, Classical.not_not]
    at hnotbad
  obtain ⟨x, hx, hfx⟩ := hnotbad
  refine ⟨x, fun t b htb => ?_, hfx⟩
  have htS : t ∈ S := hS₀S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [htb]⟩)
  simpa [a, htb] using hx ⟨t, htS⟩

/-- Binary decoding of `r` bits to a natural number `< 2 ^ r`. -/
@[expose] def bitsToNat : ∀ {r : ℕ}, (Fin r → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat (fun i => b i.succ)

/-- `bitsToNat` is strictly bounded by `2 ^ r`. -/
theorem bitsToNat_lt : ∀ {r : ℕ} (b : Fin r → Bool), bitsToNat b < 2 ^ r
  | 0, _ => by simp [bitsToNat]
  | r + 1, b => by
    have ih := bitsToNat_lt (fun i : Fin r => b i.succ)
    simp only [bitsToNat, pow_succ]
    split_ifs <;> omega

/-- Binary encoding of a natural number to `r` bits. -/
@[expose] def natToBits (r : ℕ) (n : ℕ) : Fin r → Bool :=
  fun i => (n / 2 ^ i.1) % 2 == 1

/-- `bitsToNat (natToBits r n) = n` for `n < 2 ^ r`. -/
theorem bitsToNat_natToBits : ∀ {r n : ℕ}, n < 2 ^ r → bitsToNat (natToBits r n) = n
  | 0, n, hn => by simp [bitsToNat]; omega
  | r + 1, n, hn => by
    have hdiv : n / 2 < 2 ^ r := by rw [pow_succ'] at hn; omega
    have hstep : (fun i : Fin r => natToBits (r + 1) n i.succ) = natToBits r (n / 2) := by
      ext i
      simp only [natToBits, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul, mul_comm 2]
    rw [bitsToNat, hstep, bitsToNat_natToBits hdiv]
    simp only [natToBits, Fin.val_zero, pow_zero, Nat.div_one]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp only [h0, Nat.zero_ne_one, beq_iff_eq, ↓reduceIte, zero_add]
      omega
    · simp only [h1, beq_self_eq_true, ↓reduceIte]
      omega

/-- Surjective map from `Fin r → Bool` to `Fin m` whenever `0 < m ≤ 2 ^ r`. -/
@[expose] def bitsToFin {r m : ℕ} (hm : 0 < m) (b : Fin r → Bool) : Fin m :=
  ⟨bitsToNat b % m, Nat.mod_lt _ hm⟩

/-- `bitsToFin` is surjective when `m ≤ 2 ^ r`. -/
theorem surjective_bitsToFin {r m : ℕ} (hm : 0 < m) (hrm : m ≤ 2 ^ r) :
    Function.Surjective (bitsToFin (r := r) hm) := by
  intro y
  refine ⟨natToBits r y.1, ?_⟩
  ext
  simp [bitsToFin, bitsToNat_natToBits (lt_of_lt_of_le y.2 hrm), Nat.mod_eq_of_lt y.2]

/-- Existence of a `2 * r`-surjective function `(Fin (6 * r) → Bool) → Fin m` whenever
`0 < m ≤ 2 ^ r`. -/
theorem exists_surjectiveCode_fin {r m : ℕ} (hm : 0 < m) (hrm : m ≤ 2 ^ r) :
    ∃ f : (Fin (6 * r) → Bool) → Fin m, IsSurjectiveCode f (2 * r) := by
  obtain ⟨g, hg⟩ := exists_surjectiveCode_six_two r
  exact ⟨bitsToFin hm ∘ g, hg.comp_surjective (surjective_bitsToFin hm hrm)⟩

/-! ### 3. Exact Natural-Number Hypergeometric Random-Restriction Bounds -/

private theorem choose_succ_mul_sub (k s : ℕ) (hs : s ≤ k) :
    (k + 1).choose s * (k + 1 - s) = (k + 1) * k.choose s := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hs)
  have h2 := Nat.choose_mul_factorial_mul_factorial hs
  have hfac : (k + 1 - s).factorial = (k + 1 - s) * (k - s).factorial := by
    have heq : k + 1 - s = (k - s) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  have hpos : 0 < s.factorial * (k - s).factorial :=
    Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos (k - s))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc (k + 1).choose s * (k + 1 - s) * (s.factorial * (k - s).factorial)
      = (k + 1).choose s * s.factorial * ((k + 1 - s) * (k - s).factorial) := by ring
    _ = (k + 1).choose s * s.factorial * (k + 1 - s).factorial := by rw [← hfac]
    _ = (k + 1).factorial := h1
    _ = (k + 1) * k.factorial := Nat.factorial_succ k
    _ = (k + 1) * (k.choose s * s.factorial * (k - s).factorial) := by rw [← h2]
    _ = (k + 1) * k.choose s * (s.factorial * (k - s).factorial) := by ring

/-- Exact binomial inequality comparing sampling without replacement against sampling with
replacement: `choose (N - g) s * N ^ g ≤ choose N s * (N - s) ^ g`. -/
theorem choose_sub_mul_pow_le (N s : ℕ) (hs : s ≤ N) :
    ∀ g : ℕ, (N - g).choose s * N ^ g ≤ N.choose s * (N - s) ^ g
  | 0 => by simp
  | g + 1 => by
    by_cases hgs : N ≤ g + s
    · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp
      · have hlt : N - (g + 1) < s := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    · have hlt : g + s < N := Nat.lt_of_not_ge hgs
      set m := N - g
      have hm_pos : 0 < m := by omega
      have hsm : s ≤ m - 1 := by omega
      have hm_eq : (m - 1) + 1 = m := by omega
      have hsub_eq : N - (g + 1) = m - 1 := by omega
      have habs : m.choose s * (m - s) = m * (m - 1).choose s := by
        simpa [hm_eq] using choose_succ_mul_sub (m - 1) s hsm
      have hih := choose_sub_mul_pow_le N s hs g
      have hcross : (m - s) * N ≤ (N - s) * m := by
        have hmN : m ≤ N := Nat.sub_le N g
        have hsm' : s ≤ m := by omega
        zify [hs, hsm']
        nlinarith
      rw [hsub_eq]
      apply Nat.le_of_mul_le_mul_left _ hm_pos
      calc m * ((m - 1).choose s * N ^ (g + 1))
          = (m * (m - 1).choose s) * (N ^ g * N) := by rw [pow_succ]; ring
        _ = (m.choose s * (m - s)) * (N ^ g * N) := by rw [habs]
        _ = (m.choose s * N ^ g) * ((m - s) * N) := by ring
        _ ≤ (N.choose s * (N - s) ^ g) * ((N - s) * m) := Nat.mul_le_mul hih hcross
        _ = m * (N.choose s * (N - s) ^ (g + 1)) := by rw [pow_succ]; ring

/-- All partial Boolean assignments on `Fin N` fixing exactly `s` coordinates. -/
@[expose] def blockRestrictions (N s : ℕ) : Finset (Fin N → Option Bool) :=
  Finset.univ.filter fun ρ => (Finset.univ.filter fun t : Fin N => (ρ t).isSome).card = s

private theorem sum_pow_bool_fun {N : ℕ} (T : Finset (Fin N)) (b : Fin N → Bool) (a c : ℕ) :
    (∑ val : Fin N → Bool,
      a ^ (T.filter fun u => val u = b u).card *
        c ^ (T.card - (T.filter fun u => val u = b u).card)) =
    2 ^ (N - T.card) * (a + c) ^ T.card := by
  classical
  have hterm : ∀ val : Fin N → Bool,
      a ^ (T.filter fun u => val u = b u).card *
        c ^ (T.card - (T.filter fun u => val u = b u).card) =
      ∏ u ∈ T, if val u = b u then a else c := by
    intro val
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    have hsum := Finset.card_filter_add_card_filter_not (s := T) (p := fun u => val u = b u)
    omega
  simp_rw [hterm]
  let f : Fin N → Bool → ℕ := fun u bit =>
    if u ∈ T then (if bit = b u then a else c) else 1
  have hprod : ∀ val : Fin N → Bool,
      (∏ u ∈ T, if val u = b u then a else c) = ∏ u : Fin N, f u (val u) := by
    intro val
    rw [← Finset.prod_subset (Finset.subset_univ T)]
    · refine Finset.prod_congr rfl fun u hu => by simp [f, hu]
    · intro u _ hu
      simp [f, hu]
  simp_rw [hprod]
  rw [← Fintype.prod_sum f]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin N))
    (fun u => u ∈ T) (fun u => ∑ bit : Bool, f u bit)
  rw [← hsplit]
  have h1 : (∏ u ∈ Finset.univ.filter (· ∈ T), ∑ bit : Bool, f u bit) = (a + c) ^ T.card := by
    have hfilt : Finset.univ.filter (· ∈ T) = T := by ext u; simp
    rw [hfilt]
    trans ∏ _u ∈ T, (a + c)
    · refine Finset.prod_congr rfl fun u hu => ?_
      cases hb : b u <;> simp [f, hu, hb, add_comm]
    · simp
  have h2 : (∏ u ∈ Finset.univ.filter (· ∉ T), ∑ bit : Bool, f u bit) = 2 ^ (N - T.card) := by
    trans ∏ _u ∈ Finset.univ.filter (· ∉ T), 2
    · refine Finset.prod_congr rfl fun u hu => ?_
      have hnu : u ∉ T := (Finset.mem_filter.mp hu).2
      simp [f, hnu]
    · rw [Finset.prod_const]
      congr 1
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := (· ∈ T))
      have hfilt : Finset.univ.filter (· ∈ T) = T := by ext u; simp
      rw [hfilt, Finset.card_univ, Fintype.card_fin] at hsum
      omega
  rw [h1, h2, mul_comm]

/-- The number of partial Boolean assignments on `Fin N` fixing `s` coordinates is
`N.choose s * 2 ^ s`. -/
theorem card_blockRestrictions (N s : ℕ) :
    (blockRestrictions N s).card = N.choose s * 2 ^ s := by
  classical
  let proj : Finset (Fin N) × (Fin N → Bool) → (Fin N → Option Bool) :=
    fun p t => if t ∈ p.1 then some (p.2 t) else none
  let dom : Finset (Finset (Fin N) × (Fin N → Bool)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard s) ×ˢ Finset.univ
  have hmaps : ∀ p ∈ dom, proj p ∈ blockRestrictions N s := by
    intro ⟨F, val⟩ hp
    rw [Finset.mem_product, Finset.mem_powersetCard] at hp
    simp only [blockRestrictions, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfilt : (Finset.univ.filter fun t : Fin N => (proj (F, val) t).isSome) = F := by
      ext t; simp [proj]
    rw [hfilt, hp.1.2]
  have hfiber : ∀ ρ ∈ blockRestrictions N s,
      (dom.filter fun p => proj p = ρ).card = 2 ^ (N - s) := by
    intro ρ hρ
    simp only [blockRestrictions, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    let F₀ : Finset (Fin N) := Finset.univ.filter fun t => (ρ t).isSome
    have hF₀card : F₀.card = s := hρ
    let e : {p // p ∈ dom.filter fun p => proj p = ρ} ≃ ({t : Fin N // t ∉ F₀} → Bool) :=
      { toFun := fun p t => p.1.2 t.1
        invFun := fun g =>
          ⟨(F₀, fun t => if ht : t ∈ F₀ then (ρ t).get (Finset.mem_filter.mp ht).2 else g ⟨t, ht⟩),
            by
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF₀card⟩,
                    Finset.mem_univ _⟩, ?_⟩
              funext t
              cases hρt : ρ t with
              | none => simp [proj, F₀, hρt]
              | some b => simp [proj, F₀, hρt]⟩
        left_inv := fun ⟨⟨F, val⟩, hp⟩ => by
          rw [Finset.mem_filter] at hp
          have hFeq : F = F₀ := by
            ext t
            have ht := congrFun hp.2 t
            by_cases htf : t ∈ F <;> simp [proj, htf, F₀, ← ht]
          subst hFeq
          apply Subtype.ext
          refine Prod.ext rfl (funext fun t => ?_)
          have ht := congrFun hp.2 t
          cases hρt : ρ t with
          | none => simp [F₀, hρt]
          | some b =>
            have htF : t ∈ F₀ := by simp [F₀, hρt]
            simp only [proj, htF, ↓reduceIte, hρt, Option.some.injEq] at ht
            simp [htF, hρt, ht]
        right_inv := fun g => by
          ext ⟨t, ht⟩
          simp [ht] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hF₀card]
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hdom : dom.card = N.choose s * 2 ^ N := by
    simp [dom, Finset.card_product, Finset.card_powersetCard]
  have hrhs : (∑ ρ ∈ blockRestrictions N s, (dom.filter fun p => proj p = ρ).card) =
      (blockRestrictions N s).card * 2 ^ (N - s) := by
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  rw [hdom, hrhs] at hsum
  by_cases hsN : s ≤ N
  · have h2N : 2 ^ N = 2 ^ s * 2 ^ (N - s) := by rw [← pow_add, Nat.add_sub_of_le hsN]
    rw [h2N, ← mul_assoc] at hsum
    exact (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by norm_num : 0 < 2)) hsum).symm
  · have hch : N.choose s = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsN)
    rw [hch, zero_mul] at hsum
    have hzero : (blockRestrictions N s).card = 0 := by
      rcases Nat.mul_eq_zero.mp hsum.symm with h | h
      · exact h
      · exact absurd h (Nat.pow_pos (by norm_num : 0 < 2)).ne'
    simp [hzero, hch]

/-- Among all partial assignments on `Fin N` fixing `s ≤ N` coordinates, the number failing to
satisfy every literal `(u, b u)` for `u ∈ T` satisfies
`bad * (2 * N) ^ #T ≤ total * (2 * N - s) ^ #T`. -/
theorem card_blockRestrictions_miss_le {N s : ℕ} (hs : s ≤ N)
    (T : Finset (Fin N)) (b : Fin N → Bool) :
    ((blockRestrictions N s).filter fun ρ => ∀ u ∈ T, ρ u ≠ some (b u)).card * (2 * N) ^ T.card ≤
      (blockRestrictions N s).card * (2 * N - s) ^ T.card := by
  classical
  let proj : Finset (Fin N) × (Fin N → Bool) → (Fin N → Option Bool) :=
    fun p t => if t ∈ p.1 then some (p.2 t) else none
  let dom : Finset (Finset (Fin N) × (Fin N → Bool)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard s) ×ˢ Finset.univ
  let badDom : Finset (Finset (Fin N) × (Fin N → Bool)) :=
    dom.filter fun p => ∀ u ∈ T, proj p u ≠ some (b u)
  let badBlock : Finset (Fin N → Option Bool) :=
    (blockRestrictions N s).filter fun ρ => ∀ u ∈ T, ρ u ≠ some (b u)
  have hmaps : ∀ p ∈ badDom, proj p ∈ badBlock := by
    intro ⟨F, val⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hp.2⟩
    have hfilt : (Finset.univ.filter fun t : Fin N => (proj (F, val) t).isSome) = F := by
      ext t; simp [proj]
    rw [hfilt, hp.1.1.2]
  have hfiber : ∀ ρ ∈ badBlock,
      (badDom.filter fun p => proj p = ρ).card = 2 ^ (N - s) := by
    intro ρ hρ
    have hρ' := (Finset.mem_filter.mp hρ).1
    have hρmiss := (Finset.mem_filter.mp hρ).2
    have hEq : badDom.filter (fun p => proj p = ρ) = dom.filter (fun p => proj p = ρ) := by
      ext p
      simp only [badDom, Finset.mem_filter]
      constructor
      · intro ⟨⟨hdom, _⟩, hpeq⟩; exact ⟨hdom, hpeq⟩
      · intro ⟨hdom, hpeq⟩; exact ⟨⟨hdom, hpeq ▸ hρmiss⟩, hpeq⟩
    rw [hEq]
    simp only [blockRestrictions, Finset.mem_filter, Finset.mem_univ, true_and] at hρ'
    let F₀ : Finset (Fin N) := Finset.univ.filter fun t => (ρ t).isSome
    let e : {p // p ∈ dom.filter fun p => proj p = ρ} ≃ ({t : Fin N // t ∉ F₀} → Bool) :=
      { toFun := fun p t => p.1.2 t.1
        invFun := fun g =>
          ⟨(F₀, fun t => if ht : t ∈ F₀ then (ρ t).get (Finset.mem_filter.mp ht).2 else g ⟨t, ht⟩),
            by
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hρ'⟩, Finset.mem_univ _⟩, ?_⟩
              funext t
              cases hρt : ρ t with
              | none => simp [proj, F₀, hρt]
              | some b => simp [proj, F₀, hρt]⟩
        left_inv := fun ⟨⟨F, val⟩, hp⟩ => by
          rw [Finset.mem_filter] at hp
          have hFeq : F = F₀ := by
            ext t
            have ht := congrFun hp.2 t
            by_cases htf : t ∈ F <;> simp [proj, htf, F₀, ← ht]
          subst hFeq
          apply Subtype.ext
          refine Prod.ext rfl (funext fun t => ?_)
          have ht := congrFun hp.2 t
          cases hρt : ρ t with
          | none => simp [F₀, hρt]
          | some b =>
            have htF : t ∈ F₀ := by simp [F₀, hρt]
            simp only [proj, htF, ↓reduceIte, hρt, Option.some.injEq] at ht
            simp [htF, hρt, ht]
        right_inv := fun g => by
          ext ⟨t, ht⟩
          simp [ht] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hρ']
  have hbadDom_eq : badDom.card = badBlock.card * 2 ^ (N - s) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul]
  have hbadDom_sum : badDom.card =
      ∑ val : Fin N → Bool, (N - (T.filter fun u => val u = b u).card).choose s := by
    have hfib2 := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := badDom)
      (t := (Finset.univ : Finset (Fin N → Bool))) (fun _ _ => Finset.mem_univ _)
    rw [hfib2]
    refine Finset.sum_congr rfl fun val _ => ?_
    let G : Finset (Fin N) := T.filter fun u => val u = b u
    have hbij : (badDom.filter fun p => p.2 = val).card =
        ((Finset.univ \ G).powersetCard s).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨F, v⟩ hp
        simp only [badDom, dom, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.mem_univ, and_true] at hp
        obtain ⟨⟨⟨_, hFs⟩, hmiss⟩, rfl⟩ := hp
        refine Finset.mem_powersetCard.mpr ⟨?_, hFs⟩
        intro u huF
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huG => ?_⟩
        obtain ⟨huT, hval⟩ := Finset.mem_filter.mp huG
        have := hmiss u huT
        simp [proj, huF, hval] at this
      · intro ⟨F₁, v₁⟩ h₁ ⟨F₂, v₂⟩ h₂ hEq
        have hv₁ : v₁ = val := (Finset.mem_filter.mp h₁).2
        have hv₂ : v₂ = val := (Finset.mem_filter.mp h₂).2
        exact Prod.ext hEq (hv₁.trans hv₂.symm)
      · intro F hF
        rw [Finset.mem_powersetCard] at hF
        refine ⟨(F, val), ?_, rfl⟩
        simp only [badDom, dom, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.mem_univ, and_true, hF.2]
        refine ⟨Finset.subset_univ _, fun u huT hhit => ?_⟩
        by_cases huF : u ∈ F
        · simp only [proj, huF, ↓reduceIte, Option.some.injEq] at hhit
          have huNotG := (Finset.mem_sdiff.mp (hF.1 huF)).2
          exact huNotG (Finset.mem_filter.mpr ⟨huT, hhit⟩)
        · simp [proj, huF] at hhit
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  have hmain : badDom.card * N ^ T.card ≤ N.choose s * 2 ^ (N - T.card) * (2 * N - s) ^ T.card := by
    rw [hbadDom_sum, Finset.sum_mul]
    have hstep : ∀ val : Fin N → Bool,
        (N - (T.filter fun u => val u = b u).card).choose s * N ^ T.card ≤
        N.choose s * ((N - s) ^ (T.filter fun u => val u = b u).card *
          N ^ (T.card - (T.filter fun u => val u = b u).card)) := by
      intro val
      set g := (T.filter fun u => val u = b u).card
      have hgT : g ≤ T.card := Finset.card_filter_le _ _
      calc (N - g).choose s * N ^ T.card
          = ((N - g).choose s * N ^ g) * N ^ (T.card - g) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hgT]
        _ ≤ (N.choose s * (N - s) ^ g) * N ^ (T.card - g) :=
            Nat.mul_le_mul_right _ (choose_sub_mul_pow_le N s hs g)
        _ = N.choose s * ((N - s) ^ g * N ^ (T.card - g)) := by ring
    calc ∑ val : Fin N → Bool, (N - (T.filter fun u => val u = b u).card).choose s * N ^ T.card
        ≤ ∑ val : Fin N → Bool, N.choose s * ((N - s) ^ (T.filter fun u => val u = b u).card *
            N ^ (T.card - (T.filter fun u => val u = b u).card)) :=
          Finset.sum_le_sum fun val _ => hstep val
      _ = N.choose s * ∑ val : Fin N → Bool, (N - s) ^ (T.filter fun u => val u = b u).card *
            N ^ (T.card - (T.filter fun u => val u = b u).card) := by rw [← Finset.mul_sum]
      _ = N.choose s * (2 ^ (N - T.card) * (N - s + N) ^ T.card) := by
            rw [sum_pow_bool_fun]
      _ = N.choose s * 2 ^ (N - T.card) * (2 * N - s) ^ T.card := by
            have h2Ns : N - s + N = 2 * N - s := by omega
            rw [h2Ns, mul_assoc]
  have hTleN : T.card ≤ N := (Finset.card_le_univ T).trans_eq (Fintype.card_fin N)
  have h2pow : 2 ^ (N - T.card) * 2 ^ T.card = 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hTleN]
  have h2s : 2 ^ s * 2 ^ (N - s) = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le hs]
  have hscaled : badBlock.card * (2 * N) ^ T.card * 2 ^ (N - s) ≤
      (blockRestrictions N s).card * (2 * N - s) ^ T.card * 2 ^ (N - s) := by
    calc badBlock.card * (2 * N) ^ T.card * 2 ^ (N - s)
        = (badBlock.card * 2 ^ (N - s)) * (2 ^ T.card * N ^ T.card) := by rw [mul_pow]; ring
      _ = badDom.card * N ^ T.card * 2 ^ T.card := by rw [← hbadDom_eq]; ring
      _ ≤ (N.choose s * 2 ^ (N - T.card) * (2 * N - s) ^ T.card) * 2 ^ T.card :=
          Nat.mul_le_mul_right _ hmain
      _ = N.choose s * (2 ^ (N - T.card) * 2 ^ T.card) * (2 * N - s) ^ T.card := by ring
      _ = N.choose s * (2 ^ s * 2 ^ (N - s)) * (2 * N - s) ^ T.card := by rw [h2pow, ← h2s]
      _ = (blockRestrictions N s).card * (2 * N - s) ^ T.card * 2 ^ (N - s) := by
          rw [card_blockRestrictions]; ring
  exact Nat.le_of_mul_le_mul_right hscaled (Nat.pow_pos (by norm_num : 0 < 2))

end CslibFrontier.Foundations.Combinatorics
