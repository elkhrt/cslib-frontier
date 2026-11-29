/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanKCliqueAC0.FanInReduction
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-mask and partial-assignment coupling for Bernoulli product measures

This module establishes the finite-probability coupling linking the `p`-biased product measure
`bernoulliAverage p` on `BitString N` (for `0 ≤ p ≤ 1/2`) to a two-stage random restriction:

1. Draw a random coordinate mask `M ⊆ Fin N` where each coordinate is independently included with
   probability `2 * p` (`maskWeight N (2 * p) M`), and set all coordinates outside `M` to `false`.
2. Conditioned on `M` of size `m = #M`, draw a uniform partial assignment
   `ρ ∈ PartialAssignment.withFree (Fin m) (m / Q)` and complete its free coordinates uniformly.

The marginal distribution of `extendZero M M.equivFin (ρ.fill z)` is exactly `bernoulliAverage p`
(`bernoulliAverage_eq_sum_mask`, `sum_withFree_fill_eq_sum_powersetCard`). Moreover, conditioned on
any fixed input `x : BitString N` and any coordinate set `E ⊆ Fin N` of size `e`, the event that
`E ⊆ M`, `#M ≥ m₀`, and all coordinates of `E` remain free in `ρ` occurs with probability at least
`(1 / 2) * (p / (4 * Q)) ^ e` (`mask_restriction_coupling_le`), via a binomial Chebyshev tail bound
(`bernoulliAverage_binomial_tail_ge_half`) and a hypergeometric survival bound
(`choose_sub_div_choose_ge`).

## Main definitions

* `Cslib.Circuits.Boolean.RossmanKClique.maskWeight`: Bernoulli mask probability
  `q ^ #M * (1 - q) ^ (N - #M)`.

## Main results

* `Cslib.Circuits.Boolean.RossmanKClique.bernoulliAverage_binomial_tail_ge_half`: Chebyshev lower
  bound `≥ 1/2` on the upper tail of a binomial count under `bernoulliAverage`.
* `Cslib.Circuits.Boolean.RossmanKClique.bernoulliAverage_eq_sum_mask`: exact decomposition of
  `bernoulliAverage p` into a `2p`-biased mask `M` followed by uniform bits on `M`.
* `Cslib.Circuits.Boolean.RossmanKClique.sum_withFree_fill_eq_sum_powersetCard`: exact equivalence
  between averaging `(outside J y, y)` over uniform `ℓ`-sets `J` and bit strings `y`, and averaging
  `(ρ, ρ.fill z)` over `ρ ∈ withFree (Fin m) ℓ` and `z : BitString m`.
* `Cslib.Circuits.Boolean.RossmanKClique.choose_sub_div_choose_ge`: hypergeometric survival lower
  bound `(1 / (4 * Q)) ^ e ≤ (m - e).choose (m / Q - e) / m.choose (m / Q)`.
* `Cslib.Circuits.Boolean.RossmanKClique.mask_restriction_coupling_le`: combined random-mask and
  random-restriction coupling inequality.
* `Cslib.Circuits.Boolean.RossmanKClique.exists_mul_clog_pow_lt`: elementary polylogarithmic vs.
  linear growth separation `K * (Nat.clog 2 n + 1) ^ D < n` for large `n`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.RossmanKClique

open Cslib.BitString Finset
open scoped BigOperators

section BinomialChebyshev

/-- Exact binomial variance under `bernoulliAverage`: the variance of `#{i | z i = true}` under
`bernoulliAverage r` is `v * r * (1 - r)`. -/
theorem bernoulliAverage_binomial_variance (v : ℕ) (r : ℝ) :
    bernoulliAverage r (fun z : BitString v =>
      ((#{i : Fin v | z i = true} : ℝ) - (v : ℝ) * r) ^ 2) = (v : ℝ) * r * (1 - r) := by
  let X : Fin v → BitString v → ℝ := fun i z => (if z i = true then (1 : ℝ) else 0) - r
  have hdiff : ∀ z : BitString v,
      ((#{i : Fin v | z i = true} : ℝ) - (v : ℝ) * r) = ∑ i : Fin v, X i z := by
    intro z
    simp only [X, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_boole]
  have hsq : ∀ z : BitString v,
      ((#{i : Fin v | z i = true} : ℝ) - (v : ℝ) * r) ^ 2 =
        ∑ i : Fin v, ∑ j : Fin v, X i z * X j z := by
    intro z
    rw [hdiff z, sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
  have hmean_single : ∀ i : Fin v, bernoulliAverage r (fun z => X i z) = 0 := by
    intro i
    let g : Fin v → Bool → ℝ := fun k b =>
      if k = i then (if b = true then (1 : ℝ) else 0) - r else 1
    have hprod : (fun z : BitString v => X i z) = fun z => ∏ k : Fin v, g k (z k) := by
      funext z
      rw [prod_eq_single i]
      · simp only [X, g, ite_true]
      · intro k _ hki
        simp only [g, hki, ite_false]
      · intro hi
        exact absurd (mem_univ i) hi
    rw [hprod, bernoulliAverage_prod]
    rw [prod_eq_single i]
    · simp only [g, ite_true, Bool.false_eq_true, ite_false]
      ring
    · intro k _ hki
      simp only [g, hki, ite_false]
      ring
    · intro hi
      exact absurd (mem_univ i) hi
  have hcross : ∀ i j : Fin v, i ≠ j → bernoulliAverage r (fun z => X i z * X j z) = 0 := by
    intro i j hij
    let g : Fin v → Bool → ℝ := fun k b =>
      if k = i ∨ k = j then (if b = true then (1 : ℝ) else 0) - r else 1
    have hprod : (fun z : BitString v => X i z * X j z) = fun z => ∏ k : Fin v, g k (z k) := by
      funext z
      have hsub : ({i, j} : Finset (Fin v)) ⊆ Finset.univ := subset_univ _
      rw [← prod_subset hsub]
      · rw [prod_pair hij]
        simp only [X, g, true_or, or_true, ite_true]
      · intro k _ hk
        have h1 : ¬ (k = i ∨ k = j) := by
          simp only [mem_insert, mem_singleton] at hk
          exact hk
        simp only [g, h1, ite_false]
    rw [hprod, bernoulliAverage_prod]
    refine prod_eq_zero (mem_univ i) ?_
    simp only [g, true_or, ite_true, Bool.false_eq_true, ite_false]
    ring
  have hdiag : ∀ i : Fin v, bernoulliAverage r (fun z => X i z * X i z) = r * (1 - r) := by
    intro i
    let g : Fin v → Bool → ℝ := fun k b =>
      if k = i then ((if b = true then (1 : ℝ) else 0) - r) *
        ((if b = true then (1 : ℝ) else 0) - r) else 1
    have hprod : (fun z : BitString v => X i z * X i z) = fun z => ∏ k : Fin v, g k (z k) := by
      funext z
      rw [prod_eq_single i]
      · simp only [X, g, ite_true]
      · intro k _ hki
        simp only [g, hki, ite_false]
      · intro hi
        exact absurd (mem_univ i) hi
    rw [hprod, bernoulliAverage_prod]
    rw [prod_eq_single i]
    · simp only [g, ite_true, Bool.false_eq_true, ite_false]
      ring
    · intro k _ hki
      simp only [g, hki, ite_false]
      ring
    · intro hi
      exact absurd (mem_univ i) hi
  calc bernoulliAverage r (fun z : BitString v =>
          ((#{i : Fin v | z i = true} : ℝ) - (v : ℝ) * r) ^ 2)
      = bernoulliAverage r (fun z : BitString v =>
          ∑ i : Fin v, ∑ j : Fin v, X i z * X j z) := by
        congr 1; funext z; exact hsq z
    _ = ∑ i : Fin v, bernoulliAverage r (fun z => ∑ j : Fin v, X i z * X j z) :=
        bernoulliAverage_sum _ _ _
    _ = ∑ i : Fin v, ∑ j : Fin v, bernoulliAverage r (fun z => X i z * X j z) :=
        sum_congr rfl fun i _ => bernoulliAverage_sum _ _ _
    _ = ∑ i : Fin v, (r * (1 - r)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single i]
        · exact hdiag i
        · intro j _ hji
          exact hcross i j hji.symm
        · intro hi
          exact absurd (mem_univ i) hi
    _ = (v : ℝ) * r * (1 - r) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Chebyshev lower bound on the upper tail of a binomial count under `bernoulliAverage`:
if `3 * m₀ ≤ v * r` and `12 ≤ v * r`, then `Pr[#{i | z i = true} ≥ m₀] ≥ 1 / 2`. -/
theorem bernoulliAverage_binomial_tail_ge_half {v m₀ : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hm₀ : 3 * (m₀ : ℝ) ≤ (v : ℝ) * r) (hμ : 12 ≤ (v : ℝ) * r) :
    (1 : ℝ) / 2 ≤
      bernoulliAverage r (fun z : BitString v =>
        if m₀ ≤ #{i : Fin v | z i = true} then (1 : ℝ) else 0) := by
  set μ : ℝ := (v : ℝ) * r
  have hμ_pos : 0 < μ := by linarith
  have hpt : ∀ z : BitString v,
      ((4 : ℝ) / 9 * μ ^ 2) * (if #{i : Fin v | z i = true} < m₀ then (1 : ℝ) else 0) ≤
        ((#{i : Fin v | z i = true} : ℝ) - μ) ^ 2 := by
    intro z
    split_ifs with hlt
    · have hltR : (#{i : Fin v | z i = true} : ℝ) < m₀ := by exact_mod_cast hlt
      have hgap : (2 : ℝ) / 3 * μ ≤ μ - (#{i : Fin v | z i = true} : ℝ) := by linarith
      nlinarith
    · rw [mul_zero]
      exact sq_nonneg _
  have hmarkov : ((4 : ℝ) / 9 * μ ^ 2) *
      bernoulliAverage r (fun z : BitString v =>
        if #{i : Fin v | z i = true} < m₀ then (1 : ℝ) else 0) ≤ μ := by
    calc ((4 : ℝ) / 9 * μ ^ 2) *
            bernoulliAverage r (fun z : BitString v =>
              if #{i : Fin v | z i = true} < m₀ then (1 : ℝ) else 0)
        = bernoulliAverage r (fun z : BitString v =>
            ((4 : ℝ) / 9 * μ ^ 2) *
              (if #{i : Fin v | z i = true} < m₀ then (1 : ℝ) else 0)) := by
          rw [bernoulliAverage_const_mul]
      _ ≤ bernoulliAverage r (fun z : BitString v =>
            ((#{i : Fin v | z i = true} : ℝ) - μ) ^ 2) :=
          bernoulliAverage_mono hr0 hr1 hpt
      _ = μ * (1 - r) := bernoulliAverage_binomial_variance v r
      _ ≤ μ := by nlinarith
  have hlow_le : bernoulliAverage r (fun z : BitString v =>
      if #{i : Fin v | z i = true} < m₀ then (1 : ℝ) else 0) ≤ 1 / 2 := by
    have hcoeff : 0 < (4 : ℝ) / 9 * μ ^ 2 := by positivity
    nlinarith
  have hcomp : bernoulliAverage r (fun z : BitString v =>
        if m₀ ≤ #{i : Fin v | z i = true} then (1 : ℝ) else 0) +
      bernoulliAverage r (fun z : BitString v =>
        if #{i : Fin v | z i = true} < m₀ then (1 : ℝ) else 0) = 1 := by
    rw [← bernoulliAverage_add]
    have h1 : (fun z : BitString v =>
          (if m₀ ≤ #{i : Fin v | z i = true} then (1 : ℝ) else 0) +
            (if #{i : Fin v | z i = true} < m₀ then (1 : ℝ) else 0)) = fun _ => (1 : ℝ) := by
      funext z
      by_cases h : m₀ ≤ #{i : Fin v | z i = true}
      · have hnot : ¬ (#{i : Fin v | z i = true} < m₀) := by omega
        simp [h, hnot]
      · have hlt : #{i : Fin v | z i = true} < m₀ := by omega
        simp [h, hlt]
    rw [h1, bernoulliAverage_const]
  linarith

end BinomialChebyshev

section MaskCoupling

variable {N : ℕ}

/-- Probability mass of a coordinate mask `M ⊆ Fin N` under independent inclusion with probability
`q`. -/
def maskWeight (N : ℕ) (q : ℝ) (M : Finset (Fin N)) : ℝ :=
  q ^ M.card * (1 - q) ^ (N - M.card)

/-- `maskWeight` is nonnegative when `0 ≤ q ≤ 1`. -/
theorem maskWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (M : Finset (Fin N)) :
    0 ≤ maskWeight N q M := by
  unfold maskWeight
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

/-- The support of a bit string `x : BitString N`. -/
def bitSupport (x : BitString N) : Finset (Fin N) :=
  Finset.univ.filter fun i => x i = true

/-- Membership in `bitSupport x`. -/
@[simp] theorem mem_bitSupport {x : BitString N} {i : Fin N} :
    i ∈ bitSupport x ↔ x i = true := by
  simp [bitSupport]

/-- `bernoulliWeight p x` expressed via `bitSupport x`. -/
theorem bernoulliWeight_eq_pow_bitSupport (p : ℝ) (x : BitString N) :
    bernoulliWeight p x =
      p ^ (bitSupport x).card * (1 - p) ^ (N - (bitSupport x).card) := by
  unfold bernoulliWeight
  have hpart : (Finset.univ : Finset (Fin N)) = bitSupport x ∪ (Finset.univ \ bitSupport x) := by
    ext i
    simp only [mem_univ, mem_union, mem_sdiff, true_and, true_iff]
    exact em _
  have hdisj : Disjoint (bitSupport x) (Finset.univ \ bitSupport x) := disjoint_sdiff
  conv_lhs => rw [hpart, prod_union hdisj]
  have h1 : ∏ i ∈ bitSupport x, (if x i = true then p else 1 - p) = p ^ (bitSupport x).card := by
    have hcongr : ∏ i ∈ bitSupport x, (if x i = true then p else 1 - p) =
        ∏ _i ∈ bitSupport x, p :=
      prod_congr rfl fun i hi => by simp only [mem_bitSupport.1 hi, ite_true]
    rw [hcongr, prod_const]
  have h2 : ∏ i ∈ Finset.univ \ bitSupport x, (if x i = true then p else 1 - p) =
      (1 - p) ^ (N - (bitSupport x).card) := by
    have hcard : (Finset.univ \ bitSupport x).card = N - (bitSupport x).card := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    have hcongr : ∏ i ∈ Finset.univ \ bitSupport x, (if x i = true then p else 1 - p) =
        ∏ _i ∈ Finset.univ \ bitSupport x, (1 - p) :=
      prod_congr rfl fun i hi => by
        cases hx : x i
        · rfl
        · exact absurd (mem_bitSupport.2 hx) (mem_sdiff.1 hi).2
    rw [hcongr, prod_const, hcard]
  rw [h1, h2]

/-- Binomial identity: summing `a ^ #R * b ^ (#U - #R)` over all `R ⊆ U` equals `(a + b) ^ #U`. -/
theorem sum_powerset_pow_mul_pow {α : Type*} (U : Finset α) (a b : ℝ) :
    ∑ R ∈ U.powerset, a ^ R.card * b ^ (U.card - R.card) = (a + b) ^ U.card := by
  classical
  rw [add_pow]
  have hpart : U.powerset = (range (U.card + 1)).biUnion fun k => U.powersetCard k := by
    ext R
    simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨fun hR => ⟨R.card, Nat.lt_succ_of_le (card_le_card hR), hR, rfl⟩,
      fun ⟨_, _, hR, _⟩ => hR⟩
  rw [hpart, sum_biUnion]
  · refine sum_congr rfl fun k _ => ?_
    rw [sum_congr rfl fun R hR => by rw [(mem_powersetCard.1 hR).2], sum_const,
      card_powersetCard, nsmul_eq_mul]
    ring
  · intro k₁ _ k₂ _ hne
    exact disjoint_left.2 fun R h1 h2 =>
      hne ((mem_powersetCard.1 h1).2.symm.trans (mem_powersetCard.1 h2).2)

/-- Restrict a bit string `x : BitString N` to a coordinate mask `M`. -/
def restrictBitString (M : Finset (Fin N)) (eM : M ≃ Fin M.card) (x : BitString N) :
    BitString M.card :=
  fun t => x (eM.symm t).1

/-- `extendZero M eM y = x` iff `bitSupport x ⊆ M` and `y = restrictBitString M eM x`. -/
theorem extendZero_eq_iff {M : Finset (Fin N)} {eM : M ≃ Fin M.card}
    {y : BitString M.card} {x : BitString N} :
    extendZero M eM y = x ↔ bitSupport x ⊆ M ∧ y = restrictBitString M eM x := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, funext fun t => ?_⟩
    · by_contra hiM
      have h1 := congrFun h i
      rw [extendZero_of_notMem hiM, mem_bitSupport.1 hi] at h1
      cases h1
    · have h1 := congrFun h (eM.symm t).1
      rw [extendZero_of_mem (eM.symm t).2, Equiv.apply_symm_apply] at h1
      exact h1
  · rintro ⟨hsub, rfl⟩
    funext i
    by_cases hi : i ∈ M
    · simp only [extendZero_of_mem hi, restrictBitString, Equiv.symm_apply_apply]
    · rw [extendZero_of_notMem hi]
      cases hx : x i
      · rfl
      · exact absurd (hsub (mem_bitSupport.2 hx)) hi

/-- Exact decomposition of `bernoulliAverage p` into a `2p`-biased random mask `M` followed by
uniform bits on `M` (extended by `false` outside `M`). -/
theorem bernoulliAverage_eq_sum_mask {p : ℝ} (f : BitString N → ℝ) :
    bernoulliAverage p f =
      ∑ M : Finset (Fin N),
        maskWeight N (2 * p) M *
          (((2 : ℝ) ^ M.card)⁻¹ *
            ∑ y : BitString M.card, f (extendZero M M.equivFin y)) := by
  -- Rewrite the inner sum over `y` as a sum over `x : BitString N` with `bitSupport x ⊆ M`.
  have hinner : ∀ M : Finset (Fin N),
      ∑ y : BitString M.card, f (extendZero M M.equivFin y) =
        ∑ x : BitString N, if bitSupport x ⊆ M then f x else 0 := by
    intro M
    rw [← sum_filter]
    refine sum_bij (fun y _ => extendZero M M.equivFin y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y _
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      exact (extendZero_eq_iff.1 rfl).1
    · intro y₁ _ y₂ _ heq
      have h1 := (extendZero_eq_iff.1 heq).2
      have h2 : y₂ = restrictBitString M M.equivFin (extendZero M M.equivFin y₂) := by
        funext t
        simp [restrictBitString]
      exact h1.trans h2.symm
    · intro x hx
      refine ⟨restrictBitString M M.equivFin x, mem_univ _, ?_⟩
      exact extendZero_eq_iff.2 ⟨(mem_filter.1 hx).2, rfl⟩
  simp_rw [hinner]
  have hsimp : ∀ M : Finset (Fin N),
      maskWeight N (2 * p) M * (((2 : ℝ) ^ M.card)⁻¹ *
        ∑ x : BitString N, if bitSupport x ⊆ M then f x else 0) =
      ∑ x : BitString N,
        if bitSupport x ⊆ M then p ^ M.card * (1 - 2 * p) ^ (N - M.card) * f x else 0 := by
    intro M
    have hcoeff : maskWeight N (2 * p) M * ((2 : ℝ) ^ M.card)⁻¹ =
        p ^ M.card * (1 - 2 * p) ^ (N - M.card) := by
      unfold maskWeight
      rw [mul_pow]
      have h2 : (2 : ℝ) ^ M.card ≠ 0 := by positivity
      field_simp [h2]
    rw [← mul_assoc, hcoeff, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  simp_rw [hsimp]
  rw [sum_comm]
  unfold bernoulliAverage
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, ← sum_mul, bernoulliWeight_eq_pow_bitSupport]
  congr 1
  set S := bitSupport x
  have hbij : ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) => S ⊆ M),
        p ^ M.card * (1 - 2 * p) ^ (N - M.card) =
      p ^ S.card * ∑ R ∈ (Finset.univ \ S).powerset,
        p ^ R.card * (1 - 2 * p) ^ ((Finset.univ \ S).card - R.card) := by
    rw [mul_sum]
    refine sum_bij (fun M _ => M \ S) ?_ ?_ ?_ ?_
    · intro M _
      exact mem_powerset.2 (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
    · intro M₁ hM₁ M₂ hM₂ heq
      have h1 : S ⊆ M₁ := (mem_filter.1 hM₁).2
      have h2 : S ⊆ M₂ := (mem_filter.1 hM₂).2
      rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2, heq]
    · intro R hR
      have hRsub : R ⊆ Finset.univ \ S := mem_powerset.1 hR
      refine ⟨S ∪ R, mem_filter.2 ⟨mem_univ _, subset_union_left⟩, ?_⟩
      ext i
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨h, hiS⟩ => h.resolve_left hiS,
        fun hiR => ⟨Or.inr hiR, (mem_sdiff.1 (hRsub hiR)).2⟩⟩
    · intro M hM
      have hSM : S ⊆ M := (mem_filter.1 hM).2
      have hcardM : M.card = S.card + (M \ S).card := by
        have := card_sdiff_add_card_eq_card hSM
        omega
      have hcardU : (Finset.univ \ S).card = N - S.card := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      rw [hcardM, pow_add, hcardU]
      have hsub : N - (S.card + (M \ S).card) = N - S.card - (M \ S).card := by omega
      rw [hsub]
      ring
  rw [hbij, sum_powerset_pow_mul_pow, card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  have hadd : p + (1 - 2 * p) = 1 - p := by ring
  rw [hadd]

/-- Lower bound on the probability that a random mask `M` conditioned on `x` contains a fixed set
`E` and has size at least `m₀`: under the threshold conditions on `m₀` and `(N - #E) * p`, this
conditional probability is at least `(1 / 2) * p ^ #E`. -/
theorem bernoulliAverage_le_sum_mask_subset_card {p : ℝ} (hp0 : 0 ≤ p) (hp2 : 2 * p ≤ 1)
    (E : Finset (Fin N)) {m₀ : ℕ}
    (hm₀ : 4 * (m₀ : ℝ) ≤ ((N - E.card : ℕ) : ℝ) * p)
    (hNp : 16 ≤ ((N - E.card : ℕ) : ℝ) * p)
    {f : BitString N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (1 : ℝ) / 2 * p ^ E.card * bernoulliAverage p f ≤
      ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) => E ⊆ M ∧ m₀ ≤ M.card),
        maskWeight N (2 * p) M *
          (((2 : ℝ) ^ M.card)⁻¹ *
            ∑ y : BitString M.card, f (extendZero M M.equivFin y)) := by
  have hp1 : p < 1 := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  -- Rewrite the RHS by swapping `M` and `x`.
  have hinner : ∀ M : Finset (Fin N),
      ∑ y : BitString M.card, f (extendZero M M.equivFin y) =
        ∑ x : BitString N, if bitSupport x ⊆ M then f x else 0 := by
    intro M
    rw [← sum_filter]
    refine sum_bij (fun y _ => extendZero M M.equivFin y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y _
      exact mem_filter.2 ⟨mem_univ _, (extendZero_eq_iff.1 rfl).1⟩
    · intro y₁ _ y₂ _ heq
      have h1 := (extendZero_eq_iff.1 heq).2
      have h2 : y₂ = restrictBitString M M.equivFin (extendZero M M.equivFin y₂) := by
        funext t
        simp [restrictBitString]
      exact h1.trans h2.symm
    · intro x hx
      exact ⟨restrictBitString M M.equivFin x, mem_univ _,
        extendZero_eq_iff.2 ⟨(mem_filter.1 hx).2, rfl⟩⟩
  have hrhs_eq :
      ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) => E ⊆ M ∧ m₀ ≤ M.card),
        maskWeight N (2 * p) M *
          (((2 : ℝ) ^ M.card)⁻¹ *
            ∑ y : BitString M.card, f (extendZero M M.equivFin y)) =
      ∑ x : BitString N,
        (∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) =>
            bitSupport x ⊆ M ∧ E ⊆ M ∧ m₀ ≤ M.card),
          p ^ M.card * (1 - 2 * p) ^ (N - M.card)) * f x := by
    have hstep : ∀ M : Finset (Fin N),
        maskWeight N (2 * p) M *
          (((2 : ℝ) ^ M.card)⁻¹ *
            ∑ y : BitString M.card, f (extendZero M M.equivFin y)) =
        ∑ x : BitString N,
          if bitSupport x ⊆ M then p ^ M.card * (1 - 2 * p) ^ (N - M.card) * f x else 0 := by
      intro M
      rw [hinner M]
      have hcoeff : maskWeight N (2 * p) M * ((2 : ℝ) ^ M.card)⁻¹ =
          p ^ M.card * (1 - 2 * p) ^ (N - M.card) := by
        unfold maskWeight
        rw [mul_pow]
        have h2 : (2 : ℝ) ^ M.card ≠ 0 := by positivity
        field_simp [h2]
      rw [← mul_assoc, hcoeff, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl fun M _ => hstep M, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul, sum_filter, sum_filter]
    refine sum_congr rfl fun M _ => ?_
    by_cases h1 : bitSupport x ⊆ M <;> by_cases h2 : E ⊆ M ∧ m₀ ≤ M.card <;>
      simp [h1, h2]
  rw [hrhs_eq, bernoulliAverage, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hf x)
  rw [bernoulliWeight_eq_pow_bitSupport]
  -- Now prove the pointwise conditional survival bound for fixed `x`.
  set S := bitSupport x
  set U := S ∪ E
  set V := Finset.univ \ U
  set r : ℝ := p / (1 - p)
  have hr0 : 0 ≤ r := div_nonneg hp0 h1p_pos.le
  have hr1 : r ≤ 1 := (div_le_one h1p_pos).2 (by linarith)
  have h1r : 1 - r = (1 - 2 * p) / (1 - p) := by
    simp only [r]
    field_simp [h1p_pos.ne']
    ring
  -- Factor every `M ⊇ U` as `M = U ∪ R` with `R ⊆ V`.
  have hfactor :
      ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) => S ⊆ M ∧ E ⊆ M ∧ m₀ ≤ M.card),
        p ^ M.card * (1 - 2 * p) ^ (N - M.card) =
      p ^ S.card * (1 - p) ^ (N - S.card) * r ^ (E \ S).card *
        ∑ R ∈ V.powerset.filter (fun R => m₀ ≤ U.card + R.card),
          r ^ R.card * (1 - r) ^ (V.card - R.card) := by
    rw [mul_sum]
    refine sum_bij (fun M _ => M \ U) ?_ ?_ ?_ ?_
    · intro M hM
      obtain ⟨_, hSM, hEM, hmM⟩ := mem_filter.1 hM
      have hUM : U ⊆ M := union_subset hSM hEM
      refine mem_filter.2 ⟨mem_powerset.2 (sdiff_subset_sdiff (subset_univ _) Subset.rfl), ?_⟩
      have := card_sdiff_add_card_eq_card hUM
      omega
    · intro M₁ hM₁ M₂ hM₂ heq
      have h1 : U ⊆ M₁ := union_subset (mem_filter.1 hM₁).2.1 (mem_filter.1 hM₁).2.2.1
      have h2 : U ⊆ M₂ := union_subset (mem_filter.1 hM₂).2.1 (mem_filter.1 hM₂).2.2.1
      rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2, heq]
    · intro R hR
      obtain ⟨hRV, hmR⟩ := mem_filter.1 hR
      have hRsub : R ⊆ V := mem_powerset.1 hRV
      have hdisj : Disjoint U R := disjoint_of_subset_right hRsub disjoint_sdiff
      refine ⟨U ∪ R, mem_filter.2 ⟨mem_univ _,
        subset_union_left.trans subset_union_left,
        subset_union_right.trans subset_union_left, ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hdisj]
        exact hmR
      · ext i
        simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hiU⟩ => h.resolve_left hiU,
          fun hiR => ⟨Or.inr hiR, (mem_sdiff.1 (hRsub hiR)).2⟩⟩
    · intro M hM
      obtain ⟨_, hSM, hEM, _⟩ := mem_filter.1 hM
      have hUM : U ⊆ M := union_subset hSM hEM
      have hUcard : U.card = S.card + (E \ S).card := by
        have hdisj : Disjoint S (E \ S) := disjoint_sdiff
        have hun : U = S ∪ (E \ S) := by
          ext i; simp only [U, mem_union, mem_sdiff]; tauto
        rw [hun, card_union_of_disjoint hdisj]
      have hMcard : M.card = S.card + (E \ S).card + (M \ U).card := by
        have := card_sdiff_add_card_eq_card hUM
        omega
      have hVcard : V.card = N - U.card := by
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
      have hNsub : N - M.card = V.card - (M \ U).card := by omega
      have hSsub : N - S.card = (E \ S).card + (M \ U).card + (V.card - (M \ U).card) := by
        have h1 : U.card ≤ N := (card_le_univ U).trans_eq (Fintype.card_fin N)
        have h2 : (M \ U).card ≤ V.card :=
          card_le_card (sdiff_subset_sdiff (subset_univ _) Subset.rfl)
        omega
      rw [hNsub, hMcard, hSsub, h1r, pow_add, pow_add, pow_add, pow_add]
      simp only [r, div_pow]
      field_simp [h1p_pos.ne']
  rw [hfactor]
  -- Lower-bound `r ^ #(E \ S) ≥ p ^ #E` and the `R`-sum by `1 / 2`.
  have hr_ge : p ^ E.card ≤ r ^ (E \ S).card := by
    have hpr : p ≤ r := by
      rw [le_div_iff₀ h1p_pos]
      nlinarith
    have hle : (E \ S).card ≤ E.card := card_le_card sdiff_subset
    have hp_le1 : p ≤ 1 := by linarith
    calc p ^ E.card ≤ p ^ (E \ S).card := pow_le_pow_of_le_one hp0 hp_le1 hle
      _ ≤ r ^ (E \ S).card := pow_le_pow_left₀ hp0 hpr _
  have htail : (1 : ℝ) / 2 ≤
      ∑ R ∈ V.powerset.filter (fun R => m₀ ≤ U.card + R.card),
        r ^ R.card * (1 - r) ^ (V.card - R.card) := by
    by_cases hUbig : m₀ ≤ U.card
    · have hfilt : V.powerset.filter (fun R => m₀ ≤ U.card + R.card) = V.powerset :=
        filter_true_of_mem fun R _ => by omega
      rw [hfilt, sum_powerset_pow_mul_pow]
      have : r + (1 - r) = 1 := by ring
      rw [this, one_pow]
      norm_num
    · push Not at hUbig
      -- Since `U.card < m₀`, `V.card ≥ (N - E.card) - m₀`; apply Chebyshev on `BitString #V`.
      have hR_mono :
          ∑ R ∈ V.powerset.filter (fun R => m₀ ≤ R.card),
            r ^ R.card * (1 - r) ^ (V.card - R.card) ≤
          ∑ R ∈ V.powerset.filter (fun R => m₀ ≤ U.card + R.card),
            r ^ R.card * (1 - r) ^ (V.card - R.card) := by
        refine sum_le_sum_of_subset_of_nonneg (fun R hR => ?_) (fun R _ _ => by
          have : 0 ≤ 1 - r := by linarith
          positivity)
        obtain ⟨hRV, hmR⟩ := mem_filter.1 hR
        exact mem_filter.2 ⟨hRV, by omega⟩
      -- Identify the `V.powerset` sum with `bernoulliAverage r` on `BitString V.card`.
      have hbernoulli :
          ∑ R ∈ V.powerset.filter (fun R => m₀ ≤ R.card),
            r ^ R.card * (1 - r) ^ (V.card - R.card) =
          bernoulliAverage r (fun z : BitString V.card =>
            if m₀ ≤ #{i : Fin V.card | z i = true} then (1 : ℝ) else 0) := by
        unfold bernoulliAverage
        simp_rw [mul_ite, mul_one, mul_zero]
        rw [sum_ite, sum_const_zero, add_zero]
        refine sum_bij (fun R _ => fun t : Fin V.card => decide ((V.equivFin.symm t).1 ∈ R))
          ?_ ?_ ?_ ?_
        · intro R hR
          obtain ⟨hRV, hmR⟩ := mem_filter.1 hR
          have hRsub : R ⊆ V := mem_powerset.1 hRV
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          have hcard : #{t : Fin V.card | decide ((V.equivFin.symm t).1 ∈ R) = true} = R.card := by
            refine card_bij (fun t _ => (V.equivFin.symm t).1) ?_ ?_ ?_
            · intro t ht
              simpa only [mem_filter, mem_univ, true_and, decide_eq_true_eq] using ht
            · intro t₁ _ t₂ _ heq
              exact V.equivFin.symm.injective (Subtype.ext heq)
            · intro i hi
              refine ⟨V.equivFin ⟨i, hRsub hi⟩, ?_, by simp⟩
              simp [mem_filter, hi]
          rwa [hcard]
        · intro R₁ hR₁ R₂ hR₂ heq
          have h1 : R₁ ⊆ V := mem_powerset.1 (mem_filter.1 hR₁).1
          have h2 : R₂ ⊆ V := mem_powerset.1 (mem_filter.1 hR₂).1
          ext i
          constructor
          · intro hi
            have ht := congrFun heq (V.equivFin ⟨i, h1 hi⟩)
            simp only [Equiv.symm_apply_apply] at ht
            exact decide_eq_true_iff.1 (ht.symm.trans (decide_eq_true hi))
          · intro hi
            have ht := congrFun heq (V.equivFin ⟨i, h2 hi⟩)
            simp only [Equiv.symm_apply_apply] at ht
            exact decide_eq_true_iff.1 (ht.trans (decide_eq_true hi))
        · intro z hz
          let R : Finset (Fin N) :=
            (Finset.univ.filter fun t : Fin V.card => z t = true).image fun t =>
              (V.equivFin.symm t).1
          have hRsub : R ⊆ V := by
            intro i hi
            obtain ⟨t, _, rfl⟩ := mem_image.1 hi
            exact (V.equivFin.symm t).2
          have hRcard : R.card = #{t : Fin V.card | z t = true} := by
            rw [card_image_of_injective]
            intro t₁ t₂ heq
            exact V.equivFin.symm.injective (Subtype.ext heq)
          refine ⟨R, mem_filter.2 ⟨mem_powerset.2 hRsub, hRcard.symm ▸ (mem_filter.1 hz).2⟩, ?_⟩
          funext t
          apply Bool.eq_iff_iff.2
          simp only [R, decide_eq_true_eq, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨t', ht', heq⟩
            have : t' = t := V.equivFin.symm.injective (Subtype.ext heq)
            rwa [← this]
          · intro ht
            exact ⟨t, ht, rfl⟩
        · intro R hR
          have hRsub : R ⊆ V := mem_powerset.1 (mem_filter.1 hR).1
          rw [bernoulliWeight_eq_pow_bitSupport]
          have hcard : (bitSupport fun t : Fin V.card =>
              decide ((V.equivFin.symm t).1 ∈ R)).card = R.card := by
            refine card_bij (fun t _ => (V.equivFin.symm t).1) ?_ ?_ ?_
            · intro t ht
              simpa only [bitSupport, mem_filter, mem_univ, true_and, decide_eq_true_eq] using ht
            · intro t₁ _ t₂ _ heq
              exact V.equivFin.symm.injective (Subtype.ext heq)
            · intro i hi
              refine ⟨V.equivFin ⟨i, hRsub hi⟩, ?_, by simp⟩
              simp [bitSupport, hi]
          rw [hcard]
      -- Verify Chebyshev hypotheses for `V.card` and `r`.
      have hV_ge : (N - E.card : ℕ) - m₀ ≤ V.card := by
        have hVcard : V.card = N - U.card := by
          rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
        omega
      have hEN : E.card ≤ N := (card_le_univ E).trans_eq (Fintype.card_fin N)
      have hm₀_le_NE : m₀ ≤ N - E.card := by
        have hp_le1 : p ≤ 1 := by linarith
        have h1 : 4 * (m₀ : ℝ) ≤ ((N - E.card : ℕ) : ℝ) := by
          calc 4 * (m₀ : ℝ) ≤ ((N - E.card : ℕ) : ℝ) * p := hm₀
            _ ≤ ((N - E.card : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hp_le1 (Nat.cast_nonneg _)
            _ = ((N - E.card : ℕ) : ℝ) := mul_one _
        have h2 : (m₀ : ℝ) ≤ ((N - E.card : ℕ) : ℝ) := by linarith
        exact_mod_cast h2
      have hV_R : (3 : ℝ) / 4 * ((N - E.card : ℕ) : ℝ) ≤ (V.card : ℝ) := by
        have h1 : (((N - E.card) - m₀ : ℕ) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV_ge
        rw [Nat.cast_sub hm₀_le_NE] at h1
        have hp_le1 : p ≤ 1 := by linarith
        have hm1 : (m₀ : ℝ) ≤ ((N - E.card : ℕ) : ℝ) / 4 := by
          have : ((N - E.card : ℕ) : ℝ) * p ≤ ((N - E.card : ℕ) : ℝ) := by
            calc ((N - E.card : ℕ) : ℝ) * p ≤ ((N - E.card : ℕ) : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hp_le1 (Nat.cast_nonneg _)
              _ = ((N - E.card : ℕ) : ℝ) := mul_one _
          linarith
        linarith
      have hpr : p ≤ r := by
        rw [le_div_iff₀ h1p_pos]
        nlinarith
      have hVr : (3 : ℝ) / 4 * (((N - E.card : ℕ) : ℝ) * p) ≤ (V.card : ℝ) * r := by
        calc (3 : ℝ) / 4 * (((N - E.card : ℕ) : ℝ) * p)
            = ((3 : ℝ) / 4 * ((N - E.card : ℕ) : ℝ)) * p := by ring
          _ ≤ (V.card : ℝ) * p := mul_le_mul_of_nonneg_right hV_R hp0
          _ ≤ (V.card : ℝ) * r := mul_le_mul_of_nonneg_left hpr (Nat.cast_nonneg _)
      refine (bernoulliAverage_binomial_tail_ge_half (v := V.card) (m₀ := m₀) hr0 hr1
        (by linarith) (by linarith)).trans ?_
      rw [← hbernoulli]
      exact hR_mono
  have hbw_nonneg : 0 ≤ p ^ S.card * (1 - p) ^ (N - S.card) := by positivity
  calc (1 : ℝ) / 2 * p ^ E.card * (p ^ S.card * (1 - p) ^ (N - S.card))
      = (p ^ S.card * (1 - p) ^ (N - S.card)) * (p ^ E.card * (1 / 2)) := by ring
    _ ≤ (p ^ S.card * (1 - p) ^ (N - S.card)) *
          (r ^ (E \ S).card *
            ∑ R ∈ V.powerset.filter (fun R => m₀ ≤ U.card + R.card),
              r ^ R.card * (1 - r) ^ (V.card - R.card)) := by
        refine mul_le_mul_of_nonneg_left ?_ hbw_nonneg
        exact mul_le_mul hr_ge htail (by norm_num) (by positivity)
    _ = p ^ S.card * (1 - p) ^ (N - S.card) * r ^ (E \ S).card *
          ∑ R ∈ V.powerset.filter (fun R => m₀ ≤ U.card + R.card),
            r ^ R.card * (1 - r) ^ (V.card - R.card) := by ring

end MaskCoupling

section RestrictionCoupling

/-- Exact identity relating uniform `(J, y)` averages (with `J ∈ univ.powersetCard ℓ`,
`y : BitString m`, `ρ = outside J y`) to uniform `(ρ, z)` averages over
`ρ ∈ withFree (Fin m) ℓ` and `z : BitString m` (with `y = ρ.fill z`). -/
theorem sum_withFree_fill_eq_sum_powersetCard {m ℓ : ℕ} (hℓ : ℓ ≤ m)
    (F : PartialAssignment (Fin m) → BitString m → ℝ) :
    ((m.choose ℓ : ℝ) * (2 : ℝ) ^ m)⁻¹ *
        ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
          ∑ y : BitString m, F (PartialAssignment.outside J y) y =
      ((#(PartialAssignment.withFree (Fin m) ℓ) : ℝ) * (2 : ℝ) ^ m)⁻¹ *
        ∑ ρ ∈ PartialAssignment.withFree (Fin m) ℓ,
          ∑ z : BitString m, F ρ (ρ.fill z) := by
  have hcardW : (#(PartialAssignment.withFree (Fin m) ℓ) : ℝ) =
      (m.choose ℓ : ℝ) * (2 : ℝ) ^ (m - ℓ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast
    rfl
  -- Prove the identity multiplied by `2 ^ (m - ℓ)` on the sum side.
  have hsum_eq :
      (2 : ℝ) ^ (m - ℓ) *
        ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
          ∑ y : BitString m, F (PartialAssignment.outside J y) y =
      ∑ ρ ∈ PartialAssignment.withFree (Fin m) ℓ,
        ∑ z : BitString m, F ρ (ρ.fill z) := by
    -- Rewrite the LHS as a sum over `ρ ∈ withFree (Fin m) ℓ` and `y` agreeing with `ρ`.
    have hlhs :
        ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
          ∑ y : BitString m, F (PartialAssignment.outside J y) y =
        ∑ ρ ∈ PartialAssignment.withFree (Fin m) ℓ,
          ∑ y ∈ Finset.univ.filter (fun y : BitString m => ρ.Agrees y), F ρ y := by
      rw [← sum_product', ← sum_sigma (f := fun p : Σ _ : PartialAssignment (Fin m), BitString m =>
        F p.1 p.2)]
      refine sum_bij (fun p _ => ⟨PartialAssignment.outside p.1 p.2, p.2⟩) ?_ ?_ ?_
        (fun _ _ => rfl)
      · intro ⟨J, y⟩ hp
        obtain ⟨hJ, _⟩ := mem_product.1 hp
        refine mem_sigma.2 ⟨PartialAssignment.mem_withFree.2 ?_, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
        · rw [PartialAssignment.free_outside]
          exact (mem_powersetCard.1 hJ).2
        · intro i b hi
          simp only [PartialAssignment.outside] at hi
          by_cases hiJ : i ∈ J
          · simp [hiJ] at hi
          · simp only [hiJ, ite_false, Option.some.injEq] at hi
            exact hi
      · intro ⟨J₁, y₁⟩ _ ⟨J₂, y₂⟩ _ heq
        have hy : y₁ = y₂ := by
          have := congrArg Sigma.snd heq
          exact this
        have hρ : PartialAssignment.outside J₁ y₁ = PartialAssignment.outside J₂ y₂ := by
          have := congrArg Sigma.fst heq
          exact this
        have hJ : J₁ = J₂ := by
          have := congrArg PartialAssignment.free hρ
          simpa only [PartialAssignment.free_outside] using this
        exact Prod.ext hJ hy
      · intro ⟨ρ, y⟩ h
        obtain ⟨hρ, hy⟩ := mem_sigma.1 h
        have hAg : ρ.Agrees y := (mem_filter.1 hy).2
        have hρ_eq : PartialAssignment.outside ρ.free y = ρ := by
          funext i
          cases hri : ρ i with
          | none =>
            have hi : i ∈ ρ.free := PartialAssignment.mem_free.2 hri
            simp [PartialAssignment.outside, hi]
          | some b =>
            have hi : i ∉ ρ.free := by simp [PartialAssignment.mem_free, hri]
            simp [PartialAssignment.outside, hi, hAg i b hri]
        refine ⟨(ρ.free, y), mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _,
          PartialAssignment.mem_withFree.1 hρ⟩, mem_univ _⟩, ?_⟩
        exact Sigma.ext hρ_eq (heq_of_eq rfl)
    rw [hlhs, mul_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    have hfree_card : ρ.free.card = ℓ := PartialAssignment.mem_withFree.1 hρ
    -- Partition `z : BitString m` by `y = ρ.fill z`; each agreeing `y` has `2 ^ (m - ℓ)` fibers.
    have hfiber : ∀ y : BitString m, ρ.Agrees y →
        (#{z : BitString m | ρ.fill z = y} : ℝ) = (2 : ℝ) ^ (m - ℓ) := by
      intro y hAg
      have hcard_nat : #{z : BitString m | ρ.fill z = y} = 2 ^ (m - ℓ) := by
        have hbij : #{z : BitString m | ρ.fill z = y} =
            (Finset.univ : Finset (BitString ρ.support.card)).card := by
          refine card_bij (fun z _ => fun t : Fin ρ.support.card => z (ρ.support.equivFin.symm t).1)
            (fun _ _ => mem_univ _) ?_ ?_
          · intro z₁ hz₁ z₂ hz₂ heq
            have h1 : ρ.fill z₁ = y := (mem_filter.1 hz₁).2
            have h2 : ρ.fill z₂ = y := (mem_filter.1 hz₂).2
            funext i
            by_cases hi : i ∈ ρ.support
            · have ht := congrFun heq (ρ.support.equivFin ⟨i, hi⟩)
              simpa only [Equiv.symm_apply_apply] using ht
            · have hnone : ρ i = none := by
                rw [← PartialAssignment.mem_free, ← PartialAssignment.compl_support]
                exact mem_compl.2 hi
              have h1i := congrFun h1 i
              have h2i := congrFun h2 i
              rw [PartialAssignment.fill_of_eq_none hnone] at h1i h2i
              exact h1i.trans h2i.symm
          · intro w _
            let z : BitString m := fun i =>
              if hi : i ∈ ρ.support then w (ρ.support.equivFin ⟨i, hi⟩) else y i
            refine ⟨z, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
            · funext i
              cases hri : ρ i with
              | none =>
                simp [z, hri]
              | some b =>
                rw [PartialAssignment.fill_of_eq_some hri, hAg i b hri]
            · funext t
              have ht : (ρ.support.equivFin.symm t).1 ∈ ρ.support :=
                (ρ.support.equivFin.symm t).2
              simp only [z, dite_eq_left ht, Subtype.coe_eta, Equiv.apply_symm_apply]
        rw [hbij, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        congr 1
        have hsup : ρ.support.card = m - ℓ := by
          rw [← PartialAssignment.compl_free, card_compl, Fintype.card_fin, hfree_card]
        exact hsup
      rw [hcard_nat]
      push_cast
      rfl
    have hgroup :
        ∑ z : BitString m, F ρ (ρ.fill z) =
          ∑ y ∈ Finset.univ.filter (fun y : BitString m => ρ.Agrees y),
            ∑ _z ∈ Finset.univ.filter (fun z : BitString m => ρ.fill z = y), F ρ y := by
      have hmaps : ∀ z ∈ (Finset.univ : Finset (BitString m)),
          ρ.fill z ∈ Finset.univ.filter (fun y : BitString m => ρ.Agrees y) :=
        fun z _ => mem_filter.2 ⟨mem_univ _, PartialAssignment.agrees_fill ρ z⟩
      rw [← sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z hz => ?_
      rw [(mem_filter.1 hz).2]
    rw [hgroup, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_const, nsmul_eq_mul, hfiber y (mem_filter.1 hy).2]
  rw [hcardW, ← hsum_eq]
  have h2pos : (2 : ℝ) ^ (m - ℓ) ≠ 0 := by positivity
  have hcpos : (m.choose ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hℓ).ne'
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h2pos, hcpos, h2m]

/-- Counting `ℓ`-element subsets of `Fin m` containing a fixed subset `S`. -/
theorem card_powersetCard_filter_supset {m ℓ : ℕ} (S : Finset (Fin m)) (hS : S.card ≤ ℓ) :
    #{J ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ | S ⊆ J} =
      (m - S.card).choose (ℓ - S.card) := by
  have hbij : #{J ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ | S ⊆ J} =
      ((Finset.univ \ S).powersetCard (ℓ - S.card)).card := by
    refine card_bij (fun J _ => J \ S) ?_ ?_ ?_
    · intro J hJ
      obtain ⟨hJc, hSJ⟩ := mem_filter.1 hJ
      have hJcard : J.card = ℓ := (mem_powersetCard.1 hJc).2
      refine mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) Subset.rfl, ?_⟩
      have := card_sdiff_add_card_eq_card hSJ
      omega
    · intro J₁ hJ₁ J₂ hJ₂ heq
      rw [← union_sdiff_of_subset (mem_filter.1 hJ₁).2,
        ← union_sdiff_of_subset (mem_filter.1 hJ₂).2, heq]
    · intro R hR
      obtain ⟨hRsub, hRcard⟩ := mem_powersetCard.1 hR
      have hdisj : Disjoint S R := disjoint_of_subset_right hRsub disjoint_sdiff
      refine ⟨S ∪ R, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, subset_union_left⟩, ?_⟩
      · rw [card_union_of_disjoint hdisj, hRcard]
        omega
      · ext i
        simp only [mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hiS⟩ => h.resolve_left hiS,
          fun hiR => ⟨Or.inr hiR, (mem_sdiff.1 (hRsub hiR)).2⟩⟩
  rw [hbij, card_powersetCard, card_sdiff, inter_univ, card_univ, Fintype.card_fin]

/-- Hypergeometric survival lower bound: for `Q ≥ 1` and `2 * e * Q + Q ≤ m` with `ℓ = m / Q`,
we have `(1 / (4 * Q)) ^ e ≤ (m - e).choose (ℓ - e) / m.choose ℓ`. -/
theorem choose_sub_div_choose_ge {m Q : ℕ} (hQ : 1 ≤ Q) :
    ∀ e : ℕ, 2 * e * Q + Q ≤ m →
      ((1 : ℝ) / (4 * (Q : ℝ))) ^ e ≤
        (((m - e).choose (m / Q - e) : ℕ) : ℝ) / ((m.choose (m / Q) : ℕ) : ℝ) := by
  set ℓ := m / Q
  have hQpos : 0 < Q := by omega
  intro e
  induction e with
  | zero =>
    intro hm
    have hℓm : ℓ ≤ m := Nat.div_le_self m Q
    have hpos : (0 : ℝ) < (m.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓm
    simp only [pow_zero, Nat.sub_zero, div_self hpos.ne', le_refl]
  | succ e ih =>
    intro hm
    have hℓ_ge : 2 * (e + 1) + 1 ≤ ℓ := by
      exact (Nat.le_div_iff_mul_le hQpos).2 (by nlinarith)
    have hℓm : ℓ ≤ m := Nat.div_le_self m Q
    have hprev := ih (by nlinarith)
    have hstep_nat :
        (m - e) * (m - (e + 1)).choose (ℓ - (e + 1)) =
          (m - e).choose (ℓ - e) * (ℓ - e) := by
      have hm1 : m - (e + 1) + 1 = m - e := by omega
      have hℓ1 : ℓ - (e + 1) + 1 = ℓ - e := by omega
      have h := Nat.add_one_mul_choose_eq (m - (e + 1)) (ℓ - (e + 1))
      rw [hm1, hℓ1] at h
      exact h
    have hstep_R :
        ((m - e : ℕ) : ℝ) * (((m - (e + 1)).choose (ℓ - (e + 1)) : ℕ) : ℝ) =
          (((m - e).choose (ℓ - e) : ℕ) : ℝ) * ((ℓ - e : ℕ) : ℝ) := by
      exact_mod_cast hstep_nat
    have hme_pos : (0 : ℝ) < ((m - e : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - e)
    have hm_lt : m < Q * (ℓ + 1) := Nat.lt_mul_div_succ m hQpos
    have hratio : (1 : ℝ) / (4 * (Q : ℝ)) ≤ ((ℓ - e : ℕ) : ℝ) / ((m - e : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hme_pos, one_mul]
      have hnat : m - e ≤ (ℓ - e) * (4 * Q) := by
        have hme_le : m - e ≤ m := Nat.sub_le m e
        have h1 : ℓ + 1 ≤ 2 * ℓ := by omega
        have h2 : m ≤ 2 * Q * ℓ := by nlinarith
        have h3 : ℓ ≤ 2 * (ℓ - e) := by omega
        nlinarith
      exact_mod_cast hnat
    have hc_pos : (0 : ℝ) < (m.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos hℓm
    have hce_pos : (0 : ℝ) < (((m - e).choose (ℓ - e) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : ℓ - e ≤ m - e)
    have hdiv_step :
        (((m - (e + 1)).choose (ℓ - (e + 1)) : ℕ) : ℝ) / ((m.choose ℓ : ℕ) : ℝ) =
          ((((m - e).choose (ℓ - e) : ℕ) : ℝ) / ((m.choose ℓ : ℕ) : ℝ)) *
            (((ℓ - e : ℕ) : ℝ) / ((m - e : ℕ) : ℝ)) := by
      field_simp [hc_pos.ne', hme_pos.ne']
      linarith
    rw [pow_succ, hdiv_step]
    exact mul_le_mul hprev hratio (by positivity) (by positivity)

/-- **Master random-mask and partial-assignment coupling inequality**:
for `0 ≤ p ≤ 1/2`, `Q ≥ 1`, `E ⊆ Fin N` of size `e`, and `m₀` satisfying `2 * e * Q + Q ≤ m₀`,
`4 * m₀ ≤ (N - e) * p`, and `16 ≤ (N - e) * p`, every nonnegative graph statistic `f` satisfies
`(1 / 2) * (p / (4 * Q)) ^ e * bernoulliAverage p f` is bounded above by the coupled expectation
over masks `M` of size `≥ m₀`, restrictions `ρ ∈ withFree (Fin #M) (#M / Q)`, and completions
`ρ.fill z` on the event that `E ⊆ M` and every coordinate of `E` is left free by `ρ`. -/
theorem mask_restriction_coupling_le {N Q m₀ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp2 : 2 * p ≤ 1)
    (hQ : 1 ≤ Q) (E : Finset (Fin N)) (hm₀_Q : 2 * E.card * Q + Q ≤ m₀)
    (hm₀_p : 4 * (m₀ : ℝ) ≤ ((N - E.card : ℕ) : ℝ) * p)
    (hNp : 16 ≤ ((N - E.card : ℕ) : ℝ) * p)
    {f : BitString N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (1 : ℝ) / 2 * (p / (4 * (Q : ℝ))) ^ E.card * bernoulliAverage p f ≤
      ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) => m₀ ≤ M.card),
        maskWeight N (2 * p) M *
          (((#(PartialAssignment.withFree (Fin M.card) (M.card / Q)) : ℝ) *
            (2 : ℝ) ^ M.card)⁻¹ *
            ∑ ρ ∈ PartialAssignment.withFree (Fin M.card) (M.card / Q),
              ∑ z : BitString M.card,
                if E ⊆ M ∧ (∀ (i : Fin N), i ∈ E → ∀ (hM : i ∈ M),
                    M.equivFin ⟨i, hM⟩ ∈ ρ.free)
                then f (extendZero M M.equivFin (ρ.fill z)) else 0) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have h1 : (1 : ℝ) / 2 * (p / (4 * (Q : ℝ))) ^ E.card * bernoulliAverage p f =
      ((1 : ℝ) / (4 * (Q : ℝ))) ^ E.card *
        ((1 : ℝ) / 2 * p ^ E.card * bernoulliAverage p f) := by
    rw [div_pow, div_pow, one_pow]
    ring
  rw [h1]
  calc ((1 : ℝ) / (4 * (Q : ℝ))) ^ E.card * ((1 : ℝ) / 2 * p ^ E.card * bernoulliAverage p f)
      ≤ ((1 : ℝ) / (4 * (Q : ℝ))) ^ E.card *
          ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) => E ⊆ M ∧ m₀ ≤ M.card),
            maskWeight N (2 * p) M *
              (((2 : ℝ) ^ M.card)⁻¹ *
                ∑ y : BitString M.card, f (extendZero M M.equivFin y)) := by
        exact mul_le_mul_of_nonneg_left
          (bernoulliAverage_le_sum_mask_subset_card hp0 hp2 E hm₀_p hNp hf) (by positivity)
    _ = ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) => E ⊆ M ∧ m₀ ≤ M.card),
          maskWeight N (2 * p) M *
            (((1 : ℝ) / (4 * (Q : ℝ))) ^ E.card *
              (((2 : ℝ) ^ M.card)⁻¹ *
                ∑ y : BitString M.card, f (extendZero M M.equivFin y))) := by
        rw [mul_sum]
        refine sum_congr rfl fun M _ => by ring
    _ ≤ ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) => E ⊆ M ∧ m₀ ≤ M.card),
          maskWeight N (2 * p) M *
            (((#(PartialAssignment.withFree (Fin M.card) (M.card / Q)) : ℝ) *
              (2 : ℝ) ^ M.card)⁻¹ *
              ∑ ρ ∈ PartialAssignment.withFree (Fin M.card) (M.card / Q),
                ∑ z : BitString M.card,
                  if E ⊆ M ∧ (∀ (i : Fin N), i ∈ E → ∀ (hM : i ∈ M),
                      M.equivFin ⟨i, hM⟩ ∈ ρ.free)
                  then f (extendZero M M.equivFin (ρ.fill z)) else 0) := by
        refine sum_le_sum fun M hM => ?_
        obtain ⟨hEM, hmM⟩ := (mem_filter.1 hM).2
        refine mul_le_mul_of_nonneg_left ?_ (maskWeight_nonneg (by linarith) hp2 M)
        set m := M.card
        set ℓ := m / Q
        have hℓm : ℓ ≤ m := Nat.div_le_self m Q
        have h2eQ : 2 * E.card * Q + Q ≤ m := hm₀_Q.trans hmM
        -- Image of `E` inside `Fin m`.
        let S : Finset (Fin m) := E.attach.image fun x => M.equivFin ⟨x.1, hEM x.2⟩
        have hScard : S.card = E.card := by
          rw [card_image_of_injective]
          · exact card_attach
          · intro a b hab
            have hsub := M.equivFin.injective hab
            exact Subtype.ext (congrArg (Subtype.val : M → Fin N) hsub)
        have hS_le_ℓ : S.card ≤ ℓ := by
          rw [hScard]
          have : E.card * Q ≤ m := by nlinarith
          exact (Nat.le_div_iff_mul_le (by omega : 0 < Q)).2 this
        have hsurv := choose_sub_div_choose_ge hQ E.card h2eQ
        -- Apply `sum_withFree_fill_eq_sum_powersetCard` to the indicator on `S ⊆ ρ.free`.
        let F : PartialAssignment (Fin m) → BitString m → ℝ := fun ρ y =>
          if E ⊆ M ∧ (∀ (i : Fin N), i ∈ E → ∀ (hM : i ∈ M),
              M.equivFin ⟨i, hM⟩ ∈ ρ.free)
          then f (extendZero M M.equivFin y) else 0
        rw [← sum_withFree_fill_eq_sum_powersetCard hℓm F]
        have hsum_J :
            ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard ℓ,
              ∑ y : BitString m, F (PartialAssignment.outside J y) y =
            (((m - E.card).choose (ℓ - E.card) : ℕ) : ℝ) *
              ∑ y : BitString m, f (extendZero M M.equivFin y) := by
          have hcond : ∀ (J : Finset (Fin m)) (y : BitString m),
              F (PartialAssignment.outside J y) y =
                if S ⊆ J then f (extendZero M M.equivFin y) else 0 := by
            intro J y
            simp only [F, PartialAssignment.free_outside]
            refine if_congr ?_ rfl rfl
            constructor
            · rintro ⟨_, hfree⟩ t ht
              obtain ⟨⟨i, hiE⟩, _, rfl⟩ := mem_image.1 ht
              exact hfree i hiE (hEM hiE)
            · intro hSJ
              refine ⟨hEM, fun i hiE hMi => hSJ ?_⟩
              exact mem_image.2 ⟨⟨i, hiE⟩, mem_attach _ _, rfl⟩
          simp_rw [hcond]
          have hpull : ∀ J : Finset (Fin m),
              (∑ y : BitString m, if S ⊆ J then f (extendZero M M.equivFin y) else 0) =
              if S ⊆ J then ∑ y : BitString m, f (extendZero M M.equivFin y) else 0 := by
            intro J
            split_ifs <;> simp
          simp_rw [hpull]
          rw [← sum_filter, sum_const, nsmul_eq_mul, card_powersetCard_filter_supset S hS_le_ℓ,
            hScard]
        rw [hsum_J]
        have hfsum_nonneg : 0 ≤ ∑ y : BitString m, f (extendZero M M.equivFin y) :=
          sum_nonneg fun y _ => hf _
        have hrewrite :
            (((m.choose ℓ : ℝ) * (2 : ℝ) ^ m)⁻¹ *
              ((((m - E.card).choose (ℓ - E.card) : ℕ) : ℝ) *
                ∑ y : BitString m, f (extendZero M M.equivFin y))) =
            ((((m - E.card).choose (ℓ - E.card) : ℕ) : ℝ) / ((m.choose ℓ : ℕ) : ℝ)) *
              (((2 : ℝ) ^ m)⁻¹ * ∑ y : BitString m, f (extendZero M M.equivFin y)) := by
          have hc : (m.choose ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hℓm).ne'
          have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [hc, h2m]
        rw [hrewrite]
        exact mul_le_mul_of_nonneg_right hsurv (by positivity)
    _ ≤ ∑ M ∈ Finset.univ.filter (fun M : Finset (Fin N) => m₀ ≤ M.card),
          maskWeight N (2 * p) M *
            (((#(PartialAssignment.withFree (Fin M.card) (M.card / Q)) : ℝ) *
              (2 : ℝ) ^ M.card)⁻¹ *
              ∑ ρ ∈ PartialAssignment.withFree (Fin M.card) (M.card / Q),
                ∑ z : BitString M.card,
                  if E ⊆ M ∧ (∀ (i : Fin N), i ∈ E → ∀ (hM : i ∈ M),
                      M.equivFin ⟨i, hM⟩ ∈ ρ.free)
                  then f (extendZero M M.equivFin (ρ.fill z)) else 0) := by
        refine sum_le_sum_of_subset_of_nonneg (fun M hM =>
          mem_filter.2 ⟨mem_univ _, (mem_filter.1 hM).2.2⟩) (fun M _ _ => ?_)
        refine mul_nonneg (maskWeight_nonneg (by linarith) hp2 M)
          (mul_nonneg (by positivity) (sum_nonneg fun ρ _ => sum_nonneg fun z _ => ?_))
        split_ifs
        · exact hf _
        · exact le_rfl

end RestrictionCoupling

section PolylogSeparation

/-- For every `r ≥ 4`, `r * r ≤ 2 ^ r`. -/
theorem sq_le_two_pow {r : ℕ} (hr : 4 ≤ r) : r * r ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have h1 : (r + 1) * (r + 1) ≤ 2 * (r * r) := by nlinarith
    calc (r + 1) * (r + 1) ≤ 2 * (r * r) := h1
      _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (r + 1) := by rw [pow_succ']

/-- Elementary polylogarithmic vs. linear separation: for all `K D : ℕ`, there exists `N₀` such
that `K * (Nat.clog 2 n + 1) ^ D < n` for all `n ≥ N₀`. -/
theorem exists_mul_clog_pow_lt (K D : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, K * (Nat.clog 2 n + 1) ^ D < n := by
  set A := max (K + 1) (D + 3)
  set R := max 4 (2 * A)
  refine ⟨2 ^ ((D + 1) * R + 2), fun n hn => ?_⟩
  set t := Nat.clog 2 n
  have ht_ge : (D + 1) * R + 2 ≤ t := by
    have h1 : (D + 1) * R + 2 = Nat.clog 2 (2 ^ ((D + 1) * R + 2)) :=
      (Nat.clog_pow 2 _ (by norm_num)).symm
    rw [h1]
    exact Nat.clog_mono_right 2 hn
  have hn_gt : 2 ^ (t - 1) < n := by
    have ht1 : 1 ≤ t := by omega
    have hnot : ¬ (n ≤ 2 ^ (t - 1)) := by
      intro hle
      have hclog := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).2 hle
      omega
    omega
  set r := (t - 1) / (D + 1)
  have hr_ge : R ≤ r := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).2 ?_
    have : R * (D + 1) = (D + 1) * R := by ring
    omega
  have hr4 : 4 ≤ r := (le_max_left 4 (2 * A)).trans hr_ge
  have hr2A : 2 * A ≤ r := (le_max_right 4 (2 * A)).trans hr_ge
  have h2r_sq : r * r ≤ 2 ^ r := sq_le_two_pow hr4
  have hAr : A * (r + 1) ≤ 2 ^ r := by
    have h1 : A * (r + 1) ≤ r * r := by nlinarith
    exact h1.trans h2r_sq
  have hK_lt : K < 2 ^ r := by
    have : K + 1 ≤ A := le_max_left _ _
    have : A * (r + 1) ≥ A := Nat.le_mul_of_pos_right A (by omega)
    omega
  have ht_le : t + 1 ≤ 2 ^ r := by
    have hlt : t - 1 < (D + 1) * (r + 1) := Nat.lt_mul_div_succ (t - 1) (by omega : 0 < D + 1)
    have hDA : D + 3 ≤ A := le_max_right _ _
    have h1 : t + 1 ≤ (D + 1) * (r + 1) + 2 := by omega
    have h2 : (D + 1) * (r + 1) + 2 ≤ A * (r + 1) := by nlinarith
    exact (h1.trans h2).trans hAr
  have hpow_le : (2 ^ r) ^ (D + 1) ≤ 2 ^ (t - 1) := by
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have hdm : r * (D + 1) ≤ t - 1 := Nat.div_mul_le_self (t - 1) (D + 1)
    exact hdm
  calc K * (t + 1) ^ D < 2 ^ r * (t + 1) ^ D :=
        Nat.mul_lt_mul_of_pos_right hK_lt (Nat.pow_pos (by omega))
    _ ≤ 2 ^ r * (2 ^ r) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht_le D)
    _ = (2 ^ r) ^ (D + 1) := by rw [pow_succ']
    _ ≤ 2 ^ (t - 1) := hpow_le
    _ < n := hn_gt

end PolylogSeparation

end Cslib.Circuits.Boolean.RossmanKClique
