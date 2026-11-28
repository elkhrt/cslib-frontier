/-
Copyright (c) 2026 Formalized Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalized Papers Contributors
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strongly Partite Low-Degree Polynomials and Finite-Difference Interpolation

Multivariate polynomials whose variables are partitioned into `d` disjoint blocks with at most one
variable per block in every monomial (*strongly `d`-partite* polynomials) possess multiaffine block
expansions and finite-difference univariate interpolation over arbitrary commutative rings.

## Main definitions

* `CslibFrontier.Complexity.IsStronglyPartite`: predicate on `MvPolynomial (Fin d × β) R` stating
  that every supported monomial uses at most one variable from each block `i : Fin d`, with
  exponent at most `1`.
* `CslibFrontier.Complexity.signedChooseWeight`: finite-difference interpolation coefficient
  `(-1) ^ (t - 1) * Nat.choose (d + 1) t` recovering `g(0)` from `g(1), ..., g(d + 1)`.
* `CslibFrontier.Complexity.bernoulliCollisionBase`: collision decay factor
  `1 - 2 * μ * (1 - μ)` for independent `Ber(μ)` differences modulo an odd prime.

## Main results

* `CslibFrontier.Complexity.totalDegree_le_of_isStronglyPartite`: any strongly `d`-partite
  polynomial has total degree at most `d`.
* `CslibFrontier.Complexity.eval_affineBlockSum_of_isStronglyPartite`: evaluating a strongly
  `d`-partite polynomial on blockwise affine combinations `∑ r, c r * Y r v` with `∑ r, c r = 1`
  equals the weighted sum over all `m ^ d` block tuples `idx : Fin d → Fin m` of evaluations on
  stitched inputs `v ↦ Y (idx v.1) v`.
* `CslibFrontier.Complexity.sum_signed_choose_pow_eq_zero`,
  `CslibFrontier.Complexity.sum_signed_choose_eval_eq_zero`, and
  `CslibFrontier.Complexity.eval_zero_eq_sum_signedChooseWeight`: exact division-free univariate
  interpolation recovering `g.eval 0` from `g.eval 1, ..., g.eval (d + 1)` for every polynomial of
  degree at most `d` over any commutative ring.
* `CslibFrontier.Complexity.bernoulliCollisionBase_pos` and
  `CslibFrontier.Complexity.bernoulliCollisionBase_lt_one`: for `0 < μ < 1`, the Bernoulli
  collision factor lies strictly in `(0, 1)`.
-/

public section

namespace CslibFrontier.Complexity

open Finset

section StronglyPartite

variable {d : ℕ} {β : Type*} {R : Type*} [CommRing R]

/-- A multivariate polynomial `f : MvPolynomial (Fin d × β) R` is *strongly `d`-partite* if every
monomial in `f.support` has individual variable exponents at most `1` and contains at most one
variable with first coordinate `i` for each block `i : Fin d`. -/
def IsStronglyPartite (f : MvPolynomial (Fin d × β) R) : Prop :=
  ∀ s ∈ f.support,
    (∀ i : Fin d, #(s.support.filter (fun v ↦ v.1 = i)) ≤ 1) ∧
    ∀ v : Fin d × β, s v ≤ 1

/-- The zero polynomial is strongly `d`-partite. -/
@[simp]
theorem isStronglyPartite_zero : IsStronglyPartite (0 : MvPolynomial (Fin d × β) R) := by
  intro s hs
  simp at hs

/-- A constant polynomial `MvPolynomial.C c` is strongly `d`-partite. -/
theorem isStronglyPartite_C (c : R) :
    IsStronglyPartite (MvPolynomial.C c : MvPolynomial (Fin d × β) R) := by
  classical
  intro s hs
  have hs0 : s = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hs
    simp [Ne.symm hne] at hs
  subst hs0
  simp

/-- Every single generator `MvPolynomial.X v` is strongly `d`-partite. -/
theorem isStronglyPartite_X (v : Fin d × β) :
    IsStronglyPartite (MvPolynomial.X v : MvPolynomial (Fin d × β) R) := by
  classical
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hs
  split_ifs at hs with heq
  · subst heq
    refine ⟨fun i ↦ ?_, fun u ↦ ?_⟩
    · refine le_trans (card_le_card (filter_subset _ _)) ?_
      refine le_trans (card_le_card Finsupp.support_single_subset) ?_
      simp
    · rw [Finsupp.single_apply]
      split_ifs <;> omega
  · exact absurd rfl hs

/-- Strongly `d`-partite polynomials are closed under addition. -/
theorem IsStronglyPartite.add {f g : MvPolynomial (Fin d × β) R}
    (hf : IsStronglyPartite f) (hg : IsStronglyPartite g) :
    IsStronglyPartite (f + g) := by
  classical
  intro s hs
  rcases mem_union.mp (MvPolynomial.support_add hs) with hsf | hsg
  · exact hf s hsf
  · exact hg s hsg

/-- Strongly `d`-partite polynomials are closed under scalar multiplication by constants. -/
theorem IsStronglyPartite.C_mul (c : R) {f : MvPolynomial (Fin d × β) R}
    (hf : IsStronglyPartite f) :
    IsStronglyPartite (MvPolynomial.C c * f) := by
  classical
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hs
  exact hf s (MvPolynomial.mem_support_iff.mpr fun h0 ↦ hs (by rw [h0, mul_zero]))

/-- Strongly `d`-partite polynomials are closed under finite sums. -/
theorem isStronglyPartite_sum {ι : Type*} (S : Finset ι)
    (F : ι → MvPolynomial (Fin d × β) R) (hF : ∀ x ∈ S, IsStronglyPartite (F x)) :
    IsStronglyPartite (∑ x ∈ S, F x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (hF a (mem_insert_self a S)).add (ih fun x hx ↦ hF x (mem_insert_of_mem hx))

/-- Product of one generator per block (over a subset of blocks) is strongly `d`-partite. -/
theorem isStronglyPartite_prod_blocks (B : Finset (Fin d)) (sel : Fin d → β) :
    IsStronglyPartite (∏ i ∈ B, (MvPolynomial.X (i, sel i) : MvPolynomial (Fin d × β) R)) := by
  classical
  have hB_blocks : ∀ (S : Finset (Fin d)) (u : (Fin d × β) →₀ ℕ),
      u ∈ (∏ i ∈ S, (MvPolynomial.X (i, sel i) : MvPolynomial (Fin d × β) R)).support →
      ∀ v ∈ u.support, v.1 ∈ S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro u hu v hv
      rw [prod_empty, MvPolynomial.mem_support_iff] at hu
      have hu0 : u = 0 := by
        by_contra hne
        rw [MvPolynomial.coeff_one] at hu
        simp [Ne.symm hne] at hu
      subst hu0
      simp at hv
    | @insert j B' hj ihB =>
      intro u hu v hv
      rw [prod_insert hj] at hu
      rcases mem_add.mp (MvPolynomial.support_mul _ _ hu) with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rcases mem_union.mp (Finsupp.support_add hv) with hv₁ | hv₂
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hu₁
        split_ifs at hu₁ with heq
        · subst heq
          have hv_eq : v = (j, sel j) := by
            have := Finsupp.support_single_subset hv₁
            simpa using this
          rw [hv_eq]
          exact mem_insert_self j B'
        · exact absurd rfl hu₁
      · exact mem_insert_of_mem (ihB u₂ hu₂ v hv₂)
  induction B using Finset.induction_on with
  | empty =>
    simpa using isStronglyPartite_C (d := d) (β := β) (1 : R)
  | @insert i₀ B hi₀ ih =>
    rw [prod_insert hi₀]
    intro s hs
    rcases mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    have hB := ih s₂ hs₂
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hs₁
    split_ifs at hs₁ with hs₁_eq
    · subst hs₁_eq
      have hs₂_not_i₀ : ∀ b : β, s₂ (i₀, b) = 0 := by
        intro b
        by_contra hne
        exact hi₀ (hB_blocks B s₂ hs₂ (i₀, b) (Finsupp.mem_support_iff.mpr hne))
      refine ⟨fun i ↦ ?_, fun v ↦ ?_⟩
      · by_cases hi : i = i₀
        · subst hi
          have hsub_single :
              ((Finsupp.single (i, sel i) 1 + s₂).support.filter
                (fun v : Fin d × β ↦ v.1 = i)) ⊆ {(i, sel i)} := by
            intro v hv
            rcases mem_filter.mp hv with ⟨hv_supp, hvi⟩
            rcases v with ⟨vi, vb⟩
            dsimp at hvi
            subst hvi
            rw [Finsupp.mem_support_iff, Finsupp.add_apply, hs₂_not_i₀ vb, add_zero] at hv_supp
            have := Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr hv_supp)
            simpa using this
          exact (card_le_card hsub_single).trans (card_singleton (i, sel i)).le
        · have heq_filter :
              ((Finsupp.single (i₀, sel i₀) 1 + s₂).support.filter
                (fun v : Fin d × β ↦ v.1 = i)) =
                (s₂.support.filter (fun v : Fin d × β ↦ v.1 = i)) := by
            ext v
            simp only [mem_filter, Finsupp.mem_support_iff, Finsupp.add_apply]
            have h0 : v.1 = i → (Finsupp.single (i₀, sel i₀) 1 : (Fin d × β) →₀ ℕ) v = 0 := by
              intro hvi
              rw [Finsupp.single_apply]
              split_ifs with h
              · subst h; exact absurd hvi.symm hi
              · rfl
            constructor
            · rintro ⟨hv_ne, hvi⟩
              rw [h0 hvi, zero_add] at hv_ne
              exact ⟨hv_ne, hvi⟩
            · rintro ⟨hv_ne, hvi⟩
              rw [h0 hvi, zero_add]
              exact ⟨hv_ne, hvi⟩
          rw [heq_filter]
          exact hB.1 i
      · rw [Finsupp.add_apply]
        by_cases hv : v.1 = i₀
        · rcases v with ⟨vi, vb⟩
          dsimp at hv
          subst hv
          rw [hs₂_not_i₀ vb, add_zero, Finsupp.single_apply]
          split_ifs <;> omega
        · have h0 : (Finsupp.single (i₀, sel i₀) 1 : (Fin d × β) →₀ ℕ) v = 0 := by
            rw [Finsupp.single_apply]
            split_ifs with h
            · subst h; exact absurd rfl hv
            · rfl
          rw [h0, zero_add]
          exact hB.2 v
    · exact absurd rfl hs₁

/-- Every strongly `d`-partite polynomial has total degree at most `d`. -/
theorem totalDegree_le_of_isStronglyPartite {f : MvPolynomial (Fin d × β) R}
    (hf : IsStronglyPartite f) : f.totalDegree ≤ d := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  obtain ⟨hblock, hexp⟩ := hf s hs
  rw [Finsupp.sum]
  have hle_card : ∑ v ∈ s.support, s v ≤ #s.support := by
    calc ∑ v ∈ s.support, s v
        ≤ ∑ _v ∈ s.support, 1 := sum_le_sum fun v _ ↦ hexp v
      _ = #s.support := by simp
  have hpart : #s.support = ∑ i : Fin d, #(s.support.filter (fun v ↦ v.1 = i)) := by
    rw [← card_biUnion]
    · congr 1
      ext v
      simp
    · intro i _ j _ hij
      exact disjoint_left.mpr fun v hvi hvj ↦
        hij ((mem_filter.mp hvi).2.symm.trans (mem_filter.mp hvj).2)
  calc ∑ v ∈ s.support, s v
      ≤ #s.support := hle_card
    _ = ∑ i : Fin d, #(s.support.filter (fun v ↦ v.1 = i)) := hpart
    _ ≤ ∑ _i : Fin d, 1 := sum_le_sum fun i _ ↦ hblock i
    _ = d := by simp

/-- **Multiaffine block expansion for strongly `d`-partite polynomials.**
When `∑ r : Fin m, c r = 1`, evaluating `f` on the blockwise affine sum
`v ↦ ∑ r : Fin m, c r * Y r v` equals the weighted sum of `f` over all `m ^ d` stitched inputs
`v ↦ Y (idx v.1) v`. -/
theorem eval_affineBlockSum_of_isStronglyPartite {m : ℕ}
    {f : MvPolynomial (Fin d × β) R} (hf : IsStronglyPartite f)
    (c : Fin m → R) (hc : ∑ r : Fin m, c r = 1)
    (Y : Fin m → (Fin d × β) → R) :
    MvPolynomial.eval (fun v ↦ ∑ r : Fin m, c r * Y r v) f =
      ∑ idx : Fin d → Fin m,
        (∏ i : Fin d, c (idx i)) * MvPolynomial.eval (fun v ↦ Y (idx v.1) v) f := by
  classical
  simp only [MvPolynomial.eval_eq]
  have hmonom : ∀ s ∈ f.support,
      (∏ v ∈ s.support, (∑ r : Fin m, c r * Y r v) ^ s v) =
        ∑ idx : Fin d → Fin m,
          (∏ i : Fin d, c (idx i)) * (∏ v ∈ s.support, Y (idx v.1) v ^ s v) := by
    intro s hs
    obtain ⟨hblock, hexp⟩ := hf s hs
    let blockFactor (g : (Fin d × β) → R) (i : Fin d) : R :=
      ∏ v ∈ s.support.filter (fun v ↦ v.1 = i), g v ^ s v
    have hprod_blocks : ∀ g : (Fin d × β) → R,
        ∏ v ∈ s.support, g v ^ s v = ∏ i : Fin d, blockFactor g i := by
      intro g
      have hbi : s.support = univ.biUnion (fun i : Fin d ↦ s.support.filter (fun v ↦ v.1 = i)) := by
        ext v
        simp
      conv_lhs => rw [hbi]
      rw [prod_biUnion]
      intro i _ j _ hij
      exact disjoint_left.mpr fun v hvi hvj ↦
        hij ((mem_filter.mp hvi).2.symm.trans (mem_filter.mp hvj).2)
    have hblock_sum : ∀ i : Fin d,
        blockFactor (fun v ↦ ∑ r : Fin m, c r * Y r v) i =
          ∑ r : Fin m, c r * (∏ v ∈ s.support.filter (fun v ↦ v.1 = i), Y r v ^ s v) := by
      intro i
      have hcard := hblock i
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
      · rw [card_eq_zero] at h0
        simp [blockFactor, h0, hc]
      · rcases card_eq_one.mp h1 with ⟨v₀, hv₀⟩
        have hv₀_mem : v₀ ∈ s.support := (mem_filter.mp (hv₀ ▸ mem_singleton_self v₀)).1
        have hs_pos : 0 < s v₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv₀_mem)
        have hs_le : s v₀ ≤ 1 := hexp v₀
        have hs_one : s v₀ = 1 := by omega
        simp [blockFactor, hv₀, hs_one]
    rw [hprod_blocks]
    simp_rw [hblock_sum]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun idx _ ↦ ?_
    rw [prod_mul_distrib]
    congr 1
    rw [hprod_blocks (fun v ↦ Y (idx v.1) v)]
    refine prod_congr rfl fun i _ ↦ ?_
    dsimp only [blockFactor]
    refine prod_congr rfl fun v hv ↦ ?_
    rw [(mem_filter.mp hv).2]
  calc ∑ s ∈ f.support, f.coeff s * ∏ v ∈ s.support, (∑ r : Fin m, c r * Y r v) ^ s v
      = ∑ s ∈ f.support, f.coeff s *
          ∑ idx : Fin d → Fin m,
            (∏ i : Fin d, c (idx i)) * (∏ v ∈ s.support, Y (idx v.1) v ^ s v) :=
        sum_congr rfl fun s hs ↦ by rw [hmonom s hs]
    _ = ∑ s ∈ f.support, ∑ idx : Fin d → Fin m,
          (∏ i : Fin d, c (idx i)) * (f.coeff s * ∏ v ∈ s.support, Y (idx v.1) v ^ s v) :=
        sum_congr rfl fun s _ ↦ by
          rw [mul_sum]
          refine sum_congr rfl fun idx _ ↦ by ring
    _ = ∑ idx : Fin d → Fin m,
          (∏ i : Fin d, c (idx i)) *
            ∑ s ∈ f.support, f.coeff s * ∏ v ∈ s.support, Y (idx v.1) v ^ s v := by
        rw [sum_comm]
        refine sum_congr rfl fun idx _ ↦ by rw [mul_sum]

end StronglyPartite

section FiniteDifferenceInterpolation

variable {R : Type*} [CommRing R]

private theorem sum_signed_choose_succ_eq_neg (d : ℕ) (F : ℕ → R) :
    ∑ k ∈ range (d + 3), (-1 : R) ^ k * ((d + 2).choose k : R) * F k =
      -∑ k ∈ range (d + 2), (-1 : R) ^ k * ((d + 1).choose k : R) * (F (k + 1) - F k) := by
  have hterm1 : ∑ k ∈ range (d + 3), (-1 : R) ^ k * ((d + 2).choose k : R) * F k =
      F 0 + ∑ k ∈ range (d + 1),
        (-1 : R) ^ (k + 1) * (((d + 1).choose k : R) + ((d + 1).choose (k + 1) : R)) *
          F (k + 1) +
      (-1 : R) ^ (d + 2) * F (d + 2) := by
    rw [show d + 3 = (d + 2) + 1 by omega, sum_range_succ, Nat.choose_self]
    rw [sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
    have hmid : ∑ k ∈ range (d + 1),
        (-1 : R) ^ (k + 1) * ((d + 2).choose (k + 1) : R) * F (k + 1) =
        ∑ k ∈ range (d + 1),
          (-1 : R) ^ (k + 1) * (((d + 1).choose k : R) + ((d + 1).choose (k + 1) : R)) *
            F (k + 1) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
    rw [hmid]
    ring
  have hterm2 : -∑ k ∈ range (d + 2),
      (-1 : R) ^ k * ((d + 1).choose k : R) * (F (k + 1) - F k) =
      -∑ k ∈ range (d + 2), (-1 : R) ^ k * ((d + 1).choose k : R) * F (k + 1) +
        ∑ k ∈ range (d + 2), (-1 : R) ^ k * ((d + 1).choose k : R) * F k := by
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [hterm1, hterm2]
  have hs1 : ∑ k ∈ range (d + 2), (-1 : R) ^ k * ((d + 1).choose k : R) * F (k + 1) =
      (∑ k ∈ range (d + 1), (-1 : R) ^ k * ((d + 1).choose k : R) * F (k + 1)) +
        (-1 : R) ^ (d + 1) * F (d + 2) := by
    rw [show d + 2 = (d + 1) + 1 by rfl, sum_range_succ, Nat.choose_self]
    simp only [Nat.cast_one, mul_one]
  have hs2 : ∑ k ∈ range (d + 2), (-1 : R) ^ k * ((d + 1).choose k : R) * F k =
      (∑ k ∈ range (d + 1), (-1 : R) ^ (k + 1) * ((d + 1).choose (k + 1) : R) * F (k + 1)) +
        F 0 := by
    rw [show d + 2 = (d + 1) + 1 by rfl, sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [hs1, hs2, neg_add, ← sum_neg_distrib]
  have hpow : ∑ k ∈ range (d + 1), -((-1 : R) ^ k * ((d + 1).choose k : R) * F (k + 1)) =
      ∑ k ∈ range (d + 1), (-1 : R) ^ (k + 1) * ((d + 1).choose k : R) * F (k + 1) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]; ring
  have hpow_end : -((-1 : R) ^ (d + 1) * F (d + 2)) = (-1 : R) ^ (d + 2) * F (d + 2) := by
    rw [show d + 2 = (d + 1) + 1 by rfl, pow_succ]; ring
  rw [hpow, hpow_end]
  have hsplit_mid : ∑ k ∈ range (d + 1),
      (-1 : R) ^ (k + 1) * (((d + 1).choose k : R) + ((d + 1).choose (k + 1) : R)) * F (k + 1) =
      (∑ k ∈ range (d + 1), (-1 : R) ^ (k + 1) * ((d + 1).choose k : R) * F (k + 1)) +
        ∑ k ∈ range (d + 1), (-1 : R) ^ (k + 1) * ((d + 1).choose (k + 1) : R) * F (k + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ by ring
  rw [hsplit_mid]
  ring

/-- For `m ≤ d`, the `(d + 1)`-st alternating binomial sum of `(k : R) ^ m` vanishes in any
commutative ring `R`. -/
theorem sum_signed_choose_pow_eq_zero : ∀ {d m : ℕ}, m ≤ d →
    ∑ k ∈ range (d + 2), (-1 : R) ^ k * ((d + 1).choose k : R) * (k : R) ^ m = 0
  | 0, m, hm => by
    rcases Nat.eq_zero_of_le_zero hm with rfl
    simp [sum_range_succ]
  | d + 1, 0, _ => by
    rw [sum_signed_choose_succ_eq_neg d (fun k ↦ (k : R) ^ 0)]
    simp
  | d + 1, m + 1, hm => by
    rw [sum_signed_choose_succ_eq_neg d (fun k ↦ (k : R) ^ (m + 1))]
    have hdiff : ∀ k : ℕ, ((k + 1 : ℕ) : R) ^ (m + 1) - (k : R) ^ (m + 1) =
        ∑ j ∈ range (m + 1), ((m + 1).choose j : R) * (k : R) ^ j := by
      intro k
      rw [Nat.cast_add, Nat.cast_one, add_pow, sum_range_succ, Nat.choose_self]
      simp only [one_pow, mul_one, Nat.cast_one, add_sub_cancel_right]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    simp_rw [hdiff, mul_sum]
    rw [sum_comm]
    have hinner : ∀ j ∈ range (m + 1),
        ∑ x ∈ range (d + 2),
          (-1 : R) ^ x * ((d + 1).choose x : R) * (((m + 1).choose j : R) * (x : R) ^ j) = 0 := by
      intro j hj
      rw [mem_range] at hj
      have hfactor : ∑ x ∈ range (d + 2),
          (-1 : R) ^ x * ((d + 1).choose x : R) * (((m + 1).choose j : R) * (x : R) ^ j) =
          ((m + 1).choose j : R) *
            ∑ x ∈ range (d + 2), (-1 : R) ^ x * ((d + 1).choose x : R) * (x : R) ^ j := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ by ring
      rw [hfactor, sum_signed_choose_pow_eq_zero (d := d) (m := j) (by omega), mul_zero]
    rw [sum_eq_zero hinner, neg_zero]

/-- The `(d + 1)`-st alternating binomial sum of `g(0), g(1), ..., g(d + 1)` vanishes for every
polynomial `g : Polynomial R` of degree at most `d`. -/
theorem sum_signed_choose_eval_eq_zero {d : ℕ} {g : Polynomial R} (hg : g.natDegree ≤ d) :
    ∑ k ∈ range (d + 2), (-1 : R) ^ k * ((d + 1).choose k : R) * g.eval (k : R) = 0 := by
  have heval : ∀ k : ℕ, g.eval (k : R) = ∑ m ∈ g.support, g.coeff m * (k : R) ^ m := by
    intro k
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp_rw [heval, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun m hm ↦ ?_
  have hm_le : m ≤ d := WithBot.coe_le_coe.mp
    ((Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hm)).trans
      (Polynomial.degree_le_of_natDegree_le hg))
  have hfactor : ∑ k ∈ range (d + 2),
      (-1 : R) ^ k * ((d + 1).choose k : R) * (g.coeff m * (k : R) ^ m) =
      g.coeff m * ∑ k ∈ range (d + 2), (-1 : R) ^ k * ((d + 1).choose k : R) * (k : R) ^ m := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ by ring
  rw [hfactor, sum_signed_choose_pow_eq_zero hm_le, mul_zero]

/-- Division-free finite-difference interpolation coefficient `(-1)^(t - 1) * C(d + 1, t)` for
`t ∈ {1, ..., d + 1}`. -/
def signedChooseWeight (d t : ℕ) : R :=
  (-1 : R) ^ (t - 1) * ((d + 1).choose t : R)

/-- **Division-free univariate interpolation at `0`.**
For every polynomial `g : Polynomial R` with `g.natDegree ≤ d`, `g.eval 0` equals the linear
combination `∑ t ∈ Icc 1 (d + 1), signedChooseWeight d t * g.eval t`. -/
theorem eval_zero_eq_sum_signedChooseWeight {d : ℕ} {g : Polynomial R} (hg : g.natDegree ≤ d) :
    g.eval 0 = ∑ t ∈ Icc 1 (d + 1), signedChooseWeight (R := R) d t * g.eval (t : R) := by
  have hzero := sum_signed_choose_eval_eq_zero hg
  rw [sum_range_succ'] at hzero
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero] at hzero
  have hbij : ∑ k ∈ range (d + 1),
      (-1 : R) ^ (k + 1) * ((d + 1).choose (k + 1) : R) * g.eval ((k + 1 : ℕ) : R) =
      -∑ t ∈ Icc 1 (d + 1), signedChooseWeight (R := R) d t * g.eval (t : R) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_range] at hk
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ hEq
      omega
    · intro t ht
      rcases mem_Icc.mp ht with ⟨ht1, htd⟩
      exact ⟨t - 1, mem_range.mpr (by omega), by omega⟩
    · intro k _
      simp only [signedChooseWeight, Nat.add_sub_cancel, pow_succ]
      ring
  rw [hbij] at hzero
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hzero)

end FiniteDifferenceInterpolation

section BernoulliHashRate

/-- Collision decay base `1 - 2 * μ * (1 - μ)` for independent `Ber(μ)` draws. -/
def bernoulliCollisionBase (μ : ℝ) : ℝ :=
  1 - 2 * μ * (1 - μ)

/-- For every `μ : ℝ`, `bernoulliCollisionBase μ` is strictly positive (`≥ 1 / 2`). -/
theorem bernoulliCollisionBase_pos (μ : ℝ) : 0 < bernoulliCollisionBase μ := by
  unfold bernoulliCollisionBase
  nlinarith [sq_nonneg (2 * μ - 1)]

/-- For `0 < μ` and `μ < 1`, `bernoulliCollisionBase μ < 1`. -/
theorem bernoulliCollisionBase_lt_one {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    bernoulliCollisionBase μ < 1 := by
  unfold bernoulliCollisionBase
  nlinarith [mul_pos h0 (sub_pos.mpr h1)]

/-- The difference probability `μ * (1 - μ)` is bounded above by `bernoulliCollisionBase μ` for
every real `μ` (`bernoulliCollisionBase μ - μ * (1 - μ) = 3 * (μ - 1/2)^2 + 1/4 > 0`). -/
theorem mul_one_sub_le_bernoulliCollisionBase (μ : ℝ) :
    μ * (1 - μ) ≤ bernoulliCollisionBase μ := by
  unfold bernoulliCollisionBase
  nlinarith [sq_nonneg (2 * μ - 1)]

end BernoulliHashRate

end CslibFrontier.Complexity
