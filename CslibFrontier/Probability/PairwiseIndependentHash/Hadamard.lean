/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CslibFrontier Contributors
-/

module

public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Finset.Density
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hadamard pairwise-independent generator over `ZMod 2`

Mapping a `k`-bit seed `x : Fin k → ZMod 2` to the inner products `∑ i, x i * v i` indexed by all
nonzero vectors `v : {v : Fin k → ZMod 2 // v ≠ 0}` yields `2 ^ k - 1` pairwise-independent
uniform bits from `k` uniform random bits (`Cslib.Probability.hadamardHash`).

* **Single-bit uniformity**: for every `k ≥ 1`, nonzero `v`, and `b : ZMod 2`, exactly
  `2 ^ (k - 1)` seeds satisfy `∑ i, x i * v i = b`
  (`Cslib.Probability.card_filter_hadamardHash_eq`).
* **Pairwise independence**: for distinct nonzero `u ≠ v`, each pair `(a, b)` occurs for
  exactly `2 ^ (k - 2)` seeds (`Cslib.Probability.card_filter_hadamardHash_pair_eq`), so
  `hadamardHash k` is a pairwise-independent hash family
  (`Cslib.Probability.isPairwiseIndependentHash_hadamardHash`).
* **Exponential stretch**: for `k ≥ 2`, the output space of `2 ^ k - 1` bits is strictly larger
  than the `k`-bit seed space (`Cslib.Probability.card_seed_lt_card_output_hadamardHash`).

## Main definitions

* `Cslib.Probability.hadamardHash`: the inner-product map from `k`-bit seeds to `(2 ^ k - 1)`-bit
  vectors over `ZMod 2`.

## Main results

* `Cslib.Probability.card_filter_hadamardHash_eq`: single-bit preimage cardinality.
* `Cslib.Probability.card_filter_hadamardHash_pair_eq`: two-bit preimage cardinality.
* `Cslib.Probability.isPairwiseIndependentHash_hadamardHash`: `hadamardHash k` is pairwise
  independent for every `k ≥ 1`.
* `Cslib.Probability.card_nonzero_fin_zmod2`,
  `Cslib.Probability.card_seed_lt_card_output_hadamardHash`: output dimension and strict
  expansion for `k ≥ 2`.
-/

@[expose] public section

namespace Cslib.Probability

open Finset

/-- The Hadamard inner-product generator: maps a `k`-bit seed `x` and a nonzero binary vector `v`
to the inner product `∑ i, x i * v i` over `ZMod 2`. -/
def hadamardHash (k : ℕ) (x : Fin k → ZMod 2) (v : {v : Fin k → ZMod 2 // v ≠ 0}) : ZMod 2 :=
  ∑ i : Fin k, x i * v.1 i

/-- Single-bit preimage cardinality: for `k ≥ 1` and `v ≠ 0`, each bit `b : ZMod 2` is realized
by exactly `2 ^ (k - 1)` seeds. -/
theorem card_filter_hadamardHash_eq {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ZMod 2) (hv : v ≠ 0)
    (b : ZMod 2) :
    #{x : Fin k → ZMod 2 | ∑ i : Fin k, x i * v i = b} = 2 ^ (k - 1) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, v i₀ ≠ 0 := Function.ne_iff.mp hv
  have hv1 : v i₀ = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) (v i₀) hi₀
  let S : ZMod 2 → Finset (Fin k → ZMod 2) :=
    fun c => Finset.univ.filter fun x : Fin k → ZMod 2 => ∑ i : Fin k, x i * v i = c
  let toggle : (Fin k → ZMod 2) → (Fin k → ZMod 2) :=
    fun x => Function.update x i₀ (x i₀ + 1)
  have toggle_involutive : ∀ x, toggle (toggle x) = x := fun x => by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [toggle, Function.update_self, add_assoc]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h2, add_zero]
    · simp [toggle, hi]
  have sum_toggle : ∀ x, ∑ i : Fin k, toggle x i * v i = (∑ i : Fin k, x i * v i) + 1 := by
    intro x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, toggle x i * v i =
        ∑ i ∈ Finset.univ.erase i₀, x i * v i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [toggle, Finset.ne_of_mem_erase hi]
    rw [hrest]
    simp only [toggle, Function.update_self, hv1, mul_one]
    ring
  have hcard_eq : (S b).card = (S (b + 1)).card := by
    refine Finset.card_bij (fun x _ => toggle x) ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [sum_toggle, hx]
    · intro x₁ _ x₂ _ h
      have := congr_arg toggle h
      simpa [toggle_involutive] using this
    · intro y hy
      refine ⟨toggle y, ?_, toggle_involutive y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [sum_toggle, hy, add_assoc]
      have h2 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h2, add_zero]
  have hunion : S b ∪ S (b + 1) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (by decide : ∀ b z : ZMod 2, z = b ∨ z = b + 1) b (∑ i : Fin k, x i * v i)
  have hdisj : Disjoint (S b) (S (b + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    rw [hx1] at hx2
    have h01 : (0 : ZMod 2) = 1 := by
      have := congr_arg (· - b) hx2
      simp at this
    exact absurd h01 (by decide)
  have hsum : (S b).card + (S (b + 1)).card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [← hcard_eq, ← two_mul] at hsum
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [hpow] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by decide) hsum

/-- Pairwise preimage cardinality: for distinct nonzero vectors `u ≠ v`, each pair `(a, b)` of
bits is realized by `2 ^ (k - 2)` seeds (with `2 ≤ k`). -/
theorem card_filter_hadamardHash_pair_eq {k : ℕ} (u v : Fin k → ZMod 2)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (a b : ZMod 2) :
    #{x : Fin k → ZMod 2 | (∑ i : Fin k, x i * u i) = a ∧ (∑ i : Fin k, x i * v i) = b} =
      2 ^ (k - 2) := by
  have hZ2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  have hex : ∃ e₁ e₂ : Fin k → ZMod 2,
      (∑ i, e₁ i * u i = 1 ∧ ∑ i, e₁ i * v i = 0) ∧
      (∑ i, e₂ i * u i = 0 ∧ ∑ i, e₂ i * v i = 1) ∧
      2 ≤ k := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ v i := by
      rw [ne_eq, funext_iff, not_forall] at huv
      exact huv
    rcases hZ2 (u i₀) with hu0 | hu1 <;> rcases hZ2 (v i₀) with hv0 | hv1
    · exact absurd (hu0.trans hv0.symm) hi₀
    · obtain ⟨j₀, hj₀⟩ : ∃ j, u j ≠ 0 := by
        rw [ne_eq, funext_iff, not_forall] at hu
        exact hu
      have huj : u j₀ = 1 := (hZ2 (u j₀)).resolve_left hj₀
      have hij : i₀ ≠ j₀ := fun h => by rw [h, huj] at hu0; exact one_ne_zero hu0
      have hk2 : 2 ≤ k := by
        have hlt := Fintype.one_lt_card_iff.mpr ⟨i₀, j₀, hij⟩
        simp only [Fintype.card_fin] at hlt
        omega
      rcases hZ2 (v j₀) with hvj0 | hvj1
      · refine ⟨Pi.single j₀ 1, Pi.single i₀ 1, ?_, ?_, hk2⟩ <;>
          simp [Pi.single_apply, huj, hvj0, hu0, hv1]
      · refine ⟨Pi.single i₀ 1 + Pi.single j₀ 1, Pi.single i₀ 1, ?_, ?_, hk2⟩
        · simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply,
            hu0, huj, hv1, hvj1, h2]
        · simp [Pi.single_apply, hu0, hv1]
    · obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
        rw [ne_eq, funext_iff, not_forall] at hv
        exact hv
      have hvj : v j₀ = 1 := (hZ2 (v j₀)).resolve_left hj₀
      have hij : i₀ ≠ j₀ := fun h => by rw [h, hvj] at hv0; exact one_ne_zero hv0
      have hk2 : 2 ≤ k := by
        have hlt := Fintype.one_lt_card_iff.mpr ⟨i₀, j₀, hij⟩
        simp only [Fintype.card_fin] at hlt
        omega
      rcases hZ2 (u j₀) with huj0 | huj1
      · refine ⟨Pi.single i₀ 1, Pi.single j₀ 1, ?_, ?_, hk2⟩ <;>
          simp [Pi.single_apply, hu1, hv0, huj0, hvj]
      · refine ⟨Pi.single i₀ 1, Pi.single i₀ 1 + Pi.single j₀ 1, ?_, ?_, hk2⟩
        · simp [Pi.single_apply, hu1, hv0]
        · simp [Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply,
            hu1, hv0, huj1, hvj, h2]
    · exact absurd (hu1.trans hv1.symm) hi₀
  rcases hex with ⟨e₁, e₂, ⟨he1u, he1v⟩, ⟨he2u, he2v⟩, hk2⟩
  let S (c d : ZMod 2) : Finset (Fin k → ZMod 2) :=
    Finset.univ.filter fun x => (∑ i, x i * u i) = c ∧ (∑ i, x i * v i) = d
  have hlin_u : ∀ (x : Fin k → ZMod 2) (c d : ZMod 2),
      ∑ i, (x + c • e₁ + d • e₂) i * u i = (∑ i, x i * u i) + c := by
    intro x c d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, he1u, he2u, mul_one, mul_zero, add_zero]
  have hlin_v : ∀ (x : Fin k → ZMod 2) (c d : ZMod 2),
      ∑ i, (x + c • e₁ + d • e₂) i * v i = (∑ i, x i * v i) + d := by
    intro x c d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, he1v, he2v, mul_one, mul_zero, add_zero]
  have hcard_eq : ∀ c d : ZMod 2, (S 0 0).card = (S c d).card := by
    intro c d
    refine Finset.card_bij (fun x _ => x + c • e₁ + d • e₂) ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨by rw [hlin_u, hx.1, zero_add], by rw [hlin_v, hx.2, zero_add]⟩
    · intro x _ y _ hxy
      exact add_right_cancel (add_right_cancel hxy)
    · intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y + c • e₁ + d • e₂, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hlin_u, hy.1, h2], by rw [hlin_v, hy.2, h2]⟩
      · ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hcc : y i + c * e₁ i + d * e₂ i + c * e₁ i + d * e₂ i =
            y i + (c + c) * e₁ i + (d + d) * e₂ i := by ring
        rw [hcc, h2 c, h2 d, zero_mul, zero_mul, add_zero, add_zero]
  have hsum : (Finset.univ : Finset (Fin k → ZMod 2)).card =
      ∑ p : ZMod 2 × ZMod 2, (S p.1 p.2).card := by
    have huniv : (Finset.univ : Finset (Fin k → ZMod 2)) =
        (Finset.univ : Finset (ZMod 2 × ZMod 2)).biUnion (fun p => S p.1 p.2) := by
      ext x
      simp [S]
    rw [huniv, Finset.card_biUnion]
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxp hxq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxp hxq
    exact hpq (Prod.ext (hxp.1.symm.trans hxq.1) (hxp.2.symm.trans hxq.2))
  have hcard_univ : (Finset.univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have h4 : 2 ^ k = 4 * (S a b).card := by
    rw [← hcard_univ, hsum]
    simp only [← hcard_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul]
    norm_num
  have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
    calc 2 ^ k = 2 ^ (2 + (k - 2)) := by rw [Nat.add_sub_cancel' hk2]
      _ = 2 ^ 2 * 2 ^ (k - 2) := pow_add 2 2 (k - 2)
      _ = 4 * 2 ^ (k - 2) := by norm_num
  change (S a b).card = 2 ^ (k - 2)
  omega

/-- **Pairwise independence of the Hadamard generator**: for every `k ≥ 1`, `hadamardHash k`
is a pairwise-independent family from `Fin k → ZMod 2` into `ZMod 2` indexed by nonzero binary
vectors. -/
theorem isPairwiseIndependentHash_hadamardHash (k : ℕ) (hk : 1 ≤ k) :
    IsPairwiseIndependentHash (hadamardHash k) where
  dens_filter_apply_eq v b := by
    rw [dens, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    simp only [hadamardHash]
    erw [card_filter_hadamardHash_eq hk v.1 v.2 b]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.succ_sub_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_succ]
    field_simp
  dens_filter_apply_eq_and_apply_eq {u v} huv a b := by
    by_cases hk2 : 2 ≤ k
    · rw [dens, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      simp only [hadamardHash]
      erw [card_filter_hadamardHash_pair_eq u.1 v.1 u.2 v.2 (Subtype.coe_ne_coe.mpr huv) a b]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
      simp only [Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_add]
      field_simp
    · have hk1 : k = 1 := by omega
      subst hk1
      have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      have hu0 : u.1 0 = 1 := (hz (u.1 0)).resolve_left fun h =>
        u.2 (funext fun i => by fin_cases i; exact h)
      have hv0 : v.1 0 = 1 := (hz (v.1 0)).resolve_left fun h =>
        v.2 (funext fun i => by fin_cases i; exact h)
      exact absurd (Subtype.ext (funext fun i => by fin_cases i; exact hu0.trans hv0.symm)) huv

/-- There are `2 ^ k - 1` nonzero binary vectors of length `k`. -/
theorem card_nonzero_fin_zmod2 (k : ℕ) :
    Fintype.card {v : Fin k → ZMod 2 // v ≠ 0} = 2 ^ k - 1 := by
  have h1 := @Fintype.card_subtype_compl (Fin k → ZMod 2) _ (fun v => v = 0) _ _
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at h1
  have h2 : Fintype.card {v : Fin k → ZMod 2 // v = 0} = 1 := Fintype.card_unique
  rw [h2] at h1
  convert h1 using 2

/-- For every `k ≥ 2`, the Hadamard generator strictly expands `k` seed bits into `2 ^ k - 1`
output bits. -/
theorem card_seed_lt_card_output_hadamardHash {k : ℕ} (hk : 2 ≤ k) :
    Fintype.card (Fin k → ZMod 2) < Fintype.card ({v : Fin k → ZMod 2 // v ≠ 0} → ZMod 2) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, card_nonzero_fin_zmod2]
  refine Nat.pow_lt_pow_right (by norm_num) ?_
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 4 ≤ 2 ^ m := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    rw [pow_succ']
    omega

/-- Concrete expansion witness: a `20`-bit seed yields over `1,000,000` pairwise-independent
bits (`2 ^ 20 - 1 = 1,048,575`). -/
theorem card_nonzero_fin_zmod2_twenty :
    1000000 ≤ Fintype.card {v : Fin 20 → ZMod 2 // v ≠ 0} := by
  rw [card_nonzero_fin_zmod2 20]
  norm_num

end Cslib.Probability
