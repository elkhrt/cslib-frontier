module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.PrimeCollision
public import CslibFrontier.Foundations.NumberTheory.PrimeCounting

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Deterministic Fredman–Komlós–Szemerédi Prime Hashing

Given any finite set `S` of natural numbers bounded by `M`, proves the existence of a small prime
`p ≤ (w + 1) * (2 * Nat.log 2 (w + 1) + 4)` (where `w = S.card.choose 2 * Nat.log2 M + 1`) that
assigns pairwise distinct residues modulo `p` to all elements of `S`.
-/

public section

namespace Cslib.NumberTheory

open Finset

/-- Deterministic prime hashing (Fredman–Komlós–Szemerédi): given any finite set `S` of naturals
bounded by `M`, there exists a prime `p ≤ (w + 1) * (2 * Nat.log 2 (w + 1) + 4)` (where
`w = S.card.choose 2 * Nat.log2 M + 1`, so `p` has `O(log log M + log |S|)` bits) such that all
elements of `S` have pairwise distinct residues modulo `p`. -/
theorem fks_prime_hashing (S : Finset ℕ) (M : ℕ) (hS : ∀ x ∈ S, x ≤ M) :
    let w := S.card.choose 2 * Nat.log2 M + 1
    let P_bound := (w + 1) * (2 * Nat.log 2 (w + 1) + 4)
    ∃ p : ℕ, p.Prime ∧ p ≤ P_bound ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a % p ≠ b % p := by
  intro w P_bound
  let Q := Nat.primesLE P_bound
  have hQ_card : w ≤ Q.card := Nat.le_card_primesLE_mul_log w
  have hQ_prime : ∀ p ∈ Q, p.Prime := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hQ_le : ∀ p ∈ Q, p ≤ P_bound := fun _ hp => (Nat.mem_primesLE.mp hp).1
  let badFor (t : Finset ℕ) : Finset ℕ :=
    Q.filter fun p => ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ Nat.ModEq p a b
  let bad := (S.powersetCard 2).biUnion badFor
  have hbad_pair : ∀ t ∈ S.powersetCard 2, (badFor t).card ≤ Nat.log2 M := by
    intro t ht
    obtain ⟨ht_sub, ht_card⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht_card
    have haM : a ≤ M := hS a (ht_sub (by simp))
    have hbM : b ≤ M := hS b (ht_sub (by simp))
    have hsub_filter : badFor {a, b} ⊆ Q.filter (fun p => Nat.ModEq p a b) := by
      intro p hp
      simp only [badFor, mem_filter, mem_insert, mem_singleton] at hp ⊢
      refine ⟨hp.1, ?_⟩
      rcases hp.2 with ⟨x, rfl | rfl, y, rfl | rfl, hne, hmod⟩
      · exact absurd rfl hne
      · exact hmod
      · exact hmod.symm
      · exact absurd rfl hne
    exact (Finset.card_le_card hsub_filter).trans
      (Nat.card_filter_modEq_le_log hQ_prime haM hbM hab)
  have hbad_card : bad.card < Q.card := by
    calc bad.card
        ≤ ∑ t ∈ S.powersetCard 2, (badFor t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ S.powersetCard 2, Nat.log2 M := Finset.sum_le_sum hbad_pair
      _ = S.card.choose 2 * Nat.log2 M := by simp [Finset.card_powersetCard]
      _ < w := Nat.lt_succ_self _
      _ ≤ Q.card := hQ_card
  have hex : ∃ p ∈ Q, p ∉ bad := by
    by_contra! hsub
    exact absurd (Finset.card_le_card fun p hp => hsub p hp) hbad_card.not_ge
  obtain ⟨p, hpQ, hp_not_bad⟩ := hex
  refine ⟨p, hQ_prime p hpQ, hQ_le p hpQ, fun a ha b hb hab hmod => hp_not_bad ?_⟩
  refine Finset.mem_biUnion.mpr ⟨{a, b}, ?_, ?_⟩
  · refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, Finset.card_pair hab⟩
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · rw [Finset.mem_singleton.mp hx']
      exact hb
  · exact Finset.mem_filter.mpr ⟨hpQ, a, by simp, b, by simp, hab, hmod⟩

end Cslib.NumberTheory
