/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.ShortWords
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covering a finite set by tuples under bounded-range maps

Let `F` map `t`-tuples of elements of a finite set `R` into a finite set `Y` of cardinality strictly
smaller than `s ^ t` for a positive natural parameter `s ≥ 1`. Say that a value `y ∈ Y` *covers*
`a ∈ R` when `a` appears as a coordinate of some tuple `g : Fin t → α` with entries in `R` such that
`F g = y`.

This module proves the general `1 / s`-fraction covering bound:

* **Single-step fraction cover** (`Finset.exists_fraction_tupleCover`): when `R` is nonempty and
  `#Y < s ^ t`, some `y ∈ Y` covers at least a `1 / s` fraction of `R`, meaning `#R ≤ s * #C` for
  the covered subset `C ⊆ R`.
* **Iterative halving and full cover** (`Finset.exists_packing_tupleCover`): repeatedly removing a
  `1 / s`-fraction covered subset for at most `s` rounds reduces `#R` by at least a factor of two
  because `2 * (s - 1) ^ s ≤ s ^ s` (`Nat.two_mul_pred_pow_le_pow`). Iterating over at most
  `Nat.log 2 #R + 1` halving phases yields a subset `S ⊆ Y` of size at most
  `s * (Nat.log 2 #R + 1)` covering every element of `R`.
* **Bit-string specialization** (`Finset.exists_packing_tupleCover_bits`): when `F` produces bit
  strings of length at most `c` with `2 ^ (c + 1) ≤ s ^ t` (for example `c + 1 ≤ t * Nat.log 2 s`,
  which covers both `c < t` at `s = 2` and `O(t log t)` bits at `s = t`), at most
  `s * (Nat.log 2 #R + 1)` bit strings cover `R`.

## Main definitions

* `Finset.packingCover`: the subset of `R` covered by a single output value `y` under `F`.
* `Finset.IsTupleCover`: predicate asserting that a subset `S ⊆ Y` covers every element of `R`
  through `t`-tuples mapped by `F`.

## Main results

* `Nat.two_mul_pred_pow_le_pow`: `2 * (s - 1) ^ s ≤ s ^ s` for all `s ≥ 1`.
* `Finset.exists_fraction_tupleCover`: some value in `Y` covers at least a `1 / s` fraction of `R`.
* `Finset.exists_packing_tupleCover`: at most `s * (Nat.log 2 #R + 1)` values in `Y` cover `R`.
* `Finset.exists_packing_tupleCover_bits`: bit-string form for outputs of length at most `c` when
  `2 ^ (c + 1) ≤ s ^ t`.
-/

public section

namespace Nat

/-- Discrete Bernoulli lower bound: `m ^ k + k * m ^ (k - 1) ≤ (m + 1) ^ k` for `k ≥ 1`. -/
private theorem pow_add_mul_le_succ_pow (m : ℕ) :
    ∀ k : ℕ, m ^ (k + 1) + (k + 1) * m ^ k ≤ (m + 1) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_add_mul_le_succ_pow m k
    calc m ^ (k + 2) + (k + 2) * m ^ (k + 1)
        ≤ (m ^ (k + 1) + (k + 1) * m ^ k) * (m + 1) := by
          have : (m ^ (k + 1) + (k + 1) * m ^ k) * (m + 1) =
              m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k := by
            rw [pow_succ m (k + 1), pow_succ m k]
            ring
          omega
      _ ≤ (m + 1) ^ (k + 1) * (m + 1) := Nat.mul_le_mul_right _ ih
      _ = (m + 1) ^ (k + 2) := (pow_succ _ _).symm

/-- For every `s ≥ 1`, `2 * (s - 1) ^ s ≤ s ^ s` (the discrete counterpart of `(1 - 1/s)^s ≤ 1/2`).
-/
theorem two_mul_pred_pow_le_pow {s : ℕ} (hs : 1 ≤ s) : 2 * (s - 1) ^ s ≤ s ^ s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  have h := pow_add_mul_le_succ_pow m m
  have hmul : 2 * m ^ (m + 1) ≤ m ^ (m + 1) + (m + 1) * m ^ m := by
    have : m ^ (m + 1) + (m + 1) * m ^ m = 2 * m ^ (m + 1) + m ^ m := by
      rw [pow_succ m m]
      ring
    omega
  simpa using hmul.trans h

end Nat

namespace Finset

variable {α β : Type*} {t : ℕ}

open Classical in
/-- The elements of `R` appearing in some `t`-tuple of elements of `R` mapped by `F` to `y`. -/
noncomputable def packingCover (R : Finset α) (F : (Fin t → α) → β) (y : β) : Finset α :=
  R.filter fun a => ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g = y

/-- A subset `S` of outputs is a *tuple cover* of `R` under `F` when every `a ∈ R` appears in
some `t`-tuple of elements of `R` whose `F`-image lies in `S`. -/
@[expose] def IsTupleCover (R : Finset α) (F : (Fin t → α) → β) (S : Finset β) : Prop :=
  ∀ a ∈ R, ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g ∈ S

theorem mem_packingCover {R : Finset α} {F : (Fin t → α) → β} {y : β} {a : α} :
    a ∈ packingCover R F y ↔
      a ∈ R ∧ ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g = y := by
  classical
  exact Finset.mem_filter

theorem packingCover_subset (R : Finset α) (F : (Fin t → α) → β) (y : β) :
    packingCover R F y ⊆ R :=
  fun _ h => (mem_packingCover.1 h).1

/-- Some value in `Y` covers at least a `1 / s` fraction of `R`. -/
private theorem exists_s_mul_card_packingCover {s : ℕ} (R : Finset α) (hR : R.Nonempty)
    (F : (Fin t → α) → β) (Y : Finset β) (hY : #Y < s ^ t)
    (hFY : ∀ g : Fin t → α, (∀ i, g i ∈ R) → F g ∈ Y) :
    ∃ y ∈ Y, #R ≤ s * #(packingCover R F y) := by
  classical
  by_contra hcon
  push Not at hcon
  have hcount : #(Fintype.piFinset fun _ : Fin t => R) ≤
      ∑ y ∈ Y, #(Fintype.piFinset fun _ : Fin t => packingCover R F y) := by
    calc #(Fintype.piFinset fun _ : Fin t => R)
        ≤ ∑ y ∈ Y, #((Fintype.piFinset fun _ : Fin t => R).filter fun g => F g = y) := by
          rw [← Finset.card_biUnion]
          · apply Finset.card_le_card
            intro g hg
            rw [Finset.mem_biUnion]
            exact ⟨F g, hFY g (Fintype.mem_piFinset.1 hg), Finset.mem_filter.2 ⟨hg, rfl⟩⟩
          · intro y _ y' _ hne
            rw [Function.onFun, Finset.disjoint_filter]
            intro g _ h1 h2
            exact hne (h1.symm.trans h2)
      _ ≤ ∑ y ∈ Y, #(Fintype.piFinset fun _ : Fin t => packingCover R F y) := by
          apply Finset.sum_le_sum
          intro y _
          apply Finset.card_le_card
          intro g hg
          rw [Finset.mem_filter, Fintype.mem_piFinset] at hg
          rw [Fintype.mem_piFinset]
          intro i
          exact mem_packingCover.2 ⟨hg.1 i, g, hg.1, ⟨i, rfl⟩, hg.2⟩
  simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    at hcount
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hYe : Y = ∅ := Finset.card_eq_zero.1 (by simpa using hY)
    have := hFY (fun i => i.elim0) (fun i => i.elim0)
    simp [hYe] at this
  · have hlt : ∀ y ∈ Y, s ^ t * #(packingCover R F y) ^ t < #R ^ t := fun y hy => by
      rw [← mul_pow]
      exact Nat.pow_lt_pow_left (hcon y hy) ht.ne'
    have h1 : s ^ t * #R ^ t ≤ ∑ y ∈ Y, s ^ t * #(packingCover R F y) ^ t := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ hcount
    have hYne : Y.Nonempty := by
      obtain ⟨a, ha⟩ := hR
      exact ⟨_, hFY (fun _ => a) fun _ => ha⟩
    have h2 : ∑ y ∈ Y, s ^ t * #(packingCover R F y) ^ t < ∑ _y ∈ Y, #R ^ t :=
      Finset.sum_lt_sum_of_nonempty hYne hlt
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 : #Y * #R ^ t ≤ s ^ t * #R ^ t := Nat.mul_le_mul_right _ hY.le
    omega

/-- **Single-step `1 / s`-fraction cover.** If `F` maps `t`-tuples from a nonempty finite set `R`
into a finite set `Y` with `#Y < s ^ t`, then some `y ∈ Y` covers a subset `C ⊆ R` with
`#R ≤ s * #C`. -/
theorem exists_fraction_tupleCover {s : ℕ} (R : Finset α) (hR : R.Nonempty)
    (F : (Fin t → α) → β) (Y : Finset β) (hY : #Y < s ^ t)
    (hFY : ∀ g : Fin t → α, (∀ i, g i ∈ R) → F g ∈ Y) :
    ∃ y ∈ Y, ∃ C ⊆ R, #R ≤ s * #C ∧
      ∀ a ∈ C, ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g = y := by
  obtain ⟨y, hy, hcov⟩ := exists_s_mul_card_packingCover R hR F Y hY hFY
  exact ⟨y, hy, packingCover R F y, packingCover_subset R F y, hcov,
    fun a ha => (mem_packingCover.1 ha).2⟩

/-- Running `k` greedy covering steps removes all but a `((s - 1) / s) ^ k` fraction of `R`. -/
private theorem exists_steps_tupleCover [DecidableEq α] {s : ℕ} (hs : 1 ≤ s)
    (F : (Fin t → α) → β) (Y : Finset β) (hY : #Y < s ^ t) :
    ∀ k (R : Finset α), (∀ g : Fin t → α, (∀ i, g i ∈ R) → F g ∈ Y) →
      ∃ S ⊆ Y, #S ≤ k ∧ ∃ R' ⊆ R, s ^ k * #R' ≤ (s - 1) ^ k * #R ∧
        ∀ a ∈ R \ R', ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ a ∈ Set.range g ∧ F g ∈ S
  | 0, R, _ =>
    ⟨∅, Finset.empty_subset _, by simp, R, Subset.rfl, by simp, by simp⟩
  | k + 1, R, hFY => by
    classical
    rcases R.eq_empty_or_nonempty with rfl | hR
    · exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, ∅, Subset.rfl, by simp, by simp⟩
    · obtain ⟨y, hy, hcov⟩ := exists_s_mul_card_packingCover R hR F Y hY hFY
      set R₁ := R \ packingCover R F y
      have hR₁_sub : R₁ ⊆ R := Finset.sdiff_subset
      have hR₁_card : s * #R₁ ≤ (s - 1) * #R := by
        have hsub := packingCover_subset R F y
        rw [Finset.card_sdiff_of_subset hsub]
        have hle := Finset.card_le_card hsub
        have h1 : s * (#R - #(packingCover R F y)) + s * #(packingCover R F y) = s * #R := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        have h2 : (s - 1) * #R + #R = s * #R := by
          have : (s - 1) * #R + #R = (s - 1 + 1) * #R := by ring
          rw [this, Nat.sub_add_cancel hs]
        omega
      obtain ⟨S', hS'Y, hS'card, R', hR'sub, hR'card, hS'cov⟩ :=
        exists_steps_tupleCover hs F Y hY k R₁ fun g hg =>
          hFY g fun i => hR₁_sub (hg i)
      refine ⟨insert y S', Finset.insert_subset hy hS'Y,
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hS'card 1),
        R', hR'sub.trans hR₁_sub, ?_, fun a ha => ?_⟩
      · calc s ^ (k + 1) * #R'
            = s * (s ^ k * #R') := by rw [pow_succ', mul_assoc]
          _ ≤ s * ((s - 1) ^ k * #R₁) := Nat.mul_le_mul_left s hR'card
          _ = (s - 1) ^ k * (s * #R₁) := by ring
          _ ≤ (s - 1) ^ k * ((s - 1) * #R) := Nat.mul_le_mul_left _ hR₁_card
          _ = (s - 1) ^ (k + 1) * #R := by rw [pow_succ, mul_assoc]
      · obtain ⟨haR, haR'⟩ := Finset.mem_sdiff.1 ha
        by_cases hac : a ∈ packingCover R F y
        · obtain ⟨-, g, hg, hag, hgy⟩ := mem_packingCover.1 hac
          exact ⟨g, hg, hag, hgy ▸ Finset.mem_insert_self _ _⟩
        · obtain ⟨g, hg, hag, hgS⟩ := hS'cov a
            (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨haR, hac⟩, haR'⟩)
          exact ⟨g, fun i => hR₁_sub (hg i), hag, Finset.mem_insert_of_mem hgS⟩

/-- **Complementary witness / packing cover.** If `F` maps `t`-tuples of elements of a finite set
`R` into a finite set `Y` with `#Y < s ^ t` (`s ≥ 1`), then a subset `S ⊆ Y` of cardinality at most
`s * (Nat.log 2 #R + 1)` forms a tuple cover of `R` under `F`. -/
theorem exists_packing_tupleCover {s : ℕ} (hs : 1 ≤ s) (F : (Fin t → α) → β) (Y : Finset β)
    (hY : #Y < s ^ t) :
    ∀ R : Finset α, (∀ g : Fin t → α, (∀ i, g i ∈ R) → F g ∈ Y) →
      ∃ S ⊆ Y, #S ≤ s * (Nat.log 2 #R + 1) ∧ IsTupleCover R F S := by
  classical
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
  intro hFY
  rcases R.eq_empty_or_nonempty with rfl | hR
  · exact ⟨∅, Finset.empty_subset _, by simp, by simp [IsTupleCover]⟩
  obtain ⟨S₁, hS₁Y, hS₁card, R', hR'sub, hR'bound, hS₁cov⟩ :=
    exists_steps_tupleCover hs F Y hY s R hFY
  have hhalf : 2 * #R' ≤ #R := by
    have hspos : 0 < s ^ s := Nat.pow_pos (by omega)
    have h1 : 2 * (s ^ s * #R') ≤ 2 * ((s - 1) ^ s * #R) := Nat.mul_le_mul_left 2 hR'bound
    have h2 : 2 * ((s - 1) ^ s * #R) = (2 * (s - 1) ^ s) * #R := by ring
    have h3 : (2 * (s - 1) ^ s) * #R ≤ s ^ s * #R :=
      Nat.mul_le_mul_right #R (Nat.two_mul_pred_pow_le_pow hs)
    have h4 : s ^ s * (2 * #R') ≤ s ^ s * #R := by
      have : s ^ s * (2 * #R') = 2 * (s ^ s * #R') := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h4 hspos
  rcases R'.eq_empty_or_nonempty with rfl | hR'
  · refine ⟨S₁, hS₁Y, hS₁card.trans (Nat.le_mul_of_pos_right s (Nat.succ_pos _)), fun a ha => ?_⟩
    exact hS₁cov a (by simpa using ha)
  · have hR'lt : R' ⊂ R := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hR'sub, fun h => ?_⟩
      subst h
      have := hR'.card_pos
      omega
    obtain ⟨S₂, hS₂Y, hS₂card, hS₂cov⟩ := ih R' hR'lt fun g hg =>
      hFY g fun i => hR'sub (hg i)
    refine ⟨S₁ ∪ S₂, Finset.union_subset hS₁Y hS₂Y, ?_, fun a ha => ?_⟩
    · have hlog : Nat.log 2 #R' + 1 ≤ Nat.log 2 #R := by
        have h := Nat.log_mono_right (b := 2) hhalf
        rwa [mul_comm, Nat.log_mul_base Nat.one_lt_two hR'.card_pos.ne'] at h
      calc #(S₁ ∪ S₂) ≤ #S₁ + #S₂ := Finset.card_union_le _ _
        _ ≤ s + s * (Nat.log 2 #R' + 1) := Nat.add_le_add hS₁card hS₂card
        _ = s * (Nat.log 2 #R' + 2) := by ring
        _ ≤ s * (Nat.log 2 #R + 1) := Nat.mul_le_mul_left s (by omega)
    · by_cases haR' : a ∈ R'
      · obtain ⟨g, hg, hag, hgS⟩ := hS₂cov a haR'
        exact ⟨g, fun i => hR'sub (hg i), hag, Finset.mem_union_right _ hgS⟩
      · obtain ⟨g, hg, hag, hgS⟩ := hS₁cov a (Finset.mem_sdiff.2 ⟨ha, haR'⟩)
        exact ⟨g, hg, hag, Finset.mem_union_left _ hgS⟩

/-- **Bit-string packing cover.** If `F` maps `t`-tuples from `R` to bit strings of length at most
`c` and `2 ^ (c + 1) ≤ s ^ t` (with `s ≥ 1`), then at most `s * (Nat.log 2 #R + 1)` bit strings
form a tuple cover of `R` under `F`. -/
theorem exists_packing_tupleCover_bits {s c : ℕ} (hs : 1 ≤ s) (hc : 2 ^ (c + 1) ≤ s ^ t)
    (F : (Fin t → α) → List Bool) (R : Finset α)
    (hF : ∀ g : Fin t → α, (∀ i, g i ∈ R) → (F g).length ≤ c) :
    ∃ S : Finset (List Bool), #S ≤ s * (Nat.log 2 #R + 1) ∧
      (∀ w ∈ S, ∃ g : Fin t → α, (∀ i, g i ∈ R) ∧ F g = w) ∧
      IsTupleCover R F S := by
  classical
  let Y : Finset (List Bool) := (Fintype.piFinset fun _ : Fin t => R).image F
  have hY : #Y < s ^ t := by
    have hsub : Y ⊆ Cslib.BitString.shortWords c := by
      intro w hw
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hw
      exact Cslib.BitString.mem_shortWords.2 (hF g (Fintype.mem_piFinset.1 hg))
    exact ((Finset.card_le_card hsub).trans_lt (Cslib.BitString.card_shortWords_lt c)).trans_le hc
  obtain ⟨S, hSY, hScard, hScov⟩ := exists_packing_tupleCover hs F Y hY R
    fun g hg => Finset.mem_image.2 ⟨g, Fintype.mem_piFinset.2 hg, rfl⟩
  refine ⟨S, hScard, fun w hw => ?_, hScov⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (hSY hw)
  exact ⟨g, Fintype.mem_piFinset.1 hg, rfl⟩

/-- Convenience arithmetic bridge: if `c + 1 ≤ t * Nat.log 2 s` (for `s ≥ 2`), then
`2 ^ (c + 1) ≤ s ^ t`. -/
theorem two_pow_le_pow_of_le_mul_log {c s t : ℕ} (hs : 2 ≤ s) (h : c + 1 ≤ t * Nat.log 2 s) :
    2 ^ (c + 1) ≤ s ^ t := by
  calc 2 ^ (c + 1) ≤ 2 ^ (t * Nat.log 2 s) := Nat.pow_le_pow_right (by omega) h
    _ = (2 ^ Nat.log 2 s) ^ t := by rw [mul_comm, pow_mul]
    _ ≤ s ^ t := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) t

end Finset
