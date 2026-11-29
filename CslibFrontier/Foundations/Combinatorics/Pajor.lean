/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pajor's Lemma and Sauer-Shelah Bounds on the Boolean Cube

For any finite set `Z ⊆ {0, 1}^n`, `Shatters Z A` holds when every subset `S ⊆ A` is realized as
`{i ∈ A | z i = true}` for some `z ∈ Z`. Pajor's lemma (`card_le_card_shatters`) shows that `Z`
shatters at least `Z.card` subsets of `Fin n`. Consequently, if `Z` shatters no `k`-element
subset, then `Z.card ≤ ∑ i ∈ Finset.range k, n.choose i`
(`card_le_sum_range_choose_of_not_shatters`).
Combined with the binomial generating bound `sum_range_choose_div_two_pow_le`, partial sums up to
`n / 4` satisfy `(∑ i ∈ Finset.range (n / 4), (n.choose i : ℝ)) / 2 ^ n ≤ (81 / 128) ^ (n / 4)`.

## Main definitions

* `Cslib.Combinatorics.Shatters`: shattering predicate on `BitString n`.
* `Cslib.Combinatorics.shatteredSets`: the finite set of subsets of `Fin n` shattered by `Z`.

## Main results

* `Cslib.Combinatorics.card_le_card_shatters`: Pajor's lemma on `{0, 1}^n`.
* `Cslib.Combinatorics.card_le_sum_range_choose_of_not_shatters`: Sauer-Shelah bound on
  `{0, 1}^n`.
* `Cslib.Combinatorics.sum_range_choose_div_two_pow_le`: quarter-binomial tail bound.
-/

@[expose] public section

namespace Cslib.Combinatorics

open Cslib Finset

/-- A subset `Z : Finset (BitString n)` shatters `A : Finset (Fin n)` if every subset `S ⊆ A`
is realized as `{i ∈ A | z i = true}` for some `z ∈ Z`. -/
def Shatters {n : ℕ} (Z : Finset (BitString n)) (A : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S ⊆ A → ∃ z ∈ Z, (Finset.univ.filter fun i => i ∈ A ∧ z i = true) = S

/-- The finite set of subsets of `Fin n` shattered by `Z`. -/
noncomputable def shatteredSets (n : ℕ) (Z : Finset (BitString n)) : Finset (Finset (Fin n)) :=
  letI := Classical.decPred (Shatters Z)
  Finset.univ.filter fun A : Finset (Fin n) => Shatters Z A

/-- **Pajor's Lemma**: every finite set `Z ⊆ {0, 1}^n` shatters at least `Z.card` subsets
of `Fin n`. -/
theorem card_le_card_shatters :
    ∀ (n : ℕ) (Z : Finset (BitString n)),
      Z.card ≤ (shatteredSets n Z).card
  | 0, Z => by
    classical
    by_cases hne : Z.Nonempty
    · have h1 : Z.card ≤ 1 := (Finset.card_le_univ Z).trans_eq (by simp)
      have hsh : Shatters Z (∅ : Finset (Fin 0)) := fun S _ =>
        let ⟨z, hz⟩ := hne; ⟨z, hz, Subsingleton.elim _ _⟩
      have hmem : (∅ : Finset (Fin 0)) ∈ shatteredSets 0 Z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsh⟩
      exact h1.trans (Finset.card_pos.mpr ⟨∅, hmem⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  | n + 1, Z => by
    classical
    let Zf := Z.filter fun z => z 0 = false
    let Zt := Z.filter fun z => z 0 = true
    let Z₀ : Finset (BitString n) := Zf.image Fin.tail
    let Z₁ : Finset (BitString n) := Zt.image Fin.tail
    have hZ₀_card : Z₀.card = Zf.card := Finset.card_image_of_injOn fun x hx y hy hxy =>
      funext (Fin.cases (by
        rw [(Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2,
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2]) (fun j => congrFun hxy j))
    have hZ₁_card : Z₁.card = Zt.card := Finset.card_image_of_injOn fun x hx y hy hxy =>
      funext (Fin.cases (by
        rw [(Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2,
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2]) (fun j => congrFun hxy j))
    have hpart : Zf.card + Zt.card = Z.card := by
      have hdisj : Disjoint Zf Zt :=
        Finset.disjoint_filter.mpr fun z _ h0 h1 => by rw [h0] at h1; exact Bool.false_ne_true h1
      have hunion : Zf ∪ Zt = Z := by
        ext z; simp only [Zf, Zt, Finset.mem_union, Finset.mem_filter]; cases z 0 <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsplit_card : Z.card = Z₀.card + Z₁.card := by omega
    have ih₀ := card_le_card_shatters n Z₀
    have ih₁ := card_le_card_shatters n Z₁
    let Sh₀ := shatteredSets n Z₀
    let Sh₁ := shatteredSets n Z₁
    let ShZ := shatteredSets (n + 1) Z
    have hmem_sh : ∀ {m} {W : Finset (BitString m)} {B : Finset (Fin m)},
        B ∈ shatteredSets m W ↔ Shatters W B := fun {m W B} => by simp [shatteredSets]
    let lift (B : Finset (Fin n)) : Finset (Fin (n + 1)) := B.image Fin.succ
    let lift0 (B : Finset (Fin n)) : Finset (Fin (n + 1)) := insert 0 (lift B)
    have hlift_inj : Function.Injective lift := fun B₁ B₂ h => by
      ext j; simpa [lift, Fin.succ_inj] using (by rw [h] : Fin.succ j ∈ lift B₁ ↔
        Fin.succ j ∈ lift B₂)
    have hlift0_inj : Function.Injective lift0 := fun B₁ B₂ h => by
      ext j
      simpa [lift0, lift, Fin.succ_ne_zero, Fin.succ_inj] using
        (by rw [h] : Fin.succ j ∈ lift0 B₁ ↔ Fin.succ j ∈ lift0 B₂)
    have h_disj : Disjoint ((Sh₀ ∪ Sh₁).image lift) ((Sh₀ ∩ Sh₁).image lift0) := by
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.mp hA1 with ⟨B₁, _, rfl⟩
      rcases Finset.mem_image.mp hA2 with ⟨B₂, _, hB⟩
      have h0mem : (0 : Fin (n + 1)) ∈ lift B₁ := by rw [← hB]; exact Finset.mem_insert_self _ _
      simp [lift, Fin.succ_ne_zero] at h0mem
    have hsub1 : (Sh₀ ∪ Sh₁).image lift ⊆ ShZ := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      rw [hmem_sh]
      intro S hS
      let S' : Finset (Fin n) := Finset.univ.filter fun j => Fin.succ j ∈ S
      have hS'B : S' ⊆ B := by
        intro j hj
        rcases Finset.mem_image.mp (hS (Finset.mem_filter.mp hj).2) with ⟨j', hj', hjj'⟩
        exact Fin.succ_injective _ hjj' ▸ hj'
      have hz_ex : ∃ z ∈ Z, (Finset.univ.filter fun j : Fin n => j ∈ B ∧ z j.succ = true) = S' := by
        rcases Finset.mem_union.mp hB with hB0 | hB1
        · obtain ⟨w, hw, hweq⟩ := (hmem_sh.mp hB0) S' hS'B
          rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
          exact ⟨z, (Finset.mem_filter.mp hz).1, hweq⟩
        · obtain ⟨w, hw, hweq⟩ := (hmem_sh.mp hB1) S' hS'B
          rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
          exact ⟨z, (Finset.mem_filter.mp hz).1, hweq⟩
      obtain ⟨z, hzZ, hzeq⟩ := hz_ex
      refine ⟨z, hzZ, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h0l : ¬ (0 : Fin (n + 1)) ∈ lift B := by simp [lift, Fin.succ_ne_zero]
        have h0s : ¬ (0 : Fin (n + 1)) ∈ S := fun h0 => h0l (hS h0)
        simp [h0l, h0s]
      · have hjmem : j ∈ S' ↔ (j ∈ B ∧ z j.succ = true) := by
          rw [← hzeq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift, Finset.mem_image,
          Fin.succ_inj, exists_eq_right]
        simpa [S'] using hjmem.symm
    have hsub2 : (Sh₀ ∩ Sh₁).image lift0 ⊆ ShZ := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
      rcases Finset.mem_inter.mp hB with ⟨hB0, hB1⟩
      rw [hmem_sh]
      intro S hS
      let S' : Finset (Fin n) := Finset.univ.filter fun j => Fin.succ j ∈ S
      have hS'B : S' ⊆ B := fun j hj => by
        have hjm := hS (Finset.mem_filter.mp hj).2
        simp only [lift0, Finset.mem_insert, Fin.succ_ne_zero, false_or, lift,
          Finset.mem_image, Fin.succ_inj, exists_eq_right] at hjm
        exact hjm
      by_cases h0S : (0 : Fin (n + 1)) ∈ S
      · obtain ⟨w, hw, hweq⟩ := (hmem_sh.mp hB1) S' hS'B
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        refine ⟨z, (Finset.mem_filter.mp hz).1, ?_⟩
        ext i
        refine Fin.cases (by simp [lift0, h0S, (Finset.mem_filter.mp hz).2]) (fun j => ?_) i
        have hjmem : j ∈ S' ↔ (j ∈ B ∧ z j.succ = true) := by
          rw [← hweq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift0, Finset.mem_insert,
          Fin.succ_ne_zero, false_or, lift, Finset.mem_image, Fin.succ_inj, exists_eq_right]
        simpa [S'] using hjmem.symm
      · obtain ⟨w, hw, hweq⟩ := (hmem_sh.mp hB0) S' hS'B
        rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
        refine ⟨z, (Finset.mem_filter.mp hz).1, ?_⟩
        ext i
        refine Fin.cases (by simp [lift0, h0S, (Finset.mem_filter.mp hz).2]) (fun j => ?_) i
        have hjmem : j ∈ S' ↔ (j ∈ B ∧ z j.succ = true) := by
          rw [← hweq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift0, Finset.mem_insert,
          Fin.succ_ne_zero, false_or, lift, Finset.mem_image, Fin.succ_inj, exists_eq_right]
        simpa [S'] using hjmem.symm
    have hcard_union : ((Sh₀ ∪ Sh₁).image lift ∪ (Sh₀ ∩ Sh₁).image lift0).card ≤ ShZ.card :=
      Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint h_disj, Finset.card_image_of_injective _ hlift_inj,
      Finset.card_image_of_injective _ hlift0_inj, Finset.card_union_add_card_inter] at hcard_union
    exact hsplit_card.le.trans ((Nat.add_le_add ih₀ ih₁).trans hcard_union)

/-- **Sauer-Shelah bound on the Boolean cube**: if `Z : Finset (BitString n)` shatters no
`k`-element subset of `Fin n`, then `Z.card ≤ ∑ i ∈ Finset.range k, Nat.choose n i`. -/
theorem card_le_sum_range_choose_of_not_shatters {n k : ℕ}
    (Z : Finset (BitString n)) (hno : ∀ A : Finset (Fin n), A.card = k → ¬ Shatters Z A) :
    Z.card ≤ ∑ i ∈ Finset.range k, Nat.choose n i := by
  classical
  have hP := card_le_card_shatters n Z
  let Sh := shatteredSets n Z
  have hsub : Sh ⊆ Finset.univ.filter fun A : Finset (Fin n) => A.card < k := by
    intro A hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hk_le : k ≤ A.card := Nat.le_of_not_lt hge
    obtain ⟨B, hBA, hBk⟩ := Finset.exists_subset_card_eq hk_le
    have hShA : Shatters Z A := by simpa [Sh, shatteredSets] using hA
    have hShB : Shatters Z B := by
      intro S hS
      obtain ⟨z, hz, heq⟩ := hShA S (hS.trans hBA)
      refine ⟨z, hz, ?_⟩
      ext i
      constructor
      · intro hi
        rcases Finset.mem_filter.mp hi with ⟨_, hiB, hzi⟩
        rw [← heq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBA hiB, hzi⟩
      · intro hi
        have hiS : i ∈ S := hi
        have hiB : i ∈ B := hS hiS
        have hiflt : i ∈ Finset.univ.filter fun j => j ∈ A ∧ z j = true := heq.symm ▸ hiS
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiB, (Finset.mem_filter.mp hiflt).2.2⟩
    exact hno B hBk hShB
  have hle : Sh.card ≤ (Finset.univ.filter fun A : Finset (Fin n) => A.card < k).card :=
    Finset.card_le_card hsub
  have hbi : (Finset.univ.filter fun A : Finset (Fin n) => A.card < k).card =
      ∑ i ∈ Finset.range k, Nat.choose n i := by
    have hdisj : (Finset.univ.filter fun A : Finset (Fin n) => A.card < k) =
        (Finset.range k).biUnion (fun i => (Finset.univ : Finset (Fin n)).powersetCard i) := by
      ext A
      simp [Finset.mem_powersetCard]
    rw [hdisj, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro A hAi hAj
      rw [Finset.mem_powersetCard] at hAi hAj
      exact hij (hAi.2.symm.trans hAj.2)
  exact hP.trans (hle.trans hbi.le)

/-- Quarter-binomial tail bound: `(∑ i ∈ Finset.range (n / 4), (n.choose i : ℝ)) / 2 ^ n ≤
(81 / 128) ^ (n / 4)`. -/
theorem sum_range_choose_div_two_pow_le (n : ℕ) :
    (∑ i ∈ Finset.range (n / 4), (n.choose i : ℝ)) / (2 : ℝ) ^ n ≤
      (81 / 128 : ℝ) ^ (n / 4) := by
  let k := n / 4
  have hpow : (3 / 2 : ℝ) ^ n = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (1 / 2 : ℝ) ^ i := by
    have h1 := add_pow (1 / 2 : ℝ) (1 : ℝ) n
    have hadd : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [hadd] at h1
    simp only [one_pow, mul_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have hsub : k ≤ n + 1 := by dsimp [k]; omega
  have htail : (1 / 2 : ℝ) ^ k * ∑ i ∈ Finset.range k, (n.choose i : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
    rw [hpow, Finset.mul_sum]
    have hsum_le : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ k * (n.choose i : ℝ) ≤
        ∑ i ∈ Finset.range k, (n.choose i : ℝ) * (1 / 2 : ℝ) ^ i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hik : i ≤ k := (Finset.mem_range.mp hi).le
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hik
    have hrange_le : ∑ i ∈ Finset.range k, (n.choose i : ℝ) * (1 / 2 : ℝ) ^ i ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (1 / 2 : ℝ) ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub) fun _ _ _ => by positivity
    exact hsum_le.trans hrange_le
  have hdiv : (∑ i ∈ Finset.range k, (n.choose i : ℝ)) / (2 : ℝ) ^ n ≤
      (3 / 4 : ℝ) ^ n * (2 : ℝ) ^ k := by
    have hcancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have hsum_le : ∑ i ∈ Finset.range k, (n.choose i : ℝ) ≤ (2 : ℝ) ^ k * (3 / 2 : ℝ) ^ n := by
      calc
        ∑ i ∈ Finset.range k, (n.choose i : ℝ)
            = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) * ∑ i ∈ Finset.range k, (n.choose i : ℝ) := by
          rw [hcancel, one_mul]
        _ = (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * ∑ i ∈ Finset.range k, (n.choose i : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ k * (3 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left htail (by positivity)
    calc
      (∑ i ∈ Finset.range k, (n.choose i : ℝ)) / (2 : ℝ) ^ n
          ≤ ((2 : ℝ) ^ k * (3 / 2 : ℝ) ^ n) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = ((3 / 2 : ℝ) ^ n / (2 : ℝ) ^ n) * (2 : ℝ) ^ k := by ring
      _ = ((3 / 2 : ℝ) / 2) ^ n * (2 : ℝ) ^ k := by rw [← div_pow]
      _ = (3 / 4 : ℝ) ^ n * (2 : ℝ) ^ k := by norm_num
  have h4k : 4 * k ≤ n := by dsimp [k]; omega
  have h34 : (3 / 4 : ℝ) ^ n ≤ (81 / 256 : ℝ) ^ k := by
    calc
      (3 / 4 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ (4 * k) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h4k
      _ = ((3 / 4 : ℝ) ^ 4) ^ k := by rw [pow_mul]
      _ = (81 / 256 : ℝ) ^ k := by norm_num
  calc
    (∑ i ∈ Finset.range k, (n.choose i : ℝ)) / (2 : ℝ) ^ n
        ≤ (3 / 4 : ℝ) ^ n * (2 : ℝ) ^ k := hdiv
    _ ≤ (81 / 256 : ℝ) ^ k * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h34 (by positivity)
    _ = ((81 / 256 : ℝ) * 2) ^ k := (mul_pow _ _ _).symm
    _ = (81 / 128 : ℝ) ^ k := by norm_num

end Cslib.Combinatorics
