module
-- upstream: candidate

public import CslibFrontier.Probability.Isolation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Strict Success Bound for the Isolation Lemma

Strengthens the Mulmuley–Vazirani–Vazirani isolation bound for positive integer weights in
`{1, ..., N}` (`N ≥ 2 |U|`, `N ≥ 1`): whenever two minimum-weight sets exist, they cannot be subsets
of each other, yielding at least two distinct ambiguous elements and therefore a success probability
at least `3 / 4` (strictly greater than `1 / 2`).
-/

public section

namespace Cslib.Probability

open Finset

private theorem exists_two_ambiguous_of_card_ne_one {U : Type*} {N : ℕ}
    (w : U → Fin N) {F : Finset (Finset U)} (hF : F.Nonempty)
    (h : (minWeightSets (fun x : Fin N => x.val + 1) w F).card ≠ 1) :
    ∃ i₁ i₂ : U, i₁ ≠ i₂ ∧
      Ambiguous (fun x : Fin N => x.val + 1) w F i₁ ∧
      Ambiguous (fun x : Fin N => x.val + 1) w F i₂ := by
  classical
  let val : Fin N → ℕ := fun x => x.val + 1
  obtain ⟨S, hS, T, hT, hST⟩ := one_lt_card.1
    (lt_of_le_of_ne (card_pos.2 (minWeightSets_nonempty val w hF)) (Ne.symm h))
  have hnot_sub1 : ¬S ⊆ T := by
    intro hsub
    have hssub : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hST⟩
    obtain ⟨j, hjT, hjS⟩ := Finset.exists_of_ssubset hssub
    have hle1 : setWeight val w S + val (w j) ≤ setWeight val w T := by
      rw [setWeight, setWeight, ← Finset.add_sum_erase _ _ hjT, add_comm (val (w j)) _]
      exact Nat.add_le_add_right
        (Finset.sum_le_sum_of_subset (Finset.subset_erase.mpr ⟨hsub, hjS⟩)) _
    have hT_min := (mem_minWeightSets.mp hT).2 S (mem_minWeightSets.mp hS).1
    have hpos : 0 < val (w j) := Nat.succ_pos _
    omega
  have hnot_sub2 : ¬T ⊆ S := by
    intro hsub
    have hssub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hST.symm⟩
    obtain ⟨j, hjS, hjT⟩ := Finset.exists_of_ssubset hssub
    have hle1 : setWeight val w T + val (w j) ≤ setWeight val w S := by
      rw [setWeight, setWeight, ← Finset.add_sum_erase _ _ hjS, add_comm (val (w j)) _]
      exact Nat.add_le_add_right
        (Finset.sum_le_sum_of_subset (Finset.subset_erase.mpr ⟨hsub, hjT⟩)) _
    have hS_min := (mem_minWeightSets.mp hS).2 T (mem_minWeightSets.mp hT).1
    have hpos : 0 < val (w j) := Nat.succ_pos _
    omega
  obtain ⟨i₁, hi₁S, hi₁T⟩ := Finset.not_subset.mp hnot_sub1
  obtain ⟨i₂, hi₂T, hi₂S⟩ := Finset.not_subset.mp hnot_sub2
  exact ⟨i₁, i₂, fun heq => hi₁T (heq ▸ hi₂T), ⟨⟨S, hS, hi₁S⟩, T, hT, hi₁T⟩,
    ⟨T, hT, hi₂T⟩, S, hS, hi₂S⟩

private theorem card_ambiguous_mul_le_fin {U : Type*} [Fintype U] [DecidableEq U]
    {N : ℕ} (F : Finset (Finset U)) (i : U) :
    (@Finset.filter (U → Fin N) (fun w => Ambiguous (fun x : Fin N => x.val + 1) w F i)
        (fun _ => Classical.propDecidable _) univ).card * N ≤
      Fintype.card (U → Fin N) := by
  classical
  let val : Fin N → ℕ := fun x => x.val + 1
  have hval : Function.Injective val := fun x y h => Fin.ext (by simpa [val] using h)
  calc (univ.filter fun w : U → Fin N => Ambiguous val w F i).card * N
      = ((univ.filter fun w : U → Fin N => Ambiguous val w F i) ×ˢ
          (univ : Finset (Fin N))).card := by
        rw [card_product, card_univ, Fintype.card_fin]
    _ ≤ (univ : Finset (U → Fin N)).card := by
        refine card_le_card_of_injOn (fun p => Function.update p.1 i p.2) (fun _ _ => mem_univ _) ?_
        rintro ⟨w, x⟩ hwx ⟨w', x'⟩ hwx' heq
        simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
          coe_univ, Set.mem_univ, and_true] at hwx hwx'
        have hw : ∀ j, j ≠ i → w j = w' j := fun j hj => by
          simpa [Function.update_of_ne hj] using congrFun heq j
        refine Prod.ext (funext fun j => ?_) (by simpa using congrFun heq i)
        rcases eq_or_ne j i with rfl | hj
        · exact hval (val_eq_of_ambiguous hw hwx hwx')
        · exact hw j hj
    _ = Fintype.card (U → Fin N) := card_univ

private theorem card_bad_mul_four_le {U : Type*} [Fintype U] [DecidableEq U]
    {N : ℕ} [NeZero N] (hN : 2 * Fintype.card U ≤ N) {F : Finset (Finset U)} (hF : F.Nonempty) :
    4 * (univ.filter fun w : U → Fin N =>
      ¬(minWeightSets (fun x : Fin N => x.val + 1) w F).card = 1).card ≤
        Fintype.card (U → Fin N) := by
  classical
  let val : Fin N → ℕ := fun x => x.val + 1
  let bad : Finset (U → Fin N) := univ.filter fun w => ¬(minWeightSets val w F).card = 1
  let ambig : U → Finset (U → Fin N) := fun i => univ.filter fun w => Ambiguous val w F i
  let pairs : Finset ((U → Fin N) × U) :=
    univ.filter fun p => p.1 ∈ bad ∧ Ambiguous val p.1 F p.2
  have hbad_ge : 2 * bad.card ≤ pairs.card := by
    have hsub : ∀ w ∈ bad, 2 ≤ (univ.filter fun i : U => Ambiguous val w F i).card := by
      intro w hw
      obtain ⟨i₁, i₂, hne, ha₁, ha₂⟩ :=
        exists_two_ambiguous_of_card_ne_one w hF (mem_filter.mp hw).2
      have hpair_sub : ({i₁, i₂} : Finset U) ⊆ univ.filter fun i => Ambiguous val w F i := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      simpa [Finset.card_pair hne] using Finset.card_le_card hpair_sub
    have hcard_pairs : pairs.card =
        ∑ w ∈ bad, (univ.filter fun i : U => Ambiguous val w F i).card := by
      have heq : pairs = (bad.sigma fun w => univ.filter fun i : U => Ambiguous val w F i).map
          ⟨fun p => (p.1, p.2), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by cases h; rfl⟩ := by
        ext ⟨w, i⟩
        simp only [pairs, bad, mem_filter, mem_univ, true_and, mem_map, mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨hw, ha⟩; exact ⟨w, i, ⟨hw, ha⟩, rfl⟩
        · rintro ⟨w', i', ⟨hw, ha⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨hw, ha⟩
      rw [heq, Finset.card_map, Finset.card_sigma]
    rw [hcard_pairs]
    calc 2 * bad.card = ∑ _w ∈ bad, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ bad, (univ.filter fun i : U => Ambiguous val w F i).card :=
          Finset.sum_le_sum fun w hw => hsub w hw
  have hpairs_le : pairs.card ≤ ∑ i : U, (ambig i).card := by
    have heq : pairs = ((univ : Finset U).sigma fun i => ambig i).map
        ⟨fun p => (p.2, p.1), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by cases h; rfl⟩ := by
      ext ⟨w, i⟩
      simp only [pairs, ambig, mem_filter, mem_univ, true_and, mem_map, mem_sigma, Sigma.exists]
      constructor
      · rintro ⟨_, ha⟩; exact ⟨i, w, ha, rfl⟩
      · rintro ⟨i', w', ha, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨?_, ha⟩
        by_contra h1
        have h1' : (minWeightSets val w' F).card = 1 := by simpa [bad] using h1
        obtain ⟨S, hS, hiS⟩ := ha.1
        obtain ⟨T, hT, hiT⟩ := ha.2
        obtain ⟨M, hM⟩ := Finset.card_eq_one.mp h1'
        rw [hM, mem_singleton] at hS hT
        exact hiT (hT ▸ hS ▸ hiS)
    rw [heq, Finset.card_map, Finset.card_sigma]
  have hbad_le : 2 * bad.card * N ≤ Fintype.card U * Fintype.card (U → Fin N) := by
    calc 2 * bad.card * N
        ≤ pairs.card * N := Nat.mul_le_mul_right N hbad_ge
      _ ≤ (∑ i : U, (ambig i).card) * N := Nat.mul_le_mul_right N hpairs_le
      _ = ∑ i : U, (ambig i).card * N := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : U, Fintype.card (U → Fin N) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa [ambig] using card_ambiguous_mul_le_fin F i
      _ = Fintype.card U * Fintype.card (U → Fin N) := by simp
  rcases Nat.eq_zero_or_pos (Fintype.card U) with h0 | hU_pos
  · rw [h0, zero_mul] at hbad_le
    have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hbad0 : bad.card = 0 := by nlinarith
    change 4 * bad.card ≤ _
    rw [hbad0]
    exact Nat.zero_le _
  · have hmul : 4 * bad.card * Fintype.card U ≤ Fintype.card (U → Fin N) * Fintype.card U :=
      calc 4 * bad.card * Fintype.card U
          = (2 * bad.card) * (2 * Fintype.card U) := by ring
        _ ≤ (2 * bad.card) * N := Nat.mul_le_mul_left _ hN
        _ = 2 * bad.card * N := by ring
        _ ≤ Fintype.card U * Fintype.card (U → Fin N) := hbad_le
        _ = Fintype.card (U → Fin N) * Fintype.card U := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul hU_pos

private theorem dens_le_one_fourth_of_mul_four_le {α : Type*} [Fintype α] [Nonempty α]
    (s : Finset α) (h : 4 * s.card ≤ Fintype.card α) : dens s ≤ 1 / 4 := by
  have hcard_pos : (0 : ℚ≥0) < (Fintype.card α : ℚ≥0) := Nat.cast_pos.mpr Fintype.card_pos
  rw [dens, div_le_div_iff₀ hcard_pos (by norm_num : (0 : ℚ≥0) < 4)]
  exact_mod_cast (by omega : s.card * 4 ≤ 1 * Fintype.card α)

/-- With independent uniform weights in `1, ..., N` for `N ≥ 2 |U|` and `N ≥ 1`, any nonempty
family `F` of subsets of `U` has a unique minimum-weight set with probability at least `3 / 4`. -/
theorem three_fourth_le_dens_minWeightSets_card_eq_one {U : Type*} [Fintype U] [DecidableEq U]
    {N : ℕ} [NeZero N] (hN : 2 * Fintype.card U ≤ N) {F : Finset (Finset U)} (hF : F.Nonempty) :
    3 / 4 ≤ dens (univ.filter fun w : U → Fin N =>
      (minWeightSets (fun x : Fin N => x.val + 1) w F).card = 1) := by
  classical
  have hsplit := dens_filter_add_dens_filter_not_eq_dens (s := (univ : Finset (U → Fin N)))
    fun w => (minWeightSets (fun x : Fin N => x.val + 1) w F).card = 1
  rw [dens_univ] at hsplit
  calc (3 : ℚ≥0) / 4 = 1 - 1 / 4 := eq_tsub_of_add_eq (by norm_num)
    _ ≤ 1 - dens (univ.filter fun w : U → Fin N =>
        ¬(minWeightSets (fun x : Fin N => x.val + 1) w F).card = 1) :=
        tsub_le_tsub_left (dens_le_one_fourth_of_mul_four_le _ (card_bad_mul_four_le hN hF)) 1
    _ = dens (univ.filter fun w : U → Fin N =>
        (minWeightSets (fun x : Fin N => x.val + 1) w F).card = 1) := by
        rw [← hsplit, add_tsub_cancel_right]

/-- Strict Mulmuley–Vazirani–Vazirani isolation bound: with independent uniform weights in
`1, ..., N` for `N ≥ 2 |U|` and `N ≥ 1`, a nonempty family `F` has a unique minimum-weight set with
probability strictly greater than `1 / 2`. -/
theorem half_lt_dens_minWeightSets_card_eq_one {U : Type*} [Fintype U] [DecidableEq U]
    {N : ℕ} [NeZero N] (hN : 2 * Fintype.card U ≤ N) {F : Finset (Finset U)} (hF : F.Nonempty) :
    1 / 2 < dens (univ.filter fun w : U → Fin N =>
      (minWeightSets (fun x : Fin N => x.val + 1) w F).card = 1) :=
  lt_of_lt_of_le (by norm_num : (1 : ℚ≥0) / 2 < 3 / 4)
    (three_fourth_le_dens_minWeightSets_card_eq_one hN hF)

end Cslib.Probability
