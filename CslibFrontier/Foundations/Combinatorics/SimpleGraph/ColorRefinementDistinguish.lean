/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate (CslibFrontier,
-- `CslibFrontier/Foundations/Combinatorics/SimpleGraph/ColorRefinementDistinguish.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ColorRefinementIteration
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card

/-!
# Distinguishability Iteration Bounds for Color Refinement

This module proves sharp upper bounds on the number of rounds needed by the color refinement
(1-dimensional Weisfeiler–Leman) algorithm to distinguish two non-equivalent finite simple graphs:

1. **Long-refinement rigidity**: if `G` is a long-refinement graph of order `n ≥ 3` and `H` shares
   its uncolored round-`(n - 2)` color histogram with `G`, then `G` and `H` are isomorphic. In
   particular, for `n ≥ 3`, no pair of graphs `G, H` with `|W| ≤ |V| = n`, at least one of which
   is a long-refinement graph, is first distinguished by color refinement in round `n - 1`.
2. **Kiefer–McKay general distinguishability bound**: for any nonempty finite graph `G` of order
   `n` and any finite graph `H`, if `G` and `H` share their uncolored round-`(n - 1)` color
   histogram, then they share their uncolored color histogram in every round `m : ℕ`.

## Main results

* `CslibFrontier.SimpleGraph.nonempty_iso_of_isLongRefinement_of_colorHistogram_eq`: round-`(n - 2)`
  color-histogram agreement with a long-refinement graph of order `n ≥ 3` forces graph isomorphism.
* `CslibFrontier.SimpleGraph.colorHistogram_eq_of_isLongRefinement_of_card_sub_two_eq`: round-`(n -
  2)`
  agreement when `G` or `H` is a long-refinement graph of order `n ≥ 3` implies agreement in all
  rounds.
* `CslibFrontier.SimpleGraph.not_first_distinguished_at_pred_card_of_isLongRefinement`: no pair `G,
  H`
  with `|W| ≤ |V| = n ≥ 3` containing a long-refinement graph is first distinguished in round
  `n - 1`.
* `CslibFrontier.SimpleGraph.colorHistogram_const_eq_of_pred_card_eq`: round-`(n - 1)` uncolored
  histogram agreement implies agreement in every round.

## Tags

color refinement, Weisfeiler-Leman, graph isomorphism, distinguishability, long-refinement graph
-/

public section

open Finset Cslib.SetPartition

namespace CslibFrontier.SimpleGraph

section Distinguishability

variable {V W : Type*}

private lemma blocks_ker_eq_card_img [Fintype V] {α : Type*} [DecidableEq α] (f : V → α) :
    blocks (Setoid.ker f) = (univ.image f).card := by
  rw [blocks_ker, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]

private lemma card_neighbor_filter_single {U : Type*} [DecidableEq U]
    (K : _root_.SimpleGraph U) [DecidableRel K.Adj] [K.LocallyFinite] (u v : U) :
    ((K.neighborFinset u).filter (· = v)).card = if K.Adj u v then 1 else 0 := by
  split_ifs with h
  · have heq : (K.neighborFinset u).filter (· = v) = {v} := by
      ext x
      simp only [mem_filter, _root_.SimpleGraph.mem_neighborFinset, mem_singleton]
      exact ⟨And.right, fun hx ↦ ⟨hx ▸ h, hx⟩⟩
    rw [heq, card_singleton]
  · have heq : (K.neighborFinset u).filter (· = v) = ∅ := by
      ext x
      simp only [mem_filter, _root_.SimpleGraph.mem_neighborFinset, notMem_empty, iff_false,
        not_and]
      rintro hux rfl
      exact h hux
    rw [heq, card_empty]

private lemma card_neighbor_filter_pair {U : Type*} [DecidableEq U]
    (K : _root_.SimpleGraph U) [DecidableRel K.Adj] [K.LocallyFinite] (x a b : U) (hab : a ≠ b) :
    ((K.neighborFinset x).filter (· ∈ ({a, b} : Finset U))).card =
      (if K.Adj x a then 1 else 0) + (if K.Adj x b then 1 else 0) := by
  rw [← card_neighbor_filter_single K x a, ← card_neighbor_filter_single K x b,
    ← card_union_of_disjoint]
  · congr 1; ext z; simp [and_or_left]
  · exact disjoint_left.2 fun z h1 h2 ↦ hab ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)

private lemma card_neighbor_filter_eq_of_succ_eq
    {G : _root_.SimpleGraph V} [G.LocallyFinite] {H : _root_.SimpleGraph W} [H.LocallyFinite]
    {k : ℕ} {v : V} {w : W}
    (h : G.refinementColoring (fun _ ↦ ()) (k + 1) v =
      H.refinementColoring (fun _ ↦ ()) (k + 1) w)
    (c : _root_.SimpleGraph.RefinementColor Unit k) :
    ((G.neighborFinset v).filter (G.refinementColoring (fun _ ↦ ()) k · = c)).card =
      ((H.neighborFinset w).filter (H.refinementColoring (fun _ ↦ ()) k · = c)).card := by
  have hsG := _root_.SimpleGraph.refinementColoring_succ (G := G) (χ₀ := fun _ ↦ ()) k
  have hsH := _root_.SimpleGraph.refinementColoring_succ (G := H) (χ₀ := fun _ ↦ ()) k
  have h' : G.refineColoring (G.refinementColoring (fun _ ↦ ()) k) v =
      H.refineColoring (H.refinementColoring (fun _ ↦ ()) k) w := by
    rwa [congrFun hsG v, congrFun hsH w] at h
  rw [_root_.SimpleGraph.refineColoring_eq_refineColoring_iff] at h'
  have hc := congrArg (Multiset.count c) h'.2
  rw [Multiset.count_map, Multiset.count_map] at hc
  rw [Finset.card_def, Finset.card_def, Finset.filter_val, Finset.filter_val]
  rw [Multiset.filter_congr (s := (G.neighborFinset v).val) (fun _ _ ↦ eq_comm),
    Multiset.filter_congr (s := (H.neighborFinset w).val) (fun _ _ ↦ eq_comm)] at hc
  exact hc

private lemma exists_unique_pair_on_finset [DecidableEq V] {α : Type*} [DecidableEq α]
    (S : Finset V) (hcard : 2 ≤ S.card) (f : V → α) (himg : (S.image f).card = S.card - 1) :
    ∃ c₀ ∈ S.image f, ∃ u₁ u₂ : V, u₁ ≠ u₂ ∧ S.filter (f · = c₀) = {u₁, u₂} ∧
      ∀ v ∈ S, f v ≠ c₀ → S.filter (f · = f v) = {v} := by
  have hpos : ∀ c ∈ S.image f, 1 ≤ (S.filter (f · = c)).card := by
    intro c hc; obtain ⟨v, hv, rfl⟩ := mem_image.1 hc
    exact card_pos.2 ⟨v, mem_filter.2 ⟨hv, rfl⟩⟩
  have hsum : ∑ c ∈ S.image f, ((S.filter (f · = c)).card - 1) = 1 := by
    have htot := (card_eq_sum_card_image f S).symm
    have hadd : ∑ c ∈ S.image f, (((S.filter (f · = c)).card - 1) + 1) = S.card := by
      rw [← htot]; exact sum_congr rfl fun c hc ↦ Nat.sub_add_cancel (hpos c hc)
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, himg] at hadd
    omega
  obtain ⟨c₀, hc₀, hc₀_pos⟩ : ∃ c₀ ∈ S.image f, 0 < (S.filter (f · = c₀)).card - 1 := by
    by_contra hall; push Not at hall
    have := sum_eq_zero (s := S.image f) fun c hc ↦ Nat.eq_zero_of_le_zero (hall c hc)
    omega
  have hother : ∀ c ∈ S.image f, c ≠ c₀ → (S.filter (f · = c)).card = 1 := by
    intro c hc hne
    have hsub : ({c₀, c} : Finset α) ⊆ S.image f := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx'
      · exact hc₀
      · exact mem_singleton.1 hx' ▸ hc
    have hle : ∑ x ∈ ({c₀, c} : Finset α), ((S.filter (f · = x)).card - 1) ≤
        ∑ x ∈ S.image f, ((S.filter (f · = x)).card - 1) := by
      have := sum_sdiff (f := fun x ↦ (S.filter (f · = x)).card - 1) hsub
      omega
    rw [sum_pair hne.symm] at hle
    have := hpos c hc; omega
  have hc₀_card : (S.filter (f · = c₀)).card = 2 := by
    rw [← sum_erase_add _ _ hc₀] at hsum
    have hz : ∑ x ∈ (S.image f).erase c₀, ((S.filter (f · = x)).card - 1) = 0 :=
      sum_eq_zero fun x hx ↦ by rw [hother x (mem_of_mem_erase hx) (mem_erase.1 hx).1]; rfl
    omega
  obtain ⟨u₁, u₂, hne, hpair⟩ := card_eq_two.1 hc₀_card
  refine ⟨c₀, hc₀, u₁, u₂, hne, hpair, fun v hv hfv ↦ ?_⟩
  obtain ⟨z, hz⟩ := card_eq_one.1 (hother (f v) (mem_image.2 ⟨v, hv, rfl⟩) hfv)
  have hvm : v ∈ S.filter (f · = f v) := mem_filter.2 ⟨hv, rfl⟩
  have hvz : v = z := mem_singleton.1 (hz ▸ hvm)
  exact hvz.symm ▸ hz

private lemma bool_2x2_match (g11 g12 g21 g22 h11 h12 h21 h22 : Bool)
    (c1 : g11.toNat + g21.toNat = h11.toNat + h21.toNat)
    (c2 : g12.toNat + g22.toNat = h12.toNat + h22.toNat)
    (r1 : g11.toNat + g12.toNat = h11.toNat + h12.toNat)
    (r2 : g21.toNat + g22.toNat = h21.toNat + h22.toNat)
    (r3 : g11.toNat + g12.toNat = h21.toNat + h22.toNat) :
    (g11 = h11 ∧ g12 = h12 ∧ g21 = h21 ∧ g22 = h22) ∨
      (g11 = h21 ∧ g12 = h22 ∧ g21 = h11 ∧ g22 = h12) := by
  cases g11 <;> cases g21 <;> cases h11 <;> cases h21
  all_goals simp only [Bool.toNat_false, Bool.toNat_true] at c1 r1 r2 r3
  all_goals try omega
  all_goals
    cases g12 <;> cases g22 <;> cases h12 <;> cases h22
    all_goals simp_all

private lemma iff_of_ite_one_zero_eq {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then 1 else 0) = (if Q then 1 else 0)) : P ↔ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq] at h ⊢

variable [Fintype V] [Fintype W]

/-- If `G` is a long-refinement graph of order `n ≥ 3` and `H` agrees with `G` in its uncolored
round-`(n - 2)` color histogram, then `G` and `H` are isomorphic. -/
theorem nonempty_iso_of_isLongRefinement_of_colorHistogram_eq
    {G : _root_.SimpleGraph V} [G.LocallyFinite] {H : _root_.SimpleGraph W} [H.LocallyFinite]
    (hcard : 3 ≤ Fintype.card V) (hG : IsLongRefinement G)
    (hhist : G.colorHistogram (fun _ ↦ ()) (Fintype.card V - 2) =
      H.colorHistogram (fun _ ↦ ()) (Fintype.card V - 2)) :
    Nonempty (G ≃g H) := by
  classical
  have hn4 : 4 ≤ Fintype.card V := by
    by_contra hlt; exact not_isLongRefinement_of_card_eq_three (by omega) hG
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card V = k + 3 := ⟨Fintype.card V - 3, by omega⟩
  have hsub2 : Fintype.card V - 2 = k + 1 := by omega
  rw [hsub2] at hhist
  have hcardW : Fintype.card V = Fintype.card W :=
    (_root_.SimpleGraph.colorHistogram_zero_const_eq_iff ()).1
      (_root_.SimpleGraph.colorHistogram_eq_of_le (Nat.zero_le _) hhist)
  let χG := G.refinementColoring (fun _ ↦ ())
  let χH := H.refinementColoring (fun _ ↦ ())
  have hfiber_eq : ∀ {r : ℕ},
      G.colorHistogram (fun _ ↦ ()) r = H.colorHistogram (fun _ ↦ ()) r →
      ∀ c, (univ.filter (χG r · = c)).card = (univ.filter (χH r · = c)).card := by
    intro r hr c
    have hc := congrArg (Multiset.count c) hr
    rw [_root_.SimpleGraph.colorHistogram_eq, _root_.SimpleGraph.colorHistogram_eq,
      Multiset.count_map, Multiset.count_map] at hc
    rw [Finset.card_def, Finset.card_def, Finset.filter_val, Finset.filter_val]
    rw [Multiset.filter_congr (s := (univ : Finset V).val) (fun _ _ ↦ eq_comm),
      Multiset.filter_congr (s := (univ : Finset W).val) (fun _ _ ↦ eq_comm)] at hc
    exact hc
  have hfiber1 := hfiber_eq hhist
  have hfiberk := hfiber_eq (_root_.SimpleGraph.colorHistogram_eq_of_le (Nat.le_succ k) hhist)
  -- Unique pair `PG = {v₁, v₂}` at round `k + 1`.
  have himg1 : (univ.image (χG (k + 1))).card = (univ : Finset V).card - 1 := by
    rw [card_univ, ← blocks_ker_eq_card_img]
    have hb : blocks (Setoid.ker (χG (k + 1))) = k + 2 := hG.blocks_ker_eq (i := k + 1) (by omega)
    omega
  obtain ⟨c₀, _, v₁, v₂, hv12, hPG, hSG⟩ :=
    exists_unique_pair_on_finset univ (by rw [card_univ]; omega) (χG (k + 1)) himg1
  obtain ⟨w₁', w₂', hw12', hPH'⟩ := card_eq_two.1
    (by rw [← hfiber1 c₀, hPG, card_pair hv12] : (univ.filter (χH (k + 1) · = c₀)).card = 2)
  have hv1_c : χG (k + 1) v₁ = c₀ := (mem_filter.1 (by rw [hPG]; simp : v₁ ∈ _)).2
  have hv2_c : χG (k + 1) v₂ = c₀ := (mem_filter.1 (by rw [hPG]; simp : v₂ ∈ _)).2
  have hw1'_c : χH (k + 1) w₁' = c₀ := (mem_filter.1 (by rw [hPH']; simp : w₁' ∈ _)).2
  have hw2'_c : χH (k + 1) w₂' = c₀ := (mem_filter.1 (by rw [hPH']; simp : w₂' ∈ _)).2
  have hPG_iff : ∀ x : V, χG (k + 1) x = c₀ ↔ x ∈ ({v₁, v₂} : Finset V) := fun x ↦ by
    simpa [mem_filter] using Finset.ext_iff.1 hPG x
  have hSG_iff : ∀ v x : V, χG (k + 1) v ≠ c₀ → (χG (k + 1) x = χG (k + 1) v ↔ x = v) :=
    fun v x hv ↦ by simpa [mem_filter] using Finset.ext_iff.1 (hSG v (mem_univ v) hv) x
  have hPG_sub : ({v₁, v₂} : Finset V) ⊆ univ.filter (χG k · = χG k v₁) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and]
    rcases mem_insert.1 hx with rfl | hx2
    · rfl
    · rw [mem_singleton.1 hx2]
      exact _root_.SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ k) (hv2_c.trans hv1_c.symm)
  have himgk : (univ.image (χG k)).card = Fintype.card V - 2 := by
    rw [← blocks_ker_eq_card_img]
    have hb : blocks (Setoid.ker (χG k)) = k + 1 := hG.blocks_ker_eq (i := k) (by omega)
    omega
  -- Step 1: the round-`k` fiber of `v₁` is `{v₁, v₂}` (not a triple `{q, v₁, v₂}`).
  have hPG_k : univ.filter (χG k · = χG k v₁) = {v₁, v₂} := by
    by_contra hne_set
    have hgt : 2 < (univ.filter (χG k · = χG k v₁)).card := by
      rw [← card_pair hv12]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hPG_sub, Ne.symm hne_set⟩)
    have hpos : ∀ d ∈ univ.image (χG k), 1 ≤ (univ.filter (χG k · = d)).card := by
      intro d hd; obtain ⟨x, _, rfl⟩ := mem_image.1 hd; exact card_pos.2 ⟨x, by simp⟩
    have hsumk : ∑ d ∈ univ.image (χG k), ((univ.filter (χG k · = d)).card - 1) = 2 := by
      have htot : ∑ d ∈ univ.image (χG k), (univ.filter (χG k · = d)).card = Fintype.card V := by
        simpa [card_univ] using (card_eq_sum_card_image (χG k) univ).symm
      have hadd : ∑ d ∈ univ.image (χG k), (((univ.filter (χG k · = d)).card - 1) + 1) =
          Fintype.card V := by
        rw [← htot]; exact sum_congr rfl fun d hd ↦ Nat.sub_add_cancel (hpos d hd)
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, himgk] at hadd; omega
    have hd1m : χG k v₁ ∈ univ.image (χG k) := mem_image.2 ⟨v₁, mem_univ v₁, rfl⟩
    rw [← sum_erase_add _ _ hd1m] at hsumk
    have hcard3 : (univ.filter (χG k · = χG k v₁)).card = 3 := by omega
    have hrest1 : ∀ d ∈ (univ.image (χG k)).erase (χG k v₁),
        (univ.filter (χG k · = d)).card = 1 := by
      intro d hd
      have hz : ∑ x ∈ (univ.image (χG k)).erase (χG k v₁),
          ((univ.filter (χG k · = x)).card - 1) = 0 := by omega
      have h0 := (sum_eq_zero_iff.1 hz) d hd
      have := hpos d (mem_of_mem_erase hd); omega
    obtain ⟨q, hq⟩ := card_eq_one.1 (by
      rw [card_sdiff_of_subset hPG_sub, hcard3, card_pair hv12] :
        (univ.filter (χG k · = χG k v₁) \ {v₁, v₂}).card = 1)
    have hF3 : univ.filter (χG k · = χG k v₁) = insert q {v₁, v₂} := by
      rw [← sdiff_union_of_subset hPG_sub, hq, singleton_union]
    have hq_not : q ∉ ({v₁, v₂} : Finset V) :=
      (mem_sdiff.1 (by rw [hq]; simp : q ∈ _)).2
    have hself : ((G.neighborFinset v₁).filter (· ∈ ({v₁, v₂} : Finset V))).card =
        ((G.neighborFinset v₂).filter (· ∈ ({v₁, v₂} : Finset V))).card := by
      rw [card_neighbor_filter_pair G v₁ v₁ v₂ hv12, card_neighbor_filter_pair G v₂ v₁ v₂ hv12]
      simp [G.adj_comm]
    have htot3 := card_neighbor_filter_eq_of_succ_eq (hv1_c.trans hv2_c.symm) (χG k v₁)
    have hsp : ∀ v : V, ((G.neighborFinset v).filter (χG k · = χG k v₁)).card =
        ((G.neighborFinset v).filter (· = q)).card +
        ((G.neighborFinset v).filter (· ∈ ({v₁, v₂} : Finset V))).card := by
      intro v
      rw [← card_union_of_disjoint]
      · congr 1; ext x
        have hF : χG k x = χG k v₁ ↔ x = q ∨ x ∈ ({v₁, v₂} : Finset V) := by
          simpa [mem_filter, mem_insert] using Finset.ext_iff.1 hF3 x
        simp only [mem_filter, mem_union, hF]; tauto
      · exact disjoint_left.2 fun x h1 h2 ↦ hq_not ((mem_filter.1 h1).2 ▸ (mem_filter.1 h2).2)
    rw [hsp v₁, hsp v₂] at htot3
    have hq_eq : ((G.neighborFinset v₁).filter (· = q)).card =
        ((G.neighborFinset v₂).filter (· = q)).card := by omega
    have hsame : χG (k + 2) v₁ = χG (k + 2) v₂ := by
      have hs := _root_.SimpleGraph.refinementColoring_succ (G := G) (χ₀ := fun _ ↦ ()) (k + 1)
      dsimp only [χG]
      rw [congrFun hs v₁, congrFun hs v₂]
      change G.refineColoring (χG (k + 1)) v₁ = G.refineColoring (χG (k + 1)) v₂
      rw [_root_.SimpleGraph.refineColoring_eq_refineColoring_iff]
      refine ⟨hv1_c.trans hv2_c.symm, Multiset.ext.2 fun c ↦ ?_⟩
      have hmc : ∀ v : V,
          Multiset.count c ((G.neighborFinset v).val.map (χG (k + 1))) =
            ((G.neighborFinset v).filter (χG (k + 1) · = c)).card := fun v ↦ by
        rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
        congr 1; exact Multiset.filter_congr fun _ _ ↦ eq_comm
      rw [hmc v₁, hmc v₂]
      by_cases hc0 : c = c₀
      · rw [hc0]
        have e : ∀ v, (G.neighborFinset v).filter (χG (k + 1) · = c₀) =
            (G.neighborFinset v).filter (· ∈ ({v₁, v₂} : Finset V)) :=
          fun v ↦ filter_congr fun x _ ↦ hPG_iff x
        rw [e v₁, e v₂]; exact hself
      · by_cases hcq : c = χG (k + 1) q
        · rw [hcq]
          have hq_ne : χG (k + 1) q ≠ c₀ := hcq ▸ hc0
          have e : ∀ v, (G.neighborFinset v).filter (χG (k + 1) · = χG (k + 1) q) =
              (G.neighborFinset v).filter (· = q) :=
            fun v ↦ filter_congr fun x _ ↦ hSG_iff q x hq_ne
          rw [e v₁, e v₂]; exact hq_eq
        · by_cases hex : ∃ z : V, χG (k + 1) z = c
          · obtain ⟨z, rfl⟩ := hex
            have hzk : χG k z ≠ χG k v₁ := fun heqk ↦ by
              have hzm : z ∈ insert q {v₁, v₂} := hF3 ▸ mem_filter.2 ⟨mem_univ z, heqk⟩
              simp only [mem_insert, mem_singleton] at hzm
              rcases hzm with rfl | rfl | rfl
              · exact hcq rfl
              · exact hc0 hv1_c
              · exact hc0 hv2_c
            obtain ⟨z', hz'⟩ := card_eq_one.1
              (hrest1 (χG k z) (mem_erase.2 ⟨hzk, mem_image.2 ⟨z, mem_univ z, rfl⟩⟩))
            have hzz' : z = z' := mem_singleton.1 (hz' ▸ mem_filter.2 ⟨mem_univ z, rfl⟩)
            have hFz : ∀ x, χG k x = χG k z ↔ x = z := fun x ↦ by
              simpa [mem_filter, ← hzz'] using Finset.ext_iff.1 hz' x
            have e : ∀ v, (G.neighborFinset v).filter (χG (k + 1) · = χG (k + 1) z) =
                (G.neighborFinset v).filter (χG k · = χG k z) :=
              fun v ↦ filter_congr fun x _ ↦ (hSG_iff z x hc0).trans (hFz x).symm
            rw [e v₁, e v₂]
            exact card_neighbor_filter_eq_of_succ_eq (hv1_c.trans hv2_c.symm) (χG k z)
          · push Not at hex
            have e : ∀ v, (G.neighborFinset v).filter (χG (k + 1) · = c) = ∅ := fun v ↦ by
              ext x; simp [hex]
            rw [e v₁, e v₂]
    exact hv12 (hG.refinementColoring_injective (by omega) hsame)
  -- Step 2: on `S' = V \ {v₁, v₂}`, `χG k` has one pair `{q₁, q₂}` and `n - 4` singletons.
  have hPG_k_iff : ∀ x : V, χG k x = χG k v₁ ↔ x ∈ ({v₁, v₂} : Finset V) := fun x ↦ by
    simpa [mem_filter] using Finset.ext_iff.1 hPG_k x
  let S' : Finset V := univ.filter (χG (k + 1) · ≠ c₀)
  have hS'_mem : ∀ x : V, x ∈ S' ↔ x ∉ ({v₁, v₂} : Finset V) := fun x ↦ by
    simp [S', hPG_iff]
  have hS'_card : S'.card = Fintype.card V - 2 := by
    have : S' = univ \ {v₁, v₂} := by ext x; simp [hS'_mem]
    rw [this, card_sdiff, inter_univ, card_univ, card_pair hv12]
  have hS'_img : (S'.image (χG k)).card = S'.card - 1 := by
    have hun : univ.image (χG k) = insert (χG k v₁) (S'.image (χG k)) := by
      ext d
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x ∈ ({v₁, v₂} : Finset V)
        · exact Or.inl ((hPG_k_iff x).2 hx)
        · exact Or.inr ⟨x, (hS'_mem x).2 hx, rfl⟩
      · rintro (rfl | ⟨x, _, rfl⟩)
        · exact ⟨v₁, rfl⟩
        · exact ⟨x, rfl⟩
    have hnm : χG k v₁ ∉ S'.image (χG k) := by
      rintro hm; obtain ⟨x, hxS, hxd⟩ := mem_image.1 hm
      exact ((hS'_mem x).1 hxS) ((hPG_k_iff x).1 hxd)
    rw [hun, card_insert_of_notMem hnm] at himgk; omega
  obtain ⟨d₀, hd₀_mem, q₁, q₂, hq12, hQG_S', hSG_S'⟩ :=
    exists_unique_pair_on_finset S' (by omega) (χG k) hS'_img
  have hS'_filter_eq : ∀ d ∈ S'.image (χG k), S'.filter (χG k · = d) = univ.filter (χG k · =
    d) := by
    intro d hd
    obtain ⟨z, hzS, rfl⟩ := mem_image.1 hd
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hx
    rw [hS'_mem]
    intro hxm
    exact ((hS'_mem z).1 hzS) ((hPG_k_iff z).1 (hx.symm.trans ((hPG_k_iff x).2 hxm)))
  have hQG_k : univ.filter (χG k · = d₀) = {q₁, q₂} := (hS'_filter_eq d₀ hd₀_mem).symm.trans hQG_S'
  have hq1_c : χG (k + 1) q₁ ≠ c₀ :=
    (mem_filter.1 ((mem_filter.1 (by rw [hQG_S']; simp : q₁ ∈ _)).1)).2
  have hq2_c : χG (k + 1) q₂ ≠ c₀ :=
    (mem_filter.1 ((mem_filter.1 (by rw [hQG_S']; simp : q₂ ∈ _)).1)).2
  have hSG_k : ∀ x : V, χG (k + 1) x ≠ c₀ → χG k x ≠ d₀ →
      univ.filter (χG k · = χG k x) = {x} := fun x hxc hxd ↦ by
    have hxS : x ∈ S' := mem_filter.2 ⟨mem_univ x, hxc⟩
    rw [← hS'_filter_eq (χG k x) (mem_image.2 ⟨x, hxS, rfl⟩)]
    exact hSG_S' x hxS hxd
  -- Step 3: transfer round-`k` fibers to `H` and orient `(w₁, w₂)`.
  have hPH_k : univ.filter (χH k · = χG k v₁) = {w₁', w₂'} := by
    have hsub : ({w₁', w₂'} : Finset W) ⊆ univ.filter (χH k · = χG k v₁) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and]
      rcases mem_insert.1 hy with rfl | hy2
      · exact _root_.SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ k)
          (hw1'_c.trans hv1_c.symm)
      · rw [mem_singleton.1 hy2]
        exact _root_.SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ k)
          (hw2'_c.trans hv1_c.symm)
    exact (eq_of_subset_of_card_le hsub
      (by rw [← hfiberk, hPG_k, card_pair hv12, card_pair hw12'])).symm
  have hex_sing : ∀ x : V, χG (k + 1) x ≠ c₀ →
      ∃ y : W, univ.filter (χH (k + 1) · = χG (k + 1) x) = {y} := fun x hx ↦
    card_eq_one.1 (by rw [← hfiber1, hSG x (mem_univ x) hx, card_singleton])
  obtain ⟨r₁, hr₁⟩ := hex_sing q₁ hq1_c
  obtain ⟨r₂, hr₂⟩ := hex_sing q₂ hq2_c
  have hr1_c : χH (k + 1) r₁ = χG (k + 1) q₁ := (mem_filter.1 (by rw [hr₁]; simp : r₁ ∈ _)).2
  have hr2_c : χH (k + 1) r₂ = χG (k + 1) q₂ := (mem_filter.1 (by rw [hr₂]; simp : r₂ ∈ _)).2
  have hq1_k : χG k q₁ = d₀ := (mem_filter.1 (by rw [hQG_k]; simp : q₁ ∈ _)).2
  have hq2_k : χG k q₂ = d₀ := (mem_filter.1 (by rw [hQG_k]; simp : q₂ ∈ _)).2
  have hr12 : r₁ ≠ r₂ := by
    rintro rfl
    exact hq12 ((hSG_iff q₁ q₂ hq1_c).1 (hr2_c.symm.trans hr1_c)).symm
  have hQH_k : univ.filter (χH k · = d₀) = {r₁, r₂} := by
    have hsub : ({r₁, r₂} : Finset W) ⊆ univ.filter (χH k · = d₀) := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and]
      rcases mem_insert.1 hy with rfl | hy2
      · exact (_root_.SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ k) hr1_c).trans hq1_k
      · rw [mem_singleton.1 hy2]
        exact (_root_.SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ k) hr2_c).trans hq2_k
    exact (eq_of_subset_of_card_le hsub
      (by rw [← hfiberk, hQG_k, card_pair hq12, card_pair hr12])).symm
  have hpair_count : ∀ {a x₁ x₂ : V} {b y₁ y₂ : W} {d},
      x₁ ≠ x₂ → y₁ ≠ y₂ →
      univ.filter (χG k · = d) = {x₁, x₂} →
      univ.filter (χH k · = d) = {y₁, y₂} →
      χG (k + 1) a = χH (k + 1) b →
      (if G.Adj a x₁ then 1 else 0) + (if G.Adj a x₂ then 1 else 0) =
        (if H.Adj b y₁ then 1 else 0) + (if H.Adj b y₂ then 1 else 0) := by
    intro a x₁ x₂ b y₁ y₂ d hx hy hfx hfy hcol
    have hc := card_neighbor_filter_eq_of_succ_eq hcol d
    have eG : (G.neighborFinset a).filter (χG k · = d) =
        (G.neighborFinset a).filter (· ∈ ({x₁, x₂} : Finset V)) :=
      filter_congr fun z _ ↦ by simpa [mem_filter] using Finset.ext_iff.1 hfx z
    have eH : (H.neighborFinset b).filter (χH k · = d) =
        (H.neighborFinset b).filter (· ∈ ({y₁, y₂} : Finset W)) :=
      filter_congr fun z _ ↦ by simpa [mem_filter] using Finset.ext_iff.1 hfy z
    rw [eG, eH, card_neighbor_filter_pair G a x₁ x₂ hx,
      card_neighbor_filter_pair H b y₁ y₂ hy] at hc
    exact hc
  obtain ⟨w₁, w₂, hw12, hPH, hq_match⟩ :
      ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ ({w₁, w₂} : Finset W) = {w₁', w₂'} ∧
        (G.Adj v₁ q₁ ↔ H.Adj w₁ r₁) ∧ (G.Adj v₁ q₂ ↔ H.Adj w₁ r₂) ∧
        (G.Adj v₂ q₁ ↔ H.Adj w₂ r₁) ∧ (G.Adj v₂ q₂ ↔ H.Adj w₂ r₂) := by
    have s1 := hpair_count hv12 hw12' hPG_k hPH_k hr1_c.symm
    have s2 := hpair_count hv12 hw12' hPG_k hPH_k hr2_c.symm
    have s3 := hpair_count hq12 hr12 hQG_k hQH_k (hv1_c.trans hw1'_c.symm)
    have s4 := hpair_count hq12 hr12 hQG_k hQH_k (hv2_c.trans hw2'_c.symm)
    have s5 := hpair_count hq12 hr12 hQG_k hQH_k (hv1_c.trans hw2'_c.symm)
    rw [G.adj_comm q₁ v₁, G.adj_comm q₁ v₂, H.adj_comm r₁ w₁', H.adj_comm r₁ w₂'] at s1
    rw [G.adj_comm q₂ v₁, G.adj_comm q₂ v₂, H.adj_comm r₂ w₁', H.adj_comm r₂ w₂'] at s2
    have hb : ∀ (P : Prop) [Decidable P], (if P then 1 else 0) = (decide P).toNat := by
      intro P _; by_cases h : P <;> simp [h]
    simp only [hb] at s1 s2 s3 s4 s5
    rcases bool_2x2_match (decide (G.Adj v₁ q₁)) (decide (G.Adj v₁ q₂))
      (decide (G.Adj v₂ q₁)) (decide (G.Adj v₂ q₂))
      (decide (H.Adj w₁' r₁)) (decide (H.Adj w₁' r₂))
      (decide (H.Adj w₂' r₁)) (decide (H.Adj w₂' r₂)) s1 s2 s3 s4 s5 with
      ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
    · simp only [decide_eq_decide] at e1 e2 e3 e4
      exact ⟨w₁', w₂', hw12', rfl, e1, e2, e3, e4⟩
    · simp only [decide_eq_decide] at e1 e2 e3 e4
      exact ⟨w₂', w₁', hw12'.symm, pair_comm w₂' w₁', e1, e2, e3, e4⟩
  have hw1_c : χH (k + 1) w₁ = c₀ :=
    (mem_filter.1 (by rw [hPH', ← hPH]; simp : w₁ ∈ _)).2
  have hw2_c : χH (k + 1) w₂ = c₀ :=
    (mem_filter.1 (by rw [hPH', ← hPH]; simp : w₂ ∈ _)).2
  -- Step 4: assemble the graph isomorphism `φ : G ≃g H`.
  let φ (x : V) : W :=
    if hx : χG (k + 1) x = c₀ then (if x = v₁ then w₁ else w₂) else (hex_sing x hx).choose
  have hφ_v1 : φ v₁ = w₁ := by simp [φ, hv1_c]
  have hφ_v2 : φ v₂ = w₂ := by simp [φ, hv2_c, hv12.symm]
  have hφ_sing : ∀ x : V, (hx : χG (k + 1) x ≠ c₀) →
      univ.filter (χH (k + 1) · = χG (k + 1) x) = {φ x} := fun x hx ↦ by
    have hφx : φ x = (hex_sing x hx).choose := by simp [φ, hx]
    rw [hφx]; exact (hex_sing x hx).choose_spec
  have hφ_col : ∀ x : V, χH (k + 1) (φ x) = χG (k + 1) x := fun x ↦ by
    by_cases hx : χG (k + 1) x = c₀
    · rcases mem_insert.1 ((hPG_iff x).1 hx) with rfl | hx2
      · rw [hφ_v1, hw1_c, hv1_c]
      · rw [mem_singleton.1 hx2, hφ_v2, hw2_c, hv2_c]
    · exact (mem_filter.1 (by rw [hφ_sing x hx]; simp : φ x ∈ _)).2
  have hφ_q1 : φ q₁ = r₁ := mem_singleton.1 (by rw [← hr₁, hφ_sing q₁ hq1_c]; simp)
  have hφ_q2 : φ q₂ = r₂ := mem_singleton.1 (by rw [← hr₂, hφ_sing q₂ hq2_c]; simp)
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have hca : χG (k + 1) a = χG (k + 1) b := (hφ_col a).symm.trans (hab ▸ hφ_col b)
    by_cases ha : χG (k + 1) a = c₀
    · have hb : χG (k + 1) b = c₀ := hca ▸ ha
      have ha' : a = v₁ ∨ a = v₂ := by simpa using (hPG_iff a).1 ha
      have hb' : b = v₁ ∨ b = v₂ := by simpa using (hPG_iff b).1 hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · rw [hφ_v1, hφ_v2] at hab; exact absurd hab hw12
      · rw [hφ_v2, hφ_v1] at hab; exact absurd hab hw12.symm
      · rfl
    · exact ((hSG_iff a b ha).1 hca.symm).symm
  have h_v12 : G.Adj v₁ v₂ ↔ H.Adj w₁ w₂ := by
    have hs := hpair_count hv12 hw12 hPG_k (hPH.symm ▸ hPH_k) (hv1_c.trans hw1_c.symm)
    simp only [G.loopless.irrefl, H.loopless.irrefl, ↓reduceIte, zero_add] at hs
    exact iff_of_ite_one_zero_eq hs
  have h_q12 : G.Adj q₁ q₂ ↔ H.Adj r₁ r₂ := by
    have hs := hpair_count hq12 hr12 hQG_k hQH_k hr1_c.symm
    simp only [G.loopless.irrefl, H.loopless.irrefl, ↓reduceIte, zero_add] at hs
    exact iff_of_ite_one_zero_eq hs
  have h_other : ∀ a x : V, χG (k + 1) x ≠ c₀ → χG k x ≠ d₀ →
      (G.Adj a x ↔ H.Adj (φ a) (φ x)) := by
    intro a x hxc hxd
    have hfx := hSG_k x hxc hxd
    have hfy : univ.filter (χH k · = χG k x) = {φ x} := by
      have hsub : ({φ x} : Finset W) ⊆ univ.filter (χH k · = χG k x) := fun y hy ↦ by
        rw [mem_singleton.1 hy]
        exact mem_filter.2 ⟨mem_univ _,
          _root_.SimpleGraph.refinementColoring_eq_of_le (Nat.le_succ k) (hφ_col x)⟩
      exact (eq_of_subset_of_card_le hsub
        (by rw [← hfiberk, hfx, card_singleton, card_singleton])).symm
    have hc := card_neighbor_filter_eq_of_succ_eq (hφ_col a).symm (χG k x)
    have eG : (G.neighborFinset a).filter (χG k · = χG k x) =
        (G.neighborFinset a).filter (· = x) :=
      filter_congr fun z _ ↦ by simpa [mem_filter] using Finset.ext_iff.1 hfx z
    have eH : (H.neighborFinset (φ a)).filter (χH k · = χG k x) =
        (H.neighborFinset (φ a)).filter (· = φ x) :=
      filter_congr fun z _ ↦ by simpa [mem_filter] using Finset.ext_iff.1 hfy z
    rw [eG, eH, card_neighbor_filter_single G a x,
      card_neighbor_filter_single H (φ a) (φ x)] at hc
    exact iff_of_ite_one_zero_eq hc
  have hclass : ∀ x : V,
      x = v₁ ∨ x = v₂ ∨ x = q₁ ∨ x = q₂ ∨ (χG (k + 1) x ≠ c₀ ∧ χG k x ≠ d₀) := fun x ↦ by
    by_cases hxc : χG (k + 1) x = c₀
    · have : x = v₁ ∨ x = v₂ := by simpa using (hPG_iff x).1 hxc
      exact this.elim Or.inl (Or.inr ∘ Or.inl)
    · by_cases hxd : χG k x = d₀
      · have hxm : x = q₁ ∨ x = q₂ := by
          simpa using (hQG_k ▸ mem_filter.2 ⟨mem_univ x, hxd⟩ : x ∈ ({q₁, q₂} : Finset V))
        exact hxm.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxc, hxd⟩)))
  refine ⟨{
    toEquiv := Equiv.ofBijective φ
      ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, hcardW⟩)
    map_rel_iff' := by
      intro a b
      change H.Adj (φ a) (φ b) ↔ G.Adj a b
      symm
      rcases hclass b with rfl | rfl | rfl | rfl | ⟨hbc, hbd⟩
      · rcases hclass a with rfl | rfl | rfl | rfl | ⟨hac, had⟩
        · simp
        · rw [hφ_v1, hφ_v2, G.adj_comm, H.adj_comm]; exact h_v12
        · rw [hφ_v1, hφ_q1, G.adj_comm, H.adj_comm]; exact hq_match.1
        · rw [hφ_v1, hφ_q2, G.adj_comm, H.adj_comm]; exact hq_match.2.1
        · rw [G.adj_comm, H.adj_comm]; exact h_other _ a hac had
      · rcases hclass a with rfl | rfl | rfl | rfl | ⟨hac, had⟩
        · rw [hφ_v1, hφ_v2]; exact h_v12
        · simp
        · rw [hφ_v2, hφ_q1, G.adj_comm, H.adj_comm]; exact hq_match.2.2.1
        · rw [hφ_v2, hφ_q2, G.adj_comm, H.adj_comm]; exact hq_match.2.2.2
        · rw [G.adj_comm, H.adj_comm]; exact h_other _ a hac had
      · rcases hclass a with rfl | rfl | rfl | rfl | ⟨hac, had⟩
        · rw [hφ_v1, hφ_q1]; exact hq_match.1
        · rw [hφ_v2, hφ_q1]; exact hq_match.2.2.1
        · simp
        · rw [hφ_q1, hφ_q2, G.adj_comm, H.adj_comm]; exact h_q12
        · rw [G.adj_comm, H.adj_comm]; exact h_other _ a hac had
      · rcases hclass a with rfl | rfl | rfl | rfl | ⟨hac, had⟩
        · rw [hφ_v1, hφ_q2]; exact hq_match.2.1
        · rw [hφ_v2, hφ_q2]; exact hq_match.2.2.2
        · rw [hφ_q1, hφ_q2]; exact h_q12
        · simp
        · rw [G.adj_comm, H.adj_comm]; exact h_other _ a hac had
      · exact h_other a b hbc hbd
  }⟩

/-- For `n ≥ 3`, if `G` and `H` have `|V| = n`, at least one of `G` or `H` is a long-refinement
graph, and `G` and `H` share their uncolored round-`(n - 2)` color histogram, then they share their
uncolored color histogram in every round `m : ℕ`. -/
theorem colorHistogram_eq_of_isLongRefinement_of_card_sub_two_eq
    {G : _root_.SimpleGraph V} [G.LocallyFinite] {H : _root_.SimpleGraph W} [H.LocallyFinite]
    (hcard : 3 ≤ Fintype.card V) (hLR : IsLongRefinement G ∨ IsLongRefinement H)
    (hhist : G.colorHistogram (fun _ ↦ ()) (Fintype.card V - 2) =
      H.colorHistogram (fun _ ↦ ()) (Fintype.card V - 2))
    (m : ℕ) :
    G.colorHistogram (fun _ ↦ ()) m = H.colorHistogram (fun _ ↦ ()) m := by
  have hcardW : Fintype.card V = Fintype.card W :=
    (_root_.SimpleGraph.colorHistogram_zero_const_eq_iff ()).1
      (_root_.SimpleGraph.colorHistogram_eq_of_le (Nat.zero_le _) hhist)
  rcases hLR with hGLR | hHLR
  · obtain ⟨e⟩ := nonempty_iso_of_isLongRefinement_of_colorHistogram_eq hcard hGLR hhist
    exact (e.colorHistogram_eq (χ₀ := fun _ ↦ ()) (ψ₀ := fun _ ↦ ()) (fun _ ↦ rfl) m).symm
  · obtain ⟨e⟩ := nonempty_iso_of_isLongRefinement_of_colorHistogram_eq
      (hcardW ▸ hcard) hHLR (hcardW ▸ hhist.symm)
    exact e.colorHistogram_eq (χ₀ := fun _ ↦ ()) (ψ₀ := fun _ ↦ ()) (fun _ ↦ rfl) m

/-- For `n ≥ 3`, no pair of finite simple graphs `G, H` with `|W| ≤ |V| = n`, at least one of which
is a long-refinement graph, is first distinguished by uncolored color refinement in round `n -
  1`. -/
theorem not_first_distinguished_at_pred_card_of_isLongRefinement
    {G : _root_.SimpleGraph V} [G.LocallyFinite] {H : _root_.SimpleGraph W} [H.LocallyFinite]
    (hcard : 3 ≤ Fintype.card V) (hLR : IsLongRefinement G ∨ IsLongRefinement H)
    (hprev : ∀ i < Fintype.card V - 1,
      G.colorHistogram (fun _ ↦ ()) i = H.colorHistogram (fun _ ↦ ()) i) :
    G.colorHistogram (fun _ ↦ ()) (Fintype.card V - 1) =
      H.colorHistogram (fun _ ↦ ()) (Fintype.card V - 1) :=
  colorHistogram_eq_of_isLongRefinement_of_card_sub_two_eq hcard hLR
    (hprev (Fintype.card V - 2) (by omega)) (Fintype.card V - 1)

/-- **Tight distinguishability iteration bound**: if a nonempty
finite graph `G` and a finite graph `H` share their uncolored color histogram in round `|V| - 1`,
then they share their uncolored color histogram in every round `m : ℕ`.
-/
theorem colorHistogram_const_eq_of_pred_card_eq
    {G : _root_.SimpleGraph V} [G.LocallyFinite] {H : _root_.SimpleGraph W} [H.LocallyFinite]
    (hV : Nonempty V)
    (hhist : G.colorHistogram (fun _ ↦ ()) (Fintype.card V - 1) =
      H.colorHistogram (fun _ ↦ ()) (Fintype.card V - 1))
    (m : ℕ) :
    G.colorHistogram (fun _ ↦ ()) m = H.colorHistogram (fun _ ↦ ()) m := by
  classical
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 hV
  have hcardW : Fintype.card V = Fintype.card W :=
    (_root_.SimpleGraph.colorHistogram_zero_const_eq_iff ()).1
      (_root_.SimpleGraph.colorHistogram_eq_of_le (Nat.zero_le _) hhist)
  by_cases hn1 : Fintype.card V = 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hn1.le
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.1 (hcardW ▸ hn1).le
    have hG0 : G.IsRegularOfDegree 0 := fun v ↦ by
      rw [← G.card_neighborFinset_eq_degree, card_eq_zero]
      ext x; simp [Subsingleton.elim x v]
    have hH0 : H.IsRegularOfDegree 0 := fun w ↦ by
      rw [← H.card_neighborFinset_eq_degree, card_eq_zero]
      ext y; simp [Subsingleton.elim y w]
    exact hG0.colorHistogram_eq hH0 hcardW m
  · have hn2 : 2 ≤ Fintype.card V := by omega
    by_contra hne_m
    have hex_j : ∃ j, G.colorHistogram (fun _ ↦ ()) (j + 1) ≠
        H.colorHistogram (fun _ ↦ ()) (j + 1) := by
      rcases le_total m (Fintype.card V - 1) with hm | hm
      · exact absurd (_root_.SimpleGraph.colorHistogram_eq_of_le hm hhist) hne_m
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        exact ⟨m', hne_m⟩
    let j := Nat.find hex_j
    have hj_ne := Nat.find_spec hex_j
    have hj_ge : Fintype.card V - 1 ≤ j := by
      by_contra hlt
      exact hj_ne (_root_.SimpleGraph.colorHistogram_eq_of_le (by omega) hhist)
    have hj_eq : G.colorHistogram (fun _ ↦ ()) j = H.colorHistogram (fun _ ↦ ()) j := by
      rcases eq_or_lt_of_le hj_ge with heq | hlt
      · exact heq ▸ hhist
      · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [hj']; exact not_not.1 (Nat.find_min hex_j (by omega))
    let U := G ⊕g H
    let χ₀ : V ⊕ W → Unit := fun _ ↦ ()
    have hGlift : ∀ i, G.colorHistogram (fun _ ↦ ()) i =
        ((univ : Finset V).val.map Sum.inl).map (U.refinementColoring χ₀ i) := fun i ↦ by
      rw [_root_.SimpleGraph.colorHistogram_eq, Multiset.map_map]
      congr 1; funext v
      exact (_root_.SimpleGraph.refinementColoring_sum_inl (G := G) (H := H) χ₀ i v).symm
    have hHlift : ∀ i, H.colorHistogram (fun _ ↦ ()) i =
        ((univ : Finset W).val.map Sum.inr).map (U.refinementColoring χ₀ i) := fun i ↦ by
      rw [_root_.SimpleGraph.colorHistogram_eq, Multiset.map_map]
      congr 1; funext w
      exact (_root_.SimpleGraph.refinementColoring_sum_inr (G := G) (H := H) χ₀ i w).symm
    have hj_ltU : j < refinementIteration U χ₀ := by
      rw [lt_refinementIteration_iff]
      intro hker; apply hj_ne
      rw [hGlift, hHlift] at hj_eq ⊢
      exact Multiset.map_eq_map_of_ker_le hker.ge hj_eq
    have hinitU : blocks (Setoid.ker χ₀) = 1 := by
      have : Nonempty (V ⊕ W) := ⟨Sum.inl (Classical.arbitrary V)⟩
      exact blocks_eq_one_iff.2 (by ext a b; simp [χ₀])
    have hblocksU_eq : ∀ i ≤ j,
        blocks (Setoid.ker (U.refinementColoring χ₀ i)) =
          (univ.image (G.refinementColoring (fun _ ↦ ()) i)).card := by
      intro i hi
      have hhi := _root_.SimpleGraph.colorHistogram_eq_of_le hi hj_eq
      rw [blocks_ker_eq_card_img]
      congr 1; ext c
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨v | w, rfl⟩
        · exact ⟨v,
            (_root_.SimpleGraph.refinementColoring_sum_inl (G := G) (H := H) χ₀ i v).symm⟩
        · rw [_root_.SimpleGraph.refinementColoring_sum_inr (G := G) (H := H) χ₀ i w]
          have hm : H.refinementColoring (fun _ ↦ ()) i w ∈ H.colorHistogram (fun _ ↦ ()) i :=
            _root_.SimpleGraph.mem_colorHistogram.2 ⟨w, rfl⟩
          rw [← hhi] at hm
          exact _root_.SimpleGraph.mem_colorHistogram.1 hm
      · rintro ⟨v, rfl⟩
        exact ⟨Sum.inl v,
          _root_.SimpleGraph.refinementColoring_sum_inl (G := G) (H := H) χ₀ i v⟩
    have hbj_low := blocks_add_le_blocks_ker_refinementColoring (G := U) (χ₀ := χ₀)
      (Nat.le_of_lt hj_ltU)
    have hbj_up : (univ.image (G.refinementColoring (fun _ ↦ ()) j)).card ≤ Fintype.card V :=
      card_image_le.trans (by simp)
    rw [hblocksU_eq j le_rfl, hinitU] at hbj_low
    have hj_val : j = Fintype.card V - 1 := by omega
    have hG_blk_j : (univ.image (G.refinementColoring (fun _ ↦ ()) j)).card = Fintype.card V := by
      omega
    have hG_inj_j : Function.Injective (G.refinementColoring (fun _ ↦ ()) j) := fun u v h ↦
      injOn_of_card_image_eq (by simpa using hG_blk_j) (mem_univ u) (mem_univ v) h
    let r := j - 1
    have hr_succ : r + 1 = j := by omega
    have hbr_low := blocks_add_le_blocks_ker_refinementColoring (G := U) (χ₀ := χ₀)
      (i := r) (by omega)
    have hbr_up : (univ.image (G.refinementColoring (fun _ ↦ ()) r)).card ≤ Fintype.card V :=
      card_image_le.trans (by simp)
    rw [hblocksU_eq r (by omega), hinitU] at hbr_low
    by_cases hbr_full : (univ.image (G.refinementColoring (fun _ ↦ ()) r)).card = Fintype.card V
    · have hG_inj_r : Function.Injective (G.refinementColoring (fun _ ↦ ()) r) := fun u v h ↦
        injOn_of_card_image_eq (by simpa using hbr_full) (mem_univ u) (mem_univ v) h
      have hex_w : ∀ v : V, ∃ w : W,
          H.refinementColoring (fun _ ↦ ()) j w = G.refinementColoring (fun _ ↦ ()) j v := fun v ↦
        _root_.SimpleGraph.mem_colorHistogram.1
          (hj_eq ▸ _root_.SimpleGraph.mem_colorHistogram.2 ⟨v, rfl⟩)
      choose φ hφ using hex_w
      have hφ_r : ∀ v : V,
          H.refinementColoring (fun _ ↦ ()) r (φ v) = G.refinementColoring (fun _ ↦ ()) r v :=
        fun v ↦ _root_.SimpleGraph.refinementColoring_eq_of_le (by omega) (hφ v)
      have hφ_inj : Function.Injective φ := fun u v huv ↦
        hG_inj_j ((hφ u).symm.trans (huv ▸ hφ v))
      let e : V ≃ W := Equiv.ofBijective φ
        ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, hcardW⟩)
      have hH_inj_r : Function.Injective (H.refinementColoring (fun _ ↦ ()) r) := by
        intro w₁ w₂ hw
        obtain ⟨u, rfl⟩ := e.surjective w₁
        obtain ⟨v, rfl⟩ := e.surjective w₂
        congr 1
        exact hG_inj_r ((hφ_r u).symm.trans (hw.trans (hφ_r v)))
      let iso : G ≃g H :=
        { toEquiv := e
          map_rel_iff' := by
            intro a b
            have hcol : G.refinementColoring (fun _ ↦ ()) (r + 1) a =
                H.refinementColoring (fun _ ↦ ()) (r + 1) (φ a) := hr_succ.symm ▸ (hφ a).symm
            have hc := card_neighbor_filter_eq_of_succ_eq hcol
              (G.refinementColoring (fun _ ↦ ()) r b)
            have eG : (G.neighborFinset a).filter
                (G.refinementColoring (fun _ ↦ ()) r · =
                  G.refinementColoring (fun _ ↦ ()) r b) =
                (G.neighborFinset a).filter (· = b) :=
              filter_congr fun x _ ↦ hG_inj_r.eq_iff
            have eH : (H.neighborFinset (φ a)).filter
                (H.refinementColoring (fun _ ↦ ()) r · =
                  G.refinementColoring (fun _ ↦ ()) r b) =
                (H.neighborFinset (φ a)).filter (· = φ b) :=
              filter_congr fun y _ ↦ by rw [← hφ_r b]; exact hH_inj_r.eq_iff
            rw [eG, eH, card_neighbor_filter_single G a b,
              card_neighbor_filter_single H (φ a) (φ b)] at hc
            change H.Adj (φ a) (φ b) ↔ G.Adj a b
            exact (iff_of_ite_one_zero_eq hc).symm }
      exact hj_ne (iso.colorHistogram_eq (χ₀ := fun _ ↦ ()) (ψ₀ := fun _ ↦ ())
        (fun _ ↦ rfl) (j + 1)).symm
    · have hGLR : IsLongRefinement G := by
        rw [isLongRefinement_iff_blocks_ker]
        refine ⟨hV, fun i hi ↦ ?_⟩
        rw [blocks_ker_eq_card_img]
        by_cases hij : i = j
        · rw [hij, hG_blk_j]; omega
        · have hlow := blocks_add_le_blocks_ker_refinementColoring (G := U) (χ₀ := χ₀)
            (i := i) (by omega)
          rw [hblocksU_eq i (by omega), hinitU] at hlow
          have hgap : ∀ k ≤ r - i,
              (univ.image (G.refinementColoring (fun _ ↦ ()) (r - k))).card ≤ r + 1 - k := by
            intro k hk
            induction k with
            | zero =>
              have := Nat.lt_of_le_of_ne hbr_up hbr_full
              simp only [Nat.sub_zero]; omega
            | succ k ih =>
              have hlt : r - (k + 1) < refinementIteration U χ₀ := by omega
              have hst := _root_.SimpleGraph.blocks_ker_refinementColoring_lt_succ
                (lt_refinementIteration_iff.1 hlt)
              have hs : r - (k + 1) + 1 = r - k := by omega
              rw [hs, hblocksU_eq (r - (k + 1)) (by omega), hblocksU_eq (r - k) (by omega)] at hst
              have hprev := ih (by omega); omega
          have hup := hgap (r - i) le_rfl
          have heqi : r - (r - i) = i := by omega
          rw [heqi] at hup; omega
      have hn3 : 3 ≤ Fintype.card V := by
        by_contra hlt; exact not_isLongRefinement_of_card_eq_two (by omega) hGLR
      obtain ⟨iso⟩ := nonempty_iso_of_isLongRefinement_of_colorHistogram_eq hn3 hGLR
        (_root_.SimpleGraph.colorHistogram_eq_of_le (by omega) hhist)
      exact hj_ne (iso.colorHistogram_eq (χ₀ := fun _ ↦ ()) (ψ₀ := fun _ ↦ ())
        (fun _ ↦ rfl) (j + 1)).symm

end Distinguishability

end CslibFrontier.SimpleGraph
