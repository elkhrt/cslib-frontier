/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.FeedbackVertexSet.Gadget
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Fine-Grained Treewidth Lower Bounds for Directed Feedback Vertex Set

Proves correctness and a linear rooted tree decomposition bound for `bpisToDFVS`, establishing
$2^{o(k \log k)} \cdot \mathrm{poly}(|x|)$ lower bounds under `ETH` and
$2^{O(k^p)} \cdot \mathrm{poly}(|x|)$ lower bounds ($0 < p < 1$) under `SH` for
`Cslib.Complexity.FeedbackVertexSet` parameterized by underlying treewidth $k$.

## Main definitions
* `fvsTreewidth`, `bpisCoreRootedTD`: underlying treewidth and explicit star tree decomposition.

## Main results
* `bpisToDFVS_mem_iff`, `fvsTreewidth_bpisToDFVS_le`: exact equivalence and linear treewidth bound.
* `mul_log_le_of_linear`, `decidableInSubexpTime_bpis_of_dfvs_treewidth`: unconditional transfer.
* `dfvs_eth_lower_bound`, `dfvs_sh_lower_bound`: conditional `ETH` and `SH` lower bounds.
-/

public section

namespace CslibFrontier.Computability.Complexity.FineGrained.FeedbackVertexSet

open Cslib.Complexity

/-- Treewidth of the underlying undirected graph of a `FeedbackVertexSetInstance`. -/
@[expose] noncomputable def fvsTreewidth (x : FeedbackVertexSetInstance) : ℕ :=
  x.graph.induced.treewidth

theorem fvsTreewidth_eq_treewidth (x : FeedbackVertexSetInstance) :
    fvsTreewidth x = x.graph.induced.treewidth :=
  rfl

/-! ### Forward and backward correctness (`bpisToDFVS_mem_iff`) -/

section Correctness

/-- Explicit survivor choice in `bpisClique n validE.length k` for permutations `π₁, π₂ ∈ S_n`. -/
private def bpisSurvivor {n : ℕ} (_hn : 1 ≤ n) (validE : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (π₁ π₂ : Equiv.Perm (Fin n)) (k : Fin (bpisNumCliques n validE.length)) : ℕ :=
  let m := n * (n - 1)
  if hk1 : k.1 < m then
    let i := k.1 / (n - 1)
    let d := k.1 % (n - 1)
    have hi : i < n := bpis_div_lt_of_lt_mul hk1
    if (π₁ ⟨i, hi⟩).1 < d + 1 then xLVert n i d 0 else xLVert n i d 1
  else if hk2 : k.1 < 2 * m then
    let q := k.1 - m
    let i := q / (n - 1)
    let d := q % (n - 1)
    have hi : i < n := bpis_div_lt_of_lt_mul (by omega)
    if (π₂ ⟨i, hi⟩).1 < d + 1 then xRVert n i d 0 else xRVert n i d 1
  else if hk3 : k.1 < 2 * m + n then
    let s := k.1 - 2 * m
    have hs : s < n := by omega
    mLVert n s (π₁.symm ⟨s, hs⟩).1
  else if hk4 : k.1 < 2 * m + 2 * n then
    let s := k.1 - (2 * m + n)
    have hs : s < n := by omega
    mRVert n s (π₂.symm ⟨s, hs⟩).1
  else
    let r := k.1 - (2 * m + 2 * n)
    have hr : r < validE.length := by have := k.2; simp only [bpisNumCliques_val] at this; omega
    let e := validE[r]
    if hvalid_e : e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n then
      let s₁ := (π₁ ⟨e.1.1, hvalid_e.1⟩).1
      let s₂ := (π₂ ⟨e.2.1, hvalid_e.2.2.1⟩).1
      if s₁ < e.1.2 then cVert n r 0
      else if e.1.2 < s₁ then cVert n r 1
      else if s₂ < e.2.2 then cVert n r 2
      else cVert n r 3
    else
      cVert n r 0

private theorem bpisSurvivor_mem {n : ℕ} (hn : 1 ≤ n) (validE : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (π₁ π₂ : Equiv.Perm (Fin n)) (k : Fin (bpisNumCliques n validE.length)) :
    bpisSurvivor hn validE π₁ π₂ k ∈ bpisClique n validE.length k := by
  by_cases h1 : k.1 < n * (n - 1)
  · rw [bpisClique_slotL h1]
    simp only [bpisSurvivor, h1, ↓reduceDIte]
    split_ifs <;> simp
  by_cases h2 : k.1 < 2 * (n * (n - 1))
  · rw [bpisClique_slotR h1 h2]
    simp only [bpisSurvivor, h1, h2, ↓reduceDIte]
    split_ifs <;> simp
  by_cases h3 : k.1 < 2 * (n * (n - 1)) + n
  · rw [bpisClique_surjL h1 h2 h3]
    simp only [bpisSurvivor, h1, h2, h3, ↓reduceDIte]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (π₁.symm _).2)
  by_cases h4 : k.1 < 2 * (n * (n - 1)) + 2 * n
  · rw [bpisClique_surjR h1 h2 h3 h4]
    simp only [bpisSurvivor, h1, h2, h3, h4, ↓reduceDIte]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (π₂.symm _).2)
  · rw [bpisClique_conflict h1 h2 h3 h4]
    simp only [bpisSurvivor, h1, h2, h3, h4, ↓reduceDIte]
    split_ifs <;> simp

/-- Explicit topological rank witnessing acyclicity when `π₁, π₂` satisfy `G`. -/
private def bpisRank {n : ℕ} (_hn : 1 ≤ n) (validE : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (π₁ π₂ : Equiv.Perm (Fin n)) (v : ℕ) : ℕ :=
  if hv0 : v < n + 1 then
    8 * v
  else if hv1 : v < 2 * n + 1 then
    let i := v - (n + 1)
    8 * (π₁ ⟨i, by omega⟩).1 + 2
  else if hv2 : v < 3 * n + 1 then
    let i := v - (2 * n + 1)
    8 * (π₁ ⟨i, by omega⟩).1 + 6
  else if hv3 : v < 4 * n + 2 then
    let s := v - (3 * n + 1)
    8 * (n + 1 + s)
  else if hv4 : v < 5 * n + 2 then
    let i := v - (4 * n + 2)
    8 * (n + 1 + (π₂ ⟨i, by omega⟩).1) + 2
  else if hv5 : v < 6 * n + 2 then
    let i := v - (5 * n + 2)
    8 * (n + 1 + (π₂ ⟨i, by omega⟩).1) + 6
  else if hvSL : v < baseSR n then
    let q := (v - baseSL n) / 2
    let bit := (v - baseSL n) % 2
    let i := q / (n - 1)
    let d := q % (n - 1)
    have hq : q < n * (n - 1) := by
      simp only [q, baseSR_val, baseSL_val, bpisHubCard_val] at hvSL hv5 ⊢; omega
    have hi : i < n := bpis_div_lt_of_lt_mul hq
    if bit = 0 then 8 * (π₁ ⟨i, hi⟩).1 + 7 else 8 * (d + 1) + 1
  else if hvSR : v < baseML n then
    let q := (v - baseSR n) / 2
    let bit := (v - baseSR n) % 2
    let i := q / (n - 1)
    let d := q % (n - 1)
    have hq : q < n * (n - 1) := by simp only [q, baseML_val, baseSR_val] at hvSR hvSL ⊢; omega
    have hi : i < n := bpis_div_lt_of_lt_mul hq
    if bit = 0 then 8 * (n + 1 + (π₂ ⟨i, hi⟩).1) + 7 else 8 * (n + 1 + d + 1) + 1
  else if hvML : v < baseMR n then
    let s := (v - baseML n) / n
    8 * s + 4
  else if hvMR : v < baseK n then
    let s := (v - baseMR n) / n
    8 * (n + 1 + s) + 4
  else
    let r := (v - baseK n) / 4
    let sub := (v - baseK n) % 4
    if hr : r < validE.length then
      let e := validE[r]
      if hve : e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n then
        if sub = 0 then 8 * (π₁ ⟨e.1.1, hve.1⟩).1 + 7
        else if sub = 1 then 8 * (e.1.2 + 1) + 1
        else if sub = 2 then 8 * (n + 1 + (π₂ ⟨e.2.1, hve.2.2.1⟩).1) + 7
        else 8 * (n + 1 + e.2.2 + 1) + 1
      else 0
    else 0

/-- **Exact Membership Equivalence (`bpisToDFVS_mem_iff`)**: `bpisToDFVS G` belongs to `DFVS` if
and only if `G` belongs to `BipartitePermutationIndependentSet`. -/
theorem bpisToDFVS_mem_iff (G : BipartitePermutationGraph) :
    bpisToDFVS G ∈ FeedbackVertexSet ↔ G ∈ BipartitePermutationIndependentSet := by
  unfold BipartitePermutationIndependentSet
  by_cases h0 : G.1 = 0
  · rw [bpisToDFVS_of_zero h0]
    simp only [mem_FeedbackVertexSet_iff, Set.mem_ofPred_eq]
    constructor
    · intro _
      refine ⟨Equiv.refl _, Equiv.refl _, fun e _ hu₁ => ?_⟩
      omega
    · intro _
      refine ⟨∅, by simp, Nat.zero_le _, Graph.isDirAcyclic_of_rank (f := fun _ => 0) ?_⟩
      intro u v huv
      simp [Graph.DirAdj, Graph.deleteVerts] at huv
  · have hn : 1 ≤ G.1 := Nat.pos_of_ne_zero h0
    rw [bpisToDFVS_of_pos hn]
    simp only [mem_FeedbackVertexSet_iff, Set.mem_ofPred_eq]
    set n := G.1
    set validE := bpisValidEdges G
    set L := validE.length
    have hvalid : ∀ e ∈ validE, e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n :=
      fun _ he => (mem_bpisValidEdges.mp he).2
    constructor
    · rintro ⟨R, _hRV, hRcard, hacyc⟩
      obtain ⟨f, _, hf⟩ := Graph.exists_rank_of_isDirAcyclic hacyc
      have hclq_inter : ∀ k : Fin (bpisNumCliques n L),
          (bpisClique n L k).card - 1 ≤ (bpisClique n L k ∩ R).card := by
        intro k
        have hle1 : (bpisClique n L k \ R).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro u hu v hv
          by_contra hne
          obtain ⟨hu_c, hu_notR⟩ := Finset.mem_sdiff.mp hu
          obtain ⟨hv_c, hv_notR⟩ := Finset.mem_sdiff.mp hv
          have hadj1 : ((bpisCoreGraph n validE).deleteVerts R).DirAdj u v :=
            Graph.dirAdj_deleteVerts.mpr ⟨bpisClique_internal_dirAdj hn validE k hu_c hv_c hne,
              hu_notR, hv_notR⟩
          have hadj2 : ((bpisCoreGraph n validE).deleteVerts R).DirAdj v u :=
            Graph.dirAdj_deleteVerts.mpr
              ⟨bpisClique_internal_dirAdj hn validE k hv_c hu_c (Ne.symm hne), hv_notR, hu_notR⟩
          have h1 := hf u v hadj1
          have h2 := hf v u hadj2
          omega
        have hpart := Finset.card_sdiff_add_card_inter (bpisClique n L k) R
        omega
      let U_inter := (Finset.univ : Finset (Fin (bpisNumCliques n L))).biUnion
        fun k => bpisClique n L k ∩ R
      have hdisj_inter : Set.PairwiseDisjoint
          (↑(Finset.univ : Finset (Fin (bpisNumCliques n L))))
          (fun k => bpisClique n L k ∩ R) := by
        intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
        exact bpisClique_pairwise_disjoint hn (Finset.mem_inter.mp hv₁).1
          (Finset.mem_inter.mp hv₂).1
      have hU_sub : U_inter ⊆ R := by
        intro v hv
        obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hv
        exact (Finset.mem_inter.mp hvk).2
      have hU_card : U_inter.card = ∑ k : Fin (bpisNumCliques n L), (bpisClique n L k ∩ R).card :=
        Finset.card_biUnion hdisj_inter
      have hsum_ge : bpisBudgetAux n L ≤
          ∑ k : Fin (bpisNumCliques n L), (bpisClique n L k ∩ R).card := by
        rw [← sum_bpisClique_card_sub_one (n := n) (L := L) hn]
        exact Finset.sum_le_sum fun k _ => hclq_inter k
      have hRcard' : R.card ≤ bpisBudgetAux n L := hRcard
      have hbudget_le_U : bpisBudgetAux n L ≤ U_inter.card := hU_card.symm ▸ hsum_ge
      have hU_le_R : U_inter.card ≤ R.card := Finset.card_le_card hU_sub
      have hR_eq_U : R = U_inter :=
        (Finset.eq_of_subset_of_card_le hU_sub (by omega)).symm
      have hsum_eq : (∑ k : Fin (bpisNumCliques n L), (bpisClique n L k ∩ R).card) =
          ∑ k : Fin (bpisNumCliques n L), ((bpisClique n L k).card - 1) := by
        rw [sum_bpisClique_card_sub_one hn, ← hU_card]
        omega
      have heq_each : ∀ k : Fin (bpisNumCliques n L),
          (bpisClique n L k ∩ R).card = (bpisClique n L k).card - 1 := by
        have h := (Finset.sum_eq_sum_iff_of_le
          (s := (Finset.univ : Finset (Fin (bpisNumCliques n L))))
          (fun k _ => hclq_inter k)).mp hsum_eq.symm
        exact fun k => (h k (Finset.mem_univ k)).symm
      have hhub_notR : ∀ v < bpisHubCard n, v ∉ R := by
        intro v hv hmem
        rw [hR_eq_U] at hmem
        obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hmem
        have hlo := (bpisClique_bounds hn k (Finset.mem_inter.mp hvk).1).1
        omega
      have hclq_surv : ∀ k : Fin (bpisNumCliques n L),
          ∃ w ∈ bpisClique n L k, w ∉ R := by
        intro k
        have h1 := (bpisClique_card hn k).1
        have heq := heq_each k
        have hpart := Finset.card_sdiff_add_card_inter (bpisClique n L k) R
        have hpos : 0 < (bpisClique n L k \ R).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
      have hrank_lt : ∀ {u v : ℕ}, (u, v) ∈ (bpisCoreGraph n validE).edges →
          u ∉ R → v ∉ R → f u < f v := by
        intro u v he huR hvR
        obtain ⟨_, hu_lt, hv_lt, _⟩ := bpisCoreGraph_edge_props hn hvalid he
        exact hf u v (Graph.dirAdj_deleteVerts.mpr
          ⟨⟨List.mem_range.mpr hu_lt, List.mem_range.mpr hv_lt, he⟩, huR, hvR⟩)
      have hub_lt : ∀ v < bpisHubCard n, v ∉ R := hhub_notR
      have hp_step : ∀ s < n, f (pVert n s) < f (pVert n (s + 1)) := by
        intro s hs
        refine hrank_lt ?_ (hub_lt _ (by simp only [pVert_val, bpisHubCard_val]; omega))
          (hub_lt _ (by simp only [pVert_val, bpisHubCard_val]; omega))
        rw [bpisCoreGraph_edges]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (mem_bpisHubEdges.mpr (Or.inl ⟨s, hs, rfl⟩))))))
      have hp_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → s₂ ≤ n → f (pVert n s₁) ≤ f (pVert n s₂) := by
        intro s₁ s₂ hle hs₂
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        induction d with
        | zero => simp
        | succ d ih =>
          exact (ih (by omega) (by omega)).trans (hp_step (s₁ + d) (by omega)).le
      have hq_step : ∀ s < n, f (qVert n s) < f (qVert n (s + 1)) := by
        intro s hs
        refine hrank_lt ?_ (hub_lt _ (by simp only [qVert_val, bpisHubCard_val]; omega))
          (hub_lt _ (by simp only [qVert_val, bpisHubCard_val]; omega))
        rw [bpisCoreGraph_edges]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (mem_bpisHubEdges.mpr (Or.inr (Or.inr (Or.inl ⟨s, hs, rfl⟩))))))))
      have hq_mono : ∀ {s₁ s₂ : ℕ}, s₁ ≤ s₂ → s₂ ≤ n → f (qVert n s₁) ≤ f (qVert n s₂) := by
        intro s₁ s₂ hle hs₂
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        induction d with
        | zero => simp
        | succ d ih =>
          exact (ih (by omega) (by omega)).trans (hq_step (s₁ + d) (by omega)).le
      have ha_chain : ∀ i < n,
          f (pVert n 0) < f (aVert n i) ∧
          f (aVert n i) < f (aPrimeVert n i) ∧
          f (aPrimeVert n i) < f (pVert n n) := by
        intro i hi
        have hmem_base : ∀ p ∈ [mkArc (pVert n 0) (aVert n i),
            mkArc (aVert n i) (aPrimeVert n i), mkArc (aPrimeVert n i) (pVert n n)],
            p ∈ (bpisCoreGraph n validE).edges := by
          intro p hp
          rw [bpisCoreGraph_edges]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _
              (mem_bpisHubEdges.mpr (Or.inr (Or.inl ⟨i, hi, hp⟩)))))))
        exact ⟨hrank_lt (hmem_base _ (.head _))
            (hub_lt _ (by simp only [pVert_val, bpisHubCard_val]; omega))
            (hub_lt _ (by simp only [aVert_val, bpisHubCard_val]; omega)),
          hrank_lt (hmem_base _ (.tail _ (.head _)))
            (hub_lt _ (by simp only [aVert_val, bpisHubCard_val]; omega))
            (hub_lt _ (by simp only [aPrimeVert_val, bpisHubCard_val]; omega)),
          hrank_lt (hmem_base _ (.tail _ (.tail _ (.head _))))
            (hub_lt _ (by simp only [aPrimeVert_val, bpisHubCard_val]; omega))
            (hub_lt _ (by simp only [pVert_val, bpisHubCard_val]; omega))⟩
      have hb_chain : ∀ i < n,
          f (qVert n 0) < f (bVert n i) ∧
          f (bVert n i) < f (bPrimeVert n i) ∧
          f (bPrimeVert n i) < f (qVert n n) := by
        intro i hi
        have hmem_base : ∀ p ∈ [mkArc (qVert n 0) (bVert n i),
            mkArc (bVert n i) (bPrimeVert n i), mkArc (bPrimeVert n i) (qVert n n)],
            p ∈ (bpisCoreGraph n validE).edges := by
          intro p hp
          rw [bpisCoreGraph_edges]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _
              (mem_bpisHubEdges.mpr (Or.inr (Or.inr (Or.inr ⟨i, hi, hp⟩))))))))
        exact ⟨hrank_lt (hmem_base _ (.head _))
            (hub_lt _ (by simp only [qVert_val, bpisHubCard_val]; omega))
            (hub_lt _ (by simp only [bVert_val, bpisHubCard_val]; omega)),
          hrank_lt (hmem_base _ (.tail _ (.head _)))
            (hub_lt _ (by simp only [bVert_val, bpisHubCard_val]; omega))
            (hub_lt _ (by simp only [bPrimeVert_val, bpisHubCard_val]; omega)),
          hrank_lt (hmem_base _ (.tail _ (.tail _ (.head _))))
            (hub_lt _ (by simp only [bPrimeVert_val, bpisHubCard_val]; omega))
            (hub_lt _ (by simp only [qVert_val, bpisHubCard_val]; omega))⟩
      have hslotL : ∀ i < n, ∀ d < n - 1,
          f (aPrimeVert n i) < f (pVert n (d + 1)) ∨ f (pVert n (d + 1)) < f (aVert n i) := by
        intro i hi d hd
        have hq : i * (n - 1) + d < n * (n - 1) := by
          calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
            _ = (i + 1) * (n - 1) := by ring
            _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
        let k : Fin (bpisNumCliques n L) := ⟨i * (n - 1) + d,
          by simp only [bpisNumCliques_val]; omega⟩
        have hk_lt : k.1 < n * (n - 1) := hq
        obtain ⟨w, hw_c, hw_notR⟩ := hclq_surv k
        have hdiv : k.1 / (n - 1) = i := by
          dsimp [k]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
        have hmod : k.1 % (n - 1) = d := by
          dsimp [k]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
        rw [bpisClique_slotL hk_lt, hdiv, hmod] at hw_c
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_c
        have hedge : ∀ p ∈ [mkArc (aPrimeVert n i) (xLVert n i d 0),
            mkArc (xLVert n i d 0) (pVert n (d + 1)),
            mkArc (pVert n (d + 1)) (xLVert n i d 1),
            mkArc (xLVert n i d 1) (aVert n i)], p ∈ (bpisCoreGraph n validE).edges := by
          intro p hp
          rw [bpisCoreGraph_edges]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_right _
              (mem_bpisSlotLEdges.mpr ⟨i, hi, d, hd, Or.inr hp⟩)))))
        rcases hw_c with rfl | rfl
        · left
          exact (hrank_lt (hedge _ (.head _))
            (hub_lt _ (by simp only [aPrimeVert_val, bpisHubCard_val]; omega)) hw_notR).trans
            (hrank_lt (hedge _ (.tail _ (.head _))) hw_notR
              (hub_lt _ (by simp only [pVert_val, bpisHubCard_val]; omega)))
        · right
          exact (hrank_lt (hedge _ (.tail _ (.tail _ (.head _))))
            (hub_lt _ (by simp only [pVert_val, bpisHubCard_val]; omega)) hw_notR).trans
            (hrank_lt (hedge _ (.tail _ (.tail _ (.tail _ (.head _))))) hw_notR
              (hub_lt _ (by simp only [aVert_val, bpisHubCard_val]; omega)))
      have hslotR : ∀ i < n, ∀ d < n - 1,
          f (bPrimeVert n i) < f (qVert n (d + 1)) ∨ f (qVert n (d + 1)) < f (bVert n i) := by
        intro i hi d hd
        have hq : i * (n - 1) + d < n * (n - 1) := by
          calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
            _ = (i + 1) * (n - 1) := by ring
            _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
        let k : Fin (bpisNumCliques n L) :=
          ⟨n * (n - 1) + (i * (n - 1) + d), by simp only [bpisNumCliques_val]; omega⟩
        obtain ⟨w, hw_c, hw_notR⟩ := hclq_surv k
        have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
        have h2 : k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
        have hsub : k.1 - n * (n - 1) = i * (n - 1) + d := by dsimp [k]; omega
        have hdiv : (i * (n - 1) + d) / (n - 1) = i := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
        have hmod : (i * (n - 1) + d) % (n - 1) = d := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
        rw [bpisClique_slotR h1 h2, hsub, hdiv, hmod] at hw_c
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_c
        have hedge : ∀ p ∈ [mkArc (bPrimeVert n i) (xRVert n i d 0),
            mkArc (xRVert n i d 0) (qVert n (d + 1)),
            mkArc (qVert n (d + 1)) (xRVert n i d 1),
            mkArc (xRVert n i d 1) (bVert n i)], p ∈ (bpisCoreGraph n validE).edges := by
          intro p hp
          rw [bpisCoreGraph_edges]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _
              (mem_bpisSlotREdges.mpr ⟨i, hi, d, hd, Or.inr hp⟩))))
        rcases hw_c with rfl | rfl
        · left
          exact (hrank_lt (hedge _ (.head _))
            (hub_lt _ (by simp only [bPrimeVert_val, bpisHubCard_val]; omega)) hw_notR).trans
            (hrank_lt (hedge _ (.tail _ (.head _))) hw_notR
              (hub_lt _ (by simp only [qVert_val, bpisHubCard_val]; omega)))
        · right
          exact (hrank_lt (hedge _ (.tail _ (.tail _ (.head _))))
            (hub_lt _ (by simp only [qVert_val, bpisHubCard_val]; omega)) hw_notR).trans
            (hrank_lt (hedge _ (.tail _ (.tail _ (.tail _ (.head _))))) hw_notR
              (hub_lt _ (by simp only [bVert_val, bpisHubCard_val]; omega)))
      let S₁ (i : Fin n) : Finset ℕ :=
        (Finset.range n).filter fun s => f (pVert n s) < f (aVert n i.1)
      have hS₁_ne : ∀ i : Fin n, (S₁ i).Nonempty := fun i =>
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (ha_chain i.1 i.2).1⟩⟩
      let σ₁ : Fin n → Fin n := fun i =>
        ⟨(S₁ i).max' (hS₁_ne i), Finset.mem_range.mp (Finset.mem_filter.mp
          (Finset.max'_mem (S₁ i) (hS₁_ne i))).1⟩
      have hσ₁_bounds : ∀ i : Fin n,
          f (pVert n (σ₁ i).1) < f (aVert n i.1) ∧
          f (aPrimeVert n i.1) < f (pVert n ((σ₁ i).1 + 1)) := by
        intro i
        have hmax_mem := Finset.max'_mem (S₁ i) (hS₁_ne i)
        refine ⟨(Finset.mem_filter.mp hmax_mem).2, ?_⟩
        by_cases htop : (σ₁ i).1 + 1 = n
        · rw [htop]; exact (ha_chain i.1 i.2).2.2
        · have hlt_n : (σ₁ i).1 + 1 < n := by have := (σ₁ i).2; omega
          have hnot_mem : (σ₁ i).1 + 1 ∉ S₁ i := fun hmem => by
            have hle := Finset.le_max' (S₁ i) ((σ₁ i).1 + 1) hmem
            change (σ₁ i).1 + 1 ≤ (σ₁ i).1 at hle
            omega
          have hnot_lt : ¬ f (pVert n ((σ₁ i).1 + 1)) < f (aVert n i.1) := fun hlt =>
            hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_n, hlt⟩)
          exact (hslotL i.1 i.2 (σ₁ i).1 (by omega)).resolve_right hnot_lt
      let S₂ (i : Fin n) : Finset ℕ :=
        (Finset.range n).filter fun s => f (qVert n s) < f (bVert n i.1)
      have hS₂_ne : ∀ i : Fin n, (S₂ i).Nonempty := fun i =>
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, (hb_chain i.1 i.2).1⟩⟩
      let σ₂ : Fin n → Fin n := fun i =>
        ⟨(S₂ i).max' (hS₂_ne i), Finset.mem_range.mp (Finset.mem_filter.mp
          (Finset.max'_mem (S₂ i) (hS₂_ne i))).1⟩
      have hσ₂_bounds : ∀ i : Fin n,
          f (qVert n (σ₂ i).1) < f (bVert n i.1) ∧
          f (bPrimeVert n i.1) < f (qVert n ((σ₂ i).1 + 1)) := by
        intro i
        have hmax_mem := Finset.max'_mem (S₂ i) (hS₂_ne i)
        refine ⟨(Finset.mem_filter.mp hmax_mem).2, ?_⟩
        by_cases htop : (σ₂ i).1 + 1 = n
        · rw [htop]; exact (hb_chain i.1 i.2).2.2
        · have hlt_n : (σ₂ i).1 + 1 < n := by have := (σ₂ i).2; omega
          have hnot_mem : (σ₂ i).1 + 1 ∉ S₂ i := fun hmem => by
            have hle := Finset.le_max' (S₂ i) ((σ₂ i).1 + 1) hmem
            change (σ₂ i).1 + 1 ≤ (σ₂ i).1 at hle
            omega
          have hnot_lt : ¬ f (qVert n ((σ₂ i).1 + 1)) < f (bVert n i.1) := fun hlt =>
            hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_n, hlt⟩)
          exact (hslotR i.1 i.2 (σ₂ i).1 (by omega)).resolve_right hnot_lt
      have hσ₁_surj : Function.Surjective σ₁ := by
        intro s
        let k : Fin (bpisNumCliques n L) :=
          ⟨2 * (n * (n - 1)) + s.1, by have := s.2; simp only [bpisNumCliques_val]; omega⟩
        obtain ⟨w, hw_c, hw_notR⟩ := hclq_surv k
        have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
        have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
        have h3 : k.1 < 2 * (n * (n - 1)) + n := by have := s.2; dsimp [k]; omega
        have hsub : k.1 - 2 * (n * (n - 1)) = s.1 := by dsimp [k]; omega
        rw [bpisClique_surjL h1 h2 h3, hsub] at hw_c
        obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hw_c
        have hi : i < n := Finset.mem_range.mp hi_mem
        refine ⟨⟨i, hi⟩, Fin.ext ?_⟩
        have hedge : ∀ p ∈ [mkArc (pVert n s.1) (mLVert n s.1 i),
            mkArc (aVert n i) (mLVert n s.1 i),
            mkArc (mLVert n s.1 i) (aPrimeVert n i),
            mkArc (mLVert n s.1 i) (pVert n (s.1 + 1))],
            p ∈ (bpisCoreGraph n validE).edges := by
          intro p hp
          rw [bpisCoreGraph_edges]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (mem_bpisSurjLEdges.mpr ⟨s.1, s.2, Or.inr ⟨i, hi, hp⟩⟩)))
        have h_ps_ap : f (pVert n s.1) < f (aPrimeVert n i) :=
          (hrank_lt (hedge _ (.head _))
            (hub_lt _ (by
              simp only [pVert_val, bpisHubCard_val]; have := s.2; omega)) hw_notR).trans
            (hrank_lt (hedge _ (.tail _ (.tail _ (.head _)))) hw_notR
              (hub_lt _ (by simp only [aPrimeVert_val, bpisHubCard_val]; omega)))
        have h_ai_ps1 : f (aVert n i) < f (pVert n (s.1 + 1)) :=
          (hrank_lt (hedge _ (.tail _ (.head _)))
            (hub_lt _ (by simp only [aVert_val, bpisHubCard_val]; omega)) hw_notR).trans
            (hrank_lt (hedge _ (.tail _ (.tail _ (.tail _ (.head _))))) hw_notR
              (hub_lt _ (by simp only [pVert_val, bpisHubCard_val]; have := s.2; omega)))
        obtain ⟨hlo_i, hhi_i⟩ := hσ₁_bounds ⟨i, hi⟩
        dsimp only at hlo_i hhi_i
        by_contra hne_s
        rcases lt_or_gt_of_ne hne_s with hlt_s | hgt_s
        · have hle_p := hp_mono (s₁ := (σ₁ ⟨i, hi⟩).1 + 1) (s₂ := s.1) (by omega) s.2.le
          omega
        · have hle_p := hp_mono (s₁ := s.1 + 1) (s₂ := (σ₁ ⟨i, hi⟩).1) (by omega)
            (σ₁ ⟨i, hi⟩).2.le
          omega
      have hσ₂_surj : Function.Surjective σ₂ := by
        intro s
        let k : Fin (bpisNumCliques n L) :=
          ⟨2 * (n * (n - 1)) + n + s.1, by have := s.2; simp only [bpisNumCliques_val]; omega⟩
        obtain ⟨w, hw_c, hw_notR⟩ := hclq_surv k
        have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
        have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
        have h3 : ¬ k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
        have h4 : k.1 < 2 * (n * (n - 1)) + 2 * n := by have := s.2; dsimp [k]; omega
        have hsub : k.1 - (2 * (n * (n - 1)) + n) = s.1 := by dsimp [k]; omega
        rw [bpisClique_surjR h1 h2 h3 h4, hsub] at hw_c
        obtain ⟨i, hi_mem, rfl⟩ := Finset.mem_image.mp hw_c
        have hi : i < n := Finset.mem_range.mp hi_mem
        refine ⟨⟨i, hi⟩, Fin.ext ?_⟩
        have hedge : ∀ p ∈ [mkArc (qVert n s.1) (mRVert n s.1 i),
            mkArc (bVert n i) (mRVert n s.1 i),
            mkArc (mRVert n s.1 i) (bPrimeVert n i),
            mkArc (mRVert n s.1 i) (qVert n (s.1 + 1))],
            p ∈ (bpisCoreGraph n validE).edges := by
          intro p hp
          rw [bpisCoreGraph_edges]
          exact List.mem_append_left _ (List.mem_append_right _
            (mem_bpisSurjREdges.mpr ⟨s.1, s.2, Or.inr ⟨i, hi, hp⟩⟩))
        have h_qs_bp : f (qVert n s.1) < f (bPrimeVert n i) :=
          (hrank_lt (hedge _ (.head _))
            (hub_lt _ (by
              simp only [qVert_val, bpisHubCard_val]; have := s.2; omega)) hw_notR).trans
            (hrank_lt (hedge _ (.tail _ (.tail _ (.head _)))) hw_notR
              (hub_lt _ (by simp only [bPrimeVert_val, bpisHubCard_val]; omega)))
        have h_bi_qs1 : f (bVert n i) < f (qVert n (s.1 + 1)) :=
          (hrank_lt (hedge _ (.tail _ (.head _)))
            (hub_lt _ (by simp only [bVert_val, bpisHubCard_val]; omega)) hw_notR).trans
            (hrank_lt (hedge _ (.tail _ (.tail _ (.tail _ (.head _))))) hw_notR
              (hub_lt _ (by simp only [qVert_val, bpisHubCard_val]; have := s.2; omega)))
        obtain ⟨hlo_i, hhi_i⟩ := hσ₂_bounds ⟨i, hi⟩
        dsimp only at hlo_i hhi_i
        by_contra hne_s
        rcases lt_or_gt_of_ne hne_s with hlt_s | hgt_s
        · have hle_q := hq_mono (s₁ := (σ₂ ⟨i, hi⟩).1 + 1) (s₂ := s.1) (by omega) s.2.le
          omega
        · have hle_q := hq_mono (s₁ := s.1 + 1) (s₂ := (σ₂ ⟨i, hi⟩).1) (by omega)
            (σ₂ ⟨i, hi⟩).2.le
          omega
      let π₁ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective σ₁ ((Fintype.bijective_iff_surjective_and_card σ₁).mpr ⟨hσ₁_surj, rfl⟩)
      let π₂ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective σ₂ ((Fintype.bijective_iff_surjective_and_card σ₂).mpr ⟨hσ₂_surj, rfl⟩)
      refine ⟨π₁, π₂, fun e he hu₁ hu₂ hv₁ hv₂ heq₁ heq₂ => ?_⟩
      have he_val : e ∈ validE := mem_bpisValidEdges.mpr ⟨he, hu₁, hu₂, hv₁, hv₂⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he_val
      let k : Fin (bpisNumCliques n L) :=
        ⟨2 * (n * (n - 1)) + 2 * n + r, by simp only [bpisNumCliques_val, L]; omega⟩
      obtain ⟨w, hw_c, hw_notR⟩ := hclq_surv k
      have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
      have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
      have h3 : ¬ k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
      have h4 : ¬ k.1 < 2 * (n * (n - 1)) + 2 * n := by dsimp [k]; omega
      have hsub : k.1 - (2 * (n * (n - 1)) + 2 * n) = r := by dsimp [k]; omega
      rw [bpisClique_conflict h1 h2 h3 h4, hsub] at hw_c
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_c
      have hedge : ∀ p ∈ [mkArc (aPrimeVert n validE[r].1.1) (cVert n r 0),
          mkArc (cVert n r 0) (pVert n validE[r].1.2),
          mkArc (pVert n (validE[r].1.2 + 1)) (cVert n r 1),
          mkArc (cVert n r 1) (aVert n validE[r].1.1),
          mkArc (bPrimeVert n validE[r].2.1) (cVert n r 2),
          mkArc (cVert n r 2) (qVert n validE[r].2.2),
          mkArc (qVert n (validE[r].2.2 + 1)) (cVert n r 3),
          mkArc (cVert n r 3) (bVert n validE[r].2.1)],
          p ∈ (bpisCoreGraph n validE).edges := by
        intro p hp
        rw [bpisCoreGraph_edges]
        refine List.mem_append_right _ (mem_bpisConflictEdges.mpr ⟨(validE[r], r), ?_, Or.inr hp⟩)
        rw [List.mem_iff_getElem]
        exact ⟨r, by simp [hr], by simp⟩
      have hs₁_eq : (σ₁ ⟨validE[r].1.1, hu₁⟩).1 = validE[r].1.2 := congrArg Fin.val heq₁
      have hs₂_eq : (σ₂ ⟨validE[r].2.1, hv₁⟩).1 = validE[r].2.2 := congrArg Fin.val heq₂
      obtain ⟨hlo₁, hhi₁⟩ := hσ₁_bounds ⟨validE[r].1.1, hu₁⟩
      obtain ⟨hlo₂, hhi₂⟩ := hσ₂_bounds ⟨validE[r].2.1, hv₁⟩
      dsimp only at hlo₁ hhi₁ hlo₂ hhi₂
      rw [hs₁_eq] at hlo₁ hhi₁
      rw [hs₂_eq] at hlo₂ hhi₂
      have ha_mid := (ha_chain validE[r].1.1 hu₁).2.1
      have hb_mid := (hb_chain validE[r].2.1 hv₁).2.1
      rcases hw_c with rfl | rfl | rfl | rfl
      · have hlt := (hrank_lt (hedge _ (.head _))
          (hub_lt _ (by simp only [aPrimeVert_val, bpisHubCard_val]; omega)) hw_notR).trans
          (hrank_lt (hedge _ (.tail _ (.head _))) hw_notR
            (hub_lt _ (by simp only [pVert_val, bpisHubCard_val]; omega)))
        omega
      · have hlt := (hrank_lt (hedge _ (.tail _ (.tail _ (.head _))))
          (hub_lt _ (by simp only [pVert_val, bpisHubCard_val]; omega)) hw_notR).trans
          (hrank_lt (hedge _ (.tail _ (.tail _ (.tail _ (.head _))))) hw_notR
            (hub_lt _ (by simp only [aVert_val, bpisHubCard_val]; omega)))
        omega
      · have hlt := (hrank_lt (hedge _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
          (hub_lt _ (by simp only [bPrimeVert_val, bpisHubCard_val]; omega)) hw_notR).trans
          (hrank_lt (hedge _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) hw_notR
            (hub_lt _ (by simp only [qVert_val, bpisHubCard_val]; omega)))
        omega
      · have hlt := (hrank_lt
          (hedge _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
          (hub_lt _ (by simp only [qVert_val, bpisHubCard_val]; omega)) hw_notR).trans
          (hrank_lt (hedge _
            (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
            hw_notR (hub_lt _ (by simp only [bVert_val, bpisHubCard_val]; omega)))
        omega
    · rintro ⟨π₁, π₂, hsat⟩
      let R : Finset ℕ := (Finset.univ : Finset (Fin (bpisNumCliques n L))).biUnion
        fun k => (bpisClique n L k).erase (bpisSurvivor hn validE π₁ π₂ k)
      have hR_verts : ∀ v ∈ R, v ∈ (bpisCoreGraph n validE).vertices := by
        intro v hv
        obtain ⟨k, _, hvk⟩ := Finset.mem_biUnion.mp hv
        exact List.mem_range.mpr
          (bpisClique_bounds hn k (Finset.erase_subset _ _ hvk)).2
      have hdisj_R : Set.PairwiseDisjoint
          (↑(Finset.univ : Finset (Fin (bpisNumCliques n L))))
          (fun k => (bpisClique n L k).erase (bpisSurvivor hn validE π₁ π₂ k)) := by
        intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => hne ?_
        exact bpisClique_pairwise_disjoint hn (Finset.erase_subset _ _ hv₁)
          (Finset.erase_subset _ _ hv₂)
      have hR_card : R.card ≤ bpisBudgetAux n L := by
        dsimp only [R]
        rw [Finset.card_biUnion hdisj_R]
        have hsum_eq : (∑ k : Fin (bpisNumCliques n L),
            ((bpisClique n L k).erase (bpisSurvivor hn validE π₁ π₂ k)).card) =
            ∑ k : Fin (bpisNumCliques n L), ((bpisClique n L k).card - 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact Finset.card_erase_of_mem (bpisSurvivor_mem hn validE π₁ π₂ k)
        rw [hsum_eq, sum_bpisClique_card_sub_one hn]
      have hnotR_iff_surv : ∀ (k : Fin (bpisNumCliques n L)) {v : ℕ},
          v ∈ bpisClique n L k → (v ∉ R ↔ v = bpisSurvivor hn validE π₁ π₂ k) := by
        intro k v hv
        constructor
        · intro hvR
          by_contra hne
          exact hvR (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
            Finset.mem_erase.mpr ⟨hne, hv⟩⟩)
        · rintro rfl hvR
          obtain ⟨k', _, hvk'⟩ := Finset.mem_biUnion.mp hvR
          obtain ⟨hne, hmem'⟩ := Finset.mem_erase.mp hvk'
          have hk_eq := bpisClique_pairwise_disjoint hn hv hmem'
          subst hk_eq
          exact hne rfl
      refine ⟨R, hR_verts, hR_card,
        Graph.isDirAcyclic_of_rank (f := bpisRank hn validE π₁ π₂) fun u v huv => ?_⟩
      obtain ⟨⟨_, _, he⟩, huR, hvR⟩ := Graph.dirAdj_deleteVerts.mp huv
      have hrank_p : ∀ s ≤ n, bpisRank hn validE π₁ π₂ (pVert n s) = 8 * s := by
        intro s hs
        have h0 : pVert n s < n + 1 := by simp only [pVert_val]; omega
        simp only [bpisRank, h0, ↓reduceDIte]
        simp only [pVert_val]
      have hrank_a : ∀ (i : ℕ) (hi : i < n),
          bpisRank hn validE π₁ π₂ (aVert n i) = 8 * (π₁ ⟨i, hi⟩).1 + 2 := by
        intro i hi
        have h0 : ¬ aVert n i < n + 1 := by simp only [aVert_val]; omega
        have h1 : aVert n i < 2 * n + 1 := by simp only [aVert_val]; omega
        simp only [bpisRank, h0, h1, ↓reduceDIte]
        suffices hfin : (⟨aVert n i - (n + 1), by omega⟩ : Fin n) = ⟨i, hi⟩ by rw [hfin]
        ext; simp only [aVert_val]; omega
      have hrank_ap : ∀ (i : ℕ) (hi : i < n),
          bpisRank hn validE π₁ π₂ (aPrimeVert n i) = 8 * (π₁ ⟨i, hi⟩).1 + 6 := by
        intro i hi
        have h0 : ¬ aPrimeVert n i < n + 1 := by simp only [aPrimeVert_val]; omega
        have h1 : ¬ aPrimeVert n i < 2 * n + 1 := by simp only [aPrimeVert_val]; omega
        have h2 : aPrimeVert n i < 3 * n + 1 := by simp only [aPrimeVert_val]; omega
        simp only [bpisRank, h0, h1, h2, ↓reduceDIte]
        suffices hfin : (⟨aPrimeVert n i - (2 * n + 1), by omega⟩ : Fin n) = ⟨i, hi⟩ by rw [hfin]
        ext; simp only [aPrimeVert_val]; omega
      have hrank_q : ∀ s ≤ n, bpisRank hn validE π₁ π₂ (qVert n s) = 8 * (n + 1 + s) := by
        intro s hs
        have h0 : ¬ qVert n s < n + 1 := by simp only [qVert_val]; omega
        have h1 : ¬ qVert n s < 2 * n + 1 := by simp only [qVert_val]; omega
        have h2 : ¬ qVert n s < 3 * n + 1 := by simp only [qVert_val]; omega
        have h3 : qVert n s < 4 * n + 2 := by simp only [qVert_val]; omega
        simp only [bpisRank, h0, h1, h2, h3, ↓reduceDIte]
        simp only [qVert_val]; omega
      have hrank_b : ∀ (i : ℕ) (hi : i < n),
          bpisRank hn validE π₁ π₂ (bVert n i) = 8 * (n + 1 + (π₂ ⟨i, hi⟩).1) + 2 := by
        intro i hi
        have h0 : ¬ bVert n i < n + 1 := by simp only [bVert_val]; omega
        have h1 : ¬ bVert n i < 2 * n + 1 := by simp only [bVert_val]; omega
        have h2 : ¬ bVert n i < 3 * n + 1 := by simp only [bVert_val]; omega
        have h3 : ¬ bVert n i < 4 * n + 2 := by simp only [bVert_val]; omega
        have h4 : bVert n i < 5 * n + 2 := by simp only [bVert_val]; omega
        simp only [bpisRank, h0, h1, h2, h3, h4, ↓reduceDIte]
        suffices hfin : (⟨bVert n i - (4 * n + 2), by omega⟩ : Fin n) = ⟨i, hi⟩ by rw [hfin]
        ext; simp only [bVert_val]; omega
      have hrank_bp : ∀ (i : ℕ) (hi : i < n),
          bpisRank hn validE π₁ π₂ (bPrimeVert n i) = 8 * (n + 1 + (π₂ ⟨i, hi⟩).1) + 6 := by
        intro i hi
        have h0 : ¬ bPrimeVert n i < n + 1 := by simp only [bPrimeVert_val]; omega
        have h1 : ¬ bPrimeVert n i < 2 * n + 1 := by simp only [bPrimeVert_val]; omega
        have h2 : ¬ bPrimeVert n i < 3 * n + 1 := by simp only [bPrimeVert_val]; omega
        have h3 : ¬ bPrimeVert n i < 4 * n + 2 := by simp only [bPrimeVert_val]; omega
        have h4 : ¬ bPrimeVert n i < 5 * n + 2 := by simp only [bPrimeVert_val]; omega
        have h5 : bPrimeVert n i < 6 * n + 2 := by simp only [bPrimeVert_val]; omega
        simp only [bpisRank, h0, h1, h2, h3, h4, h5, ↓reduceDIte]
        suffices hfin : (⟨bPrimeVert n i - (5 * n + 2), by omega⟩ : Fin n) = ⟨i, hi⟩ by rw [hfin]
        ext; simp only [bPrimeVert_val]; omega
      rw [bpisCoreGraph_edges] at he
      simp only [List.mem_append] at he
      rcases he with ((((hhub | hslL) | hslR) | hsuL) | hsuR) | hconf
      · rw [mem_bpisHubEdges] at hhub
        simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc_val, Prod.mk.injEq] at hhub
        rcases hhub with ⟨s, hs, hu_eq, hv_eq⟩ | ⟨i, hi, hp⟩ | ⟨s, hs, hu_eq, hv_eq⟩ | ⟨i, hi, hp⟩
        · rw [hu_eq, hv_eq, hrank_p s hs.le, hrank_p (s + 1) hs]; omega
        · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hrank_p 0 (Nat.zero_le n), hrank_a i hi]; omega
          · rw [hrank_a i hi, hrank_ap i hi]; omega
          · rw [hrank_ap i hi, hrank_p n le_rfl]; have := (π₁ ⟨i, hi⟩).2; omega
        · rw [hu_eq, hv_eq, hrank_q s hs.le, hrank_q (s + 1) hs]; omega
        · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hrank_q 0 (Nat.zero_le n), hrank_b i hi]; omega
          · rw [hrank_b i hi, hrank_bp i hi]; omega
          · rw [hrank_bp i hi, hrank_q n le_rfl]; have := (π₂ ⟨i, hi⟩).2; omega
      · rw [mem_bpisSlotLEdges] at hslL
        obtain ⟨i, hi, d, hd, hbi | hconn⟩ := hslL
        · rw [mem_biCliqueEdges] at hbi
          have hq : i * (n - 1) + d < n * (n - 1) := by
            calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
              _ = (i + 1) * (n - 1) := by ring
              _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
          let k : Fin (bpisNumCliques n L) := ⟨i * (n - 1) + d,
            by simp only [bpisNumCliques_val]; omega⟩
          have hk_lt : k.1 < n * (n - 1) := hq
          have hk_mem : ∀ z ∈ [xLVert n i d 0, xLVert n i d 1], z ∈ bpisClique n L k := by
            intro z hz
            have hdiv : k.1 / (n - 1) = i := by
              dsimp [k]
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt hd, Nat.zero_add]
            have hmod : k.1 % (n - 1) = d := by
              dsimp [k]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
            rw [bpisClique_slotL hk_lt, hdiv, hmod]
            simpa using hz
          have hu_eq := (hnotR_iff_surv k (hk_mem u hbi.1)).mp huR
          have hv_eq := (hnotR_iff_surv k (hk_mem v hbi.2.1)).mp hvR
          exact (hbi.2.2 (hu_eq.trans hv_eq.symm)).elim
        · have hq : i * (n - 1) + d < n * (n - 1) := by
            calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
              _ = (i + 1) * (n - 1) := by ring
              _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
          let k : Fin (bpisNumCliques n L) := ⟨i * (n - 1) + d,
            by simp only [bpisNumCliques_val]; omega⟩
          have hk_lt : k.1 < n * (n - 1) := hq
          have hdiv : k.1 / (n - 1) = i := by
            dsimp [k]
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt hd, Nat.zero_add]
          have hmod : k.1 % (n - 1) = d := by
            dsimp [k]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
          have hx0_c : xLVert n i d 0 ∈ bpisClique n L k := by
            rw [bpisClique_slotL hk_lt, hdiv, hmod]; simp
          have hx1_c : xLVert n i d 1 ∈ bpisClique n L k := by
            rw [bpisClique_slotL hk_lt, hdiv, hmod]; simp
          have hsurv_def : bpisSurvivor hn validE π₁ π₂ k =
              if (π₁ ⟨i, hi⟩).1 < d + 1 then xLVert n i d 0 else xLVert n i d 1 := by
            simp only [bpisSurvivor, hk_lt, ↓reduceDIte]
            congr 1 <;> simp [hdiv, hmod]
          have hrank_x : ∀ bit < 2, bpisRank hn validE π₁ π₂ (xLVert n i d bit) =
              if bit = 0 then 8 * (π₁ ⟨i, hi⟩).1 + 7 else 8 * (d + 1) + 1 := by
            intro bit hbit
            have c0 : ¬ xLVert n i d bit < n + 1 := by
              simp only [xLVert_val, baseSL_val, bpisHubCard_val]; omega
            have c1 : ¬ xLVert n i d bit < 2 * n + 1 := by
              simp only [xLVert_val, baseSL_val, bpisHubCard_val]; omega
            have c2 : ¬ xLVert n i d bit < 3 * n + 1 := by
              simp only [xLVert_val, baseSL_val, bpisHubCard_val]; omega
            have c3 : ¬ xLVert n i d bit < 4 * n + 2 := by
              simp only [xLVert_val, baseSL_val, bpisHubCard_val]; omega
            have c4 : ¬ xLVert n i d bit < 5 * n + 2 := by
              simp only [xLVert_val, baseSL_val, bpisHubCard_val]; omega
            have c5 : ¬ xLVert n i d bit < 6 * n + 2 := by
              simp only [xLVert_val, baseSL_val, bpisHubCard_val]; omega
            have cSL : xLVert n i d bit < baseSR n := by
              simp only [xLVert_val, baseSR_val, baseSL_val]; omega
            have hq_eq : (xLVert n i d bit - baseSL n) / 2 = k.1 := by
              simp only [xLVert_val, k]; omega
            have hb_eq : (xLVert n i d bit - baseSL n) % 2 = bit := by simp only [xLVert_val]; omega
            simp only [bpisRank, c0, c1, c2, c3, c4, c5, cSL, ↓reduceDIte]
            simp only [hq_eq, hb_eq, hdiv, hmod]
          simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc_val, Prod.mk.injEq] at hconn
          rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hsurv := (hnotR_iff_surv k hx0_c).mp hvR
            rw [hsurv_def] at hsurv
            have hlt_slot : (π₁ ⟨i, hi⟩).1 < d + 1 := by
              by_contra hge
              simp only [hge, ↓reduceIte] at hsurv
              simp only [xLVert_val] at hsurv; omega
            rw [hrank_ap i hi, hrank_x 0 (by omega)]; simp only [↓reduceIte]; omega
          · have hsurv := (hnotR_iff_surv k hx0_c).mp huR
            rw [hsurv_def] at hsurv
            have hlt_slot : (π₁ ⟨i, hi⟩).1 < d + 1 := by
              by_contra hge
              simp only [hge, ↓reduceIte] at hsurv
              simp only [xLVert_val] at hsurv; omega
            rw [hrank_x 0 (by omega), hrank_p (d + 1) (by omega)]; simp only [↓reduceIte]; omega
          · have hsurv := (hnotR_iff_surv k hx1_c).mp hvR
            rw [hsurv_def] at hsurv
            have hge_slot : ¬ (π₁ ⟨i, hi⟩).1 < d + 1 := by
              intro hlt
              simp only [hlt, ↓reduceIte] at hsurv
              simp only [xLVert_val] at hsurv; omega
            rw [hrank_p (d + 1) (by omega), hrank_x 1 (by omega)]
            simp only [Nat.one_ne_zero, ↓reduceIte]; omega
          · have hsurv := (hnotR_iff_surv k hx1_c).mp huR
            rw [hsurv_def] at hsurv
            have hge_slot : ¬ (π₁ ⟨i, hi⟩).1 < d + 1 := by
              intro hlt
              simp only [hlt, ↓reduceIte] at hsurv
              simp only [xLVert_val] at hsurv; omega
            rw [hrank_x 1 (by omega), hrank_a i hi]
            simp only [Nat.one_ne_zero, ↓reduceIte]; omega
      · rw [mem_bpisSlotREdges] at hslR
        obtain ⟨i, hi, d, hd, hbi | hconn⟩ := hslR
        · rw [mem_biCliqueEdges] at hbi
          have hq : i * (n - 1) + d < n * (n - 1) := by
            calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
              _ = (i + 1) * (n - 1) := by ring
              _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
          let k : Fin (bpisNumCliques n L) :=
            ⟨n * (n - 1) + (i * (n - 1) + d), by simp only [bpisNumCliques_val]; omega⟩
          have hk_mem : ∀ z ∈ [xRVert n i d 0, xRVert n i d 1], z ∈ bpisClique n L k := by
            intro z hz
            have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
            have h2 : k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
            have hsub : k.1 - n * (n - 1) = i * (n - 1) + d := by dsimp [k]; omega
            have hdiv : (i * (n - 1) + d) / (n - 1) = i := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
                Nat.div_eq_of_lt hd, Nat.zero_add]
            have hmod : (i * (n - 1) + d) % (n - 1) = d := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
            rw [bpisClique_slotR h1 h2, hsub, hdiv, hmod]
            simpa using hz
          have hu_eq := (hnotR_iff_surv k (hk_mem u hbi.1)).mp huR
          have hv_eq := (hnotR_iff_surv k (hk_mem v hbi.2.1)).mp hvR
          exact (hbi.2.2 (hu_eq.trans hv_eq.symm)).elim
        · have hq : i * (n - 1) + d < n * (n - 1) := by
            calc i * (n - 1) + d < i * (n - 1) + (n - 1) := by omega
              _ = (i + 1) * (n - 1) := by ring
              _ ≤ n * (n - 1) := Nat.mul_le_mul_right _ hi
          let k : Fin (bpisNumCliques n L) :=
            ⟨n * (n - 1) + (i * (n - 1) + d), by simp only [bpisNumCliques_val]; omega⟩
          have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
          have h2 : k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
          have hsub : k.1 - n * (n - 1) = i * (n - 1) + d := by dsimp [k]; omega
          have hdiv : (i * (n - 1) + d) / (n - 1) = i := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
              Nat.div_eq_of_lt hd, Nat.zero_add]
          have hmod : (i * (n - 1) + d) % (n - 1) = d := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
          have hx0_c : xRVert n i d 0 ∈ bpisClique n L k := by
            rw [bpisClique_slotR h1 h2, hsub, hdiv, hmod]; simp
          have hx1_c : xRVert n i d 1 ∈ bpisClique n L k := by
            rw [bpisClique_slotR h1 h2, hsub, hdiv, hmod]; simp
          have hsurv_def : bpisSurvivor hn validE π₁ π₂ k =
              if (π₂ ⟨i, hi⟩).1 < d + 1 then xRVert n i d 0 else xRVert n i d 1 := by
            simp only [bpisSurvivor, h1, h2, ↓reduceDIte]
            congr 1 <;> simp [hsub, hdiv, hmod]
          have hrank_x : ∀ bit < 2, bpisRank hn validE π₁ π₂ (xRVert n i d bit) =
              if bit = 0 then 8 * (n + 1 + (π₂ ⟨i, hi⟩).1) + 7 else 8 * (n + 1 + d + 1) + 1 := by
            intro bit hbit
            have c0 : ¬ xRVert n i d bit < n + 1 := by
              simp only [xRVert_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c1 : ¬ xRVert n i d bit < 2 * n + 1 := by
              simp only [xRVert_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c2 : ¬ xRVert n i d bit < 3 * n + 1 := by
              simp only [xRVert_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c3 : ¬ xRVert n i d bit < 4 * n + 2 := by
              simp only [xRVert_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c4 : ¬ xRVert n i d bit < 5 * n + 2 := by
              simp only [xRVert_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c5 : ¬ xRVert n i d bit < 6 * n + 2 := by
              simp only [xRVert_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have cSL : ¬ xRVert n i d bit < baseSR n := by simp only [xRVert_val]; omega
            have cSR : xRVert n i d bit < baseML n := by
              simp only [xRVert_val, baseML_val, baseSR_val]; omega
            have hq_eq : (xRVert n i d bit - baseSR n) / 2 = i * (n - 1) + d := by
              simp only [xRVert_val]; omega
            have hb_eq : (xRVert n i d bit - baseSR n) % 2 = bit := by simp only [xRVert_val]; omega
            simp only [bpisRank, c0, c1, c2, c3, c4, c5, cSL, cSR, ↓reduceDIte]
            simp only [hq_eq, hb_eq, hdiv, hmod]
          simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc_val, Prod.mk.injEq] at hconn
          rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hsurv := (hnotR_iff_surv k hx0_c).mp hvR
            rw [hsurv_def] at hsurv
            have hlt_slot : (π₂ ⟨i, hi⟩).1 < d + 1 := by
              by_contra hge
              simp only [hge, ↓reduceIte] at hsurv
              simp only [xRVert_val] at hsurv; omega
            rw [hrank_bp i hi, hrank_x 0 (by omega)]; simp only [↓reduceIte]; omega
          · have hsurv := (hnotR_iff_surv k hx0_c).mp huR
            rw [hsurv_def] at hsurv
            have hlt_slot : (π₂ ⟨i, hi⟩).1 < d + 1 := by
              by_contra hge
              simp only [hge, ↓reduceIte] at hsurv
              simp only [xRVert_val] at hsurv; omega
            rw [hrank_x 0 (by omega), hrank_q (d + 1) (by omega)]; simp only [↓reduceIte]; omega
          · have hsurv := (hnotR_iff_surv k hx1_c).mp hvR
            rw [hsurv_def] at hsurv
            have hge_slot : ¬ (π₂ ⟨i, hi⟩).1 < d + 1 := by
              intro hlt
              simp only [hlt, ↓reduceIte] at hsurv
              simp only [xRVert_val] at hsurv; omega
            rw [hrank_q (d + 1) (by omega), hrank_x 1 (by omega)]
            simp only [Nat.one_ne_zero, ↓reduceIte]; omega
          · have hsurv := (hnotR_iff_surv k hx1_c).mp huR
            rw [hsurv_def] at hsurv
            have hge_slot : ¬ (π₂ ⟨i, hi⟩).1 < d + 1 := by
              intro hlt
              simp only [hlt, ↓reduceIte] at hsurv
              simp only [xRVert_val] at hsurv; omega
            rw [hrank_x 1 (by omega), hrank_b i hi]
            simp only [Nat.one_ne_zero, ↓reduceIte]; omega
      · rw [mem_bpisSurjLEdges] at hsuL
        obtain ⟨s, hs, hbi | ⟨i, hi, hconn⟩⟩ := hsuL
        · rw [mem_biCliqueEdges] at hbi
          let k : Fin (bpisNumCliques n L) :=
            ⟨2 * (n * (n - 1)) + s, by simp only [bpisNumCliques_val]; omega⟩
          have hk_mem : ∀ z ∈ (List.range n).map (mLVert n s), z ∈ bpisClique n L k := by
            intro z hz
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
            have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
            have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
            have h3 : k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
            have hsub : k.1 - 2 * (n * (n - 1)) = s := by dsimp [k]; omega
            rw [bpisClique_surjL h1 h2 h3, hsub]
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (List.mem_range.mp hj))
          have hu_eq := (hnotR_iff_surv k (hk_mem u hbi.1)).mp huR
          have hv_eq := (hnotR_iff_surv k (hk_mem v hbi.2.1)).mp hvR
          exact (hbi.2.2 (hu_eq.trans hv_eq.symm)).elim
        · let k : Fin (bpisNumCliques n L) :=
            ⟨2 * (n * (n - 1)) + s, by simp only [bpisNumCliques_val]; omega⟩
          have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
          have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
          have h3 : k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
          have hsub : k.1 - 2 * (n * (n - 1)) = s := by dsimp [k]; omega
          have hm_c : mLVert n s i ∈ bpisClique n L k := by
            rw [bpisClique_surjL h1 h2 h3, hsub]
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
          have hsurv_def : bpisSurvivor hn validE π₁ π₂ k =
              mLVert n s (π₁.symm ⟨s, hs⟩).1 := by
            simp [bpisSurvivor, h1, h2, h3, hsub]
          have hrank_m : bpisRank hn validE π₁ π₂ (mLVert n s i) = 8 * s + 4 := by
            have hsn : s * n + i < n * n := by
              calc s * n + i < s * n + n := by omega
                _ = (s + 1) * n := by ring
                _ ≤ n * n := Nat.mul_le_mul_right n hs
            have c0 : ¬ mLVert n s i < n + 1 := by
              simp only [mLVert_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c1 : ¬ mLVert n s i < 2 * n + 1 := by
              simp only [mLVert_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c2 : ¬ mLVert n s i < 3 * n + 1 := by
              simp only [mLVert_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c3 : ¬ mLVert n s i < 4 * n + 2 := by
              simp only [mLVert_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c4 : ¬ mLVert n s i < 5 * n + 2 := by
              simp only [mLVert_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have c5 : ¬ mLVert n s i < 6 * n + 2 := by
              simp only [mLVert_val, baseML_val, baseSR_val, baseSL_val, bpisHubCard_val]; omega
            have cSL : ¬ mLVert n s i < baseSR n := by simp only [mLVert_val, baseML_val]; omega
            have cSR : ¬ mLVert n s i < baseML n := by simp only [mLVert_val]; omega
            have cML : mLVert n s i < baseMR n := by simp only [mLVert_val, baseMR_val]; omega
            have hdiv : (mLVert n s i - baseML n) / n = s := by
              simp only [mLVert_val]
              rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm,
                Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]
            simp only [bpisRank, c0, c1, c2, c3, c4, c5, cSL, cSR, cML, ↓reduceDIte, hdiv]
          simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc_val, Prod.mk.injEq] at hconn
          rcases hconn with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
          · rw [hu_eq, hv_eq, hrank_p s hs.le, hrank_m]; omega
          · rw [hu_eq, hv_eq]
            have hsurv := (hnotR_iff_surv k hm_c).mp (hv_eq ▸ hvR)
            rw [hsurv_def] at hsurv
            have hi_eq : i = (π₁.symm ⟨s, hs⟩).1 := by simp only [mLVert_val] at hsurv; omega
            have hπ_eq : (π₁ ⟨i, hi⟩).1 = s := by
              have : (⟨i, hi⟩ : Fin n) = π₁.symm ⟨s, hs⟩ := Fin.ext hi_eq
              rw [this, π₁.apply_symm_apply]
            rw [hrank_a i hi, hrank_m, hπ_eq]; omega
          · rw [hu_eq, hv_eq]
            have hsurv := (hnotR_iff_surv k hm_c).mp (hu_eq ▸ huR)
            rw [hsurv_def] at hsurv
            have hi_eq : i = (π₁.symm ⟨s, hs⟩).1 := by simp only [mLVert_val] at hsurv; omega
            have hπ_eq : (π₁ ⟨i, hi⟩).1 = s := by
              have : (⟨i, hi⟩ : Fin n) = π₁.symm ⟨s, hs⟩ := Fin.ext hi_eq
              rw [this, π₁.apply_symm_apply]
            rw [hrank_m, hrank_ap i hi, hπ_eq]; omega
          · rw [hu_eq, hv_eq, hrank_m, hrank_p (s + 1) hs]; omega
      · rw [mem_bpisSurjREdges] at hsuR
        obtain ⟨s, hs, hbi | ⟨i, hi, hconn⟩⟩ := hsuR
        · rw [mem_biCliqueEdges] at hbi
          let k : Fin (bpisNumCliques n L) :=
            ⟨2 * (n * (n - 1)) + n + s, by simp only [bpisNumCliques_val]; omega⟩
          have hk_mem : ∀ z ∈ (List.range n).map (mRVert n s), z ∈ bpisClique n L k := by
            intro z hz
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
            have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
            have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
            have h3 : ¬ k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
            have h4 : k.1 < 2 * (n * (n - 1)) + 2 * n := by dsimp [k]; omega
            have hsub : k.1 - (2 * (n * (n - 1)) + n) = s := by dsimp [k]; omega
            rw [bpisClique_surjR h1 h2 h3 h4, hsub]
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (List.mem_range.mp hj))
          have hu_eq := (hnotR_iff_surv k (hk_mem u hbi.1)).mp huR
          have hv_eq := (hnotR_iff_surv k (hk_mem v hbi.2.1)).mp hvR
          exact (hbi.2.2 (hu_eq.trans hv_eq.symm)).elim
        · let k : Fin (bpisNumCliques n L) :=
            ⟨2 * (n * (n - 1)) + n + s, by simp only [bpisNumCliques_val]; omega⟩
          have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
          have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
          have h3 : ¬ k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
          have h4 : k.1 < 2 * (n * (n - 1)) + 2 * n := by dsimp [k]; omega
          have hsub : k.1 - (2 * (n * (n - 1)) + n) = s := by dsimp [k]; omega
          have hm_c : mRVert n s i ∈ bpisClique n L k := by
            rw [bpisClique_surjR h1 h2 h3 h4, hsub]
            exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
          have hsurv_def : bpisSurvivor hn validE π₁ π₂ k =
              mRVert n s (π₂.symm ⟨s, hs⟩).1 := by
            simp [bpisSurvivor, h1, h2, h3, h4, hsub]
          have hrank_m : bpisRank hn validE π₁ π₂ (mRVert n s i) = 8 * (n + 1 + s) + 4 := by
            have hsn : s * n + i < n * n := by
              calc s * n + i < s * n + n := by omega
                _ = (s + 1) * n := by ring
                _ ≤ n * n := Nat.mul_le_mul_right n hs
            have c0 : ¬ mRVert n s i < n + 1 := by
              simp only [mRVert_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c1 : ¬ mRVert n s i < 2 * n + 1 := by
              simp only [mRVert_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c2 : ¬ mRVert n s i < 3 * n + 1 := by
              simp only [mRVert_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c3 : ¬ mRVert n s i < 4 * n + 2 := by
              simp only [mRVert_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c4 : ¬ mRVert n s i < 5 * n + 2 := by
              simp only [mRVert_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c5 : ¬ mRVert n s i < 6 * n + 2 := by
              simp only [mRVert_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have cSL : ¬ mRVert n s i < baseSR n := by
              simp only [mRVert_val, baseMR_val, baseML_val]; omega
            have cSR : ¬ mRVert n s i < baseML n := by simp only [mRVert_val, baseMR_val]; omega
            have cML : ¬ mRVert n s i < baseMR n := by simp only [mRVert_val]; omega
            have cMR : mRVert n s i < baseK n := by simp only [mRVert_val, baseK_val]; omega
            have hdiv : (mRVert n s i - baseMR n) / n = s := by
              simp only [mRVert_val]
              rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm,
                Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hi, Nat.zero_add]
            simp only [bpisRank, c0, c1, c2, c3, c4, c5, cSL, cSR, cML, cMR, ↓reduceDIte, hdiv]
          simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc_val, Prod.mk.injEq] at hconn
          rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hrank_q s hs.le, hrank_m]; omega
          · have hsurv := (hnotR_iff_surv k hm_c).mp hvR
            rw [hsurv_def] at hsurv
            have hi_eq : i = (π₂.symm ⟨s, hs⟩).1 := by simp only [mRVert_val] at hsurv; omega
            have hπ_eq : (π₂ ⟨i, hi⟩).1 = s := by
              have : (⟨i, hi⟩ : Fin n) = π₂.symm ⟨s, hs⟩ := Fin.ext hi_eq
              rw [this, π₂.apply_symm_apply]
            rw [hrank_b i hi, hrank_m, hπ_eq]; omega
          · have hsurv := (hnotR_iff_surv k hm_c).mp huR
            rw [hsurv_def] at hsurv
            have hi_eq : i = (π₂.symm ⟨s, hs⟩).1 := by simp only [mRVert_val] at hsurv; omega
            have hπ_eq : (π₂ ⟨i, hi⟩).1 = s := by
              have : (⟨i, hi⟩ : Fin n) = π₂.symm ⟨s, hs⟩ := Fin.ext hi_eq
              rw [this, π₂.apply_symm_apply]
            rw [hrank_m, hrank_bp i hi, hπ_eq]; omega
          · rw [hrank_m, hrank_q (s + 1) hs]; omega
      · rw [mem_bpisConflictEdges] at hconf
        obtain ⟨⟨e, r⟩, her, hbi | hconn⟩ := hconf
        · obtain ⟨idx, hidx, heq_er⟩ := List.mem_iff_getElem.mp her
          simp only [List.length_zipIdx] at hidx
          simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq_er
          obtain ⟨rfl, rfl⟩ := heq_er
          rw [mem_biCliqueEdges] at hbi
          let k : Fin (bpisNumCliques n L) :=
            ⟨2 * (n * (n - 1)) + 2 * n + idx, by simp only [bpisNumCliques_val, L]; omega⟩
          have hk_mem : ∀ z ∈ [cVert n idx 0, cVert n idx 1, cVert n idx 2, cVert n idx 3],
              z ∈ bpisClique n L k := by
            intro z hz
            have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
            have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
            have h3 : ¬ k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
            have h4 : ¬ k.1 < 2 * (n * (n - 1)) + 2 * n := by dsimp [k]; omega
            have hsub : k.1 - (2 * (n * (n - 1)) + 2 * n) = idx := by dsimp [k]; omega
            rw [bpisClique_conflict h1 h2 h3 h4, hsub]
            simpa using hz
          have hu_eq := (hnotR_iff_surv k (hk_mem u hbi.1)).mp huR
          have hv_eq := (hnotR_iff_surv k (hk_mem v hbi.2.1)).mp hvR
          exact (hbi.2.2 (hu_eq.trans hv_eq.symm)).elim
        · obtain ⟨idx, hidx, heq_er⟩ := List.mem_iff_getElem.mp her
          simp only [List.length_zipIdx] at hidx
          simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq_er
          obtain ⟨rfl, rfl⟩ := heq_er
          have he_mem_val : validE[idx] ∈ validE := List.getElem_mem hidx
          obtain ⟨he_G, hu₁, hu₂, hv₁, hv₂⟩ := mem_bpisValidEdges.mp he_mem_val
          have hve : validE[idx].1.1 < n ∧ validE[idx].1.2 < n ∧
              validE[idx].2.1 < n ∧ validE[idx].2.2 < n := ⟨hu₁, hu₂, hv₁, hv₂⟩
          have hnot_both : ¬ ((π₁ ⟨validE[idx].1.1, hu₁⟩).1 = validE[idx].1.2 ∧
              (π₂ ⟨validE[idx].2.1, hv₁⟩).1 = validE[idx].2.2) := by
            rintro ⟨hs1, hs2⟩
            exact hsat validE[idx] he_G hu₁ hu₂ hv₁ hv₂ (Fin.ext hs1) (Fin.ext hs2)
          let k : Fin (bpisNumCliques n L) :=
            ⟨2 * (n * (n - 1)) + 2 * n + idx, by simp only [bpisNumCliques_val, L]; omega⟩
          have h1 : ¬ k.1 < n * (n - 1) := by dsimp [k]; omega
          have h2 : ¬ k.1 < 2 * (n * (n - 1)) := by dsimp [k]; omega
          have h3 : ¬ k.1 < 2 * (n * (n - 1)) + n := by dsimp [k]; omega
          have h4 : ¬ k.1 < 2 * (n * (n - 1)) + 2 * n := by dsimp [k]; omega
          have hsub : k.1 - (2 * (n * (n - 1)) + 2 * n) = idx := by dsimp [k]; omega
          have hc_mem : ∀ sub < 4, cVert n idx sub ∈ bpisClique n L k := by
            intro sub hsub4
            rw [bpisClique_conflict h1 h2 h3 h4, hsub]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            interval_cases sub <;> simp
          have hsurv_def : bpisSurvivor hn validE π₁ π₂ k =
              if (π₁ ⟨validE[idx].1.1, hu₁⟩).1 < validE[idx].1.2 then cVert n idx 0
              else if validE[idx].1.2 < (π₁ ⟨validE[idx].1.1, hu₁⟩).1 then cVert n idx 1
              else if (π₂ ⟨validE[idx].2.1, hv₁⟩).1 < validE[idx].2.2 then cVert n idx 2
              else cVert n idx 3 := by
            simp only [bpisSurvivor, h1, h2, h3, h4, ↓reduceDIte]
            have haux : ∀ (r' : ℕ) (hr' : r' < validE.length), r' = idx →
                (let e := validE[r']
                 if hvalid_e : e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n then
                   if (π₁ ⟨e.1.1, hvalid_e.1⟩).1 < e.1.2 then cVert n r' 0
                   else if e.1.2 < (π₁ ⟨e.1.1, hvalid_e.1⟩).1 then cVert n r' 1
                   else if (π₂ ⟨e.2.1, hvalid_e.2.2.1⟩).1 < e.2.2 then cVert n r' 2
                   else cVert n r' 3
                 else cVert n r' 0) =
                if (π₁ ⟨validE[idx].1.1, hu₁⟩).1 < validE[idx].1.2 then cVert n idx 0
                else if validE[idx].1.2 < (π₁ ⟨validE[idx].1.1, hu₁⟩).1 then cVert n idx 1
                else if (π₂ ⟨validE[idx].2.1, hv₁⟩).1 < validE[idx].2.2 then cVert n idx 2
                else cVert n idx 3 := by
              rintro r' hr' rfl
              dsimp only
              simp only [hve, and_self, ↓reduceDIte]
            exact haux (k.1 - (2 * (n * (n - 1)) + 2 * n)) _ hsub
          have hrank_c : ∀ sub < 4, bpisRank hn validE π₁ π₂ (cVert n idx sub) =
              if sub = 0 then 8 * (π₁ ⟨validE[idx].1.1, hu₁⟩).1 + 7
              else if sub = 1 then 8 * (validE[idx].1.2 + 1) + 1
              else if sub = 2 then 8 * (n + 1 + (π₂ ⟨validE[idx].2.1, hv₁⟩).1) + 7
              else 8 * (n + 1 + validE[idx].2.2 + 1) + 1 := by
            intro sub hsub4
            have c0 : ¬ cVert n idx sub < n + 1 := by
              simp only [cVert_val, baseK_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c1 : ¬ cVert n idx sub < 2 * n + 1 := by
              simp only [cVert_val, baseK_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c2 : ¬ cVert n idx sub < 3 * n + 1 := by
              simp only [cVert_val, baseK_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c3 : ¬ cVert n idx sub < 4 * n + 2 := by
              simp only [cVert_val, baseK_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c4 : ¬ cVert n idx sub < 5 * n + 2 := by
              simp only [cVert_val, baseK_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have c5 : ¬ cVert n idx sub < 6 * n + 2 := by
              simp only [cVert_val, baseK_val, baseMR_val, baseML_val, baseSR_val,
                baseSL_val, bpisHubCard_val]
              omega
            have cSL : ¬ cVert n idx sub < baseSR n := by
              simp only [cVert_val, baseK_val, baseMR_val, baseML_val]; omega
            have cSR : ¬ cVert n idx sub < baseML n := by
              simp only [cVert_val, baseK_val, baseMR_val]; omega
            have cML : ¬ cVert n idx sub < baseMR n := by simp only [cVert_val, baseK_val]; omega
            have cMR : ¬ cVert n idx sub < baseK n := by simp only [cVert_val]; omega
            have hr_eq : (cVert n idx sub - baseK n) / 4 = idx := by simp only [cVert_val]; omega
            have hs_eq : (cVert n idx sub - baseK n) % 4 = sub := by simp only [cVert_val]; omega
            simp only [bpisRank, c0, c1, c2, c3, c4, c5, cSL, cSR, cML, cMR, ↓reduceDIte]
            have haux_r : ∀ (r' s' : ℕ), r' = idx → s' = sub →
                (if hr : r' < validE.length then
                   let e := validE[r']
                   if hve' : e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n then
                     if s' = 0 then 8 * (π₁ ⟨e.1.1, hve'.1⟩).1 + 7
                     else if s' = 1 then 8 * (e.1.2 + 1) + 1
                     else if s' = 2 then 8 * (n + 1 + (π₂ ⟨e.2.1, hve'.2.2.1⟩).1) + 7
                     else 8 * (n + 1 + e.2.2 + 1) + 1
                   else 0
                 else 0) =
                if sub = 0 then 8 * (π₁ ⟨validE[idx].1.1, hu₁⟩).1 + 7
                else if sub = 1 then 8 * (validE[idx].1.2 + 1) + 1
                else if sub = 2 then 8 * (n + 1 + (π₂ ⟨validE[idx].2.1, hv₁⟩).1) + 7
                else 8 * (n + 1 + validE[idx].2.2 + 1) + 1 := by
              rintro r' s' rfl rfl
              simp only [hidx, hve, and_self, ↓reduceDIte]
            exact haux_r _ _ hr_eq hs_eq
          have hc0_r : bpisRank hn validE π₁ π₂ (cVert n idx 0) =
              8 * (π₁ ⟨validE[idx].1.1, hu₁⟩).1 + 7 := by rw [hrank_c 0 (by omega)]; simp
          have hc1_r : bpisRank hn validE π₁ π₂ (cVert n idx 1) =
              8 * (validE[idx].1.2 + 1) + 1 := by rw [hrank_c 1 (by omega)]; simp
          have hc2_r : bpisRank hn validE π₁ π₂ (cVert n idx 2) =
              8 * (n + 1 + (π₂ ⟨validE[idx].2.1, hv₁⟩).1) + 7 := by
            rw [hrank_c 2 (by omega)]; simp
          have hc3_r : bpisRank hn validE π₁ π₂ (cVert n idx 3) =
              8 * (n + 1 + validE[idx].2.2 + 1) + 1 := by rw [hrank_c 3 (by omega)]; simp
          have hcv_inj : ∀ {j₁ j₂ : ℕ}, cVert n idx j₁ = cVert n idx j₂ → j₁ = j₂ := by
            intro j₁ j₂ h; simp only [cVert_val] at h; omega
          simp only [List.mem_cons, List.not_mem_nil, or_false, mkArc_val, Prod.mk.injEq] at hconn
          rcases hconn with ⟨hu_c, hv_c⟩ | ⟨hu_c, hv_c⟩ | ⟨hu_c, hv_c⟩ | ⟨hu_c, hv_c⟩ |
            ⟨hu_c, hv_c⟩ | ⟨hu_c, hv_c⟩ | ⟨hu_c, hv_c⟩ | ⟨hu_c, hv_c⟩
          · have hsurv := (hnotR_iff_surv k (hc_mem 0 (by omega))).mp (hv_c ▸ hvR)
            rw [hsurv_def] at hsurv
            have hlt_c : (π₁ ⟨validE[idx].1.1, hu₁⟩).1 < validE[idx].1.2 := by
              by_contra hge; split_ifs at hsurv <;> (have := hcv_inj hsurv; omega)
            rw [hu_c, hv_c, hrank_ap _ hu₁, hc0_r]; omega
          · have hsurv := (hnotR_iff_surv k (hc_mem 0 (by omega))).mp (hu_c ▸ huR)
            rw [hsurv_def] at hsurv
            have hlt_c : (π₁ ⟨validE[idx].1.1, hu₁⟩).1 < validE[idx].1.2 := by
              by_contra hge; split_ifs at hsurv <;> (have := hcv_inj hsurv; omega)
            rw [hu_c, hv_c, hc0_r, hrank_p _ hu₂.le]; omega
          · have hsurv := (hnotR_iff_surv k (hc_mem 1 (by omega))).mp (hv_c ▸ hvR)
            rw [hsurv_def] at hsurv
            have hlt_c : validE[idx].1.2 < (π₁ ⟨validE[idx].1.1, hu₁⟩).1 := by
              by_contra hge; split_ifs at hsurv <;> (have := hcv_inj hsurv; omega)
            rw [hu_c, hv_c, hrank_p _ hu₂, hc1_r]; omega
          · have hsurv := (hnotR_iff_surv k (hc_mem 1 (by omega))).mp (hu_c ▸ huR)
            rw [hsurv_def] at hsurv
            have hlt_c : validE[idx].1.2 < (π₁ ⟨validE[idx].1.1, hu₁⟩).1 := by
              by_contra hge; split_ifs at hsurv <;> (have := hcv_inj hsurv; omega)
            rw [hu_c, hv_c, hc1_r, hrank_a _ hu₁]; omega
          · have hsurv := (hnotR_iff_surv k (hc_mem 2 (by omega))).mp (hv_c ▸ hvR)
            rw [hsurv_def] at hsurv
            have hlt_c : (π₂ ⟨validE[idx].2.1, hv₁⟩).1 < validE[idx].2.2 := by
              by_contra hge; split_ifs at hsurv <;> (have := hcv_inj hsurv; omega)
            rw [hu_c, hv_c, hrank_bp _ hv₁, hc2_r]; omega
          · have hsurv := (hnotR_iff_surv k (hc_mem 2 (by omega))).mp (hu_c ▸ huR)
            rw [hsurv_def] at hsurv
            have hlt_c : (π₂ ⟨validE[idx].2.1, hv₁⟩).1 < validE[idx].2.2 := by
              by_contra hge; split_ifs at hsurv <;> (have := hcv_inj hsurv; omega)
            rw [hu_c, hv_c, hc2_r, hrank_q _ hv₂.le]; omega
          · have hsurv := (hnotR_iff_surv k (hc_mem 3 (by omega))).mp (hv_c ▸ hvR)
            rw [hsurv_def] at hsurv
            have hlt_c : validE[idx].2.2 < (π₂ ⟨validE[idx].2.1, hv₁⟩).1 := by
              by_contra hge; split_ifs at hsurv <;> (have := hcv_inj hsurv; omega)
            rw [hu_c, hv_c, hrank_q _ hv₂, hc3_r]; omega
          · have hsurv := (hnotR_iff_surv k (hc_mem 3 (by omega))).mp (hu_c ▸ huR)
            rw [hsurv_def] at hsurv
            have hlt_c : validE[idx].2.2 < (π₂ ⟨validE[idx].2.1, hv₁⟩).1 := by
              by_contra hge; split_ifs at hsurv <;> (have := hcv_inj hsurv; omega)
            rw [hu_c, hv_c, hc3_r, hrank_b _ hv₁]; omega

end Correctness

/-! ### Star tree decomposition and linear treewidth bound (`fvsTreewidth_bpisToDFVS_le`) -/

section TreewidthBound

/-- Explicit star `RootedTreeDecomposition` of `(bpisCoreGraph n validE).induced` of width at most
`7 * n + 5` (`n ≥ 1`). -/
def bpisCoreRootedTD {n : ℕ} (hn : 1 ≤ n) (validE : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hvalid : ∀ e ∈ validE, e.1.1 < n ∧ e.1.2 < n ∧ e.2.1 < n ∧ e.2.2 < n) :
    (bpisCoreGraph n validE).induced.RootedTreeDecomposition (bpisNumCliques n validE.length) where
  parent _ := 0
  parent_zero := rfl
  parent_lt i hi := Fin.pos_iff_ne_zero.mpr hi
  bag i :=
    if h0 : i = 0 then
      Finset.univ.filter fun v => v.1 < bpisHubCard n
    else
      Finset.univ.filter fun v =>
        v.1 < bpisHubCard n ∨ v.1 ∈ bpisClique n validE.length (i.pred h0)
  exists_mem_bag v := by
    by_cases hv : v.1 < bpisHubCard n
    · exact ⟨0, by simp [hv]⟩
    · have hv_lt : v.1 < bpisTotalVertsAux n validE.length := List.mem_range.mp v.2
      obtain ⟨k, hvk⟩ := exists_mem_bpisClique hn (not_lt.mp hv) hv_lt
      refine ⟨k.succ, ?_⟩
      simp [Fin.succ_ne_zero, hvk]
  exists_adj_mem_bag u v hadj := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
    have hprops :
        (u.1 < bpisHubCard n ∧ v.1 < bpisHubCard n) ∨
        ∃ k : Fin (bpisNumCliques n validE.length),
          (u.1 < bpisHubCard n ∨ u.1 ∈ bpisClique n validE.length k) ∧
          (v.1 < bpisHubCard n ∨ v.1 ∈ bpisClique n validE.length k) := by
      rcases hadj.2 with huv | hvu
      · exact (bpisCoreGraph_edge_props hn hvalid huv).2.2.2
      · obtain ⟨_, _, _, hsym⟩ := bpisCoreGraph_edge_props hn hvalid hvu
        rcases hsym with ⟨hvH, huH⟩ | ⟨k, hvK, huK⟩
        · exact Or.inl ⟨huH, hvH⟩
        · exact Or.inr ⟨k, huK, hvK⟩
    rcases hprops with ⟨huH, hvH⟩ | ⟨k, huK, hvK⟩
    · exact ⟨0, by simp [huH], by simp [hvH]⟩
    · refine ⟨k.succ, ?_, ?_⟩ <;> simp [Fin.succ_ne_zero, huK, hvK]
  top_unique v i j hvi hti hvj htj := by
    by_cases hvH : v.1 < bpisHubCard n
    · have hi0 : i = 0 := by
        rcases hti with h0 | hnot
        · exact h0
        · exact (hnot (by simp [hvH])).elim
      have hj0 : j = 0 := by
        rcases htj with h0 | hnot
        · exact h0
        · exact (hnot (by simp [hvH])).elim
      exact hi0.trans hj0.symm
    · have hi_ne : i ≠ 0 := by
        intro h0; subst h0; simp [hvH] at hvi
      have hj_ne : j ≠ 0 := by
        intro h0; subst h0; simp [hvH] at hvj
      simp only [hi_ne, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, hvH,
        false_or] at hvi
      simp only [hj_ne, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, hvH,
        false_or] at hvj
      have hpred_eq : i.pred hi_ne = j.pred hj_ne :=
        bpisClique_pairwise_disjoint hn hvi hvj
      rw [← Fin.succ_pred i hi_ne, ← Fin.succ_pred j hj_ne, hpred_eq]

/-- Linear treewidth bound on `bpisToDFVS G`: `fvsTreewidth (bpisToDFVS G) ≤ 7 * G.1 + 5`. -/
theorem fvsTreewidth_bpisToDFVS_le (G : BipartitePermutationGraph) :
    fvsTreewidth (bpisToDFVS G) ≤ 7 * G.1 + 5 := by
  rw [fvsTreewidth_eq_treewidth]
  by_cases h0 : G.1 = 0
  · rw [bpisToDFVS_of_zero h0]
    have : IsEmpty {v : ℕ // v ∈ ({ vertices := [], edges := [] } : Graph).vertices} :=
      ⟨fun ⟨_, hv⟩ => List.not_mem_nil hv⟩
    have hcard : Fintype.card {v : ℕ // v ∈ ({ vertices := [], edges := [] } : Graph).vertices} =
        0 := Fintype.card_eq_zero
    have htw := SimpleGraph.treewidth_le_card
      (G := ({ vertices := [], edges := [] } : Graph).induced)
    rw [hcard] at htw
    exact htw.trans (Nat.zero_le _)
  · have hn : 1 ≤ G.1 := Nat.pos_of_ne_zero h0
    rw [bpisToDFVS_of_pos hn]
    have hval : ∀ e ∈ bpisValidEdges G,
        e.1.1 < G.1 ∧ e.1.2 < G.1 ∧ e.2.1 < G.1 ∧ e.2.2 < G.1 :=
      fun _ he => (mem_bpisValidEdges.mp he).2
    let R := bpisCoreRootedTD hn (bpisValidEdges G) hval
    refine (SimpleGraph.treewidth_le_width R.toTreeDecomposition).trans ?_
    rw [R.width_toTreeDecomposition, R.width_le_iff]
    intro i
    dsimp only [R, bpisCoreRootedTD]
    let f : {v // v ∈ (bpisCoreGraph G.1 (bpisValidEdges G)).vertices} → ℕ := Subtype.val
    have hf : Function.Injective f := Subtype.val_injective
    have hhub_eq : bpisHubCard G.1 = 6 * G.1 + 2 := bpisHubCard_val G.1
    split_ifs with hi0
    · have hsub : (Finset.univ.filter fun v :
          {v // v ∈ (bpisCoreGraph G.1 (bpisValidEdges G)).vertices} =>
          v.1 < bpisHubCard G.1).image f ⊆ Finset.range (bpisHubCard G.1) := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
      have hcard := (Finset.card_image_of_injective _ hf).symm.trans_le (Finset.card_le_card hsub)
      rw [Finset.card_range] at hcard
      omega
    · set k := i.pred hi0
      have hsub : (Finset.univ.filter fun v :
          {v // v ∈ (bpisCoreGraph G.1 (bpisValidEdges G)).vertices} =>
          v.1 < bpisHubCard G.1 ∨
            v.1 ∈ bpisClique G.1 (bpisValidEdges G).length k).image f ⊆
          Finset.range (bpisHubCard G.1) ∪ bpisClique G.1 (bpisValidEdges G).length k := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        rcases (Finset.mem_filter.mp hv).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr h1)
        · exact Finset.mem_union_right _ h2
      have hcard := (Finset.card_image_of_injective _ hf).symm.trans_le
        ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
      rw [Finset.card_range] at hcard
      have hclq := (bpisClique_card (L := (bpisValidEdges G).length) hn k).2.1
      omega

end TreewidthBound

/-! ### Arithmetic $k \log_2 k$ rescaling (`dfvs_eth_lower_bound`) -/

section ETHLowerBound

/-- Linear growth of $k \le c \cdot n + c_0$ implies linear growth of $k \log_2 k$ in $n \log_2 n$
with an explicit constant. -/
theorem mul_log_le_of_linear {k n a b : ℕ} (hk : k ≤ a * n + b) :
    k * Nat.log 2 k ≤
      (2 * (a + b + 2) * (Nat.log 2 (a + b + 2) + 2)) * (n * Nat.log 2 n) +
        (a + b + 2) * (Nat.log 2 (a + b + 2) + 2) := by
  set M := a + b + 2
  rcases le_or_gt n 1 with hn1 | hn2
  · have hkM : k ≤ M := by dsimp [M]; nlinarith
    have hlogM : Nat.log 2 k ≤ Nat.log 2 M + 2 :=
      (Nat.log_mono_right hkM).trans (by omega)
    calc k * Nat.log 2 k
        ≤ M * (Nat.log 2 M + 2) := Nat.mul_le_mul hkM hlogM
      _ ≤ (2 * M * (Nat.log 2 M + 2)) * (n * Nat.log 2 n) + M * (Nat.log 2 M + 2) := by omega
  · have hlog_n_pos : 1 ≤ Nat.log 2 n := Nat.log_pos Nat.one_lt_two hn2
    have hk_le_Mn : k ≤ M * n := by dsimp [M]; nlinarith
    set e := Nat.log 2 M + 1
    have hM_le_pow : M ≤ 2 ^ e := (Nat.lt_pow_succ_log_self Nat.one_lt_two M).le
    have hk_le_pow : k ≤ 2 ^ e * n := hk_le_Mn.trans (Nat.mul_le_mul_right n hM_le_pow)
    have hlog_pow : ∀ t : ℕ, Nat.log 2 (2 ^ t * n) = Nat.log 2 n + t := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hpos : 2 ^ t * n ≠ 0 := by positivity
        rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_comm 2 _,
          Nat.log_mul_base Nat.one_lt_two hpos, ih]
        omega
    have hlog_k : Nat.log 2 k ≤ (e + 1) * Nat.log 2 n := by
      calc Nat.log 2 k
          ≤ Nat.log 2 (2 ^ e * n) := Nat.log_mono_right hk_le_pow
        _ = Nat.log 2 n + e := hlog_pow e
        _ ≤ Nat.log 2 n + e * Nat.log 2 n := by nlinarith
        _ = (e + 1) * Nat.log 2 n := by ring
    calc k * Nat.log 2 k
        ≤ (M * n) * ((e + 1) * Nat.log 2 n) := Nat.mul_le_mul hk_le_Mn hlog_k
      _ = (M * (e + 1)) * (n * Nat.log 2 n) := by ring
      _ ≤ (2 * M * (Nat.log 2 M + 2)) * (n * Nat.log 2 n) + M * (Nat.log 2 M + 2) := by
          refine Nat.le_add_right_of_le (Nat.mul_le_mul_right (n * Nat.log 2 n) ?_)
          change M * (Nat.log 2 M + 2) ≤ (2 * M) * (Nat.log 2 M + 2)
          exact Nat.mul_le_mul_right (Nat.log 2 M + 2) (Nat.le_mul_of_pos_left M Nat.zero_lt_two)

/-- **Unconditional Subexponential-Time Transfer (`BPIS ← DFVS`)**: if `DFVS` is decidable in time
$2^{o(k \log k)}$ parameterized by underlying treewidth $k = \mathrm{fvsTreewidth}(x)$, then
`BipartitePermutationIndependentSet` is decidable in time $2^{o(n \log n)}$. -/
theorem decidableInSubexpTime_bpis_of_dfvs_treewidth
    (h : DecidableInSubexpTime FeedbackVertexSet encFeedbackVertexSet
      fun x => fvsTreewidth x * Nat.log 2 (fvsTreewidth x)) :
    DecidableInSubexpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      fun G => G.1 * Nat.log 2 G.1 := by
  refine h.of_reduction computableInPolyTime_bpisToDFVS
    (fun G => (bpisToDFVS_mem_iff G).symm) (c := 140) fun G => ?_
  have hlin := mul_log_le_of_linear (fvsTreewidth_bpisToDFVS_le G)
  have hlog14 : Nat.log 2 (7 + 5 + 2) = 3 := by decide
  rw [hlog14] at hlin
  omega

/-- assuming the Exponential Time Hypothesis (`ETH`), **Directed Feedback Vertex Set (`DFVS`)**
parameterized by the treewidth $k$ of the underlying undirected graph cannot be decided in
$2^{o(k \log k)} \cdot \mathrm{poly}(|x|)$ time. -/
theorem dfvs_eth_lower_bound (hETH : ETH) :
    ¬ DecidableInSubexpTime FeedbackVertexSet encFeedbackVertexSet
      fun x => fvsTreewidth x * Nat.log 2 (fvsTreewidth x) :=
  fun hsub => hETH.not_decidableInSubexpTime_BipartitePermutationIndependentSet
    (decidableInSubexpTime_bpis_of_dfvs_treewidth hsub)

/-- **Satisfiability Hypothesis (`SH`) companion lower bound for `DFVS`**: under `SH`, for every
$0 < p < 1$, `DFVS` parameterized by underlying treewidth $k$ has no $2^{O(k^p)} \cdot
\mathrm{poly}(|x|)$-time algorithm. -/
theorem dfvs_sh_lower_bound (hSH : SH) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ¬ DecidableInPowerExpTime FeedbackVertexSet encFeedbackVertexSet fvsTreewidth p := by
  intro hFast
  apply hSH.not_decidableInPowerExpTime_BipartitePermutationIndependentSet hp hp1
  have hsize : ∀ G : BipartitePermutationGraph,
      (fvsTreewidth (bpisToDFVS G) + 1 : ℝ) ≤ (7 + 1 : ℝ) * (G.1 + 1 : ℝ) ^ (1 : ℝ) := by
    intro G
    rw [Real.rpow_one]
    have htw := fvsTreewidth_bpisToDFVS_le G
    exact_mod_cast (show fvsTreewidth (bpisToDFVS G) + 1 ≤ 8 * (G.1 + 1) by omega)
  simpa only [one_mul] using hFast.of_polyTime_reduction computableInPolyTime_bpisToDFVS
    (fun G => (bpisToDFVS_mem_iff G).symm) hsize zero_le_one hp.le

end ETHLowerBound

end CslibFrontier.Computability.Complexity.FineGrained.FeedbackVertexSet
