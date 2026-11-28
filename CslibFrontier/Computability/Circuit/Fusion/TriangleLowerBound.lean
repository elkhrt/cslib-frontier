/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Fusion.Cyclic.Compiler
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic-Up-to-Polylog Pair-Cover and Cyclic Monotone Lower Bound for 3-Clique

This module proves an `Ω(n ^ 3 / (log n) ^ 3)` (and hence `Ω(n ^ 3 / (log n) ^ 4)`) lower bound
on the unrestricted monotone `pairCoverComplexity` — and consequently on the fan-in two AND-gate
cost `CyclicCircuit.ecomplexityFrom` of monotone cyclic Boolean circuits — for every Boolean
function on `n`-vertex graphs separating `3`-cliques from `2`-colorable graphs (in particular,
`Cslib.Circuits.clique n 3`).

## Method

Given a monotone `PairCover` of length `k`, we extract a `k`-rule monotone propagation system
with `2 * k + 1` unbounded-fanin disjunctions and `k` binary conjunctions, and compute its Kleene
least fixed point inside the finite lattice `ApproxGraph n r` consisting of `⊤` together with all
edge-sets on `Fin n` having maximum degree `< r` and matching number `< r` (hence at most
`2 * (r - 1) ^ 2` edges).

* **Positive error**: every triangle (`3`-subset of `Fin n`) rejected by the fixed-point output
  approximator must be a positive error at one of the `k` conjunction gates, contributing at most
  `4 * r ^ 3` triangles per gate, while an `r`-small output graph accepts at most `2 * r ^ 2 * n`
  triangles.
* **Negative error**: each of the `2 * k + 1` disjunction nodes jumps to `⊤` for the first time
  at a unique Kleene iteration `t₀`, either by inheriting `⊤` from an operand (zero new error) or
  by containing a fixed `r`-star or `r`-matching, which leaves at most `2 ^ (n - r)` bichromatic
  `2`-colorings uncovered.

Choosing `r = 3 * (Nat.log 2 n + 1)` yields the finite lower bound
`n ^ 3 ≤ 56 * k * (3 * (Nat.log 2 n + 1)) ^ 3` and the real lower bound
`n ^ 3 / (50000 * (Real.log n) ^ 3) ≤ k` for all `n ≥ 1024`.

## Main results

* `Cslib.Circuits.Fusion.pairCover_separates_three_two_bound`: finite trade-off
  `2 ^ r ≤ 2 * k + 1 ∨ n.choose 3 ≤ 2 * r ^ 2 * n + 4 * k * r ^ 3`.
* `Cslib.Circuits.Fusion.pairCover_separates_three_two_nat_lower`: concrete finite `ℕ` lower
  bound `n ^ 3 ≤ 56 * c.pairs.length * (3 * (Nat.log 2 n + 1)) ^ 3` for `1024 ≤ n`.
* `Cslib.Circuits.Fusion.pairCoverComplexity_separates_three_two_real`: real lower bounds
  `n ^ 3 / (50000 * (Real.log n) ^ 3) ≤ k` and `n ^ 3 / (50000 * (Real.log n) ^ 4) ≤ k` for
  any finite bound `k` on `pairCoverComplexity`.
* `Cslib.Circuits.Fusion.cyclic_ecomplexityFrom_clique3_lower`: corresponding AND-gate lower
  bound for monotone cyclic Boolean circuits computing `Cslib.Circuits.clique n 3`.
-/

public section

namespace Cslib.Circuits.Fusion

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique

private theorem edge_eq_of_toFinset_eq {n : ℕ} {e₁ e₂ : Edge n}
    (h : e₁.1.toFinset = e₂.1.toFinset) : e₁ = e₂ := by
  apply Subtype.ext
  apply Sym2.ext
  intro x
  rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, h]

/-- A graph `G ⊆ Edge n` is `r`-small if every vertex has degree `< r` and every matching
inside `G` has cardinality `< r`. -/
private def IsSmallGraph {n : ℕ} (r : ℕ) (G : Finset (Edge n)) : Prop :=
  (∀ v : Fin n, (G.filter fun e ↦ v ∈ e.1).card < r) ∧
  (∀ M : Finset (Edge n), M ⊆ G →
    (M : Set (Edge n)).PairwiseDisjoint (fun e ↦ e.1.toFinset) → M.card < r)

private theorem isSmallGraph_empty {n r : ℕ} (hr : 1 ≤ r) :
    IsSmallGraph (n := n) r ∅ := by
  refine ⟨fun _ ↦ by simp; omega, fun M hM _ ↦ ?_⟩
  rw [Finset.subset_empty.mp hM]; simp; omega

private theorem IsSmallGraph.subset {n r : ℕ} {G₁ G₂ : Finset (Edge n)}
    (h₂ : IsSmallGraph r G₂) (hsub : G₁ ⊆ G₂) : IsSmallGraph r G₁ :=
  ⟨fun v ↦ lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (h₂.1 v),
   fun M hM hpd ↦ h₂.2 M (hM.trans hsub) hpd⟩

/-- Maximal matching bound: every `r`-small graph has at most `2 * (r - 1) ^ 2` edges. -/
private theorem card_le_of_isSmallGraph {n r : ℕ} {G : Finset (Edge n)} (hG : IsSmallGraph r G) :
    G.card ≤ 2 * (r - 1) ^ 2 := by
  classical
  let matchings : Finset (Finset (Edge n)) :=
    G.powerset.filter fun M ↦ (M : Set (Edge n)).PairwiseDisjoint (fun e ↦ e.1.toFinset)
  have hemp : (∅ : Finset (Edge n)) ∈ matchings := by
    simp [matchings]
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image matchings Finset.card ⟨∅, hemp⟩
  rcases Finset.mem_filter.mp hMmem with ⟨hMpow, hMpd⟩
  have hMsub : M ⊆ G := Finset.mem_powerset.mp hMpow
  have hMlt : M.card < r := hG.2 M hMsub hMpd
  let V : Finset (Fin n) := M.biUnion fun e ↦ e.1.toFinset
  have hVcard : V.card ≤ 2 * (r - 1) := by
    calc V.card ≤ ∑ e ∈ M, e.1.toFinset.card := Finset.card_biUnion_le
      _ = ∑ _e ∈ M, 2 := Finset.sum_congr rfl fun e _ ↦ Sym2.card_toFinset_of_not_isDiag e.1 e.2
      _ = M.card * 2 := by simp
      _ ≤ 2 * (r - 1) := by omega
  have hcover : G ⊆ V.biUnion fun v ↦ G.filter fun e ↦ v ∈ e.1 := by
    intro e heG
    by_contra hnot
    have hdisj : ∀ m ∈ M, Disjoint e.1.toFinset m.1.toFinset := by
      intro m hmM
      rw [Finset.disjoint_left]
      intro v hve hvm
      apply hnot
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_biUnion.mpr ⟨m, hmM, hvm⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨heG, Sym2.mem_toFinset.mp hve⟩
    have henotM : e ∉ M := by
      intro heM
      have hcard2 : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < e.1.toFinset.card)
      exact Finset.disjoint_left.mp (hdisj e heM) hv hv
    have hins : insert e M ∈ matchings := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset heG hMsub), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxM <;>
        rcases Finset.mem_insert.mp hy with rfl | hyM
      · exact absurd rfl hxy
      · exact hdisj y hyM
      · exact (hdisj x hxM).symm
      · exact hMpd hxM hyM hxy
    have hle := hMmax (insert e M) hins
    rw [Finset.card_insert_of_notMem henotM] at hle
    omega
  calc G.card ≤ (V.biUnion fun v ↦ G.filter fun e ↦ v ∈ e.1).card := Finset.card_le_card hcover
    _ ≤ ∑ v ∈ V, (G.filter fun e ↦ v ∈ e.1).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ V, (r - 1) := Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (hG.1 v)
    _ = V.card * (r - 1) := by simp
    _ ≤ (2 * (r - 1)) * (r - 1) := Nat.mul_le_mul_right (r - 1) hVcard
    _ = 2 * (r - 1) ^ 2 := by ring

/-- Every edge-set `G` failing `IsSmallGraph r G` contains a witness `W ⊆ G` such that at most
`2 ^ (n - r)` 2-colorings `c : Fin n → Fin 2` fail to make any edge of `W` bichromatic. -/
private theorem exists_witness_of_not_isSmallGraph {n r : ℕ} {G : Finset (Edge n)}
    (hnot : ¬ IsSmallGraph r G) :
    ∃ W : Finset (Edge n), W ⊆ G ∧
      (Finset.univ.filter fun c : Fin n → Fin 2 ↦
        ∀ e ∈ W, ofColoring c (edgeEquiv n e) = false).card ≤ 2 ^ (n - r) := by
  classical
  have hmono_iff : ∀ (c : Fin n → Fin 2) (e : Edge n),
      ofColoring c (edgeEquiv n e) = false ↔
        ∀ u ∈ e.1.toFinset, ∀ v ∈ e.1.toFinset, c u = c v := by
    intro c e
    simp only [ofColoring, Equiv.symm_apply_apply, decide_eq_false_iff_not]
    constructor
    · intro h u hu v hv
      by_contra hne
      apply h
      intro a ha b hb hab
      have hcard : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
      have hpair : e.1.toFinset = {u, v} := by
        have huv : u ≠ v := fun heq ↦ hne (congrArg c heq)
        exact (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
          (by rw [hcard, Finset.card_pair huv])).symm
      rw [hpair] at ha hb
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at hab; exact absurd hab hne
      · rw [Finset.mem_singleton.mp ha'] at hab; exact absurd hab.symm hne
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    · intro hall h
      have hcard : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < e.1.toFinset.card)
      exact huv (h u hu v hv (hall u hu v hv))
  by_cases hstar : ∃ v : Fin n, r ≤ (G.filter fun e ↦ v ∈ e.1).card
  · obtain ⟨v, hv⟩ := hstar
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hv
    refine ⟨W, hWsub.trans (Finset.filter_subset _ _), ?_⟩
    have hvW : ∀ e ∈ W, v ∈ e.1 := fun e he ↦ (Finset.mem_filter.mp (hWsub he)).2
    have hother_ex : ∀ e ∈ W, ∃ u : Fin n, u ≠ v ∧ e.1.toFinset = {v, u} := by
      intro e he
      have hcard : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
      have hvm : v ∈ e.1.toFinset := Sym2.mem_toFinset.mpr (hvW e he)
      have herase : (e.1.toFinset.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hvm, hcard]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp herase
      have hune : u ≠ v := by
        have hum : u ∈ e.1.toFinset.erase v := by rw [hu]; exact Finset.mem_singleton_self u
        exact (Finset.mem_erase.mp hum).1
      refine ⟨u, hune, ?_⟩
      rw [← Finset.insert_erase hvm, hu]
    let other : Edge n → Fin n := fun e ↦
      if he : e ∈ W then Classical.choose (hother_ex e he) else v
    have hother_spec : ∀ e (he : e ∈ W), other e ≠ v ∧ e.1.toFinset = {v, other e} := by
      intro e he
      dsimp only [other]; rw [dite_eq_left he]; exact Classical.choose_spec (hother_ex e he)
    let S : Finset (Fin n) := W.image other
    have hScard : S.card = r := by
      rw [← hWcard]
      apply Finset.card_image_of_injOn
      intro e₁ he₁ e₂ he₂ heq
      have h1 := (hother_spec e₁ he₁).2
      have h2 := (hother_spec e₂ he₂).2
      exact edge_eq_of_toFinset_eq (by rw [h1, h2, heq])
    have hvnotS : v ∉ S := by
      intro hvS
      rcases Finset.mem_image.mp hvS with ⟨e, heW, heq⟩
      exact (hother_spec e heW).1 heq
    let T := Finset.univ.filter fun c : Fin n → Fin 2 ↦
      ∀ e ∈ W, ofColoring c (edgeEquiv n e) = false
    let rest : Finset (Fin n) := Finset.univ \ S
    let proj : (Fin n → Fin 2) → (↥rest → Fin 2) := fun c x ↦ c x.1
    have hinj : Set.InjOn proj (T : Set (Fin n → Fin 2)) := by
      intro c₁ hc₁ c₂ hc₂ hproj
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
      funext x
      by_cases hxS : x ∈ S
      · rcases Finset.mem_image.mp hxS with ⟨e, heW, rfl⟩
        have hpair := (hother_spec e heW).2
        have hv_rest : v ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnotS⟩
        have hcv : c₁ v = c₂ v := congrFun hproj ⟨v, hv_rest⟩
        have hc1eq : c₁ (other e) = c₁ v :=
          (hmono_iff c₁ e).mp (h1 e heW) (other e) (by rw [hpair]; simp) v (by rw [hpair]; simp)
        have hc2eq : c₂ (other e) = c₂ v :=
          (hmono_iff c₂ e).mp (h2 e heW) (other e) (by rw [hpair]; simp) v (by rw [hpair]; simp)
        rw [hc1eq, hcv, ← hc2eq]
      · exact congrFun hproj ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩⟩
    calc T.card ≤ (Finset.univ : Finset (↥rest → Fin 2)).card :=
          Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = Fintype.card (↥rest → Fin 2) := rfl
      _ = 2 ^ rest.card := by simp
      _ = 2 ^ (n - r) := by
          congr 1
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hScard]
  · have hmatch : ∃ M : Finset (Edge n), M ⊆ G ∧
        (M : Set (Edge n)).PairwiseDisjoint (fun e ↦ e.1.toFinset) ∧ r ≤ M.card := by
      by_contra hno
      apply hnot
      refine ⟨fun v ↦ ?_, fun M hMG hMpd ↦ ?_⟩
      · by_contra hge; exact hstar ⟨v, Nat.not_lt.mp hge⟩
      · by_contra hge; exact hno ⟨M, hMG, hMpd, Nat.not_lt.mp hge⟩
    obtain ⟨M, hMG, hMpd, hMcard⟩ := hmatch
    obtain ⟨W, hWM, hWcard⟩ := Finset.exists_subset_card_eq hMcard
    have hWpd : (W : Set (Edge n)).PairwiseDisjoint (fun e ↦ e.1.toFinset) :=
      hMpd.subset (Finset.coe_subset.mpr hWM)
    refine ⟨W, hWM.trans hMG, ?_⟩
    have hpair_ex : ∀ e : Edge n, ∃ p : Fin n × Fin n, p.1 ≠ p.2 ∧ e.1.toFinset = {p.1, p.2} := by
      intro e
      have hcard : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
      obtain ⟨u, v, huv, htf⟩ := Finset.card_eq_two.mp hcard
      exact ⟨(u, v), huv, htf⟩
    let fstV : Edge n → Fin n := fun e ↦ (Classical.choose (hpair_ex e)).1
    let sndV : Edge n → Fin n := fun e ↦ (Classical.choose (hpair_ex e)).2
    have hpair_spec : ∀ e : Edge n, fstV e ≠ sndV e ∧ e.1.toFinset = {fstV e, sndV e} :=
      fun e ↦ Classical.choose_spec (hpair_ex e)
    let A : Finset (Fin n) := W.image fstV
    have hAcard : A.card = r := by
      rw [← hWcard]
      apply Finset.card_image_of_injOn
      intro e₁ he₁ e₂ he₂ heq
      by_contra hne
      have hd := hWpd he₁ he₂ hne
      have h1 : fstV e₁ ∈ e₁.1.toFinset := by rw [(hpair_spec e₁).2]; simp
      have h2 : fstV e₁ ∈ e₂.1.toFinset := by rw [heq, (hpair_spec e₂).2]; simp
      exact Finset.disjoint_left.mp hd h1 h2
    have hsnd_notA : ∀ e ∈ W, sndV e ∉ A := by
      intro e heW hmem
      rcases Finset.mem_image.mp hmem with ⟨e', he'W, heq⟩
      by_cases hee' : e = e'
      · subst hee'; exact (hpair_spec e).1 heq
      · have hd := hWpd heW he'W hee'
        have h1 : sndV e ∈ e.1.toFinset := by rw [(hpair_spec e).2]; simp
        have h2 : sndV e ∈ e'.1.toFinset := by rw [← heq, (hpair_spec e').2]; simp
        exact Finset.disjoint_left.mp hd h1 h2
    let T := Finset.univ.filter fun c : Fin n → Fin 2 ↦
      ∀ e ∈ W, ofColoring c (edgeEquiv n e) = false
    let rest : Finset (Fin n) := Finset.univ \ A
    let proj : (Fin n → Fin 2) → (↥rest → Fin 2) := fun c x ↦ c x.1
    have hinj : Set.InjOn proj (T : Set (Fin n → Fin 2)) := by
      intro c₁ hc₁ c₂ hc₂ hproj
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2
      funext x
      by_cases hxA : x ∈ A
      · rcases Finset.mem_image.mp hxA with ⟨e, heW, rfl⟩
        have hpair := (hpair_spec e).2
        have hsb_rest : sndV e ∈ rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hsnd_notA e heW⟩
        have hcs : c₁ (sndV e) = c₂ (sndV e) := congrFun hproj ⟨sndV e, hsb_rest⟩
        have hc1eq : c₁ (fstV e) = c₁ (sndV e) :=
          (hmono_iff c₁ e).mp (h1 e heW) (fstV e) (by rw [hpair]; simp)
            (sndV e) (by rw [hpair]; simp)
        have hc2eq : c₂ (fstV e) = c₂ (sndV e) :=
          (hmono_iff c₂ e).mp (h2 e heW) (fstV e) (by rw [hpair]; simp)
            (sndV e) (by rw [hpair]; simp)
        rw [hc1eq, hcs, ← hc2eq]
      · exact congrFun hproj ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩⟩
    calc T.card ≤ (Finset.univ : Finset (↥rest → Fin 2)).card :=
          Finset.card_le_card_of_injOn proj (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = Fintype.card (↥rest → Fin 2) := rfl
      _ = 2 ^ rest.card := by simp
      _ = 2 ^ (n - r) := by
          congr 1
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
            Fintype.card_fin, hAcard]

/-- Elements of the finite lattice `ApproxGraph n r`: either an `r`-small graph `G` or `⊤`. -/
private inductive ApproxGraph (n r : ℕ) where
  | ofGraph (G : Finset (Edge n)) (h : IsSmallGraph r G)
  | top

private def ApproxGraph.edges {n r : ℕ} : ApproxGraph n r → Finset (Edge n)
  | .ofGraph G _ => G
  | .top => ∅

private def ApproxGraph.accepts {n r : ℕ} : ApproxGraph n r → (Fin (edgeCount n) → Bool) → Prop
  | .ofGraph G _, x => ∃ e ∈ G, x (edgeEquiv n e) = true
  | .top, _ => True

private def ApproxGraph.le {n r : ℕ} : ApproxGraph n r → ApproxGraph n r → Prop
  | .ofGraph G₁ _, .ofGraph G₂ _ => G₁ ⊆ G₂
  | _, .top => True
  | .top, .ofGraph _ _ => False

private def ApproxGraph.inf {n r : ℕ} : ApproxGraph n r → ApproxGraph n r → ApproxGraph n r
  | .top, y => y
  | x, .top => x
  | .ofGraph G₁ h₁, .ofGraph G₂ _ => .ofGraph (G₁ ∩ G₂) (h₁.subset Finset.inter_subset_left)

private def ApproxGraph.rank {n r : ℕ} : ApproxGraph n r → ℕ
  | .ofGraph G _ => G.card
  | .top => edgeCount n + 1

private theorem ApproxGraph.accepts_mono {n r : ℕ} {a b : ApproxGraph n r}
    (hab : a.le b) {x : Fin (edgeCount n) → Bool} (ha : a.accepts x) : b.accepts x := by
  cases a with
  | top => cases b with
    | top => trivial
    | ofGraph _ _ => exact False.elim hab
  | ofGraph G₁ h₁ => cases b with
    | top => trivial
    | ofGraph G₂ h₂ =>
      rcases ha with ⟨e, he, hxe⟩
      exact ⟨e, hab he, hxe⟩

private theorem ApproxGraph.inf_le_left {n r : ℕ} (a b : ApproxGraph n r) :
    (a.inf b).le a := by
  cases a <;> cases b <;> simp [ApproxGraph.inf, ApproxGraph.le]

private theorem ApproxGraph.inf_le_right {n r : ℕ} (a b : ApproxGraph n r) :
    (a.inf b).le b := by
  cases a <;> cases b <;> simp [ApproxGraph.inf, ApproxGraph.le]

private theorem ApproxGraph.le_trans {n r : ℕ} {a b c : ApproxGraph n r}
    (hab : a.le b) (hbc : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact hab.trans hbc

private theorem ApproxGraph.inf_mono {n r : ℕ} {a₁ a₂ b₁ b₂ : ApproxGraph n r}
    (ha : a₁.le a₂) (hb : b₁.le b₂) : (a₁.inf b₁).le (a₂.inf b₂) := by
  cases a₂ with
  | top =>
    cases b₂ with
    | top => cases a₁ <;> cases b₁ <;> trivial
    | ofGraph _ _ => exact ApproxGraph.le_trans (ApproxGraph.inf_le_right a₁ b₁) hb
  | ofGraph _ _ =>
    cases a₁ with
    | top => exact False.elim ha
    | ofGraph _ _ =>
      cases b₂ with
      | top => exact ApproxGraph.le_trans (ApproxGraph.inf_le_left _ b₁) ha
      | ofGraph _ _ =>
        cases b₁ with
        | top => exact False.elim hb
        | ofGraph _ _ => exact Finset.inter_subset_inter ha hb

private theorem ApproxGraph.rank_le_bound {n r : ℕ} (a : ApproxGraph n r) :
    a.rank ≤ edgeCount n + 1 := by
  cases a with
  | top => exact le_refl _
  | ofGraph G _ =>
    have hle : G.card ≤ edgeCount n := Finset.card_le_univ G
    simp only [ApproxGraph.rank]; omega

private theorem ApproxGraph.rank_le_of_le {n r : ℕ} {a b : ApproxGraph n r}
    (hab : a.le b) : a.rank ≤ b.rank := by
  cases a with
  | top => cases b with
    | top => exact le_refl _
    | ofGraph _ _ => exact False.elim hab
  | ofGraph G₁ _ => cases b with
    | top => exact (ApproxGraph.ofGraph G₁ _).rank_le_bound
    | ofGraph G₂ _ => exact Finset.card_le_card hab

private theorem ApproxGraph.rank_lt_of_le_ne {n r : ℕ} {a b : ApproxGraph n r}
    (hab : a.le b) (hne : a ≠ b) : a.rank < b.rank := by
  cases a with
  | top => cases b with
    | top => exact absurd rfl hne
    | ofGraph _ _ => exact False.elim hab
  | ofGraph G₁ _ => cases b with
    | top =>
      have hle : G₁.card ≤ edgeCount n := Finset.card_le_univ G₁
      simp only [ApproxGraph.rank]; omega
    | ofGraph G₂ _ =>
      have hGne : G₁ ≠ G₂ := fun heq ↦ hne (by subst heq; rfl)
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hab, hGne⟩)

/-- Count of triangles accepted by an `r`-small graph `G`: at most `2 * r ^ 2 * n`. -/
private theorem card_triangles_accepted_le {n r : ℕ} {G : Finset (Edge n)}
    (hG : IsSmallGraph r G) :
    ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter fun T ↦
      ∃ e ∈ G, e.1.toFinset ⊆ T).card ≤ 2 * r ^ 2 * n := by
  classical
  let img := (G ×ˢ (Finset.univ : Finset (Fin n))).image fun p ↦ insert p.2 p.1.1.toFinset
  have hsub : ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter fun T ↦
      ∃ e ∈ G, e.1.toFinset ⊆ T) ⊆ img := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hT3, e, heG, heT⟩
    have hcardT : T.card = 3 := (Finset.mem_powersetCard.mp hT3).2
    have hcarde : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e.1 e.2
    have hsdiff : (T \ e.1.toFinset).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset heT, hcardT, hcarde]; omega
    obtain ⟨w, hw⟩ := hsdiff
    rcases Finset.mem_sdiff.mp hw with ⟨hwT, hwnote⟩
    refine Finset.mem_image.mpr ⟨(e, w), Finset.mem_product.mpr ⟨heG, Finset.mem_univ w⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hwT heT
    · rw [Finset.card_insert_of_notMem hwnote, hcarde, hcardT]
  have hGcard : G.card ≤ 2 * r ^ 2 :=
    (card_le_of_isSmallGraph hG).trans (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (Nat.sub_le r 1) 2))
  calc ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter fun T ↦
          ∃ e ∈ G, e.1.toFinset ⊆ T).card
      ≤ img.card := Finset.card_le_card hsub
    _ ≤ (G ×ˢ (Finset.univ : Finset (Fin n))).card := Finset.card_image_le
    _ = G.card * n := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ 2 * r ^ 2 * n := Nat.mul_le_mul_right n hGcard

/-- Count of positive-error triangles at a single conjunction gate `(a, b)` in `ApproxGraph n r`:
at most `4 * r ^ 3`. -/
private theorem card_bad_triangles_inf_le {n r : ℕ} (a b : ApproxGraph n r)
    [DecidablePred fun T : Finset (Fin n) ↦
      a.accepts (ofFinset T) ∧ b.accepts (ofFinset T) ∧ ¬ (a.inf b).accepts (ofFinset T)] :
    ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter fun T ↦
      a.accepts (ofFinset T) ∧ b.accepts (ofFinset T) ∧ ¬ (a.inf b).accepts (ofFinset T)).card ≤
      4 * r ^ 3 := by
  classical
  cases a with
  | top =>
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, hb, hnb⟩ ↦ hnb hb)]
    exact Nat.zero_le _
  | ofGraph G₁ h₁ =>
    cases b with
    | top =>
      rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ⟨ha, _, hna⟩ ↦ hna ha)]
      exact Nat.zero_le _
    | ofGraph G₂ h₂ =>
      let cov : Finset (Finset (Fin n)) :=
        G₁.biUnion fun e₁ ↦ e₁.1.toFinset.biUnion fun v ↦
          (G₂.filter fun e₂ ↦ v ∈ e₂.1).image fun e₂ ↦ e₁.1.toFinset ∪ e₂.1.toFinset
      have hcov_card : cov.card ≤ 4 * (r - 1) ^ 3 := by
        calc cov.card
            ≤ ∑ e₁ ∈ G₁, (e₁.1.toFinset.biUnion fun v ↦
                (G₂.filter fun e₂ ↦ v ∈ e₂.1).image fun e₂ ↦
                  e₁.1.toFinset ∪ e₂.1.toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ e₁ ∈ G₁, ∑ v ∈ e₁.1.toFinset,
                ((G₂.filter fun e₂ ↦ v ∈ e₂.1).image fun e₂ ↦
                  e₁.1.toFinset ∪ e₂.1.toFinset).card :=
              Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
          _ ≤ ∑ e₁ ∈ G₁, ∑ v ∈ e₁.1.toFinset, (G₂.filter fun e₂ ↦ v ∈ e₂.1).card :=
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ ≤ ∑ e₁ ∈ G₁, ∑ _v ∈ e₁.1.toFinset, (r - 1) :=
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (h₂.1 v)
          _ = ∑ _e₁ ∈ G₁, 2 * (r - 1) := Finset.sum_congr rfl fun e₁ _ ↦ by
              rw [Finset.sum_const, Sym2.card_toFinset_of_not_isDiag e₁.1 e₁.2, smul_eq_mul]
          _ = G₁.card * (2 * (r - 1)) := by simp
          _ ≤ (2 * (r - 1) ^ 2) * (2 * (r - 1)) :=
              Nat.mul_le_mul_right _ (card_le_of_isSmallGraph h₁)
          _ = 4 * (r - 1) ^ 3 := by ring
      refine (Finset.card_le_card (t := cov) ?_).trans
        (hcov_card.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.sub_le r 1) 3)))
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hT3, ⟨e₁, he₁, h1T⟩, ⟨e₂, he₂, h2T⟩, hnot⟩
      have hcardT : T.card = 3 := (Finset.mem_powersetCard.mp hT3).2
      rw [ofFinset_edgeEquiv, decide_eq_true_eq] at h1T h2T
      have hne : e₁ ≠ e₂ := by
        intro heq; subst heq
        exact hnot ⟨e₁, Finset.mem_inter.mpr ⟨he₁, he₂⟩, by rw [ofFinset_edgeEquiv]; simpa⟩
      have h1c : e₁.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₁.1 e₁.2
      have h2c : e₂.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e₂.1 e₂.2
      have htf_ne : e₁.1.toFinset ≠ e₂.1.toFinset := fun heq ↦
        hne (edge_eq_of_toFinset_eq heq)
      have hu_sub : e₁.1.toFinset ∪ e₂.1.toFinset ⊆ T := Finset.union_subset h1T h2T
      have hu_le : (e₁.1.toFinset ∪ e₂.1.toFinset).card ≤ 3 :=
        (Finset.card_le_card hu_sub).trans (le_of_eq hcardT)
      have hlt_inter : (e₁.1.toFinset ∩ e₂.1.toFinset).card < 2 := by
        by_contra hge
        have hle2 : (e₁.1.toFinset ∩ e₂.1.toFinset).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq h1c)
        have heq1 : e₁.1.toFinset ∩ e₂.1.toFinset = e₁.1.toFinset :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heq2 : e₁.1.toFinset ∩ e₂.1.toFinset = e₂.1.toFinset :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact htf_ne (heq1.symm.trans heq2)
      have hsum := Finset.card_union_add_card_inter e₁.1.toFinset e₂.1.toFinset
      have hinter_pos : 0 < (e₁.1.toFinset ∩ e₂.1.toFinset).card := by omega
      have hu_eq : e₁.1.toFinset ∪ e₂.1.toFinset = T :=
        Finset.eq_of_subset_of_card_le hu_sub (by omega)
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hinter_pos
      rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
      refine Finset.mem_biUnion.mpr ⟨e₁, he₁, Finset.mem_biUnion.mpr ⟨v, hv1, ?_⟩⟩
      exact Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨he₂, Sym2.mem_toFinset.mp hv2⟩, hu_eq⟩

/-- Main finite pair-cover trade-off: for any `1 ≤ r ≤ n`, Boolean function
`f : Cslib.BooleanFunction (edgeCount n)` separating `3`-cliques from `2`-colorable graphs, and
any monotone `PairCover` `c` of `{x | f x = true}` of length `k = c.pairs.length`,
either `2 ^ r ≤ 2 * k + 1` or `n.choose 3 ≤ 2 * r ^ 2 * n + 4 * k * r ^ 3`. -/
theorem pairCover_separates_three_two_bound {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {f : Cslib.BooleanFunction (edgeCount n)} (hf : Clique.Separates 3 2 f)
    (c : PairCover {x : Fin (edgeCount n) → Bool | f x = true}
      (fun i : Fin (edgeCount n) ↦ {x | x i = true})) :
    2 ^ r ≤ 2 * c.pairs.length + 1 ∨
      n.choose 3 ≤ 2 * r ^ 2 * n + 4 * c.pairs.length * r ^ 3 := by
  classical
  let A : Set (Fin (edgeCount n) → Bool) := {x | f x = true}
  let inp : Fin (edgeCount n) → Set (Fin (edgeCount n) → Bool) := fun i ↦ {x | x i = true}
  let k := c.pairs.length
  let E : Fin k → Set ↥(Aᶜ) := fun i ↦ (c.pairs[i.val]'i.isLt).1
  let H : Fin k → Set ↥(Aᶜ) := fun i ↦ (c.pairs[i.val]'i.isLt).2
  let baseE : Fin k → Edge n → Bool := fun i e ↦
    decide (Subtype.val ⁻¹' inp (edgeEquiv n e) ⊆ E i)
  let baseH : Fin k → Edge n → Bool := fun i e ↦
    decide (Subtype.val ⁻¹' inp (edgeEquiv n e) ⊆ H i)
  let baseOut : Edge n → Bool := fun e ↦
    decide (Subtype.val ⁻¹' inp (edgeEquiv n e) ⊆ (∅ : Set ↥(Aᶜ)))
  let ruleE : Fin k → Fin k → Bool := fun i j ↦ decide (E j ∩ H j ⊆ E i)
  let ruleH : Fin k → Fin k → Bool := fun i j ↦ decide (E j ∩ H j ⊆ H i)
  let ruleOut : Fin k → Bool := fun j ↦ decide (E j ∩ H j = ∅)
  let evalJoin : (Edge n → Bool) → (Fin k → Bool) →
      (Fin k → Set (Fin (edgeCount n) → Bool)) → Set (Fin (edgeCount n) → Bool) :=
    fun b rl st ↦ {x | (∃ e : Edge n, b e = true ∧ x (edgeEquiv n e) = true) ∨
      (∃ j : Fin k, rl j = true ∧ x ∈ st j)}
  let propAt : ℕ → Fin k → Set (Fin (edgeCount n) → Bool) :=
    Nat.rec (fun _ ↦ ∅) fun _ prev i ↦
      prev i ∪ (evalJoin (baseE i) (ruleE i) prev ∩ evalJoin (baseH i) (ruleH i) prev)
  have hprop_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ i, propAt m₁ i ⊆ propAt m₂ i := by
    intro m₁ m₂ hle
    induction hle with
    | refl => intro _ _ hx; exact hx
    | @step m _ ih => intro i x hx; exact Or.inl (ih i hx)
  have hsound : ∀ (m : ℕ) (i : Fin k) (u : ↥(Aᶜ)), u.1 ∈ propAt m i → u ∈ E i ∩ H i := by
    intro m
    induction m with
    | zero => intro _ _ h; exact False.elim h
    | succ d ih =>
      intro i u hu
      rcases hu with hd | ⟨hl, hr⟩
      · exact ih i u hd
      · refine ⟨?_, ?_⟩
        · rcases hl with ⟨e, hbe, hue⟩ | ⟨j, hrj, huj⟩
          · exact (of_decide_eq_true hbe) hue
          · exact (of_decide_eq_true hrj) (ih j u huj)
        · rcases hr with ⟨e, hbh, hue⟩ | ⟨j, hrj, huj⟩
          · exact (of_decide_eq_true hbh) hue
          · exact (of_decide_eq_true hrj) (ih j u huj)
  have hsound_out : ∀ (m : ℕ) (u : ↥(Aᶜ)), u.1 ∉ evalJoin baseOut ruleOut (propAt m) := by
    intro m u hu
    rcases hu with ⟨e, hbo, hue⟩ | ⟨j, hro, huj⟩
    · exact (of_decide_eq_true hbo) hue
    · have hmem := hsound m j u huj
      rw [of_decide_eq_true hro] at hmem
      exact hmem
  let propLim : Fin k → Set (Fin (edgeCount n) → Bool) := fun i ↦ ⋃ m : ℕ, propAt m i
  have hcomplete : ∀ (a : Fin (edgeCount n) → Bool), a ∈ A →
      (∃ e : Edge n, a (edgeEquiv n e) = true) → a ∈ evalJoin baseOut ruleOut propLim := by
    intro a ha ⟨e₀, he₀⟩
    by_contra hnot
    let Fa : Semifilter ↥(Aᶜ) :=
      { toFun := fun S ↦
          (∃ e : Edge n, a (edgeEquiv n e) = true ∧ Subtype.val ⁻¹' inp (edgeEquiv n e) ⊆ S) ∨
          (∃ j : Fin k, a ∈ propLim j ∧ E j ∩ H j ⊆ S)
        monotone' := by
          intro S₁ S₂ hS h1
          rcases h1 with ⟨e, hae, hsub⟩ | ⟨j, haj, hsub⟩
          · exact Or.inl ⟨e, hae, hsub.trans hS⟩
          · exact Or.inr ⟨j, haj, hsub.trans hS⟩
        map_top' := propext (iff_of_true (Or.inl ⟨e₀, he₀, fun _ _ ↦ trivial⟩) trivial)
        map_bot' := propext (iff_of_false (by
          rintro (⟨e, hae, hsub⟩ | ⟨j, haj, hsub⟩)
          · exact hnot (Or.inl ⟨e, decide_eq_true hsub, hae⟩)
          · exact hnot (Or.inr ⟨j, decide_eq_true (Set.subset_empty_iff.mp hsub), haj⟩)) id) }
    let w : SemifilterWitness A inp (fun _ ↦ True) :=
      { point := ⟨a, ha⟩
        filter := Fa
        admissible_filter := trivial
        above := fun idx hidx ↦ by
          change a idx = true at hidx
          refine Or.inl ⟨(edgeEquiv n).symm idx, ?_, ?_⟩
          · simpa using hidx
          · intro u hu; simpa using hu }
    refine c.isCover w fun p hp h1 h2 ↦ ?_
    rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
    let i : Fin k := ⟨idx, hidx⟩
    have hE : Fa (E i) := h1
    have hH : Fa (H i) := h2
    have hexL : ∃ r₁ : ℕ, a ∈ evalJoin (baseE i) (ruleE i) (propAt r₁) := by
      rcases hE with ⟨e, hae, hsub⟩ | ⟨j, haj, hsub⟩
      · exact ⟨0, Or.inl ⟨e, decide_eq_true hsub, hae⟩⟩
      · rcases Set.mem_iUnion.mp haj with ⟨r₁, hr₁⟩
        exact ⟨r₁, Or.inr ⟨j, decide_eq_true hsub, hr₁⟩⟩
    have hexR : ∃ r₂ : ℕ, a ∈ evalJoin (baseH i) (ruleH i) (propAt r₂) := by
      rcases hH with ⟨e, hae, hsub⟩ | ⟨j, haj, hsub⟩
      · exact ⟨0, Or.inl ⟨e, decide_eq_true hsub, hae⟩⟩
      · rcases Set.mem_iUnion.mp haj with ⟨r₂, hr₂⟩
        exact ⟨r₂, Or.inr ⟨j, decide_eq_true hsub, hr₂⟩⟩
    obtain ⟨r₁, hr₁⟩ := hexL
    obtain ⟨r₂, hr₂⟩ := hexR
    let rmax := max r₁ r₂
    have haL : a ∈ evalJoin (baseE i) (ruleE i) (propAt rmax) := by
      rcases hr₁ with h | ⟨j, hrj, haj⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hrj, hprop_mono (le_max_left r₁ r₂) j haj⟩
    have haR : a ∈ evalJoin (baseH i) (ruleH i) (propAt rmax) := by
      rcases hr₂ with h | ⟨j, hrj, haj⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hrj, hprop_mono (le_max_right r₁ r₂) j haj⟩
    have ha_next : a ∈ propAt (rmax + 1) i := Or.inr ⟨haL, haR⟩
    exact Or.inr ⟨i, Set.mem_iUnion.mpr ⟨rmax + 1, ha_next⟩, Set.Subset.refl _⟩
  let joinApprox : (Edge n → Bool) → (Fin k → Bool) →
      (Fin k → ApproxGraph n r) → ApproxGraph n r := fun b rl st ↦
    if ∃ j : Fin k, rl j = true ∧ st j = .top then .top
    else
      let U : Finset (Edge n) :=
        (Finset.univ.filter fun e : Edge n ↦ b e = true) ∪
        ((Finset.univ.filter fun j : Fin k ↦ rl j = true).biUnion fun j ↦ (st j).edges)
      if hU : IsSmallGraph r U then .ofGraph U hU else .top
  have hjoin_mono : ∀ (b : Edge n → Bool) (rl : Fin k → Bool)
      {st₁ st₂ : Fin k → ApproxGraph n r},
      (∀ j, (st₁ j).le (st₂ j)) → (joinApprox b rl st₁).le (joinApprox b rl st₂) := by
    intro b rl st₁ st₂ hle
    dsimp only [joinApprox]
    by_cases h2 : ∃ j : Fin k, rl j = true ∧ st₂ j = .top
    · rw [ite_eq_left h2]
      cases (if ∃ j : Fin k, rl j = true ∧ st₁ j = .top then ApproxGraph.top
        else if hU : IsSmallGraph r ((Finset.univ.filter fun e : Edge n ↦ b e = true) ∪
          ((Finset.univ.filter fun j : Fin k ↦ rl j = true).biUnion fun j ↦ (st₁ j).edges))
        then ApproxGraph.ofGraph _ hU else ApproxGraph.top) <;> trivial
    · rw [ite_eq_right h2]
      have h1 : ¬ ∃ j : Fin k, rl j = true ∧ st₁ j = .top := by
        rintro ⟨j, hrj, htop⟩
        apply h2; refine ⟨j, hrj, ?_⟩
        have hlj := hle j; rw [htop] at hlj
        cases hst2 : st₂ j with
        | top => rfl
        | ofGraph _ _ => rw [hst2] at hlj; exact False.elim hlj
      rw [ite_eq_right h1]
      set U₁ : Finset (Edge n) :=
        (Finset.univ.filter fun e : Edge n ↦ b e = true) ∪
        ((Finset.univ.filter fun j : Fin k ↦ rl j = true).biUnion fun j ↦ (st₁ j).edges)
      set U₂ : Finset (Edge n) :=
        (Finset.univ.filter fun e : Edge n ↦ b e = true) ∪
        ((Finset.univ.filter fun j : Fin k ↦ rl j = true).biUnion fun j ↦ (st₂ j).edges)
      have hUsub : U₁ ⊆ U₂ := by
        intro e he
        rcases Finset.mem_union.mp he with he1 | he2
        · exact Finset.mem_union_left _ he1
        · rcases Finset.mem_biUnion.mp he2 with ⟨j, hj, hej⟩
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩)
          have hlj := hle j
          cases hst1 : st₁ j with
          | top => exfalso; exact h1 ⟨j, (Finset.mem_filter.mp hj).2, hst1⟩
          | ofGraph G₁ hG₁ =>
            cases hst2 : st₂ j with
            | top => exfalso; exact h2 ⟨j, (Finset.mem_filter.mp hj).2, hst2⟩
            | ofGraph G₂ hG₂ =>
              rw [hst1, hst2] at hlj
              rw [hst1] at hej
              exact hlj hej
      by_cases hU₂ : IsSmallGraph r U₂
      · have hU₁ : IsSmallGraph r U₁ := hU₂.subset hUsub
        rw [dite_eq_left hU₁, dite_eq_left hU₂]
        exact hUsub
      · rw [dite_eq_right hU₂]
        cases (if hU₁ : IsSmallGraph r U₁ then ApproxGraph.ofGraph U₁ hU₁ else ApproxGraph.top) <;>
          trivial
  let stepApprox : (Fin k → ApproxGraph n r) → (Fin k → ApproxGraph n r) := fun st i ↦
    (joinApprox (baseE i) (ruleE i) st).inf (joinApprox (baseH i) (ruleH i) st)
  have hstep_mono : ∀ {st₁ st₂ : Fin k → ApproxGraph n r},
      (∀ j, (st₁ j).le (st₂ j)) → ∀ i, (stepApprox st₁ i).le (stepApprox st₂ i) :=
    fun hle i ↦ ApproxGraph.inf_mono (hjoin_mono _ _ hle) (hjoin_mono _ _ hle)
  let approxAt : ℕ → Fin k → ApproxGraph n r :=
    Nat.rec (fun _ ↦ ApproxGraph.ofGraph ∅ (isSmallGraph_empty hr1)) fun _ prev ↦ stepApprox prev
  have happrox_succ : ∀ (t : ℕ) (i : Fin k), (approxAt t i).le (approxAt (t + 1) i) := by
    intro t
    induction t with
    | zero =>
      intro i
      cases h1 : approxAt 1 i with
      | top => trivial
      | ofGraph _ _ => exact Finset.empty_subset _
    | succ d ih => exact hstep_mono ih
  let totalRank : (Fin k → ApproxGraph n r) → ℕ := fun st ↦ ∑ i : Fin k, (st i).rank
  have hrank_bound : ∀ st, totalRank st ≤ k * (edgeCount n + 1) := fun st ↦ by
    calc totalRank st ≤ ∑ _i : Fin k, (edgeCount n + 1) :=
          Finset.sum_le_sum fun i _ ↦ (st i).rank_le_bound
      _ = k * (edgeCount n + 1) := by simp
  have hex_fix : ∃ K : ℕ, approxAt (K + 1) = approxAt K := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ t : ℕ, t ≤ totalRank (approxAt t) := by
      intro t
      induction t with
      | zero => exact Nat.zero_le _
      | succ d ih =>
        have hne : approxAt d ≠ approxAt (d + 1) := Ne.symm (hno d)
        have hex_i : ∃ i : Fin k, approxAt d i ≠ approxAt (d + 1) i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex_i
        have hlt : totalRank (approxAt d) < totalRank (approxAt (d + 1)) :=
          Finset.sum_lt_sum (fun i _ ↦ ApproxGraph.rank_le_of_le (happrox_succ d i))
            ⟨i₀, Finset.mem_univ i₀, ApproxGraph.rank_lt_of_le_ne (happrox_succ d i₀) hi₀⟩
        omega
    have hbig := hgrow (k * (edgeCount n + 1) + 1)
    have hsmall := hrank_bound (approxAt (k * (edgeCount n + 1) + 1))
    omega
  obtain ⟨K, hKfix⟩ := hex_fix
  let aStar : Fin k → ApproxGraph n r := approxAt K
  let outStar : ApproxGraph n r := joinApprox baseOut ruleOut aStar
  have hjoin_accepts_base : ∀ (b : Edge n → Bool) (rl : Fin k → Bool)
      (st : Fin k → ApproxGraph n r) {e : Edge n} (hbe : b e = true)
      {x : Fin (edgeCount n) → Bool} (hxe : x (edgeEquiv n e) = true),
      (joinApprox b rl st).accepts x := by
    intro b rl st e hbe x hxe
    dsimp only [joinApprox]
    by_cases h1 : ∃ j : Fin k, rl j = true ∧ st j = .top
    · rw [ite_eq_left h1]; trivial
    · rw [ite_eq_right h1]
      set U : Finset (Edge n) :=
        (Finset.univ.filter fun e' : Edge n ↦ b e' = true) ∪
        ((Finset.univ.filter fun j : Fin k ↦ rl j = true).biUnion fun j ↦ (st j).edges)
      by_cases hU : IsSmallGraph r U
      · rw [dite_eq_left hU]
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hbe⟩), hxe⟩
      · rw [dite_eq_right hU]; trivial
  have hjoin_accepts_rule : ∀ (b : Edge n → Bool) (rl : Fin k → Bool)
      (st : Fin k → ApproxGraph n r) {j : Fin k} (hrj : rl j = true)
      {x : Fin (edgeCount n) → Bool} (hxj : (st j).accepts x),
      (joinApprox b rl st).accepts x := by
    intro b rl st j hrj x hxj
    dsimp only [joinApprox]
    by_cases h1 : ∃ j' : Fin k, rl j' = true ∧ st j' = .top
    · rw [ite_eq_left h1]; trivial
    · rw [ite_eq_right h1]
      set U : Finset (Edge n) :=
        (Finset.univ.filter fun e' : Edge n ↦ b e' = true) ∪
        ((Finset.univ.filter fun j' : Fin k ↦ rl j' = true).biUnion fun j' ↦ (st j').edges)
      by_cases hU : IsSmallGraph r U
      · rw [dite_eq_left hU]
        cases hstj : st j with
        | top => exfalso; exact h1 ⟨j, hrj, hstj⟩
        | ofGraph G hG =>
          rw [hstj] at hxj
          rcases hxj with ⟨e, heG, hxe⟩
          refine ⟨e, Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩, ?_⟩), hxe⟩
          rw [hstj]; exact heG
      · rw [dite_eq_right hU]; trivial
  have hpos_tri : ∀ T : Finset (Fin n), T.card = 3 →
      outStar.accepts (ofFinset T) ∨
      ∃ i : Fin k, (joinApprox (baseE i) (ruleE i) aStar).accepts (ofFinset T) ∧
        (joinApprox (baseH i) (ruleH i) aStar).accepts (ofFinset T) ∧
        ¬ ((joinApprox (baseE i) (ruleE i) aStar).inf
            (joinApprox (baseH i) (ruleH i) aStar)).accepts (ofFinset T) := by
    intro T hT3
    by_cases hbad : ∃ i : Fin k,
        (joinApprox (baseE i) (ruleE i) aStar).accepts (ofFinset T) ∧
        (joinApprox (baseH i) (ruleH i) aStar).accepts (ofFinset T) ∧
        ¬ ((joinApprox (baseE i) (ruleE i) aStar).inf
            (joinApprox (baseH i) (ruleH i) aStar)).accepts (ofFinset T)
    · exact Or.inr hbad
    · left
      push Not at hbad
      have haStar_eq : ∀ i, aStar i =
          (joinApprox (baseE i) (ruleE i) aStar).inf (joinApprox (baseH i) (ruleH i) aStar) :=
        fun i ↦ (congrFun hKfix i).symm
      have hind : ∀ (m : ℕ) (i : Fin k),
          ofFinset T ∈ propAt m i → (aStar i).accepts (ofFinset T) := by
        intro m
        induction m with
        | zero => intro _ h; exact False.elim h
        | succ d ih =>
          intro i hm
          rcases hm with hd | ⟨hl, hr⟩
          · exact ih i hd
          · have hL : (joinApprox (baseE i) (ruleE i) aStar).accepts (ofFinset T) := by
              rcases hl with ⟨e, hbe, hTe⟩ | ⟨j, hrj, hTj⟩
              · exact hjoin_accepts_base _ _ _ hbe hTe
              · exact hjoin_accepts_rule _ _ _ hrj (ih j hTj)
            have hR : (joinApprox (baseH i) (ruleH i) aStar).accepts (ofFinset T) := by
              rcases hr with ⟨e, hbh, hTe⟩ | ⟨j, hrj, hTj⟩
              · exact hjoin_accepts_base _ _ _ hbh hTe
              · exact hjoin_accepts_rule _ _ _ hrj (ih j hTj)
            rw [haStar_eq i]
            exact hbad i hL hR
      have hex_edge : ∃ e : Edge n, ofFinset T (edgeEquiv n e) = true := by
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        refine ⟨edge huv, ?_⟩
        rw [ofFinset_edgeEquiv, toFinset_edge, decide_eq_true_eq]
        exact Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
      have hmem_out : ofFinset T ∈ evalJoin baseOut ruleOut propLim :=
        hcomplete (ofFinset T) (hf.ofFinset_eq_true hT3) hex_edge
      rcases hmem_out with ⟨e, hbo, hTe⟩ | ⟨j, hro, hTj⟩
      · exact hjoin_accepts_base _ _ _ hbo hTe
      · rcases Set.mem_iUnion.mp hTj with ⟨m, hm⟩
        exact hjoin_accepts_rule _ _ _ hro (hind m j hm)
  have hjoinErr_exists : ∀ (b : Edge n → Bool) (rl : Fin k → Bool),
      ∃ Eset : Finset (Fin n → Fin 2), Eset.card ≤ 2 ^ (n - r) ∧
        ∀ {t : ℕ} {c : Fin n → Fin 2}, c ∉ Eset →
          (∀ t' ≤ t, ∀ j : Fin k, (approxAt t' j).accepts (ofColoring c) →
            ofColoring c ∈ propAt t' j) →
          (joinApprox b rl (approxAt t)).accepts (ofColoring c) →
          ofColoring c ∈ evalJoin b rl (propAt t) := by
    intro b rl
    by_cases htop_ex : ∃ t : ℕ, joinApprox b rl (approxAt t) = .top
    · let t₀ : ℕ := @Nat.find (fun t : ℕ ↦ joinApprox b rl (approxAt t) = .top)
        (Classical.decPred _) htop_ex
      have ht₀_spec : joinApprox b rl (approxAt t₀) = .top :=
        @Nat.find_spec (fun t : ℕ ↦ joinApprox b rl (approxAt t) = .top)
          (Classical.decPred _) htop_ex
      have ht₀_min : ∀ t, joinApprox b rl (approxAt t) = .top → t₀ ≤ t := fun t ht ↦
        @Nat.find_min' (fun t : ℕ ↦ joinApprox b rl (approxAt t) = .top)
          (Classical.decPred _) htop_ex t ht
      rcases Classical.em (∃ j : Fin k, rl j = true ∧ approxAt t₀ j = .top) with hoper | hoper
      · refine ⟨∅, Nat.zero_le _, fun {t c} _ hih hacc ↦ ?_⟩
        by_cases htop : joinApprox b rl (approxAt t) = .top
        · have ht₀_le : t₀ ≤ t := ht₀_min t htop
          obtain ⟨j, hrj, htopj⟩ := hoper
          have hmem : ofColoring c ∈ propAt t₀ j := hih t₀ ht₀_le j (by rw [htopj]; trivial)
          exact Or.inr ⟨j, hrj, hprop_mono ht₀_le j hmem⟩
        · have hoper_t : ¬ ∃ j : Fin k, rl j = true ∧ approxAt t j = .top := by
            intro hex; apply htop; dsimp only [joinApprox]; rw [ite_eq_left hex]
          let U : Finset (Edge n) :=
            (Finset.univ.filter fun e : Edge n ↦ b e = true) ∪
            ((Finset.univ.filter fun j : Fin k ↦ rl j = true).biUnion fun j ↦ (approxAt t j).edges)
          have hsm : IsSmallGraph r U := by
            by_contra hns; apply htop; dsimp only [joinApprox]
            rw [ite_eq_right hoper_t, dite_eq_right hns]
          have hjeq : joinApprox b rl (approxAt t) = .ofGraph U hsm := by
            dsimp only [joinApprox]; rw [ite_eq_right hoper_t, dite_eq_left hsm]
          rw [hjeq] at hacc
          rcases hacc with ⟨e, heU, hce⟩
          rcases Finset.mem_union.mp heU with heb | hej
          · exact Or.inl ⟨e, (Finset.mem_filter.mp heb).2, hce⟩
          · rcases Finset.mem_biUnion.mp hej with ⟨j, hj, hej'⟩
            have hrj : rl j = true := (Finset.mem_filter.mp hj).2
            have haccj : (approxAt t j).accepts (ofColoring c) := by
              cases hst : approxAt t j with
              | top => trivial
              | ofGraph G hG => rw [hst] at hej'; exact ⟨e, hej', hce⟩
            exact Or.inr ⟨j, hrj, hih t (le_refl t) j haccj⟩
      · let U₀ : Finset (Edge n) :=
          (Finset.univ.filter fun e : Edge n ↦ b e = true) ∪
          ((Finset.univ.filter fun j : Fin k ↦ rl j = true).biUnion fun j ↦ (approxAt t₀ j).edges)
        have hnotSmall : ¬ IsSmallGraph r U₀ := by
          intro hsm
          have hne : joinApprox b rl (approxAt t₀) ≠ .top := by
            dsimp only [joinApprox]
            split_ifs
            intro h; cases h
          exact hne ht₀_spec
        obtain ⟨W, hWU₀, hWcard⟩ := exists_witness_of_not_isSmallGraph hnotSmall
        refine ⟨Finset.univ.filter fun c : Fin n → Fin 2 ↦
            ∀ e ∈ W, ofColoring c (edgeEquiv n e) = false, hWcard, fun {t c} hc hih hacc ↦ ?_⟩
        by_cases htop : joinApprox b rl (approxAt t) = .top
        · have ht₀_le : t₀ ≤ t := ht₀_min t htop
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hc
          obtain ⟨e, heW, hne_false⟩ := hc
          have hce : ofColoring c (edgeEquiv n e) = true := Bool.eq_true_of_not_eq_false hne_false
          rcases Finset.mem_union.mp (hWU₀ heW) with heb | hej
          · exact Or.inl ⟨e, (Finset.mem_filter.mp heb).2, hce⟩
          · rcases Finset.mem_biUnion.mp hej with ⟨j, hj, hej'⟩
            have hrj : rl j = true := (Finset.mem_filter.mp hj).2
            have haccj : (approxAt t₀ j).accepts (ofColoring c) := by
              cases hst : approxAt t₀ j with
              | top => trivial
              | ofGraph G hG => rw [hst] at hej'; exact ⟨e, hej', hce⟩
            exact Or.inr ⟨j, hrj, hprop_mono ht₀_le j (hih t₀ ht₀_le j haccj)⟩
        · have hoper_t : ¬ ∃ j : Fin k, rl j = true ∧ approxAt t j = .top := by
            intro hex; apply htop; dsimp only [joinApprox]; rw [ite_eq_left hex]
          let U : Finset (Edge n) :=
            (Finset.univ.filter fun e : Edge n ↦ b e = true) ∪
            ((Finset.univ.filter fun j : Fin k ↦ rl j = true).biUnion fun j ↦ (approxAt t j).edges)
          have hsm : IsSmallGraph r U := by
            by_contra hns; apply htop; dsimp only [joinApprox]
            rw [ite_eq_right hoper_t, dite_eq_right hns]
          have hjeq : joinApprox b rl (approxAt t) = .ofGraph U hsm := by
            dsimp only [joinApprox]; rw [ite_eq_right hoper_t, dite_eq_left hsm]
          rw [hjeq] at hacc
          rcases hacc with ⟨e, heU, hce⟩
          rcases Finset.mem_union.mp heU with heb | hej
          · exact Or.inl ⟨e, (Finset.mem_filter.mp heb).2, hce⟩
          · rcases Finset.mem_biUnion.mp hej with ⟨j, hj, hej'⟩
            have hrj : rl j = true := (Finset.mem_filter.mp hj).2
            have haccj : (approxAt t j).accepts (ofColoring c) := by
              cases hst : approxAt t j with
              | top => trivial
              | ofGraph G hG => rw [hst] at hej'; exact ⟨e, hej', hce⟩
            exact Or.inr ⟨j, hrj, hih t (le_refl t) j haccj⟩
    · refine ⟨∅, Nat.zero_le _, fun {t c} _ hih hacc ↦ ?_⟩
      have htop : joinApprox b rl (approxAt t) ≠ .top := fun h ↦ htop_ex ⟨t, h⟩
      have hoper_t : ¬ ∃ j : Fin k, rl j = true ∧ approxAt t j = .top := by
        intro hex; apply htop; dsimp only [joinApprox]; rw [ite_eq_left hex]
      let U : Finset (Edge n) :=
        (Finset.univ.filter fun e : Edge n ↦ b e = true) ∪
        ((Finset.univ.filter fun j : Fin k ↦ rl j = true).biUnion fun j ↦ (approxAt t j).edges)
      have hsm : IsSmallGraph r U := by
        by_contra hns; apply htop; dsimp only [joinApprox]
        rw [ite_eq_right hoper_t, dite_eq_right hns]
      have hjeq : joinApprox b rl (approxAt t) = .ofGraph U hsm := by
        dsimp only [joinApprox]; rw [ite_eq_right hoper_t, dite_eq_left hsm]
      rw [hjeq] at hacc
      rcases hacc with ⟨e, heU, hce⟩
      rcases Finset.mem_union.mp heU with heb | hej
      · exact Or.inl ⟨e, (Finset.mem_filter.mp heb).2, hce⟩
      · rcases Finset.mem_biUnion.mp hej with ⟨j, hj, hej'⟩
        have hrj : rl j = true := (Finset.mem_filter.mp hj).2
        have haccj : (approxAt t j).accepts (ofColoring c) := by
          cases hst : approxAt t j with
          | top => trivial
          | ofGraph G hG => rw [hst] at hej'; exact ⟨e, hej', hce⟩
        exact Or.inr ⟨j, hrj, hih t (le_refl t) j haccj⟩
  let joinErr : (Edge n → Bool) → (Fin k → Bool) → Finset (Fin n → Fin 2) := fun b rl ↦
    Classical.choose (hjoinErr_exists b rl)
  have hjoinErr_card : ∀ b rl, (joinErr b rl).card ≤ 2 ^ (n - r) :=
    fun b rl ↦ (Classical.choose_spec (hjoinErr_exists b rl)).1
  have hjoin_neg : ∀ (b : Edge n → Bool) (rl : Fin k → Bool)
      {t : ℕ} {c : Fin n → Fin 2}, c ∉ joinErr b rl →
      (∀ t' ≤ t, ∀ j : Fin k, (approxAt t' j).accepts (ofColoring c) →
        ofColoring c ∈ propAt t' j) →
      (joinApprox b rl (approxAt t)).accepts (ofColoring c) →
      ofColoring c ∈ evalJoin b rl (propAt t) :=
    fun b rl ↦ (Classical.choose_spec (hjoinErr_exists b rl)).2
  let ErrE := Finset.univ.biUnion fun i : Fin k ↦ joinErr (baseE i) (ruleE i)
  let ErrH := Finset.univ.biUnion fun i : Fin k ↦ joinErr (baseH i) (ruleH i)
  let ErrO := joinErr baseOut ruleOut
  let Err : Finset (Fin n → Fin 2) := (ErrE ∪ ErrH) ∪ ErrO
  have hErr_card : Err.card ≤ (2 * k + 1) * 2 ^ (n - r) := by
    have hE : ErrE.card ≤ k * 2 ^ (n - r) := by
      calc ErrE.card ≤ ∑ i : Fin k, (joinErr (baseE i) (ruleE i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, 2 ^ (n - r) := Finset.sum_le_sum fun i _ ↦ hjoinErr_card _ _
        _ = k * 2 ^ (n - r) := by simp
    have hH : ErrH.card ≤ k * 2 ^ (n - r) := by
      calc ErrH.card ≤ ∑ i : Fin k, (joinErr (baseH i) (ruleH i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, 2 ^ (n - r) := Finset.sum_le_sum fun i _ ↦ hjoinErr_card _ _
        _ = k * 2 ^ (n - r) := by simp
    have hO : ErrO.card ≤ 2 ^ (n - r) := hjoinErr_card _ _
    have h1 : Err.card ≤ (ErrE ∪ ErrH).card + ErrO.card := Finset.card_union_le _ _
    have h2 : (ErrE ∪ ErrH).card ≤ ErrE.card + ErrH.card := Finset.card_union_le _ _
    have h3 : (2 * k + 1) * 2 ^ (n - r) = k * 2 ^ (n - r) + k * 2 ^ (n - r) + 2 ^ (n - r) := by
      ring
    omega
  have hneg_out : ∀ c : Fin n → Fin 2, outStar.accepts (ofColoring c) → c ∈ Err := by
    intro c hacc
    by_contra hcErr
    have hnotE : ∀ i, c ∉ joinErr (baseE i) (ruleE i) := fun i hm ↦
      hcErr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)))
    have hnotH : ∀ i, c ∉ joinErr (baseH i) (ruleH i) := fun i hm ↦
      hcErr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)))
    have hnotO : c ∉ joinErr baseOut ruleOut := fun hm ↦ hcErr (Finset.mem_union_right _ hm)
    have hstrong : ∀ t : ℕ, ∀ t' ≤ t, ∀ j : Fin k,
        (approxAt t' j).accepts (ofColoring c) → ofColoring c ∈ propAt t' j := by
      intro t
      induction t with
      | zero =>
        intro t' ht' j haccj
        have : t' = 0 := Nat.eq_zero_of_le_zero ht'
        subst this
        rcases haccj with ⟨e, he, _⟩
        exact absurd he (Finset.notMem_empty e)
      | succ d ih =>
        intro t' ht' j haccj
        rcases Nat.eq_or_lt_of_le ht' with rfl | hlt
        · have hL := ApproxGraph.accepts_mono (ApproxGraph.inf_le_left _ _) haccj
          have hR := ApproxGraph.accepts_mono (ApproxGraph.inf_le_right _ _) haccj
          have hmL := hjoin_neg (baseE j) (ruleE j) (hnotE j) ih hL
          have hmR := hjoin_neg (baseH j) (ruleH j) (hnotH j) ih hR
          exact Or.inr ⟨hmL, hmR⟩
        · exact ih t' (Nat.lt_succ_iff.mp hlt) j haccj
    have hout_mem : ofColoring c ∈ evalJoin baseOut ruleOut (propAt K) :=
      hjoin_neg baseOut ruleOut hnotO (hstrong K) hacc
    have hcnotA : ofColoring c ∈ Aᶜ := by
      change f (ofColoring c) ≠ true
      rw [hf.ofColoring_eq_false c]
      exact Bool.false_ne_true
    exact hsound_out K ⟨ofColoring c, hcnotA⟩ hout_mem
  cases hout : outStar with
  | top =>
    left
    have hsub : (Finset.univ : Finset (Fin n → Fin 2)) ⊆ Err := fun c _ ↦
      hneg_out c (by rw [hout]; trivial)
    have h2n : 2 ^ n ≤ (2 * k + 1) * 2 ^ (n - r) := by
      calc 2 ^ n = Fintype.card (Fin n → Fin 2) := by simp
        _ = (Finset.univ : Finset (Fin n → Fin 2)).card := rfl
        _ ≤ Err.card := Finset.card_le_card hsub
        _ ≤ (2 * k + 1) * 2 ^ (n - r) := hErr_card
    have hmul : 2 ^ r * 2 ^ (n - r) ≤ (2 * k + 1) * 2 ^ (n - r) := by
      rw [← pow_add, Nat.add_sub_of_le hrn]; exact h2n
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pos_of_ne_zero (by positivity))
  | ofGraph Gout hGout =>
    right
    let allTri : Finset (Finset (Fin n)) := Finset.univ.powersetCard 3
    let accTri := allTri.filter fun T ↦ ∃ e ∈ Gout, e.1.toFinset ⊆ T
    let badTri : Fin k → Finset (Finset (Fin n)) := fun i ↦
      allTri.filter fun T ↦
        (joinApprox (baseE i) (ruleE i) aStar).accepts (ofFinset T) ∧
        (joinApprox (baseH i) (ruleH i) aStar).accepts (ofFinset T) ∧
        ¬ ((joinApprox (baseE i) (ruleE i) aStar).inf
            (joinApprox (baseH i) (ruleH i) aStar)).accepts (ofFinset T)
    have hcov_tri : allTri ⊆ accTri ∪ Finset.univ.biUnion badTri := by
      intro T hT
      have hT3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
      rcases hpos_tri T hT3 with hacc | ⟨i, hi⟩
      · rw [hout] at hacc
        rcases hacc with ⟨e, he, hTe⟩
        rw [ofFinset_edgeEquiv, decide_eq_true_eq] at hTe
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hT, e, he, hTe⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hT, hi⟩⟩)
    have hbad_sum : (Finset.univ.biUnion badTri).card ≤ 4 * k * r ^ 3 := by
      calc (Finset.univ.biUnion badTri).card
          ≤ ∑ i : Fin k, (badTri i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin k, (4 * r ^ 3) := Finset.sum_le_sum fun i _ ↦ card_bad_triangles_inf_le _ _
        _ = k * (4 * r ^ 3) := by simp
        _ = 4 * k * r ^ 3 := by ring
    calc n.choose 3 = allTri.card := by simp [allTri]
      _ ≤ (accTri ∪ Finset.univ.biUnion badTri).card := Finset.card_le_card hcov_tri
      _ ≤ accTri.card + (Finset.univ.biUnion badTri).card := Finset.card_union_le _ _
      _ ≤ 2 * r ^ 2 * n + 4 * k * r ^ 3 :=
          Nat.add_le_add (card_triangles_accepted_le hGout) hbad_sum

private theorem sq_succ_le_two_pow {m : ℕ} (hm : 6 ≤ m) : (m + 1) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have hstep : (d + 2) ^ 2 ≤ 2 * (d + 1) ^ 2 := by nlinarith
    calc (d + 2) ^ 2 ≤ 2 * (d + 1) ^ 2 := hstep
      _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) := by ring

private theorem three_mul_succ_le_two_pow {m : ℕ} (hm : 6 ≤ m) : 3 * (m + 1) ≤ 2 ^ m := by
  have h1 := sq_succ_le_two_pow hm
  have h2 : 3 * (m + 1) ≤ (m + 1) ^ 2 := by nlinarith
  exact h2.trans h1

/-- Concrete finite `ℕ` lower bound: for every `n ≥ 1024`, any Boolean function `f` separating
`3`-cliques from `2`-colorable graphs satisfies
`n ^ 3 ≤ 56 * k * (3 * (Nat.log 2 n + 1)) ^ 3` for every monotone `PairCover` of length `k`. -/
theorem pairCover_separates_three_two_nat_lower {n : ℕ} (hn : 1024 ≤ n)
    {f : Cslib.BooleanFunction (edgeCount n)} (hf : Clique.Separates 3 2 f)
    (c : PairCover {x : Fin (edgeCount n) → Bool | f x = true}
      (fun i : Fin (edgeCount n) ↦ {x | x i = true})) :
    n ^ 3 ≤ 56 * c.pairs.length * (3 * (Nat.log 2 n + 1)) ^ 3 := by
  let m := Nat.log 2 n
  have hm10 : 10 ≤ m := by
    have : 2 ^ 10 ≤ n := by omega
    exact Nat.le_log_of_pow_le (by omega) this
  let r := 3 * (m + 1)
  have h2m_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hrn : r ≤ n := (three_mul_succ_le_two_pow (by omega : 6 ≤ m)).trans h2m_le
  have htrade := pairCover_separates_three_two_bound hr1 hrn hf c
  rcases htrade with h1 | h2
  · have hpow : n ^ 3 < 2 ^ r := by
      have : n ^ 3 < (2 ^ (m + 1)) ^ 3 := Nat.pow_lt_pow_left hn_lt (by omega)
      calc n ^ 3 < (2 ^ (m + 1)) ^ 3 := this
        _ = 2 ^ r := by rw [← pow_mul]; dsimp [r]; ring_nf
    have hk_ge : n ^ 3 ≤ 2 * c.pairs.length := by omega
    have hr3 : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r hr1
    change n ^ 3 ≤ 56 * c.pairs.length * r ^ 3
    nlinarith
  · have hL2 : (m + 1) ^ 2 ≤ n := (sq_succ_le_two_pow (by omega : 6 ≤ m)).trans h2m_le
    have hr2 : r ^ 2 ≤ 9 * n := by
      calc r ^ 2 = 9 * (m + 1) ^ 2 := by dsimp [r]; ring
        _ ≤ 9 * n := Nat.mul_le_mul_left 9 hL2
    have hacc : 2 * r ^ 2 * n ≤ 18 * n ^ 2 := by nlinarith
    have hch : n ^ 3 ≤ 7 * n.choose 3 := by
      have hformula : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
        have h3 := Nat.descFactorial_eq_factorial_mul_choose n 3
        have hd : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
          simp [Nat.descFactorial_succ, Nat.mul_assoc, Nat.mul_comm]
        have hf3 : Nat.factorial 3 = 6 := by decide
        rw [hd, hf3] at h3
        exact h3.symm
      have hge : 6 * n ^ 3 ≤ 7 * (n * (n - 1) * (n - 2)) := by
        have hq : 6 * n ^ 2 ≤ 7 * ((n - 1) * (n - 2)) := by
          have : (n - 1) * (n - 2) + 3 * n = n ^ 2 + 2 := by
            zify [show 1 ≤ n by omega, show 2 ≤ n by omega]; ring
          nlinarith
        calc 6 * n ^ 3 = n * (6 * n ^ 2) := by ring
          _ ≤ n * (7 * ((n - 1) * (n - 2))) := Nat.mul_le_mul_left n hq
          _ = 7 * (n * (n - 1) * (n - 2)) := by ring
      omega
    have h14 : 14 * (2 * r ^ 2 * n) ≤ n ^ 3 := by nlinarith
    have hhalf : n ^ 3 ≤ 14 * (4 * c.pairs.length * r ^ 3) := by omega
    calc n ^ 3 ≤ 14 * (4 * c.pairs.length * r ^ 3) := hhalf
      _ = 56 * c.pairs.length * r ^ 3 := by ring

/-- Real lower bounds on `pairCoverComplexity` for any function separating `3`-cliques from
`2`-colorable graphs: for every `n ≥ 1024` and every finite bound `k`,
`(n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 3) ≤ k` and
`(n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 4) ≤ k`. -/
theorem pairCoverComplexity_separates_three_two_real {n : ℕ} (hn : 1024 ≤ n)
    {f : Cslib.BooleanFunction (edgeCount n)} (hf : Clique.Separates 3 2 f) :
    let ρ := pairCoverComplexity {x : Fin (edgeCount n) → Bool | f x = true}
      (fun i : Fin (edgeCount n) ↦ {x | x i = true})
    ∀ k : ℕ, ρ ≤ (k : ℕ∞) →
      (n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 3) ≤ (k : ℝ) ∧
      (n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 4) ≤ (k : ℝ) := by
  intro ρ k hk
  obtain ⟨c, hclen⟩ := pairCoverComplexity_le_iff.mp hk
  have hnat := pairCover_separates_three_two_nat_lower hn hf c
  have hnat_k : n ^ 3 ≤ 56 * k * (3 * (Nat.log 2 n + 1)) ^ 3 :=
    hnat.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 56 hclen))
  have hm10 : 10 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 10 ≤ n)
  have h2m_le : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hm_log : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) h2m_le
    rwa [Real.log_pow] at h
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log n := by
    have hm10r : (10 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hm10
    nlinarith
  have hlogn_pos : (0 : ℝ) < Real.log n := by linarith
  have hr_le : ((3 * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ 9 * Real.log n := by
    have hm10r : (10 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hm10
    push_cast
    nlinarith
  have hr3_le : ((3 * (Nat.log 2 n + 1) : ℕ) : ℝ) ^ 3 ≤ 729 * (Real.log n) ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity) hr_le 3
    calc ((3 * (Nat.log 2 n + 1) : ℕ) : ℝ) ^ 3 ≤ (9 * Real.log n) ^ 3 := hpow
      _ = 729 * (Real.log n) ^ 3 := by ring
  have hreal : (n : ℝ) ^ 3 ≤ 56 * (k : ℝ) * ((3 * (Nat.log 2 n + 1) : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hnat_k
  have hbound3 : (n : ℝ) ^ 3 ≤ (k : ℝ) * (50000 * (Real.log n) ^ 3) := by
    have h1 : 56 * (k : ℝ) * ((3 * (Nat.log 2 n + 1) : ℕ) : ℝ) ^ 3 ≤
        56 * (k : ℝ) * (729 * (Real.log n) ^ 3) :=
      mul_le_mul_of_nonneg_left hr3_le (by positivity)
    have h2 : 56 * (k : ℝ) * (729 * (Real.log n) ^ 3) ≤ (k : ℝ) * (50000 * (Real.log n) ^ 3) := by
      have : (0 : ℝ) ≤ (k : ℝ) * (Real.log n) ^ 3 := by positivity
      nlinarith
    linarith
  have hdiv3 : (n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 3) ≤ (k : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr hbound3
  have hpow34 : (Real.log n) ^ 3 ≤ (Real.log n) ^ 4 := by
    calc (Real.log n) ^ 3 = (Real.log n) ^ 3 * 1 := (mul_one _).symm
      _ ≤ (Real.log n) ^ 3 * Real.log n := mul_le_mul_of_nonneg_left hlogn_ge1 (by positivity)
      _ = (Real.log n) ^ 4 := by ring
  have hdiv4 : (n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 4) ≤
      (n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 3) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  exact ⟨hdiv3, hdiv4.trans hdiv3⟩

/-- Monotone cyclic AND-gate lower bound for `3`-clique: for every `n ≥ 1024`, any monotone
cyclic circuit computing `Cslib.Circuits.clique n 3` with at most `k` fan-in two AND gates
satisfies `(n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 3) ≤ k` (and hence also with `(Real.log n) ^ 4`
in the denominator). -/
theorem cyclic_ecomplexityFrom_clique3_lower {n : ℕ} (hn : 1024 ≤ n) (k : ℕ)
    (hk : CyclicCircuit.ecomplexityFrom
      (Monotone.setInterpretation (Fin (edgeCount n) → Bool))
      Monotone.setInterpretation_mono
      Monotone.andCost
      (fun _ : Unit ↦ fun _ : Fin 1 ↦ {x : Fin (edgeCount n) → Bool | clique n 3 x = true})
      (fun _ : Unit ↦ fun i : Fin (edgeCount n) ↦ {x | x i = true}) ≤ (k : ℕ∞)) :
    (n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 3) ≤ (k : ℝ) ∧
    (n : ℝ) ^ 3 / (50000 * (Real.log n) ^ 4) ≤ (k : ℝ) := by
  rw [← pairCoverComplexity_eq_cyclic_ecomplexityFrom] at hk
  exact pairCoverComplexity_separates_three_two_real hn (separates_clique (by omega : 2 < 3)) k hk

end Cslib.Circuits.Fusion
