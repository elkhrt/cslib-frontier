module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.Computability.PCP.Approximation.UniqueGamesRegularize
public import CslibFrontier.Foundations.BooleanAnalysis.IntersectingDictatorship

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Khot–Regev `(2 - δ)`-Inapproximability of Vertex Cover under the Unique Games Conjecture

Proves the Khot–Regev theorem: assuming `Cslib.Complexity.UniqueGamesConjecture`, for every
`δ ∈ (0, 1)` the gap promise problem `GapVertexCover (2 - δ)` is `NP`-hard.

The reduction combines:
1. Self-loop elimination and expander-product bi-regularization (`UniqueGamesRegularize`);
2. The `p`-biased blown-up 2-step unweighted Vertex Cover graph on
   `Fin (2 * m') × (Fin L → Fin (2 * q)) × Fin (2 * q)`, where `Fin (2 * q)` vertex copies cleanly
   eliminate simple-graph self-loop artifacts with zero completeness loss;
3. The `p`-biased intersecting-family influential-coordinate theorem (`IntersectingDictatorship`).

## Main definitions

* `CslibFrontier.PCP.KRTag`: blown-up vertex tag `(Fin L → Fin (2 * q)) × Fin (2 * q)`.
* `CslibFrontier.PCP.khotRegevGraph`: the unweighted Khot–Regev Vertex Cover graph.
* `CslibFrontier.PCP.ugToVertexCover`: polynomial-time reduction from `GapUniqueGames` to
  `GapVertexCover (2 - δ)`.

## Main results

* `CslibFrontier.PCP.khotRegev_completeness`: completeness of `khotRegevGraph`.
* `CslibFrontier.PCP.khotRegev_soundness`: soundness of `khotRegevGraph`.
* `CslibFrontier.PCP.computableInPolyTime_ugToVertexCover`: polynomial-time computability of the
  reduction for fixed alphabet size `L` and parameters `q, s`.
* `CslibFrontier.PCP.khotRegev_gapVertexCover_npHard`: under `UniqueGamesConjecture`,
  `GapVertexCover (2 - δ)` is `NP`-hard for every `0 < δ < 1`.
-/

public section

namespace CslibFrontier.PCP

open Cslib Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity Cslib.BitString Finset
open CslibFrontier.BooleanAnalysis
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Blown-Up Khot–Regev Vertex Cover Graph -/

/-- Vertex tag within each cloud `v ∈ Fin (2 * m)`: a `Fin L → Fin (2 * q)` digit tuple (encoding
a `p`-biased bitstring with `p = (q - 1) / (2 * q)`) paired with a copy index `Fin (2 * q)`. -/
abbrev KRTag (L q : ℕ) : Type := (Fin L → Fin (2 * q)) × Fin (2 * q)

/-- Fixed enumeration of `KRTag L q` by `Fin (Fintype.card (KRTag L q))`. -/
noncomputable def krTagEquiv (L q : ℕ) : KRTag L q ≃ Fin (Fintype.card (KRTag L q)) :=
  Fintype.equivFin (KRTag L q)

/-- `p`-biased Boolean vector decoded from a tag `t : KRTag L q` (`p = (q - 1) / (2 * q)`). -/
def krTagBits {L q : ℕ} (t : KRTag L q) : Fin L → Bool :=
  fun i => decide ((t.1 i).val < q - 1)

/-- Whether tags `(t₁, t₂)` have disjoint `true`-supports after pulling back along `(π₁, π₂)`. -/
def krDisjointUnder {L q : ℕ} (π₁ π₂ : Fin L → Fin L) (t₁ t₂ : KRTag L q) : Bool :=
  decide (∀ i : Fin L, ¬ (krTagBits t₁ (π₁ i) = true ∧ krTagBits t₂ (π₂ i) = true))

/-- Fixed list of all `s`-step expander walks. -/
noncomputable def allExpWalks (s : ℕ) : List (Fin s → ExpStep) :=
  (Finset.univ : Finset (Fin s → ExpStep)).toList

/-- Fixed list of all tags in `KRTag L q`. -/
noncomputable def allKRTags (L q : ℕ) : List (KRTag L q) :=
  (Finset.univ : Finset (KRTag L q)).toList

/-- The 2-step Khot–Regev blown-up unweighted Vertex Cover graph built from a loopless Unique Game
`g' : Encoded.Graph (Fin L → Fin L)`. -/
noncomputable def khotRegevGraph {L : ℕ} (hL : 0 < L) (q s : ℕ)
    (g' : Encoded.Graph (Fin L → Fin L)) : Cslib.Complexity.Graph :=
  let m := g'.edges.length
  let T := Fintype.card (KRTag L q)
  let verts := List.range (2 * m * T)
  let edges :=
    (List.range (2 * m)).flatMap fun u =>
      (allExpWalks s).flatMap fun w₁ =>
        (allExpWalks s).flatMap fun w₂ =>
          (allExpWalks s).flatMap fun w₁' =>
            (allExpWalks s).flatMap fun w₂' =>
              (allKRTags L q).flatMap fun t₁ =>
                (allKRTags L q).flatMap fun t₂ =>
                  let v₁ := regNeighbor g' u (List.ofFn w₁) (List.ofFn w₂)
                  let v₂ := regNeighbor g' u (List.ofFn w₁') (List.ofFn w₂')
                  let π₁ := regConstraint hL g' u (List.ofFn w₁)
                  let π₂ := regConstraint hL g' u (List.ofFn w₁')
                  if krDisjointUnder π₁ π₂ t₁ t₂ = true then
                    [(v₁ * T + (krTagEquiv L q t₁).1, v₂ * T + (krTagEquiv L q t₂).1)]
                  else []
  ⟨verts, edges⟩

/-- Trivial YES instance for `GapVertexCover (2 - δ)` (`vertexCoverNum = 0 ≤ 1`). -/
def trivialVCYes : VertexCoverInstance := ⟨⟨[0], []⟩, 1⟩

/-- Trivial NO instance for `GapVertexCover (2 - δ)` (`K_3` has `vertexCoverNum = 2`). -/
def trivialVCNo : VertexCoverInstance := ⟨⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩, 1⟩

/-- Full polynomial-time Khot–Regev reduction from `GapUniqueGames (Fin L)` to `GapVertexCover`. -/
noncomputable def ugToVertexCover {L : ℕ} (hL : 0 < L) (q s : ℕ)
    (g : Encoded.Graph (Fin L → Fin L)) : VertexCoverInstance :=
  if g.edges.length = 0 then trivialVCYes
  else if 2 * (nonLoopEdges g).length < g.edges.length then
    if g.edges.length ≤ 4 * bestLoopSat g then trivialVCYes else trivialVCNo
  else
    let g' := dropLoops g
    ⟨khotRegevGraph hL q s g',
      (q + 2) * (2 * g'.edges.length * (2 * q) ^ (L - 1) * (2 * q))⟩

/-! ### Trivial YES / NO Lemmas and Basic Graph Structure -/

private theorem trivialVCYes_mem_yes {r : ℝ} : trivialVCYes ∈ (GapVertexCover r).yes := by
  rw [GapVertexCover, PromiseProblem.mem_yes_gapMin]
  have hcov : (⟨trivialVCYes.graph, 0⟩ : VertexCoverInstance) ∈ VertexCover :=
    ⟨∅, fun u v huv => by
      have h := (Cslib.Complexity.Graph.induced_adj (G := trivialVCYes.graph)).1 huv
      simp [trivialVCYes, Cslib.Complexity.Graph.toSimpleGraph_adj] at h, rfl⟩
  have h0 : trivialVCYes.graph.vertexCoverNum = 0 :=
    Nat.eq_zero_of_le_zero (Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover hcov)
  have hk : (trivialVCYes.k : ℝ) = 1 := by simp [trivialVCYes]
  rw [h0, hk]
  norm_num

private theorem two_le_trivialVCNo_vertexCoverNum : 2 ≤ trivialVCNo.graph.vertexCoverNum := by
  obtain ⟨S, hScov, hScard⟩ := trivialVCNo.graph.vertexCoverNum_mem_VertexCover
  dsimp only at hScard
  rw [← hScard]
  let v0 : {v // v ∈ trivialVCNo.graph.vertices} := ⟨0, by simp [trivialVCNo]⟩
  let v1 : {v // v ∈ trivialVCNo.graph.vertices} := ⟨1, by simp [trivialVCNo]⟩
  let v2 : {v // v ∈ trivialVCNo.graph.vertices} := ⟨2, by simp [trivialVCNo]⟩
  have hadj (a b : {v // v ∈ trivialVCNo.graph.vertices})
      (h : (a.1, b.1) ∈ [(0, 1), (1, 2), (2, 0)] ∧ a.1 ≠ b.1) :
      trivialVCNo.graph.induced.Adj a b :=
    (Cslib.Complexity.Graph.induced_adj (G := trivialVCNo.graph)).2
      (Cslib.Complexity.Graph.toSimpleGraph_adj.2 ⟨h.2, Or.inl h.1⟩)
  have hpair (a b : {v // v ∈ trivialVCNo.graph.vertices}) (hne : a ≠ b) (ha : a ∈ S)
      (hb : b ∈ S) : 2 ≤ S.card :=
    (Finset.card_pair hne).symm ▸ Finset.card_le_card
      (Finset.insert_subset_iff.2 ⟨ha, Finset.singleton_subset_iff.2 hb⟩)
  rcases hScov (hadj v0 v1 (by decide)) with h0 | h1
  · rcases hScov (hadj v1 v2 (by decide)) with h1' | h2'
    · exact hpair v0 v1 (by decide) h0 h1'
    · exact hpair v0 v2 (by decide) h0 h2'
  · rcases hScov (hadj v2 v0 (by decide)) with h2' | h0'
    · exact hpair v1 v2 (by decide) h1 h2'
    · exact hpair v0 v1 (by decide) h0' h1

private theorem trivialVCNo_mem_no {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    trivialVCNo ∈ (GapVertexCover (2 - δ)).no := by
  rw [GapVertexCover, PromiseProblem.mem_no_gapMin]
  have h2R : (2 : ℝ) ≤ trivialVCNo.graph.vertexCoverNum := by
    exact_mod_cast two_le_trivialVCNo_vertexCoverNum
  have hk : (trivialVCNo.k : ℝ) = 1 := by simp [trivialVCNo]
  rw [hk, mul_one]
  exact ⟨by linarith, by linarith⟩

private theorem card_KRTag (L q : ℕ) : Fintype.card (KRTag L q) = (2 * q) ^ L * (2 * q) := by
  simp [KRTag]

private theorem khotRegevGraph_card_vertices {L : ℕ} (hL : 0 < L) (q s : ℕ)
    (g' : Encoded.Graph (Fin L → Fin L)) :
    (khotRegevGraph hL q s g').vertices.toFinset.card =
      2 * g'.edges.length * Fintype.card (KRTag L q) := by
  simp [khotRegevGraph, List.toFinset_card_of_nodup List.nodup_range]

private theorem mem_khotRegevGraph_vertices {L : ℕ} (hL : 0 < L) (q s : ℕ)
    (g' : Encoded.Graph (Fin L → Fin L)) {x : ℕ} :
    x ∈ (khotRegevGraph hL q s g').vertices ↔
      x < 2 * g'.edges.length * Fintype.card (KRTag L q) := by
  simp [khotRegevGraph]

/-- Equivalence between `Fin (2 * m) × KRTag L q` and declared vertices of `khotRegevGraph`. -/
private noncomputable def krVertexEquiv {L : ℕ} (hL : 0 < L) (q s : ℕ) (hq : 0 < q)
    (g' : Encoded.Graph (Fin L → Fin L)) :
    Fin (2 * g'.edges.length) × KRTag L q ≃
      {x // x ∈ (khotRegevGraph hL q s g').vertices} :=
  let T := Fintype.card (KRTag L q)
  have hT : 0 < T := by
    dsimp only [T]; rw [card_KRTag]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  { toFun := fun ⟨v, t⟩ =>
      ⟨v.1 * T + (krTagEquiv L q t).1, by
        rw [mem_khotRegevGraph_vertices]
        have hv : v.1 + 1 ≤ 2 * g'.edges.length := v.2
        have ht : (krTagEquiv L q t).1 < T := (krTagEquiv L q t).2
        calc v.1 * T + (krTagEquiv L q t).1 < v.1 * T + T := Nat.add_lt_add_left ht _
          _ = (v.1 + 1) * T := by ring
          _ ≤ 2 * g'.edges.length * T := Nat.mul_le_mul_right T hv⟩
    invFun := fun x =>
      let hx := (mem_khotRegevGraph_vertices hL q s g').1 x.2
      (⟨x.1 / T, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
        (krTagEquiv L q).symm ⟨x.1 % T, Nat.mod_lt x.1 hT⟩)
    left_inv := fun ⟨v, t⟩ => by
      dsimp only
      have ht : (krTagEquiv L q t).1 < T := (krTagEquiv L q t).2
      have hdiv : (v.1 * T + (krTagEquiv L q t).1) / T = v.1 := by
        rw [mul_comm, Nat.mul_add_div hT, Nat.div_eq_of_lt ht, add_zero]
      have hmod : (v.1 * T + (krTagEquiv L q t).1) % T = (krTagEquiv L q t).1 := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
      refine Prod.ext (Fin.ext hdiv) ?_
      have hfin : (⟨(v.1 * T + (krTagEquiv L q t).1) % T, Nat.mod_lt _ hT⟩ : Fin T) =
          krTagEquiv L q t := Fin.ext hmod
      rw [hfin, Equiv.symm_apply_apply]
    right_inv := fun x => by
      refine Subtype.ext ?_
      dsimp only
      have hmod : (krTagEquiv L q ((krTagEquiv L q).symm ⟨x.1 % T, Nat.mod_lt x.1 hT⟩)).1 =
          x.1 % T := congrArg Fin.val (Equiv.apply_symm_apply _ _)
      rw [hmod, mul_comm]
      exact Nat.div_add_mod x.1 T }

private theorem krVertex_adj_of_disjoint {L : ℕ} (hL : 0 < L) {q s : ℕ} (hq : 0 < q)
    {g' : Encoded.Graph (Fin L → Fin L)} (u : Fin (2 * g'.edges.length))
    (w₁ w₂ w₁' w₂' : Fin s → ExpStep) (t₁ t₂ : KRTag L q)
    (hne : ((⟨regNeighbor g' u.1 (List.ofFn w₁) (List.ofFn w₂),
        regNeighbor_lt g' u.2 w₁ w₂⟩, t₁) : Fin (2 * g'.edges.length) × KRTag L q) ≠
      (⟨regNeighbor g' u.1 (List.ofFn w₁') (List.ofFn w₂'),
        regNeighbor_lt g' u.2 w₁' w₂'⟩, t₂))
    (hdisj : krDisjointUnder (regConstraint hL g' u.1 (List.ofFn w₁))
        (regConstraint hL g' u.1 (List.ofFn w₁')) t₁ t₂ = true) :
    (khotRegevGraph hL q s g').induced.Adj
      (krVertexEquiv hL q s hq g' (⟨regNeighbor g' u.1 (List.ofFn w₁) (List.ofFn w₂),
        regNeighbor_lt g' u.2 w₁ w₂⟩, t₁))
      (krVertexEquiv hL q s hq g' (⟨regNeighbor g' u.1 (List.ofFn w₁') (List.ofFn w₂'),
        regNeighbor_lt g' u.2 w₁' w₂'⟩, t₂)) := by
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  refine ⟨fun h => hne ((krVertexEquiv hL q s hq g').injective (Subtype.ext h)), Or.inl ?_⟩
  simp only [khotRegevGraph, List.mem_flatMap, List.mem_range, allExpWalks, allKRTags,
    Finset.mem_toList, Finset.mem_univ, true_and]
  refine ⟨u.1, u.2, w₁, w₂, w₁', w₂', t₁, t₂, ?_⟩
  rw [ite_eq_left hdisj]
  exact List.mem_singleton.2 rfl

private theorem krVertex_adj_iff {L : ℕ} (hL : 0 < L) {q s : ℕ} (hq : 0 < q)
    {g' : Encoded.Graph (Fin L → Fin L)} (p₁ p₂ : Fin (2 * g'.edges.length) × KRTag L q) :
    (khotRegevGraph hL q s g').induced.Adj
        (krVertexEquiv hL q s hq g' p₁) (krVertexEquiv hL q s hq g' p₂) →
      ∃ (u : Fin (2 * g'.edges.length)) (w₁ w₂ w₁' w₂' : Fin s → ExpStep),
        ((regNeighbor g' u.1 (List.ofFn w₁) (List.ofFn w₂) = p₁.1.1 ∧
          regNeighbor g' u.1 (List.ofFn w₁') (List.ofFn w₂') = p₂.1.1 ∧
          krDisjointUnder (regConstraint hL g' u.1 (List.ofFn w₁))
            (regConstraint hL g' u.1 (List.ofFn w₁')) p₁.2 p₂.2 = true) ∨
         (regNeighbor g' u.1 (List.ofFn w₁) (List.ofFn w₂) = p₂.1.1 ∧
          regNeighbor g' u.1 (List.ofFn w₁') (List.ofFn w₂') = p₁.1.1 ∧
          krDisjointUnder (regConstraint hL g' u.1 (List.ofFn w₁))
            (regConstraint hL g' u.1 (List.ofFn w₁')) p₂.2 p₁.2 = true)) := by
  intro hadj
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
  have hmem_edge (a b : Fin (2 * g'.edges.length) × KRTag L q)
      (hm : ((krVertexEquiv hL q s hq g' a).1, (krVertexEquiv hL q s hq g' b).1) ∈
        (khotRegevGraph hL q s g').edges) :
      ∃ (u : Fin (2 * g'.edges.length)) (w₁ w₂ w₁' w₂' : Fin s → ExpStep),
        regNeighbor g' u.1 (List.ofFn w₁) (List.ofFn w₂) = a.1.1 ∧
        regNeighbor g' u.1 (List.ofFn w₁') (List.ofFn w₂') = b.1.1 ∧
        krDisjointUnder (regConstraint hL g' u.1 (List.ofFn w₁))
          (regConstraint hL g' u.1 (List.ofFn w₁')) a.2 b.2 = true := by
    simp only [khotRegevGraph, List.mem_flatMap, List.mem_range, allExpWalks, allKRTags,
      Finset.mem_toList, Finset.mem_univ, true_and] at hm
    obtain ⟨u, hu, w₁, w₂, w₁', w₂', t₁, t₂, hite⟩ := hm
    split_ifs at hite with hdisj
    · rw [List.mem_singleton] at hite
      obtain ⟨h1, h2⟩ := Prod.mk.inj hite
      have heq1 : (⟨regNeighbor g' u (List.ofFn w₁) (List.ofFn w₂),
          regNeighbor_lt g' hu w₁ w₂⟩, t₁) = a :=
        (krVertexEquiv hL q s hq g').injective (Subtype.ext h1.symm)
      have heq2 : (⟨regNeighbor g' u (List.ofFn w₁') (List.ofFn w₂'),
          regNeighbor_lt g' hu w₁' w₂'⟩, t₂) = b :=
        (krVertexEquiv hL q s hq g').injective (Subtype.ext h2.symm)
      refine ⟨⟨u, hu⟩, w₁, w₂, w₁', w₂', congrArg (fun x => x.1.1) heq1,
        congrArg (fun x => x.1.1) heq2, ?_⟩
      rw [← congrArg Prod.snd heq1, ← congrArg Prod.snd heq2]
      exact hdisj
    · cases hite
  rcases hadj.2 with h1 | h2
  · obtain ⟨u, w₁, w₂, w₁', w₂', h⟩ := hmem_edge p₁ p₂ h1
    exact ⟨u, w₁, w₂, w₁', w₂', Or.inl h⟩
  · obtain ⟨u, w₁, w₂, w₁', w₂', h⟩ := hmem_edge p₂ p₁ h2
    exact ⟨u, w₁, w₂, w₁', w₂', Or.inr h⟩

/-! ### Completeness of the Khot–Regev Graph -/

theorem khotRegev_completeness {L : ℕ} (hL : 0 < L) {q s : ℕ} (hq : 4 ≤ q)
    {g' : Encoded.Graph (Fin L → Fin L)} (hg' : IsUniqueGame g') (hm : 0 < g'.edges.length)
    (hunsat : (g'.toGraph permutationEval).unsatVal ≤
      1 / (4 * (q : ℝ) * (Fintype.card (Fin s → ExpStep) : ℝ) ^ 2)) :
    ((khotRegevGraph hL q s g').vertexCoverNum : ℝ) ≤
      ((q + 2) * (2 * g'.edges.length * (2 * q) ^ (L - 1) * (2 * q)) : ℕ) := by
  classical
  have hq_pos : 0 < q := by omega
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨σ, hσ⟩ := (g'.toGraph permutationEval).exists_unsatFrac_eq_unsatVal
  let σ' : Fin (2 * g'.edges.length) → Fin L := fun u => σ (halfEndpt g' u.1)
  set D := Fintype.card (Fin s → ExpStep)
  have hD_pos : 0 < D := Fintype.card_pos
  -- Good right vertices `Vgood`: those with zero violated incident edges in `G_reg`.
  let Vgood : Finset (Fin (2 * g'.edges.length)) :=
    Finset.univ.filter fun v =>
      ∀ (u : Fin (2 * g'.edges.length)) (w₁ w₂ : Fin s → ExpStep),
        regNeighbor g' u.1 (List.ofFn w₁) (List.ofFn w₂) = v.1 →
        regConstraint hL g' u.1 (List.ofFn w₁) (σ' u) = σ' v
  -- Bound `|Vgoodᶜ| ≤ |violated edges in G_reg| ≤ unsatFrac σ * 2 * m * D²`.
  have hbad_le : ((Finset.univ \ Vgood).card : ℝ) ≤
      (1 / (4 * (q : ℝ))) * (2 * g'.edges.length : ℕ) := by
    let badEdges : Finset (Fin (2 * g'.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep)) :=
      Finset.univ.filter fun p =>
        regConstraint hL g' p.1.1 (List.ofFn p.2.1) (σ' p.1) ≠
          σ' ⟨regNeighbor g' p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
            regNeighbor_lt g' p.1.2 p.2.1 p.2.2⟩
    have hcard_bad_le : (Finset.univ \ Vgood).card ≤ badEdges.card := by
      have hsurj : Finset.univ \ Vgood ⊆ badEdges.image fun p =>
          ⟨regNeighbor g' p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
            regNeighbor_lt g' p.1.2 p.2.1 p.2.2⟩ := by
        intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Vgood, Finset.mem_filter,
          not_forall] at hv
        obtain ⟨u, w₁, w₂, hnb, hne⟩ := hv
        refine Finset.mem_image.2 ⟨(u, w₁, w₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext hnb⟩
        have hveq : (⟨regNeighbor g' u.1 (List.ofFn w₁) (List.ofFn w₂),
            regNeighbor_lt g' u.2 w₁ w₂⟩ : Fin (2 * g'.edges.length)) = v := Fin.ext hnb
        rwa [hveq]
      exact (Finset.card_le_card hsurj).trans Finset.card_image_le
    have hcomp := reg_completeness hL hg' s σ
    have hbad_eq : (badEdges.card : ℝ) / ((2 * g'.edges.length : ℕ) * D * D) =
        (g'.toGraph permutationEval).unsatFrac σ := by
      rw [← hcomp, Fintype.expect_eq_sum_div_card]
      have hcard_prod : (Fintype.card (Fin (2 * g'.edges.length) ×
          (Fin s → ExpStep) × (Fin s → ExpStep)) : ℝ) =
          (2 * g'.edges.length : ℕ) * D * D := by
        simp only [Fintype.card_prod, Fintype.card_fin, D]
        push_cast
        ring
      rw [hcard_prod]
      congr 1
      dsimp only [badEdges]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [σ']
      by_cases hsat : regConstraint hL g' p.1.1 (List.ofFn p.2.1) (σ (halfEndpt g' p.1.1)) =
          σ (halfEndpt g' (regNeighbor g' p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2))) <;>
        simp [hsat]
    have htot_pos : (0 : ℝ) < (2 * g'.edges.length : ℕ) * D * D := by
      have : (0 : ℝ) < (2 * g'.edges.length : ℕ) := Nat.cast_pos.2 (by omega)
      have : (0 : ℝ) < D := Nat.cast_pos.2 hD_pos
      positivity
    have hbad_bound : (badEdges.card : ℝ) ≤
        (g'.toGraph permutationEval).unsatFrac σ * ((2 * g'.edges.length : ℕ) * D * D) := by
      rw [← hbad_eq, div_mul_cancel₀ _ htot_pos.ne']
    have hcard_leR : ((Finset.univ \ Vgood).card : ℝ) ≤ badEdges.card := by
      exact_mod_cast hcard_bad_le
    have hD2 : (D : ℝ) ^ 2 ≠ 0 := by
      have : (0 : ℝ) < D := Nat.cast_pos.2 hD_pos
      positivity
    calc ((Finset.univ \ Vgood).card : ℝ) ≤ badEdges.card := hcard_leR
      _ ≤ (g'.toGraph permutationEval).unsatFrac σ * ((2 * g'.edges.length : ℕ) * D * D) :=
          hbad_bound
      _ ≤ (1 / (4 * (q : ℝ) * (D : ℝ) ^ 2)) * ((2 * g'.edges.length : ℕ) * D * D) := by
          rw [hσ]
          exact mul_le_mul_of_nonneg_right hunsat htot_pos.le
      _ = (1 / (4 * (q : ℝ))) * (2 * g'.edges.length : ℕ) := by field_simp
  -- Independent set `Iyes = {(v, t) : v ∈ Vgood, krTagBits t (σ' v) = true}`.
  let Ipairs : Finset (Fin (2 * g'.edges.length) × KRTag L q) :=
    Finset.univ.filter fun p => p.1 ∈ Vgood ∧ krTagBits p.2 (σ' p.1) = true
  let Iyes : Finset {x // x ∈ (khotRegevGraph hL q s g').vertices} :=
    Ipairs.map (krVertexEquiv hL q s hq_pos g').toEmbedding
  have hI_indep : (khotRegevGraph hL q s g').induced.IsIndepSet (Iyes : Set _) := by
    intro x hx y hy hxy hadj
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
    obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    have hp₁' := (Finset.mem_filter.1 hp₁).2
    have hp₂' := (Finset.mem_filter.1 hp₂).2
    obtain ⟨u, w₁, w₂, w₁', w₂', hcase⟩ := krVertex_adj_iff hL hq_pos p₁ p₂ hadj
    rcases hcase with ⟨hnb1, hnb2, hdisj⟩ | ⟨hnb1, hnb2, hdisj⟩
    · have h1 := (Finset.mem_filter.1 hp₁'.1).2 u w₁ w₂ hnb1
      have h2 := (Finset.mem_filter.1 hp₂'.1).2 u w₁' w₂' hnb2
      have hno := (of_decide_eq_true hdisj) (σ' u)
      rw [h1, h2] at hno
      exact hno ⟨hp₁'.2, hp₂'.2⟩
    · have h1 := (Finset.mem_filter.1 hp₂'.1).2 u w₁ w₂ hnb1
      have h2 := (Finset.mem_filter.1 hp₁'.1).2 u w₁' w₂' hnb2
      have hno := (of_decide_eq_true hdisj) (σ' u)
      rw [h1, h2] at hno
      exact hno ⟨hp₂'.2, hp₁'.2⟩
  -- Compute `|Iyes| = |Vgood| * (q - 1) * (2 * q) ^ (L - 1) * (2 * q)`.
  have htag_fiber (ℓ : Fin L) :
      (Finset.univ.filter fun t : KRTag L q => krTagBits t ℓ = true).card =
        (q - 1) * (2 * q) ^ (L - 1) * (2 * q) := by
    have hprod : Finset.univ.filter (fun t : KRTag L q => krTagBits t ℓ = true) =
        (Finset.univ.filter fun m : Fin L → Fin (2 * q) => decide ((m ℓ).val < q - 1) = true) ×ˢ
          (Finset.univ : Finset (Fin (2 * q))) := by
      ext ⟨m, c⟩
      simp [krTagBits]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    congr 1
    let splitE : (Fin L → Fin (2 * q)) ≃ Fin (2 * q) × ({j : Fin L // j ≠ ℓ} → Fin (2 * q)) :=
      { toFun := fun m => (m ℓ, fun j => m j.1)
        invFun := fun ⟨d, r⟩ j => if hj : j = ℓ then d else r ⟨j, hj⟩
        left_inv := fun m => funext fun j => by by_cases hj : j = ℓ <;> simp [hj]
        right_inv := fun ⟨d, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
    have hcard_eq :
        (Finset.univ.filter fun m : Fin L → Fin (2 * q) => decide ((m ℓ).val < q - 1) = true).card =
        ((Finset.univ.filter fun d : Fin (2 * q) => d.val < q - 1) ×ˢ
          (Finset.univ : Finset ({j : Fin L // j ≠ ℓ} → Fin (2 * q)))).card := by
      refine Finset.card_bij (fun m _ => splitE m) (fun m hm => ?_)
        (fun m₁ _ m₂ _ h => splitE.injective h) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hm
        simp [splitE, hm]
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨splitE.symm p, ?_, splitE.apply_symm_apply p⟩
        simp [splitE, hp]
    rw [hcard_eq, Finset.card_product, Fin.card_filter_val_lt, min_eq_right (by omega),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have hIyes_card : Iyes.card = Vgood.card * ((q - 1) * (2 * q) ^ (L - 1) * (2 * q)) := by
    rw [Finset.card_map]
    have hpart : Ipairs = Vgood.biUnion fun v =>
        (Finset.univ.filter fun t : KRTag L q => krTagBits t (σ' v) = true).map
          ⟨fun t => (v, t), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨v, t⟩
      simp only [Ipairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro ⟨hv, ht⟩; exact ⟨v, hv, t, ht, rfl⟩
      · rintro ⟨v', hv', t', ht', hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨hv', ht'⟩
    rw [hpart, Finset.card_biUnion]
    · simp only [Finset.card_map, htag_fiber, Finset.sum_const, smul_eq_mul]
    · intro v₁ _ v₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map]
      rintro x ⟨_, _, rfl⟩ ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  -- Complement of `Iyes` is a vertex cover of size `N - |Iyes|`.
  have hcov_le : (khotRegevGraph hL q s g').vertexCoverNum ≤
      (2 * g'.edges.length * Fintype.card (KRTag L q)) - Iyes.card := by
    refine Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover ⟨Iyesᶜ, ?_, ?_⟩
    · rw [← SimpleGraph.isIndepSet_compl_iff_isVertexCover, Finset.coe_compl, compl_compl]
      exact hI_indep
    · rw [Finset.card_compl, Cslib.Complexity.Graph.card_vertexSubtype,
        khotRegevGraph_card_vertices]
  have hVgood_lb : (1 - 1 / (4 * (q : ℝ))) * (2 * g'.edges.length : ℕ) ≤ Vgood.card := by
    have hsum : Vgood.card + (Finset.univ \ Vgood).card = 2 * g'.edges.length := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_univ Vgood
      rw [Fintype.card_fin] at this
      omega
    have hsumR : (Vgood.card : ℝ) + ((Finset.univ \ Vgood).card : ℝ) =
        (2 * g'.edges.length : ℕ) := by exact_mod_cast hsum
    linarith
  have hI_le_N : Iyes.card ≤ 2 * g'.edges.length * Fintype.card (KRTag L q) := by
    have := Finset.card_le_univ Iyes
    rwa [Cslib.Complexity.Graph.card_vertexSubtype, khotRegevGraph_card_vertices] at this
  have hcovR : ((khotRegevGraph hL q s g').vertexCoverNum : ℝ) ≤
      ((2 * g'.edges.length * Fintype.card (KRTag L q) : ℕ) : ℝ) - (Iyes.card : ℝ) := by
    have h1 : ((khotRegevGraph hL q s g').vertexCoverNum : ℝ) ≤
        (((2 * g'.edges.length * Fintype.card (KRTag L q)) - Iyes.card : ℕ) : ℝ) := by
      exact_mod_cast hcov_le
    rwa [Nat.cast_sub hI_le_N] at h1
  set B : ℝ := (((2 * q) ^ (L - 1) * (2 * q) : ℕ) : ℝ)
  have hB0 : 0 ≤ B := Nat.cast_nonneg _
  have hT_eq : (Fintype.card (KRTag L q) : ℝ) = (2 * (q : ℝ)) * B := by
    rw [card_KRTag]
    have hpow : (2 * q) ^ L = (2 * q) * (2 * q) ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    rw [hpow]; dsimp only [B]; push_cast; ring
  have hIyesR : (Iyes.card : ℝ) = (Vgood.card : ℝ) * (((q : ℝ) - 1) * B) := by
    rw [hIyes_card]
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
    dsimp only [B]; push_cast; rw [hq1]; ring
  have htarget : (((q + 2) * (2 * g'.edges.length * (2 * q) ^ (L - 1) * (2 * q)) : ℕ) : ℝ) =
      ((q : ℝ) + 2) * ((2 * g'.edges.length : ℕ) : ℝ) * B := by
    dsimp only [B]
    push_cast
    ring
  rw [htarget]
  have hq_ge : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hcoeff : (2 * (q : ℝ)) - (1 - 1 / (4 * (q : ℝ))) * ((q : ℝ) - 1) ≤ (q : ℝ) + 2 := by
    have hqne : (q : ℝ) ≠ 0 := by linarith
    have h1 : (1 - 1 / (4 * (q : ℝ))) * ((q : ℝ) - 1) =
        (q : ℝ) - 5 / 4 + 1 / (4 * (q : ℝ)) := by field_simp; ring
    have hpos : 0 < 1 / (4 * (q : ℝ)) := by positivity
    linarith
  have hVmul : (1 - 1 / (4 * (q : ℝ))) * ((2 * g'.edges.length : ℕ) : ℝ) * (((q : ℝ) - 1) * B) ≤
      (Iyes.card : ℝ) := by
    rw [hIyesR]
    exact mul_le_mul_of_nonneg_right hVgood_lb (by nlinarith)
  have hNR : ((2 * g'.edges.length * Fintype.card (KRTag L q) : ℕ) : ℝ) =
      ((2 * g'.edges.length : ℕ) : ℝ) * ((2 * (q : ℝ)) * B) := by
    rw [Nat.cast_mul, hT_eq]
  have hdiff :
      ((2 * g'.edges.length : ℕ) : ℝ) * ((2 * (q : ℝ)) * B) -
        (1 - 1 / (4 * (q : ℝ))) * ((2 * g'.edges.length : ℕ) : ℝ) * (((q : ℝ) - 1) * B) =
      ((2 * (q : ℝ)) - (1 - 1 / (4 * (q : ℝ))) * ((q : ℝ) - 1)) *
        (((2 * g'.edges.length : ℕ) : ℝ) * B) := by ring
  calc ((khotRegevGraph hL q s g').vertexCoverNum : ℝ)
      ≤ ((2 * g'.edges.length * Fintype.card (KRTag L q) : ℕ) : ℝ) - (Iyes.card : ℝ) := hcovR
    _ ≤ ((2 * g'.edges.length : ℕ) : ℝ) * ((2 * (q : ℝ)) * B) -
          (1 - 1 / (4 * (q : ℝ))) * ((2 * g'.edges.length : ℕ) : ℝ) * (((q : ℝ) - 1) * B) := by
        rw [hNR]; linarith
    _ = ((2 * (q : ℝ)) - (1 - 1 / (4 * (q : ℝ))) * ((q : ℝ) - 1)) *
          (((2 * g'.edges.length : ℕ) : ℝ) * B) := hdiff
    _ ≤ ((q : ℝ) + 2) * (((2 * g'.edges.length : ℕ) : ℝ) * B) :=
        mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (Nat.cast_nonneg _) hB0)
    _ = ((q : ℝ) + 2) * ((2 * g'.edges.length : ℕ) : ℝ) * B := by ring

/-! ### Soundness of the Khot–Regev Graph -/

/-- Existence of a deterministic right labeling `σV` achieving at least the expected satisfaction
under independent per-vertex distributions `rV v : Fin L → ℝ`. -/
private theorem exists_right_labeling_of_dist {L m s : ℕ}
    (nb : Fin m × (Fin s → ExpStep) × (Fin s → ExpStep) → Fin m)
    (req : Fin m × (Fin s → ExpStep) × (Fin s → ExpStep) → Fin L)
    (rV : Fin m → Fin L → ℝ) (hr0 : ∀ v ℓ, 0 ≤ rV v ℓ) (hr1 : ∀ v, ∑ ℓ, rV v ℓ = 1) :
    ∃ σV : Fin m → Fin L,
      𝔼 p : Fin m × (Fin s → ExpStep) × (Fin s → ExpStep), rV (nb p) (req p) ≤
        𝔼 p : Fin m × (Fin s → ExpStep) × (Fin s → ExpStep),
          if req p = σV (nb p) then (1 : ℝ) else 0 := by
  classical
  let W : (Fin m → Fin L) → ℝ := fun σ => ∏ v : Fin m, rV v (σ v)
  have hW0 (σ : Fin m → Fin L) : 0 ≤ W σ := prod_nonneg fun v _ => hr0 v (σ v)
  have hWsum : ∑ σ : Fin m → Fin L, W σ = 1 := by
    unfold W
    rw [← Fintype.prod_sum (fun (v : Fin m) (ℓ : Fin L) => rV v ℓ)]
    exact prod_eq_one fun v _ => hr1 v
  have hmargin (p : Fin m × (Fin s → ExpStep) × (Fin s → ExpStep)) :
      ∑ σ : Fin m → Fin L, W σ * (if req p = σ (nb p) then (1 : ℝ) else 0) = rV (nb p) (req p) := by
    have hprod (σ : Fin m → Fin L) :
        W σ * (if req p = σ (nb p) then (1 : ℝ) else 0) =
          ∏ v : Fin m, rV v (σ v) * (if v = nb p then (if req p = σ v then 1 else 0) else 1) := by
      unfold W
      simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]
    simp_rw [hprod]
    rw [← Fintype.prod_sum
      (fun (v : Fin m) (a : Fin L) =>
        rV v a * (if v = nb p then (if req p = a then 1 else 0) else 1))]
    have hfac (v : Fin m) :
        ∑ a : Fin L, rV v a * (if v = nb p then (if req p = a then 1 else 0) else 1) =
          if v = nb p then rV (nb p) (req p) else 1 := by
      by_cases hv : v = nb p
      · subst hv
        simp only [↓reduceIte, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ]
      · simp only [hv, ↓reduceIte, mul_one, hr1 v]
    simp only [hfac, prod_ite_eq', mem_univ, ↓reduceIte]
  have havg :
      ∑ σ : Fin m → Fin L, W σ *
          (𝔼 p : Fin m × (Fin s → ExpStep) × (Fin s → ExpStep),
            if req p = σ (nb p) then (1 : ℝ) else 0) =
        𝔼 p : Fin m × (Fin s → ExpStep) × (Fin s → ExpStep), rV (nb p) (req p) := by
    simp_rw [mul_expect]
    rw [← expect_sum_comm]
    exact expect_congr rfl fun p _ => hmargin p
  by_contra hno
  push Not at hno
  have hlt :
      ∑ σ : Fin m → Fin L, W σ *
          (𝔼 p : Fin m × (Fin s → ExpStep) × (Fin s → ExpStep),
            if req p = σ (nb p) then (1 : ℝ) else 0) <
        ∑ σ : Fin m → Fin L, W σ *
          (𝔼 p : Fin m × (Fin s → ExpStep) × (Fin s → ExpStep), rV (nb p) (req p)) := by
    have hex : ∃ σ : Fin m → Fin L, 0 < W σ := by
      by_contra hall
      push Not at hall
      have hzero : ∑ σ : Fin m → Fin L, W σ = 0 :=
        sum_eq_zero fun σ _ => le_antisymm (hall σ) (hW0 σ)
      linarith
    obtain ⟨σ₀, hσ₀⟩ := hex
    exact sum_lt_sum (fun σ _ => mul_le_mul_of_nonneg_left (hno σ).le (hW0 σ))
      ⟨σ₀, mem_univ σ₀, mul_lt_mul_of_pos_left (hno σ₀) hσ₀⟩
  rw [← sum_mul, hWsum, one_mul, havg] at hlt
  exact lt_irrefl _ hlt

/-- **Soundness of the Khot–Regev blown-up graph**: if `khotRegevGraph hL q s g'` has a vertex cover
of size `< (1 - 1 / q) * N`, then the regularized Unique Game has a bipartite labeling `(σU, σV)`
satisfying at least `(1 / q) * τ ^ 2 * (1 - θ ^ 2) ^ 2 / 16` fraction of its edges (where `θ, τ`
come from `exists_large_biasedNoisyInfluence_of_disjoint_zero` at `p = (q - 1) / (2 * q)` and
`γ = 1 / (4 * q)`). -/
theorem khotRegev_soundness {L : ℕ} (hL : 0 < L) {q s : ℕ} (hq : 4 ≤ q)
    {θ τ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hτ0 : 0 < τ)
    (hdict : ∀ (g : (Fin L → Bool) → ℝ),
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
      1 / (4 * (q : ℝ)) ≤ bernoulliAverage (((q - 1 : ℕ) : ℝ) / (2 * q : ℕ)) g →
      (∀ x y : Fin L → Bool, (∀ i, ¬ (x i = true ∧ y i = true)) → g x * g y = 0) →
      ∃ i : Fin L, τ < biasedNoisyInfluence (((q - 1 : ℕ) : ℝ) / (2 * q : ℕ)) θ g i)
    {g' : Encoded.Graph (Fin L → Fin L)} (hg' : IsUniqueGame g') (hm : 0 < g'.edges.length)
    (hvc : ((khotRegevGraph hL q s g').vertexCoverNum : ℝ) <
      (1 - 1 / (q : ℝ)) * (2 * g'.edges.length * Fintype.card (KRTag L q) : ℕ)) :
    ∃ σU σV : Fin (2 * g'.edges.length) → Fin L,
      (1 / (q : ℝ)) * τ ^ 2 * (1 - θ ^ 2) ^ 2 / 16 ≤
        𝔼 p : Fin (2 * g'.edges.length) × (Fin s → ExpStep) × (Fin s → ExpStep),
          if regConstraint hL g' p.1.1 (List.ofFn p.2.1) (σU p.1) =
              σV ⟨regNeighbor g' p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
                  regNeighbor_lt g' p.1.2 p.2.1 p.2.2⟩
          then (1 : ℝ) else 0 := by
  classical
  have hq_pos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
  set m2 := 2 * g'.edges.length
  have hm2 : 0 < m2 := by omega
  have : Nonempty (Fin m2) := ⟨⟨0, hm2⟩⟩
  set p : ℝ := ((q - 1 : ℕ) : ℝ) / (2 * q : ℕ)
  have hp0 : 0 < p := by
    dsimp only [p]
    have h1 : (0 : ℝ) < (q - 1 : ℕ) := Nat.cast_pos.2 (by omega)
    have h2 : (0 : ℝ) < (2 * q : ℕ) := Nat.cast_pos.2 (by omega)
    exact div_pos h1 h2
  have hp1 : p < 1 := by
    dsimp only [p]
    rw [div_lt_one (Nat.cast_pos.2 (by omega))]
    exact_mod_cast (show q - 1 < 2 * q by omega)
  -- Step 1: Extract independent set `I ⊆ Fin m2 × KRTag L q` of density `> 1 / q`.
  obtain ⟨S, hScov, hScard⟩ := (khotRegevGraph hL q s g').vertexCoverNum_mem_VertexCover
  let Iraw : Finset (Fin m2 × KRTag L q) :=
    Finset.univ.filter fun vt => krVertexEquiv hL q s hq_pos g' vt ∉ S
  have hIraw_indep : ∀ vt₁ ∈ Iraw, ∀ vt₂ ∈ Iraw,
      ¬ (khotRegevGraph hL q s g').induced.Adj
          (krVertexEquiv hL q s hq_pos g' vt₁) (krVertexEquiv hL q s hq_pos g' vt₂) := by
    intro vt₁ h₁ vt₂ h₂ hadj
    have h1 : krVertexEquiv hL q s hq_pos g' vt₁ ∉ S := (Finset.mem_filter.1 h₁).2
    have h2 : krVertexEquiv hL q s hq_pos g' vt₂ ∉ S := (Finset.mem_filter.1 h₂).2
    exact (hScov hadj).elim h1 h2
  have hIraw_card : (1 / (q : ℝ)) * (m2 * Fintype.card (KRTag L q) : ℕ) < Iraw.card := by
    have hcompl : Iraw.card + S.card = m2 * Fintype.card (KRTag L q) := by
      have hbij : Iraw.card = (Finset.univ \ S).card := by
        refine Finset.card_bij (fun vt _ => krVertexEquiv hL q s hq_pos g' vt)
          (fun vt hvt => Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hvt).2⟩)
          (fun _ _ _ _ h => (krVertexEquiv hL q s hq_pos g').injective h)
          (fun x hx => ⟨(krVertexEquiv hL q s hq_pos g').symm x,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by
              simpa [Equiv.apply_symm_apply] using (Finset.mem_sdiff.1 hx).2⟩,
            Equiv.apply_symm_apply _ _⟩)
      rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Cslib.Complexity.Graph.card_vertexSubtype, khotRegevGraph_card_vertices]
      have hSle : S.card ≤ m2 * Fintype.card (KRTag L q) := by
        have h1 : S.card ≤ Fintype.card {x // x ∈ (khotRegevGraph hL q s g').vertices} :=
          Finset.card_le_univ S
        rwa [Cslib.Complexity.Graph.card_vertexSubtype, khotRegevGraph_card_vertices] at h1
      dsimp only [m2] at hSle ⊢; omega
    have hcomplR : (Iraw.card : ℝ) + (S.card : ℝ) = (m2 * Fintype.card (KRTag L q) : ℕ) := by
      exact_mod_cast hcompl
    rw [hScard] at hcomplR; linarith
  -- Step 2: Clean `Iraw` to `Iclean` by removing `(v, m)` blocks with `≤ 1` copy in `Iraw`.
  let Iclean : Finset (Fin m2 × KRTag L q) :=
    Iraw.filter fun vt =>
      2 ≤ (Finset.univ.filter fun c : Fin (2 * q) => (vt.1, (vt.2.1, c)) ∈ Iraw).card
  have hIclean_sub : Iclean ⊆ Iraw := Finset.filter_subset _ _
  have hIclean_density :
      1 / (2 * (q : ℝ)) ≤ 𝔼 vt : Fin m2 × KRTag L q, if vt ∈ Iclean then (1 : ℝ) else 0 := by
    have hdiff_le : (Iraw \ Iclean).card ≤ m2 * (2 * q) ^ L := by
      have hproj : (Iraw \ Iclean).card ≤
          (Finset.univ : Finset (Fin m2 × (Fin L → Fin (2 * q)))).card := by
        refine Finset.card_le_card_of_injOn (fun vt => (vt.1, vt.2.1))
          (fun _ _ => Finset.mem_univ _) ?_
        intro vt₁ h₁ vt₂ h₂ hEq
        simp only [Finset.mem_coe, Finset.mem_sdiff, Iclean, Finset.mem_filter,
          not_and, not_le] at h₁ h₂
        have hlt1 := h₁.2 h₁.1
        obtain ⟨hv, hm⟩ := Prod.mk.inj hEq
        have hc_eq : vt₁.2.2 = vt₂.2.2 := by
          by_contra hne
          have hpair : {vt₁.2.2, vt₂.2.2} ⊆
              Finset.univ.filter fun c : Fin (2 * q) => (vt₁.1, (vt₁.2.1, c)) ∈ Iraw := by
            intro c hc
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rcases hc with rfl | rfl
            · exact h₁.1
            · rw [hv, hm]; exact h₂.1
          have h2le : 2 ≤ (Finset.univ.filter fun c : Fin (2 * q) =>
              (vt₁.1, (vt₁.2.1, c)) ∈ Iraw).card :=
            (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hpair)
          omega
        exact Prod.ext hv (Prod.ext hm hc_eq)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin] at hproj
      exact hproj
    have hN_pos : (0 : ℝ) < (m2 * Fintype.card (KRTag L q) : ℕ) := by
      rw [card_KRTag]
      exact Nat.cast_pos.2 (Nat.mul_pos hm2 (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)))
    have hclean_card :
        (Iraw.card : ℝ) - (m2 * (2 * q) ^ L : ℕ) ≤ Iclean.card := by
      have hsub : Iraw.card = Iclean.card + (Iraw \ Iclean).card := by
        rw [Finset.card_sdiff_of_subset hIclean_sub]
        have := Finset.card_le_card hIclean_sub
        omega
      have hsubR : (Iraw.card : ℝ) = (Iclean.card : ℝ) + ((Iraw \ Iclean).card : ℝ) := by
        exact_mod_cast hsub
      have hdR : ((Iraw \ Iclean).card : ℝ) ≤ (m2 * (2 * q) ^ L : ℕ) := by exact_mod_cast hdiff_le
      linarith
    have hNR_eq : ((m2 * (2 * q) ^ L : ℕ) : ℝ) =
        (1 / (2 * (q : ℝ))) * ((m2 * Fintype.card (KRTag L q) : ℕ) : ℝ) := by
      rw [card_KRTag]; push_cast; field_simp
    have hclean_lb :
        (1 / (2 * (q : ℝ))) * ((m2 * Fintype.card (KRTag L q) : ℕ) : ℝ) ≤ Iclean.card := by
      have hhalf : (1 / (q : ℝ)) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by field_simp; ring
      nlinarith [hIraw_card, hclean_card, hNR_eq, hhalf]
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Fintype.card_prod, Fintype.card_fin, le_div_iff₀ hN_pos]
    simpa only [Nat.cast_mul] using hclean_lb
  -- Step 3: Conditional density `f v x ∈ [0, 1]` of `Iclean` on fiber `krTagBits = x`.
  let f (v : Fin m2) (x : Fin L → Bool) : ℝ :=
    let fiber := Finset.univ.filter fun t : KRTag L q => krTagBits t = x
    (fiber.filter fun t => (v, t) ∈ Iclean).card / (fiber.card : ℝ)
  have hfiber_pos (x : Fin L → Bool) :
      0 < (Finset.univ.filter fun t : KRTag L q => krTagBits t = x).card := by
    refine Finset.card_pos.2 ⟨(fun i => if x i then ⟨0, by omega⟩ else ⟨q - 1, by omega⟩,
      ⟨0, by omega⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i => ?_⟩⟩
    cases h : x i <;> simp [krTagBits, h]; omega
  have hf_Icc (v : Fin m2) (x : Fin L → Bool) : 0 ≤ f v x ∧ f v x ≤ 1 := by
    dsimp only [f]
    have hpos : (0 : ℝ) < (Finset.univ.filter fun t : KRTag L q => krTagBits t = x).card :=
      Nat.cast_pos.2 (hfiber_pos x)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
      div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_filter_le _ _)) hpos.le⟩
  have hf_bernoulli (v : Fin m2) :
      bernoulliAverage p (f v) = 𝔼 t : KRTag L q, if (v, t) ∈ Iclean then (1 : ℝ) else 0 := by
    -- Rewrite `bernoulliAverage p (f v)` via `expect_fin_lt_eq_bernoulliAverage`.
    rw [← expect_fin_lt_eq_bernoulliAverage (q := 2 * q) (a := q - 1) (by omega) (by omega) (f v)]
    -- Average over `c : Fin (2 * q)` trivially (constant in `c`).
    have hconst_c :
        𝔼 m : Fin L → Fin (2 * q), f v (fun i => decide ((m i : ℕ) < q - 1)) =
          𝔼 t : KRTag L q, f v (krTagBits t) := by
      have : Nonempty (Fin (2 * q)) := ⟨⟨0, by omega⟩⟩
      rw [Fintype.expect_prod_type]
      exact expect_congr rfl fun m _ => (Fintype.expect_const _).symm
    rw [hconst_c, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := krTagBits) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _),
      ← Finset.sum_fiberwise_of_maps_to (g := krTagBits) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpos : ((Finset.univ.filter fun t : KRTag L q => krTagBits t = x).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.2 (hfiber_pos x)).ne'
    have hlhs : ∑ t ∈ Finset.univ.filter (fun t : KRTag L q => krTagBits t = x),
        f v (krTagBits t) =
        ((Finset.univ.filter fun t : KRTag L q => krTagBits t = x).filter
          fun t => (v, t) ∈ Iclean).card := by
      calc ∑ t ∈ Finset.univ.filter (fun t : KRTag L q => krTagBits t = x), f v (krTagBits t)
          = ∑ _t ∈ Finset.univ.filter (fun t : KRTag L q => krTagBits t = x), f v x :=
            Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]
        _ = ((Finset.univ.filter fun t : KRTag L q => krTagBits t = x).card : ℝ) * f v x := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (((Finset.univ.filter fun t : KRTag L q => krTagBits t = x).filter
              fun t => (v, t) ∈ Iclean).card : ℝ) := by
            dsimp only [f]
            exact mul_div_cancel₀ _ hpos
    rw [hlhs, Finset.sum_boole]
  -- Step 4: Average `f` over neighbors of `u ∈ U_reg`: `g_u(x) = 𝔼_{w₁, w₂} f_{v}(x ∘ π⁻¹)`.
  let πEquiv (u : Fin m2) (w₁ : Fin s → ExpStep) : Fin L ≃ Fin L :=
    Equiv.ofBijective _ (bijective_regConstraint hL hg' u.2 w₁)
  let gU (u : Fin m2) (x : Fin L → Bool) : ℝ :=
    𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
      f ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2), regNeighbor_lt g' u.2 w.1 w.2⟩
        (fun j => x ((πEquiv u w.1).symm j))
  have hgU_Icc (u : Fin m2) (x : Fin L → Bool) : 0 ≤ gU u x ∧ gU u x ≤ 1 := by
    refine ⟨expect_nonneg fun w _ => (hf_Icc _ _).1, ?_⟩
    calc gU u x ≤ 𝔼 _w : (Fin s → ExpStep) × (Fin s → ExpStep), (1 : ℝ) :=
          expect_le_expect fun w _ => (hf_Icc _ _).2
      _ = 1 := Fintype.expect_const 1
  -- Crucial property: `gU u x * gU u y = 0` on disjoint `(x, y)` (zero error via `Iclean`).
  have hgU_disj (u : Fin m2) (x y : Fin L → Bool)
      (hxy : ∀ i : Fin L, ¬ (x i = true ∧ y i = true)) : gU u x * gU u y = 0 := by
    by_contra hne
    have hx_pos : 0 < gU u x :=
      lt_of_le_of_ne (hgU_Icc u x).1 (fun h => hne (by rw [← h, zero_mul]))
    have hy_pos : 0 < gU u y :=
      lt_of_le_of_ne (hgU_Icc u y).1 (fun h => hne (by rw [← h, mul_zero]))
    have hex_w (z : Fin L → Bool) (hz : 0 < gU u z) :
        ∃ (w : (Fin s → ExpStep) × (Fin s → ExpStep)) (t : KRTag L q),
          krTagBits t = (fun j => z ((πEquiv u w.1).symm j)) ∧
          (⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
            regNeighbor_lt g' u.2 w.1 w.2⟩, t) ∈ Iclean := by
      have hw : ∃ w : (Fin s → ExpStep) × (Fin s → ExpStep),
          0 < f ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
            regNeighbor_lt g' u.2 w.1 w.2⟩ (fun j => z ((πEquiv u w.1).symm j)) := by
        by_contra hall
        push Not at hall
        have hle : gU u z ≤ 0 :=
          (expect_le_expect fun w _ => hall w).trans_eq (Fintype.expect_const 0)
        linarith
      obtain ⟨w, hfw⟩ := hw
      have hcard_pos : 0 < ((Finset.univ.filter fun t : KRTag L q =>
          krTagBits t = fun j => z ((πEquiv u w.1).symm j)).filter
          fun t => (⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
            regNeighbor_lt g' u.2 w.1 w.2⟩, t) ∈ Iclean).card := by
        by_contra hc0
        have h0 : ((Finset.univ.filter fun t : KRTag L q =>
            krTagBits t = fun j => z ((πEquiv u w.1).symm j)).filter
            fun t => (⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
              regNeighbor_lt g' u.2 w.1 w.2⟩, t) ∈ Iclean).card = 0 := by omega
        dsimp only [f] at hfw
        rw [h0, Nat.cast_zero, zero_div] at hfw
        exact lt_irrefl 0 hfw
      obtain ⟨t, ht⟩ := Finset.card_pos.1 hcard_pos
      rw [Finset.mem_filter, Finset.mem_filter] at ht
      exact ⟨w, t, ht.1.2, ht.2⟩
    obtain ⟨w, t₁, ht₁_bits, ht₁_mem⟩ := hex_w x hx_pos
    obtain ⟨w', t₂, ht₂_bits, ht₂_mem⟩ := hex_w y hy_pos
    let v₁ : Fin m2 := ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
      regNeighbor_lt g' u.2 w.1 w.2⟩
    let v₂ : Fin m2 := ⟨regNeighbor g' u.1 (List.ofFn w'.1) (List.ofFn w'.2),
      regNeighbor_lt g' u.2 w'.1 w'.2⟩
    have hdisj_tag (t₂' : KRTag L q) (hbits₂ : krTagBits t₂' = krTagBits t₂) :
        krDisjointUnder (regConstraint hL g' u.1 (List.ofFn w.1))
          (regConstraint hL g' u.1 (List.ofFn w'.1)) t₁ t₂' = true := by
      rw [krDisjointUnder, decide_eq_true_eq]
      intro i
      rw [ht₁_bits, hbits₂, ht₂_bits]
      have h1 : (πEquiv u w.1).symm (regConstraint hL g' u.1 (List.ofFn w.1) i) = i :=
        (πEquiv u w.1).symm_apply_apply i
      have h2 : (πEquiv u w'.1).symm (regConstraint hL g' u.1 (List.ofFn w'.1) i) = i :=
        (πEquiv u w'.1).symm_apply_apply i
      dsimp only
      rw [h1, h2]
      exact hxy i
    by_cases hsame : (v₁, t₁) = (v₂, t₂)
    · -- Same vertex `(v₁, t₁) = (v₂, t₂)`: `Iclean` provides a second copy `c' ≠ t₁.2`.
      have hge2 := (Finset.mem_filter.1 ht₁_mem).2
      have hne_c : ∃ c : Fin (2 * q), c ≠ t₁.2 ∧ (v₁, (t₁.1, c)) ∈ Iraw := by
        by_contra hno
        push Not at hno
        have hsub :
            (Finset.univ.filter fun c : Fin (2 * q) => (v₁, (t₁.1, c)) ∈ Iraw) ⊆ {t₁.2} := by
          intro c hc
          rw [Finset.mem_singleton]
          by_contra hcne
          exact hno c hcne (Finset.mem_filter.1 hc).2
        have hle1 : (Finset.univ.filter fun c : Fin (2 * q) =>
            (v₁, (t₁.1, c)) ∈ Iraw).card ≤ 1 :=
          (Finset.card_le_card hsub).trans (by simp)
        dsimp only [v₁] at hle1
        dsimp only at hge2
        omega
      obtain ⟨c, hc_ne, hc_mem⟩ := hne_c
      let t₂' : KRTag L q := (t₁.1, c)
      have hbits_eq : krTagBits t₂' = krTagBits t₂ := by
        have ht_eq : t₁ = t₂ := (Prod.mk.inj hsame).2
        rw [← ht_eq]; rfl
      have hne_vt : (v₁, t₁) ≠ (v₂, t₂') := by
        intro heq
        have hv_eq := (Prod.mk.inj heq).2
        exact hc_ne (congrArg Prod.snd hv_eq).symm
      have hv2_eq : v₁ = v₂ := (Prod.mk.inj hsame).1
      exact hIraw_indep (v₁, t₁) (hIclean_sub ht₁_mem) (v₂, t₂') (hv2_eq ▸ hc_mem)
        (krVertex_adj_of_disjoint hL hq_pos u w.1 w.2 w'.1 w'.2 t₁ t₂' hne_vt
          (hdisj_tag t₂' hbits_eq))
    · exact hIraw_indep (v₁, t₁) (hIclean_sub ht₁_mem) (v₂, t₂) (hIclean_sub ht₂_mem)
        (krVertex_adj_of_disjoint hL hq_pos u w.1 w.2 w'.1 w'.2 t₁ t₂ hsame
          (hdisj_tag t₂ rfl))
  -- Step 5: Bi-regularity gives `𝔼 u, bernoulliAverage p (gU u) = density(Iclean) ≥ 1 / (2 * q)`.
  have hmean_gU : 1 / (2 * (q : ℝ)) ≤ 𝔼 u : Fin m2, bernoulliAverage p (gU u) := by
    have hstep (u : Fin m2) :
        bernoulliAverage p (gU u) =
          𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
            bernoulliAverage p (f ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
              regNeighbor_lt g' u.2 w.1 w.2⟩) := by
      dsimp only [gU]
      rw [bernoulliAverage_expect_comm]
      refine expect_congr rfl fun w _ => ?_
      exact bernoulliAverage_reindex (πEquiv u w.1) p _
    simp_rw [hstep]
    rw [← Fintype.expect_prod_type
      (f := fun x : Fin m2 × (Fin s → ExpStep) × (Fin s → ExpStep) =>
        bernoulliAverage p (f ⟨regNeighbor g' x.1.1 (List.ofFn x.2.1) (List.ofFn x.2.2),
          regNeighbor_lt g' x.1.2 x.2.1 x.2.2⟩))]
    have hreg :
        𝔼 x : Fin m2 × (Fin s → ExpStep) × (Fin s → ExpStep),
            bernoulliAverage p (f ⟨regNeighbor g' x.1.1 (List.ofFn x.2.1) (List.ofFn x.2.2),
              regNeighbor_lt g' x.1.2 x.2.1 x.2.2⟩) =
          𝔼 v : Fin m2, bernoulliAverage p (f v) := by
      have hrew (x : Fin m2 × (Fin s → ExpStep) × (Fin s → ExpStep)) :
          bernoulliAverage p (f ⟨regNeighbor g' x.1.1 (List.ofFn x.2.1) (List.ofFn x.2.2),
            regNeighbor_lt g' x.1.2 x.2.1 x.2.2⟩) =
          bernoulliAverage p (f (regEdgeEquiv g' s x).1) := by
        congr 2
        exact Fin.ext (regEdgeEquiv_fst_val g' s x.1 x.2.1 x.2.2).symm
      simp_rw [hrew]
      rw [Fintype.expect_equiv (regEdgeEquiv g' s)
        (fun x => bernoulliAverage p (f (regEdgeEquiv g' s x).1))
        (fun y => bernoulliAverage p (f y.1)) (fun _ => rfl),
        Fintype.expect_prod_type]
      exact expect_congr rfl fun v _ => Fintype.expect_const (bernoulliAverage p (f v))
    rw [hreg]
    simp_rw [hf_bernoulli]
    rw [← Fintype.expect_prod_type
      (f := fun vt : Fin m2 × KRTag L q => if vt ∈ Iclean then (1 : ℝ) else 0)]
    exact hIclean_density
  -- Step 6: Markov yields `≥ 1/(4*q)` fraction of `u` with `bernoulliAverage p (gU u) ≥ 1/(4*q)`.
  let goodU : Finset (Fin m2) :=
    Finset.univ.filter fun u => 1 / (4 * (q : ℝ)) ≤ bernoulliAverage p (gU u)
  have hgoodU_frac : 1 / (4 * (q : ℝ)) ≤ (goodU.card : ℝ) / m2 := by
    have hle_u (u : Fin m2) : bernoulliAverage p (gU u) ≤
        (if u ∈ goodU then (1 : ℝ) else 0) + 1 / (4 * (q : ℝ)) := by
      by_cases hu : u ∈ goodU
      · rw [ite_eq_left hu]
        have hle1 : bernoulliAverage p (gU u) ≤ 1 := by
          calc bernoulliAverage p (gU u) ≤ bernoulliAverage p (fun _ => 1) :=
                bernoulliAverage_mono hp0.le hp1.le fun x => (hgU_Icc u x).2
            _ = 1 := bernoulliAverage_const p 1
        have : 0 ≤ 1 / (4 * (q : ℝ)) := by positivity
        linarith
      · rw [ite_eq_right hu, zero_add]
        simp only [goodU, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu
        exact hu.le
    have hexp := hmean_gU.trans (expect_le_expect fun u _ => hle_u u)
    rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Fintype.card_fin] at hexp
    have hsub : 1 / (2 * (q : ℝ)) - 1 / (4 * (q : ℝ)) = 1 / (4 * (q : ℝ)) := by field_simp; ring
    linarith
  -- Step 7: Extract influential coordinate `σU u` for each `u ∈ goodU`, and candidate lists `J v`.
  have hex_iU (u : Fin m2) (hu : u ∈ goodU) :
      ∃ i : Fin L, τ < biasedNoisyInfluence p θ (gU u) i :=
    hdict (gU u) (hgU_Icc u) (Finset.mem_filter.1 hu).2 (hgU_disj u)
  let σU : Fin m2 → Fin L := fun u =>
    if hu : u ∈ goodU then Classical.choose (hex_iU u hu) else ⟨0, hL⟩
  let J (v : Fin m2) : Finset (Fin L) :=
    Finset.univ.filter fun j => τ / 2 < biasedNoisyInfluence p θ (f v) j
  have h1θ2_pos : 0 < 1 - θ ^ 2 := by nlinarith
  have hJ_card (v : Fin m2) : ((J v).card : ℝ) ≤ 2 / (τ * (1 - θ ^ 2)) := by
    have hsum := sum_biasedNoisyInfluence_le hp0 hp1 hθ0.le hθ1 (hf_Icc v)
    have hlb : (τ / 2) * ((J v).card : ℝ) ≤ ∑ j : Fin L, biasedNoisyInfluence p θ (f v) j := by
      calc (τ / 2) * ((J v).card : ℝ)
          = ∑ _j ∈ J v, τ / 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ J v, biasedNoisyInfluence p θ (f v) j :=
            Finset.sum_le_sum fun j hj => (Finset.mem_filter.1 hj).2.le
        _ ≤ ∑ j : Fin L, biasedNoisyInfluence p θ (f v) j :=
            Finset.sum_le_univ_sum_of_nonneg fun j => biasedNoisyInfluence_nonneg p θ (f v) j
    have h2 : (τ / 2) * ((J v).card : ℝ) ≤ 1 / (1 - θ ^ 2) := hlb.trans hsum
    rw [le_div_iff₀ (by positivity : 0 < τ * (1 - θ ^ 2))]
    rw [le_div_iff₀ h1θ2_pos] at h2
    linarith
  -- Define right distribution `rV v`: uniform on `J v` if nonempty, else point mass at `0`.
  let rV (v : Fin m2) (j : Fin L) : ℝ :=
    if (J v).Nonempty then if j ∈ J v then 1 / ((J v).card : ℝ) else 0
    else if j = ⟨0, hL⟩ then 1 else 0
  have hrV0 (v : Fin m2) (j : Fin L) : 0 ≤ rV v j := by
    dsimp only [rV]
    split_ifs <;> positivity
  have hrV1 (v : Fin m2) : ∑ j : Fin L, rV v j = 1 := by
    dsimp only [rV]
    split_ifs with hne
    · have hcpos : ((J v).card : ℝ) ≠ 0 := (Nat.cast_pos.2 hne.card_pos).ne'
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul]
      field_simp
    · simp
  -- For every good `u`, `𝔼_w rV (nb (u, w)) (π (σU u)) ≥ τ² * (1 - θ²)² / 4`.
  have hgood_hit (u : Fin m2) (hu : u ∈ goodU) :
      τ ^ 2 * (1 - θ ^ 2) ^ 2 / 4 ≤
        𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
          rV ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
            regNeighbor_lt g' u.2 w.1 w.2⟩ (regConstraint hL g' u.1 (List.ofFn w.1) (σU u)) := by
    have hinf_gt : τ < biasedNoisyInfluence p θ (gU u) (σU u) := by
      simp only [σU, hu, ↓reduceDIte]
      exact Classical.choose_spec (hex_iU u hu)
    -- Jensen + permutation equivariance.
    have hjensen :
        biasedNoisyInfluence p θ (gU u) (σU u) ≤
          𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
            biasedNoisyInfluence p θ
              (f ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
                regNeighbor_lt g' u.2 w.1 w.2⟩)
              (regConstraint hL g' u.1 (List.ofFn w.1) (σU u)) := by
      refine (biasedNoisyInfluence_expect_le p θ _ (σU u)).trans ?_
      refine expect_le_expect fun w _ => ?_
      rw [biasedNoisyInfluence_comp_equiv p θ (πEquiv u w.1)]
      rfl
    have hpt_le (w : (Fin s → ExpStep) × (Fin s → ExpStep)) :
        let v : Fin m2 := ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
          regNeighbor_lt g' u.2 w.1 w.2⟩
        let j : Fin L := regConstraint hL g' u.1 (List.ofFn w.1) (σU u)
        biasedNoisyInfluence p θ (f v) j ≤
          (if j ∈ J v then (1 : ℝ) / (1 - θ ^ 2) else 0) + τ / 2 := by
      intro v j
      by_cases hj : j ∈ J v
      · rw [ite_eq_left hj]
        have hle1 : biasedNoisyInfluence p θ (f v) j ≤ 1 / (1 - θ ^ 2) :=
          (single_le_sum (fun k _ => biasedNoisyInfluence_nonneg p θ (f v) k) (mem_univ j)).trans
            (sum_biasedNoisyInfluence_le hp0 hp1 hθ0.le hθ1 (hf_Icc v))
        linarith
      · rw [ite_eq_right hj, zero_add]
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact hj
    have hprob_hit :
        τ * (1 - θ ^ 2) / 2 ≤
          𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
            if regConstraint hL g' u.1 (List.ofFn w.1) (σU u) ∈
                J ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
                  regNeighbor_lt g' u.2 w.1 w.2⟩
            then (1 : ℝ) else 0 := by
      have h1 := hinf_gt.le.trans (hjensen.trans (expect_le_expect fun w _ => hpt_le w))
      rw [expect_add_distrib, Fintype.expect_const] at h1
      have hscale :
          𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
              (if regConstraint hL g' u.1 (List.ofFn w.1) (σU u) ∈
                  J ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
                    regNeighbor_lt g' u.2 w.1 w.2⟩
               then (1 : ℝ) / (1 - θ ^ 2) else 0) =
            (1 / (1 - θ ^ 2)) *
              𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
                if regConstraint hL g' u.1 (List.ofFn w.1) (σU u) ∈
                    J ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
                      regNeighbor_lt g' u.2 w.1 w.2⟩
                then (1 : ℝ) else 0 := by
        rw [mul_expect]
        refine expect_congr rfl fun w _ => ?_
        split_ifs <;> ring
      rw [hscale] at h1
      have h2 : τ / 2 ≤ (1 / (1 - θ ^ 2)) *
          𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
            if regConstraint hL g' u.1 (List.ofFn w.1) (σU u) ∈
                J ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
                  regNeighbor_lt g' u.2 w.1 w.2⟩
            then (1 : ℝ) else 0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left h2 h1θ2_pos.le
      have hcancel : (1 - θ ^ 2) * (1 / (1 - θ ^ 2)) = 1 := by field_simp
      rw [← mul_assoc, hcancel, one_mul] at hmul
      linarith
    have hrV_ge (w : (Fin s → ExpStep) × (Fin s → ExpStep)) :
        let v : Fin m2 := ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
          regNeighbor_lt g' u.2 w.1 w.2⟩
        let j : Fin L := regConstraint hL g' u.1 (List.ofFn w.1) (σU u)
        (τ * (1 - θ ^ 2) / 2) * (if j ∈ J v then (1 : ℝ) else 0) ≤ rV v j := by
      intro v j
      by_cases hj : j ∈ J v
      · rw [ite_eq_left hj, mul_one]
        have hne : (J v).Nonempty := ⟨j, hj⟩
        dsimp only [rV]
        rw [ite_eq_left hne, ite_eq_left hj]
        have hc_pos : (0 : ℝ) < (J v).card := Nat.cast_pos.2 hne.card_pos
        rw [le_div_iff₀ hc_pos]
        have hJ := hJ_card v
        have hmul := mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ τ * (1 - θ ^ 2) / 2)
        have hsimp : (τ * (1 - θ ^ 2) / 2) * (2 / (τ * (1 - θ ^ 2))) = 1 := by
          have : τ * (1 - θ ^ 2) ≠ 0 := (mul_pos hτ0 h1θ2_pos).ne'
          field_simp
        linarith
      · rw [ite_eq_right hj, mul_zero]
        exact hrV0 v j
    calc τ ^ 2 * (1 - θ ^ 2) ^ 2 / 4
        = (τ * (1 - θ ^ 2) / 2) * (τ * (1 - θ ^ 2) / 2) := by ring
      _ ≤ (τ * (1 - θ ^ 2) / 2) *
            𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
              if regConstraint hL g' u.1 (List.ofFn w.1) (σU u) ∈
                  J ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
                    regNeighbor_lt g' u.2 w.1 w.2⟩
              then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left hprob_hit (by positivity)
      _ = 𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
            (τ * (1 - θ ^ 2) / 2) *
              (if regConstraint hL g' u.1 (List.ofFn w.1) (σU u) ∈
                  J ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
                    regNeighbor_lt g' u.2 w.1 w.2⟩
               then (1 : ℝ) else 0) := by rw [mul_expect]
      _ ≤ 𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
            rV ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
              regNeighbor_lt g' u.2 w.1 w.2⟩ (regConstraint hL g' u.1 (List.ofFn w.1) (σU u)) :=
          expect_le_expect fun w _ => hrV_ge w
  -- Step 8: Average over `u ∈ Fin m2` and derandomize `rV` to deterministic `σV`.
  have htot_exp :
      (1 / (q : ℝ)) * τ ^ 2 * (1 - θ ^ 2) ^ 2 / 16 ≤
        𝔼 p : Fin m2 × (Fin s → ExpStep) × (Fin s → ExpStep),
          rV ⟨regNeighbor g' p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
              regNeighbor_lt g' p.1.2 p.2.1 p.2.2⟩
            (regConstraint hL g' p.1.1 (List.ofFn p.2.1) (σU p.1)) := by
    rw [Fintype.expect_prod_type]
    have hu_lb (u : Fin m2) :
        (τ ^ 2 * (1 - θ ^ 2) ^ 2 / 4) * (if u ∈ goodU then (1 : ℝ) else 0) ≤
          𝔼 w : (Fin s → ExpStep) × (Fin s → ExpStep),
            rV ⟨regNeighbor g' u.1 (List.ofFn w.1) (List.ofFn w.2),
              regNeighbor_lt g' u.2 w.1 w.2⟩ (regConstraint hL g' u.1 (List.ofFn w.1) (σU u)) := by
      by_cases hu : u ∈ goodU
      · rw [ite_eq_left hu, mul_one]; exact hgood_hit u hu
      · rw [ite_eq_right hu, mul_zero]; exact expect_nonneg fun _ _ => hrV0 _ _
    calc (1 / (q : ℝ)) * τ ^ 2 * (1 - θ ^ 2) ^ 2 / 16
        = (τ ^ 2 * (1 - θ ^ 2) ^ 2 / 4) * (1 / (4 * (q : ℝ))) := by ring
      _ ≤ (τ ^ 2 * (1 - θ ^ 2) ^ 2 / 4) * ((goodU.card : ℝ) / m2) :=
          mul_le_mul_of_nonneg_left hgoodU_frac (by positivity)
      _ = 𝔼 u : Fin m2, (τ ^ 2 * (1 - θ ^ 2) ^ 2 / 4) * (if u ∈ goodU then (1 : ℝ) else 0) := by
          rw [← mul_expect, Fintype.expect_eq_sum_div_card, Finset.sum_boole,
            Finset.filter_mem_eq_inter, Finset.univ_inter, Fintype.card_fin]
      _ ≤ _ := expect_le_expect fun u _ => hu_lb u
  obtain ⟨σV, hσV⟩ := exists_right_labeling_of_dist
    (fun p : Fin m2 × (Fin s → ExpStep) × (Fin s → ExpStep) =>
      ⟨regNeighbor g' p.1.1 (List.ofFn p.2.1) (List.ofFn p.2.2),
        regNeighbor_lt g' p.1.2 p.2.1 p.2.2⟩)
    (fun p => regConstraint hL g' p.1.1 (List.ofFn p.2.1) (σU p.1))
    rV hrV0 hrV1
  exact ⟨σU, σV, htot_exp.trans hσV⟩

/-! ### Polynomial-Time Computability of `ugToVertexCover` -/

private theorem computableInPolyTime_khotRegevGraph {L : ℕ} (hL : 0 < L) (q s : ℕ) :
    ComputableInPolyTime (khotRegevGraph hL q s) (encUG L) encGraph := by
  unfold khotRegevGraph
  set T := Fintype.card (KRTag L q)
  have hm : ComputableInPolyTime (fun g' : Encoded.Graph (Fin L → Fin L) => g'.edges.length)
      (encUG L) encUnary :=
    (length_list (encUGEdge L)).comp' (Encoded.Graph.isPolyTime_edges id')
  have hm2 : ComputableInPolyTime (fun g' : Encoded.Graph (Fin L → Fin L) => 2 * g'.edges.length)
      (encUG L) encUnary :=
    unary_mul' (const 2) hm
  have hverts_u : ComputableInPolyTime
      (fun g' : Encoded.Graph (Fin L → Fin L) => List.range (2 * g'.edges.length * T))
      (encUG L) (encList encUnary) :=
    unary_range' (unary_mul' hm2 (const T))
  have hverts : ComputableInPolyTime
      (fun g' : Encoded.Graph (Fin L → Fin L) => List.range (2 * g'.edges.length * T))
      (encUG L) (encList encNat) := by
    have h := mapWithInput (f := fun _ (n : ℕ) => n) hverts_u
      (unary_to_binary.comp' (snd (encUG L) encUnary))
    convert h using 1
    funext g'
    simp
  -- For fixed constants `(w₁, w₂, w₁', w₂', t₁, t₂)`, compute the 0-or-1-element edge list.
  have hsingle (w₁ w₂ w₁' w₂' : Fin s → ExpStep) (t₁ t₂ : KRTag L q) :
      ComputableInPolyTime
        (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
          let v₁ := regNeighbor p.1 p.2 (List.ofFn w₁) (List.ofFn w₂)
          let v₂ := regNeighbor p.1 p.2 (List.ofFn w₁') (List.ofFn w₂')
          let π₁ := regConstraint hL p.1 p.2 (List.ofFn w₁)
          let π₂ := regConstraint hL p.1 p.2 (List.ofFn w₁')
          if krDisjointUnder π₁ π₂ t₁ t₂ = true then
            [(v₁ * T + (krTagEquiv L q t₁).1, v₂ * T + (krTagEquiv L q t₂).1)]
          else [])
        (encPair (encUG L) encUnary) (encList (encPair encNat encNat)) := by
    have hv1 := computableInPolyTime_regNeighbor L (List.ofFn w₁) (List.ofFn w₂)
    have hv2 := computableInPolyTime_regNeighbor L (List.ofFn w₁') (List.ofFn w₂')
    have hπ1 := computableInPolyTime_regConstraint hL (List.ofFn w₁)
    have hπ2 := computableInPolyTime_regConstraint hL (List.ofFn w₁')
    have hid1 : ComputableInPolyTime
        (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
          regNeighbor p.1 p.2 (List.ofFn w₁) (List.ofFn w₂) * T + (krTagEquiv L q t₁).1)
        (encPair (encUG L) encUnary) encNat :=
      unary_to_binary.comp' (unary_add' (unary_mul' hv1 (const T)) (const (krTagEquiv L q t₁).1))
    have hid2 : ComputableInPolyTime
        (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
          regNeighbor p.1 p.2 (List.ofFn w₁') (List.ofFn w₂') * T + (krTagEquiv L q t₂).1)
        (encPair (encUG L) encUnary) encNat :=
      unary_to_binary.comp' (unary_add' (unary_mul' hv2 (const T)) (const (krTagEquiv L q t₂).1))
    have hcond : ComputableInPolyTime
        (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
          decide (krDisjointUnder (regConstraint hL p.1 p.2 (List.ofFn w₁))
            (regConstraint hL p.1 p.2 (List.ofFn w₁')) t₁ t₂ = true))
        (encPair (encUG L) encUnary) encBool := by
      have hf : ComputableInPolyTime
          (fun πs : (Fin L → Fin L) × (Fin L → Fin L) =>
            decide (krDisjointUnder πs.1 πs.2 t₁ t₂ = true))
          (encPair (encPi (encFinEnum (Fin L))) (encPi (encFinEnum (Fin L)))) encBool :=
        ComputableInPolyTime.of_finite _
      exact hf.comp' (hπ1.prod hπ2)
    have hpair : ComputableInPolyTime
        (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
          [(regNeighbor p.1 p.2 (List.ofFn w₁) (List.ofFn w₂) * T + (krTagEquiv L q t₁).1,
            regNeighbor p.1 p.2 (List.ofFn w₁') (List.ofFn w₂') * T + (krTagEquiv L q t₂).1)])
        (encPair (encUG L) encUnary) (encList (encPair encNat encNat)) :=
      cons' (hid1.prod hid2) (const [])
    exact ite_decide
      (condition := fun p => krDisjointUnder (regConstraint hL p.1 p.2 (List.ofFn w₁))
        (regConstraint hL p.1 p.2 (List.ofFn w₁')) t₁ t₂ = true)
      hcond hpair (const [])
  have hu_edges : ComputableInPolyTime
      (fun p : Encoded.Graph (Fin L → Fin L) × ℕ =>
        (allExpWalks s).flatMap fun w₁ =>
          (allExpWalks s).flatMap fun w₂ =>
            (allExpWalks s).flatMap fun w₁' =>
              (allExpWalks s).flatMap fun w₂' =>
                (allKRTags L q).flatMap fun t₁ =>
                  (allKRTags L q).flatMap fun t₂ =>
                    let v₁ := regNeighbor p.1 p.2 (List.ofFn w₁) (List.ofFn w₂)
                    let v₂ := regNeighbor p.1 p.2 (List.ofFn w₁') (List.ofFn w₂')
                    let π₁ := regConstraint hL p.1 p.2 (List.ofFn w₁)
                    let π₂ := regConstraint hL p.1 p.2 (List.ofFn w₁')
                    if krDisjointUnder π₁ π₂ t₁ t₂ = true then
                      [(v₁ * T + (krTagEquiv L q t₁).1, v₂ * T + (krTagEquiv L q t₂).1)]
                    else [])
      (encPair (encUG L) encUnary) (encList (encPair encNat encNat)) :=
    flatMapConst (allExpWalks s) fun w₁ _ =>
      flatMapConst (allExpWalks s) fun w₂ _ =>
        flatMapConst (allExpWalks s) fun w₁' _ =>
          flatMapConst (allExpWalks s) fun w₂' _ =>
            flatMapConst (allKRTags L q) fun t₁ _ =>
              flatMapConst (allKRTags L q) fun t₂ _ =>
                hsingle w₁ w₂ w₁' w₂' t₁ t₂
  have hedges : ComputableInPolyTime
      (fun g' : Encoded.Graph (Fin L → Fin L) =>
        (List.range (2 * g'.edges.length)).flatMap fun u =>
          (allExpWalks s).flatMap fun w₁ =>
            (allExpWalks s).flatMap fun w₂ =>
              (allExpWalks s).flatMap fun w₁' =>
                (allExpWalks s).flatMap fun w₂' =>
                  (allKRTags L q).flatMap fun t₁ =>
                    (allKRTags L q).flatMap fun t₂ =>
                      let v₁ := regNeighbor g' u (List.ofFn w₁) (List.ofFn w₂)
                      let v₂ := regNeighbor g' u (List.ofFn w₁') (List.ofFn w₂')
                      let π₁ := regConstraint hL g' u (List.ofFn w₁)
                      let π₂ := regConstraint hL g' u (List.ofFn w₁')
                      if krDisjointUnder π₁ π₂ t₁ t₂ = true then
                        [(v₁ * T + (krTagEquiv L q t₁).1, v₂ * T + (krTagEquiv L q t₂).1)]
                      else [])
      (encUG L) (encList (encPair encNat encNat)) :=
    flatMapWithInput
      (f := fun g' u =>
        (allExpWalks s).flatMap fun w₁ =>
          (allExpWalks s).flatMap fun w₂ =>
            (allExpWalks s).flatMap fun w₁' =>
              (allExpWalks s).flatMap fun w₂' =>
                (allKRTags L q).flatMap fun t₁ =>
                  (allKRTags L q).flatMap fun t₂ =>
                    let v₁ := regNeighbor g' u (List.ofFn w₁) (List.ofFn w₂)
                    let v₂ := regNeighbor g' u (List.ofFn w₁') (List.ofFn w₂')
                    let π₁ := regConstraint hL g' u (List.ofFn w₁)
                    let π₂ := regConstraint hL g' u (List.ofFn w₁')
                    if krDisjointUnder π₁ π₂ t₁ t₂ = true then
                      [(v₁ * T + (krTagEquiv L q t₁).1, v₂ * T + (krTagEquiv L q t₂).1)]
                    else [])
      (unary_range' hm2) hu_edges
  exact encGraph_mk_polyTime hverts hedges

theorem computableInPolyTime_ugToVertexCover {L : ℕ} (hL : 0 < L) (q s : ℕ) :
    ComputableInPolyTime (ugToVertexCover hL q s) (encUG L) encVertexCoverInstance := by
  unfold ugToVertexCover
  have hm : ComputableInPolyTime (fun g : Encoded.Graph (Fin L → Fin L) => g.edges.length)
      (encUG L) encUnary :=
    (length_list (encUGEdge L)).comp' (Encoded.Graph.isPolyTime_edges id')
  have hnon : ComputableInPolyTime
      (fun g : Encoded.Graph (Fin L → Fin L) => (nonLoopEdges g).length) (encUG L) encUnary :=
    (length_list (encUGEdge L)).comp' (computableInPolyTime_nonLoopEdges L)
  have hloop : ComputableInPolyTime (bestLoopSat (L := L)) (encUG L) encUnary :=
    computableInPolyTime_bestLoopSat L
  have hdrop : ComputableInPolyTime (dropLoops (L := L)) (encUG L) (encUG L) :=
    computableInPolyTime_dropLoops L
  have hnon' : ComputableInPolyTime
      (fun g : Encoded.Graph (Fin L → Fin L) => (dropLoops g).edges.length) (encUG L) encUnary :=
    (length_list (encUGEdge L)).comp' (Encoded.Graph.isPolyTime_edges hdrop)
  have hmain_graph : ComputableInPolyTime
      (fun g : Encoded.Graph (Fin L → Fin L) => khotRegevGraph hL q s (dropLoops g))
      (encUG L) encGraph :=
    (computableInPolyTime_khotRegevGraph hL q s).comp' hdrop
  have hmain_k : ComputableInPolyTime
      (fun g : Encoded.Graph (Fin L → Fin L) =>
        (q + 2) * (2 * (dropLoops g).edges.length * (2 * q) ^ (L - 1) * (2 * q)))
      (encUG L) encNat :=
    unary_to_binary.comp'
      (unary_mul' (const (q + 2))
        (unary_mul' (unary_mul' (unary_mul' (const 2) hnon') (const ((2 * q) ^ (L - 1))))
          (const (2 * q))))
  have hmain := encVertexCoverInstance_mk_polyTime hmain_graph hmain_k
  have hyes : ComputableInPolyTime (fun _ : Encoded.Graph (Fin L → Fin L) => trivialVCYes)
      (encUG L) encVertexCoverInstance := const trivialVCYes
  have hno : ComputableInPolyTime (fun _ : Encoded.Graph (Fin L → Fin L) => trivialVCNo)
      (encUG L) encVertexCoverInstance := const trivialVCNo
  have hbranch2 := ite_decide (condition := fun g => g.edges.length ≤ 4 * bestLoopSat g)
    (unary_le' hm (unary_mul' (const 4) hloop)) hyes hno
  have hbranch1 := ite_decide (condition := fun g => 2 * (nonLoopEdges g).length < g.edges.length)
    (unary_lt' (unary_mul' (const 2) hnon) hm) hbranch2 hmain
  have hcond0 : ComputableInPolyTime
      (fun g : Encoded.Graph (Fin L → Fin L) => decide (g.edges.length = 0))
      (encUG L) encBool := decide_eq' hm (const 0)
  have hres := ite_decide (condition := fun g => g.edges.length = 0) hcond0 hyes hbranch1
  exact hres

/-! ### Khot–Regev `(2 - δ)` Vertex Cover NP-Hardness -/

private theorem L_pos_of_npHard_gapUniqueGames {L : ℕ} {c s : ℝ} (hsc : s < c) (hc : c ≤ 1)
    (hhard : PromiseProblem.NPHard (encUG L) (GapUniqueGames (Fin L) c s)) : 0 < L := by
  by_contra hL0
  have hL : L = 0 := by omega
  subst hL
  obtain ⟨f, -, -, hno⟩ := hhard encVertexCoverInstance VertexCover VertexCover.mem_NP
  have hnotvc : trivialVCNo ∈ (PromiseProblem.ofSet VertexCover).no := fun h => by
    have := Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover h
    have := two_le_trivialVCNo_vertexCoverNum
    simp [trivialVCNo] at this ⊢; omega
  have hfn : f trivialVCNo ∈ (GapUniqueGames (Fin 0) c s).no := hno hnotvc
  simp only [GapUniqueGames, PromiseProblem.restrict, PromiseProblem.mem_no_gapMax,
    Set.mem_inter_iff] at hfn
  have hu0 : ((f trivialVCNo).toGraph permutationEval).unsatVal = 0 := by
    have : IsEmpty (ℕ → Fin 0) := ⟨fun σ => (σ 0).elim0⟩
    simp [ConstraintGraph.unsatVal]
  rw [hu0, sub_zero] at hfn
  linarith [hfn.1.1]

/-- **Khot–Regev Theorem**: assuming `Cslib.Complexity.UniqueGamesConjecture`, for every
`0 < δ < 1`, `GapVertexCover (2 - δ)` is `NP`-hard. -/
theorem khotRegev_gapVertexCover_npHard (hUGC : UniqueGamesConjecture) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    PromiseProblem.NPHard encVertexCoverInstance (GapVertexCover (2 - δ)) := by
  set q : ℕ := max 4 (Nat.ceil (6 / δ))
  have hq4 : 4 ≤ q := le_max_left 4 _
  have hq_pos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
  have h6_le : 6 / δ ≤ (q : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 _)
  have hratio_strict : (2 - δ) * ((q : ℝ) + 2) < 2 * (q : ℝ) - 2 := by
    have h6 : 6 ≤ (q : ℝ) * δ := (div_le_iff₀ hδ).1 h6_le
    nlinarith
  set p : ℝ := ((q - 1 : ℕ) : ℝ) / (2 * q : ℕ)
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
  have hp_ge : 1 / 4 ≤ p := by
    dsimp only [p]
    rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.2 (by omega)), hq1_cast]
    push_cast
    have : (4 : ℝ) ≤ q := by exact_mod_cast hq4
    linarith
  have hp_lt : p < 1 / 2 := by
    dsimp only [p]
    rw [div_lt_div_iff₀ (Nat.cast_pos.2 (by omega)) (by norm_num), hq1_cast]
    push_cast; linarith
  obtain ⟨θ, τ, hθ0, hθ1, hτ0, hdict⟩ :=
    exists_large_biasedNoisyInfluence_of_disjoint_zero hp_ge hp_lt
      (show 0 < 1 / (4 * (q : ℝ)) by positivity)
  have h1θ2_pos : 0 < 1 - θ ^ 2 := by nlinarith
  set δKR : ℝ := (1 / (q : ℝ)) * τ ^ 2 * (1 - θ ^ 2) ^ 2 / 16
  have hδKR_pos : 0 < δKR := by positivity
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one (show 0 < δKR / 4 by positivity) expMu_lt_one
  set D : ℕ := Fintype.card (Fin s → ExpStep)
  have hD_pos : 0 < D := Fintype.card_pos
  have hDR : (0 : ℝ) < D := Nat.cast_pos.2 hD_pos
  set εUG : ℝ := min (1 / 8) (1 / (8 * (q : ℝ) * (D : ℝ) ^ 2))
  set δUG : ℝ := min (1 / 8) (δKR / 20)
  have hεUG : 0 < εUG := lt_min (by norm_num) (by positivity)
  have hδUG : 0 < δUG := lt_min (by norm_num) (by positivity)
  have hεUG_le : εUG ≤ 1 / 8 := min_le_left _ _
  have hδUG_le : δUG ≤ 1 / 8 := min_le_left _ _
  have hgap : δUG < 1 - εUG := by linarith
  obtain ⟨L, hUG_hard⟩ := hUGC εUG δUG hεUG hδUG hgap
  have hL : 0 < L := L_pos_of_npHard_gapUniqueGames hgap (by linarith) hUG_hard
  refine hUG_hard.trans
    ⟨ugToVertexCover hL q s, computableInPolyTime_ugToVertexCover hL q s, ?_, ?_⟩
  · intro g hg
    obtain ⟨hval, hUG⟩ := hg
    rw [PromiseProblem.mem_yes_gapMax] at hval
    unfold ugToVertexCover
    by_cases hm0 : g.edges.length = 0
    · rw [ite_eq_left hm0]; exact trivialVCYes_mem_yes
    · rw [ite_eq_right hm0]
      have hm_pos : 0 < g.edges.length := Nat.pos_of_ne_zero hm0
      have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
      by_cases hloop : 2 * (nonLoopEdges g).length < g.edges.length
      · rw [ite_eq_left hloop]
        obtain ⟨σ, hσ⟩ := (g.toGraph permutationEval).exists_unsatFrac_eq_unsatVal
        have hsat_ge : (7 / 8 : ℝ) * g.edges.length ≤ satEdgeCount g σ := by
          have h1 := one_sub_unsatFrac_eq g hm_pos σ
          rw [hσ] at h1
          have h78 : (7 / 8 : ℝ) ≤ (satEdgeCount g σ : ℝ) / g.edges.length := by linarith
          rwa [le_div_iff₀ (Nat.cast_pos.2 hm_pos)] at h78
        have h4 : g.edges.length ≤ 4 * bestLoopSat g := by
          have h1 : (satEdgeCount g σ : ℝ) ≤ bestLoopSat g + (nonLoopEdges g).length := by
            exact_mod_cast satEdgeCount_le_bestLoopSat_add_nonLoops g σ
          have h2 : 2 * ((nonLoopEdges g).length : ℝ) < g.edges.length := by exact_mod_cast hloop
          have h3 : (g.edges.length : ℝ) ≤ 4 * (bestLoopSat g : ℝ) := by linarith
          exact_mod_cast h3
        rw [ite_eq_left h4]
        exact trivialVCYes_mem_yes
      · rw [ite_eq_right hloop]
        push Not at hloop
        set g' := dropLoops g
        have hm' : 0 < g'.edges.length := by
          dsimp only [g']; rw [edges_dropLoops]; omega
        have hunsat' : (g'.toGraph permutationEval).unsatVal ≤
            1 / (4 * (q : ℝ) * (D : ℝ) ^ 2) := by
          have h1 := unsatVal_dropLoops_le hm_pos hloop
          have h2 : (g.toGraph permutationEval).unsatVal ≤ εUG := by linarith
          have h3 : εUG ≤ 1 / (8 * (q : ℝ) * (D : ℝ) ^ 2) := min_le_right _ _
          have h4 : 2 * (1 / (8 * (q : ℝ) * (D : ℝ) ^ 2)) =
              1 / (4 * (q : ℝ) * (D : ℝ) ^ 2) := by ring
          linarith
        rw [GapVertexCover, PromiseProblem.mem_yes_gapMin]
        exact khotRegev_completeness hL hq4 (isUniqueGame_dropLoops hUG) hm' hunsat'
  · intro g hg
    obtain ⟨hval, hUG⟩ := hg
    rw [PromiseProblem.mem_no_gapMax] at hval
    unfold ugToVertexCover
    by_cases hm0 : g.edges.length = 0
    · exfalso
      have : IsEmpty (Fin g.edges.length) := Fintype.card_eq_zero_iff.1 (by simp [hm0])
      have hu0 : (g.toGraph permutationEval).unsatVal = 0 := ConstraintGraph.unsatVal_of_isEmpty _
      rw [hu0, sub_zero] at hval
      linarith [hval.1]
    · rw [ite_eq_right hm0]
      have hm_pos : 0 < g.edges.length := Nat.pos_of_ne_zero hm0
      by_cases hloop : 2 * (nonLoopEdges g).length < g.edges.length
      · rw [ite_eq_left hloop]
        obtain ⟨σ, hσ⟩ := bestLoopSat_le_maxSat hL g
        have hsat_le : (satEdgeCount g σ : ℝ) / g.edges.length ≤ δUG := by
          rw [← one_sub_unsatFrac_eq g hm_pos σ]
          have h1 := (g.toGraph permutationEval).unsatVal_le σ
          linarith [hval.1]
        have hlt_loop : ¬ (g.edges.length ≤ 4 * bestLoopSat g) := by
          intro hge
          have h1 : (bestLoopSat g : ℝ) ≤ (satEdgeCount g σ : ℝ) := by exact_mod_cast hσ
          have h2 : (satEdgeCount g σ : ℝ) ≤ δUG * g.edges.length :=
            (div_le_iff₀ (Nat.cast_pos.2 hm_pos)).1 hsat_le
          have h3 : (g.edges.length : ℝ) ≤ 4 * (bestLoopSat g : ℝ) := by exact_mod_cast hge
          have hmR : (0 : ℝ) < g.edges.length := Nat.cast_pos.2 hm_pos
          nlinarith
        rw [ite_eq_right hlt_loop]
        exact trivialVCNo_mem_no hδ hδ1
      · rw [ite_eq_right hloop]
        push Not at hloop
        set g' := dropLoops g
        have hm' : 0 < g'.edges.length := by
          dsimp only [g']; rw [edges_dropLoops]; omega
        rw [GapVertexCover, PromiseProblem.mem_no_gapMin]
        set kNat : ℕ := (q + 2) * (2 * g'.edges.length * (2 * q) ^ (L - 1) * (2 * q))
        have hk_pos : 0 < kNat := Nat.mul_pos (by omega)
          (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega))
        have hvc_lb : (1 - 1 / (q : ℝ)) *
            (2 * g'.edges.length * Fintype.card (KRTag L q) : ℕ) ≤
            (khotRegevGraph hL q s g').vertexCoverNum := by
          by_contra hlt
          push Not at hlt
          obtain ⟨σU, σV, hsat_lb⟩ :=
            khotRegev_soundness hL hq4 hθ0 hθ1 hτ0 (fun f hf hm' hdisj => hdict f hf hm' hdisj)
              (isUniqueGame_dropLoops hUG) hm' hlt
          have hsat_ub := reg_soundness hL (isUniqueGame_dropLoops hUG) (dropLoops_loopless g) hm'
            s σU σV
          have hval' := one_sub_unsatVal_dropLoops_le hm_pos hloop
          have hδ_le : δUG ≤ δKR / 20 := min_le_right _ _
          have hval'_le : 1 - (g'.toGraph permutationEval).unsatVal ≤ 2 * δUG :=
            hval'.trans (mul_le_mul_of_nonneg_left hval.1 zero_le_two)
          have hmu_le : 2 * expMu ^ s < δKR / 2 := by linarith
          dsimp only [δKR] at hδ_le hmu_le
          linarith
        have hgap_k : (2 - δ) * (kNat : ℝ) ≤
            (1 - 1 / (q : ℝ)) * (2 * g'.edges.length * Fintype.card (KRTag L q) : ℕ) := by
          set B : ℝ := ((2 * g'.edges.length * (2 * q) ^ (L - 1) * (2 * q) : ℕ) : ℝ)
          have hB_pos : 0 < B := Nat.cast_pos.2
            (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega))
          have hkR : (kNat : ℝ) = ((q : ℝ) + 2) * B := by dsimp only [kNat, B]; push_cast; ring
          have hNR : ((2 * g'.edges.length * Fintype.card (KRTag L q) : ℕ) : ℝ) =
              (2 * (q : ℝ)) * B := by
            rw [card_KRTag]
            have hpow : (2 * q) ^ L = (2 * q) * (2 * q) ^ (L - 1) := by
              conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
            rw [hpow]; dsimp only [B]; push_cast; ring
          rw [hkR, hNR]
          have hcoeff : (1 - 1 / (q : ℝ)) * (2 * (q : ℝ)) = 2 * (q : ℝ) - 2 := by
            have hqne : (q : ℝ) ≠ 0 := hqR.ne'
            field_simp
          nlinarith
        refine ⟨hgap_k.trans hvc_lb, ?_⟩
        have hkR : (0 : ℝ) < kNat := Nat.cast_pos.2 hk_pos
        nlinarith


end CslibFrontier.PCP
