module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Vertex Expanders, Private Neighbors, and Tree Closure

Combinatorial theory of unbalanced bipartite vertex expanders, unique-neighbor private-set
decompositions, and monotone expander closure trees over rooted trees of right-vertex deletions.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.Expander.BipartiteGraph`: finite left-neighborhood
  representation of a bipartite graph, with `neighborsSet`, `IsExpander`, and `deleteClosure`.
* `CslibFrontier.Foundations.Combinatorics.Expander.LabeledTree`: finite rooted labeled trees,
  `IsMonotoneBound`, and `IsClosureFor`.

## Main results

* `CslibFrontier.Foundations.Combinatorics.Expander.exists_disjoint_private_neighbors`: every
  small left subset of a lossless `(r, Δ, (1 - η) Δ)`-expander admits pairwise-disjoint private
  neighbor sets of size at least `(1 - 2 * η) * Δ`.
* `CslibFrontier.Foundations.Combinatorics.Expander.exists_tree_expander_closure`: every monotone
  rooted tree of bounded right-vertex subsets admits an aligned monotone expander-closure tree
  preserving `(r, Δ, β Δ)`-expansion after deletion at every node.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.Expander

/-- A bipartite graph between left vertices `L` and right vertices `R`, given by left
neighborhoods. -/
@[ext]
structure BipartiteGraph (L R : Type*) where
  /-- The right-neighborhood of each left vertex. -/
  neighbors : L → Finset R

namespace BipartiteGraph

variable {L R : Type*}

/-- The neighborhood `N_G(S)` of a set `S` of left vertices. -/
def neighborsSet [DecidableEq R] (G : BipartiteGraph L R) (S : Finset L) : Finset R :=
  S.biUnion G.neighbors

/-- Membership in `G.neighborsSet S`. -/
theorem mem_neighborsSet_iff [DecidableEq R] (G : BipartiteGraph L R) {S : Finset L} {v : R} :
    v ∈ G.neighborsSet S ↔ ∃ u ∈ S, v ∈ G.neighbors u := by
  rw [neighborsSet, Finset.mem_biUnion]

/-- Monotonicity of `neighborsSet`. -/
theorem neighborsSet_mono [DecidableEq R] (G : BipartiteGraph L R) {S T : Finset L}
    (hST : S ⊆ T) : G.neighborsSet S ⊆ G.neighborsSet T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hST

/-- `neighborsSet` of the empty set is empty. -/
@[simp]
theorem neighborsSet_empty [DecidableEq R] (G : BipartiteGraph L R) :
    G.neighborsSet ∅ = ∅ :=
  Finset.biUnion_empty

/-- `neighborsSet` of a singleton is `G.neighbors u`. -/
@[simp]
theorem neighborsSet_singleton [DecidableEq R] (G : BipartiteGraph L R) (u : L) :
    G.neighborsSet {u} = G.neighbors u :=
  Finset.singleton_biUnion

/-- `neighborsSet` distributes over unions. -/
theorem neighborsSet_union [DecidableEq R] [DecidableEq L] (G : BipartiteGraph L R)
    (S T : Finset L) : G.neighborsSet (S ∪ T) = G.neighborsSet S ∪ G.neighborsSet T :=
  Finset.union_biUnion

/-- A bipartite graph `G` is an `(r, Δ, α Δ)`-expander if every left vertex has degree at most `Δ`
and every `S ⊆ L` with `|S| ≤ r` satisfies `|N_G(S)| ≥ α Δ |S|`. -/
def IsExpander [DecidableEq R] (G : BipartiteGraph L R) (r Δ : ℕ) (α : ℝ) : Prop :=
  (∀ u, (G.neighbors u).card ≤ Δ) ∧
    ∀ S : Finset L, S.card ≤ r → α * Δ * S.card ≤ (G.neighborsSet S).card

/-- Characterization of `BipartiteGraph.IsExpander`. -/
theorem isExpander_iff [DecidableEq R] {G : BipartiteGraph L R} {r Δ : ℕ} {α : ℝ} :
    G.IsExpander r Δ α ↔
      (∀ u, (G.neighbors u).card ≤ Δ) ∧
        ∀ S : Finset L, S.card ≤ r → α * Δ * S.card ≤ (G.neighborsSet S).card :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Degree bound for an expander. -/
theorem IsExpander.card_neighbors_le [DecidableEq R] {G : BipartiteGraph L R} {r Δ : ℕ} {α : ℝ}
    (hG : G.IsExpander r Δ α) (u : L) : (G.neighbors u).card ≤ Δ :=
  hG.1 u

/-- Expansion bound for any subset `S` of size at most `r`. -/
theorem IsExpander.card_neighborsSet_ge [DecidableEq R] {G : BipartiteGraph L R} {r Δ : ℕ} {α : ℝ}
    (hG : G.IsExpander r Δ α) {S : Finset L} (hS : S.card ≤ r) :
    α * Δ * S.card ≤ (G.neighborsSet S).card :=
  hG.2 S hS

/-- Decreasing the expansion parameter `α` preserves expansion. -/
theorem IsExpander.mono_alpha [DecidableEq R] {G : BipartiteGraph L R} {r Δ : ℕ} {α α' : ℝ}
    (hG : G.IsExpander r Δ α) (hα : α' ≤ α) : G.IsExpander r Δ α' :=
  ⟨hG.1, fun S hS ↦ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg Δ)) (Nat.cast_nonneg _)).trans (hG.2 S hS)⟩

/-- The induced subgraph `G - T - N_G(T) - S` obtained by removing left vertices `T` together with
their neighbors `N_G(T)` and right vertices `S`. -/
def deleteClosure [DecidableEq R] (G : BipartiteGraph L R) (T : Finset L) (S : Finset R) :
    BipartiteGraph { u : L // u ∉ T } R :=
  ⟨fun u ↦ G.neighbors u.1 \ (G.neighborsSet T ∪ S)⟩

/-- Neighborhoods in `G.deleteClosure T S`. -/
@[simp]
theorem deleteClosure_neighbors [DecidableEq R] (G : BipartiteGraph L R) (T : Finset L)
    (S : Finset R) (u : { u : L // u ∉ T }) :
    (G.deleteClosure T S).neighbors u = G.neighbors u.1 \ (G.neighborsSet T ∪ S) := by
  rw [deleteClosure]

/-- Neighborhood of a subset in `G.deleteClosure T S` equals `N_G(U) \ (N_G(T) ∪ S)`. -/
theorem neighborsSet_deleteClosure [DecidableEq R] (G : BipartiteGraph L R)
    (T : Finset L) (S : Finset R) (U : Finset { u : L // u ∉ T }) :
    (G.deleteClosure T S).neighborsSet U =
      G.neighborsSet (U.map ⟨Subtype.val, Subtype.val_injective⟩) \ (G.neighborsSet T ∪ S) := by
  ext v
  simp only [neighborsSet, deleteClosure, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨u, hu, hv, hnot⟩
    exact ⟨⟨u.1, ⟨u, hu, rfl⟩, hv⟩, hnot⟩
  · rintro ⟨⟨w, ⟨u, hu, rfl⟩, hv⟩, hnot⟩
    exact ⟨u, hu, hv, hnot⟩

end BipartiteGraph

/-- Unique-neighbor private-set decomposition: in any `(r, Δ, (1 - η) Δ)`-expander `G`, every left
subset `U` of size at most `r` admits pairwise-disjoint private neighbor sets
`N_i ⊆ G.neighbors i` (`i ∈ U`) of cardinality at least `(1 - 2 * η) * Δ`. -/
theorem exists_disjoint_private_neighbors {L R : Type*} [DecidableEq R]
    {G : BipartiteGraph L R} {r Δ : ℕ} {η : ℝ} (hG : G.IsExpander r Δ (1 - η))
    {U : Finset L} (hU : U.card ≤ r) :
    ∃ N : L → Finset R,
      (∀ i ∈ U, N i ⊆ G.neighbors i ∧ (1 - 2 * η) * Δ ≤ (N i).card) ∧
      (U : Set L).PairwiseDisjoint N := by
  classical
  suffices h : ∀ k (U : Finset L), U.card = k → U.card ≤ r →
      ∃ N : L → Finset R,
        (∀ i ∈ U, N i ⊆ G.neighbors i ∧ (1 - 2 * η) * Δ ≤ (N i).card) ∧
        (∀ i ∈ U, N i ⊆ G.neighborsSet U) ∧
        (U : Set L).PairwiseDisjoint N by
    obtain ⟨N, h1, _, h3⟩ := h U.card U rfl hU
    exact ⟨N, h1, h3⟩
  intro k
  induction k with
  | zero =>
    intro U hUk _
    have hUe : U = ∅ := Finset.card_eq_zero.mp hUk
    subst hUe
    exact ⟨fun _ ↦ ∅, by simp, by simp, by simp⟩
  | succ k ih =>
    intro U hUk hUr
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    let degIn : R → ℕ := fun v ↦ (U.filter fun u ↦ v ∈ G.neighbors u).card
    let uniq : Finset R := (G.neighborsSet U).filter fun v ↦ degIn v = 1
    have hdouble : ∑ u ∈ U, (G.neighbors u).card = ∑ v ∈ G.neighborsSet U, degIn v := by
      have hlhs : ∑ u ∈ U, (G.neighbors u).card =
          ∑ u ∈ U, ∑ v ∈ G.neighborsSet U, if v ∈ G.neighbors u then 1 else 0 := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.card_filter]
        congr 1
        ext v
        simp only [Finset.mem_filter, iff_and_self]
        intro hv
        exact (BipartiteGraph.mem_neighborsSet_iff G).mpr ⟨u, hu, hv⟩
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [degIn]
      rw [Finset.card_filter]
    have hsum_le : ∑ u ∈ U, (G.neighbors u).card ≤ Δ * U.card := by
      calc ∑ u ∈ U, (G.neighbors u).card
          ≤ ∑ _u ∈ U, Δ := Finset.sum_le_sum fun u _ ↦ hG.card_neighbors_le u
        _ = U.card * Δ := by simp
        _ = Δ * U.card := Nat.mul_comm _ _
    have hsum_ge : uniq.card + 2 * ((G.neighborsSet U).card - uniq.card) ≤
        ∑ v ∈ G.neighborsSet U, degIn v := by
      have hsplit : ∑ v ∈ G.neighborsSet U, degIn v =
          (∑ v ∈ uniq, degIn v) + ∑ v ∈ G.neighborsSet U \ uniq, degIn v := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [hsplit]
      have h1 : ∑ v ∈ uniq, degIn v = uniq.card := by
        calc ∑ v ∈ uniq, degIn v = ∑ _v ∈ uniq, 1 :=
              Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
          _ = uniq.card := by simp
      have h2 : 2 * ((G.neighborsSet U).card - uniq.card) ≤
          ∑ v ∈ G.neighborsSet U \ uniq, degIn v := by
        have hge2 : ∀ v ∈ G.neighborsSet U \ uniq, 2 ≤ degIn v := by
          intro v hv
          obtain ⟨hvN, hvNot⟩ := Finset.mem_sdiff.mp hv
          obtain ⟨u, huU, hvu⟩ := (BipartiteGraph.mem_neighborsSet_iff G).mp hvN
          have hpos : 0 < degIn v := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, hvu⟩⟩
          have hne1 : degIn v ≠ 1 := fun h1' ↦ hvNot (Finset.mem_filter.mpr ⟨hvN, h1'⟩)
          omega
        calc 2 * ((G.neighborsSet U).card - uniq.card)
            = 2 * (G.neighborsSet U \ uniq).card := by
              rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
          _ = ∑ _v ∈ G.neighborsSet U \ uniq, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ v ∈ G.neighborsSet U \ uniq, degIn v := Finset.sum_le_sum hge2
      omega
    have huniq_sub : uniq.card ≤ (G.neighborsSet U).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have huniq_ge : (1 - 2 * η) * Δ * U.card ≤ uniq.card := by
      have hexp := hG.card_neighborsSet_ge hUr
      have hcomb : (uniq.card : ℝ) + 2 * (((G.neighborsSet U).card : ℝ) - uniq.card) ≤
          Δ * U.card := by
        have hnat : uniq.card + 2 * ((G.neighborsSet U).card - uniq.card) ≤ Δ * U.card :=
          hsum_ge.trans (hdouble ▸ hsum_le)
        have hcast : ((uniq.card + 2 * ((G.neighborsSet U).card - uniq.card) : ℕ) : ℝ) ≤
            ((Δ * U.card : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub huniq_sub,
          Nat.cast_mul] at hcast
        exact hcast
      linarith
    have huniq_sum : ∑ u ∈ U, (uniq ∩ G.neighbors u).card = uniq.card := by
      have h1 : ∑ u ∈ U, (uniq ∩ G.neighbors u).card =
          ∑ u ∈ U, ∑ v ∈ uniq, if v ∈ G.neighbors u then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.card_filter]
        rfl
      rw [h1, Finset.sum_comm]
      calc ∑ v ∈ uniq, ∑ u ∈ U, (if v ∈ G.neighbors u then 1 else 0)
          = ∑ v ∈ uniq, degIn v :=
            Finset.sum_congr rfl fun v _ ↦ by dsimp only [degIn]; rw [Finset.card_filter]
        _ = ∑ _v ∈ uniq, 1 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = uniq.card := by simp
    have hex_i : ∃ i ∈ U, (1 - 2 * η) * Δ ≤ ((uniq ∩ G.neighbors i).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ u ∈ U, ((uniq ∩ G.neighbors u).card : ℝ) <
          ∑ _u ∈ U, (1 - 2 * η) * Δ :=
        Finset.sum_lt_sum_of_nonempty hUne hall
      rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, huniq_sum] at hlt
      linarith
    obtain ⟨i, hiU, hi_ge⟩ := hex_i
    have herase_card : (U.erase i).card = k := by
      rw [Finset.card_erase_of_mem hiU, hUk]; rfl
    have herase_le : (U.erase i).card ≤ r :=
      (Finset.card_le_card (Finset.erase_subset i U)).trans hUr
    obtain ⟨N', hN'1, hN'2, hN'3⟩ := ih (U.erase i) herase_card herase_le
    let N : L → Finset R := fun u ↦ if u = i then uniq ∩ G.neighbors i else N' u
    have hdisj_i : Disjoint (uniq ∩ G.neighbors i) (G.neighborsSet (U.erase i)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨hv_uniq, hvi⟩ := Finset.mem_inter.mp hv1
      obtain ⟨j, hj_er, hvj⟩ := (BipartiteGraph.mem_neighborsSet_iff G).mp hv2
      obtain ⟨hji, hjU⟩ := Finset.mem_erase.mp hj_er
      have hdeg1 : degIn v = 1 := (Finset.mem_filter.mp hv_uniq).2
      have hsub2 : ({i, j} : Finset L) ⊆ U.filter fun u ↦ v ∈ G.neighbors u := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact Finset.mem_filter.mpr ⟨hiU, hvi⟩
        · rw [Finset.mem_singleton.mp hu']
          exact Finset.mem_filter.mpr ⟨hjU, hvj⟩
      have hcard2 := Finset.card_le_card hsub2
      rw [Finset.card_pair (Ne.symm hji)] at hcard2
      change 2 ≤ degIn v at hcard2
      omega
    refine ⟨N, ?_, ?_, ?_⟩
    · intro u hu
      by_cases hui : u = i
      · subst hui
        simp only [N, ↓reduceIte]
        exact ⟨Finset.inter_subset_right, hi_ge⟩
      · simp only [N, hui, ↓reduceIte]
        exact hN'1 u (Finset.mem_erase.mpr ⟨hui, hu⟩)
    · intro u hu
      by_cases hui : u = i
      · subst hui
        simp only [N, ↓reduceIte]
        exact Finset.inter_subset_left.trans (Finset.filter_subset _ _)
      · simp only [N, hui, ↓reduceIte]
        exact (hN'2 u (Finset.mem_erase.mpr ⟨hui, hu⟩)).trans
          (G.neighborsSet_mono (Finset.erase_subset i U))
    · intro u hu v hv huv
      change Disjoint (N u) (N v)
      dsimp only [N]
      by_cases hui : u = i
      · subst hui
        have hvi : v ≠ u := huv.symm
        simp only [↓reduceIte, hvi]
        exact Finset.disjoint_of_subset_right (hN'2 v (Finset.mem_erase.mpr ⟨hvi, hv⟩)) hdisj_i
      · by_cases hvi : v = i
        · subst hvi
          simp only [hui, ↓reduceIte]
          exact (Finset.disjoint_of_subset_right
            (hN'2 u (Finset.mem_erase.mpr ⟨hui, hu⟩)) hdisj_i).symm
        · simp only [hui, hvi, ↓reduceIte]
          exact hN'3 (Finset.mem_erase.mpr ⟨hui, hu⟩) (Finset.mem_erase.mpr ⟨hvi, hv⟩) huv

/-- Single-step maximum-cardinality closure extending `T_u` to a subset `T_v` of size at most `r`
with `|N_G(T_v) \ S_v| ≤ β Δ |T_v|`. -/
private theorem exists_next_closure {m n r Δ : ℕ} {α β : ℝ}
    {G : BipartiteGraph (Fin m) (Fin n)} (hG : G.IsExpander r Δ α)
    {T_u : Finset (Fin m)} {S_v : Finset (Fin n)}
    (hTu_card : T_u.card ≤ r)
    (hTu_nb : ((G.neighborsSet T_u \ S_v).card : ℝ) ≤ β * Δ * T_u.card) :
    ∃ T_v : Finset (Fin m),
      T_u ⊆ T_v ∧ T_v.card ≤ r ∧
      ((G.neighborsSet T_v \ S_v).card : ℝ) ≤ β * Δ * T_v.card ∧
      (α - β) * Δ * T_v.card ≤ S_v.card ∧
      ∀ T' : Finset (Fin m), T_u ⊆ T' → T'.card ≤ r →
        ((G.neighborsSet T' \ S_v).card : ℝ) ≤ β * Δ * T'.card → T'.card ≤ T_v.card := by
  classical
  let C : Finset (Finset (Fin m)) := Finset.univ.filter fun T ↦
    T_u ⊆ T ∧ T.card ≤ r ∧ ((G.neighborsSet T \ S_v).card : ℝ) ≤ β * Δ * T.card
  have hCne : C.Nonempty :=
    ⟨T_u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_rfl, hTu_card, hTu_nb⟩⟩
  obtain ⟨T_v, hTv_mem, hTv_max⟩ := Finset.exists_max_image C Finset.card hCne
  obtain ⟨hsub, hcard, hnb⟩ := (Finset.mem_filter.mp hTv_mem).2
  have hexp := hG.card_neighborsSet_ge hcard
  have hcover : (G.neighborsSet T_v).card ≤ (G.neighborsSet T_v \ S_v).card + S_v.card := by
    calc (G.neighborsSet T_v).card
        ≤ (G.neighborsSet T_v \ S_v ∪ S_v).card :=
          Finset.card_le_card fun x hx ↦ by
            by_cases hxS : x ∈ S_v
            · exact Finset.mem_union_right _ hxS
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
      _ ≤ (G.neighborsSet T_v \ S_v).card + S_v.card := Finset.card_union_le _ _
  have hcoverR : ((G.neighborsSet T_v).card : ℝ) ≤
      (G.neighborsSet T_v \ S_v).card + S_v.card := by exact_mod_cast hcover
  have hsize : (α - β) * Δ * T_v.card ≤ S_v.card := by linarith
  refine ⟨T_v, hsub, hcard, hnb, hsize, fun T' h1 h2 h3 ↦
    hTv_max T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)⟩

/-- Expansion of `G - T_v - N_G(T_v) - S_v` for a maximal closure `T_v`. -/
private theorem isExpander_deleteClosure_of_max {m n r Δ : ℕ} {α β : ℝ}
    {G : BipartiteGraph (Fin m) (Fin n)} (hG : G.IsExpander r Δ α)
    (hβ0 : 0 < β) (hβα : β < α)
    {T_u T_v : Finset (Fin m)} {S_v : Finset (Fin n)}
    (hsub : T_u ⊆ T_v)
    (hnb : ((G.neighborsSet T_v \ S_v).card : ℝ) ≤ β * Δ * T_v.card)
    (hsize : (α - β) * Δ * T_v.card ≤ S_v.card)
    (hmax : ∀ T' : Finset (Fin m), T_u ⊆ T' → T'.card ≤ r →
      ((G.neighborsSet T' \ S_v).card : ℝ) ≤ β * Δ * T'.card → T'.card ≤ T_v.card)
    (hS : (S_v.card : ℝ) ≤ ((α - β) ^ 2 / (2 * α - β)) * r * Δ) :
    (G.deleteClosure T_v S_v).IsExpander r Δ β := by
  rw [BipartiteGraph.isExpander_iff]
  refine ⟨fun u ↦ ?_, fun U hU ↦ ?_⟩
  · rw [BipartiteGraph.deleteClosure_neighbors]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (hG.card_neighbors_le u.1)
  by_contra hlt
  push Not at hlt
  set T : Finset (Fin m) := U.map ⟨Subtype.val, Subtype.val_injective⟩
  have hTcard : T.card = U.card := Finset.card_map _
  have hTle : T.card ≤ r := hTcard ▸ hU
  have hdisj : Disjoint T_v T := by
    rw [Finset.disjoint_right]
    intro x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    exact u.2
  have hTne : T.Nonempty := by
    by_contra hemp
    have h0 : T.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    rw [← hTcard, h0, Nat.cast_zero, mul_zero] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) ((G.deleteClosure T_v S_v).neighborsSet U).card]
  have hdel_eq : (G.deleteClosure T_v S_v).neighborsSet U =
      G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v) :=
    BipartiteGraph.neighborsSet_deleteClosure G T_v S_v U
  rw [hdel_eq, ← hTcard] at hlt
  have hG_T : α * Δ * T.card ≤ (G.neighborsSet T).card := hG.card_neighborsSet_ge hTle
  have hcov_T : (G.neighborsSet T).card ≤
      (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)).card +
      (G.neighborsSet T_v \ S_v).card + S_v.card := by
    have hsub1 : G.neighborsSet T ⊆
        (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)) ∪ (G.neighborsSet T_v \ S_v) ∪ S_v := by
      intro x hx
      by_cases hxS : x ∈ S_v
      · exact Finset.mem_union_right _ hxS
      · by_cases hxTv : x ∈ G.neighborsSet T_v
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxTv, hxS⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hx, by simp [hxTv, hxS]⟩))
    exact (Finset.card_le_card hsub1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hcov_TR : ((G.neighborsSet T).card : ℝ) ≤
      (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)).card +
      (G.neighborsSet T_v \ S_v).card + S_v.card := by exact_mod_cast hcov_T
  have hαβ : 0 < α - β := sub_pos.mpr hβα
  have h2αβ : 0 < 2 * α - β := by linarith
  have hΔ_pos : (0 : ℝ) < Δ := by
    by_contra hΔ0
    have hΔeq : (Δ : ℝ) = 0 := le_antisymm (not_lt.mp hΔ0) (Nat.cast_nonneg Δ)
    rw [hΔeq, mul_zero, zero_mul] at hlt
    linarith [Nat.cast_nonneg (α := ℝ) (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)).card]
  have hT_bound : (α - β) * Δ * T.card < β * Δ * T_v.card + S_v.card := by linarith
  have hTv_mul : β * Δ * T_v.card ≤ (β / (α - β)) * S_v.card := by
    have h1 := mul_le_mul_of_nonneg_left hsize (div_nonneg hβ0.le hαβ.le)
    have h2 : β / (α - β) * ((α - β) * Δ * T_v.card) = β * Δ * T_v.card := by
      field_simp [hαβ.ne']
    linarith
  have hT_strict : (α - β) ^ 2 * Δ * T.card < α * S_v.card := by
    have h1 : (α - β) * Δ * T.card < (α / (α - β)) * S_v.card := by
      have h2 : β / (α - β) * S_v.card + S_v.card = α / (α - β) * S_v.card := by
        field_simp [hαβ.ne']; ring
      linarith
    have h3 := mul_lt_mul_of_pos_left h1 hαβ
    have h4 : (α - β) * (α / (α - β) * S_v.card) = α * S_v.card := by
      field_simp [hαβ.ne']
    nlinarith
  have hTv_strict : (α - β) ^ 2 * Δ * T_v.card ≤ (α - β) * S_v.card := by
    have h1 := mul_le_mul_of_nonneg_left hsize hαβ.le
    nlinarith
  have hunion_lt : (α - β) ^ 2 * Δ * ((T_v ∪ T).card : ℝ) < (2 * α - β) * S_v.card := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    linarith
  have hS_mul : (2 * α - β) * S_v.card ≤ (α - β) ^ 2 * Δ * r := by
    have h1 := mul_le_mul_of_nonneg_left hS h2αβ.le
    have h2 : (2 * α - β) * ((α - β) ^ 2 / (2 * α - β) * r * Δ) = (α - β) ^ 2 * Δ * r := by
      field_simp [h2αβ.ne']
    linarith
  have hunion_card_lt : ((T_v ∪ T).card : ℝ) < r := by
    have hpos : 0 < (α - β) ^ 2 * Δ := by positivity
    nlinarith
  have hunion_card_le : (T_v ∪ T).card ≤ r := by
    exact_mod_cast hunion_card_lt.le
  have hnb_union : ((G.neighborsSet (T_v ∪ T) \ S_v).card : ℝ) ≤ β * Δ * (T_v ∪ T).card := by
    have hsub_nb : G.neighborsSet (T_v ∪ T) \ S_v ⊆
        (G.neighborsSet T_v \ S_v) ∪ (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)) := by
      intro x hx
      rw [BipartiteGraph.neighborsSet_union, Finset.mem_sdiff, Finset.mem_union] at hx
      rcases hx with ⟨hxTv | hxT, hxS⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxTv, hxS⟩)
      · by_cases hxTv' : x ∈ G.neighborsSet T_v
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxTv', hxS⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxT, by simp [hxTv', hxS]⟩)
    have hc : ((G.neighborsSet (T_v ∪ T) \ S_v).card : ℝ) ≤
        (G.neighborsSet T_v \ S_v).card + (G.neighborsSet T \ (G.neighborsSet T_v ∪ S_v)).card := by
      exact_mod_cast (Finset.card_le_card hsub_nb).trans (Finset.card_union_le _ _)
    rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    linarith
  have hle_max := hmax (T_v ∪ T) (hsub.trans Finset.subset_union_left) hunion_card_le hnb_union
  rw [Finset.card_union_of_disjoint hdisj] at hle_max
  have hTpos : 0 < T.card := hTne.card_pos
  omega

/-- A finite rooted tree with labels in `α`. -/
inductive LabeledTree (α : Type*) where
  /-- A node with a label and a finite list of child subtrees. -/
  | node (label : α) (children : List (LabeledTree α))

namespace LabeledTree

/-- Root label of a `LabeledTree`. -/
def rootLabel {α : Type*} : LabeledTree α → α
  | node a _ => a

/-- A tree of subsets of `Fin n` is monotone and bounded by `d` if every label has size at most `d`
and every parent label is a subset of each child label. -/
def IsMonotoneBound {n : ℕ} (d : ℕ) : LabeledTree (Finset (Fin n)) → Prop
  | node S cs =>
      S.card ≤ d ∧ ∀ c ∈ cs, S ⊆ c.rootLabel ∧ c.IsMonotoneBound d

/-- Structural validity of a closure tree `tT` aligned 1-to-1 with a label tree `tS`: at every
node `(S_u, T_u)`, `G - T_u - N_G(T_u) - S_u` is an `(r, Δ, β Δ)`-expander,
`(α - β) * Δ * |T_u| ≤ d`, and along every parent-child edge `T_u ⊆ T_v` (with `T_v = T_u`
whenever `S_v = S_u`). -/
def IsClosureFor {m n : ℕ} (G : BipartiteGraph (Fin m) (Fin n)) (r Δ d : ℕ) (α β : ℝ) :
    LabeledTree (Finset (Fin n)) → LabeledTree (Finset (Fin m)) → Prop
  | node S csS, node T csT =>
      (G.deleteClosure T S).IsExpander r Δ β ∧
      (α - β) * Δ * T.card ≤ d ∧
      csS.length = csT.length ∧
      ∀ (i : ℕ) (hiS : i < csS.length) (hiT : i < csT.length),
        let cS := csS[i]'hiS
        let cT := csT[i]'hiT
        T ⊆ cT.rootLabel ∧ (cS.rootLabel = S → cT.rootLabel = T) ∧
        IsClosureFor G r Δ d α β cS cT
termination_by tS _ => sizeOf tS
decreasing_by
  have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hiS)
  simp only [node.sizeOf_spec]
  omega

private theorem exists_closure_from {m n r Δ d : ℕ} {α β : ℝ}
    {G : BipartiteGraph (Fin m) (Fin n)} (hG : G.IsExpander r Δ α)
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1)
    (hd : (d : ℝ) ≤ (α - β) ^ 2 * r * Δ / 4)
    (tS : LabeledTree (Finset (Fin n))) : tS.IsMonotoneBound d →
      ∀ (T_prev : Finset (Fin m)),
        T_prev.card ≤ r →
        ((G.neighborsSet T_prev \ tS.rootLabel).card : ℝ) ≤ β * Δ * T_prev.card →
        ∃ tT : LabeledTree (Finset (Fin m)),
          T_prev ⊆ tT.rootLabel ∧
          (((G.deleteClosure T_prev tS.rootLabel).IsExpander r Δ β ∧
            (α - β) * Δ * T_prev.card ≤ d) → tT.rootLabel = T_prev) ∧
          IsClosureFor G r Δ d α β tS tT := by
  classical
  match tS with
  | node S csS =>
    intro hmono T_prev hTcard hTnb
    rw [IsMonotoneBound] at hmono
    obtain ⟨hSd, hcs_mono⟩ := hmono
    have hαβ : 0 < α - β := sub_pos.mpr hβα
    have h2αβ : 0 < 2 * α - β := by linarith
    have hd_sharp : (S.card : ℝ) ≤ ((α - β) ^ 2 / (2 * α - β)) * r * Δ := by
      have hS_le_d : (S.card : ℝ) ≤ d := by exact_mod_cast hSd
      have hcoef : (α - β) ^ 2 / 4 ≤ (α - β) ^ 2 / (2 * α - β) := by
        apply div_le_div_of_nonneg_left (sq_nonneg _) h2αβ
        linarith
      calc (S.card : ℝ) ≤ d := hS_le_d
        _ ≤ (α - β) ^ 2 * r * Δ / 4 := hd
        _ = ((α - β) ^ 2 / 4) * r * Δ := by ring
        _ ≤ ((α - β) ^ 2 / (2 * α - β)) * r * Δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg r)) (Nat.cast_nonneg Δ)
    by_cases hkeep : (G.deleteClosure T_prev S).IsExpander r Δ β ∧ (α - β) * Δ * T_prev.card ≤ d
    · have hrec : ∀ c ∈ csS, ∃ tT : LabeledTree (Finset (Fin m)),
          T_prev ⊆ tT.rootLabel ∧
          (((G.deleteClosure T_prev c.rootLabel).IsExpander r Δ β ∧
            (α - β) * Δ * T_prev.card ≤ d) → tT.rootLabel = T_prev) ∧
          IsClosureFor G r Δ d α β c tT := by
        intro c hc
        have hnb_c : ((G.neighborsSet T_prev \ c.rootLabel).card : ℝ) ≤ β * Δ * T_prev.card := by
          have hsub : G.neighborsSet T_prev \ c.rootLabel ⊆ G.neighborsSet T_prev \ S :=
            Finset.sdiff_subset_sdiff subset_rfl (hcs_mono c hc).1
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hTnb
        exact exists_closure_from hG hβ0 hβα hα1 hd c (hcs_mono c hc).2 T_prev hTcard hnb_c
      choose fT hfT using hrec
      let csT : List (LabeledTree (Finset (Fin m))) := csS.attach.map fun ⟨c, hc⟩ ↦ fT c hc
      refine ⟨node T_prev csT, subset_rfl, fun _ ↦ rfl, ?_⟩
      rw [IsClosureFor]
      refine ⟨hkeep.1, hkeep.2, by simp [csT], fun i hiS hiT ↦ ?_⟩
      have hci : csT[i]'hiT = fT (csS[i]'hiS) (List.getElem_mem hiS) := by simp [csT]
      rw [hci]
      obtain ⟨hsub_i, hkeep_i, hcl_i⟩ := hfT (csS[i]'hiS) (List.getElem_mem hiS)
      exact ⟨hsub_i, fun heq ↦ hkeep_i (heq ▸ hkeep), hcl_i⟩
    · obtain ⟨T_v, hsub_v, hcard_v, hnb_v, hsize_v, hmax_v⟩ :=
        exists_next_closure hG hTcard hTnb
      have hexp_v : (G.deleteClosure T_v S).IsExpander r Δ β :=
        isExpander_deleteClosure_of_max hG hβ0 hβα hsub_v hnb_v hsize_v hmax_v hd_sharp
      have hsize_d : (α - β) * Δ * T_v.card ≤ d := hsize_v.trans (by exact_mod_cast hSd)
      have hrec : ∀ c ∈ csS, ∃ tT : LabeledTree (Finset (Fin m)),
          T_v ⊆ tT.rootLabel ∧
          (((G.deleteClosure T_v c.rootLabel).IsExpander r Δ β ∧
            (α - β) * Δ * T_v.card ≤ d) → tT.rootLabel = T_v) ∧
          IsClosureFor G r Δ d α β c tT := by
        intro c hc
        have hnb_c : ((G.neighborsSet T_v \ c.rootLabel).card : ℝ) ≤ β * Δ * T_v.card := by
          have hsub : G.neighborsSet T_v \ c.rootLabel ⊆ G.neighborsSet T_v \ S :=
            Finset.sdiff_subset_sdiff subset_rfl (hcs_mono c hc).1
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hnb_v
        exact exists_closure_from hG hβ0 hβα hα1 hd c (hcs_mono c hc).2 T_v hcard_v hnb_c
      choose fT hfT using hrec
      let csT : List (LabeledTree (Finset (Fin m))) := csS.attach.map fun ⟨c, hc⟩ ↦ fT c hc
      refine ⟨node T_v csT, hsub_v, fun h ↦ (hkeep h).elim, ?_⟩
      rw [IsClosureFor]
      refine ⟨hexp_v, hsize_d, by simp [csT], fun i hiS hiT ↦ ?_⟩
      have hci : csT[i]'hiT = fT (csS[i]'hiS) (List.getElem_mem hiS) := by simp [csT]
      rw [hci]
      obtain ⟨hsub_i, hkeep_i, hcl_i⟩ := hfT (csS[i]'hiS) (List.getElem_mem hiS)
      exact ⟨hsub_i, fun heq ↦ hkeep_i (heq ▸ ⟨hexp_v, hsize_d⟩), hcl_i⟩
termination_by sizeOf tS
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    simp only [node.sizeOf_spec]
    omega

end LabeledTree

/-- Monotone expander closure over a rooted tree of right-vertex subsets:
given an `(r, Δ, α Δ)`-expander `G` with `0 < β < α ≤ 1` and a monotone rooted tree `tS` of
subsets of `Fin n` with root `∅` and all labels of size at most `d ≤ (α - β)^2 * r * Δ / 4`,
there exists an aligned closure tree `tT` with root `∅` such that at every node
`G - T_u - N_G(T_u) - S_u` is an `(r, Δ, β Δ)`-expander, `(α - β) * Δ * |T_u| ≤ d`, and
`T_u ⊆ T_v` along every parent-child edge (with `T_v = T_u` whenever `S_v = S_u`). -/
theorem exists_tree_expander_closure {m n r Δ d : ℕ} {α β : ℝ}
    {G : BipartiteGraph (Fin m) (Fin n)} (hG : G.IsExpander r Δ α)
    (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1)
    (hd : (d : ℝ) ≤ (α - β) ^ 2 * r * Δ / 4)
    (tS : LabeledTree (Finset (Fin n))) (hroot : tS.rootLabel = ∅)
    (hmono : tS.IsMonotoneBound d) :
    ∃ tT : LabeledTree (Finset (Fin m)),
      tT.rootLabel = ∅ ∧ LabeledTree.IsClosureFor G r Δ d α β tS tT := by
  have h0_card : (∅ : Finset (Fin m)).card ≤ r := Nat.zero_le r
  have h0_nb :
      ((G.neighborsSet ∅ \ tS.rootLabel).card : ℝ) ≤ β * Δ * (∅ : Finset (Fin m)).card := by
    simp
  obtain ⟨tT, _, hkeep, hcl⟩ :=
    LabeledTree.exists_closure_from hG hβ0 hβα hα1 hd tS hmono ∅ h0_card h0_nb
  refine ⟨tT, hkeep ⟨?_, by simp⟩, hcl⟩
  rw [hroot, BipartiteGraph.isExpander_iff]
  refine ⟨fun u ↦ ?_, fun U hU ↦ ?_⟩
  · rw [BipartiteGraph.deleteClosure_neighbors]
    exact (Finset.card_le_card Finset.sdiff_subset).trans (hG.card_neighbors_le u.1)
  rw [BipartiteGraph.neighborsSet_deleteClosure, BipartiteGraph.neighborsSet_empty,
    Finset.empty_union, Finset.sdiff_empty]
  have hcard : (U.map ⟨Subtype.val, Subtype.val_injective⟩).card = U.card := Finset.card_map _
  have h1 := (hG.mono_alpha hβα.le).card_neighborsSet_ge (hcard ▸ hU)
  rwa [hcard] at h1

end CslibFrontier.Foundations.Combinatorics.Expander
