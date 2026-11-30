module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree partitions and tree-partition-width

A *tree partition* of a simple graph `G` on `V` is a tree `T` on an index type `ι` together with a
finite *bag* `bag t ⊆ V` for every node `t`, such that

1. every vertex lies in some bag;
2. distinct bags are pairwise disjoint;
3. the endpoints of every edge of `G` lie either in the same bag or in adjacent bags of `T`.

The *width* of a tree partition with finitely many nodes is the maximum bag cardinality. The
*tree-partition-width* of `G` is the least width of a tree partition with finitely many nodes.

## Main definitions

* `SimpleGraph.TreePartition G ι`: a tree partition of `G` indexed by a tree on `ι`.
* `SimpleGraph.TreePartition.width`: the maximum bag cardinality.
* `SimpleGraph.TreePartition.toTreeDecomposition`: the tree decomposition of width at most
  `2 * P.width - 1` induced by pairing each bag with its parent bag.
* `SimpleGraph.etreePartitionWidth`, `SimpleGraph.treePartitionWidth`: extended and truncated
  tree-partition-width.

## Main results

* `SimpleGraph.etreePartitionWidth_le_of_hom`, `SimpleGraph.treePartitionWidth_le_of_hom`:
  tree-partition-width does not increase along injective homomorphisms, in particular under taking
  subgraphs (`SimpleGraph.treePartitionWidth_mono`).
* `SimpleGraph.Iso.treePartitionWidth_eq`: tree-partition-width is an isomorphism invariant.
* `SimpleGraph.treewidth_le_two_mul_treePartitionWidth_sub_one`: for every finite simple graph `G`,
  `G.treewidth ≤ 2 * G.treePartitionWidth - 1`.
* `SimpleGraph.treePartitionWidth_le_max_one_eight_mul_maxDegree_mul_treewidth_add_one`: for every
  finite simple graph `G` of maximum degree `Δ` and treewidth `tw`,
  `G.treePartitionWidth ≤ max 1 (8 * Δ * (tw + 1))`.
* `SimpleGraph.treePartitionWidth_le_sixteen_mul_maxDegree_mul_treewidth`: when `1 ≤ Δ` and
  `1 ≤ tw`, `G.treePartitionWidth ≤ 16 * Δ * tw`.
-/

public section

namespace SimpleGraph

universe uV uW uι uκ

variable {V : Type uV} {W : Type uW} {ι : Type uι} {κ : Type uκ}

/-- A tree partition of `G` indexed by a tree on `ι`: pairwise disjoint finite bags of vertices at
the nodes of a tree, covering every vertex, such that every edge of `G` lies within a single bag or
between adjacent bags. -/
structure TreePartition (G : SimpleGraph V) (ι : Type uι) where
  /-- The index tree. -/
  tree : SimpleGraph ι
  /-- The index graph is a tree. -/
  isTree : tree.IsTree
  /-- The bag of vertices at each node. -/
  bag : ι → Finset V
  /-- Every vertex lies in some bag. -/
  exists_mem_bag (v : V) : ∃ t, v ∈ bag t
  /-- Distinct nodes have pairwise disjoint bags. -/
  pairwise_disjoint : Pairwise fun s t => Disjoint (bag s) (bag t)
  /-- Every edge of `G` lies within one bag or between adjacent bags of `tree`. -/
  adj_or_eq ⦃u v : V⦄ : G.Adj u v → ∀ s t, u ∈ bag s → v ∈ bag t → s = t ∨ tree.Adj s t

namespace TreePartition

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The width of a tree partition with finitely many nodes: the largest bag size. -/
def width [Fintype ι] (P : G.TreePartition ι) : ℕ :=
  Finset.univ.sup fun t => (P.bag t).card

theorem width_le_iff [Fintype ι] (P : G.TreePartition ι) {k : ℕ} :
    P.width ≤ k ↔ ∀ t, (P.bag t).card ≤ k := by
  rw [width, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies]

theorem card_bag_le [Fintype ι] (P : G.TreePartition ι) (t : ι) :
    (P.bag t).card ≤ P.width :=
  P.width_le_iff.1 le_rfl t

/-- Finitely many finite bags cover the vertices, so a graph with a tree partition on a finite
index type has a finite vertex type. -/
theorem finite [Finite ι] (P : G.TreePartition ι) : Finite V := by
  refine Set.finite_univ_iff.1 ((Set.finite_iUnion fun t => (P.bag t).finite_toSet).subset
    fun v _ => ?_)
  obtain ⟨t, ht⟩ := P.exists_mem_bag v
  exact Set.mem_iUnion.2 ⟨t, ht⟩

/-- Transport a tree partition along an equivalence of index types. -/
def reindex (P : G.TreePartition ι) (e : ι ≃ κ) : G.TreePartition κ where
  tree := P.tree.comap e.symm
  isTree := (Iso.comap e.symm P.tree).symm.isTree_iff.1 P.isTree
  bag := P.bag ∘ e.symm
  exists_mem_bag v := let ⟨t, ht⟩ := P.exists_mem_bag v; ⟨e t, by simpa using ht⟩
  pairwise_disjoint a b hab := P.pairwise_disjoint fun h => hab (e.symm.injective h)
  adj_or_eq u v huv a b hu hv := by
    rcases P.adj_or_eq huv (e.symm a) (e.symm b) hu hv with h | h
    · exact Or.inl (e.symm.injective h)
    · exact Or.inr h

@[simp] theorem reindex_bag (P : G.TreePartition ι) (e : ι ≃ κ) (a : κ) :
    (P.reindex e).bag a = P.bag (e.symm a) := by
  unfold reindex
  rfl

@[simp] theorem width_reindex [Fintype ι] [Fintype κ] (P : G.TreePartition ι) (e : ι ≃ κ) :
    (P.reindex e).width = P.width := by
  refine le_antisymm ((P.reindex e).width_le_iff.2 fun a => P.card_bag_le _) ?_
  refine P.width_le_iff.2 fun t => ?_
  have := (P.reindex e).card_bag_le (e t)
  rwa [reindex_bag, Equiv.symm_apply_apply] at this

/-- Pull a tree partition of `G` back along an injective homomorphism `H →g G`. -/
noncomputable def comap (P : G.TreePartition ι) (f : H →g G) (hf : Function.Injective f) :
    H.TreePartition ι where
  tree := P.tree
  isTree := P.isTree
  bag t := (P.bag t).preimage f hf.injOn
  exists_mem_bag v := let ⟨t, ht⟩ := P.exists_mem_bag (f v); ⟨t, by simpa using ht⟩
  pairwise_disjoint s t hst := by
    dsimp only
    rw [Finset.disjoint_left]
    intro v hvs hvt
    exact Finset.disjoint_left.mp (P.pairwise_disjoint hst)
      (Finset.mem_preimage.mp hvs) (Finset.mem_preimage.mp hvt)
  adj_or_eq u v huv s t hu hv :=
    P.adj_or_eq (f.map_rel huv) s t (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)

@[simp] theorem mem_comap_bag (P : G.TreePartition ι) (f : H →g G)
    (hf : Function.Injective f) {t : ι} {v : W} : v ∈ (P.comap f hf).bag t ↔ f v ∈ P.bag t := by
  simp only [comap, Finset.mem_preimage]

theorem width_comap_le [Fintype ι] (P : G.TreePartition ι) (f : H →g G)
    (hf : Function.Injective f) : (P.comap f hf).width ≤ P.width :=
  (P.comap f hf).width_le_iff.2 fun t =>
    (Finset.card_le_card_of_injOn f (fun _ hx => (P.mem_comap_bag f hf).1 hx)
      hf.injOn).trans (P.card_bag_le t)

/-- The trivial tree partition of a finite graph with a single bag containing all vertices. -/
def singleBag [Fintype V] (G : SimpleGraph V) : G.TreePartition (Fin 1) where
  tree := ⊥
  isTree := IsTree.of_subsingleton
  bag _ := Finset.univ
  exists_mem_bag _ := ⟨0, Finset.mem_univ _⟩
  pairwise_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  adj_or_eq _ _ _ i j _ _ := Or.inl (Subsingleton.elim i j)

theorem width_singleBag [Fintype V] (G : SimpleGraph V) :
    (singleBag G).width = Fintype.card V := by
  simp [width, singleBag]

end TreePartition

/-! ### Tree-partition-width -/

open TreePartition

variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- The extended tree-partition-width of `G`: the least width of a tree partition of `G` with
finitely many nodes, or `⊤` if there is none. -/
noncomputable def etreePartitionWidth (G : SimpleGraph V) : ℕ∞ :=
  ⨅ P : (Σ n : ℕ, G.TreePartition (Fin n)), (P.2.width : ℕ∞)

theorem etreePartitionWidth_le_width [Fintype ι] (P : G.TreePartition ι) :
    G.etreePartitionWidth ≤ P.width := by
  refine (iInf_le _ ⟨_, P.reindex (Fintype.equivFin ι)⟩).trans ?_
  rw [width_reindex]

theorem exists_width_eq_etreePartitionWidth (h : G.etreePartitionWidth ≠ ⊤) :
    ∃ n, ∃ P : G.TreePartition (Fin n), (P.width : ℕ∞) = G.etreePartitionWidth := by
  have : Nonempty (Σ n : ℕ, G.TreePartition (Fin n)) :=
    not_isEmpty_iff.1 fun _ => h (iInf_of_empty _)
  obtain ⟨⟨n, P⟩, hP⟩ := ciInf_mem (fun P : (Σ n : ℕ, G.TreePartition (Fin n)) =>
    (P.2.width : ℕ∞))
  exact ⟨n, P, hP⟩

theorem le_etreePartitionWidth_iff {k : ℕ∞} :
    k ≤ G.etreePartitionWidth ↔ ∀ n (P : G.TreePartition (Fin n)), k ≤ P.width :=
  ⟨fun h _ P => h.trans (etreePartitionWidth_le_width P), fun h => le_iInf fun P => h _ P.2⟩

theorem etreePartitionWidth_le_card [Fintype V] : G.etreePartitionWidth ≤ Fintype.card V :=
  (etreePartitionWidth_le_width (singleBag G)).trans_eq (by rw [width_singleBag])

theorem etreePartitionWidth_ne_top [Finite V] : G.etreePartitionWidth ≠ ⊤ := by
  have := Fintype.ofFinite V
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) etreePartitionWidth_le_card

/-- `etreePartitionWidth G = ⊤` iff the vertex type is infinite. -/
theorem etreePartitionWidth_eq_top_iff : G.etreePartitionWidth = ⊤ ↔ Infinite V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hV
    have := not_infinite_iff_finite.1 hV
    exact etreePartitionWidth_ne_top h
  · exact iInf_eq_top.2 fun P => absurd P.2.finite (not_finite_iff_infinite.2 h)

/-- The tree-partition-width of `G`: the least width of a tree partition of `G` with finitely many
nodes (or `0` for infinite `V`). -/
noncomputable def treePartitionWidth (G : SimpleGraph V) : ℕ :=
  G.etreePartitionWidth.toNat

theorem coe_treePartitionWidth [Finite V] : (G.treePartitionWidth : ℕ∞) = G.etreePartitionWidth :=
  ENat.natCast_toNat etreePartitionWidth_ne_top

theorem treePartitionWidth_le_width [Finite V] [Fintype ι] (P : G.TreePartition ι) :
    G.treePartitionWidth ≤ P.width := by
  rw [← ENat.natCast_le_natCast, coe_treePartitionWidth]
  exact etreePartitionWidth_le_width P

theorem exists_width_eq_treePartitionWidth [Finite V] :
    ∃ n, ∃ P : G.TreePartition (Fin n), P.width = G.treePartitionWidth := by
  obtain ⟨n, P, hP⟩ := exists_width_eq_etreePartitionWidth (G := G) etreePartitionWidth_ne_top
  exact ⟨n, P, by rw [← ENat.natCast_inj, coe_treePartitionWidth, hP]⟩

theorem le_treePartitionWidth_iff [Finite V] {k : ℕ} :
    k ≤ G.treePartitionWidth ↔ ∀ n (P : G.TreePartition (Fin n)), k ≤ P.width := by
  refine ⟨fun h n P => h.trans (treePartitionWidth_le_width P), fun h => ?_⟩
  obtain ⟨n, P, hP⟩ := exists_width_eq_treePartitionWidth (G := G)
  exact hP ▸ h n P

theorem treePartitionWidth_le_iff [Finite V] {k : ℕ} :
    G.treePartitionWidth ≤ k ↔ ∃ n, ∃ P : G.TreePartition (Fin n), P.width ≤ k := by
  refine ⟨fun h => ?_, fun ⟨_, P, hP⟩ => (treePartitionWidth_le_width P).trans hP⟩
  obtain ⟨n, P, hP⟩ := exists_width_eq_treePartitionWidth (G := G)
  exact ⟨n, P, hP.trans_le h⟩

theorem treePartitionWidth_le_card [Fintype V] : G.treePartitionWidth ≤ Fintype.card V :=
  (treePartitionWidth_le_width (singleBag G)).trans_eq (width_singleBag G)

/-- Tree-partition-width does not increase along injective homomorphisms. -/
theorem etreePartitionWidth_le_of_hom (f : H →g G) (hf : Function.Injective f) :
    H.etreePartitionWidth ≤ G.etreePartitionWidth :=
  le_etreePartitionWidth_iff.2 fun _ P => (etreePartitionWidth_le_width (P.comap f hf)).trans
    (ENat.natCast_le_natCast.2 (P.width_comap_le f hf))

/-- Tree-partition-width does not increase along injective homomorphisms into a finite graph. -/
theorem treePartitionWidth_le_of_hom [Finite V] (f : H →g G) (hf : Function.Injective f) :
    H.treePartitionWidth ≤ G.treePartitionWidth :=
  ENat.toNat_le_toNat (etreePartitionWidth_le_of_hom f hf) etreePartitionWidth_ne_top

/-- Tree-partition-width is monotone under taking subgraphs. -/
theorem treePartitionWidth_mono [Finite V] {G' : SimpleGraph V} (h : G' ≤ G) :
    G'.treePartitionWidth ≤ G.treePartitionWidth :=
  treePartitionWidth_le_of_hom (Hom.ofLE h) Function.injective_id

theorem Iso.etreePartitionWidth_eq (e : G ≃g H) :
    G.etreePartitionWidth = H.etreePartitionWidth :=
  le_antisymm (etreePartitionWidth_le_of_hom e.toHom e.injective)
    (etreePartitionWidth_le_of_hom e.symm.toHom e.symm.injective)

theorem Iso.treePartitionWidth_eq (e : G ≃g H) :
    G.treePartitionWidth = H.treePartitionWidth := by
  rw [treePartitionWidth, treePartitionWidth, e.etreePartitionWidth_eq]

/-! ### Private rooted-tree, LCA-closure, greedy-cut, and tree-gluing helpers -/

section TreeHelpers

variable {I : Type*} {T : SimpleGraph I}

private theorem preconnected_induce_of_forall_isPath_subset (hT : T.IsTree) {F : Set I} :
    (T.induce F).Preconnected ↔
      ∀ ⦃u v : I⦄, u ∈ F → v ∈ F → ∀ ⦃p : T.Walk u v⦄, p.IsPath → ∀ w ∈ p.support, w ∈ F := by
  classical
  refine ⟨fun hconn u v hu hv p hp w hw => ?_, fun hpath ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  · obtain ⟨q⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
    let emb := Embedding.induce (G := T) F
    let q' : T.Walk u v := q.toPath.1.map emb.toHom
    have hq'_path : q'.IsPath := q.toPath.2.map emb.injective
    have hpq : p = q' := (hT.existsUnique_path u v).unique hp hq'_path
    rw [hpq, show q'.support = q.toPath.1.support.map emb.toHom from Walk.support_map _ _] at hw
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hw
    exact hx
  · obtain ⟨p, hp, _⟩ := hT.existsUnique_path u v
    exact ⟨p.induce F fun w hw => hpath hu hv hp w hw⟩

private noncomputable def tpPath (hT : T.IsTree) (u v : I) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

private theorem tpPath_isPath (hT : T.IsTree) (u v : I) : (tpPath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

private theorem tpPath_unique (hT : T.IsTree) {u v : I} {p : T.Walk u v} (hp : p.IsPath) :
    p = tpPath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

private noncomputable def tpDepth (hT : T.IsTree) (r x : I) : ℕ :=
  (tpPath hT r x).length

private def TpAnc (hT : T.IsTree) (r a x : I) : Prop :=
  a ∈ (tpPath hT r x).support

private theorem tpAnc_refl (hT : T.IsTree) (r x : I) : TpAnc hT r x x :=
  (tpPath hT r x).end_mem_support

open scoped Classical in
private theorem takeUntil_tpPath (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    (tpPath hT r x).takeUntil a ha = tpPath hT r a :=
  tpPath_unique hT ((tpPath_isPath hT r x).takeUntil ha)

open scoped Classical in
private theorem dropUntil_tpPath (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    (tpPath hT r x).dropUntil a ha = tpPath hT a x :=
  tpPath_unique hT ((tpPath_isPath hT r x).dropUntil ha)

private theorem tpAnc_trans (hT : T.IsTree) {r a b c : I}
    (hab : TpAnc hT r a b) (hbc : TpAnc hT r b c) : TpAnc hT r a c := by
  classical
  have htake := takeUntil_tpPath hT hbc
  have hmem : a ∈ ((tpPath hT r c).takeUntil b hbc).support := htake.symm ▸ hab
  exact ((tpPath hT r c).isSubwalk_takeUntil hbc).support_subset hmem

private theorem tpDepth_add_eq (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    tpDepth hT r a + (tpPath hT a x).length = tpDepth hT r x := by
  classical
  have hspec := (tpPath hT r x).take_spec ha
  have hlen := congrArg Walk.length hspec
  rw [Walk.length_append, takeUntil_tpPath hT ha, dropUntil_tpPath hT ha] at hlen
  exact hlen

private theorem tpDepth_le (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    tpDepth hT r a ≤ tpDepth hT r x := by
  have := tpDepth_add_eq hT ha; omega

private theorem eq_of_tpAnc_of_depth_eq (hT : T.IsTree) {r a x : I}
    (ha : TpAnc hT r a x) (hdep : tpDepth hT r a = tpDepth hT r x) : a = x := by
  have hadd := tpDepth_add_eq hT ha
  exact Walk.eq_of_length_eq_zero (by omega : (tpPath hT a x).length = 0)

private theorem tpAnc_antisymm (hT : T.IsTree) {r a b : I}
    (hab : TpAnc hT r a b) (hba : TpAnc hT r b a) : a = b :=
  eq_of_tpAnc_of_depth_eq hT hab (le_antisymm (tpDepth_le hT hab) (tpDepth_le hT hba))

private theorem getVert_tpPath_depth (hT : T.IsTree) {r a x : I} (ha : TpAnc hT r a x) :
    (tpPath hT r x).getVert (tpDepth hT r a) = a := by
  classical
  have hspec := (tpPath hT r x).take_spec ha
  have h1 := takeUntil_tpPath hT ha
  rw [← hspec, Walk.getVert_append]
  have hlen : ((tpPath hT r x).takeUntil a ha).length = tpDepth hT r a := by rw [h1]; rfl
  rw [hlen, ite_eq_right (lt_irrefl _), Nat.sub_self, Walk.getVert_zero]

private theorem tpAnc_total (hT : T.IsTree) {r a b x : I}
    (ha : TpAnc hT r a x) (hb : TpAnc hT r b x) : TpAnc hT r a b ∨ TpAnc hT r b a := by
  classical
  rcases lt_trichotomy (tpDepth hT r a) (tpDepth hT r b) with hlt | heq | hgt
  · left
    have htake := takeUntil_tpPath hT hb
    have hspec := (tpPath hT r x).take_spec hb
    have hga := getVert_tpPath_depth hT ha
    rw [← hspec, Walk.getVert_append] at hga
    have hlt' : tpDepth hT r a < ((tpPath hT r x).takeUntil b hb).length := by
      rw [htake]; exact hlt
    rw [ite_eq_left hlt', htake] at hga
    rw [← hga]; exact Walk.getVert_mem_support _ _
  · left
    have h1 := getVert_tpPath_depth hT ha
    have h2 := getVert_tpPath_depth hT hb
    rw [heq] at h1
    rw [h1.symm.trans h2]; exact tpAnc_refl hT r b
  · right
    have htake := takeUntil_tpPath hT ha
    have hspec := (tpPath hT r x).take_spec ha
    have hgb := getVert_tpPath_depth hT hb
    rw [← hspec, Walk.getVert_append] at hgb
    have hlt' : tpDepth hT r b < ((tpPath hT r x).takeUntil a ha).length := by
      rw [htake]; exact hgt
    rw [ite_eq_left hlt', htake] at hgb
    rw [← hgb]; exact Walk.getVert_mem_support _ _

private noncomputable def tpParent (hT : T.IsTree) (r x : I) : I :=
  (tpPath hT r x).getVert ((tpPath hT r x).length - 1)

private theorem tpParent_root (hT : T.IsTree) (r : I) : tpParent hT r r = r := by
  have hnil : tpPath hT r r = .nil := (tpPath_unique hT Walk.IsPath.nil).symm
  simp [tpParent, hnil]

private theorem tpParent_adj (hT : T.IsTree) {r x : I} (hx : x ≠ r) :
    T.Adj (tpParent hT r x) x := by
  have hlen : 1 ≤ (tpPath hT r x).length := by
    by_contra h0
    exact hx (Walk.eq_of_length_eq_zero (by omega : (tpPath hT r x).length = 0)).symm
  have hadj := Walk.adj_getVert_succ (tpPath hT r x) (i := (tpPath hT r x).length - 1) (by omega)
  have heq : (tpPath hT r x).length - 1 + 1 = (tpPath hT r x).length := by omega
  rw [heq, Walk.getVert_length] at hadj
  exact hadj

private theorem tpParent_anc (hT : T.IsTree) (r x : I) : TpAnc hT r (tpParent hT r x) x :=
  Walk.getVert_mem_support _ _

private theorem tpDepth_parent (hT : T.IsTree) {r x : I} (hx : x ≠ r) :
    tpDepth hT r (tpParent hT r x) + 1 = tpDepth hT r x := by
  have hadj := tpParent_adj hT hx
  have hadd := tpDepth_add_eq hT (tpParent_anc hT r x)
  have hp1 : (Walk.cons hadj .nil : T.Walk (tpParent hT r x) x).IsPath :=
    Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
  rw [← tpPath_unique hT hp1] at hadd
  exact hadd

private theorem adj_iff_tpParent (hT : T.IsTree) {r u v : I} (hadj : T.Adj u v) :
    (u = tpParent hT r v ∧ v ≠ r) ∨ (v = tpParent hT r u ∧ u ≠ r) := by
  classical
  by_cases hv : v ∈ (tpPath hT r u).support
  · right
    have hu_ne : u ≠ r := by
      rintro rfl
      have hnil : tpPath hT u u = .nil := (tpPath_unique hT Walk.IsPath.nil).symm
      rw [hnil] at hv
      simp only [Walk.support_nil, List.mem_singleton] at hv
      exact hadj.ne' hv
    have hdrop := dropUntil_tpPath hT hv
    have hp1 : (Walk.cons hadj.symm .nil : T.Walk v u).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne'])
    have hdrop_eq : (tpPath hT r u).dropUntil v hv = Walk.cons hadj.symm Walk.nil := by
      rw [hdrop]; exact (tpPath_unique hT hp1).symm
    have hlen : ((tpPath hT r u).takeUntil v hv).length + 1 = (tpPath hT r u).length := by
      have := congrArg Walk.length ((tpPath hT r u).take_spec hv)
      rw [Walk.length_append, hdrop_eq] at this; exact this
    have hget : (tpPath hT r u).getVert ((tpPath hT r u).length - 1) = v := by
      have heq : (tpPath hT r u).length - 1 = ((tpPath hT r u).takeUntil v hv).length := by omega
      rw [heq, takeUntil_tpPath hT hv]
      exact getVert_tpPath_depth hT hv
    exact ⟨hget.symm, hu_ne⟩
  · left
    have hcat : ((tpPath hT r u).concat hadj).IsPath := (tpPath_isPath hT r u).concat hv hadj
    have hpath : tpPath hT r v = (tpPath hT r u).concat hadj := (tpPath_unique hT hcat).symm
    have hv_ne : v ≠ r := by
      rintro rfl
      have hnil : tpPath hT v v = .nil := (tpPath_unique hT Walk.IsPath.nil).symm
      rw [hnil] at hpath
      have := congrArg Walk.length hpath; simp at this
    refine ⟨?_, hv_ne⟩
    unfold tpParent
    rw [hpath, Walk.length_concat]
    simp only [Nat.add_sub_cancel, Walk.concat_eq_append, Walk.getVert_append, lt_irrefl,
      ↓reduceIte, Nat.sub_self, Walk.getVert_zero]

private theorem tpAnc_parent_of_ne (hT : T.IsTree) {r a x : I}
    (ha : TpAnc hT r a x) (hne : a ≠ x) : TpAnc hT r a (tpParent hT r x) := by
  have hx_ne : x ≠ r := by
    rintro rfl
    have hnil : tpPath hT x x = .nil := (tpPath_unique hT Walk.IsPath.nil).symm
    rw [TpAnc, hnil] at ha
    simp only [Walk.support_nil, List.mem_singleton] at ha
    exact hne ha
  have hlt : tpDepth hT r a < tpDepth hT r x :=
    lt_of_le_of_ne (tpDepth_le hT ha) (fun heq => hne (eq_of_tpAnc_of_depth_eq hT ha heq))
  have hdp := tpDepth_parent hT hx_ne
  rcases tpAnc_total hT ha (tpParent_anc hT r x) with h1 | h2
  · exact h1
  · have hle := tpDepth_le hT h2
    rw [eq_of_tpAnc_of_depth_eq hT h2 (by omega)]; exact tpAnc_refl hT r _

private noncomputable def tpLca (hT : T.IsTree) (r a b : I) : I := by
  classical
  let p := tpPath hT r a
  let q := tpPath hT r b
  let S : Finset ℕ := (Finset.range (p.length + 1)).filter fun i => p.getVert i ∈ q.support
  have h0S : 0 ∈ S := by simp [S, p, q, Walk.start_mem_support]
  exact p.getVert (S.max' ⟨0, h0S⟩)

private theorem tpLca_spec (hT : T.IsTree) (r a b : I) :
    TpAnc hT r (tpLca hT r a b) a ∧ TpAnc hT r (tpLca hT r a b) b ∧
    tpLca hT r a b ∈ (tpPath hT a b).support ∧
    ∀ z : I, TpAnc hT r z a → TpAnc hT r z b → TpAnc hT r z (tpLca hT r a b) := by
  classical
  let p := tpPath hT r a
  let q := tpPath hT r b
  let S : Finset ℕ := (Finset.range (p.length + 1)).filter fun i => p.getVert i ∈ q.support
  have h0S : 0 ∈ S := by simp [S, p, q, Walk.start_mem_support]
  let k : ℕ := S.max' ⟨0, h0S⟩
  obtain ⟨hk_lt, hmem_q⟩ := Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)
  have hk_le : k ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_lt)
  let m : I := p.getVert k
  have hm_eq : tpLca hT r a b = m := by simp only [tpLca, p, q, S, k, m]
  rw [hm_eq]
  have hm_a : TpAnc hT r m a := Walk.getVert_mem_support p k
  have hm_b : TpAnc hT r m b := hmem_q
  have hdep_m : tpDepth hT r m = k := by
    have hnd := (tpPath_isPath hT r a).support_nodup
    have hlen_supp : p.support.length = p.length + 1 := Walk.length_support p
    have hm_le_p : tpDepth hT r m ≤ p.length := tpDepth_le hT hm_a
    have h1 : p.support[tpDepth hT r m]'(by omega) = m := by
      rw [← Walk.getVert_eq_support_getElem p hm_le_p]; exact getVert_tpPath_depth hT hm_a
    have h2 : p.support[k]'(by omega) = m := by rw [← Walk.getVert_eq_support_getElem p hk_le]
    exact (List.Nodup.getElem_inj_iff hnd).mp (h1.trans h2.symm)
  have hm_path : m ∈ (tpPath hT a b).support := by
    let p_ma : T.Walk m a := p.drop k
    let q_mb : T.Walk m b := q.dropUntil m hmem_q
    have h_ab : (p_ma.reverse.append q_mb).IsPath := by
      rw [Walk.isPath_append]
      refine ⟨((tpPath_isPath hT r a).drop k).reverse,
        ((tpPath_isPath hT r b).dropUntil hmem_q).tail, fun x hx_p hx_q => ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hx_p
      have hx_q_supp : x ∈ q.support :=
        (q.isSubwalk_dropUntil hmem_q).support_subset (List.mem_of_mem_tail hx_q)
      have hxm_ne : x ≠ m := by
        rintro rfl
        have hnd_q := ((tpPath_isPath hT r b).dropUntil hmem_q).support_nodup
        have hcons : ∀ {s t : I} (w : T.Walk s t), w.support = s :: w.support.tail := by
          intro s t w; cases w <;> rfl
        rw [hcons q_mb] at hnd_q
        exact (List.nodup_cons.mp hnd_q).1 hx_q
      obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_p
      have hj_pos : 0 < j := by
        by_contra hj0; exact hxm_ne (by simp [p_ma, show j = 0 by omega])
      have hlen_drop : p_ma.length = p.length - k := Walk.drop_length p k
      have := S.le_max' (k + j) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), Walk.drop_getVert p k j ▸ hx_q_supp⟩)
      omega
    rw [← tpPath_unique hT h_ab]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr q_mb.start_mem_support)
  refine ⟨hm_a, hm_b, hm_path, fun z hza hzb => ?_⟩
  have hdz_le : tpDepth hT r z ≤ p.length := tpDepth_le hT hza
  have hdz_le_k : tpDepth hT r z ≤ k := S.le_max' (tpDepth hT r z) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [getVert_tpPath_depth hT hza]; exact hzb⟩)
  rcases tpAnc_total hT hza hm_a with h1 | h2
  · exact h1
  · have hle := tpDepth_le hT h2
    rw [eq_of_tpAnc_of_depth_eq hT h2 (by omega)]; exact tpAnc_refl hT r _

private theorem tpLca_anc_left (hT : T.IsTree) (r a b : I) : TpAnc hT r (tpLca hT r a b) a :=
  (tpLca_spec hT r a b).1

private theorem tpLca_anc_right (hT : T.IsTree) (r a b : I) : TpAnc hT r (tpLca hT r a b) b :=
  (tpLca_spec hT r a b).2.1

private theorem tpLca_mem_path (hT : T.IsTree) (r a b : I) :
    tpLca hT r a b ∈ (tpPath hT a b).support :=
  (tpLca_spec hT r a b).2.2.1

private theorem tpAnc_lca_iff (hT : T.IsTree) (r a b z : I) :
    TpAnc hT r z (tpLca hT r a b) ↔ TpAnc hT r z a ∧ TpAnc hT r z b :=
  ⟨fun h => ⟨tpAnc_trans hT h (tpLca_anc_left hT r a b),
      tpAnc_trans hT h (tpLca_anc_right hT r a b)⟩,
   fun ⟨ha, hb⟩ => (tpLca_spec hT r a b).2.2.2 z ha hb⟩

private theorem tpLca_comm (hT : T.IsTree) (r a b : I) : tpLca hT r a b = tpLca hT r b a :=
  tpAnc_antisymm hT
    ((tpAnc_lca_iff hT r b a _).mpr ⟨tpLca_anc_right hT r a b, tpLca_anc_left hT r a b⟩)
    ((tpAnc_lca_iff hT r a b _).mpr ⟨tpLca_anc_right hT r b a, tpLca_anc_left hT r b a⟩)

private theorem tpLca_self (hT : T.IsTree) (r a : I) : tpLca hT r a a = a :=
  tpAnc_antisymm hT (tpLca_anc_left hT r a a)
    ((tpAnc_lca_iff hT r a a a).mpr ⟨tpAnc_refl hT r a, tpAnc_refl hT r a⟩)

private theorem tpLca_eq_left (hT : T.IsTree) {r a b : I} (hab : TpAnc hT r a b) :
    tpLca hT r a b = a :=
  tpAnc_antisymm hT (tpLca_anc_left hT r a b)
    ((tpAnc_lca_iff hT r a b a).mpr ⟨tpAnc_refl hT r a, hab⟩)

private theorem mem_tpPath_of_anc_not_anc (hT : T.IsTree) {r t w w' : I}
    (htw' : TpAnc hT r t w') (hntw : ¬ TpAnc hT r t w) : t ∈ (tpPath hT w w').support := by
  classical
  let m := tpLca hT r w w'
  have hm_mem : m ∈ (tpPath hT w w').support := tpLca_mem_path hT r w w'
  have hm_w : TpAnc hT r m w := tpLca_anc_left hT r w w'
  have hm_w' : TpAnc hT r m w' := tpLca_anc_right hT r w w'
  have hmt : TpAnc hT r m t := by
    rcases tpAnc_total hT hm_w' htw' with h1 | h2
    · exact h1
    · exact False.elim (hntw (tpAnc_trans hT h2 hm_w))
  have ht_drop : t ∈ ((tpPath hT r w').dropUntil m hm_w').support := by
    have hspec_m := (tpPath hT r w').take_spec hm_w'
    by_cases htm : t = m
    · rw [htm]; exact Walk.start_mem_support _
    · have hlt : tpDepth hT r m < tpDepth hT r t :=
        lt_of_le_of_ne (tpDepth_le hT hmt)
          (fun heq => htm (eq_of_tpAnc_of_depth_eq hT hmt heq).symm)
      have hget := getVert_tpPath_depth hT htw'
      rw [← hspec_m, Walk.getVert_append] at hget
      have htl : ((tpPath hT r w').takeUntil m hm_w').length = tpDepth hT r m := by
        rw [takeUntil_tpPath hT hm_w']; rfl
      rw [ite_eq_right (by omega)] at hget
      rw [← hget]; exact Walk.getVert_mem_support _ _
  have hspec := (tpPath hT w w').take_spec hm_mem
  rw [← hspec, Walk.mem_support_append_iff, dropUntil_tpPath hT hm_mem]
  right
  rw [dropUntil_tpPath hT hm_w'] at ht_drop
  exact ht_drop

private theorem exists_tpLcaClosure (hT : T.IsTree) (r : I) (Q₀ : Finset I) :
    ∃ Q : Finset I, Q₀ ⊆ Q ∧ Q.card ≤ 2 * Q₀.card ∧
      ∀ a ∈ Q, ∀ b ∈ Q, tpLca hT r a b ∈ Q := by
  classical
  induction Q₀ using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | @insert x S hxS ih =>
    obtain ⟨Q, hSQ, hQcard, hQclosed⟩ := ih
    by_cases hQe : Q = ∅
    · subst hQe
      refine ⟨{x}, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact Finset.mem_singleton_self _
        · exact False.elim (Finset.notMem_empty z (hSQ hzS))
      · rw [Finset.card_singleton, Finset.card_insert_of_notMem hxS]; omega
      · intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, tpLca_self]
        exact Finset.mem_singleton_self _
    · have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQe
      let L : Finset I := Q.image (fun q => tpLca hT r x q)
      obtain ⟨y, hyL, hyMax⟩ := Finset.exists_max_image L (tpDepth hT r) (hQne.image _)
      obtain ⟨q₀, hq₀Q, hy_eq⟩ := Finset.mem_image.mp hyL
      let Q' : Finset I := insert x (insert y Q)
      have hsub : insert x S ⊆ Q' := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hSQ hzS))
      have hcard : Q'.card ≤ 2 * (insert x S).card := by
        rw [Finset.card_insert_of_notMem hxS]
        have h1 : Q'.card ≤ (insert y Q).card + 1 := Finset.card_insert_le x (insert y Q)
        have h2 : (insert y Q).card ≤ Q.card + 1 := Finset.card_insert_le y Q
        omega
      have hy_anc_x : TpAnc hT r y x := hy_eq ▸ tpLca_anc_left hT r x q₀
      have hy_anc_q0 : TpAnc hT r y q₀ := hy_eq ▸ tpLca_anc_right hT r x q₀
      have hlca_xq : ∀ q ∈ Q, tpLca hT r x q ∈ Q' := by
        intro q hqQ
        have hdep_le : tpDepth hT r (tpLca hT r x q) ≤ tpDepth hT r y :=
          hyMax (tpLca hT r x q) (Finset.mem_image.mpr ⟨q, hqQ, rfl⟩)
        have hxq_y : TpAnc hT r (tpLca hT r x q) y := by
          rcases tpAnc_total hT (tpLca_anc_left hT r x q) hy_anc_x with h | h
          · exact h
          · have hle := tpDepth_le hT h
            rw [eq_of_tpAnc_of_depth_eq hT h (le_antisymm hle hdep_le)]; exact tpAnc_refl hT r _
        rcases tpAnc_total hT hy_anc_q0 (tpLca_anc_left hT r q₀ q) with h | h
        · have hy_q : TpAnc hT r y q := tpAnc_trans hT h (tpLca_anc_right hT r q₀ q)
          have heq : tpLca hT r x q = y := tpAnc_antisymm hT hxq_y
            ((tpAnc_lca_iff hT r x q y).mpr ⟨hy_anc_x, hy_q⟩)
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self y Q)
        · have heq : tpLca hT r x q = tpLca hT r q₀ q := tpAnc_antisymm hT
            ((tpAnc_lca_iff hT r q₀ q _).mpr
              ⟨tpAnc_trans hT hxq_y hy_anc_q0, tpLca_anc_right hT r x q⟩)
            ((tpAnc_lca_iff hT r x q _).mpr
              ⟨tpAnc_trans hT h hy_anc_x, tpLca_anc_right hT r q₀ q⟩)
          rw [heq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hQclosed q₀ hq₀Q q hqQ))
      have hlca_yq : ∀ q ∈ Q, tpLca hT r y q ∈ Q' := by
        intro q hqQ
        rcases tpAnc_total hT hy_anc_q0 (tpLca_anc_left hT r q₀ q) with h | h
        · rw [tpLca_eq_left hT (tpAnc_trans hT h (tpLca_anc_right hT r q₀ q))]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self y Q)
        · have heq : tpLca hT r y q = tpLca hT r q₀ q := tpAnc_antisymm hT
            ((tpAnc_lca_iff hT r q₀ q _).mpr
              ⟨tpAnc_trans hT (tpLca_anc_left hT r y q) hy_anc_q0, tpLca_anc_right hT r y q⟩)
            ((tpAnc_lca_iff hT r y q _).mpr ⟨h, tpLca_anc_right hT r q₀ q⟩)
          rw [heq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hQclosed q₀ hq₀Q q hqQ))
      refine ⟨Q', hsub, hcard, fun a ha b hb => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rw [tpLca_self]; exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hb' with rfl | hbQ
          · rw [tpLca_comm, tpLca_eq_left hT hy_anc_x]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ Q)
          · exact hlca_xq b hbQ
      · rcases Finset.mem_insert.mp ha' with rfl | haQ
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · rw [tpLca_eq_left hT hy_anc_x]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ Q)
          · rcases Finset.mem_insert.mp hb' with rfl | hbQ
            · rw [tpLca_self]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ Q)
            · exact hlca_yq b hbQ
        · rcases Finset.mem_insert.mp hb with rfl | hb'
          · rw [tpLca_comm]; exact hlca_xq a haQ
          · rcases Finset.mem_insert.mp hb' with rfl | hbQ
            · rw [tpLca_comm]; exact hlca_yq a haQ
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hQclosed a haQ b hbQ))

open scoped Classical in
private theorem tpLcaClosure_boundary_le_two (hT : T.IsTree) (r : I) (Q : Finset I)
    (hQclosed : ∀ a ∈ Q, ∀ b ∈ Q, tpLca hT r a b ∈ Q)
    (K : Finset I) (hKne : K.Nonempty) (hKdisj : Disjoint K Q)
    (hKconn : (T.induce (K : Set I)).Preconnected) :
    (Q.filter fun q => ∃ x ∈ K, T.Adj q x).card ≤ 2 := by
  classical
  have hKpath : ∀ ⦃u v : I⦄, u ∈ K → v ∈ K → ∀ ⦃w : I⦄, w ∈ (tpPath hT u v).support → w ∈ K :=
    fun u v hu hv w hw =>
      ((preconnected_induce_of_forall_isPath_subset hT).mp hKconn) hu hv (tpPath_isPath hT u v) w hw
  obtain ⟨x₀, hx₀K, hx₀Min⟩ := Finset.exists_min_image K (tpDepth hT r) hKne
  have hx₀_anc : ∀ x ∈ K, TpAnc hT r x₀ x := by
    intro x hxK
    have hm_in_K := hKpath hx₀K hxK (tpLca_mem_path hT r x₀ x)
    have h1 := hx₀Min _ hm_in_K
    have h2 := tpDepth_le hT (tpLca_anc_left hT r x₀ x)
    have heq := eq_of_tpAnc_of_depth_eq hT (tpLca_anc_left hT r x₀ x) (le_antisymm h2 h1)
    rw [← heq]; exact tpLca_anc_right hT r x₀ x
  let bd := Q.filter fun q => ∃ x ∈ K, T.Adj q x
  let bdDown := bd.filter fun q => ∃ x ∈ K, x = tpParent hT r q ∧ q ≠ r
  have hsub : bd ⊆ insert (tpParent hT r x₀) bdDown := by
    intro q hq
    obtain ⟨hqQ, x, hxK, hadj⟩ := Finset.mem_filter.mp hq
    rcases adj_iff_tpParent hT hadj with ⟨hq_par, _⟩ | ⟨hx_par, hq_ne⟩
    · by_cases hxx₀ : x = x₀
      · subst hxx₀; rw [hq_par]; exact Finset.mem_insert_self _ _
      · have hanc_x₀q : TpAnc hT r x₀ q := by
          rw [hq_par]; exact tpAnc_parent_of_ne hT (hx₀_anc x hxK) (Ne.symm hxx₀)
        have hq_in_K : q ∈ K := by
          have hdrop := dropUntil_tpPath hT (hx₀_anc x hxK)
          have hpa := (tpPath hT r x).take_spec (hx₀_anc x hxK)
          have hget := getVert_tpPath_depth hT (hq_par ▸ tpParent_anc hT r x)
          rw [← hpa, Walk.getVert_append] at hget
          have htl : ((tpPath hT r x).takeUntil x₀ (hx₀_anc x hxK)).length = tpDepth hT r x₀ := by
            rw [takeUntil_tpPath hT (hx₀_anc x hxK)]; rfl
          by_cases hq0 : q = x₀
          · rw [hq0]; exact hx₀K
          · have hlt' : tpDepth hT r x₀ < tpDepth hT r q :=
              lt_of_le_of_ne (tpDepth_le hT hanc_x₀q)
                (fun heq => hq0 (eq_of_tpAnc_of_depth_eq hT hanc_x₀q heq).symm)
            rw [ite_eq_right (by omega)] at hget
            exact hKpath hx₀K hxK (by rw [← hdrop, ← hget]; exact Walk.getVert_mem_support _ _)
        exact False.elim (Finset.disjoint_left.mp hKdisj hq_in_K hqQ)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, x, hxK, hx_par, hq_ne⟩)
  have hdown_le_one : bdDown.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
    obtain ⟨hq₁bd, x₁, hx₁K, hx₁_par, hq₁_ne⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂bd, x₂, hx₂K, hx₂_par, hq₂_ne⟩ := Finset.mem_filter.mp hq₂
    have hq₁Q : q₁ ∈ Q := (Finset.mem_filter.mp hq₁bd).1
    have hq₂Q : q₂ ∈ Q := (Finset.mem_filter.mp hq₂bd).1
    by_contra hne
    let m := tpLca hT r q₁ q₂
    have hmQ : m ∈ Q := hQclosed q₁ hq₁Q q₂ hq₂Q
    have hmem_K_of_anc : ∀ {z x : I}, x ∈ K → TpAnc hT r x₀ z → TpAnc hT r z x → z ∈ K := by
      intro z x hxK hx0z hzx
      by_cases hzx0 : z = x₀
      · rw [hzx0]; exact hx₀K
      · have hdrop := dropUntil_tpPath hT (hx₀_anc x hxK)
        have hpa := (tpPath hT r x).take_spec (hx₀_anc x hxK)
        have hget := getVert_tpPath_depth hT hzx
        rw [← hpa, Walk.getVert_append] at hget
        have htl : ((tpPath hT r x).takeUntil x₀ (hx₀_anc x hxK)).length = tpDepth hT r x₀ := by
          rw [takeUntil_tpPath hT (hx₀_anc x hxK)]; rfl
        have hlt : tpDepth hT r x₀ < tpDepth hT r z :=
          lt_of_le_of_ne (tpDepth_le hT hx0z)
            (fun heq => hzx0 (eq_of_tpAnc_of_depth_eq hT hx0z heq).symm)
        rw [ite_eq_right (by omega)] at hget
        exact hKpath hx₀K hxK (by rw [← hdrop, ← hget]; exact Walk.getVert_mem_support _ _)
    have hx0_q1 : TpAnc hT r x₀ q₁ :=
      tpAnc_trans hT (hx₀_anc x₁ hx₁K) (hx₁_par ▸ tpParent_anc hT r q₁)
    have hx0_q2 : TpAnc hT r x₀ q₂ :=
      tpAnc_trans hT (hx₀_anc x₂ hx₂K) (hx₂_par ▸ tpParent_anc hT r q₂)
    have hm_ne_q1 : m ≠ q₁ := fun heq => Finset.disjoint_left.mp hKdisj
      (hmem_K_of_anc hx₂K hx0_q1
        (hx₂_par ▸ tpAnc_parent_of_ne hT (heq ▸ tpLca_anc_right hT r q₁ q₂) hne)) hq₁Q
    have hm_ne_q2 : m ≠ q₂ := fun heq => Finset.disjoint_left.mp hKdisj
      (hmem_K_of_anc hx₁K hx0_q2
        (hx₁_par ▸ tpAnc_parent_of_ne hT (heq ▸ tpLca_anc_left hT r q₁ q₂) (Ne.symm hne))) hq₂Q
    have hx0_m : TpAnc hT r x₀ m := (tpAnc_lca_iff hT r q₁ q₂ x₀).mpr ⟨hx0_q1, hx0_q2⟩
    have hm_x1 : TpAnc hT r m x₁ :=
      hx₁_par ▸ tpAnc_parent_of_ne hT (tpLca_anc_left hT r q₁ q₂) hm_ne_q1
    exact Finset.disjoint_left.mp hKdisj (hmem_K_of_anc hx₁K hx0_m hm_x1) hmQ
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le (tpParent hT r x₀) bdDown
  change bd.card ≤ 2
  omega

open scoped Classical in
private theorem exists_tpGreedyCut {G : SimpleGraph V} (D : G.TreeDecomposition I) (r : I) (s : ℕ) :
    ∀ (m : ℕ) (R : Finset I) (A : Finset V),
      A.card ≤ m →
      (∀ w ∈ R, ∀ a : I, TpAnc D.isTree r a w → a ∈ R) →
      ∃ Q₀ : Finset I, Q₀ ⊆ R ∧ Q₀.card * (s + 1) ≤ A.card ∧
        ∀ K : Finset I, K.Nonempty → K ⊆ R → Disjoint K Q₀ →
          (D.tree.induce (K : Set I)).Preconnected →
          (A.filter fun v => (∀ q ∈ Q₀, v ∉ D.bag q) ∧ ∃ w ∈ K, v ∈ D.bag w).card ≤ s := by
  classical
  have hT := D.isTree
  intro m
  induction m with
  | zero =>
    intro R A hA _
    have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hAe
    exact ⟨∅, Finset.empty_subset R, by simp, fun _ _ _ _ _ => by simp⟩
  | succ m ih =>
    intro R A hAm hRclosed
    let subA (t : I) : Finset V :=
      A.filter fun v => ∃ w ∈ R, TpAnc hT r t w ∧ v ∈ D.bag w
    by_cases hheavy : ∃ t ∈ R, s < (subA t).card
    · let heavy := R.filter fun t => s < (subA t).card
      have hne : heavy.Nonempty := by
        obtain ⟨t, htR, htgt⟩ := hheavy
        exact ⟨t, Finset.mem_filter.mpr ⟨htR, htgt⟩⟩
      obtain ⟨t₀, ht₀H, ht₀Max⟩ := Finset.exists_max_image heavy (tpDepth hT r) hne
      obtain ⟨ht₀R, ht₀gt⟩ := Finset.mem_filter.mp ht₀H
      let R' : Finset I := R.filter fun w => ¬ TpAnc hT r t₀ w
      let A' : Finset V := A \ subA t₀
      have hA'_card : A'.card + (subA t₀).card = A.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
      have hR'_closed : ∀ w ∈ R', ∀ a : I, TpAnc hT r a w → a ∈ R' := by
        intro w hw a haw
        obtain ⟨hwR, hnt₀w⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr
          ⟨hRclosed w hwR a haw, fun ht₀a => hnt₀w (tpAnc_trans hT ht₀a haw)⟩
      obtain ⟨Q', hQ'R', hQ'card, hQ'bound⟩ := ih R' A' (by omega) hR'_closed
      have ht₀_not_Q' : t₀ ∉ Q' := fun h =>
        (Finset.mem_filter.mp (hQ'R' h)).2 (tpAnc_refl hT r t₀)
      let Q₀ := insert t₀ Q'
      have hQ₀R : Q₀ ⊆ R := fun q hq => by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact ht₀R
        · exact (Finset.mem_filter.mp (hQ'R' hq')).1
      have hQ₀card : Q₀.card * (s + 1) ≤ A.card := by
        rw [Finset.card_insert_of_notMem ht₀_not_Q', Nat.add_mul, one_mul]; omega
      refine ⟨Q₀, hQ₀R, hQ₀card, fun K hKne hKR hKdisj hKconn => ?_⟩
      have hKpath : ∀ ⦃u v : I⦄, u ∈ K → v ∈ K → ∀ ⦃w : I⦄, w ∈ (tpPath hT u v).support → w ∈ K :=
        fun u v hu hv w hw =>
          ((preconnected_induce_of_forall_isPath_subset hT).mp hKconn) hu hv
            (tpPath_isPath hT u v) w hw
      have ht₀_not_K : t₀ ∉ K := fun h =>
        Finset.disjoint_left.mp hKdisj h (Finset.mem_insert_self t₀ Q')
      by_cases hbelow : ∃ w₁ ∈ K, TpAnc hT r t₀ w₁
      · obtain ⟨w₁, hw₁K, ht₀w₁⟩ := hbelow
        obtain ⟨x₀, hx₀K, hx₀Min⟩ := Finset.exists_min_image K (tpDepth hT r) hKne
        have hx₀_anc : ∀ w ∈ K, TpAnc hT r x₀ w := fun w hwK => by
          have hmK := hKpath hx₀K hwK (tpLca_mem_path hT r x₀ w)
          have h1 := hx₀Min _ hmK
          have h2 := tpDepth_le hT (tpLca_anc_left hT r x₀ w)
          rw [← eq_of_tpAnc_of_depth_eq hT (tpLca_anc_left hT r x₀ w) (le_antisymm h2 h1)]
          exact tpLca_anc_right hT r x₀ w
        have ht₀_x₀ : TpAnc hT r t₀ x₀ := by
          by_contra hnt
          exact ht₀_not_K (hKpath hx₀K hw₁K (mem_tpPath_of_anc_not_anc hT ht₀w₁ hnt))
        have hx₀_ne_t₀ : x₀ ≠ t₀ := fun h => ht₀_not_K (h ▸ hx₀K)
        have hlt_dep : tpDepth hT r t₀ < tpDepth hT r x₀ :=
          lt_of_le_of_ne (tpDepth_le hT ht₀_x₀)
            (fun heq => hx₀_ne_t₀ (eq_of_tpAnc_of_depth_eq hT ht₀_x₀ heq).symm)
        have hx₀_le_s : (subA x₀).card ≤ s := by
          by_contra hgt; push Not at hgt
          have := ht₀Max x₀ (Finset.mem_filter.mpr ⟨hKR hx₀K, hgt⟩); omega
        refine (Finset.card_le_card fun v hv => ?_).trans hx₀_le_s
        obtain ⟨hvA, _, w, hwK, hvw⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hvA, w, hKR hwK, hx₀_anc w hwK, hvw⟩
      · push Not at hbelow
        have hKR' : K ⊆ R' := fun w hw => Finset.mem_filter.mpr ⟨hKR hw, hbelow w hw⟩
        refine (Finset.card_le_card fun v hv => ?_).trans
          (hQ'bound K hKne hKR' (hKdisj.mono_right (Finset.subset_insert t₀ Q')) hKconn)
        obtain ⟨hvA, hvNotQ₀, w, hwK, hvw⟩ := Finset.mem_filter.mp hv
        have hv_not_sub : v ∉ subA t₀ := by
          intro hvsub
          obtain ⟨_, w', _, ht₀w', hvw'⟩ := Finset.mem_filter.mp hvsub
          have hvt₀ : v ∈ D.bag t₀ :=
            ((preconnected_induce_of_forall_isPath_subset hT).mp (D.preconnected_bag v))
              hvw hvw' (tpPath_isPath hT w w') t₀
              (mem_tpPath_of_anc_not_anc hT ht₀w' (hbelow w hwK))
          exact hvNotQ₀ t₀ (Finset.mem_insert_self t₀ Q') hvt₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvA, hv_not_sub⟩,
          fun q hq => hvNotQ₀ q (Finset.mem_insert_of_mem hq), w, hwK, hvw⟩
    · push Not at hheavy
      refine ⟨∅, Finset.empty_subset R, by simp, fun K hKne hKR _ hKconn => ?_⟩
      have hKpath : ∀ ⦃u v : I⦄, u ∈ K → v ∈ K → ∀ ⦃w : I⦄, w ∈ (tpPath hT u v).support → w ∈ K :=
        fun u v hu hv w hw =>
          ((preconnected_induce_of_forall_isPath_subset hT).mp hKconn) hu hv
            (tpPath_isPath hT u v) w hw
      obtain ⟨x₀, hx₀K, hx₀Min⟩ := Finset.exists_min_image K (tpDepth hT r) hKne
      have hx₀_anc : ∀ w ∈ K, TpAnc hT r x₀ w := fun w hwK => by
        have hmK := hKpath hx₀K hwK (tpLca_mem_path hT r x₀ w)
        have h1 := hx₀Min _ hmK
        have h2 := tpDepth_le hT (tpLca_anc_left hT r x₀ w)
        rw [← eq_of_tpAnc_of_depth_eq hT (tpLca_anc_left hT r x₀ w) (le_antisymm h2 h1)]
        exact tpLca_anc_right hT r x₀ w
      refine (Finset.card_le_card fun v hv => ?_).trans (hheavy x₀ (hKR hx₀K))
      obtain ⟨hvA, _, w, hwK, hvw⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvA, w, hKR hwK, hx₀_anc w hwK, hvw⟩

private def glueTrees {C : Type*} {I_c : C → Type*}
    (T_c : ∀ c, SimpleGraph (I_c c)) (r_c : ∀ c, I_c c) :
    SimpleGraph (Option (Σ c : C, I_c c)) where
  Adj a b :=
    match a, b with
    | none, some ⟨c, i⟩ => i = r_c c
    | some ⟨c, i⟩, none => i = r_c c
    | some ⟨c₁, i₁⟩, some ⟨c₂, i₂⟩ => ∃ h : c₁ = c₂, (T_c c₂).Adj (h ▸ i₁) i₂
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨c₁, i₁⟩) (_ | ⟨c₂, i₂⟩) h
    · exact h
    · exact h
    · exact h
    · rcases h with ⟨rfl, hadj⟩; exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨c, i⟩) h
    · exact h
    · rcases h with ⟨_, hadj⟩; exact (T_c c).loopless.irrefl i hadj⟩

private theorem glueTrees_walk_stay {C : Type*} {I_c : C → Type*}
    {T_c : ∀ c, SimpleGraph (I_c c)} {r_c : ∀ c, I_c c}
    {a z : Option (Σ c : C, I_c c)} (w : (glueTrees T_c r_c).Walk a z) :
    ∀ {c : C} {x : I_c c}, a = some ⟨c, x⟩ → (∀ y ∈ w.support.dropLast, y ≠ none) →
    (∃ y : I_c c, z = some ⟨c, y⟩ ∧
      ∃ w' : (T_c c).Walk x y, w'.support.map (fun j => some ⟨c, j⟩) = w.support) ∨
    (z = none ∧ ∃ w' : (T_c c).Walk x (r_c c),
      w'.support.map (fun j => some ⟨c, j⟩) = w.support.dropLast) := by
  induction w with
  | nil => intro c x ha _; exact Or.inl ⟨x, ha, .nil, by rw [ha]; rfl⟩
  | @cons a b d hab w' ih =>
    intro c x ha hno; subst ha
    cases b with
    | none =>
      have hx : x = r_c c := hab
      cases w' with
      | nil => right; refine ⟨rfl, hx ▸ .nil, ?_⟩; subst hx; rfl
      | @cons _ b2 d2 h2 w2 =>
        exfalso; apply hno none _ rfl
        simp [Walk.support_cons, List.dropLast_cons_of_ne_nil]
    | some p =>
      rcases p with ⟨c', y⟩
      have hws : (Walk.cons hab w').support = some ⟨c, x⟩ :: w'.support := Walk.support_cons hab w'
      have hno' : ∀ v ∈ w'.support.dropLast, v ≠ none := fun v hv => hno v (by
        rw [hws, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil w')]
        exact List.mem_cons_of_mem _ hv)
      obtain ⟨hcc, hadj⟩ := hab; subst hcc
      rcases ih rfl hno' with ⟨y₂, rfl, q, hq⟩ | ⟨rfl, q, hq⟩
      · left; exact ⟨y₂, rfl, Walk.cons hadj q, by rw [hws, Walk.support_cons, List.map_cons, hq]⟩
      · right
        exact ⟨rfl, Walk.cons hadj q, by
          rw [hws, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil w'), Walk.support_cons,
            List.map_cons, hq]⟩

private theorem glueTrees_isTree {C : Type*} {I_c : C → Type*}
    (T_c : ∀ c, SimpleGraph (I_c c)) (r_c : ∀ c, I_c c) (hTree : ∀ c, (T_c c).IsTree) :
    (glueTrees T_c r_c).IsTree := by
  classical
  let G := glueTrees T_c r_c
  have hconn : G.Connected := Connected.mk fun a b => by
    have htoRoot : ∀ x : Option (Σ c : C, I_c c), G.Reachable x none := by
      rintro (_ | ⟨c, i⟩)
      · exact Reachable.refl none
      · obtain ⟨p⟩ := (hTree c).connected i (r_c c)
        let ι : T_c c →g G :=
          { toFun := fun j => some ⟨c, j⟩, map_rel' := fun hadj => ⟨rfl, hadj⟩ }
        have h1 : G.Reachable (some ⟨c, i⟩) (some ⟨c, r_c c⟩) := ⟨p.map ι⟩
        exact h1.trans (show G.Adj (some ⟨c, r_c c⟩) none from rfl).reachable
    exact (htoRoot a).trans (htoRoot b).symm
  refine ⟨hconn, fun u p hp => ?_⟩
  by_cases hnone : none ∈ p.support
  · set q := p.rotate none hnone
    have hq : q.IsCycle := hp.rotate hnone
    cases hq_eq : q with
    | nil => exact hq.ne_nil hq_eq
    | @cons _ v₁ _ h₁ q₁ =>
      rw [hq_eq] at hq
      cases v₁ with
      | none => exact False.elim h₁
      | some s =>
        rcases s with ⟨c, i⟩
        have hi : i = r_c c := h₁; subst hi
        have hnd : q₁.support.Nodup := by
          have h := hq.support_nodup; simpa only [Walk.support_cons, List.tail_cons] using h
        have hlen_ge : 2 ≤ q₁.length := by
          have h3 := hq.three_le_length; rw [Walk.length_cons] at h3; omega
        have hno_none : ∀ y ∈ q₁.support.dropLast, y ≠ none := by
          intro y hy rfl
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hy
          have hlen_dl : q₁.support.dropLast.length = q₁.support.length - 1 := List.length_dropLast
          have h1' : q₁.support[k]'(by omega) = none := by
            rw [← List.getElem_dropLast (h := hk)]; exact hget
          have h2' : q₁.support[q₁.support.length - 1]'(by
              have := Walk.length_support q₁; omega) = none := by
            have := Walk.getVert_length q₁
            rw [Walk.getVert_eq_support_getElem q₁ le_rfl] at this
            simpa only [Walk.length_support, Nat.add_sub_cancel] using this
          have := (List.Nodup.getElem_inj_iff hnd).mp (h1'.trans h2'.symm); omega
        rcases glueTrees_walk_stay q₁ rfl hno_none with ⟨_, hbad, _⟩ | ⟨_, w', hw'⟩
        · cases hbad
        · have hlen_w' : w'.length = q₁.length - 1 := by
            have h1 := congrArg List.length hw'
            rw [List.length_map, Walk.length_support, List.length_dropLast,
              Walk.length_support] at h1
            omega
          have h0 : q₁.support[0]'(by rw [Walk.length_support]; omega) = some ⟨c, r_c c⟩ := by simp
          have hend : q₁.support[w'.length]'(by rw [Walk.length_support]; omega) =
              some ⟨c, r_c c⟩ := by
            have hdl : q₁.support.dropLast[w'.length]'(by
                rw [List.length_dropLast, Walk.length_support]; omega) = some ⟨c, r_c c⟩ := by
              have h1 := congrArg (fun l : List _ => l[w'.length]?) hw'
              rw [List.getElem?_eq_getElem (by rw [List.length_map, Walk.length_support]; omega),
                List.getElem?_eq_getElem (by rw [List.length_dropLast, Walk.length_support]; omega)]
                at h1
              rw [← Option.some.inj h1, List.getElem_map]
              have h3 := Walk.getVert_length w'
              rw [Walk.getVert_eq_support_getElem w' le_rfl] at h3
              exact congrArg (fun j => some (⟨c, j⟩ : Σ c : C, I_c c)) h3
            rwa [List.getElem_dropLast] at hdl
          have := (List.Nodup.getElem_inj_iff hnd).mp (h0.trans hend.symm); omega
  · cases u with
    | none => exact hnone (Walk.start_mem_support p)
    | some s =>
      rcases s with ⟨c, x⟩
      have hno : ∀ y ∈ p.support.dropLast, y ≠ none := fun y hy heq =>
        hnone (List.dropLast_subset _ (heq ▸ hy))
      rcases glueTrees_walk_stay p rfl hno with ⟨y, hy, p', hp'⟩ | ⟨hbad, _⟩
      · have hxy : y = x := eq_of_heq (Sigma.mk.inj (Option.some.inj hy)).2.symm
        subst hxy
        have hlen : p'.length = p.length := by
          have h1 := congrArg List.length hp'
          rw [List.length_map, Walk.length_support, Walk.length_support] at h1; omega
        have hnd : p'.support.tail.Nodup := by
          have htail : p'.support.tail.map (fun j => some (⟨c, j⟩ : Σ c : C, I_c c)) =
              p.support.tail := by rw [← hp']; cases p'.support <;> rfl
          exact List.Nodup.of_map _ (htail.symm ▸ hp.support_nodup)
        have hne_nil : p' ≠ .nil := fun hnil => by
          have h0 : p.length = 0 := by rw [← hlen, hnil]; rfl
          cases p with
          | nil => exact hp.ne_nil rfl
          | cons _ _ => simp at h0
        have hed_nd : p'.edges.Nodup := by
          let ι : T_c c →g G :=
            { toFun := fun j => some ⟨c, j⟩, map_rel' := fun hadj => ⟨rfl, hadj⟩ }
          have heq_w : p'.map ι = p := Walk.ext_support (by rw [Walk.support_map]; exact hp')
          have hed : p'.edges.map (Sym2.map fun j => some (⟨c, j⟩ : Σ c : C, I_c c)) = p.edges := by
            rw [← heq_w, Walk.edges_map]; rfl
          exact List.Nodup.of_map _ (hed.symm ▸ hp.edges_nodup)
        exact (hTree c).isAcyclic p' (by rw [Walk.isCycle_def]; exact ⟨⟨hed_nd⟩, hne_nil, hnd⟩)
      · cases hbad

private def walkLiftInduce {G : SimpleGraph V} {S T : Set V} {a b : S} :
    (w : (G.induce S).Walk a b) → (hw : ∀ x ∈ w.support, x.1 ∈ T) →
    (G.induce T).Walk ⟨a.1, hw a (Walk.start_mem_support w)⟩
      ⟨b.1, hw b (Walk.end_mem_support w)⟩
  | .nil, _ => Walk.nil
  | @Walk.cons _ _ _ v _ huv w', hw =>
    @Walk.cons _ (G.induce T)
      ⟨_, hw _ (Walk.start_mem_support (Walk.cons huv w'))⟩
      ⟨v.1, hw v (List.mem_cons_of_mem _ (Walk.start_mem_support w'))⟩
      ⟨_, hw _ (Walk.end_mem_support (Walk.cons huv w'))⟩
      huv (walkLiftInduce w' fun x hx => hw x (List.mem_cons_of_mem _ hx))

private theorem preconnected_bagFiber {G : SimpleGraph V} (D : G.TreeDecomposition I)
    {S : Set V} (hS : (G.induce S).Preconnected) :
    (D.tree.induce {t : I | ∃ v ∈ S, v ∈ D.bag t}).Preconnected := by
  intro ⟨t₁, v₁, hv₁S, hv₁t⟩ ⟨t₂, v₂, hv₂S, hv₂t⟩
  obtain ⟨w⟩ := hS ⟨v₁, hv₁S⟩ ⟨v₂, hv₂S⟩
  have hstep : ∀ {a b : S} (p : (G.induce S).Walk a b) {ta tb : I}
      (hta : a.1 ∈ D.bag ta) (htb : b.1 ∈ D.bag tb),
      (D.tree.induce {t : I | ∃ v ∈ S, v ∈ D.bag t}).Reachable
        ⟨ta, a.1, a.2, hta⟩ ⟨tb, b.1, b.2, htb⟩ := by
    intro a b p
    induction p with
    | @nil a =>
      intro ta tb hta htb
      obtain ⟨q⟩ := D.preconnected_bag a.1 ⟨ta, hta⟩ ⟨tb, htb⟩
      let ι : D.tree.induce {t : I | a.1 ∈ D.bag t} →g
          D.tree.induce {t : I | ∃ v ∈ S, v ∈ D.bag t} :=
        { toFun := fun z => ⟨z.1, a.1, a.2, z.2⟩, map_rel' := fun h => h }
      exact ⟨q.map ι⟩
    | @cons a b c hab p' ih =>
      intro ta tc hta htc
      obtain ⟨tab, ha_tab, hb_tab⟩ := D.exists_adj_mem_bag hab
      have h1 : (D.tree.induce {t : I | ∃ v ∈ S, v ∈ D.bag t}).Reachable
          ⟨ta, a.1, a.2, hta⟩ ⟨tab, a.1, a.2, ha_tab⟩ := by
        obtain ⟨q⟩ := D.preconnected_bag a.1 ⟨ta, hta⟩ ⟨tab, ha_tab⟩
        let ι : D.tree.induce {t : I | a.1 ∈ D.bag t} →g
            D.tree.induce {t : I | ∃ v ∈ S, v ∈ D.bag t} :=
          { toFun := fun z => ⟨z.1, a.1, a.2, z.2⟩, map_rel' := fun h => h }
        exact ⟨q.map ι⟩
      have h2 := ih hb_tab htc
      exact h1.trans h2
  exact hstep w hv₁t hv₂t

end TreeHelpers

/-! ### Lower bound: `tw(G) ≤ 2 * tpw(G) - 1` -/

/-- Pairing each bag of a tree partition `P` with its parent bag produces a tree decomposition of
`G` on the same index tree. -/
noncomputable def TreePartition.toTreeDecomposition [DecidableEq V] (P : G.TreePartition ι) :
    G.TreeDecomposition ι := by
  classical
  let r : ι := P.isTree.connected.nonempty.some
  exact
    { tree := P.tree
      isTree := P.isTree
      bag := fun i => P.bag i ∪ P.bag (tpParent P.isTree r i)
      exists_mem_bag := fun v => let ⟨i, hi⟩ := P.exists_mem_bag v; ⟨i, Finset.mem_union_left _ hi⟩
      exists_adj_mem_bag := fun u v hadj => by
        obtain ⟨i, hi⟩ := P.exists_mem_bag u
        obtain ⟨j, hj⟩ := P.exists_mem_bag v
        rcases P.adj_or_eq hadj i j hi hj with rfl | hadjT
        · exact ⟨i, Finset.mem_union_left _ hi, Finset.mem_union_left _ hj⟩
        · rcases adj_iff_tpParent P.isTree (r := r) hadjT with ⟨heq, _⟩ | ⟨heq, _⟩
          · exact ⟨j, Finset.mem_union_right _ (heq ▸ hi), Finset.mem_union_left _ hj⟩
          · exact ⟨i, Finset.mem_union_left _ hi, Finset.mem_union_right _ (heq ▸ hj)⟩
      preconnected_bag := fun v ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ => by
        obtain ⟨i₀, hi₀⟩ := P.exists_mem_bag v
        have huniq : ∀ k, v ∈ P.bag k → k = i₀ := fun k hk => by
          by_contra hne
          exact Finset.disjoint_left.mp (P.pairwise_disjoint hne) hk hi₀
        have hreach : ∀ k (hk : v ∈ P.bag k ∪ P.bag (tpParent P.isTree r k)),
            (P.tree.induce {t | v ∈ P.bag t ∪ P.bag (tpParent P.isTree r t)}).Reachable
              ⟨k, hk⟩ ⟨i₀, Finset.mem_union_left _ hi₀⟩ := by
          intro k hk
          rcases Finset.mem_union.mp hk with h1 | h2
          · have hkeq := huniq k h1; subst hkeq; exact Reachable.refl _
          · have hpar := huniq (tpParent P.isTree r k) h2
            by_cases hkr : k = r
            · subst hkr; rw [tpParent_root] at hpar; subst hpar; exact Reachable.refl _
            · have hadj := tpParent_adj P.isTree hkr
              rw [hpar] at hadj; exact Adj.reachable hadj.symm
        exact (hreach i₁ hi₁).trans (hreach i₂ hi₂).symm }

theorem TreePartition.width_toTreeDecomposition_le [DecidableEq V] [Fintype ι]
    (P : G.TreePartition ι) : P.toTreeDecomposition.width ≤ 2 * P.width - 1 := by
  classical
  rw [TreeDecomposition.width_le_iff]
  intro t
  let r : ι := P.isTree.connected.nonempty.some
  change (P.bag t ∪ P.bag (tpParent P.isTree r t)).card ≤ 2 * P.width - 1 + 1
  have h1 := P.card_bag_le t
  have h2 := P.card_bag_le (tpParent P.isTree r t)
  have hun := Finset.card_union_le (P.bag t) (P.bag (tpParent P.isTree r t))
  omega

/-- For every finite simple graph `G`, `G.treewidth ≤ 2 * G.treePartitionWidth - 1`. -/
theorem treewidth_le_two_mul_treePartitionWidth_sub_one [Finite V] (G : SimpleGraph V) :
    G.treewidth ≤ 2 * G.treePartitionWidth - 1 := by
  classical
  obtain ⟨n, P, hP⟩ := exists_width_eq_treePartitionWidth (G := G)
  calc G.treewidth ≤ P.toTreeDecomposition.width := treewidth_le_width P.toTreeDecomposition
    _ ≤ 2 * P.width - 1 := P.width_toTreeDecomposition_le
    _ = 2 * G.treePartitionWidth - 1 := by rw [hP]

/-! ### Upper bound: `tpw(G) ≤ max 1 (8 * Δ * (tw + 1))` -/

private theorem treePartition_induce_aux {I : Type*} [Fintype V] [Finite I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k Δ : ℕ}
    (D : G.TreeDecomposition I) (hXcard : ∀ t : I, (D.bag t).card ≤ k + 1)
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ Δ) (hΔ : 1 ≤ Δ) (r : I) :
    ∀ (m : ℕ) (U A : Finset V), U.Nonempty → U.card ≤ m → A ⊆ U → A.card ≤ 4 * Δ * (k + 1) →
      ∃ (n : ℕ) (P : (G.induce (U : Set V)).TreePartition (Fin n)) (r' : Fin n),
        P.width ≤ 8 * Δ * (k + 1) ∧ ∀ v : {v : V // v ∈ U}, v.1 ∈ A → v ∈ P.bag r' := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have hT := D.isTree
  let s := 2 * (k + 1)
  let W := 8 * Δ * (k + 1)
  intro m
  induction m with
  | zero =>
    intro U _ hUne hU0; have := Finset.card_pos.mpr hUne; omega
  | succ m ih =>
    intro U A hUne hUle hAU hAM
    obtain ⟨Q₀, _, hQ₀card, hQ₀bound⟩ :=
      exists_tpGreedyCut D r s A.card Finset.univ A le_rfl (fun _ _ _ _ => Finset.mem_univ _)
    have hQ₀le : Q₀.card ≤ 2 * Δ := by
      by_contra hgt; push Not at hgt
      have h1 : (2 * Δ + 1) * (s + 1) ≤ Q₀.card * (s + 1) := Nat.mul_le_mul_right _ hgt
      have h2 : Q₀.card * (s + 1) ≤ 4 * Δ * (k + 1) := hQ₀card.trans hAM
      dsimp only [s] at h1 h2; nlinarith
    obtain ⟨Q, hQ₀Q, hQcard, hQclosed⟩ := exists_tpLcaClosure hT r Q₀
    have hQle : Q.card ≤ 4 * Δ := by omega
    let Z : Finset V := Q.biUnion D.bag
    have hZcard : Z.card ≤ 4 * Δ * (k + 1) := by
      calc Z.card ≤ ∑ q ∈ Q, (D.bag q).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ Q, (k + 1) := Finset.sum_le_sum fun q _ => hXcard q
        _ = Q.card * (k + 1) := by simp
        _ ≤ 4 * Δ * (k + 1) := Nat.mul_le_mul_right (k + 1) hQle
    let B₀ : Finset V := A ∪ (U ∩ Z)
    let B_r : Finset V := if B₀.Nonempty then B₀ else {hUne.choose}
    have hBr_ne : B_r.Nonempty := by
      dsimp only [B_r]; split_ifs with h
      · exact h
      · exact Finset.singleton_nonempty _
    have hBr_sub : B_r ⊆ U := by
      dsimp only [B_r]; split_ifs with h
      · exact Finset.union_subset hAU Finset.inter_subset_left
      · exact Finset.singleton_subset_iff.mpr hUne.choose_spec
    have hA_sub_Br : A ⊆ B_r := by
      dsimp only [B_r]; split_ifs with h
      · exact Finset.subset_union_left
      · intro v hvA; exact False.elim (h ⟨v, Finset.mem_union_left _ hvA⟩)
    have hUZ_sub_Br : U ∩ Z ⊆ B_r := by
      dsimp only [B_r]; split_ifs with h
      · exact Finset.subset_union_right
      · intro v hv; exact False.elim (h ⟨v, Finset.mem_union_right _ hv⟩)
    have hBr_card : B_r.card ≤ W := by
      dsimp only [B_r]; split_ifs with h
      · calc B₀.card ≤ A.card + (U ∩ Z).card := Finset.card_union_le A (U ∩ Z)
          _ ≤ A.card + Z.card :=
            Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
          _ ≤ 4 * Δ * (k + 1) + 4 * Δ * (k + 1) := Nat.add_le_add hAM hZcard
          _ = W := by dsimp only [W]; ring
      · rw [Finset.card_singleton]; dsimp only [W]; nlinarith
    let U_rem : Finset V := U \ B_r
    let G_rem := G.induce (U_rem : Set V)
    let Comp := G_rem.ConnectedComponent
    let U_c (c : Comp) : Finset V :=
      U_rem.filter fun v => ∃ hv : v ∈ U_rem, G_rem.connectedComponentMk ⟨v, hv⟩ = c
    let A_c (c : Comp) : Finset V := (U_c c).filter fun v => ∃ u ∈ B_r, G.Adj u v
    have hUc_sub_rem : ∀ c : Comp, U_c c ⊆ U_rem := fun c => Finset.filter_subset _ _
    have hUc_ne : ∀ c : Comp, (U_c c).Nonempty := fun c => by
      obtain ⟨⟨v, hv⟩, hvc⟩ := c.nonempty_supp
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hv, hvc⟩⟩
    have hUc_card : ∀ c : Comp, (U_c c).card ≤ m := fun c => by
      have hdisj : Disjoint (U_c c) B_r :=
        (Finset.disjoint_sdiff (s := B_r) (t := U)).symm.mono_left (hUc_sub_rem c)
      have h1 : (U_c c).card + B_r.card ≤ U.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset ((hUc_sub_rem c).trans Finset.sdiff_subset)
          hBr_sub)
      have := Finset.card_pos.mpr hBr_ne; omega
    have hAc_card : ∀ c : Comp, (A_c c).card ≤ 4 * Δ * (k + 1) := by
      intro c
      let N_Br : Finset V := B_r.filter fun u => ∃ v ∈ U_c c, G.Adj u v
      have hAc_sub : A_c c ⊆ N_Br.biUnion fun u => G.neighborFinset u := fun v hv => by
        obtain ⟨hvUc, u, huBr, hadj⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huBr, v, hvUc, hadj⟩,
          (mem_neighborFinset G u v).mpr hadj⟩
      have hNBr_card : N_Br.card ≤ 4 * (k + 1) := by
        by_cases hB₀ : B₀.Nonempty
        · have hBr_eq : B_r = B₀ := ite_eq_left hB₀
          have hUc_conn : (G.induce (U_c c : Set V)).Preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
            obtain ⟨ha_rem, ha_c⟩ := (Finset.mem_filter.mp ha).2
            obtain ⟨hb_rem, hb_c⟩ := (Finset.mem_filter.mp hb).2
            obtain ⟨w⟩ := ConnectedComponent.exact (ha_c.trans hb_c.symm)
            exact ⟨walkLiftInduce w fun x hx => Finset.mem_filter.mpr
              ⟨x.2, x.2, (ConnectedComponent.sound ⟨w.takeUntil x hx⟩).symm.trans ha_c⟩⟩
          let K_c : Finset I := Finset.univ.filter fun t => ∃ v ∈ U_c c, v ∈ D.bag t
          have hKc_set : (K_c : Set I) = {t : I | ∃ v ∈ (U_c c : Set V), v ∈ D.bag t} := by
            ext t; simp [K_c]
          have hKc_ne : K_c.Nonempty := by
            obtain ⟨v, hv⟩ := hUc_ne c
            obtain ⟨t, ht⟩ := D.exists_mem_bag v
            exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, v, hv, ht⟩⟩
          have hKc_conn : (D.tree.induce (K_c : Set I)).Preconnected := by
            rw [hKc_set]; exact preconnected_bagFiber D hUc_conn
          have hKc_disj : Disjoint K_c Q := Finset.disjoint_left.mpr fun t htKc htQ => by
            obtain ⟨_, v, hvUc, hvXt⟩ := Finset.mem_filter.mp htKc
            have hvU := (Finset.mem_sdiff.mp (hUc_sub_rem c hvUc)).1
            have hvNotBr := (Finset.mem_sdiff.mp (hUc_sub_rem c hvUc)).2
            exact hvNotBr (hUZ_sub_Br (Finset.mem_inter.mpr
              ⟨hvU, Finset.mem_biUnion.mpr ⟨t, htQ, hvXt⟩⟩))
          obtain ⟨t₀, ht₀Kc⟩ := hKc_ne
          have ht₀NotQ : t₀ ∉ Q := Finset.disjoint_left.mp hKc_disj ht₀Kc
          let K_comp : Finset I := Finset.univ.filter fun t =>
            ∃ ht : t ∉ Q, (D.tree.induce (Q : Set I)ᶜ).Reachable ⟨t₀, ht₀NotQ⟩ ⟨t, ht⟩
          have hKc_sub_Kcomp : K_c ⊆ K_comp := fun t htKc => by
            obtain ⟨p⟩ := hKc_conn ⟨t₀, ht₀Kc⟩ ⟨t, htKc⟩
            let ι : D.tree.induce (K_c : Set I) →g D.tree.induce (Q : Set I)ᶜ :=
              { toFun := fun z => ⟨z.1, Finset.disjoint_left.mp hKc_disj z.2⟩,
                map_rel' := fun h => h }
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ t,
              Finset.disjoint_left.mp hKc_disj htKc, ⟨p.map ι⟩⟩
          have hKcomp_ne : K_comp.Nonempty := ⟨t₀, hKc_sub_Kcomp ht₀Kc⟩
          have hKcomp_disj : Disjoint K_comp Q :=
            Finset.disjoint_left.mpr fun t htK htQ => (Finset.mem_filter.mp htK).2.choose htQ
          have hKcomp_conn : (D.tree.induce (K_comp : Set I)).Preconnected :=
            fun ⟨a, ha⟩ ⟨b, hb⟩ => by
              have hto : ∀ (x : I) (hx : x ∈ K_comp),
                  (D.tree.induce (K_comp : Set I)).Reachable
                    ⟨t₀, hKc_sub_Kcomp ht₀Kc⟩ ⟨x, hx⟩ := by
                intro x hx
                obtain ⟨_, ⟨p⟩⟩ := (Finset.mem_filter.mp hx).2
                exact ⟨walkLiftInduce p fun z hz =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ z.1, z.2, ⟨p.takeUntil z hz⟩⟩⟩
              exact (hto a ha).symm.trans (hto b hb)
          let bd : Finset I := Q.filter fun q => ∃ x ∈ K_comp, D.tree.Adj q x
          have hbd_le : bd.card ≤ 2 :=
            tpLcaClosure_boundary_le_two hT r Q hQclosed K_comp hKcomp_ne hKcomp_disj hKcomp_conn
          let N_bd : Finset V := bd.biUnion D.bag
          have hNbd_card : N_bd.card ≤ 2 * (k + 1) := by
            calc N_bd.card ≤ ∑ q ∈ bd, (D.bag q).card := Finset.card_biUnion_le
              _ ≤ ∑ _q ∈ bd, (k + 1) := Finset.sum_le_sum fun q _ => hXcard q
              _ = bd.card * (k + 1) := by simp
              _ ≤ 2 * (k + 1) := Nat.mul_le_mul_right (k + 1) hbd_le
          let N_AZ : Finset V :=
            A.filter fun u => (∀ q ∈ Q₀, u ∉ D.bag q) ∧ ∃ w ∈ K_comp, u ∈ D.bag w
          have hNAZ_card : N_AZ.card ≤ 2 * (k + 1) := by
            convert hQ₀bound K_comp hKcomp_ne (Finset.subset_univ _)
              (hKcomp_disj.mono_right hQ₀Q) hKcomp_conn
          have hNBr_sub : N_Br ⊆ N_bd ∪ N_AZ := fun u hu => by
            obtain ⟨huBr, v, hvUc, hadj⟩ := Finset.mem_filter.mp hu
            obtain ⟨t_uv, huX, hvX⟩ := D.exists_adj_mem_bag hadj
            have htuv_Kcomp : t_uv ∈ K_comp :=
              hKc_sub_Kcomp (Finset.mem_filter.mpr ⟨Finset.mem_univ t_uv, v, hvUc, hvX⟩)
            by_cases huQ : ∃ q ∈ Q, u ∈ D.bag q
            · obtain ⟨q, hqQ, huXq⟩ := huQ
              let p := tpPath hT t_uv q
              let hit : Finset ℕ := (Finset.range (p.length + 1)).filter fun j => p.getVert j ∈ Q
              have hhit_ne : hit.Nonempty := ⟨p.length, Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by rw [Walk.getVert_length]; exact hqQ⟩⟩
              set j := hit.min' hhit_ne
              obtain ⟨hj_rng, hqj_Q⟩ := Finset.mem_filter.mp (hit.min'_mem hhit_ne)
              change p.getVert j ∈ Q at hqj_Q
              have hj_le : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_rng)
              have hj_pos : 0 < j := by
                by_contra h0
                rw [show j = 0 by omega, Walk.getVert_zero] at hqj_Q
                exact Finset.disjoint_left.mp hKcomp_disj htuv_Kcomp hqj_Q
              have hprev_notQ : ∀ i < j, p.getVert i ∉ Q := fun i hi hiQ => by
                have := hit.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hiQ⟩)
                omega
              have hw'_Kcomp : p.getVert (j - 1) ∈ K_comp := by
                have hreach_pref : ∀ m', (hm' : m' < j) →
                    (D.tree.induce (Q : Set I)ᶜ).Reachable
                      ⟨t_uv, Finset.disjoint_left.mp hKcomp_disj htuv_Kcomp⟩
                      ⟨p.getVert m', hprev_notQ m' hm'⟩ := by
                  intro m'; induction m' with
                  | zero =>
                    intro _
                    have heq : (⟨p.getVert 0, hprev_notQ 0 hj_pos⟩ : ↥((Q : Set I)ᶜ)) =
                        ⟨t_uv, Finset.disjoint_left.mp hKcomp_disj htuv_Kcomp⟩ :=
                      Subtype.ext (Walk.getVert_zero p)
                    rw [heq]
                  | succ m' ih' =>
                    intro hm'
                    exact (ih' (by omega)).trans
                      (Adj.reachable (Walk.adj_getVert_succ p (by omega)))
                obtain ⟨_, hreach0⟩ := (Finset.mem_filter.mp htuv_Kcomp).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_notQ (j - 1) (by omega),
                  hreach0.trans (hreach_pref (j - 1) (by omega))⟩
              have hadj_q'w' : D.tree.Adj (p.getVert j) (p.getVert (j - 1)) := by
                have := Walk.adj_getVert_succ p (i := j - 1) (by omega)
                rw [show j - 1 + 1 = j by omega] at this; exact this.symm
              have hq'_bd : p.getVert j ∈ bd :=
                Finset.mem_filter.mpr ⟨hqj_Q, p.getVert (j - 1), hw'_Kcomp, hadj_q'w'⟩
              have hu_Xq' : u ∈ D.bag (p.getVert j) :=
                ((preconnected_induce_of_forall_isPath_subset hT).mp (D.preconnected_bag u))
                  huX huXq (tpPath_isPath hT t_uv q) (p.getVert j) (Walk.getVert_mem_support p j)
              exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.getVert j, hq'_bd, hu_Xq'⟩)
            · push Not at huQ
              rw [hBr_eq] at huBr
              have huA : u ∈ A := by
                rcases Finset.mem_union.mp huBr with h1 | h2
                · exact h1
                · obtain ⟨q, hqQ, huXq⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp h2).2
                  exact False.elim (huQ q hqQ huXq)
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨huA, fun q hq => huQ q (hQ₀Q hq), t_uv, htuv_Kcomp, huX⟩)
          calc N_Br.card ≤ (N_bd ∪ N_AZ).card := Finset.card_le_card hNBr_sub
            _ ≤ N_bd.card + N_AZ.card := Finset.card_union_le _ _
            _ ≤ 2 * (k + 1) + 2 * (k + 1) := Nat.add_le_add hNbd_card hNAZ_card
            _ = 4 * (k + 1) := by ring
        · have hBr_eq : B_r = {hUne.choose} := ite_eq_right hB₀
          have hle1 : N_Br.card ≤ 1 :=
            (Finset.card_filter_le _ _).trans (by rw [hBr_eq, Finset.card_singleton])
          omega
      calc (A_c c).card ≤ (N_Br.biUnion fun u => G.neighborFinset u).card :=
            Finset.card_le_card hAc_sub
        _ ≤ ∑ u ∈ N_Br, (G.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ N_Br, Δ := Finset.sum_le_sum fun u _ => hdeg u
        _ = N_Br.card * Δ := by simp
        _ ≤ 4 * (k + 1) * Δ := Nat.mul_le_mul_right Δ hNBr_card
        _ = 4 * Δ * (k + 1) := by ring
    have hchild : ∀ c : Comp,
        ∃ (nc : ℕ) (Pc : (G.induce (U_c c : Set V)).TreePartition (Fin nc)) (rc : Fin nc),
          Pc.width ≤ W ∧ ∀ v : {v : V // v ∈ U_c c}, v.1 ∈ A_c c → v ∈ Pc.bag rc := fun c =>
      ih (U_c c) (A_c c) (hUc_ne c) (hUc_card c) (Finset.filter_subset _ _) (hAc_card c)
    let nc (c : Comp) : ℕ := (hchild c).choose
    let Pc (c : Comp) : (G.induce (U_c c : Set V)).TreePartition (Fin (nc c)) :=
      (hchild c).choose_spec.choose
    let rc (c : Comp) : Fin (nc c) := (hchild c).choose_spec.choose_spec.choose
    have hW_c : ∀ c, (Pc c).width ≤ W := fun c => (hchild c).choose_spec.choose_spec.choose_spec.1
    have hrootc : ∀ c, ∀ v : {v : V // v ∈ U_c c}, v.1 ∈ A_c c → v ∈ (Pc c).bag (rc c) :=
      fun c => (hchild c).choose_spec.choose_spec.choose_spec.2
    let I_new := Option (Σ c : Comp, Fin (nc c))
    let lift_c (c : Comp) : {v : V // v ∈ U_c c} → {v : V // v ∈ U} :=
      fun x => ⟨x.1, (Finset.mem_sdiff.mp (hUc_sub_rem c x.2)).1⟩
    let B_new : I_new → Finset {v : V // v ∈ U} := fun
      | none => Finset.univ.filter fun v => v.1 ∈ B_r
      | some ⟨c, i⟩ => ((Pc c).bag i).map
          ⟨lift_c c, fun x y h => Subtype.ext (congrArg (fun z : {v : V // v ∈ U} => z.1) h)⟩
    have hmem_some : ∀ {c : Comp} {i : Fin (nc c)} {v : {v : V // v ∈ U}},
        v ∈ B_new (some ⟨c, i⟩) ↔ ∃ hv : v.1 ∈ U_c c, ⟨v.1, hv⟩ ∈ (Pc c).bag i := by
      intro c i ⟨v, hvU⟩
      simp only [B_new, Finset.mem_map]
      exact ⟨fun ⟨⟨x, hx⟩, hxB, hxv⟩ => by
               have hxv' : x = v := congrArg (fun z : {v : V // v ∈ U} => z.1) hxv
               subst hxv'
               exact ⟨hx, hxB⟩,
             fun ⟨hv, hvB⟩ => ⟨⟨v, hv⟩, hvB, rfl⟩⟩
    let P_new : (G.induce (U : Set V)).TreePartition I_new :=
      { tree := glueTrees (fun c => (Pc c).tree) rc
        isTree := glueTrees_isTree (fun c => (Pc c).tree) rc (fun c => (Pc c).isTree)
        bag := B_new
        exists_mem_bag := fun ⟨v, hvU⟩ => by
          by_cases hvBr : v ∈ B_r
          · exact ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvBr⟩⟩
          · have hv_rem : v ∈ U_rem := Finset.mem_sdiff.mpr ⟨hvU, hvBr⟩
            let c : Comp := G_rem.connectedComponentMk ⟨v, hv_rem⟩
            have hv_Uc : v ∈ U_c c := Finset.mem_filter.mpr ⟨hv_rem, hv_rem, rfl⟩
            obtain ⟨i, hi⟩ := (Pc c).exists_mem_bag ⟨v, hv_Uc⟩
            exact ⟨some ⟨c, i⟩, hmem_some.mpr ⟨hv_Uc, hi⟩⟩
        pairwise_disjoint := fun a b hab => Finset.disjoint_left.mpr fun ⟨v, hvU⟩ hva hvb => by
          cases a with
          | none =>
            cases b with
            | none => exact hab rfl
            | some s =>
              rcases s with ⟨c, i⟩
              obtain ⟨hvUc, _⟩ := hmem_some.mp hvb
              exact (Finset.mem_sdiff.mp (hUc_sub_rem c hvUc)).2 (Finset.mem_filter.mp hva).2
          | some s₁ =>
            rcases s₁ with ⟨c₁, i₁⟩
            cases b with
            | none =>
              obtain ⟨hvUc, _⟩ := hmem_some.mp hva
              exact (Finset.mem_sdiff.mp (hUc_sub_rem c₁ hvUc)).2 (Finset.mem_filter.mp hvb).2
            | some s₂ =>
              rcases s₂ with ⟨c₂, i₂⟩
              obtain ⟨hv1, hi1⟩ := hmem_some.mp hva
              obtain ⟨hv2, hi2⟩ := hmem_some.mp hvb
              have hc_eq : c₁ = c₂ :=
                (Finset.mem_filter.mp hv1).2.choose_spec.symm.trans
                  (Finset.mem_filter.mp hv2).2.choose_spec
              subst hc_eq
              have hi_ne : i₁ ≠ i₂ := fun h => hab (by rw [h])
              exact Finset.disjoint_left.mp ((Pc c₁).pairwise_disjoint hi_ne) hi1 hi2
        adj_or_eq := fun ⟨u, huU⟩ ⟨v, hvU⟩ hadj a b hua hvb => by
          cases a with
          | none =>
            cases b with
            | none => exact Or.inl rfl
            | some s =>
              rcases s with ⟨c, i⟩
              obtain ⟨hvUc, hvi⟩ := hmem_some.mp hvb
              have hv_rc := hrootc c ⟨v, hvUc⟩
                (Finset.mem_filter.mpr ⟨hvUc, u, (Finset.mem_filter.mp hua).2, hadj⟩)
              have hi_eq : i = rc c := by
                by_contra hne
                exact Finset.disjoint_left.mp ((Pc c).pairwise_disjoint hne) hvi hv_rc
              exact Or.inr hi_eq
          | some s₁ =>
            rcases s₁ with ⟨c₁, i₁⟩
            cases b with
            | none =>
              obtain ⟨huUc, hui⟩ := hmem_some.mp hua
              have hu_rc := hrootc c₁ ⟨u, huUc⟩
                (Finset.mem_filter.mpr ⟨huUc, v, (Finset.mem_filter.mp hvb).2, hadj.symm⟩)
              have hi_eq : i₁ = rc c₁ := by
                by_contra hne
                exact Finset.disjoint_left.mp ((Pc c₁).pairwise_disjoint hne) hui hu_rc
              exact Or.inr hi_eq
            | some s₂ =>
              rcases s₂ with ⟨c₂, i₂⟩
              obtain ⟨hu1, hui1⟩ := hmem_some.mp hua
              obtain ⟨hv2, hvi2⟩ := hmem_some.mp hvb
              have hc_eq : c₁ = c₂ := by
                obtain ⟨hu_rem, hc1⟩ := (Finset.mem_filter.mp hu1).2
                obtain ⟨hv_rem, hc2⟩ := (Finset.mem_filter.mp hv2).2
                have hadj_rem : G_rem.Adj ⟨u, hu_rem⟩ ⟨v, hv_rem⟩ := hadj
                exact hc1.symm.trans ((ConnectedComponent.sound hadj_rem.reachable).trans hc2)
              subst hc_eq
              have hadj_c1 : (G.induce (U_c c₁ : Set V)).Adj ⟨u, hu1⟩ ⟨v, hv2⟩ := hadj
              rcases (Pc c₁).adj_or_eq hadj_c1 i₁ i₂ hui1 hvi2 with rfl | hadjT
              · exact Or.inl rfl
              · exact Or.inr ⟨rfl, hadjT⟩ }
    have : Fintype Comp := Fintype.ofFinite Comp
    have : Fintype I_new := Fintype.ofFinite I_new
    have hP_new_width : P_new.width ≤ W := P_new.width_le_iff.mpr fun idx => by
      cases idx with
      | none =>
        have hle : (B_new none).card ≤ B_r.card :=
          Finset.card_le_card_of_injOn Subtype.val (fun x hx => (Finset.mem_filter.mp hx).2)
            Subtype.val_injective.injOn
        exact hle.trans hBr_card
      | some s =>
        rcases s with ⟨c, i⟩
        change (B_new (some ⟨c, i⟩)).card ≤ W
        simp only [B_new, Finset.card_map]
        exact ((Pc c).card_bag_le i).trans (hW_c c)
    let e : I_new ≃ Fin (Fintype.card I_new) := Fintype.equivFin I_new
    refine ⟨Fintype.card I_new, P_new.reindex e, e none, by rw [width_reindex]; exact hP_new_width,
      fun v hvA => ?_⟩
    rw [reindex_bag, Equiv.symm_apply_apply]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_sub_Br hvA⟩

/-- Every finite simple graph `G` with maximum degree `G.maxDegree` and treewidth `G.treewidth`
satisfies `G.treePartitionWidth ≤ max 1 (8 * G.maxDegree * (G.treewidth + 1))`. -/
theorem treePartitionWidth_le_max_one_eight_mul_maxDegree_mul_treewidth_add_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.treePartitionWidth ≤ max 1 (8 * G.maxDegree * (G.treewidth + 1)) := by
  classical
  rw [treePartitionWidth_le_iff]
  by_cases hne : Nonempty V
  · by_cases hΔ0 : G.maxDegree = 0
    · have hno_adj : ∀ u v : V, ¬ G.Adj u v := fun u v hadj => by
        have hpos : 0 < G.degree u := by
          rw [← card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr hadj⟩
        have := G.degree_le_maxDegree u; omega
      let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      have hposV : 0 < Fintype.card V := Fintype.card_pos
      let T : SimpleGraph (Fin (Fintype.card V)) := SimpleGraph.fromRel fun a b =>
        (a.1 = 0 ∧ b.1 ≠ 0) ∨ (b.1 = 0 ∧ a.1 ≠ 0)
      have hT : T.IsTree := by
        let r0 : Fin (Fintype.card V) := ⟨0, hposV⟩
        have hadj_r0 : ∀ x, x ≠ r0 → T.Adj r0 x := fun x hx =>
          ⟨fun heq => hx heq.symm, Or.inl (Or.inl ⟨rfl, fun h => hx (Fin.ext h)⟩)⟩
        have hconn : T.Connected := Connected.mk fun a b => by
          have hto : ∀ x, T.Reachable x r0 := fun x => by
            by_cases hx : x = r0
            · rw [hx]
            · exact (hadj_r0 x hx).symm.reachable
          exact (hto a).trans (hto b).symm
        refine ⟨hconn, fun u p hp => ?_⟩
        have hedge_r0 : ∀ a b, T.Adj a b → a = r0 ∨ b = r0 := fun a b hab => by
          rcases hab.2 with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact Or.inl (Fin.ext h1)
          · exact Or.inr (Fin.ext h1)
          · exact Or.inr (Fin.ext h1)
          · exact Or.inl (Fin.ext h1)
        have hr0_mem : r0 ∈ p.support := by
          cases p with
          | nil => exact False.elim (hp.ne_nil rfl)
          | @cons _ b _ hab _ =>
            rcases hedge_r0 u b hab with rfl | rfl
            · exact Walk.start_mem_support _
            · exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
        set q := p.rotate r0 hr0_mem
        have hq : q.IsCycle := hp.rotate hr0_mem
        cases hq_eq : q with
        | nil => exact hq.ne_nil hq_eq
        | @cons _ b _ h1 q1 =>
          rw [hq_eq] at hq
          cases q1 with
          | nil => exact absurd hq.three_le_length (by simp)
          | @cons _ c _ h2 q2 =>
            have hc_eq : c = r0 := (hedge_r0 b c h2).resolve_left h1.ne'
            subst hc_eq
            have hq2_ne : 1 ≤ q2.length := by
              have := hq.three_le_length; simp only [Walk.length_cons] at this; omega
            have hnd := hq.support_nodup
            simp only [Walk.support_cons, List.tail_cons] at hnd
            cases q2 with
            | nil => simp at hq2_ne
            | @cons _ _ _ _ q3 =>
              simp only [Walk.support_cons] at hnd
              exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (Walk.end_mem_support q3)
      refine ⟨Fintype.card V,
        { tree := T
          isTree := hT
          bag := fun i => {e i}
          exists_mem_bag := fun v => ⟨e.symm v, by simp⟩
          pairwise_disjoint := fun i j hij =>
            Finset.disjoint_singleton.mpr (fun h => hij (e.injective h))
          adj_or_eq := fun u v hadj => False.elim (hno_adj u v hadj) },
        by rw [TreePartition.width_le_iff]; intro i; simp⟩
    · have hΔ : 1 ≤ G.maxDegree := by omega
      obtain ⟨nT, D, hD⟩ := exists_width_eq_treewidth (G := G)
      obtain ⟨r⟩ := D.isTree.connected.nonempty
      have hXcard : ∀ t : Fin nT, (D.bag t).card ≤ G.treewidth + 1 := fun t => by
        rw [← hD]; exact D.card_bag_le t
      have hdeg : ∀ v : V, (G.neighborFinset v).card ≤ G.maxDegree := fun v => by
        rw [card_neighborFinset_eq_degree]; exact G.degree_le_maxDegree v
      obtain ⟨n', P', _, hW', _⟩ := treePartition_induce_aux D hXcard hdeg hΔ r
        (Fintype.card V) Finset.univ ∅ Finset.univ_nonempty (by simp)
        (Finset.empty_subset _) (by simp)
      let eU : G ≃g G.induce (Finset.univ : Finset V) :=
        { toFun := fun v => ⟨v, Finset.mem_univ v⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      exact ⟨n', P'.comap eU.toHom eU.injective,
        (P'.width_comap_le eU.toHom eU.injective).trans (hW'.trans (le_max_right _ _))⟩
  · rw [not_nonempty_iff] at hne
    exact ⟨1, singleBag G, by rw [width_singleBag, Fintype.card_eq_zero]; omega⟩

/-- For every finite simple graph `G` with `1 ≤ G.maxDegree` and `1 ≤ G.treewidth`,
`G.treePartitionWidth ≤ 16 * G.maxDegree * G.treewidth`. -/
theorem treePartitionWidth_le_sixteen_mul_maxDegree_mul_treewidth [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 1 ≤ G.maxDegree) (htw : 1 ≤ G.treewidth) :
    G.treePartitionWidth ≤ 16 * G.maxDegree * G.treewidth := by
  have h := treePartitionWidth_le_max_one_eight_mul_maxDegree_mul_treewidth_add_one G
  have h1 : 1 ≤ 8 * G.maxDegree * (G.treewidth + 1) := by nlinarith
  rw [max_eq_right h1] at h
  have h2 : 8 * G.maxDegree * (G.treewidth + 1) ≤ 16 * G.maxDegree * G.treewidth := by nlinarith
  exact h.trans h2

end SimpleGraph
