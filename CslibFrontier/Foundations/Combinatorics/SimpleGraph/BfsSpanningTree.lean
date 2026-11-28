module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Breadth-First Search Spanning Trees and Diameter Comparison

Constructs a breadth-first search (BFS) spanning tree `T ≤ G` for any finite connected simple graph
`G : SimpleGraph V` and proves the classic two-sided diameter comparison
`G.diam ≤ T.diam ≤ 2 * G.diam` under standard Lean axioms.

## Main results

- `CslibFrontier.SimpleGraph.exists_bfs_spanning_tree`: every finite connected simple graph `G`
  admits a spanning tree `T ≤ G` with `G.diam ≤ T.diam ≤ 2 * G.diam`.
-/

public section

namespace CslibFrontier.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*}

/-- Breadth-first search spanning tree diameter theorem: every finite connected simple graph `G`
admits a spanning tree `T ≤ G` whose diameter satisfies `G.diam ≤ T.diam ≤ 2 * G.diam`.

Constructed from an arbitrary root `r : V` by selecting, for each `v ≠ r`, a parent `p(v)` with
`G.Adj v (p v)` and `G.dist r (p v) + 1 = G.dist r v`. -/
theorem exists_bfs_spanning_tree [Finite V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ G.diam ≤ T.diam ∧ T.diam ≤ 2 * G.diam := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨r⟩ := hG.nonempty
  have : Nonempty V := ⟨r⟩
  have hparent : ∀ v : V, v ≠ r → ∃ u : V, G.Adj v u ∧ G.dist r u + 1 = G.dist r v := by
    intro v hvr
    obtain ⟨w, hw⟩ := (hG r v).exists_walk_length_eq_dist
    have hrev_len : w.reverse.length = G.dist r v := (Walk.length_reverse w).trans hw
    cases hrev : w.reverse with
    | nil =>
      exact (hvr rfl).elim
    | @cons _ u _ huv q =>
      have hlen : q.length + 1 = G.dist r v := by
        rw [hrev, Walk.length_cons] at hrev_len; omega
      have hru_le : G.dist r u ≤ q.length :=
        (G.dist_le q.reverse).trans_eq (Walk.length_reverse q)
      have hrv_le : G.dist r v ≤ G.dist r u + 1 := by
        obtain ⟨p, hp⟩ := (hG r u).exists_walk_length_eq_dist
        exact (G.dist_le (p.append (Walk.cons huv.symm Walk.nil))).trans
          (by rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hp])
      exact ⟨u, huv, by omega⟩
  choose par hpar_adj hpar_dist using hparent
  let T : SimpleGraph V :=
    SimpleGraph.fromRel (fun v u ↦ ∃ h : v ≠ r, par v h = u)
  have hT_adj_iff : ∀ u v : V,
      T.Adj u v ↔ u ≠ v ∧ ((∃ h : u ≠ r, par u h = v) ∨ (∃ h : v ≠ r, par v h = u)) := by
    intro u v; rfl
  have hT_le : T ≤ G := by
    intro u v huv
    rcases (hT_adj_iff u v).mp huv with ⟨_, ⟨hu, rfl⟩ | ⟨hv, rfl⟩⟩
    · exact hpar_adj u hu
    · exact (hpar_adj v hv).symm
  have hT_dist_root : ∀ v : V, ∃ p : T.Walk r v, p.length = G.dist r v := by
    intro v
    suffices ∀ d (x : V), G.dist r x = d → ∃ p : T.Walk r x, p.length = d from
      this (G.dist r v) v rfl
    intro d
    induction d with
    | zero =>
      intro x hx
      have hxr : x = r := (G.dist_eq_zero_iff_eq_or_not_reachable.mp hx).resolve_right
        (not_not.mpr (hG r x)) |>.symm
      subst hxr; exact ⟨Walk.nil, rfl⟩
    | succ d ih =>
      intro x hx
      have hxr : x ≠ r := by
        rintro rfl; rw [G.dist_self] at hx; omega
      obtain ⟨p, hp⟩ := ih (par x hxr) (by have := hpar_dist x hxr; omega)
      have hadj : T.Adj (par x hxr) x :=
        (hT_adj_iff _ _).mpr ⟨(hpar_adj x hxr).ne.symm, Or.inr ⟨hxr, rfl⟩⟩
      exact ⟨p.append (Walk.cons hadj Walk.nil), by
        rw [Walk.length_append, Walk.length_cons, Walk.length_nil, hp]⟩
  have hT_conn : T.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨pu, _⟩ := hT_dist_root u
    obtain ⟨pv, _⟩ := hT_dist_root v
    exact ⟨pu.reverse.append pv⟩
  have hT_card_edges : T.edgeFinset.card + 1 ≤ Fintype.card V := by
    let f : {v : V // v ≠ r} → Sym2 V := fun v ↦ s(v.1, par v.1 v.2)
    have hsub : T.edgeFinset ⊆ (Finset.univ.image f) := by
      intro e he
      refine Sym2.ind (fun u v he' ↦ ?_) e he
      have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he'
      rcases (hT_adj_iff u v).mp huv with ⟨_, ⟨hu, rfl⟩ | ⟨hv, rfl⟩⟩
      · exact Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩
      · rw [Sym2.eq_swap]
        exact Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
    have hcard_le : T.edgeFinset.card ≤ Fintype.card {v : V // v ≠ r} :=
      (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans_eq Finset.card_univ
    have hsub_card : Fintype.card {v : V // v ≠ r} + 1 = Fintype.card V := by
      have h1 : (Finset.univ.erase r).card + 1 = Fintype.card V := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
        have := Fintype.card_pos_iff.mpr ⟨r⟩; omega
      have h2 : Fintype.card {v : V // v ≠ r} = (Finset.univ.erase r).card := by
        rw [← Finset.card_univ]
        exact Finset.card_bij (fun x _ ↦ x.1)
          (fun x _ ↦ Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).1⟩, Finset.mem_univ _, rfl⟩)
      omega
    omega
  have hT_tree : T.IsTree :=
    (SimpleGraph.isTree_iff_connected_and_card).mpr ⟨hT_conn, by
      have h1 := hT_conn.card_vert_le_card_edgeSet_add_one
      have h2 : Nat.card T.edgeSet = T.edgeFinset.card := by
        rw [← Set.ncard_coe_finset T.edgeFinset, T.coe_edgeFinset, Nat.card_coe_set_eq]
      rw [Nat.card_eq_fintype_card, h2] at h1
      rw [h2, Nat.card_eq_fintype_card]; omega⟩
  have hG_diam_le : G.diam ≤ T.diam := by
    have hed : G.ediam ≤ T.ediam := by
      rw [SimpleGraph.ediam_def, SimpleGraph.ediam_def]
      refine iSup_le fun p ↦
        le_trans (SimpleGraph.edist_anti hT_le) (le_iSup (fun q : V × V ↦ T.edist q.1 q.2) p)
    have hne_top : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT_conn
    exact ENat.toNat_le_toNat hed hne_top
  have hT_diam_le : T.diam ≤ 2 * G.diam := by
    have hed : T.ediam ≤ ((2 * G.diam : ℕ) : ℕ∞) := by
      rw [SimpleGraph.ediam_def]
      refine iSup_le fun ⟨u, v⟩ ↦ ?_
      rw [← (hT_conn u v).coe_dist_eq_edist]
      obtain ⟨pu, hpu⟩ := hT_dist_root u
      obtain ⟨pv, hpv⟩ := hT_dist_root v
      have hdist_uv : T.dist u v ≤ G.dist r u + G.dist r v := by
        have := T.dist_le (pu.reverse.append pv)
        rw [Walk.length_append, Walk.length_reverse, hpu, hpv] at this
        exact this
      have hru : G.dist r u ≤ G.diam :=
        G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hG)
      have hrv : G.dist r v ≤ G.diam :=
        G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hG)
      exact_mod_cast (show T.dist u v ≤ 2 * G.diam by omega)
    exact ENat.toNat_le_of_le_natCast hed
  exact ⟨T, hT_le, hT_tree, hG_diam_le, hT_diam_le⟩

end CslibFrontier.SimpleGraph
