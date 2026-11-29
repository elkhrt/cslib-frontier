module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Treewidth of Line Graphs and Complete Graph Line-Treewidth

This module defines finite loopless multigraphs, their line graphs, and integer-valued treewidth
and line-treewidth, and establishes:

* `FinMultigraph`, `FinMultigraph.toSimpleGraph`, `FinMultigraph.lineGraph`, `treewidthInt`,
  `lineTreewidthInt`.
* `lineTreewidthInt_bounds`: `tw(H) - 1 ≤ ltw(H) ≤ (tw(H) + 1) Δ(H) - 1` for every finite loopless
  multigraph `H`.
* `lineTreewidthInt_completeGraph`: the exact treewidth of the line graph of the complete graph
  `K_d` for every `d ≥ 1`.
* `lineTreewidthInt_completeGraph_real`: closed-form real expression for `(2 / d) * (ltw(K_d) + 1)`.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics.SimpleGraph

open Finset _root_.SimpleGraph

/-- An undirected finite loopless multigraph with vertex type `V` and edge type `E`. -/
structure FinMultigraph (V E : Type*) where
  /-- First endpoint of each edge. -/
  u : E → V
  /-- Second endpoint of each edge. -/
  v : E → V
  /-- The multigraph is loopless. -/
  loopless : ∀ e : E, u e ≠ v e

/-- The subtype of edges incident to vertex `x`. -/
abbrev FinMultigraph.Incident {V E : Type*} (G : FinMultigraph V E) (x : V) : Type _ :=
  {e : E // G.u e = x ∨ G.v e = x}

/-- An edge `e` is incident to its first endpoint `G.u e`. -/
@[expose] def FinMultigraph.incU {V E : Type*} (G : FinMultigraph V E) (e : E) :
    G.Incident (G.u e) :=
  ⟨e, Or.inl rfl⟩

/-- Degree of a vertex `x` in `G`. -/
@[expose] def FinMultigraph.deg {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (x : V) : ℕ :=
  Fintype.card (G.Incident x)

/-- Maximum degree `Δ(G)`. -/
@[expose] def FinMultigraph.maxDeg {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) : ℕ :=
  Finset.univ.sup fun x : V => G.deg x

/-- Complete graph `K_d` on `Fin d`. -/
@[expose] def FinMultigraph.completeGraph (d : ℕ) :
    FinMultigraph (Fin d) {p : Fin d × Fin d // p.1 < p.2} where
  u e := e.1.1
  v e := e.1.2
  loopless e := ne_of_lt e.2

private theorem card_completeGraph_edges (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 < p.2} = d.choose 2 := by
  have hcard : Fintype.card {p : Fin d × Fin d // p.1 < p.2} =
      ((Finset.offDiag (Finset.univ : Finset (Fin d))).filter
      (fun p : Fin d × Fin d => p.1 < p.2)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨ne_of_lt h, h⟩, fun h => h.2⟩
  rw [hcard]
  have hbij : ((Finset.offDiag (Finset.univ : Finset (Fin d))).filter
      (fun p : Fin d × Fin d => p.1 < p.2)).card =
      ((Finset.univ : Finset (Fin d)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin d)))
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩)
      (fun p₁ hp₁ p₂ hp₂ h => by
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) := h ▸ Finset.mem_insert_self p₁.1 _
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin d)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₁.2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h11 | h12 <;> rcases h2 with h21 | h22
        · exact absurd (h11.trans h21.symm) (ne_of_lt hp₁.2)
        · exact Prod.ext h11 h22
        · exfalso; have := lt_trans hp₁.2 (h21 ▸ h12 ▸ hp₂.2); exact lt_irrefl _ this
        · exact absurd (h12.trans h22.symm) (ne_of_lt hp₁.2))
      (fun s hs => by
        obtain ⟨_, hcard2⟩ := Finset.mem_powersetCard.mp hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), by simp [Finset.mem_offDiag, ne_of_lt hlt, hlt], rfl⟩
        · exact ⟨(b, a), by simp [Finset.mem_offDiag, ne_of_lt hgt, hgt], Finset.pair_comm b a⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Underlying simple graph, line graph, and integer-valued treewidth -/

/-- The underlying simple graph of a finite loopless multigraph `G`: two vertices are adjacent iff
some edge connects them. -/
@[expose] def FinMultigraph.toSimpleGraph {V E : Type*} (G : FinMultigraph V E)
    : SimpleGraph V where
  Adj x y := ∃ e : E, (G.u e = x ∧ G.v e = y) ∨ (G.u e = y ∧ G.v e = x)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨e, h1 | h2⟩
    · exact ⟨e, Or.inr h1⟩
    · exact ⟨e, Or.inl h2⟩⟩
  loopless := ⟨fun _ ⟨e, h⟩ => by
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact G.loopless e (hu.trans hv.symm)
    · exact G.loopless e (hv.trans hu.symm)⟩

/-- The line graph `L(G)` of a finite loopless multigraph `G`: vertices are edges `E`, and two
distinct edges are adjacent iff they share an endpoint. -/
@[expose] def FinMultigraph.lineGraph {V E : Type*} (G : FinMultigraph V E) : SimpleGraph E where
  Adj e₁ e₂ :=
    e₁ ≠ e₂ ∧ (G.u e₁ = G.u e₂ ∨ G.u e₁ = G.v e₂ ∨ G.v e₁ = G.u e₂ ∨ G.v e₁ = G.v e₂)
  symm := ⟨fun _ _ => by
    rintro ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr (Or.inr h.symm))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Textbook integer-valued treewidth (`-1` on empty vertex types, `G.treewidth : ℤ` otherwise). -/
@[expose] noncomputable def treewidthInt {V : Type*} (G : SimpleGraph V) : ℤ :=
  @ite ℤ (IsEmpty V) (Classical.dec _) (-1) (G.treewidth : ℤ)

/-- Textbook integer-valued line-treewidth `ltw(G) = tw(L(G))` (`-1` when `E` is empty). -/
@[expose] noncomputable def lineTreewidthInt {V E : Type*} (G : FinMultigraph V E) : ℤ :=
  treewidthInt G.lineGraph

/-- All edges incident to a fixed vertex `x` form a clique in `G.lineGraph`. -/
theorem incident_isClique_lineGraph {V E : Type*} [DecidableEq V] [Fintype E]
    (G : FinMultigraph V E) (x : V) :
    G.lineGraph.IsClique
      ((Finset.univ.filter fun e : E => G.u e = x ∨ G.v e = x : Finset E) : Set E) := by
  intro e₁ he₁ e₂ he₂ hne
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  refine ⟨hne, ?_⟩
  rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
  · exact Or.inl (h1.trans h2.symm)
  · exact Or.inr (Or.inl (h1.trans h2.symm))
  · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
  · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))

/-! ### General comparison between treewidth and line-treewidth -/

private theorem treewidth_le_lineGraph_add_one {V E : Type*} [Finite V] [Finite E]
    (H : FinMultigraph V E) :
    H.toSimpleGraph.treewidth ≤ H.lineGraph.treewidth + 1 := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype E := Fintype.ofFinite E
  classical
  obtain ⟨N, R, hRw⟩ :=
    (SimpleGraph.treewidth_le_iff_exists_rooted (G := H.lineGraph)).mp le_rfl
  let S : Finset V := Finset.univ.filter fun v : V => ∀ e : E, H.u e ≠ v
  let eS : {v : V // v ∈ S} ≃ Fin S.card :=
    (Fintype.equivFin {v : V // v ∈ S}).trans (finCongr (Fintype.card_coe S))
  have hbagV : ∀ v : V, ∃ t : Fin (N + 1),
      (Finset.univ.filter fun e : E => H.u e = v ∨ H.v e = v) ⊆ R.bag t := fun v =>
    R.exists_subset_bag_of_isClique (incident_isClique_lineGraph H v)
  choose tV htV using hbagV
  let M := N + S.card
  let parent' : Fin (M + 1) → Fin (M + 1) := fun i =>
    if hi : i.1 < N + 1 then
      ⟨(R.parent ⟨i.1, hi⟩).1, Nat.lt_of_lt_of_le (R.parent ⟨i.1, hi⟩).2 (by omega)⟩
    else
      let v := (eS.symm ⟨i.1 - (N + 1), by omega⟩).1
      ⟨(tV v).1, Nat.lt_of_lt_of_le (tV v).2 (by omega)⟩
  let bag' : Fin (M + 1) → Finset V := fun i =>
    if hi : i.1 < N + 1 then
      (R.bag ⟨i.1, hi⟩).image H.u
    else
      let v := (eS.symm ⟨i.1 - (N + 1), by omega⟩).1
      insert v ((R.bag (tV v)).image H.u)
  have hparent0 : parent' 0 = 0 := by
    apply Fin.ext
    simp only [parent', Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]
    exact congrArg Fin.val R.parent_zero
  have hparent_lt : ∀ i : Fin (M + 1), i ≠ 0 → parent' i < i := by
    intro i hi
    by_cases hlt : i.1 < N + 1
    · simp only [parent', hlt, ↓reduceDIte]
      have hne0 : (⟨i.1, hlt⟩ : Fin (N + 1)) ≠ 0 := fun h => by
        have hv : i.1 = 0 := congrArg Fin.val h
        exact hi (Fin.ext hv)
      exact R.parent_lt ⟨i.1, hlt⟩ hne0
    · simp only [parent', hlt, ↓reduceDIte]
      have htv := (tV (eS.symm ⟨i.1 - (N + 1), by omega⟩).1).2
      change (tV _).1 < i.1
      omega
  have hex_mem : ∀ v : V, ∃ i : Fin (M + 1), v ∈ bag' i := by
    intro v
    by_cases hv : v ∈ S
    · let j := eS ⟨v, hv⟩
      refine ⟨⟨N + 1 + j.1, by omega⟩, ?_⟩
      have hnot : ¬ N + 1 + j.1 < N + 1 := by omega
      simp only [bag', hnot, ↓reduceDIte]
      have hfin : (⟨N + 1 + j.1 - (N + 1), by omega⟩ : Fin S.card) = j := Fin.ext (by simp)
      rw [hfin, Equiv.symm_apply_apply]
      exact Finset.mem_insert_self v _
    · have hex : ∃ e : E, H.u e = v := by
        by_contra hall
        push Not at hall
        exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hall⟩)
      rcases hex with ⟨e, rfl⟩
      obtain ⟨i, hi⟩ := R.exists_mem_bag e
      refine ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩, ?_⟩
      simp only [bag', i.2, ↓reduceDIte, Finset.mem_image]
      exact ⟨e, hi, rfl⟩
  have hex_adj : ∀ ⦃x y : V⦄, H.toSimpleGraph.Adj x y →
      ∃ i : Fin (M + 1), x ∈ bag' i ∧ y ∈ bag' i := by
    intro x y hadj
    rcases hadj with ⟨e, ⟨hux, hvy⟩ | ⟨huy, hvx⟩⟩
    · subst hux; subst hvy
      by_cases hv : H.v e ∈ S
      · let j := eS ⟨H.v e, hv⟩
        refine ⟨⟨N + 1 + j.1, by omega⟩, ?_, ?_⟩
        · have hnot : ¬ N + 1 + j.1 < N + 1 := by omega
          simp only [bag', hnot, ↓reduceDIte]
          have hfin : (⟨N + 1 + j.1 - (N + 1), by omega⟩ : Fin S.card) = j := Fin.ext (by simp)
          rw [hfin, Equiv.symm_apply_apply]
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, ?_, rfl⟩)
          exact htV (H.v e) (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩)
        · have hnot : ¬ N + 1 + j.1 < N + 1 := by omega
          simp only [bag', hnot, ↓reduceDIte]
          have hfin : (⟨N + 1 + j.1 - (N + 1), by omega⟩ : Fin S.card) = j := Fin.ext (by simp)
          rw [hfin, Equiv.symm_apply_apply]
          exact Finset.mem_insert_self _ _
      · have hex : ∃ e' : E, H.u e' = H.v e := by
          by_contra hall; push Not at hall
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        rcases hex with ⟨e', he'⟩
        have hne : e ≠ e' := fun h => H.loopless e (he'.symm.trans (by rw [h])).symm
        have hLadj : H.lineGraph.Adj e e' := ⟨hne, Or.inr (Or.inr (Or.inl he'.symm))⟩
        obtain ⟨i, hi1, hi2⟩ := R.exists_adj_mem_bag hLadj
        refine ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩, ?_, ?_⟩
        · simp only [bag', i.2, ↓reduceDIte, Finset.mem_image]; exact ⟨e, hi1, rfl⟩
        · simp only [bag', i.2, ↓reduceDIte, Finset.mem_image]; exact ⟨e', hi2, he'⟩
    · subst huy; subst hvx
      by_cases hv : H.v e ∈ S
      · let j := eS ⟨H.v e, hv⟩
        refine ⟨⟨N + 1 + j.1, by omega⟩, ?_, ?_⟩
        · have hnot : ¬ N + 1 + j.1 < N + 1 := by omega
          simp only [bag', hnot, ↓reduceDIte]
          have hfin : (⟨N + 1 + j.1 - (N + 1), by omega⟩ : Fin S.card) = j := Fin.ext (by simp)
          rw [hfin, Equiv.symm_apply_apply]
          exact Finset.mem_insert_self _ _
        · have hnot : ¬ N + 1 + j.1 < N + 1 := by omega
          simp only [bag', hnot, ↓reduceDIte]
          have hfin : (⟨N + 1 + j.1 - (N + 1), by omega⟩ : Fin S.card) = j := Fin.ext (by simp)
          rw [hfin, Equiv.symm_apply_apply]
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, ?_, rfl⟩)
          exact htV (H.v e) (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩)
      · have hex : ∃ e' : E, H.u e' = H.v e := by
          by_contra hall; push Not at hall
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        rcases hex with ⟨e', he'⟩
        have hne : e ≠ e' := fun h => H.loopless e (he'.symm.trans (by rw [h])).symm
        have hLadj : H.lineGraph.Adj e e' := ⟨hne, Or.inr (Or.inr (Or.inl he'.symm))⟩
        obtain ⟨i, hi1, hi2⟩ := R.exists_adj_mem_bag hLadj
        refine ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩, ?_, ?_⟩
        · simp only [bag', i.2, ↓reduceDIte, Finset.mem_image]; exact ⟨e', hi2, he'⟩
        · simp only [bag', i.2, ↓reduceDIte, Finset.mem_image]; exact ⟨e, hi1, rfl⟩
  have htop_uniq : ∀ (w : V) (i j : Fin (M + 1)),
      w ∈ bag' i → (i = 0 ∨ w ∉ bag' (parent' i)) →
      w ∈ bag' j → (j = 0 ∨ w ∉ bag' (parent' j)) → i = j := by
    intro w i j hi hit hj hjt
    by_cases hw : w ∈ S
    · have hSmem : ∀ a : Fin (M + 1), w ∈ bag' a → a.1 = N + 1 + (eS ⟨w, hw⟩).1 := by
        intro a ha
        by_cases hlt : a.1 < N + 1
        · simp only [bag', hlt, ↓reduceDIte, Finset.mem_image] at ha
          rcases ha with ⟨e, _, hew⟩
          exact absurd hew ((Finset.mem_filter.mp hw).2 e)
        · simp only [bag', hlt, ↓reduceDIte, Finset.mem_insert, Finset.mem_image] at ha
          rcases ha with hEq | ⟨e, _, hew⟩
          · have hsub : (eS.symm ⟨a.1 - (N + 1), by omega⟩) = ⟨w, hw⟩ := Subtype.ext hEq.symm
            have hidx : (⟨a.1 - (N + 1), by omega⟩ : Fin S.card) = eS ⟨w, hw⟩ :=
              (Equiv.symm_apply_eq eS).mp hsub
            have hval := congrArg Fin.val hidx
            dsimp only at hval
            omega
          · exact absurd hew ((Finset.mem_filter.mp hw).2 e)
      exact Fin.ext ((hSmem i hi).trans (hSmem j hj).symm)
    · have hlt_of_top : ∀ a : Fin (M + 1),
          w ∈ bag' a → (a = 0 ∨ w ∉ bag' (parent' a)) → a.1 < N + 1 := by
        intro a ha hat
        by_contra hge
        simp only [bag', hge, ↓reduceDIte, Finset.mem_insert] at ha
        rcases ha with rfl | hmem
        · exact hw (eS.symm ⟨a.1 - (N + 1), by omega⟩).2
        · rcases hat with rfl | hnot
          · exact hge (Nat.zero_lt_succ N)
          · apply hnot
            simp only [parent', bag', hge, ↓reduceDIte, Fin.is_lt]
            exact hmem
      have hiN : i.1 < N + 1 := hlt_of_top i hi hit
      have hjN : j.1 < N + 1 := hlt_of_top j hj hjt
      simp only [bag', hiN, ↓reduceDIte, Finset.mem_image] at hi
      simp only [bag', hjN, ↓reduceDIte, Finset.mem_image] at hj
      rcases hi with ⟨e₁, he₁, hwu₁⟩
      rcases hj with ⟨e₂, he₂, hwu₂⟩
      have hit' : (⟨i.1, hiN⟩ : Fin (N + 1)) = 0 ∨ e₁ ∉ R.bag (R.parent ⟨i.1, hiN⟩) := by
        rcases hit with rfl | hnot
        · exact Or.inl rfl
        · refine Or.inr fun hmem => hnot ?_
          simp only [parent', bag', hiN, ↓reduceDIte, Fin.is_lt, Finset.mem_image]
          exact ⟨e₁, hmem, hwu₁⟩
      have hjt' : (⟨j.1, hjN⟩ : Fin (N + 1)) = 0 ∨ e₂ ∉ R.bag (R.parent ⟨j.1, hjN⟩) := by
        rcases hjt with rfl | hnot
        · exact Or.inl rfl
        · refine Or.inr fun hmem => hnot ?_
          simp only [parent', bag', hjN, ↓reduceDIte, Fin.is_lt, Finset.mem_image]
          exact ⟨e₂, hmem, hwu₂⟩
      have htop₁ : (⟨i.1, hiN⟩ : Fin (N + 1)) = R.top e₁ :=
        R.isTop_iff.mp (R.isTop_iff_mem.mpr ⟨he₁, hit'⟩)
      have htop₂ : (⟨j.1, hjN⟩ : Fin (N + 1)) = R.top e₂ :=
        R.isTop_iff.mp (R.isTop_iff_mem.mpr ⟨he₂, hjt'⟩)
      by_cases heq : e₁ = e₂
      · subst heq
        have hv : i.1 = j.1 := congrArg (Fin.val (n := N + 1)) (htop₁.trans htop₂.symm)
        exact Fin.ext hv
      · have hLadj : H.lineGraph.Adj e₁ e₂ := ⟨heq, Or.inl (hwu₁.trans hwu₂.symm)⟩
        rcases le_total (R.top e₁) (R.top e₂) with hle | hle
        · have he₁_in_j : e₁ ∈ R.bag (R.top e₂) := R.mem_bag_top_of_adj hLadj.symm hle
          rcases eq_or_lt_of_le hle with hEq | hlt
          · have hv : i.1 = j.1 :=
              congrArg (Fin.val (n := N + 1)) ((htop₁.trans hEq).trans htop₂.symm)
            exact Fin.ext hv
          · exfalso
            obtain ⟨a, ha⟩ := R.exists_iterate_eq_top he₁_in_j
            cases a with
            | zero =>
              simp only [Function.iterate_zero, id_eq] at ha
              exact ne_of_lt hlt ha.symm
            | succ a =>
              have hp1 : e₁ ∈ R.bag (R.parent (R.top e₂)) := by
                have := R.mem_bag_parent_iterate he₁_in_j ha (show 1 ≤ a + 1 by omega)
                simpa using this
              rw [← htop₂] at hp1
              rcases hjt with rfl | hnot
              · have h0 : (⟨(0 : Fin (M + 1)).1, hjN⟩ : Fin (N + 1)) = 0 := rfl
                rw [h0] at htop₂
                have : R.top e₁ < 0 := htop₂ ▸ hlt
                exact (Fin.not_lt_zero _ this).elim
              · apply hnot
                simp only [parent', bag', hjN, ↓reduceDIte, Fin.is_lt, Finset.mem_image]
                exact ⟨e₁, hp1, hwu₁⟩
        · have he₂_in_i : e₂ ∈ R.bag (R.top e₁) := R.mem_bag_top_of_adj hLadj hle
          rcases eq_or_lt_of_le hle with hEq | hlt
          · have hv : i.1 = j.1 :=
              congrArg (Fin.val (n := N + 1)) ((htop₁.trans hEq.symm).trans htop₂.symm)
            exact Fin.ext hv
          · exfalso
            obtain ⟨a, ha⟩ := R.exists_iterate_eq_top he₂_in_i
            cases a with
            | zero =>
              simp only [Function.iterate_zero, id_eq] at ha
              exact ne_of_lt hlt ha.symm
            | succ a =>
              have hp1 : e₂ ∈ R.bag (R.parent (R.top e₁)) := by
                have := R.mem_bag_parent_iterate he₂_in_i ha (show 1 ≤ a + 1 by omega)
                simpa using this
              rw [← htop₁] at hp1
              rcases hit with rfl | hnot
              · have h0 : (⟨(0 : Fin (M + 1)).1, hiN⟩ : Fin (N + 1)) = 0 := rfl
                rw [h0] at htop₁
                have : R.top e₂ < 0 := htop₁ ▸ hlt
                exact (Fin.not_lt_zero _ this).elim
              · apply hnot
                simp only [parent', bag', hiN, ↓reduceDIte, Fin.is_lt, Finset.mem_image]
                exact ⟨e₂, hp1, hwu₂⟩
  let R' : H.toSimpleGraph.RootedTreeDecomposition M :=
    { parent := parent'
      parent_zero := hparent0
      parent_lt := hparent_lt
      bag := bag'
      exists_mem_bag := hex_mem
      exists_adj_mem_bag := hex_adj
      top_unique := htop_uniq }
  refine (SimpleGraph.treewidth_le_iff_exists_rooted (G := H.toSimpleGraph)).mpr ⟨M, R', ?_⟩
  rw [RootedTreeDecomposition.width_le_iff]
  intro i
  dsimp only [R', bag']
  split_ifs with hi
  · exact Finset.card_image_le.trans ((R.card_bag_le ⟨i.1, hi⟩).trans (by omega))
  · refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_image_le (f := H.u) (s :=
      R.bag (tV (eS.symm ⟨i.1 - (N + 1), by omega⟩).1))
    have h2 := R.card_bag_le (tV (eS.symm ⟨i.1 - (N + 1), by omega⟩).1)
    omega

private theorem lineGraph_treewidth_le_mul_maxDeg {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E]
    (H : FinMultigraph V E) [Nonempty E] :
    H.lineGraph.treewidth ≤ (H.toSimpleGraph.treewidth + 1) * H.maxDeg - 1 := by
  classical
  obtain ⟨N, R, hRw⟩ :=
    (SimpleGraph.treewidth_le_iff_exists_rooted (G := H.toSimpleGraph)).mp le_rfl
  let bag' : Fin (N + 1) → Finset E := fun i =>
    Finset.univ.filter fun e : E => H.u e ∈ R.bag i ∨ H.v e ∈ R.bag i
  have htop_uniq : ∀ (e : E) (i j : Fin (N + 1)),
      e ∈ bag' i → (i = 0 ∨ e ∉ bag' (R.parent i)) →
      e ∈ bag' j → (j = 0 ∨ e ∉ bag' (R.parent j)) → i = j := by
    intro e i j hi hit hj hjt
    have hadj : H.toSimpleGraph.Adj (H.u e) (H.v e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
    have htop_eq : ∀ a : Fin (N + 1), e ∈ bag' a → (a = 0 ∨ e ∉ bag' (R.parent a)) →
        a = min (R.top (H.u e)) (R.top (H.v e)) := by
      intro a ha hat
      simp only [bag', Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have hnotP : a = 0 ∨ (H.u e ∉ R.bag (R.parent a) ∧ H.v e ∉ R.bag (R.parent a)) := by
        rcases hat with rfl | hnot
        · exact Or.inl rfl
        · exact Or.inr ⟨fun hu => hnot (by simp [bag', hu]), fun hv => hnot (by simp [bag', hv])⟩
      have ha_eq : a = R.top (H.u e) ∨ a = R.top (H.v e) := by
        rcases ha with hu | hv
        · exact Or.inl (R.isTop_iff.mp (R.isTop_iff_mem.mpr ⟨hu, hnotP.imp_right And.left⟩))
        · exact Or.inr (R.isTop_iff.mp (R.isTop_iff_mem.mpr ⟨hv, hnotP.imp_right And.right⟩))
      rcases le_total (R.top (H.u e)) (R.top (H.v e)) with hle | hle
      · rw [min_eq_left hle]
        rcases ha_eq with rfl | rfl
        · rfl
        · rcases eq_or_lt_of_le hle with hEq | hlt
          · exact hEq.symm
          · exfalso
            have hu_in : H.u e ∈ R.bag (R.top (H.v e)) := R.mem_bag_top_of_adj hadj.symm hle
            obtain ⟨k, hk⟩ := R.exists_iterate_eq_top hu_in
            cases k with
            | zero =>
              simp only [Function.iterate_zero, id_eq] at hk
              exact ne_of_lt hlt hk.symm
            | succ k =>
              have hp1 : H.u e ∈ R.bag (R.parent (R.top (H.v e))) := by
                have := R.mem_bag_parent_iterate hu_in hk (show 1 ≤ k + 1 by omega)
                simpa using this
              rcases hnotP with h0 | ⟨hnu, _⟩
              · rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
              · exact hnu hp1
      · rw [min_eq_right hle]
        rcases ha_eq with rfl | rfl
        · rcases eq_or_lt_of_le hle with hEq | hlt
          · exact hEq.symm
          · exfalso
            have hv_in : H.v e ∈ R.bag (R.top (H.u e)) := R.mem_bag_top_of_adj hadj hle
            obtain ⟨k, hk⟩ := R.exists_iterate_eq_top hv_in
            cases k with
            | zero =>
              simp only [Function.iterate_zero, id_eq] at hk
              exact ne_of_lt hlt hk.symm
            | succ k =>
              have hp1 : H.v e ∈ R.bag (R.parent (R.top (H.u e))) := by
                have := R.mem_bag_parent_iterate hv_in hk (show 1 ≤ k + 1 by omega)
                simpa using this
              rcases hnotP with h0 | ⟨_, hnv⟩
              · rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
              · exact hnv hp1
        · rfl
    exact (htop_eq i hi hit).trans (htop_eq j hj hjt).symm
  let R' : H.lineGraph.RootedTreeDecomposition N :=
    { parent := R.parent
      parent_zero := R.parent_zero
      parent_lt := R.parent_lt
      bag := bag'
      exists_mem_bag := fun e =>
        let ⟨i, hi⟩ := R.exists_mem_bag (H.u e)
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hi⟩⟩
      exists_adj_mem_bag := fun e₁ e₂ ⟨_, h⟩ => by
        rcases h with h | h | h | h
        · obtain ⟨i, hi⟩ := R.exists_mem_bag (H.u e₁)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (h ▸ hi)⟩⟩
        · obtain ⟨i, hi⟩ := R.exists_mem_bag (H.u e₁)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (h ▸ hi)⟩⟩
        · obtain ⟨i, hi⟩ := R.exists_mem_bag (H.v e₁)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (h ▸ hi)⟩⟩
        · obtain ⟨i, hi⟩ := R.exists_mem_bag (H.v e₁)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (h ▸ hi)⟩⟩
      top_unique := htop_uniq }
  refine (SimpleGraph.treewidth_le_iff_exists_rooted (G := H.lineGraph)).mpr ⟨N, R', ?_⟩
  rw [RootedTreeDecomposition.width_le_iff]
  intro i
  have hmax1 : 1 ≤ H.maxDeg := by
    obtain ⟨e0⟩ := ‹Nonempty E›
    have hdeg1 : 1 ≤ H.deg (H.u e0) := by
      have : Nonempty (H.Incident (H.u e0)) := ⟨H.incU e0⟩
      exact Fintype.card_pos
    exact hdeg1.trans (Finset.le_sup (f := fun x : V => H.deg x) (Finset.mem_univ (H.u e0)))
  have hprod1 : 1 ≤ (H.toSimpleGraph.treewidth + 1) * H.maxDeg :=
    Nat.mul_pos (Nat.succ_pos _) hmax1
  have hsub : bag' i ⊆ (R.bag i).biUnion fun x : V =>
      Finset.univ.filter fun e : E => H.u e = x ∨ H.v e = x := by
    intro e he
    simp only [bag', Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [Finset.mem_biUnion]
    rcases he with hu | hv
    · exact ⟨H.u e, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩
    · exact ⟨H.v e, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr rfl⟩⟩
  have hcard : (bag' i).card ≤ (R.bag i).card * H.maxDeg := by
    calc (bag' i).card
        ≤ ((R.bag i).biUnion fun x : V =>
            Finset.univ.filter fun e : E => H.u e = x ∨ H.v e = x).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ R.bag i, (Finset.univ.filter fun e : E => H.u e = x ∨ H.v e = x).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ R.bag i, H.maxDeg := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hEq : (Finset.univ.filter fun e : E => H.u e = x ∨ H.v e = x).card = H.deg x := by
            rw [FinMultigraph.deg, Fintype.card_subtype]
          rw [hEq]
          exact Finset.le_sup (f := fun y : V => H.deg y) (Finset.mem_univ x)
      _ = (R.bag i).card * H.maxDeg := by simp
  have hbag_le : (R.bag i).card ≤ H.toSimpleGraph.treewidth + 1 :=
    (R.card_bag_le i).trans (Nat.add_le_add_right hRw 1)
  have h1 : (bag' i).card ≤ (H.toSimpleGraph.treewidth + 1) * H.maxDeg :=
    hcard.trans (Nat.mul_le_mul_right H.maxDeg hbag_le)
  change (bag' i).card ≤ (H.toSimpleGraph.treewidth + 1) * H.maxDeg - 1 + 1
  omega

/-- For every finite loopless multigraph `H`,
`tw(H) - 1 ≤ ltw(H) ≤ (tw(H) + 1) Δ(H) - 1`. -/
theorem lineTreewidthInt_bounds {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : FinMultigraph V E) :
    treewidthInt H.toSimpleGraph - 1 ≤ lineTreewidthInt H ∧
      lineTreewidthInt H ≤ (treewidthInt H.toSimpleGraph + 1) * (H.maxDeg : ℤ) - 1 := by
  classical
  by_cases hE : IsEmpty E
  · have hmax0 : H.maxDeg = 0 := by
      unfold FinMultigraph.maxDeg
      refine Nat.le_zero.mp (Finset.sup_le fun x _ => ?_)
      have hIncE : IsEmpty (H.Incident x) := ⟨fun e => hE.elim e.1⟩
      simp [FinMultigraph.deg]
    have hltw : lineTreewidthInt H = -1 := by simp [lineTreewidthInt, treewidthInt, hE]
    by_cases hV : IsEmpty V
    · have htw : treewidthInt H.toSimpleGraph = -1 := by simp [treewidthInt, hV]
      rw [hltw, htw, hmax0]; omega
    · have hbot : H.toSimpleGraph = ⊥ := by
        ext x y; simp only [FinMultigraph.toSimpleGraph, bot_adj, iff_false]
        rintro ⟨e, _⟩; exact hE.elim e
      have htw : treewidthInt H.toSimpleGraph = 0 := by
        simp [treewidthInt, hV, hbot, SimpleGraph.treewidth_bot]
      rw [hltw, htw, hmax0]; omega
  · have : Nonempty E := not_isEmpty_iff.mp hE
    obtain ⟨e0⟩ := ‹Nonempty E›
    have hV : ¬ IsEmpty V := not_isEmpty_iff.mpr ⟨H.u e0⟩
    have hltw : lineTreewidthInt H = (H.lineGraph.treewidth : ℤ) := by
      simp [lineTreewidthInt, treewidthInt]
    have htw : treewidthInt H.toSimpleGraph = (H.toSimpleGraph.treewidth : ℤ) := by
      simp [treewidthInt, hV]
    rw [hltw, htw]
    have hlow := treewidth_le_lineGraph_add_one H
    have hhigh := lineGraph_treewidth_le_mul_maxDeg H
    have hmax1 : 1 ≤ H.maxDeg := by
      have : Nonempty (H.Incident (H.u e0)) := ⟨H.incU e0⟩
      have hdeg1 : 1 ≤ H.deg (H.u e0) := Fintype.card_pos
      exact hdeg1.trans (Finset.le_sup (f := fun x : V => H.deg x) (Finset.mem_univ (H.u e0)))
    have hprod1 : 1 ≤ (H.toSimpleGraph.treewidth + 1) * H.maxDeg :=
      Nat.mul_pos (Nat.succ_pos _) hmax1
    zify [hprod1] at hhigh
    constructor <;> omega

/-! ### Exact line-treewidth of complete graphs `K_d` -/

/-- Upper bound for `ltw(K_d)` (`d ≥ 2`): path decomposition with bag `B_i = {(u, v) | u ≤ i ≤ v}`
has width at most `(d - 1) ^ 2 / 4 + d - 2`. -/
private theorem lineGraph_completeGraph_treewidth_le (d : ℕ) (hd : 2 ≤ d) :
    (FinMultigraph.completeGraph d).lineGraph.treewidth ≤ (d - 1) ^ 2 / 4 + d - 2 := by
  classical
  let E := {p : Fin d × Fin d // p.1 < p.2}
  let bag : Fin d → Finset E := fun i =>
    Finset.univ.filter fun e : E => e.1.1 ≤ i ∧ i ≤ e.1.2
  have hd1 : 0 < d := by omega
  let R : (FinMultigraph.completeGraph d).lineGraph.RootedTreeDecomposition (d - 1) :=
    { parent := fun i => ⟨i.1 - 1, by have := i.2; omega⟩
      parent_zero := Fin.ext rfl
      parent_lt := fun i hi => by
        have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        change i.1 - 1 < i.1; omega
      bag := fun i => bag ⟨i.1, by have := i.2; omega⟩
      exists_mem_bag := fun e =>
        ⟨⟨e.1.1.1, by have := e.2; have := e.1.2.2; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, le_rfl, e.2.le⟩⟩
      exists_adj_mem_bag := fun e₁ e₂ ⟨_, h⟩ => by
        have hmem_of : ∀ (x : Fin d) (e : E),
            e.1.1 = x ∨ e.1.2 = x → e ∈ bag x := fun x e hx => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
          rcases hx with rfl | rfl
          · exact ⟨le_rfl, e.2.le⟩
          · exact ⟨e.2.le, le_rfl⟩
        have hcl : ∀ x : Fin d, (e₁.1.1 = x ∨ e₁.1.2 = x) → (e₂.1.1 = x ∨ e₂.1.2 = x) →
            ∃ i : Fin (d - 1 + 1), e₁ ∈ bag ⟨i.1, by omega⟩ ∧ e₂ ∈ bag ⟨i.1, by omega⟩ :=
          fun x h1 h2 =>
            ⟨⟨x.1, by have := x.2; omega⟩, hmem_of x e₁ h1, hmem_of x e₂ h2⟩
        rcases h with h | h | h | h
        · exact hcl e₁.1.1 (Or.inl rfl) (Or.inl h.symm)
        · exact hcl e₁.1.1 (Or.inl rfl) (Or.inr h.symm)
        · exact hcl e₁.1.2 (Or.inr rfl) (Or.inl h.symm)
        · exact hcl e₁.1.2 (Or.inr rfl) (Or.inr h.symm)
      top_unique := fun e i j hi hit hj hjt => by
        simp only [bag, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        have htop_eq : ∀ a : Fin (d - 1 + 1),
            (e.1.1 ≤ ⟨a.1, by omega⟩ ∧ ⟨a.1, by omega⟩ ≤ e.1.2) →
            (a = 0 ∨ e ∉ bag ⟨a.1 - 1, by omega⟩) → a.1 = e.1.1.1 := by
          intro a ha hat
          have hle1 : e.1.1.1 ≤ a.1 := ha.1
          have hle2 : a.1 ≤ e.1.2.1 := ha.2
          rcases hat with rfl | hnot
          · dsimp only [Fin.val_zero] at hle1 ⊢; omega
          · by_contra hne
            have hlt : e.1.1.1 < a.1 := lt_of_le_of_ne hle1 (Ne.symm hne)
            apply hnot
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_, ?_⟩
            · change e.1.1.1 ≤ a.1 - 1; omega
            · change a.1 - 1 ≤ e.1.2.1; omega
        exact Fin.ext ((htop_eq i hi hit).trans (htop_eq j hj hjt).symm) }
  refine (SimpleGraph.treewidth_le_iff_exists_rooted
    (G := (FinMultigraph.completeGraph d).lineGraph)).mpr ⟨d - 1, R, ?_⟩
  rw [RootedTreeDecomposition.width_le_iff]
  intro i
  let i' : Fin d := ⟨i.1, by have := i.2; omega⟩
  let A : Finset E := Finset.univ.filter fun e => e.1.1 < i' ∧ i' < e.1.2
  let B : Finset E := Finset.univ.filter fun e => e.1.1 = i'
  let C : Finset E := Finset.univ.filter fun e => e.1.2 = i'
  have hcov : bag i' ⊆ A ∪ (B ∪ C) := by
    intro e he
    simp only [bag, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases lt_or_eq_of_le he.1 with h1 | h1
    · rcases lt_or_eq_of_le he.2 with h2 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1, h2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2.symm⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩))
  have hA : A.card ≤ i'.1 * (d - 1 - i'.1) := by
    by_cases hA0 : A.Nonempty
    · obtain ⟨e0, he0⟩ := hA0
      have h0 := (Finset.mem_filter.mp he0).2
      have hi_pos : 0 < i'.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) h0.1
      have hri_pos : 0 < d - 1 - i'.1 := by
        have hlt : i'.1 < e0.1.2.1 := h0.2
        have := e0.1.2.2; omega
      let g : E → Fin i'.1 × Fin (d - 1 - i'.1) := fun e =>
        if h : e.1.1.1 < i'.1 ∧ i'.1 < e.1.2.1 then
          (⟨e.1.1.1, h.1⟩, ⟨e.1.2.1 - (i'.1 + 1), by have := e.1.2.2; omega⟩)
        else (⟨0, hi_pos⟩, ⟨0, hri_pos⟩)
      have hinj : Set.InjOn g (A : Set E) := by
        intro e₁ he₁ e₂ he₂ heq
        have h₁ : e₁.1.1.1 < i'.1 ∧ i'.1 < e₁.1.2.1 := (Finset.mem_filter.mp he₁).2
        have h₂ : e₂.1.1.1 < i'.1 ∧ i'.1 < e₂.1.2.1 := (Finset.mem_filter.mp he₂).2
        simp only [g, h₁, h₂, and_self, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
        exact Subtype.ext (Prod.ext (Fin.ext heq.1) (Fin.ext (by omega)))
      calc A.card ≤ (Finset.univ : Finset (Fin i'.1 × Fin (d - 1 - i'.1))).card :=
            Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
        _ = i'.1 * (d - 1 - i'.1) := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA0, Finset.card_empty]; exact Nat.zero_le _
  have hB : B.card ≤ d - 1 - i'.1 := by
    by_cases hB0 : B.Nonempty
    · obtain ⟨e0, he0⟩ := hB0
      have h0 : e0.1.1 = i' := (Finset.mem_filter.mp he0).2
      have hri_pos : 0 < d - 1 - i'.1 := by
        have hlt : i'.1 < e0.1.2.1 := h0 ▸ e0.2
        have := e0.1.2.2; omega
      let g : E → Fin (d - 1 - i'.1) := fun e =>
        if h : e.1.1 = i' then ⟨e.1.2.1 - (i'.1 + 1), by
          have := e.2; have := e.1.2.2; rw [h] at *; omega⟩
        else ⟨0, hri_pos⟩
      have hinj : Set.InjOn g (B : Set E) := by
        intro e₁ he₁ e₂ he₂ heq
        have h₁ : e₁.1.1 = i' := (Finset.mem_filter.mp he₁).2
        have h₂ : e₂.1.1 = i' := (Finset.mem_filter.mp he₂).2
        simp only [g, h₁, h₂, ↓reduceDIte, Fin.ext_iff] at heq
        have hv1 : i'.1 < e₁.1.2.1 := h₁ ▸ e₁.2
        have hv2 : i'.1 < e₂.1.2.1 := h₂ ▸ e₂.2
        exact Subtype.ext (Prod.ext (h₁.trans h₂.symm) (Fin.ext (by omega)))
      calc B.card ≤ (Finset.univ : Finset (Fin (d - 1 - i'.1))).card :=
            Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
        _ = d - 1 - i'.1 := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB0, Finset.card_empty]; exact Nat.zero_le _
  have hC : C.card ≤ i'.1 := by
    by_cases hC0 : C.Nonempty
    · obtain ⟨e0, he0⟩ := hC0
      have h0 : e0.1.2 = i' := (Finset.mem_filter.mp he0).2
      have hi_pos : 0 < i'.1 := by
        have hlt : e0.1.1.1 < i'.1 := h0 ▸ e0.2; omega
      let g : E → Fin i'.1 := fun e =>
        if h : e.1.2 = i' then ⟨e.1.1.1, by have := e.2; rw [h] at this; exact this⟩
        else ⟨0, hi_pos⟩
      have hinj : Set.InjOn g (C : Set E) := by
        intro e₁ he₁ e₂ he₂ heq
        have h₁ : e₁.1.2 = i' := (Finset.mem_filter.mp he₁).2
        have h₂ : e₂.1.2 = i' := (Finset.mem_filter.mp he₂).2
        simp only [g, h₁, h₂, ↓reduceDIte, Fin.ext_iff] at heq
        exact Subtype.ext (Prod.ext (Fin.ext heq) (h₁.trans h₂.symm))
      calc C.card ≤ (Finset.univ : Finset (Fin i'.1)).card :=
            Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
        _ = i'.1 := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hC0, Finset.card_empty]; exact Nat.zero_le _
  have hamgm : 4 * (i'.1 * (d - 1 - i'.1)) ≤ (d - 1) ^ 2 := by
    have hsum : i'.1 + (d - 1 - i'.1) = d - 1 := by have := i'.2; omega
    have hsq : (i'.1 : ℤ) ^ 2 + ((d - 1 - i'.1 : ℕ) : ℤ) ^ 2 ≥
        2 * (i'.1 : ℤ) * ((d - 1 - i'.1 : ℕ) : ℤ) := by
      nlinarith [sq_nonneg ((i'.1 : ℤ) - (d - 1 - i'.1 : ℕ))]
    have hsumZ : ((i'.1 : ℤ) + ((d - 1 - i'.1 : ℕ) : ℤ)) = ((d - 1 : ℕ) : ℤ) := by
      exact_mod_cast hsum
    have hZ : 4 * ((i'.1 : ℤ) * ((d - 1 - i'.1 : ℕ) : ℤ)) ≤ ((d - 1 : ℕ) : ℤ) ^ 2 := by
      nlinarith
    exact_mod_cast hZ
  have hdiv : i'.1 * (d - 1 - i'.1) ≤ (d - 1) ^ 2 / 4 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by omega)
  have hcard : (bag i').card ≤ (d - 1) ^ 2 / 4 + (d - 1) := by
    calc (bag i').card ≤ (A ∪ (B ∪ C)).card := Finset.card_le_card hcov
      _ ≤ A.card + (B ∪ C).card := Finset.card_union_le _ _
      _ ≤ A.card + (B.card + C.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ i'.1 * (d - 1 - i'.1) + ((d - 1 - i'.1) + i'.1) :=
          Nat.add_le_add hA (Nat.add_le_add hB hC)
      _ = i'.1 * (d - 1 - i'.1) + (d - 1) := by have := i'.2; omega
      _ ≤ (d - 1) ^ 2 / 4 + (d - 1) := Nat.add_le_add_right hdiv _
  change (bag i').card ≤ (d - 1) ^ 2 / 4 + d - 2 + 1
  omega

section HarveyWoodLowerBound

private theorem parent_eq_of_adj {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree) {u v : ι}
    (huv : T.Adj u v) : hT.parent u v = u := by
  rcases (hT.adj_iff_parent u).mp huv with ⟨hu, _⟩ | ⟨_, hp⟩
  · exact absurd rfl hu
  · exact hp

private theorem pathTo_eq_cons_parent {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree) (u a : ι)
    (ha : a ≠ u) :
    hT.pathTo u a = Walk.cons (hT.adj_parent u ha) (hT.pathTo u (hT.parent u a)) := by
  classical
  have hnotmem : a ∉ (hT.pathTo u (hT.parent u a)).support := by
    intro hmem
    have hdrop := (hT.isPath_pathTo u (hT.parent u a)).dropUntil hmem
    have hEq := hT.eq_pathTo u hdrop
    have hlen_le : ((hT.pathTo u (hT.parent u a)).dropUntil a hmem).length ≤
        (hT.pathTo u (hT.parent u a)).length := by
      have happ := congrArg Walk.length (Walk.take_spec (hT.pathTo u (hT.parent u a)) hmem)
      rw [Walk.length_append] at happ
      omega
    rw [hEq] at hlen_le
    have hstep := hT.length_pathTo_parent u ha
    omega
  have h1 : (Walk.cons (hT.adj_parent u ha) (hT.pathTo u (hT.parent u a))).IsPath :=
    (hT.isPath_pathTo u (hT.parent u a)).cons hnotmem
  exact (hT.eq_pathTo u h1).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vertices of a tree `T` on the `v`-side of an adjacent vertex `u`: those `w` whose unique path
to `u` passes through `v`. -/
private noncomputable def treeSide {T : SimpleGraph ι} (hT : T.IsTree) (u v : ι) : Finset ι :=
  Finset.univ.filter fun w => v ∈ (hT.pathTo u w).support

private theorem mem_treeSide_iff {T : SimpleGraph ι} (hT : T.IsTree) (u v w : ι) :
    w ∈ treeSide hT u v ↔ v ∈ (hT.pathTo u w).support := by
  simp [treeSide]

private theorem self_notMem_treeSide {T : SimpleGraph ι} (hT : T.IsTree) {u v : ι}
    (huv : T.Adj u v) : u ∉ treeSide hT u v := by
  rw [mem_treeSide_iff, hT.pathTo_self]
  simp [huv.ne.symm]

private theorem mem_treeSide_self {T : SimpleGraph ι} (hT : T.IsTree) (u v : ι) :
    v ∈ treeSide hT u v := by
  rw [mem_treeSide_iff]
  exact Walk.start_mem_support _

/-- Unique boundary dart property: if `a ∈ treeSide hT u v` and `b ∉ treeSide hT u v` with
`T.Adj a b`, then `a = v` and `b = u`. -/
private theorem eq_of_adj_boundary_treeSide {T : SimpleGraph ι} (hT : T.IsTree) {u v a b : ι}
    (huv : T.Adj u v) (hab : T.Adj a b) (ha : a ∈ treeSide hT u v) (hb : b ∉ treeSide hT u v) :
    a = v ∧ b = u := by
  rw [mem_treeSide_iff] at ha hb
  rcases (hT.adj_iff_parent u).mp hab with ⟨han, hpa⟩ | ⟨hbn, hpb⟩
  · have hcons := pathTo_eq_cons_parent hT u a han
    rw [hcons, Walk.support_cons, List.mem_cons, hpa] at ha
    rcases ha with rfl | hmem
    · exact ⟨rfl, hpa.symm.trans (parent_eq_of_adj hT huv)⟩
    · exact absurd hmem hb
  · exfalso
    apply hb
    have hcons := pathTo_eq_cons_parent hT u b hbn
    rw [hcons, Walk.support_cons, List.mem_cons, hpb]
    exact Or.inr ha

/-- Every vertex `w` lies on the `v`-side of `u` iff it does NOT lie on the `u`-side of `v`. -/
private theorem mem_treeSide_iff_notMem_swap {T : SimpleGraph ι} (hT : T.IsTree) {u v : ι}
    (huv : T.Adj u v) (w : ι) :
    w ∈ treeSide hT u v ↔ w ∉ treeSide hT v u := by
  constructor
  · intro hw hv
    rw [mem_treeSide_iff] at hw hv
    let hp := hT.pathTo u w
    have hv_mem : v ∈ hp.support := hw
    let q := hp.takeUntil v hv_mem
    have hq_path : q.IsPath := (hT.isPath_pathTo u w).takeUntil hv_mem
    have hq_eq : q = hT.pathTo v w := hT.eq_pathTo v hq_path
    rw [← hq_eq] at hv
    have hnd := (hT.isPath_pathTo u w).support_nodup
    have happ := Walk.take_spec hp hv_mem
    cases hd : hp.dropUntil v hv_mem with
    | nil => exact absurd rfl huv.ne.symm
    | cons _ r =>
      have hsupp : hp.support = q.support ++ r.support := by
        rw [← happ, hd, Walk.support_append]
        rfl
      rw [hsupp, List.nodup_append] at hnd
      exact hnd.2.2 u hv u (Walk.end_mem_support r) rfl
  · intro hnot
    rw [mem_treeSide_iff] at hnot ⊢
    have hconcat : ((hT.pathTo v w).concat huv.symm).IsPath := by
      have hrev : (Walk.cons huv ((hT.pathTo v w).reverse)).IsPath :=
        (hT.isPath_pathTo v w).reverse.cons (by simpa [Walk.support_reverse] using hnot)
      have h := hrev.reverse
      rw [Walk.reverse_cons, Walk.reverse_reverse] at h
      exact h
    have heq := hT.eq_pathTo u hconcat
    rw [← heq, Walk.support_concat, List.mem_append]
    exact Or.inl (Walk.end_mem_support _)

/-- Distinct neighbors `v₁ ≠ v₂` of `u` have disjoint sides `treeSide hT u v₁` and
`treeSide hT u v₂`. -/
private theorem disjoint_treeSide_of_ne {T : SimpleGraph ι} (hT : T.IsTree) {u v₁ v₂ : ι}
    (hv₁ : T.Adj u v₁) (hv₂ : T.Adj u v₂) (hne : v₁ ≠ v₂) :
    Disjoint (treeSide hT u v₁) (treeSide hT u v₂) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rw [mem_treeSide_iff] at h1 h2
  have hrev := (hT.isPath_pathTo u w).reverse
  have h1' : v₁ ∈ (hT.pathTo u w).reverse.support := by simpa [Walk.support_reverse] using h1
  have h2' : v₂ ∈ (hT.pathTo u w).reverse.support := by simpa [Walk.support_reverse] using h2
  have heq1 := hT.isAcyclic.eq_snd_of_adj_start hrev hv₁ h1'
  have heq2 := hT.isAcyclic.eq_snd_of_adj_start hrev hv₂ h2'
  exact hne (heq1.trans heq2.symm)

/-- Every vertex `w ≠ u` lies in `treeSide hT u v` for some neighbor `v` of `u`. -/
private theorem exists_adj_mem_treeSide {T : SimpleGraph ι} (hT : T.IsTree) {u w : ι}
    (hw : w ≠ u) : ∃ v : ι, T.Adj u v ∧ w ∈ treeSide hT u v := by
  cases hp : (hT.pathTo u w).reverse with
  | nil => exact absurd rfl hw
  | cons hadj q =>
    rename_i v
    refine ⟨v, hadj, ?_⟩
    rw [mem_treeSide_iff]
    have hmem : v ∈ (Walk.cons hadj q).support :=
      List.mem_cons_of_mem _ (Walk.start_mem_support q)
    rw [← hp, Walk.support_reverse, List.mem_reverse] at hmem
    exact hmem

/-- Monotonicity away from `p`: if `T.Adj p z`, `T.Adj z w`, and `w ≠ p`, then
`treeSide hT z w ⊆ treeSide hT p z`. -/
private theorem treeSide_subset_of_adj_ne {T : SimpleGraph ι} (hT : T.IsTree) {p z w : ι}
    (hpz : T.Adj p z) (hzw : T.Adj z w) (hwp : w ≠ p) :
    treeSide hT z w ⊆ treeSide hT p z := by
  intro y hy
  rw [mem_treeSide_iff_notMem_swap hT hpz y]
  intro hyp
  exact Finset.disjoint_left.mp (disjoint_treeSide_of_ne hT hzw hpz.symm hwp) hy hyp

/-- Every walk from `w₁ ∈ treeSide hT u v` to `w₂ ∉ treeSide hT u v` visits both `v` and `u`. -/
private theorem mem_support_of_treeSide {T : SimpleGraph ι} (hT : T.IsTree) {u v w₁ w₂ : ι}
    (huv : T.Adj u v) (h1 : w₁ ∈ treeSide hT u v) (h2 : w₂ ∉ treeSide hT u v)
    (p : T.Walk w₁ w₂) : v ∈ p.support ∧ u ∈ p.support := by
  obtain ⟨d, hd, hda, hdb⟩ :=
    p.exists_boundary_dart (treeSide hT u v : Set ι) h1 h2
  have ⟨hd1, hd2⟩ := eq_of_adj_boundary_treeSide hT huv d.adj hda hdb
  exact ⟨hd1 ▸ p.dart_fst_mem_support_of_mem_darts hd,
    hd2 ▸ p.dart_snd_mem_support_of_mem_darts hd⟩

/-- Arithmetic lemma for Harvey–Wood odd case `d = 2t + 1`: if `a i ≤ t` and `∑ a i ≤ 2t + 1`,
then `∑ a i * (a i - 1) ≤ 2 * t * (t - 1)`. -/
private theorem sum_mul_pred_le_odd {α : Type*} (s : Finset α) (a : α → ℕ)
    (t : ℕ) (hmax : ∀ i ∈ s, a i ≤ t) (hsum : ∑ i ∈ s, a i ≤ 2 * t + 1) :
    ∑ i ∈ s, a i * (a i - 1) ≤ 2 * t * (t - 1) := by
  classical
  have hle_lin : ∀ (S : Finset α) (M : ℕ), (∀ i ∈ S, a i ≤ M) →
      ∑ i ∈ S, a i * (a i - 1) ≤ (M - 1) * ∑ i ∈ S, a i := by
    intro S M hM
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := hM i hi
    rw [mul_comm]
    exact Nat.mul_le_mul_right (a i) (by omega)
  by_cases h1 : ∃ i₀ ∈ s, a i₀ = t
  · rcases h1 with ⟨i₀, hi₀, hai₀⟩
    let s₁ := s.erase i₀
    have hsum₁ : ∑ i ∈ s₁, a i ≤ t + 1 := by
      have h := Finset.add_sum_erase s a hi₀
      change a i₀ + ∑ i ∈ s₁, a i = ∑ i ∈ s, a i at h
      omega
    by_cases h2 : ∃ i₁ ∈ s₁, a i₁ = t
    · rcases h2 with ⟨i₁, hi₁, hai₁⟩
      let s₂ := s₁.erase i₁
      have hsum₂ : ∑ i ∈ s₂, a i ≤ 1 := by
        have h := Finset.add_sum_erase s₁ a hi₁
        change a i₁ + ∑ i ∈ s₂, a i = ∑ i ∈ s₁, a i at h
        omega
      have hzero : ∑ i ∈ s₂, a i * (a i - 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hle1 : a i ≤ 1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hsum₂
        have : a i - 1 = 0 := by omega
        rw [this, mul_zero]
      rw [← Finset.add_sum_erase s (fun i => a i * (a i - 1)) hi₀,
        ← Finset.add_sum_erase s₁ (fun i => a i * (a i - 1)) hi₁, hzero, hai₀, hai₁]
      ring_nf; rfl
    · push Not at h2
      have hmax₁ : ∀ i ∈ s₁, a i ≤ t - 1 := fun i hi => by
        have hlt := hmax i (Finset.mem_of_mem_erase hi)
        have hne := h2 i hi
        omega
      have hbd₁ := hle_lin s₁ (t - 1) hmax₁
      rw [← Finset.add_sum_erase s (fun i => a i * (a i - 1)) hi₀, hai₀]
      have hmul : (t - 1 - 1) * ∑ i ∈ s₁, a i ≤ (t - 1 - 1) * (t + 1) :=
        Nat.mul_le_mul_left _ hsum₁
      have hquad : (t - 1 - 1) * (t + 1) ≤ t * (t - 1) := by
        cases t with
        | zero => simp
        | succ t =>
          cases t with
          | zero => simp
          | succ t => simp; nlinarith
      nlinarith
  · push Not at h1
    have hmax' : ∀ i ∈ s, a i ≤ t - 1 := fun i hi => by
      have hlt := hmax i hi; have hne := h1 i hi; omega
    have hbd := hle_lin s (t - 1) hmax'
    have hmul : (t - 1 - 1) * ∑ i ∈ s, a i ≤ (t - 1 - 1) * (2 * t + 1) :=
      Nat.mul_le_mul_left _ hsum
    have hquad : (t - 1 - 1) * (2 * t + 1) ≤ 2 * t * (t - 1) := by
      cases t with
      | zero => simp
      | succ t =>
        cases t with
        | zero => simp
        | succ t => simp; nlinarith
    exact hbd.trans (hmul.trans hquad)

/-- Arithmetic lemma for Harvey–Wood even case `d = 2t` (`t ≥ 2`): if at most one `i ∈ s` has
`a i = t`, all others have `a i ≤ t - 1`, and `∑ a i ≤ 2t`, then
`∑ a i * (a i - 1) ≤ 2 * (t - 1) ^ 2`. -/
private theorem sum_mul_pred_le_even {α : Type*} (s : Finset α) (a : α → ℕ)
    (t : ℕ) (ht : 2 ≤ t) (hmax : ∀ i ∈ s, a i ≤ t)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, a i = t → a j = t → i = j)
    (hsum : ∑ i ∈ s, a i ≤ 2 * t) :
    ∑ i ∈ s, a i * (a i - 1) ≤ 2 * (t - 1) ^ 2 := by
  classical
  have hle_lin : ∀ (S : Finset α) (M : ℕ), (∀ i ∈ S, a i ≤ M) →
      ∑ i ∈ S, a i * (a i - 1) ≤ (M - 1) * ∑ i ∈ S, a i := by
    intro S M hM
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := hM i hi
    rw [mul_comm]
    exact Nat.mul_le_mul_right (a i) (by omega)
  have ht2 : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  rcases ht2 with ⟨k, rfl⟩
  have h21 : k + 2 - 1 = k + 1 := rfl
  by_cases h1 : ∃ i₀ ∈ s, a i₀ = k + 2
  · rcases h1 with ⟨i₀, hi₀, hai₀⟩
    let s₁ := s.erase i₀
    have hsum₁ : ∑ i ∈ s₁, a i ≤ k + 2 := by
      have h := Finset.add_sum_erase s a hi₀
      change a i₀ + ∑ i ∈ s₁, a i = ∑ i ∈ s, a i at h
      omega
    have hmax₁ : ∀ i ∈ s₁, a i ≤ k + 1 := fun i hi => by
      have hlt := hmax i (Finset.mem_of_mem_erase hi)
      have hne : a i ≠ k + 2 := fun h =>
        (Finset.ne_of_mem_erase hi) (huniq i (Finset.mem_of_mem_erase hi) i₀ hi₀ h hai₀)
      omega
    by_cases h2 : ∃ i₁ ∈ s₁, a i₁ = k + 1
    · rcases h2 with ⟨i₁, hi₁, hai₁⟩
      let s₂ := s₁.erase i₁
      have hsum₂ : ∑ i ∈ s₂, a i ≤ 1 := by
        have h := Finset.add_sum_erase s₁ a hi₁
        change a i₁ + ∑ i ∈ s₂, a i = ∑ i ∈ s₁, a i at h
        omega
      have hzero : ∑ i ∈ s₂, a i * (a i - 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hle1 : a i ≤ 1 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hsum₂
        have : a i - 1 = 0 := by omega
        rw [this, mul_zero]
      rw [← Finset.add_sum_erase s (fun i => a i * (a i - 1)) hi₀,
        ← Finset.add_sum_erase s₁ (fun i => a i * (a i - 1)) hi₁, hzero, hai₀, hai₁, h21]
      simp only [Nat.add_sub_cancel, add_zero]
      nlinarith
    · push Not at h2
      have hmax₁' : ∀ i ∈ s₁, a i ≤ k := fun i hi => by
        have := hmax₁ i hi; have := h2 i hi; omega
      have hbd₁ := hle_lin s₁ k hmax₁'
      rw [← Finset.add_sum_erase s (fun i => a i * (a i - 1)) hi₀, hai₀, h21]
      have hmul : (k - 1) * ∑ i ∈ s₁, a i ≤ (k - 1) * (k + 2) := Nat.mul_le_mul_left _ hsum₁
      have hquad : (k + 2) * (k + 1) + (k - 1) * (k + 2) ≤ 2 * (k + 1) ^ 2 := by
        cases k with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; nlinarith
      exact (Nat.add_le_add_left (hbd₁.trans hmul) _).trans hquad
  · push Not at h1
    have hmax' : ∀ i ∈ s, a i ≤ k + 1 := fun i hi => by
      have := hmax i hi; have := h1 i hi; omega
    by_cases h2 : ∃ i₁ ∈ s, a i₁ = k + 1
    · rcases h2 with ⟨i₁, hi₁, hai₁⟩
      let s₁ := s.erase i₁
      have hsum₁ : ∑ i ∈ s₁, a i ≤ k + 3 := by
        have h := Finset.add_sum_erase s a hi₁
        change a i₁ + ∑ i ∈ s₁, a i = ∑ i ∈ s, a i at h
        omega
      by_cases h3 : ∃ i₂ ∈ s₁, a i₂ = k + 1
      · rcases h3 with ⟨i₂, hi₂, hai₂⟩
        let s₂ := s₁.erase i₂
        have hsum₂ : ∑ i ∈ s₂, a i ≤ 2 := by
          have h := Finset.add_sum_erase s₁ a hi₂
          change a i₂ + ∑ i ∈ s₂, a i = ∑ i ∈ s₁, a i at h
          omega
        have hbd₂ : ∑ i ∈ s₂, a i * (a i - 1) ≤ 2 := by
          have hle2 : ∀ i ∈ s₂, a i ≤ 2 := fun i hi =>
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hsum₂
          exact (hle_lin s₂ 2 hle2).trans (by simpa using hsum₂)
        rw [← Finset.add_sum_erase s (fun i => a i * (a i - 1)) hi₁,
          ← Finset.add_sum_erase s₁ (fun i => a i * (a i - 1)) hi₂, hai₁, hai₂, h21]
        simp only [Nat.add_sub_cancel]
        change (k + 1) * k + ((k + 1) * k + ∑ x ∈ s₂, a x * (a x - 1)) ≤ 2 * (k + 1) ^ 2
        nlinarith
      · push Not at h3
        have hmax₁ : ∀ i ∈ s₁, a i ≤ k := fun i hi => by
          have := hmax' i (Finset.mem_of_mem_erase hi); have := h3 i hi; omega
        have hbd₁ := hle_lin s₁ k hmax₁
        have hmul : (k - 1) * ∑ i ∈ s₁, a i ≤ (k - 1) * (k + 3) := Nat.mul_le_mul_left _ hsum₁
        rw [← Finset.add_sum_erase s (fun i => a i * (a i - 1)) hi₁, hai₁, h21]
        simp only [Nat.add_sub_cancel]
        have hquad : (k + 1) * k + (k - 1) * (k + 3) ≤ 2 * (k + 1) ^ 2 := by
          cases k with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel]; nlinarith
        exact (Nat.add_le_add_left (hbd₁.trans hmul) _).trans hquad
    · push Not at h2
      have hmax'' : ∀ i ∈ s, a i ≤ k := fun i hi => by
        have := hmax' i hi; have := h2 i hi; omega
      have hbd := hle_lin s k hmax''
      have hmul : (k - 1) * ∑ i ∈ s, a i ≤ (k - 1) * (2 * (k + 2)) := Nat.mul_le_mul_left _ hsum
      have hquad : (k - 1) * (2 * (k + 2)) ≤ 2 * (k + 1) ^ 2 := by
        cases k with
        | zero => simp
        | succ k => simp only [Nat.add_sub_cancel]; nlinarith
      rw [h21]
      exact hbd.trans (hmul.trans hquad)

/-- Lower bound for `ltw(K_d)`:
`(d - 1) ^ 2 / 4 + d - 2 ≤ ltw(K_d)`.
-/
private theorem le_lineGraph_completeGraph_treewidth (d : ℕ) (hd : 2 ≤ d) :
    (d - 1) ^ 2 / 4 + d - 2 ≤ (FinMultigraph.completeGraph d).lineGraph.treewidth := by
  classical
  let Kd := FinMultigraph.completeGraph d
  let E := {p : Fin d × Fin d // p.1 < p.2}
  rw [SimpleGraph.le_treewidth_iff]
  intro N D
  have hT := D.isTree
  let eSide (u v : Fin N) : Finset E :=
    Finset.univ.filter fun e => e ∉ D.bag u ∧ ∃ w ∈ treeSide hT u v, e ∈ D.bag w
  let vSide (u v : Fin N) : Finset (Fin d) :=
    Finset.univ.filter fun x => ∃ e ∈ eSide u v, e.1.1 = x ∨ e.1.2 = x
  have hmem_side : ∀ {u v w : Fin N} {e : E}, D.tree.Adj u v → e ∈ eSide u v → e ∈ D.bag w →
      w ∈ treeSide hT u v := by
    intro u v w e huv he hw
    rcases (Finset.mem_filter.mp he).2 with ⟨hnotu, ⟨w₁, hw₁, hew₁⟩⟩
    by_contra hnotw
    obtain ⟨p⟩ := D.preconnected_bag e ⟨w₁, hew₁⟩ ⟨w, hw⟩
    let p' := p.map (Embedding.induce {t | e ∈ D.bag t}).toHom
    have hu_mem := (mem_support_of_treeSide hT huv hw₁ hnotw p').2
    obtain ⟨x, _, hx⟩ := List.mem_map.mp (Walk.support_map _ _ ▸ hu_mem)
    exact hnotu (hx ▸ x.2)
  have hdisj_edge : ∀ {u v : Fin N}, D.tree.Adj u v → Disjoint (vSide u v) (vSide v u) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (Finset.mem_filter.mp hx1).2 with ⟨e₁, he₁, hix1⟩
    rcases (Finset.mem_filter.mp hx2).2 with ⟨e₂, he₂, hix2⟩
    by_cases heq : e₁ = e₂
    · subst heq
      rcases (Finset.mem_filter.mp he₂).2 with ⟨_, ⟨w, hw, hew⟩⟩
      have hw1 := hmem_side huv he₁ hew
      exact (mem_treeSide_iff_notMem_swap hT huv w).mp hw1 hw
    · have hLadj : Kd.lineGraph.Adj e₁ e₂ := by
        refine ⟨heq, ?_⟩
        rcases hix1 with h1 | h1 <;> rcases hix2 with h2 | h2
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr (Or.inl (h1.trans h2.symm))
        · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
        · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
      obtain ⟨w, hw1, hw2⟩ := D.exists_adj_mem_bag hLadj
      have h1 := hmem_side huv he₁ hw1
      have h2 := hmem_side huv.symm he₂ hw2
      exact (mem_treeSide_iff_notMem_swap hT huv w).mp h1 h2
  have hdisj_nbr : ∀ {u v₁ v₂ : Fin N}, D.tree.Adj u v₁ → D.tree.Adj u v₂ → v₁ ≠ v₂ →
      Disjoint (vSide u v₁) (vSide u v₂) := by
    intro u v₁ v₂ hv₁ hv₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (Finset.mem_filter.mp hx1).2 with ⟨e₁, he₁, hix1⟩
    rcases (Finset.mem_filter.mp hx2).2 with ⟨e₂, he₂, hix2⟩
    by_cases heq : e₁ = e₂
    · subst heq
      rcases (Finset.mem_filter.mp he₂).2 with ⟨_, ⟨w, hw, hew⟩⟩
      exact Finset.disjoint_left.mp (disjoint_treeSide_of_ne hT hv₁ hv₂ hne)
        (hmem_side hv₁ he₁ hew) hw
    · have hLadj : Kd.lineGraph.Adj e₁ e₂ := by
        refine ⟨heq, ?_⟩
        rcases hix1 with h1 | h1 <;> rcases hix2 with h2 | h2
        · exact Or.inl (h1.trans h2.symm)
        · exact Or.inr (Or.inl (h1.trans h2.symm))
        · exact Or.inr (Or.inr (Or.inl (h1.trans h2.symm)))
        · exact Or.inr (Or.inr (Or.inr (h1.trans h2.symm)))
      obtain ⟨w, hw1, hw2⟩ := D.exists_adj_mem_bag hLadj
      exact Finset.disjoint_left.mp (disjoint_treeSide_of_ne hT hv₁ hv₂ hne)
        (hmem_side hv₁ he₁ hw1) (hmem_side hv₂ he₂ hw2)
  have hvSide_mono : ∀ {p z w : Fin N}, D.tree.Adj p z → D.tree.Adj z w → w ≠ p →
      vSide z w ⊆ vSide p z := by
    intro p z w hpz hzw hwp x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨e, he, hix⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, e, ?_, hix⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨hnotz, ⟨y, hy, hey⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_, y,
      treeSide_subset_of_adj_ne hT hpz hzw hwp hy, hey⟩
    intro hep
    have hp_side := hmem_side hzw he hep
    exact Finset.disjoint_left.mp (disjoint_treeSide_of_ne hT hzw hpz.symm hwp)
      hp_side (mem_treeSide_self hT z p)
  have hbag_lb : ∀ u : Fin N,
      d * (d - 1) ≤ 2 * (D.bag u).card +
        ∑ v ∈ Finset.univ.filter (D.tree.Adj u), (vSide u v).card * ((vSide u v).card - 1) := by
    intro u
    let nbr := Finset.univ.filter (D.tree.Adj u)
    have hcov : (Finset.univ \ D.bag u : Finset E) ⊆ nbr.biUnion fun v => eSide u v := by
      intro e he
      have hnotu : e ∉ D.bag u := (Finset.mem_sdiff.mp he).2
      obtain ⟨w, hw⟩ := D.exists_mem_bag e
      have hwu : w ≠ u := fun h => hnotu (h ▸ hw)
      obtain ⟨v, huv, hwv⟩ := exists_adj_mem_treeSide hT hwu
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ e, hnotu, w, hwv, hw⟩⟩
    have heSide_le : ∀ v ∈ nbr, 2 * (eSide u v).card ≤
      (vSide u v).card * ((vSide u v).card - 1) := by
      intro v _
      let pairs := ((vSide u v) ×ˢ (vSide u v)).filter fun p => p.1 < p.2
      have hsub : (eSide u v).card ≤ pairs.card := by
        refine Finset.card_le_card_of_injOn (fun e : E => e.1) (fun e he => ?_)
          (fun _ _ _ _ h => Subtype.ext h)
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, e.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr rfl⟩
      have hpairs : 2 * pairs.card = (vSide u v).card * ((vSide u v).card - 1) := by
        let S := vSide u v
        have hdisj : Disjoint (S.offDiag.filter fun p => p.1 < p.2)
            (S.offDiag.filter fun p => p.2 < p.1) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hunion : (S.offDiag.filter fun p => p.1 < p.2) ∪
            (S.offDiag.filter fun p => p.2 < p.1) = S.offDiag := by
          ext ⟨a, b⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · rintro ⟨ha, hb, hne⟩
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨⟨ha, hb, hne⟩, hlt⟩
            · exact Or.inr ⟨⟨ha, hb, hne⟩, hgt⟩
        have hEq1 : pairs = S.offDiag.filter fun p => p.1 < p.2 := by
          ext ⟨a, b⟩
          simp only [pairs, S, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
          constructor
          · rintro ⟨⟨ha, hb⟩, hlt⟩; exact ⟨⟨ha, hb, ne_of_lt hlt⟩, hlt⟩
          · rintro ⟨⟨ha, hb, _⟩, hlt⟩; exact ⟨⟨ha, hb⟩, hlt⟩
        have hswap : (S.offDiag.filter fun p => p.2 < p.1).card = pairs.card := by
          rw [hEq1]
          refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_)
            (fun _ _ _ _ h => Prod.swap_injective h) (fun p hp => ?_)
          · simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
            exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
          · refine ⟨p.swap, ?_, Prod.swap_swap p⟩
            simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
            exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
        have hoff := Finset.offDiag_card (s := S)
        have hcardU := Finset.card_union_of_disjoint hdisj
        rw [hunion, ← hEq1, hswap, hoff] at hcardU
        have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hmul] at hcardU
        dsimp only [S] at hcardU
        omega
      omega
    have hEcard : 2 * Fintype.card E = d * (d - 1) := by
      rw [card_completeGraph_edges, Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
    have hsdiff : Fintype.card E ≤ (D.bag u).card + (Finset.univ \ D.bag u).card := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset E) (D.bag u)
      simp only [Finset.univ_inter, Finset.card_univ] at h1
      omega
    have hbi : (Finset.univ \ D.bag u).card ≤ ∑ v ∈ nbr, (eSide u v).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    calc d * (d - 1) = 2 * Fintype.card E := hEcard.symm
      _ ≤ 2 * (D.bag u).card + 2 * (Finset.univ \ D.bag u).card := by omega
      _ ≤ 2 * (D.bag u).card + 2 * ∑ v ∈ nbr, (eSide u v).card := by omega
      _ = 2 * (D.bag u).card + ∑ v ∈ nbr, 2 * (eSide u v).card := by rw [Finset.mul_sum]
      _ ≤ 2 * (D.bag u).card + ∑ v ∈ nbr, (vSide u v).card * ((vSide u v).card - 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum heSide_le) _
  have hvSum_le : ∀ u : Fin N, ∑ v ∈ Finset.univ.filter (D.tree.Adj u), (vSide u v).card ≤ d := by
    intro u
    rw [← Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne =>
      hdisj_nbr (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2 hne)]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  have hvEdge_le : ∀ {u v : Fin N}, D.tree.Adj u v → (vSide u v).card + (vSide v u).card ≤ d := by
    intro u v huv
    rw [← Finset.card_union_of_disjoint (hdisj_edge huv)]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
  have hcent : ∃ u₀ : Fin N, ∀ v : Fin N, D.tree.Adj u₀ v → (vSide u₀ v).card ≤ d / 2 := by
    have hneN : Nonempty (Fin N) := hT.connected.nonempty
    let good : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun p => D.tree.Adj p.1 p.2 ∧ d / 2 + 1 ≤ (vSide p.1 p.2).card
    by_cases hne : good.Nonempty
    · obtain ⟨⟨p, z⟩, hpz_mem, hpz_min⟩ :=
        good.exists_min_image (fun q => (treeSide hT q.1 q.2).card) hne
      rcases (Finset.mem_filter.mp hpz_mem).2 with ⟨hpz, hbig⟩
      dsimp only at hpz hbig
      refine ⟨z, fun w hzw => ?_⟩
      by_cases hwp : w = p
      · subst hwp
        have := hvEdge_le hpz; omega
      · by_contra hgt
        have hbig' : d / 2 + 1 ≤ (vSide z w).card := by omega
        have hmem' : (z, w) ∈ good :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw, hbig'⟩
        have hle_card : (treeSide hT p z).card ≤ (treeSide hT z w).card := hpz_min (z, w) hmem'
        have hsub : treeSide hT z w ⊆ treeSide hT p z :=
          treeSide_subset_of_adj_ne hT hpz hzw hwp
        have hz_in : z ∈ treeSide hT p z := mem_treeSide_self hT p z
        have hz_not : z ∉ treeSide hT z w := self_notMem_treeSide hT hzw
        have hlt_card : (treeSide hT z w).card < (treeSide hT p z).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hz_not (h ▸ hz_in)⟩)
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      obtain ⟨u₀⟩ := hneN
      refine ⟨u₀, fun v huv => ?_⟩
      by_contra hgt
      have hbig : d / 2 + 1 ≤ (vSide u₀ v).card := by omega
      have hmem : (u₀, v) ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hbig⟩
      rw [hne] at hmem
      exact Finset.notMem_empty _ hmem
  obtain ⟨u₀, hu₀⟩ := hcent
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
    · exact Nat.zero_le _
    · have hz_ex : ∃ z : Fin N,
          (∀ v : Fin N, D.tree.Adj z v → (vSide z v).card ≤ m) ∧
          (∀ v₁ v₂ : Fin N, D.tree.Adj z v₁ → D.tree.Adj z v₂ →
            (vSide z v₁).card = m → (vSide z v₂).card = m → v₁ = v₂) := by
        let eqSet : Finset (Fin N × Fin N) :=
          Finset.univ.filter fun p => D.tree.Adj p.1 p.2 ∧ (vSide p.1 p.2).card = m
        by_cases huniq : ∀ v₁ v₂ : Fin N, D.tree.Adj u₀ v₁ → D.tree.Adj u₀ v₂ →
            (vSide u₀ v₁).card = m → (vSide u₀ v₂).card = m → v₁ = v₂
        · exact ⟨u₀, fun v hv => by simpa [show (m + m) / 2 = m by omega] using hu₀ v hv, huniq⟩
        · push Not at huniq
          rcases huniq with ⟨v₁, _, hv₁, _, hcm₁, _, _⟩
          have hne : eqSet.Nonempty :=
            ⟨(u₀, v₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁, hcm₁⟩⟩
          obtain ⟨⟨p, z⟩, hpz_mem, hpz_min⟩ :=
            eqSet.exists_min_image (fun q => (treeSide hT q.1 q.2).card) hne
          rcases (Finset.mem_filter.mp hpz_mem).2 with ⟨hpz, hpz_eq⟩
          dsimp only at hpz hpz_eq
          have hzw_lt : ∀ w : Fin N, D.tree.Adj z w → w ≠ p → (vSide z w).card < m := by
            intro w hzw hwp
            have hle : (vSide z w).card ≤ m :=
              (Finset.card_le_card (hvSide_mono hpz hzw hwp)).trans_eq hpz_eq
            by_contra hnot
            have heq_m : (vSide z w).card = m := by omega
            have hmem' : (z, w) ∈ eqSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw, heq_m⟩
            have hle_c : (treeSide hT p z).card ≤ (treeSide hT z w).card := hpz_min (z, w) hmem'
            have hsub := treeSide_subset_of_adj_ne hT hpz hzw hwp
            have hlt_c : (treeSide hT z w).card < (treeSide hT p z).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub, fun h => self_notMem_treeSide hT hzw (h ▸ mem_treeSide_self hT p z)⟩)
            omega
          refine ⟨z, fun w hzw => ?_, fun w₁ w₂ hw₁ hw₂ hm₁ hm₂ => ?_⟩
          · by_cases hwp : w = p
            · subst hwp; have := hvEdge_le hpz; omega
            · exact (hzw_lt w hzw hwp).le
          · have h1 : w₁ = p := by
              by_contra hne; exact absurd hm₁ (ne_of_lt (hzw_lt w₁ hw₁ hne))
            have h2 : w₂ = p := by
              by_contra hne; exact absurd hm₂ (ne_of_lt (hzw_lt w₂ hw₂ hne))
            exact h1.trans h2.symm
      obtain ⟨z, hz_max, hz_uniq⟩ := hz_ex
      have hsum_bd := sum_mul_pred_le_even (Finset.univ.filter (D.tree.Adj z))
        (fun v => (vSide z v).card) m hm2
        (fun v hv => hz_max v (Finset.mem_filter.mp hv).2)
        (fun v₁ hv₁ v₂ hv₂ h1 h2 =>
          hz_uniq v₁ v₂ (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2 h1 h2)
        (by simpa [two_mul] using hvSum_le z)
      have hlb := hbag_lb z
      have hbag_w := D.card_bag_le z
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have hdiv : (k + 2 + (k + 2) - 1) ^ 2 / 4 = (k + 2) * (k + 1) := by
        have h1 : (k + 2 + (k + 2) - 1) ^ 2 = 4 * ((k + 2) * (k + 1)) + 1 := by
          have : k + 2 + (k + 2) - 1 = 2 * k + 3 := by omega
          rw [this]; ring
        rw [h1, Nat.mul_add_div (by decide : 0 < 4)]
        norm_num
      have h2m : (k + 2 + (k + 2)) * (k + 2 + (k + 2) - 1) =
          2 * (k + 1) ^ 2 + 2 * ((k + 2) * (k + 1) + (k + 2 + (k + 2)) - 1) := by
        have h1 : k + 2 + (k + 2) - 1 = 2 * k + 3 := by omega
        have h2 : (k + 2) * (k + 1) + (k + 2 + (k + 2)) - 1 = (k + 2) * (k + 1) + 2 * k + 3 := by
          omega
        rw [h1, h2]; ring
      have hk1 : k + 2 - 1 = k + 1 := rfl
      rw [hk1] at hsum_bd
      rw [hdiv]
      omega
  · have hm1 : 1 ≤ m := by omega
    have hsum_bd := sum_mul_pred_le_odd (Finset.univ.filter (D.tree.Adj u₀))
      (fun v => (vSide u₀ v).card) m
      (fun v hv => by
        simpa [show (2 * m + 1) / 2 = m by omega] using hu₀ v (Finset.mem_filter.mp hv).2)
      (hvSum_le u₀)
    have hlb := hbag_lb u₀
    have hbag_w := D.card_bag_le u₀
    have hdiv : (2 * m + 1 - 1) ^ 2 / 4 = m ^ 2 := by
      have h1 : (2 * m + 1 - 1) ^ 2 = 4 * m ^ 2 := by simp only [Nat.add_sub_cancel]; ring
      rw [h1, Nat.mul_div_right _ (by decide : 0 < 4)]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h2m : (2 * (k + 1) + 1) * (2 * (k + 1) + 1 - 1) =
        2 * (k + 1) * k + 2 * ((k + 1) ^ 2 + 2 * (k + 1)) := by
      simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel] at hsum_bd
    rw [hdiv]
    omega

end HarveyWoodLowerBound

/-- Exact treewidth of the line graph of the complete graph `K_d` for all `d ≥ 1`:
`ltw(K_d) = ((d - 1)/2)^2 + d - 2` for odd `d`, and `((d - 2)/2)(d/2) + d - 2` for even `d`. -/
theorem lineTreewidthInt_completeGraph {d : ℕ} (hd : 1 ≤ d) :
    lineTreewidthInt (FinMultigraph.completeGraph d) =
      if Odd d then (((d : ℤ) - 1) / 2) ^ 2 + (d : ℤ) - 2
      else (((d : ℤ) - 2) / 2) * ((d : ℤ) / 2) + (d : ℤ) - 2 := by
  by_cases hd1 : d = 1
  · subst hd1
    have hE : IsEmpty {p : Fin 1 × Fin 1 // p.1 < p.2} :=
      ⟨fun ⟨⟨a, b⟩, hab⟩ => by fin_cases a; fin_cases b; exact lt_irrefl _ hab⟩
    have hodd : Odd (1 : ℕ) := ⟨0, rfl⟩
    simp [lineTreewidthInt, treewidthInt, hE, hodd]
  · have hd2 : 2 ≤ d := by omega
    have hNE : ¬ IsEmpty {p : Fin d × Fin d // p.1 < p.2} :=
      not_isEmpty_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩⟩
    have htw : (FinMultigraph.completeGraph d).lineGraph.treewidth = (d - 1) ^ 2 / 4 + d - 2 :=
      le_antisymm (lineGraph_completeGraph_treewidth_le d hd2)
        (le_lineGraph_completeGraph_treewidth d hd2)
    have hltw : lineTreewidthInt (FinMultigraph.completeGraph d) =
        (((d - 1) ^ 2 / 4 + d - 2 : ℕ) : ℤ) := by
      simp [lineTreewidthInt, treewidthInt, hNE, htw]
    rw [hltw]
    rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hnot : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
      simp only [hnot, ↓reduceIte]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hdiv : (k + 1 + (k + 1) - 1) ^ 2 / 4 = (k + 1) * k := by
        have h1 : (k + 1 + (k + 1) - 1) ^ 2 = 4 * ((k + 1) * k) + 1 := by
          have : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
          rw [this]; ring
        rw [h1, Nat.mul_add_div (by decide : 0 < 4)]; norm_num
      rw [hdiv]
      have hge2 : 2 ≤ (k + 1) * k + (k + 1 + (k + 1)) := by omega
      have hsub1 : (((k + 1) * k + (k + 1 + (k + 1)) - 2 : ℕ) : ℤ) =
          ((k : ℤ) + 1) * (k : ℤ) + 2 * ((k : ℤ) + 1) - 2 := by
        zify [hge2]; ring
      rw [hsub1]
      have h1 : (((k + 1 + (k + 1) : ℕ) : ℤ) - 2) / 2 = (k : ℤ) := by omega
      have h2 : ((k + 1 + (k + 1) : ℕ) : ℤ) / 2 = (k : ℤ) + 1 := by omega
      rw [h1, h2]
      push_cast; ring
    · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
      simp only [hodd, ↓reduceIte]
      have hdiv : (2 * m + 1 - 1) ^ 2 / 4 = m ^ 2 := by
        have h1 : (2 * m + 1 - 1) ^ 2 = 4 * m ^ 2 := by simp only [Nat.add_sub_cancel]; ring
        rw [h1, Nat.mul_div_right _ (by decide : 0 < 4)]
      rw [hdiv]
      have hge2 : 2 ≤ m ^ 2 + (2 * m + 1) := by omega
      have hsub1 : ((m ^ 2 + (2 * m + 1) - 2 : ℕ) : ℤ) =
          (m : ℤ) ^ 2 + (2 * (m : ℤ) + 1) - 2 := by
        zify [hge2]
      rw [hsub1]
      have h1 : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by omega
      rw [h1]
      push_cast; ring

/-- Helper numeric formula for `ltw(K_d) + 1` in `ℝ` (`d ≥ 2`):
`2 / d * (ltw(K_d) + 1) = d / 2 + 1 - (7 + (-1) ^ d) / (4 * d)`. -/
theorem lineTreewidthInt_completeGraph_real {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) / (d : ℝ) * ((lineTreewidthInt (FinMultigraph.completeGraph d) + 1 : ℤ) : ℝ) =
      (d : ℝ) / 2 + 1 - (7 + (-1 : ℝ) ^ d) / (4 * (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [lineTreewidthInt_completeGraph (by omega)]
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hnot : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
    simp only [hnot, ↓reduceIte]
    have h1 : (((m + m : ℕ) : ℤ) - 2) / 2 = (m : ℤ) - 1 := by omega
    have h2 : ((m + m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
    rw [h1, h2]
    have heven : (-1 : ℝ) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [heven]
    push_cast
    field_simp
    ring
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    simp only [hodd, ↓reduceIte]
    have h1 : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by omega
    rw [h1]
    have hodd_pow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hodd_pow]
    push_cast
    field_simp
    ring

end CslibFrontier.Foundations.Combinatorics.SimpleGraph
