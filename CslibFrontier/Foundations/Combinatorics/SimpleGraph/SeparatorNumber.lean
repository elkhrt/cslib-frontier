module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Nice
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Balanced separators and balanced separator number

This module defines balanced vertex separators (`IsSeparator`, `IsBalancedSeparator`) and the
hereditary balanced separator number `separatorNumber` of a finite undirected graph, and proves
the Robertson–Seymour balanced-separator bound `separatorNumber G ≤ G.treewidth + 1` using nice
tree decompositions.
-/

public section

namespace CslibFrontier.SimpleGraph

open _root_.SimpleGraph

/-! ### Balanced separators and separator number -/

/-- Ceiling of `m / 2` in `ℕ`. -/
@[expose] def ceilHalf (m : ℕ) : ℕ :=
  (m + 1) / 2

theorem ceilHalf_le_self (m : ℕ) : ceilHalf m ≤ m := by
  unfold ceilHalf; omega

theorem ceilHalf_lt_self {m : ℕ} (hm : 2 ≤ m) : ceilHalf m < m := by
  unfold ceilHalf; omega

theorem three_mul_ceilHalf_le {m : ℕ} (hm : 2 ≤ m) : 3 * ceilHalf m ≤ 2 * m := by
  unfold ceilHalf; omega

theorem ceilHalf_mono {a b : ℕ} (h : a ≤ b) : ceilHalf a ≤ ceilHalf b := by
  unfold ceilHalf; omega

/-- A subset `S ⊆ V` is a separator of `G` if `G \ S` has at most one vertex or at least two
connected components. -/
@[expose] def IsSeparator {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  Fintype.card V - S.card ≤ 1 ∨
    ∃ u v : {w : V // w ∉ S}, ¬(G.induce {w : V | w ∉ S}).Reachable u v

/-- A subset `S ⊆ V` is a balanced separator of `G` if `S` is a separator and every connected
component of `G \ S` has size at most `⌈(|V| - |S|) / 2⌉`. -/
@[expose] def IsBalancedSeparator {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Prop :=
  IsSeparator G S ∧
    ∀ u : {w : V // w ∉ S},
      Nat.card {v : {w : V // w ∉ S} // (G.induce {w : V | w ∉ S}).Reachable u v} ≤
        ceilHalf (Fintype.card V - S.card)

/-- If every connected component of `G \ S` has size at most `⌈(|V| - |S|) / 2⌉`, then `S` is
automatically a balanced separator of `G`. -/
theorem isBalancedSeparator_of_comp_le {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hcomp : ∀ u : {w : V // w ∉ S},
      Nat.card {v : {w : V // w ∉ S} // (G.induce {w : V | w ∉ S}).Reachable u v} ≤
        ceilHalf (Fintype.card V - S.card)) :
    IsBalancedSeparator G S := by
  classical
  refine ⟨?_, hcomp⟩
  by_cases hle : Fintype.card V - S.card ≤ 1
  · exact Or.inl hle
  · right
    have hcard_compl : Fintype.card {w : V // w ∉ S} = Fintype.card V - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hpos : 0 < Fintype.card {w : V // w ∉ S} := by omega
    obtain ⟨u⟩ := Fintype.card_pos_iff.mp hpos
    by_contra hall
    push Not at hall
    have hfull :
        Nat.card {v : {w : V // w ∉ S} // (G.induce {w : V | w ∉ S}).Reachable u v} =
          Fintype.card {w : V // w ∉ S} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        { toFun := Subtype.val
          invFun := fun v => ⟨v, hall u v⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hu := hcomp u
    rw [hfull, hcard_compl] at hu
    have hlt := ceilHalf_lt_self (m := Fintype.card V - S.card) (by omega)
    omega

/-- `G` has balanced separator number at most `k` if every induced subgraph `G[Q]` admits a
balanced separator of size at most `k`. -/
@[expose] def HasSeparatorNumberLe {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ Q : Finset V, ∃ S : Finset {v : V // v ∈ Q},
    S.card ≤ k ∧ IsBalancedSeparator (G.induce (Q : Set V)) S

/-- The balanced separator number `s(G)` of an undirected graph `G`. -/
@[expose] noncomputable def separatorNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasSeparatorNumberLe G k}

/-- Every finite graph has balanced separator number at most `|V|`. -/
theorem hasSeparatorNumberLe_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasSeparatorNumberLe G (Fintype.card V) := by
  intro Q
  refine ⟨Finset.univ, ?_, isBalancedSeparator_of_comp_le fun u => ?_⟩
  · simpa using Finset.card_le_univ Q
  · exact absurd (Finset.mem_univ u.1) u.2

theorem separatorNumber_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    separatorNumber G ≤ k ↔ HasSeparatorNumberLe G k := by
  have := Fintype.ofFinite V
  refine ⟨fun h => ?_, fun h => Nat.sInf_le h⟩
  have hmem : HasSeparatorNumberLe G (separatorNumber G) :=
    Nat.sInf_mem (s := {m : ℕ | HasSeparatorNumberLe G m})
      ⟨Fintype.card V, hasSeparatorNumberLe_card G⟩
  intro Q
  obtain ⟨S, hS, hbal⟩ := hmem Q
  exact ⟨S, hS.trans h, hbal⟩

theorem separatorNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    separatorNumber G ≤ Fintype.card V :=
  separatorNumber_le_iff.mpr (hasSeparatorNumberLe_card G)

/-- Every induced subgraph of `G` has a balanced separator of size at most `separatorNumber G`. -/
theorem exists_balancedSeparator_induce {V : Type*} [Finite V] (G : SimpleGraph V)
    (Q : Finset V) :
    ∃ S : Finset {v : V // v ∈ Q},
      S.card ≤ separatorNumber G ∧ IsBalancedSeparator (G.induce (Q : Set V)) S :=
  (separatorNumber_le_iff.mp le_rfl) Q

/-- `G` itself has a balanced separator of size at most `separatorNumber G`. -/
theorem exists_balancedSeparator {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card ≤ separatorNumber G ∧ IsBalancedSeparator G S := by
  classical
  obtain ⟨S, hScard, hbal⟩ := exists_balancedSeparator_induce G Finset.univ
  refine ⟨S.map (Function.Embedding.subtype _), by simpa using hScard, ?_⟩
  apply isBalancedSeparator_of_comp_le
  intro u
  let u' : {w : {v : V // v ∈ (Finset.univ : Finset V)} // w ∉ S} :=
    ⟨⟨u.1, Finset.mem_univ _⟩, fun h =>
      u.2 (Finset.mem_map.mpr ⟨⟨u.1, Finset.mem_univ _⟩, h, rfl⟩)⟩
  have hle := hbal.2 u'
  have hcard_eq : Fintype.card {v : V // v ∈ ((Finset.univ : Finset V) : Set V)} - S.card =
      Fintype.card V - (S.map (Function.Embedding.subtype _)).card := by
    simp
  rw [hcard_eq] at hle
  refine le_trans ?_ hle
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_le_of_injective
    (fun x => ⟨⟨⟨x.1.1, Finset.mem_univ _⟩, fun h =>
      x.1.2 (Finset.mem_map.mpr ⟨⟨x.1.1, Finset.mem_univ _⟩, h, rfl⟩)⟩, ?_⟩)
    (fun a b hab => by
      ext
      exact congrArg (fun z => z.1.1.1) hab)
  obtain ⟨w⟩ := x.2
  let hom : G.induce {w : V | w ∉ S.map (Function.Embedding.subtype _)} →g
      (G.induce ((Finset.univ : Finset V) : Set V)).induce {w | w ∉ S} :=
    { toFun := fun z => ⟨⟨z.1, Finset.mem_univ _⟩, fun h =>
        z.2 (Finset.mem_map.mpr ⟨⟨z.1, Finset.mem_univ _⟩, h, rfl⟩)⟩
      map_rel' := fun hadj => hadj }
  exact ⟨w.map hom⟩

/-! ### Treewidth upper bound on balanced separator number -/

section TreewidthUpperBound

variable {V : Type*} [DecidableEq V]

/-- Subtree relation on `SimpleGraph.NiceTree V`. -/
private inductive NiceSubtree : NiceTree V → NiceTree V → Prop
  | refl (T : NiceTree V) : NiceSubtree T T
  | introduce (v : V) {T child : NiceTree V} :
      NiceSubtree T child → NiceSubtree T (.introduce v child)
  | forget (v : V) {T child : NiceTree V} :
      NiceSubtree T child → NiceSubtree T (.forget v child)
  | join_left {T left right : NiceTree V} :
      NiceSubtree T left → NiceSubtree T (.join left right)
  | join_right {T left right : NiceTree V} :
      NiceSubtree T right → NiceSubtree T (.join left right)

private theorem NiceSubtree.subtreeVerts_subset {T R : NiceTree V} (h : NiceSubtree T R) :
    T.subtreeVerts ⊆ R.subtreeVerts := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | introduce v _ ih => exact ih.trans (Finset.subset_insert v _)
  | forget _ _ ih => exact ih
  | join_left _ ih => exact ih.trans Finset.subset_union_left
  | join_right _ ih => exact ih.trans Finset.subset_union_right

private theorem NiceSubtree.localValid {T R : NiceTree V} (h : NiceSubtree T R)
    (hR : R.LocalValid) : T.LocalValid := by
  induction h with
  | refl => exact hR
  | introduce _ _ ih => exact ih hR.2
  | forget _ _ ih => exact ih hR.2
  | join_left _ ih => exact ih hR.2.2.1
  | join_right _ ih => exact ih hR.2.2.2

private theorem NiceSubtree.maxBagCard_le {T R : NiceTree V} (h : NiceSubtree T R) :
    T.maxBagCard ≤ R.maxBagCard := by
  induction h with
  | refl => exact le_rfl
  | introduce _ _ ih => exact ih.trans (le_max_right _ _)
  | forget _ _ ih => exact ih.trans (le_max_right _ _)
  | join_left _ ih => exact ih.trans ((le_max_left _ _).trans (le_max_right _ _))
  | join_right _ ih => exact ih.trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem NiceSubtree.disjoint_sdiff_bag {T R : NiceTree V} (h : NiceSubtree T R)
    (hR : R.LocalValid) : Disjoint (T.subtreeVerts \ T.bag) R.bag := by
  induction h with
  | refl => exact Finset.sdiff_disjoint
  | introduce v _ ih =>
    have h1 := ih hR.2
    rw [Finset.disjoint_right] at h1 ⊢
    intro x hx hxT
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact hR.1 (‹NiceSubtree _ _›.subtreeVerts_subset (Finset.mem_sdiff.mp hxT).1)
    · exact h1 hxb hxT
  | forget v _ ih =>
    exact (ih hR.2).mono_right (Finset.erase_subset v _)
  | join_left _ ih =>
    exact ih hR.2.2.1
  | join_right _ ih =>
    have h1 := ih hR.2.2.2
    simpa only [NiceTree.bag, hR.1] using h1

omit [DecidableEq V] in
private theorem NiceSubtree.trans {A B C : NiceTree V} (h₁ : NiceSubtree A B)
    (h₂ : NiceSubtree B C) : NiceSubtree A C := by
  induction h₂ with
  | refl => exact h₁
  | introduce v _ ih => exact .introduce v (ih h₁)
  | forget v _ ih => exact .forget v (ih h₁)
  | join_left _ ih => exact .join_left (ih h₁)
  | join_right _ ih => exact .join_right (ih h₁)

private theorem NiceSubtree.coversFinset_of_mem_sdiff {T R : NiceTree V} (h : NiceSubtree T R)
    (hR : R.LocalValid) {u : V} (hu : u ∈ T.subtreeVerts \ T.bag) {K : Finset V}
    (huK : u ∈ K) (hcov : R.CoversFinset K) : T.CoversFinset K := by
  induction h with
  | refl => exact hcov
  | introduce v _ ih =>
    have hdisj := (NiceSubtree.introduce v ‹_›).disjoint_sdiff_bag hR
    rcases hcov with hbag | hchild
    · exact absurd (hbag huK) (Finset.disjoint_left.mp hdisj hu)
    · exact ih hR.2 hu hchild
  | forget v _ ih =>
    have hdisj := (NiceSubtree.forget v ‹_›).disjoint_sdiff_bag hR
    rcases hcov with hbag | hchild
    · exact absurd (hbag huK) (Finset.disjoint_left.mp hdisj hu)
    · exact ih hR.2 hu hchild
  | join_left hsub ih =>
    have hdisj := (NiceSubtree.join_left hsub).disjoint_sdiff_bag hR
    rcases hcov with hbag | hleft | hright
    · exact absurd (hbag huK) (Finset.disjoint_left.mp hdisj hu)
    · exact ih hR.2.2.1 hu hleft
    · have huL : u ∈ _ \ _ := Finset.mem_sdiff.mpr
        ⟨hsub.subtreeVerts_subset (Finset.mem_sdiff.mp hu).1,
          Finset.disjoint_left.mp (hsub.disjoint_sdiff_bag hR.2.2.1) hu⟩
      have huR : u ∈ _ := NiceTree.coversFinset_subset_subtreeVerts hright huK
      exact absurd huR (Finset.disjoint_left.mp hR.2.1 huL)
  | join_right hsub ih =>
    have hdisj := (NiceSubtree.join_right hsub).disjoint_sdiff_bag hR
    rcases hcov with hbag | hleft | hright
    · exact absurd (hbag huK) (Finset.disjoint_left.mp hdisj hu)
    · have hdisjRL := NiceTree.disjoint_join_right hR.1 hR.2.1
      have huR : u ∈ _ \ _ := Finset.mem_sdiff.mpr
        ⟨hsub.subtreeVerts_subset (Finset.mem_sdiff.mp hu).1,
          Finset.disjoint_left.mp (hsub.disjoint_sdiff_bag hR.2.2.2) hu⟩
      have huL : u ∈ _ := NiceTree.coversFinset_subset_subtreeVerts hleft huK
      exact absurd huL (Finset.disjoint_left.mp hdisjRL huR)
    · exact ih hR.2.2.2 hu hright

/-- A subtree's bag separates `T.subtreeVerts \ T.bag` from the rest of the graph. -/
private theorem NiceSubtree.adj_mem_subtreeVerts {G : SimpleGraph V} (N : G.NiceTreeDecomposition)
    {T : NiceTree V} (h : NiceSubtree T N.tree) {u v : V}
    (hu : u ∈ T.subtreeVerts \ T.bag) (huv : G.Adj u v) : v ∈ T.subtreeVerts := by
  have hcov : T.CoversFinset {u, v} :=
    h.coversFinset_of_mem_sdiff N.localValid hu (by simp) (N.exists_adj_mem_bag huv)
  exact NiceTree.coversFinset_subset_subtreeVerts hcov (by simp)

omit [DecidableEq V] in
/-- If `A ⊆ V \ S` has no edges to `(V \ S) \ A`, then every connected component of `G \ S`
meeting `A` is contained in `A`, and every component missing `A` is contained in `V \ (S ∪ A)`. -/
private theorem reachable_mem_iff_of_closed {G : SimpleGraph V} {S A : Finset V}
    (hclosed : ∀ u v : V, u ∈ A → u ∉ S → v ∉ S → G.Adj u v → v ∈ A)
    {u v : {w : V // w ∉ S}}
    (hreach : (G.induce {w : V | w ∉ S}).Reachable u v) :
    u.1 ∈ A ↔ v.1 ∈ A := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact Iff.rfl
  | @cons a b c hab _ ih =>
    have hstep : a.1 ∈ A ↔ b.1 ∈ A :=
      ⟨fun ha => hclosed a.1 b.1 ha a.2 b.2 hab,
       fun hb => hclosed b.1 a.1 hb b.2 a.2 hab.symm⟩
    exact hstep.trans ih

omit [DecidableEq V] in
private theorem comp_card_le_of_closed_subset [Finite V] {G : SimpleGraph V} {S A : Finset V}
    (hclosed : ∀ u v : V, u ∈ A → u ∉ S → v ∉ S → G.Adj u v → v ∈ A)
    {u : {w : V // w ∉ S}} (hu : u.1 ∈ A) :
    Nat.card {v : {w : V // w ∉ S} // (G.induce {w : V | w ∉ S}).Reachable u v} ≤ A.card := by
  have := Fintype.ofFinite V
  classical
  rw [Nat.card_eq_fintype_card]
  have hinj : Function.Injective
      (fun x : {v : {w : V // w ∉ S} // (G.induce {w : V | w ∉ S}).Reachable u v} =>
        (⟨x.1.1, (reachable_mem_iff_of_closed hclosed x.2).mp hu⟩ : {w : V // w ∈ A})) := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (congrArg (fun z : {w : V // w ∈ A} => z.1) hab))
  simpa using Fintype.card_le_of_injective _ hinj

private theorem comp_card_le_of_closed_compl [Fintype V] {G : SimpleGraph V} {S A : Finset V}
    (hclosed : ∀ u v : V, u ∈ A → u ∉ S → v ∉ S → G.Adj u v → v ∈ A)
    {u : {w : V // w ∉ S}} (hu : u.1 ∉ A) :
    Nat.card {v : {w : V // w ∉ S} // (G.induce {w : V | w ∉ S}).Reachable u v} ≤
      (Finset.univ \ (S ∪ A)).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  let f : {v : {w : V // w ∉ S} // (G.induce {w : V | w ∉ S}).Reachable u v} →
      {w : V // w ∈ Finset.univ \ (S ∪ A)} := fun x =>
    ⟨x.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_union.mpr
      ⟨x.1.2, fun hA => hu ((reachable_mem_iff_of_closed hclosed x.2).mpr hA)⟩⟩⟩
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (Subtype.ext (congrArg (fun z : {w : V // w ∈ Finset.univ \ (S ∪ A)} => z.1) hab))
  exact Fintype.card_le_of_injective f hinj

private theorem card_sdiff_union_bag [Fintype V] (T : NiceTree V) :
    (Finset.univ \ (T.bag ∪ (T.subtreeVerts \ T.bag))).card =
      Fintype.card V - T.bag.card - (T.subtreeVerts \ T.bag).card := by
  have hunion : T.bag ∪ (T.subtreeVerts \ T.bag) = T.subtreeVerts :=
    Finset.union_sdiff_of_subset T.bag_subset_subtreeVerts
  rw [hunion, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hsub := Finset.card_sdiff_of_subset T.bag_subset_subtreeVerts
  have hle1 : T.bag.card ≤ T.subtreeVerts.card := Finset.card_le_card T.bag_subset_subtreeVerts
  have hle2 : T.subtreeVerts.card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- Key induction on a nice tree decomposition: if a subtree `T` has strictly more than
`⌈(|V| - |T.bag|) / 2⌉` forgotten vertices, then some bag inside `T` is a balanced separator. -/
private theorem exists_balancedSeparator_of_heavy_subtree [Fintype V] {G : SimpleGraph V}
    (N : G.NiceTreeDecomposition) :
    ∀ (T : NiceTree V), NiceSubtree T N.tree →
      ceilHalf (Fintype.card V - T.bag.card) < (T.subtreeVerts \ T.bag).card →
      ∃ S : Finset V, S.card ≤ N.width + 1 ∧ IsBalancedSeparator G S := by
  intro T
  induction T with
  | leaf =>
    intro _ hheavy
    simp [NiceTree.subtreeVerts] at hheavy
  | introduce v child ih =>
    intro hsub hheavy
    have hvalid := hsub.localValid N.localValid
    have hsubC : NiceSubtree child N.tree := (NiceSubtree.introduce v (.refl child)).trans hsub
    by_cases hC : ceilHalf (Fintype.card V - child.bag.card) < (child.subtreeVerts \ child.bag).card
    · exact ih hsubC hC
    · push Not at hC
      refine ⟨child.bag, ?_, isBalancedSeparator_of_comp_le fun u => ?_⟩
      · have hle := (child.card_bag_le_maxBagCard).trans hsubC.maxBagCard_le
        have hwidth : N.tree.maxBagCard ≤ N.width + 1 := by
          unfold NiceTreeDecomposition.width NiceTree.width; omega
        exact hle.trans hwidth
      · have hclosed : ∀ a b : V, a ∈ child.subtreeVerts \ child.bag →
            a ∉ child.bag → b ∉ child.bag → G.Adj a b → b ∈ child.subtreeVerts \ child.bag :=
          fun a b ha _ hb hab => Finset.mem_sdiff.mpr ⟨hsubC.adj_mem_subtreeVerts N ha hab, hb⟩
        by_cases hu : u.1 ∈ child.subtreeVerts \ child.bag
        · exact (comp_card_le_of_closed_subset hclosed hu).trans hC
        · refine (comp_card_le_of_closed_compl hclosed hu).trans ?_
          rw [card_sdiff_union_bag]
          have hveq : (NiceTree.introduce v child).subtreeVerts \ (NiceTree.introduce v child).bag =
              child.subtreeVerts \ child.bag := by
            ext x
            simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hnx⟩
              · exact absurd (Or.inl rfl) hnx
              · exact ⟨hx, fun h => hnx (Or.inr h)⟩
            · rintro ⟨hx, hnx⟩
              exact ⟨Or.inr hx, fun h => h.elim (fun hxv => hvalid.1 (hxv ▸ hx)) hnx⟩
          have hvnotbag : v ∉ child.bag := fun hv => hvalid.1 (child.bag_subset_subtreeVerts hv)
          have hbagcard : (NiceTree.introduce v child).bag.card = child.bag.card + 1 := by
            simp [NiceTree.bag, hvnotbag]
          have hcardle : (NiceTree.introduce v child).bag.card ≤ Fintype.card V :=
            Finset.card_le_univ _
          rw [hveq, hbagcard] at hheavy
          unfold ceilHalf at hheavy ⊢
          omega
  | forget v child ih =>
    intro hsub hheavy
    have hvalid := hsub.localValid N.localValid
    have hsubC : NiceSubtree child N.tree := (NiceSubtree.forget v (.refl child)).trans hsub
    by_cases hC : ceilHalf (Fintype.card V - child.bag.card) < (child.subtreeVerts \ child.bag).card
    · exact ih hsubC hC
    · push Not at hC
      refine ⟨child.bag, ?_, isBalancedSeparator_of_comp_le fun u => ?_⟩
      · have hle := (child.card_bag_le_maxBagCard).trans hsubC.maxBagCard_le
        have hwidth : N.tree.maxBagCard ≤ N.width + 1 := by
          unfold NiceTreeDecomposition.width NiceTree.width; omega
        exact hle.trans hwidth
      · have hclosed : ∀ a b : V, a ∈ child.subtreeVerts \ child.bag →
            a ∉ child.bag → b ∉ child.bag → G.Adj a b → b ∈ child.subtreeVerts \ child.bag :=
          fun a b ha _ hb hab => Finset.mem_sdiff.mpr ⟨hsubC.adj_mem_subtreeVerts N ha hab, hb⟩
        by_cases hu : u.1 ∈ child.subtreeVerts \ child.bag
        · exact (comp_card_le_of_closed_subset hclosed hu).trans hC
        · refine (comp_card_le_of_closed_compl hclosed hu).trans ?_
          rw [card_sdiff_union_bag]
          have hbagcard : (NiceTree.forget v child).bag.card + 1 = child.bag.card := by
            simp only [NiceTree.bag]
            have h1 := Finset.card_erase_of_mem hvalid.1
            have hpos := Finset.card_pos.mpr ⟨v, hvalid.1⟩
            omega
          have hsdiffcard :
              ((NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag).card =
                (child.subtreeVerts \ child.bag).card + 1 := by
            have heq :
                (NiceTree.forget v child).subtreeVerts \ (NiceTree.forget v child).bag =
                  insert v (child.subtreeVerts \ child.bag) := by
              ext x
              simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_erase,
                Finset.mem_insert]
              constructor
              · rintro ⟨hx, hnx⟩
                by_cases hxv : x = v
                · exact Or.inl hxv
                · exact Or.inr ⟨hx, fun h => hnx ⟨hxv, h⟩⟩
              · rintro (rfl | ⟨hx, hnx⟩)
                · exact ⟨child.bag_subset_subtreeVerts hvalid.1, fun h => h.1 rfl⟩
                · exact ⟨hx, fun h => hnx h.2⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [hvalid.1])]
          have hcardle : child.bag.card ≤ Fintype.card V := Finset.card_le_univ _
          rw [hsdiffcard] at hheavy
          unfold ceilHalf at hheavy ⊢
          omega
  | join left right ihL ihR =>
    intro hsub hheavy
    have hvalid := hsub.localValid N.localValid
    have hsubL : NiceSubtree left N.tree := (NiceSubtree.join_left (.refl left)).trans hsub
    have hsubR : NiceSubtree right N.tree := (NiceSubtree.join_right (.refl right)).trans hsub
    by_cases hL : ceilHalf (Fintype.card V - left.bag.card) < (left.subtreeVerts \ left.bag).card
    · exact ihL hsubL hL
    · by_cases hR :
          ceilHalf (Fintype.card V - right.bag.card) < (right.subtreeVerts \ right.bag).card
      · exact ihR hsubR hR
      · push Not at hL hR
        refine ⟨left.bag, ?_, isBalancedSeparator_of_comp_le fun u => ?_⟩
        · have hle := (left.card_bag_le_maxBagCard).trans hsubL.maxBagCard_le
          have hwidth : N.tree.maxBagCard ≤ N.width + 1 := by
            unfold NiceTreeDecomposition.width NiceTree.width; omega
          exact hle.trans hwidth
        · have hclosedL : ∀ a b : V, a ∈ left.subtreeVerts \ left.bag →
              a ∉ left.bag → b ∉ left.bag → G.Adj a b → b ∈ left.subtreeVerts \ left.bag :=
            fun a b ha _ hb hab => Finset.mem_sdiff.mpr ⟨hsubL.adj_mem_subtreeVerts N ha hab, hb⟩
          have hclosedR : ∀ a b : V, a ∈ right.subtreeVerts \ right.bag →
              a ∉ left.bag → b ∉ left.bag → G.Adj a b → b ∈ right.subtreeVerts \ right.bag := by
            intro a b ha _ hb hab
            rw [hvalid.1] at hb
            exact Finset.mem_sdiff.mpr ⟨hsubR.adj_mem_subtreeVerts N ha hab, hb⟩
          have hclosedJ : ∀ a b : V,
              a ∈ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag →
              a ∉ left.bag → b ∉ left.bag → G.Adj a b →
              b ∈ (NiceTree.join left right).subtreeVerts \ (NiceTree.join left right).bag :=
            fun a b ha _ hb hab => Finset.mem_sdiff.mpr ⟨hsub.adj_mem_subtreeVerts N ha hab, hb⟩
          by_cases huL : u.1 ∈ left.subtreeVerts \ left.bag
          · exact (comp_card_le_of_closed_subset hclosedL huL).trans hL
          · by_cases huR : u.1 ∈ right.subtreeVerts \ right.bag
            · refine (comp_card_le_of_closed_subset hclosedR huR).trans ?_
              rw [hvalid.1]
              exact hR
            · have huJ : u.1 ∉ (NiceTree.join left right).subtreeVerts \
                  (NiceTree.join left right).bag := by
                simp only [NiceTree.subtreeVerts, NiceTree.bag, Finset.mem_sdiff, Finset.mem_union]
                rintro ⟨hl | hr, hnb⟩
                · exact huL (Finset.mem_sdiff.mpr ⟨hl, hnb⟩)
                · exact huR (Finset.mem_sdiff.mpr ⟨hr, hvalid.1 ▸ hnb⟩)
              refine (comp_card_le_of_closed_compl hclosedJ huJ).trans ?_
              change (Finset.univ \ ((NiceTree.join left right).bag ∪
                ((NiceTree.join left right).subtreeVerts \
                  (NiceTree.join left right).bag))).card ≤ _
              rw [card_sdiff_union_bag]
              simp only [NiceTree.bag] at hheavy ⊢
              unfold ceilHalf at hheavy ⊢
              omega

omit [DecidableEq V] in
/-- Every finite graph `G` has a balanced separator of size at most `G.treewidth + 1`. -/
theorem exists_balancedSeparator_le_treewidth_add_one [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card ≤ G.treewidth + 1 ∧ IsBalancedSeparator G S := by
  classical
  by_cases hsmall : Fintype.card V ≤ 1
  · refine ⟨∅, by simp, isBalancedSeparator_of_comp_le fun u => ?_⟩
    have hcard : Nat.card {v : {w : V // w ∉ (∅ : Finset V)} //
        (G.induce {w : V | w ∉ (∅ : Finset V)}).Reachable u v} ≤ Fintype.card V := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun x => x.1.1) fun a b h =>
        Subtype.ext (Subtype.ext h)
    simp only [Finset.card_empty, Nat.sub_zero, ceilHalf]
    omega
  · obtain ⟨_, D, hD⟩ := G.exists_width_eq_treewidth
    obtain ⟨N, hNw, -⟩ := D.exists_niceTreeDecomposition
    have hheavy : ceilHalf (Fintype.card V - N.tree.bag.card) <
        (N.tree.subtreeVerts \ N.tree.bag).card := by
      rw [N.bag_root]
      have hsub : N.tree.subtreeVerts = Finset.univ := by
        ext v; simp [N.exists_mem_bag v]
      rw [hsub]
      simp only [Finset.card_empty, Nat.sub_zero, Finset.sdiff_empty, Finset.card_univ]
      exact ceilHalf_lt_self (by omega)
    obtain ⟨S, hScard, hbal⟩ := exists_balancedSeparator_of_heavy_subtree N N.tree (.refl _) hheavy
    exact ⟨S, hScard.trans (by omega), hbal⟩

omit [DecidableEq V] in
/-- For every finite graph `G`, `s(G) ≤ tw(G) + 1`. -/
theorem separatorNumber_le_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    separatorNumber G ≤ G.treewidth + 1 := by
  have := Fintype.ofFinite V
  rw [separatorNumber_le_iff]
  intro Q
  obtain ⟨S, hScard, hbal⟩ :=
    exists_balancedSeparator_le_treewidth_add_one (G.induce (Q : Set V))
  have htw : (G.induce (Q : Set V)).treewidth ≤ G.treewidth :=
    SimpleGraph.treewidth_le_of_hom (SimpleGraph.Embedding.induce (Q : Set V)).toHom
      Subtype.val_injective
  exact ⟨S, hScard.trans (Nat.add_le_add_right htw 1), hbal⟩

end TreewidthUpperBound

end CslibFrontier.SimpleGraph
